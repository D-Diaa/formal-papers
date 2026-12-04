module

public import PaperLib.InformationTheory.QuantumEntropy.POVM
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Topology.Instances.Matrix

/-!
# Extremal POVMs, `(card d)^2` Support Bound, and Convexity Reductions

Extreme points of finite-outcome positive operator-valued measures `PaperLib.Matrix.POVM`:
characterization via `Set.extremePoints`, projective POVM extremality
(`IsExtremalPOVM.of_mul_self_eq`), real linear independence of nonzero elements
(`IsExtremalPOVM.linearIndependent_ne_zero`), sharp `(card d)^2` support bound
(`IsExtremalPOVM.card_support_le_sq`), Krein–Milman–Carathéodory convex decomposition
(`POVM.exists_convex_combination_extremal`), support embedding into
`Fin (Fintype.card d * Fintype.card d)` (`IsExtremalPOVM.exists_fin_sq_embedding`), mixture
quasiconvexity/concavity and extremal `(card d)^2` reductions for `povmLogHellingerCGF` and
Born-rule Kullback–Leibler divergence, and a non-commuting qubit witness.

## Main declarations

* `Matrix.IsExtremalPOVM`, `Matrix.isExtremalPOVM_def`, `Matrix.isExtremalPOVM_iff`,
  `Matrix.isExtremalPOVM_iff_mem_extremePoints`: extremal finite-outcome POVMs.
* `Matrix.IsExtremalPOVM.of_mul_self_eq`: projection-valued measures are extremal.
* `Matrix.IsExtremalPOVM.linearIndependent_ne_zero`, `Matrix.IsExtremalPOVM.card_support_le_sq`:
  real linear independence of nonzero POVM effects and the `(card d)^2` support bound.
* `Matrix.POVM.exists_convex_combination_extremal`,
  `Matrix.IsExtremalPOVM.exists_fin_sq_embedding`: convex representation by extremal POVMs and
  support-preserving embedding into `Fin (Fintype.card d * Fintype.card d)`.
* `Matrix.povmLogHellingerCGF_mix_le`, `Matrix.exists_extremal_fin_sq_ge_povmLogHellingerCGF`,
  `Matrix.le_povmLogHellingerCGF_mix`, `Matrix.exists_extremal_fin_sq_le_povmLogHellingerCGF`,
  `Matrix.klDiv_outcomeMeasure_mix_le`, `Matrix.exists_extremal_fin_sq_ge_klDiv`:
  convexity/concavity under POVM mixtures and extremal `(card d)^2` reductions.
* `Matrix.exists_qubit_noncommuting_povm_witness`: non-commuting qubit projective POVM witness.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory InformationTheory
open scoped ComplexOrder ContDiff ENNReal Matrix MatrixOrder NNReal Pointwise Topology

namespace Matrix

/-! ### Section 1: Extremal POVMs, Support Bound, and Carathéodory Decomposition -/

section ExtremalSupport

variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d]

private lemma posSemidef_re_trace_mul_nonneg {A B : Matrix d d 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ RCLike.re (A * B).trace := by
  classical
  let S : Matrix d d 𝕜 := CFC.sqrt B
  have hS : S * S = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hSh : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  rw [show (A * B).trace = (S * A * Sᴴ).trace by
    rw [← hS, hSh, ← Matrix.mul_assoc, trace_mul_cycle]]
  exact (RCLike.nonneg_iff.mp (hA.mul_mul_conjTranspose_same S).trace_nonneg).1

private lemma posSemidef_mul_eq_zero_of_re_trace_mul_eq_zero {A B : Matrix d d 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (htr : RCLike.re (A * B).trace = 0) :
    A * B = 0 := by
  classical
  let S : Matrix d d 𝕜 := CFC.sqrt A
  let T : Matrix d d 𝕜 := CFC.sqrt B
  have hS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hT : T * T = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hSh : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hTh : Tᴴ = T := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have hprod : (S * T) * (S * T)ᴴ = S * B * S := by
    rw [conjTranspose_mul, hSh, hTh]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T T S, hT]
  have hpsd : ((S * T) * (S * T)ᴴ).PosSemidef := by
    have h := hB.mul_mul_conjTranspose_same S; rwa [hSh, ← hprod] at h
  have hre : RCLike.re ((S * T) * (S * T)ᴴ).trace = 0 := by
    rw [hprod, show S * B * S = (S * B) * S from rfl, trace_mul_cycle, hS, htr]
  have him : RCLike.im ((S * T) * (S * T)ᴴ).trace = 0 :=
    (RCLike.nonneg_iff.mp hpsd.trace_nonneg).2
  have htr0 : ((S * T) * (S * T)ᴴ).trace = 0 := by
    rw [← RCLike.re_add_im ((S * T) * (S * T)ᴴ).trace, hre, him, RCLike.ofReal_zero,
      zero_mul, add_zero]
  have hST : S * T = 0 := trace_mul_conjTranspose_self_eq_zero_iff.mp htr0
  calc A * B = (S * S) * (T * T) := by rw [hS, hT]
    _ = S * (S * T) * T := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hST, mul_zero, zero_mul]

variable [DecidableEq d] {Y : Type*} [Fintype Y]

private lemma prob_pos_pair {ρ σ : Matrix d d 𝕜}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) (M : PaperLib.Matrix.POVM d Y 𝕜) {y : Y}
    (hp0 : M.prob ρ y ≠ 0) : 0 < M.prob ρ y ∧ 0 < M.prob σ y :=
  ⟨lt_of_le_of_ne (M.prob_nonneg hρ.posSemidef y) (Ne.symm hp0),
    POVM.prob_pos_of_ne_zero M hσ (mt (POVM.prob_eq_zero_iff M hρ y).mpr hp0)⟩

private def povmCGFTermZero (ρ σ : Matrix d d 𝕜) (s : ℝ) (M : PaperLib.Matrix.POVM d Y 𝕜)
    (y : Y) : ℝ :=
  if M.prob ρ y = 0 then 0 else M.prob ρ y ^ (1 - s) * M.prob σ y ^ s

private lemma povmCGFTermZero_nonneg {ρ : Matrix d d 𝕜} (hρ : ρ.PosDef) {σ : Matrix d d 𝕜}
    (hσ : σ.PosDef) (s : ℝ) (M : PaperLib.Matrix.POVM d Y 𝕜) (y : Y) :
    0 ≤ povmCGFTermZero ρ σ s M y := by
  by_cases hp0 : M.prob ρ y = 0
  · rw [povmCGFTermZero, ite_eq_left hp0]
  · rw [povmCGFTermZero, ite_eq_right hp0]
    exact mul_nonneg (Real.rpow_nonneg (M.prob_nonneg hρ.posSemidef y) _)
      (Real.rpow_nonneg (M.prob_nonneg hσ.posSemidef y) _)

private lemma povmCGFSumZero_pos [Nonempty d] {ρ σ : Matrix d d 𝕜} (hρ : ρ.PosDef)
    (hσ : σ.PosDef) (s : ℝ) (M : PaperLib.Matrix.POVM d Y 𝕜) :
    0 < ∑ y : Y, povmCGFTermZero ρ σ s M y := by
  have htr : 0 < RCLike.re ρ.trace := by
    obtain ⟨i⟩ := ‹Nonempty d›
    exact (RCLike.nonneg_iff.mp hρ.posSemidef.trace_nonneg).1.lt_of_ne'
      (hρ.posSemidef.re_trace_eq_zero_iff.not.mpr fun h0 ↦ by
        have hpos := hρ.dotProduct_mulVec_pos (x := Pi.single i 1) (by simp)
        simp [h0] at hpos)
  have hsum_p : ∑ y : Y, M.prob ρ y = RCLike.re ρ.trace := by
    simp only [PaperLib.Matrix.POVM.prob_def, ← map_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
      M.sum_coe_eq_one, one_mul]
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Y, 0 < M.prob ρ y₀ := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_nonpos fun y (_ : y ∈ Finset.univ) ↦ hall y]
  obtain ⟨hp, hq⟩ := prob_pos_pair hρ hσ M hy₀.ne'
  refine Finset.sum_pos' (fun y _ ↦ ?_) ⟨y₀, Finset.mem_univ y₀, ?_⟩
  · by_cases hp0 : M.prob ρ y = 0
    · rw [povmCGFTermZero, ite_eq_left hp0]
    · obtain ⟨hp', hq'⟩ := prob_pos_pair hρ hσ M hp0
      rw [povmCGFTermZero, ite_eq_right hp0]
      exact mul_nonneg (Real.rpow_pos_of_pos hp' _).le (Real.rpow_pos_of_pos hq' _).le
  · rw [povmCGFTermZero, ite_eq_right hy₀.ne']
    exact mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos hq _)

private lemma povmLogHellingerCGF_eq_log_sum_zero (ρ σ : Matrix d d 𝕜) (s : ℝ)
    (M : PaperLib.Matrix.POVM d Y 𝕜) :
    povmLogHellingerCGF ρ σ s M = Real.log (∑ y : Y, povmCGFTermZero ρ σ s M y) := by
  rw [povmLogHellingerCGF_def]; rfl

/-- A POVM `M` is *extremal* if every nontrivial convex decomposition `M = (1 - t) • M₁ + t • M₂`
(`t ∈ Set.Ioo (0 : ℝ) 1`) has `M₁ = M` and `M₂ = M`. -/
def IsExtremalPOVM (M : PaperLib.Matrix.POVM d Y 𝕜) : Prop :=
  ∀ (M₁ M₂ : PaperLib.Matrix.POVM d Y 𝕜) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1),
    M = POVM.mix M₁ M₂ (Set.Ioo_subset_Icc_self ht) → M₁ = M ∧ M₂ = M

/-- Definitional unfolding of `IsExtremalPOVM`. -/
theorem isExtremalPOVM_def (M : PaperLib.Matrix.POVM d Y 𝕜) :
    IsExtremalPOVM M =
      ∀ (M₁ M₂ : PaperLib.Matrix.POVM d Y 𝕜) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1),
        M = POVM.mix M₁ M₂ (Set.Ioo_subset_Icc_self ht) → M₁ = M ∧ M₂ = M := by rfl

/-- Elementwise characterization of `IsExtremalPOVM`. -/
theorem isExtremalPOVM_iff (M : PaperLib.Matrix.POVM d Y 𝕜) :
    IsExtremalPOVM M ↔
      ∀ (M₁ M₂ : PaperLib.Matrix.POVM d Y 𝕜) {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 →
        (∀ y, M y = (1 - t) • M₁ y + t • M₂ y) → M₁ = M ∧ M₂ = M := by
  refine ⟨fun h M₁ M₂ t ht hcomb ↦ h M₁ M₂ ht (DFunLike.ext _ _ fun y ↦ by
      rw [POVM.mix_apply, hcomb y]),
    fun h M₁ M₂ t ht heq ↦ h M₁ M₂ ht fun y ↦ ?_⟩
  have hy := congrArg (fun N : PaperLib.Matrix.POVM d Y 𝕜 ↦ N y) heq
  rwa [POVM.mix_apply] at hy

/-- Characterization of `IsExtremalPOVM` as extreme points of the POVM range. -/
theorem isExtremalPOVM_iff_mem_extremePoints (M : PaperLib.Matrix.POVM d Y 𝕜) :
    IsExtremalPOVM M ↔
      (M : Y → Matrix d d 𝕜) ∈ Set.extremePoints ℝ
        (Set.range (DFunLike.coe : PaperLib.Matrix.POVM d Y 𝕜 → (Y → Matrix d d 𝕜))) := by
  rw [mem_extremePoints_iff_forall_segment]
  refine ⟨fun h ↦ ⟨⟨M, rfl⟩, ?_⟩, fun ⟨_, h⟩ M₁ M₂ t ht heq ↦ ?_⟩
  · rintro _ ⟨M₁, rfl⟩ _ ⟨M₂, rfl⟩ ⟨a, b, ha, hb, hab, hcomb⟩
    rcases hb.eq_or_lt with rfl | hb_pos
    · rw [add_zero] at hab; subst hab; exact Or.inl (by simp [← hcomb])
    · rcases (show b ≤ 1 by linarith).eq_or_lt with rfl | hb_lt
      · have ha0 : a = 0 := by linarith
        subst ha0; exact Or.inr (by simp [← hcomb])
      · have hmix : M = POVM.mix M₁ M₂ (Set.Ioo_subset_Icc_self ⟨hb_pos, hb_lt⟩) :=
          DFunLike.ext _ _ fun y ↦ by
            rw [POVM.mix_apply, show 1 - b = a by linarith]; exact (congrFun hcomb y).symm
        exact Or.inl (congrArg DFunLike.coe (h M₁ M₂ ⟨hb_pos, hb_lt⟩ hmix).1)
  · have h12 := h (M₁ : Y → Matrix d d 𝕜) ⟨M₁, rfl⟩ (M₂ : Y → Matrix d d 𝕜) ⟨M₂, rfl⟩
      ⟨1 - t, t, sub_nonneg.mpr ht.2.le, ht.1.le, sub_add_cancel 1 t,
        funext fun y ↦ by
          have hy := congrArg (fun N : PaperLib.Matrix.POVM d Y 𝕜 ↦ N y) heq
          rw [POVM.mix_apply] at hy; exact hy.symm⟩
    have huniq : ∀ {A B : PaperLib.Matrix.POVM d Y 𝕜} {a b : ℝ}, 0 < b →
        (∀ y, a • A y + b • B y = M y) → a + b = 1 → A = M → B = M := by
      intro A B a b hb hcomb hab rfl
      refine DFunLike.ext _ _ fun y ↦ sub_eq_zero.mp
        ((smul_eq_zero.mp ?_).resolve_left hb.ne')
      have hy := hcomb y
      rw [show a = 1 - b by linarith] at hy
      calc b • (B y - A y)
          = (1 - b) • A y + b • B y - A y := by module
        _ = A y - A y := by rw [hy]
        _ = 0 := sub_self _
    rcases h12 with h1 | h2
    · have hM₁ : M₁ = M := DFunLike.coe_injective h1
      exact ⟨hM₁, huniq ht.1 (fun y ↦ by
        have hy := (congrArg (fun N : PaperLib.Matrix.POVM d Y 𝕜 ↦ N y) heq).symm
        rwa [POVM.mix_apply] at hy) (sub_add_cancel 1 t) hM₁⟩
    · have hM₂ : M₂ = M := DFunLike.coe_injective h2
      exact ⟨huniq (sub_pos.mpr ht.2) (fun y ↦ by
        have hy := (congrArg (fun N : PaperLib.Matrix.POVM d Y 𝕜 ↦ N y) heq).symm
        rw [POVM.mix_apply, add_comm] at hy; exact hy) (add_sub_cancel t 1) hM₂, hM₂⟩

/-- Every projection-valued measure (`M y * M y = M y`) is an extremal POVM. -/
theorem IsExtremalPOVM.of_mul_self_eq (M : PaperLib.Matrix.POVM d Y 𝕜)
    (hproj : ∀ y, M y * M y = M y) : IsExtremalPOVM M := by
  classical
  have h1P : ∀ z, 1 - M z = ∑ w ∈ Finset.univ.erase z, M w := fun z ↦ by
    have hsum := M.sum_coe_eq_one
    rw [← Finset.add_sum_erase Finset.univ (fun w ↦ M w) (Finset.mem_univ z)] at hsum
    exact (eq_sub_of_add_eq' hsum).symm
  have h1P_psd : ∀ z, (1 - M z).PosSemidef := fun z ↦ by
    rw [h1P z]; exact posSemidef_sum _ fun w _ ↦ M.posSemidef w
  have hhalf : ∀ (M₁ M₂ : PaperLib.Matrix.POVM d Y 𝕜) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1),
      M = POVM.mix M₁ M₂ (Set.Ioo_subset_Icc_self ht) → M₁ = M := by
    intro M₁ M₂ t ht hmix
    rw [Set.mem_Ioo] at ht
    have hfix : ∀ z, M z * M₁ z = M₁ z := fun z ↦ by
      have hmul0 : (1 - M z) * M z = 0 := by rw [sub_mul, one_mul, hproj z, sub_self]
      have hcombo : (1 - t) • M₁ z + t • M₂ z = M z := by
        have hy := (congrArg (fun N : PaperLib.Matrix.POVM d Y 𝕜 ↦ N z) hmix).symm
        rwa [POVM.mix_apply] at hy
      have htrz : RCLike.re ((1 - M z) * M₁ z).trace = 0 := by
        have hn1 : 0 ≤ RCLike.re ((1 - M z) * M₁ z).trace :=
          posSemidef_re_trace_mul_nonneg (h1P_psd z) (M₁.posSemidef z)
        have hn2 : 0 ≤ RCLike.re ((1 - M z) * M₂ z).trace :=
          posSemidef_re_trace_mul_nonneg (h1P_psd z) (M₂.posSemidef z)
        have hmat : (1 - t) • ((1 - M z) * M₁ z) +
            t • ((1 - M z) * M₂ z) = (1 - M z) * M z := by
          rw [← Matrix.mul_smul, ← Matrix.mul_smul, ← mul_add, hcombo]
        have hsum : (1 - t) * RCLike.re ((1 - M z) * M₁ z).trace +
            t * RCLike.re ((1 - M z) * M₂ z).trace = 0 := by
          have htr_mat := congrArg (fun X : Matrix d d 𝕜 ↦ RCLike.re X.trace) hmat
          rwa [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, map_add,
            RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul,
            RCLike.re_ofReal_mul, RCLike.re_ofReal_mul, hmul0, trace_zero, map_zero] at htr_mat
        nlinarith [sub_pos.mpr ht.2, ht.1]
      have h0 := posSemidef_mul_eq_zero_of_re_trace_mul_eq_zero (h1P_psd z) (M₁.posSemidef z) htrz
      rw [sub_mul, one_mul, sub_eq_zero] at h0; exact h0.symm
    refine DFunLike.ext _ _ fun y ↦ ?_
    have horth : ∀ z, z ≠ y → M y * M z = 0 := fun z hzy ↦ by
      have hsum0 : ∑ w ∈ Finset.univ.erase z, RCLike.re (M w * M z).trace = 0 := by
        rw [← map_sum, ← Matrix.trace_sum, ← Finset.sum_mul, ← h1P z, sub_mul, one_mul, hproj z,
          sub_self, trace_zero, map_zero]
      have hle : RCLike.re (M y * M z).trace ≤ 0 := hsum0 ▸
        Finset.single_le_sum (fun w _ ↦ posSemidef_re_trace_mul_nonneg (M.posSemidef w)
          (M.posSemidef z)) (Finset.mem_erase.mpr ⟨hzy.symm, Finset.mem_univ y⟩)
      exact posSemidef_mul_eq_zero_of_re_trace_mul_eq_zero (M.posSemidef y) (M.posSemidef z)
        (le_antisymm hle (posSemidef_re_trace_mul_nonneg (M.posSemidef y) (M.posSemidef z)))
    calc M₁ y = M y * M₁ y := (hfix y).symm
      _ = ∑ z : Y, if z = y then M y * M₁ z else 0 := by simp
      _ = ∑ z : Y, M y * M₁ z := Finset.sum_congr rfl fun z _ ↦ by
        by_cases hzy : z = y
        · simp [hzy]
        · rw [ite_eq_right hzy, ← hfix z, ← Matrix.mul_assoc, horth z hzy, zero_mul]
      _ = M y * ∑ z : Y, M₁ z := (Finset.mul_sum _ _ _).symm
      _ = M y := by rw [M₁.sum_coe_eq_one, mul_one]
  intro M₁ M₂ t ht hmix
  have ht' : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩
  refine ⟨hhalf M₁ M₂ ht hmix, hhalf M₂ M₁ ht' (DFunLike.ext _ _ fun y ↦ ?_)⟩
  have hy := congrArg (fun N : PaperLib.Matrix.POVM d Y 𝕜 ↦ N y) hmix
  simp only [POVM.mix_apply] at hy
  rw [POVM.mix_apply, hy, sub_sub_cancel, add_comm]

/-- **Linear independence of nonzero elements of an extremal POVM**. -/
theorem IsExtremalPOVM.linearIndependent_ne_zero {M : PaperLib.Matrix.POVM d Y 𝕜}
    (hM : IsExtremalPOVM M) :
    LinearIndependent ℝ (fun y : {y : Y // M y ≠ 0} ↦ M y.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hsum y
  let S : ℝ := ∑ z : {z : Y // M z ≠ 0}, |c z|
  let ε : ℝ := (2 * (1 + S))⁻¹
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun z (_ : z ∈ Finset.univ) ↦ abs_nonneg (c z)
  have hden : 0 < 2 * (1 + S) := by linarith
  have hε_pos : 0 < ε := inv_pos.mpr hden
  let coeff : Y → ℝ := fun z ↦ if hz : M z ≠ 0 then c ⟨z, hz⟩ else 0
  have hbound : ∀ z : Y, |ε * coeff z| ≤ 1 / 2 := fun z ↦ by
    by_cases hz : M z ≠ 0
    · have hcz : |c ⟨z, hz⟩| ≤ 1 + S := by
        linarith [Finset.single_le_sum (fun w (_ : w ∈ Finset.univ) ↦ abs_nonneg (c w))
          (Finset.mem_univ (⟨z, hz⟩ : _))]
      rw [abs_mul, abs_of_pos hε_pos]; dsimp only [coeff]; rw [dite_eq_left hz]
      calc ε * |c ⟨z, hz⟩| ≤ ε * (1 + S) := mul_le_mul_of_nonneg_left hcz hε_pos.le
        _ = 1 / 2 := by dsimp [ε]; field_simp [hden.ne']
    · dsimp only [coeff]; rw [dite_eq_right hz]; simp
  have hsum_coeff : ∑ z : Y, coeff z • M z = 0 := by
    have hsub : (∑ x ∈ Finset.univ.filter (fun z : Y ↦ M z ≠ 0), coeff x • M x) =
        ∑ z : {z : Y // M z ≠ 0}, c z • M z.1 :=
      (Finset.sum_subtype (Finset.univ.filter (fun z : Y ↦ M z ≠ 0))
        (fun z ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ z)))
        (fun z ↦ coeff z • M z)).trans
        (Finset.sum_congr rfl fun z _ ↦ by dsimp only [coeff]; rw [dite_eq_left z.2])
    have h1 : (∑ z : Y, coeff z • M z) =
        ∑ z : {z : Y // M z ≠ 0}, c z • M z.1 :=
      (Finset.sum_filter_of_ne (p := fun z : Y ↦ M z ≠ 0)
        (f := fun z ↦ coeff z • M z) (fun z _ hnz ↦ by_contra fun h0 ↦ hnz
          (by simp [coeff, not_not.mp h0]))).symm.trans hsub
    rw [h1, hsum]
  let M₁ : PaperLib.Matrix.POVM d Y 𝕜 :=
    { op := fun z ↦ (1 + ε * coeff z) • M z
      posSemidef := fun z ↦ (M.posSemidef z).smul (by linarith [(abs_le.mp (hbound z)).1])
      sum_eq_one := by
        simp only [add_smul, one_smul, Finset.sum_add_distrib, M.sum_coe_eq_one, mul_smul,
          ← Finset.smul_sum, hsum_coeff, smul_zero, add_zero] }
  let M₂ : PaperLib.Matrix.POVM d Y 𝕜 :=
    { op := fun z ↦ (1 - ε * coeff z) • M z
      posSemidef := fun z ↦ (M.posSemidef z).smul (by linarith [(abs_le.mp (hbound z)).2])
      sum_eq_one := by
        simp only [sub_smul, one_smul, Finset.sum_sub_distrib, M.sum_coe_eq_one, mul_smul,
          ← Finset.smul_sum, hsum_coeff, smul_zero, sub_zero] }
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmix : M = POVM.mix M₁ M₂ (Set.Ioo_subset_Icc_self hhalf) := by
    refine DFunLike.ext _ _ fun z ↦ ?_
    rw [POVM.mix_apply]
    change M z = (1 - (1 / 2 : ℝ)) • ((1 + ε * coeff z) • M z) +
      (1 / 2 : ℝ) • ((1 - ε * coeff z) • M z)
    rw [smul_smul, smul_smul, ← add_smul,
      show (1 - (1 / 2 : ℝ)) * (1 + ε * coeff z) + (1 / 2 : ℝ) * (1 - ε * coeff z) = 1 by ring,
      one_smul]
  have hy_eq : (1 + ε * coeff y.1) • M y.1 = M y.1 :=
    congrArg (fun N : PaperLib.Matrix.POVM d Y 𝕜 ↦ N y.1) (hM M₁ M₂ hhalf hmix).1
  have hsmul0 : (ε * coeff y.1) • M y.1 = 0 := by
    rw [add_smul, one_smul] at hy_eq; exact add_left_cancel (hy_eq.trans (add_zero _).symm)
  have hcoeff0 : coeff y.1 = 0 :=
    (mul_eq_zero.mp ((smul_eq_zero.mp hsmul0).resolve_right y.2)).resolve_left hε_pos.ne'
  dsimp only [coeff] at hcoeff0; rwa [dite_eq_left y.2] at hcoeff0

private noncomputable def selfAdjointToRealGridLin (n : ℕ) :
    selfAdjoint (Matrix (Fin n) (Fin n) 𝕜) →ₗ[ℝ] (Fin n × Fin n → ℝ) where
  toFun A p := if p.1 ≤ p.2 then RCLike.re (A.1 p.1 p.2) else RCLike.im (A.1 p.2 p.1)
  map_add' A B := by ext p; by_cases hp : p.1 ≤ p.2 <;> simp [hp]
  map_smul' r A := by ext p; by_cases hp : p.1 ≤ p.2 <;> simp [hp, RCLike.real_smul_eq_coe_mul]

private lemma selfAdjointToRealGridLin_injective (n : ℕ) :
    Function.Injective (selfAdjointToRealGridLin (𝕜 := 𝕜) n) := by
  rw [injective_iff_map_eq_zero]; intro A hA; ext i j
  have hij_re : ∀ a b : Fin n, a ≤ b → RCLike.re (A.1 a b) = 0 := fun a b hab ↦ by
    simpa [selfAdjointToRealGridLin, hab] using congrFun hA (a, b)
  have hij_im : ∀ a b : Fin n, a < b → RCLike.im (A.1 a b) = 0 := fun a b hab ↦ by
    simpa [selfAdjointToRealGridLin, not_le.mpr hab] using congrFun hA (b, a)
  have hadj : ∀ a b : Fin n, star (A.1 b a) = A.1 a b := fun a b ↦ by
    simpa using congr_fun (congr_fun A.2 a) b
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact RCLike.ext (by simpa using hij_re i j hij.le) (by simpa using hij_im i j hij)
  · exact RCLike.ext (by simpa using hij_re i i le_rfl)
      (by simpa using RCLike.conj_eq_iff_im.mp (by simpa using hadj i i))
  · have hji0 : A.1 j i = 0 :=
      RCLike.ext (by simpa using hij_re j i hij.le) (by simpa using hij_im j i hij)
    rw [← hadj i j, hji0, star_zero]; rfl

/-- **Sharp `(card d)^2` support bound for extremal POVMs**. -/
theorem IsExtremalPOVM.card_support_le_sq {M : PaperLib.Matrix.POVM d Y 𝕜} (hM : IsExtremalPOVM M) :
    Fintype.card {y : Y // M y ≠ 0} ≤ Fintype.card d * Fintype.card d := by
  let n : ℕ := Fintype.card d
  let e : d ≃ Fin n := Fintype.equivFin d
  let L : selfAdjoint (Matrix d d 𝕜) →ₗ[ℝ] (Fin n × Fin n → ℝ) :=
    { toFun := fun A ↦ selfAdjointToRealGridLin n
        ⟨A.1.submatrix e.symm e.symm, (isHermitian_submatrix_equiv e.symm).mpr A.2⟩
      map_add' := fun A B ↦ by
        have hcoe : (A + B).1 = A.1 + B.1 := rfl
        ext p; by_cases hp : p.1 ≤ p.2 <;> simp [selfAdjointToRealGridLin, hp, hcoe]
      map_smul' := fun r A ↦ by
        have hcoe : (r • A).1 = r • A.1 := rfl
        ext p; by_cases hp : p.1 ≤ p.2 <;>
          simp [selfAdjointToRealGridLin, hp, hcoe, RCLike.real_smul_eq_coe_mul] }
  have hL_inj : Function.Injective L := fun A B hAB ↦ Subtype.ext <|
    submatrix_injective e.symm.surjective e.symm.surjective
      (congrArg Subtype.val (selfAdjointToRealGridLin_injective n hAB))
  let valLin : selfAdjoint (Matrix d d 𝕜) →ₗ[ℝ] Matrix d d 𝕜 :=
    { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hli_sa : LinearIndependent ℝ
      (fun y : {y : Y // M y ≠ 0} ↦ (⟨M y.1, M.isHermitian y.1⟩ :
        selfAdjoint (Matrix d d 𝕜))) :=
    LinearIndependent.of_comp valLin hM.linearIndependent_ne_zero
  simpa [Module.finrank_fintype_fun_eq_card, n] using
    (hli_sa.map' L (LinearMap.ker_eq_bot.mpr hL_inj)).fintype_card_le_finrank

private lemma mem_convexHull_extremePoints_of_finrank_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∀ (n : ℕ) (F : Set E), IsCompact F → Convex ℝ F →
      Module.finrank ℝ (vectorSpan ℝ F) ≤ n →
      ∀ x ∈ F, x ∈ convexHull ℝ (F.extremePoints ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F hFc hFv hdim x hx
    by_cases hx_ext : x ∈ F.extremePoints ℝ
    · exact subset_convexHull _ _ hx_ext
    rw [mem_extremePoints_iff_forall_segment] at hx_ext; push Not at hx_ext
    obtain ⟨y₁, hy₁, y₂, hy₂, ⟨a, b, ha, hb, hab, htx⟩, hy₁ne, hy₂ne⟩ := hx_ext hx
    have ht0 : 0 < b := lt_of_le_of_ne hb fun hb0 ↦ by
      rw [← hb0, add_zero] at hab; rw [hab, one_smul, ← hb0, zero_smul, add_zero] at htx
      exact hy₁ne htx
    have ht1 : b < 1 := lt_of_le_of_ne (by linarith) fun hb1 ↦ by
      have ha0 : a = 0 := by linarith
      rw [ha0, zero_smul, zero_add, hb1, one_smul] at htx; exact hy₂ne htx
    rw [show a = 1 - b by linarith] at htx
    let v : E := y₂ - y₁
    have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
      rintro rfl; rw [← add_smul, sub_add_cancel, one_smul] at htx; exact hy₁ne htx))
    have hv_mem : v ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hy₂ hy₁
    let I : Set ℝ := {s : ℝ | x + s • v ∈ F}
    have hIc : IsClosed I :=
      hFc.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have hIb : Bornology.IsBounded I := by
      obtain ⟨R, hR⟩ := hFc.isBounded.subset_closedBall 0
      refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨(R + R) / ‖v‖, fun s hs ↦ ?_⟩
      have h3 : |s| * ‖v‖ ≤ R + R := by
        rw [← Real.norm_eq_abs, ← norm_smul, show s • v = (x + s • v) - x by abel]
        exact (norm_sub_le _ _).trans (add_le_add (by simpa using hR hs) (by simpa using hR hx))
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact (le_div_iff₀ hv_norm).mpr h3
    have hI_comp : IsCompact I := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hIc, hIb⟩
    have ht_neg : -b ∈ I :=
      show x + (-b) • v ∈ F from (by dsimp only [v]; rw [← htx]; module : x + (-b) • v = y₁) ▸ hy₁
    have ht_pos : 1 - b ∈ I :=
      show x + (1 - b) • v ∈ F from
        (by dsimp only [v]; rw [← htx]; module : x + (1 - b) • v = y₂) ▸ hy₂
    obtain ⟨s₁, hs₁_mem, hs₁_least⟩ := hI_comp.exists_isLeast ⟨-b, ht_neg⟩
    obtain ⟨s₂, hs₂_mem, hs₂_greatest⟩ := hI_comp.exists_isGreatest ⟨1 - b, ht_pos⟩
    have hs₁_lt : s₁ < 0 := (hs₁_least ht_neg).trans_lt (neg_lt_zero.mpr ht0)
    have hs₂_pos : 0 < s₂ := (sub_pos.mpr ht1).trans_le (hs₂_greatest ht_pos)
    have hstep : ∀ (u₀ w₀ : vectorSpan ℝ F),
        x + (u₀ : E) ∈ F → (∀ ε : ℝ, 0 < ε → x + ((u₀ : E) + ε • (w₀ : E)) ∉ F) →
        x + (u₀ : E) ∈ convexHull ℝ (F.extremePoints ℝ) := by
      intro u₀ w₀ hu₀_mem hw₀_out
      let V := vectorSpan ℝ F
      let F_V : Set V := {u : V | x + (u : E) ∈ F}
      have hFV_closed : IsClosed F_V :=
        hFc.isClosed.preimage (continuous_const.add continuous_subtype_val)
      have hFV_convex : Convex ℝ F_V := fun u₁ hu₁ u₂ hu₂ r s hr hs hrs ↦ by
        change x + ((r • u₁ + s • u₂ : V) : E) ∈ F
        have hcalc : x + ((r • u₁ + s • u₂ : V) : E) =
            r • (x + (u₁ : E)) + s • (x + (u₂ : E)) := by
          calc x + ((r • u₁ + s • u₂ : V) : E)
              = (r + s) • x + r • (u₁ : E) + s • (u₂ : E) := by
                rw [hrs, one_smul]; simp only [Submodule.coe_add, Submodule.coe_smul]; module
            _ = r • (x + (u₁ : E)) + s • (x + (u₂ : E)) := by module
        rw [hcalc]; exact hFv hu₁ hu₂ hr hs hrs
      have h0_mem : (0 : V) ∈ F_V := by simpa [F_V] using hx
      have hdir : (affineSpan ℝ F_V).direction = ⊤ := by
        rw [direction_affineSpan, vectorSpan_def, eq_top_iff]
        rintro ⟨u_val, hu⟩ -
        change u_val ∈ Submodule.span ℝ (F -ᵥ F) at hu
        induction hu using Submodule.span_induction with
        | mem z hz =>
          rcases hz with ⟨p, hp, q, hq, rfl⟩
          have hpV : (⟨p - x, vsub_mem_vectorSpan ℝ hp hx⟩ : V) ∈ F_V := by simp [F_V, hp]
          have hqV : (⟨q - x, vsub_mem_vectorSpan ℝ hq hx⟩ : V) ∈ F_V := by simp [F_V, hq]
          have hsub : (⟨p -ᵥ q, vsub_mem_vectorSpan ℝ hp hq⟩ : V) =
              (⟨p - x, vsub_mem_vectorSpan ℝ hp hx⟩ : V) -ᵥ
              (⟨q - x, vsub_mem_vectorSpan ℝ hq hx⟩ : V) := by ext; simp [vsub_eq_sub]
          change (⟨p -ᵥ q, _⟩ : V) ∈ _
          rw [hsub]
          exact Submodule.subset_span ⟨_, hpV, _, hqV, rfl⟩
        | zero => exact Submodule.zero_mem _
        | add _ _ _ _ ha' hb' => exact Submodule.add_mem _ ha' hb'
        | smul r _ _ ha' => exact Submodule.smul_mem _ r ha'
      have hspan_top : affineSpan ℝ F_V = ⊤ := eq_top_iff.mpr fun u _ ↦ by
        simpa using AffineSubspace.vadd_mem_of_mem_direction (hdir ▸ Submodule.mem_top (x := u))
          (subset_affineSpan ℝ F_V h0_mem)
      have hint_nonempty : (interior F_V).Nonempty :=
        hFV_convex.interior_nonempty_iff_affineSpan_eq_top.mpr hspan_top
      have hu₀_not_int : u₀ ∉ interior F_V := fun hu₀_int ↦ by
        have htend : ContinuousAt (fun ε : ℝ ↦ u₀ + ε • w₀) 0 :=
          (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
        have hnhds : (fun ε : ℝ ↦ u₀ + ε • w₀) ⁻¹' interior F_V ∈ 𝓝 (0 : ℝ) :=
          htend.preimage_mem_nhds (by simpa using mem_interior_iff_mem_nhds.mp hu₀_int)
        obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.nhds_basis_ball.mem_iff.mp hnhds
        have hmem : u₀ + (δ / 2) • w₀ ∈ F_V := interior_subset (hδ_ball (by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos)]
          exact half_lt_self hδ_pos))
        dsimp only [F_V] at hmem
        exact hw₀_out (δ / 2) (half_pos hδ_pos) hmem
      obtain ⟨l, hl⟩ := geometric_hahn_banach_point_open
        hFV_convex.interior isOpen_interior hu₀_not_int
      have hle_FV : ∀ u ∈ F_V, l u₀ ≤ l u := fun u hu ↦ by
        have hclos : closure (interior F_V) = F_V := by
          rw [hFV_convex.closure_interior_eq_closure_of_nonempty_interior hint_nonempty,
            hFV_closed.closure_eq]
        rw [← hclos] at hu
        exact (isClosed_le continuous_const l.continuous).closure_subset_iff.mpr
          (fun w hw ↦ (hl w hw).le) hu
      let F₁ : Set E := (fun u : V ↦ x + (u : E)) '' {u ∈ F_V | l u = l u₀}
      have hFV_comp : IsCompact F_V :=
        (Isometry.of_dist_eq (f := fun u : V ↦ x + (u : E)) fun a b ↦ by
          simp [dist_eq_norm]).isClosedEmbedding.isCompact_preimage hFc
      have hF₁_comp : IsCompact F₁ :=
        (hFV_comp.of_isClosed_subset
          (hFV_closed.inter (isClosed_singleton.preimage l.continuous)) (fun _ h ↦ h.1)).image
          (continuous_const.add continuous_subtype_val)
      have hF₁_conv : Convex ℝ F₁ := by
        rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ r s hr hs hrs
        refine ⟨r • u₁ + s • u₂, ⟨hFV_convex hu₁.1 hu₂.1 hr hs hrs, ?_⟩, ?_⟩
        · rw [map_add, map_smul, map_smul, hu₁.2, hu₂.2, smul_eq_mul, smul_eq_mul, ← add_mul,
            hrs, one_mul]
        · calc x + ((r • u₁ + s • u₂ : V) : E)
              = (r + s) • x + r • (u₁ : E) + s • (u₂ : E) := by
                rw [hrs, one_smul]; simp only [Submodule.coe_add, Submodule.coe_smul]; module
            _ = r • (x + (u₁ : E)) + s • (x + (u₂ : E)) := by module
      have hF₁_ext : IsExtreme ℝ F F₁ := by
        refine ⟨?_, ?_⟩
        · rintro y ⟨u, hu, rfl⟩; exact hu.1
        · rintro z₁ hz₁ z₂ hz₂ y ⟨u, hu, rfl⟩ ⟨r, s, hr0, hs0, hrs, hseg⟩
          let u₁ : V := ⟨z₁ - x, vsub_mem_vectorSpan ℝ hz₁ hx⟩
          let u₂ : V := ⟨z₂ - x, vsub_mem_vectorSpan ℝ hz₂ hx⟩
          have hu₁_FV : u₁ ∈ F_V := by simp [F_V, u₁, hz₁]
          have hu₂_FV : u₂ ∈ F_V := by simp [F_V, u₂, hz₂]
          have hu_eq : r • u₁ + s • u₂ = u := by
            ext; simp only [Submodule.coe_add, Submodule.coe_smul, u₁, u₂]
            rw [show r • (z₁ - x) + s • (z₂ - x) = (r • z₁ + s • z₂) - (r + s) • x by module,
              hrs, one_smul, hseg, add_sub_cancel_left]
          have hl_eq : r * l u₁ + s * l u₂ = l u₀ := by
            simpa [smul_eq_mul, hu.2] using congrArg l hu_eq
          have h1_le := hle_FV u₁ hu₁_FV
          have h2_le := hle_FV u₂ hu₂_FV
          refine ⟨u₁, ⟨hu₁_FV, ?_⟩, add_sub_cancel x z₁⟩
          by_contra hne
          have hlt := lt_of_le_of_ne h1_le (Ne.symm hne)
          linarith [mul_lt_mul_of_pos_left hlt hr0, mul_le_mul_of_nonneg_left h2_le hs0.le,
            show r * l u₀ + s * l u₀ = l u₀ by rw [← add_mul, hrs, one_mul]]
      have hF₁_dim : Module.finrank ℝ (vectorSpan ℝ F₁) < n := by
        have hsub_ker : vectorSpan ℝ F₁ ≤ (LinearMap.ker l.toLinearMap).map V.subtype := by
          rw [vectorSpan_def, Submodule.span_le]
          rintro z ⟨_, ⟨u₁, hu₁, rfl⟩, _, ⟨u₂, hu₂, rfl⟩, rfl⟩
          exact ⟨u₁ - u₂, by
            rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
              hu₁.2, hu₂.2, sub_self], by simp⟩
        obtain ⟨u_in, hu_in⟩ := hint_nonempty
        have hker_ne : LinearMap.ker l.toLinearMap ≠ ⊤ := fun htop ↦ by
          have hmem : u_in - u₀ ∈ LinearMap.ker l.toLinearMap := htop ▸ Submodule.mem_top
          rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero] at hmem
          exact (hl u_in hu_in).ne' hmem
        exact ((Submodule.finrank_mono hsub_ker).trans
          (Submodule.finrank_map_le V.subtype _)).trans_lt
          ((Submodule.finrank_lt hker_ne).trans_le hdim)
      exact convexHull_mono hF₁_ext.extremePoints_subset_extremePoints
        (ih _ hF₁_dim F₁ hF₁_comp hF₁_conv le_rfl (x + (u₀ : E)) ⟨u₀, ⟨hu₀_mem, rfl⟩, rfl⟩)
    have ha_conv : x + s₁ • v ∈ convexHull ℝ (F.extremePoints ℝ) := by
      refine hstep ⟨s₁ • v, Submodule.smul_mem _ s₁ hv_mem⟩ ⟨-v, Submodule.neg_mem _ hv_mem⟩
        hs₁_mem fun ε hε hmem ↦ ?_
      rw [show x + (s₁ • v + ε • -v) = x + (s₁ - ε) • v by module] at hmem
      linarith [hs₁_least hmem]
    have hb_conv : x + s₂ • v ∈ convexHull ℝ (F.extremePoints ℝ) := by
      refine hstep ⟨s₂ • v, Submodule.smul_mem _ s₂ hv_mem⟩ ⟨v, hv_mem⟩
        hs₂_mem fun ε hε hmem ↦ ?_
      rw [show x + (s₂ • v + ε • v) = x + (s₂ + ε) • v by module] at hmem
      linarith [hs₂_greatest hmem]
    let θ : ℝ := (-s₁) / (s₂ - s₁)
    have hden : 0 < s₂ - s₁ := by linarith
    have hx_combo : (1 - θ) • (x + s₁ • v) + θ • (x + s₂ • v) = x := by
      have hc2 : (1 - θ) * s₁ + θ * s₂ = 0 := by dsimp only [θ]; field_simp [hden.ne']; ring
      calc (1 - θ) • (x + s₁ • v) + θ • (x + s₂ • v)
          = ((1 - θ) + θ) • x + ((1 - θ) * s₁ + θ * s₂) • v := by module
        _ = x := by rw [sub_add_cancel, hc2, one_smul, zero_smul, add_zero]
    rw [← hx_combo]
    exact (convex_convexHull ℝ (F.extremePoints ℝ)) ha_conv hb_conv
      (by rw [sub_nonneg, div_le_one hden]; linarith)
      (div_nonneg (neg_nonneg.mpr hs₁_lt.le) hden.le) (sub_add_cancel 1 θ)

/-- **Krein–Milman–Carathéodory decomposition**: every POVM is a finite convex combination of
extremal POVMs. -/
theorem POVM.exists_convex_combination_extremal (M : PaperLib.Matrix.POVM d Y 𝕜) :
    ∃ (n : ℕ) (E : Fin n → PaperLib.Matrix.POVM d Y 𝕜) (w : Fin n → ℝ),
      (∀ i, IsExtremalPOVM (E i)) ∧ (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      (∀ y, M y = ∑ i, w i • E i y) := by
  open scoped Matrix.Norms.Elementwise in
  let K : Set (Y → Matrix d d 𝕜) :=
    Set.range (DFunLike.coe : PaperLib.Matrix.POVM d Y 𝕜 → (Y → Matrix d d 𝕜))
  have hKc : IsCompact K := by
    dsimp only [K]; rw [← Set.image_univ]; exact isCompact_univ.image continuous_induced_dom
  have hmem : (M : Y → Matrix d d 𝕜) ∈ convexHull ℝ (K.extremePoints ℝ) :=
    mem_convexHull_extremePoints_of_finrank_le (Module.finrank ℝ (vectorSpan ℝ K)) K
      hKc POVM.convex_range_coe le_rfl (M : Y → Matrix d d 𝕜) ⟨M, rfl⟩
  obtain ⟨ι, hfin, z, w, hz_range, _, hw_pos, hw_sum, hz_sum⟩ :=
    eq_pos_convex_span_of_mem_convexHull hmem
  let e := Fintype.equivFin ι
  have hlift : ∀ i : ι, ∃ N : PaperLib.Matrix.POVM d Y 𝕜,
      (N : Y → Matrix d d 𝕜) = z i ∧ IsExtremalPOVM N :=
    fun i ↦ by
      have hi_ext : z i ∈ K.extremePoints ℝ := hz_range ⟨i, rfl⟩
      obtain ⟨N, hN⟩ := extremePoints_subset hi_ext
      exact ⟨N, hN, (isExtremalPOVM_iff_mem_extremePoints N).mpr (hN ▸ hi_ext)⟩
  choose N hN_elem hN_ext using hlift
  refine ⟨Fintype.card ι, fun k ↦ N (e.symm k), fun k ↦ w (e.symm k),
    fun k ↦ hN_ext (e.symm k), fun k ↦ hw_pos (e.symm k),
    (Fintype.sum_equiv e.symm _ (fun i ↦ w i) (fun _ ↦ rfl)).trans hw_sum, fun y ↦ ?_⟩
  have hsum_y := congrFun hz_sum y
  simp only [Finset.sum_apply, Pi.smul_apply] at hsum_y; rw [← hsum_y]
  exact (Fintype.sum_equiv e.symm (fun k ↦ w (e.symm k) • N (e.symm k) y)
    (fun i ↦ w i • z i y) fun k ↦ by rw [← hN_elem (e.symm k)]).symm

private lemma sum_fin_eq_sum_support {A : Type*} [AddCommMonoid A]
    {N : ℕ} {P : Y → Prop} (ι : {y : Y // P y} → Fin N)
    (hι : Function.Injective ι) (f : Fin N → A) (g : Y → A)
    (hfg : ∀ y : {y : Y // P y}, f (ι y) = g y.1)
    (hf0 : ∀ k : Fin N, k ∉ Set.range ι → f k = 0)
    (hg0 : ∀ y : Y, ¬ P y → g y = 0) :
    ∑ k : Fin N, f k = ∑ y : Y, g y := by
  classical
  have hsub : Finset.univ.image ι ⊆ (Finset.univ : Finset (Fin N)) := Finset.subset_univ _
  rw [← Finset.sum_subset hsub (fun k _ hk ↦ hf0 k (by simpa using hk)),
    Finset.sum_image (fun a _ b _ hab ↦ hι hab)]
  simp_rw [hfg]
  rw [← Finset.sum_subtype (Finset.univ.filter P) (fun _ ↦ by simp)]
  exact Finset.sum_filter_of_ne fun y _ hgy ↦ by_contra fun hnP ↦ hgy (hg0 y hnP)

private lemma sum_prob_fin_eq {N : ℕ} {M : PaperLib.Matrix.POVM d Y 𝕜}
    {M' : PaperLib.Matrix.POVM d (Fin N) 𝕜} {ι : {y : Y // M y ≠ 0} → Fin N}
    (hι : Function.Injective ι)
    (helem_ι : ∀ y : {y : Y // M y ≠ 0}, M' (ι y) = M y.1)
    (helem_not : ∀ k, k ∉ Set.range ι → M' k = 0)
    (ρ σ : Matrix d d 𝕜) (F : ℝ → ℝ → ℝ) (hF0 : F 0 0 = 0) :
    ∑ k : Fin N, F (M'.prob ρ k) (M'.prob σ k) =
      ∑ y : Y, F (M.prob ρ y) (M.prob σ y) := by
  refine sum_fin_eq_sum_support ι hι _ _ (fun y ↦ ?_) (fun k hk ↦ ?_) (fun y hy ↦ ?_)
  · simp [PaperLib.Matrix.POVM.prob_def, helem_ι y]
  · simp [PaperLib.Matrix.POVM.prob_def, helem_not k hk, hF0]
  · simp [PaperLib.Matrix.POVM.prob_def, not_not.mp hy, hF0]

/-- **Extremal `(card d)^2` support embedding** into `Fin (Fintype.card d * Fintype.card d)`
preserving extremality and `povmLogHellingerCGF`. -/
theorem IsExtremalPOVM.exists_fin_sq_embedding {M : PaperLib.Matrix.POVM d Y 𝕜}
    (hM : IsExtremalPOVM M) :
    ∃ (M' : PaperLib.Matrix.POVM d (Fin (Fintype.card d * Fintype.card d)) 𝕜)
      (ι : {y : Y // M y ≠ 0} → Fin (Fintype.card d * Fintype.card d)),
      Function.Injective ι ∧ IsExtremalPOVM M' ∧
      (∀ y : {y : Y // M y ≠ 0}, M' (ι y) = M y.1) ∧
      (∀ k, k ∉ Set.range ι → M' k = 0) ∧
      (∀ (ρ σ : Matrix d d 𝕜) (s : ℝ),
        povmLogHellingerCGF ρ σ s M' = povmLogHellingerCGF ρ σ s M) := by
  classical
  let S := {y : Y // M y ≠ 0}
  let N := Fintype.card d * Fintype.card d
  have hcard : Fintype.card S ≤ N := hM.card_support_le_sq
  let eS := Fintype.equivFin S
  let ι : S → Fin N := fun y ↦ Fin.castLE hcard (eS y)
  have hι_inj : Function.Injective ι := (Fin.castLE_injective hcard).comp eS.injective
  let elem' : Fin N → Matrix d d 𝕜 := fun k ↦
    if hk : k.1 < Fintype.card S then M (eS.symm ⟨k.1, hk⟩).1 else 0
  have helem'_ι : ∀ y : S, elem' (ι y) = M y.1 := fun y ↦ by simp [elem', ι, (eS y).2]
  have helem'_not : ∀ k : Fin N, k ∉ Set.range ι → elem' k = 0 := fun k hk ↦ by
    have hlt : ¬ (k.1 < Fintype.card S) := fun h ↦
      hk ⟨eS.symm ⟨k.1, h⟩, Fin.ext (by simp [ι])⟩
    simp [elem', hlt]
  let M' : PaperLib.Matrix.POVM d (Fin N) 𝕜 :=
    { op := elem'
      posSemidef := fun k ↦ by
        by_cases hk : k.1 < Fintype.card S
        · simp only [elem', hk, ↓reduceDIte]; exact M.posSemidef _
        · simp only [elem', hk, ↓reduceDIte]; exact PosSemidef.zero
      sum_eq_one := by
        rw [sum_fin_eq_sum_support ι hι_inj elem' (fun y ↦ M y) helem'_ι helem'_not
          (fun y hy ↦ not_not.mp hy), M.sum_coe_eq_one] }
  have helem'_coe : ∀ k : Fin N, M' k = elem' k := fun _ ↦ rfl
  have hM'_ext : IsExtremalPOVM M' := by
    intro M₁' M₂' t ht hmix
    have ht' := Set.mem_Ioo.mp ht
    have hoff : ∀ k, k ∉ Set.range ι → M₁' k = 0 ∧ M₂' k = 0 := fun k hk ↦ by
      have hcomb : (1 - t) • M₁' k + t • M₂' k = 0 := by
        have := congrArg (fun X : PaperLib.Matrix.POVM d (Fin N) 𝕜 ↦ X k) hmix
        rw [helem'_coe k, helem'_not k hk, POVM.mix_apply] at this
        exact this.symm
      have htr : (1 - t) * RCLike.re (M₁' k).trace +
          t * RCLike.re (M₂' k).trace = 0 := by
        simpa [RCLike.real_smul_eq_coe_mul] using
          congrArg (fun X : Matrix d d 𝕜 ↦ RCLike.re X.trace) hcomb
      have hn1 : 0 ≤ RCLike.re (M₁' k).trace := POVM.re_trace_nonneg M₁' k
      have hn2 : 0 ≤ RCLike.re (M₂' k).trace := POVM.re_trace_nonneg M₂' k
      have h1 : RCLike.re (M₁' k).trace = 0 := by nlinarith [sub_pos.mpr ht'.2, ht'.1]
      have h2 : RCLike.re (M₂' k).trace = 0 := by nlinarith [sub_pos.mpr ht'.2, ht'.1]
      exact ⟨(M₁'.posSemidef k).re_trace_eq_zero_iff.mp h1,
        (M₂'.posSemidef k).re_trace_eq_zero_iff.mp h2⟩
    let pull : ∀ (M'' : PaperLib.Matrix.POVM d (Fin N) 𝕜),
        (∀ k, k ∉ Set.range ι → M'' k = 0) → PaperLib.Matrix.POVM d Y 𝕜 := fun M'' hM'' ↦
      let g : Y → Matrix d d 𝕜 := fun y ↦ if hy : M y ≠ 0 then M'' (ι ⟨y, hy⟩) else 0
      { op := g
        posSemidef := fun y ↦ by
          dsimp only [g]; split_ifs
          · exact M''.posSemidef _
          · exact PosSemidef.zero
        sum_eq_one := by
          rw [← sum_fin_eq_sum_support ι hι_inj (fun k ↦ M'' k) g (fun y ↦ by simp [g, y.2]) hM''
            (fun y hy ↦ by simp [g, hy]), M''.sum_coe_eq_one] }
    have hpull_apply : ∀ M'' hM'' y,
        pull M'' hM'' y = if hy : M y ≠ 0 then M'' (ι ⟨y, hy⟩) else 0 := fun _ _ _ ↦ rfl
    let M₁ := pull M₁' (fun k hk ↦ (hoff k hk).1)
    let M₂ := pull M₂' (fun k hk ↦ (hoff k hk).2)
    have hmix_pull : M = POVM.mix M₁ M₂ (Set.Ioo_subset_Icc_self ht) := by
      refine DFunLike.ext _ _ fun y ↦ ?_
      rw [POVM.mix_apply]
      dsimp only [M₁, M₂]
      rw [hpull_apply M₁' (fun k hk ↦ (hoff k hk).1) y,
        hpull_apply M₂' (fun k hk ↦ (hoff k hk).2) y]
      by_cases hy : M y ≠ 0
      · have hm := congrArg (fun X : PaperLib.Matrix.POVM d (Fin N) 𝕜 ↦ X (ι ⟨y, hy⟩)) hmix
        rw [POVM.mix_apply, helem'_coe, helem'_ι ⟨y, hy⟩] at hm
        rw [dite_eq_left hy, dite_eq_left hy, ← hm]
      · rw [dite_eq_right hy, dite_eq_right hy, smul_zero, smul_zero, add_zero]
        exact not_not.mp hy
    obtain ⟨hM₁, hM₂⟩ := hM M₁ M₂ ht hmix_pull
    refine ⟨DFunLike.ext _ _ fun k ↦ ?_, DFunLike.ext _ _ fun k ↦ ?_⟩
    · by_cases hk : k ∈ Set.range ι
      · rcases hk with ⟨y, rfl⟩
        simpa [M₁, pull, helem'_coe, helem'_ι y, y.2] using
          congrArg (fun X : PaperLib.Matrix.POVM d Y 𝕜 ↦ X y.1) hM₁
      · rw [helem'_coe k, (hoff k hk).1, helem'_not k hk]
    · by_cases hk : k ∈ Set.range ι
      · rcases hk with ⟨y, rfl⟩
        simpa [M₂, pull, helem'_coe, helem'_ι y, y.2] using
          congrArg (fun X : PaperLib.Matrix.POVM d Y 𝕜 ↦ X y.1) hM₂
      · rw [helem'_coe k, (hoff k hk).2, helem'_not k hk]
  refine ⟨M', ι, hι_inj, hM'_ext, helem'_ι, helem'_not, fun ρ σ s ↦ ?_⟩
  rw [povmLogHellingerCGF_def, povmLogHellingerCGF_def]; congr 1
  exact sum_prob_fin_eq hι_inj helem'_ι helem'_not ρ σ
    (fun p q ↦ if p = 0 then 0 else p ^ (1 - s) * q ^ s) (by simp)

private lemma prob_eq_sum {n : ℕ} {M : PaperLib.Matrix.POVM d Y 𝕜}
    {E : Fin n → PaperLib.Matrix.POVM d Y 𝕜} {w : Fin n → ℝ}
    (hM : ∀ y, M y = ∑ i, w i • E i y) (ρ : Matrix d d 𝕜) (y : Y) :
    M.prob ρ y = ∑ i, w i * (E i).prob ρ y := by
  simp only [PaperLib.Matrix.POVM.prob_def, hM, Finset.sum_mul, Matrix.trace_sum, map_sum,
    smul_mul_assoc, trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]

private lemma exists_mem_le_of_convex_combination {n : ℕ} (f w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    ∃ i₀ : Fin n, ∑ i, w i * f i ≤ f i₀ := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hw_sum
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ f
  refine ⟨i₀, ?_⟩
  calc ∑ i, w i * f i
      ≤ ∑ i, w i * f i₀ := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left ((Finset.le_sup' f (Finset.mem_univ i)).trans_eq hi₀) (hw i)
    _ = f i₀ := by rw [← Finset.sum_mul, hw_sum, one_mul]

private lemma exists_mem_ge_of_convex_combination {n : ℕ} (f w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    ∃ i₀ : Fin n, f i₀ ≤ ∑ i, w i * f i := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hw_sum
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ f
  refine ⟨i₀, ?_⟩
  calc f i₀
      = (∑ i, w i) * f i₀ := by rw [hw_sum, one_mul]
    _ ≤ ∑ i, w i * f i := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hi₀.symm.trans_le (Finset.inf'_le f (Finset.mem_univ i)))
            (hw i)

private lemma scalar_rpow_sum_le_of_nonpos {n : ℕ} {s : ℝ} (hs : s ≤ 0)
    (w p q : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpq_iff : ∀ i, p i = 0 ↔ q i = 0)
    (hp_sum : 0 < ∑ i, w i * p i) (hq_sum : 0 < ∑ i, w i * q i) :
    (∑ i, w i * p i) ^ (1 - s) * (∑ i, w i * q i) ^ s ≤
      ∑ i, w i * (if p i = 0 then 0 else p i ^ (1 - s) * q i ^ s) := by
  let term : Fin n → ℝ := fun i ↦ if p i = 0 then 0 else p i ^ (1 - s) * q i ^ s
  have hterm_nn : ∀ i, 0 ≤ term i := fun i ↦ by
    dsimp only [term]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (Real.rpow_nonneg (hp i) _) (Real.rpow_nonneg (hq i) _)
  rcases hs.eq_or_lt with rfl | hs_lt
  · rw [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with hpi
    · rw [hpi, mul_zero]
    · simp only [Real.rpow_one, Real.rpow_zero, mul_one, le_rfl]
  · have hr : 0 < 1 - s := by linarith
    have hpq : Real.HolderConjugate (1 - s) ((1 - s) / (-s)) :=
      ⟨by rw [inv_div]; field_simp [hr.ne', hs_lt.ne]; ring, hr, div_pos hr (neg_pos.mpr hs_lt)⟩
    let f : Fin n → ℝ := fun i ↦ (w i * term i) ^ (1 / (1 - s))
    let g : Fin n → ℝ := fun i ↦ (w i * q i) ^ (1 / ((1 - s) / (-s)))
    have hfg : ∀ i, w i * p i = f i * g i := fun i ↦ by
      dsimp only [f, g]
      by_cases hpi : p i = 0
      · have hqi := (hpq_iff i).mp hpi
        have ht0 : term i = 0 := ite_eq_left hpi
        simp [hpi, hqi, ht0, hr.ne']
      · have hqi_pos : 0 < q i := lt_of_le_of_ne (hq i) (Ne.symm (mt (hpq_iff i).mpr hpi))
        have hti : term i = p i ^ (1 - s) * q i ^ s := ite_eq_right hpi
        rw [hti, Real.mul_rpow (hw i)
            (mul_nonneg (Real.rpow_nonneg (hp i) _) (Real.rpow_nonneg (hq i) _)),
          Real.mul_rpow (Real.rpow_nonneg (hp i) _) (Real.rpow_nonneg (hq i) _),
          Real.mul_rpow (hw i) (hq i), ← Real.rpow_mul (hp i), ← Real.rpow_mul (hq i)]
        have he1 : (1 - s) * (1 / (1 - s)) = 1 := mul_one_div_cancel hr.ne'
        have he2 : s * (1 / (1 - s)) + 1 / ((1 - s) / (-s)) = 0 := by
          rw [one_div, one_div, inv_div]; field_simp [hr.ne', hs_lt.ne]; ring
        have he3 : 1 / (1 - s) + 1 / ((1 - s) / (-s)) = 1 := by
          simpa using hpq.inv_add_inv_eq_inv
        rw [he1, Real.rpow_one]
        calc w i * p i
            = w i ^ (1 / (1 - s) + 1 / ((1 - s) / (-s))) * p i * q i ^ (0 : ℝ) := by
              rw [he3, Real.rpow_one, Real.rpow_zero, mul_one]
          _ = (w i ^ (1 / (1 - s)) * w i ^ (1 / ((1 - s) / (-s)))) * p i *
                (q i ^ (s * (1 / (1 - s))) * q i ^ (1 / ((1 - s) / (-s)))) := by
              rw [← Real.rpow_add' (hw i) (by linarith), ← Real.rpow_add hqi_pos, he2]
          _ = _ := by ring
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) (f := f) (g := g) hpq
      (fun i _ ↦ Real.rpow_nonneg (mul_nonneg (hw i) (hterm_nn i)) _)
      (fun i _ ↦ Real.rpow_nonneg (mul_nonneg (hw i) (hq i)) _)
    set A : ℝ := ∑ i, w i * term i
    have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hterm_nn i)
    have hp_le : ∑ i, w i * p i ≤
        A ^ (1 / (1 - s)) * (∑ i, w i * q i) ^ (1 / ((1 - s) / (-s))) := by
      calc ∑ i, w i * p i
          = ∑ i, f i * g i := Finset.sum_congr rfl fun i _ ↦ hfg i
        _ ≤ (∑ i, f i ^ (1 - s)) ^ (1 / (1 - s)) *
              (∑ i, g i ^ ((1 - s) / (-s))) ^ (1 / ((1 - s) / (-s))) := hholder
        _ = A ^ (1 / (1 - s)) * (∑ i, w i * q i) ^ (1 / ((1 - s) / (-s))) := by
            congr 2
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              dsimp only [f]; rw [one_div]
              exact Real.rpow_inv_rpow (mul_nonneg (hw i) (hterm_nn i)) hr.ne'
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              dsimp only [g]; rw [one_div]
              exact Real.rpow_inv_rpow (mul_nonneg (hw i) (hq i))
                (div_pos hr (neg_pos.mpr hs_lt)).ne'
    have hpow : (∑ i, w i * p i) ^ (1 - s) ≤ A * (∑ i, w i * q i) ^ (-s) := by
      have h1 := Real.rpow_le_rpow hp_sum.le hp_le hr.le
      rw [Real.mul_rpow (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg hq_sum.le _),
        one_div, Real.rpow_inv_rpow hA_nn hr.ne', ← Real.rpow_mul hq_sum.le] at h1
      have he4 : (1 / ((1 - s) / (-s))) * (1 - s) = -s := by
        rw [one_div, inv_div]; field_simp [hr.ne', hs_lt.ne]
      rwa [he4] at h1
    calc (∑ i, w i * p i) ^ (1 - s) * (∑ i, w i * q i) ^ s
        ≤ (A * (∑ i, w i * q i) ^ (-s)) * (∑ i, w i * q i) ^ s :=
          mul_le_mul_of_nonneg_right hpow (Real.rpow_pos_of_pos hq_sum s).le
      _ = A * ((∑ i, w i * q i) ^ (-s) * (∑ i, w i * q i) ^ s) := by ring
      _ = A := by rw [← Real.rpow_add hq_sum, neg_add_cancel, Real.rpow_zero, mul_one]

private lemma scalar_sum_rpow_le_of_mem_Ioo {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (w p q : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpq_iff : ∀ i, p i = 0 ↔ q i = 0) :
    ∑ i, w i * (if p i = 0 then 0 else p i ^ (1 - s) * q i ^ s) ≤
      (∑ i, w i * p i) ^ (1 - s) * (∑ i, w i * q i) ^ s := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have hpq : Real.HolderConjugate (1 - s)⁻¹ s⁻¹ := ⟨by simp, inv_pos.mpr h1s, inv_pos.mpr hs0⟩
  let f : Fin n → ℝ := fun i ↦ (w i * p i) ^ (1 - s)
  let g : Fin n → ℝ := fun i ↦ (w i * q i) ^ s
  have hterm : ∀ i, w i * (if p i = 0 then 0 else p i ^ (1 - s) * q i ^ s) = f i * g i := fun i ↦ by
    dsimp only [f, g]
    by_cases hpi : p i = 0
    · simp [hpi, (hpq_iff i).mp hpi, h1s.ne', hs0.ne']
    · rw [ite_eq_right hpi, Real.mul_rpow (hw i) (hp i), Real.mul_rpow (hw i) (hq i)]
      calc w i * (p i ^ (1 - s) * q i ^ s)
          = w i ^ (1 - s + s) * (p i ^ (1 - s) * q i ^ s) := by rw [sub_add_cancel, Real.rpow_one]
        _ = (w i ^ (1 - s) * p i ^ (1 - s)) * (w i ^ s * q i ^ s) := by
            rw [Real.rpow_add' (hw i) (by linarith)]; ring
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) (f := f) (g := g) hpq
    (fun i _ ↦ Real.rpow_nonneg (mul_nonneg (hw i) (hp i)) _)
    (fun i _ ↦ Real.rpow_nonneg (mul_nonneg (hw i) (hq i)) _)
  calc ∑ i, w i * (if p i = 0 then 0 else p i ^ (1 - s) * q i ^ s)
      = ∑ i, f i * g i := Finset.sum_congr rfl fun i _ ↦ hterm i
    _ ≤ (∑ i, f i ^ (1 - s)⁻¹) ^ (1 / (1 - s)⁻¹) * (∑ i, g i ^ s⁻¹) ^ (1 / s⁻¹) := hholder
    _ = (∑ i, w i * p i) ^ (1 - s) * (∑ i, w i * q i) ^ s := by
        rw [one_div, one_div, inv_inv, inv_inv]; congr 2
        · exact Finset.sum_congr rfl fun i _ ↦ Real.rpow_rpow_inv (mul_nonneg (hw i) (hp i)) h1s.ne'
        · exact Finset.sum_congr rfl fun i _ ↦ Real.rpow_rpow_inv (mul_nonneg (hw i) (hq i)) hs0.ne'

private lemma povmCGFSum_convex_combination_le {ρ σ : Matrix d d 𝕜}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) {s : ℝ} (hs : s ≤ 0)
    {n : ℕ} (M : PaperLib.Matrix.POVM d Y 𝕜) (E : Fin n → PaperLib.Matrix.POVM d Y 𝕜)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hM : ∀ y, M y = ∑ i, w i • E i y) :
    ∑ y : Y, povmCGFTermZero ρ σ s M y ≤
      ∑ i : Fin n, w i * ∑ y : Y, povmCGFTermZero ρ σ s (E i) y := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  simp_rw [povmCGFTermZero, prob_eq_sum hM ρ y, prob_eq_sum hM σ y]
  by_cases hp0 : ∑ i, w i * (E i).prob ρ y = 0
  · rw [ite_eq_left hp0]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) ?_
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (Real.rpow_nonneg ((E i).prob_nonneg hρ.posSemidef y) _)
        (Real.rpow_nonneg ((E i).prob_nonneg hσ.posSemidef y) _)
  · have hpM : M.prob ρ y ≠ 0 := by rwa [prob_eq_sum hM ρ y]
    obtain ⟨hp_sum, hq_sum⟩ := prob_pos_pair hρ hσ M hpM
    rw [prob_eq_sum hM ρ y] at hp_sum
    rw [prob_eq_sum hM σ y] at hq_sum
    rw [ite_eq_right hp0]
    exact scalar_rpow_sum_le_of_nonpos hs w (fun i ↦ (E i).prob ρ y)
      (fun i ↦ (E i).prob σ y) hw
      (fun i ↦ (E i).prob_nonneg hρ.posSemidef y)
      (fun i ↦ (E i).prob_nonneg hσ.posSemidef y)
      (fun i ↦ by rw [POVM.prob_eq_zero_iff (E i) hρ y, POVM.prob_eq_zero_iff (E i) hσ y])
      hp_sum hq_sum

/-- Quasiconvexity of `M ↦ povmLogHellingerCGF ρ σ s M` under POVM mixtures for `s ≤ 0`. -/
theorem povmLogHellingerCGF_mix_le {ρ σ : Matrix d d 𝕜} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    {s : ℝ} (hs : s ≤ 0) (M₁ M₂ : PaperLib.Matrix.POVM d Y 𝕜)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    povmLogHellingerCGF ρ σ s (POVM.mix M₁ M₂ ht) ≤
      max (povmLogHellingerCGF ρ σ s M₁) (povmLogHellingerCGF ρ σ s M₂) := by
  rcases isEmpty_or_nonempty d with hd | hd
  · simp only [povmLogHellingerCGF_def, PaperLib.Matrix.POVM.prob_def,
      Subsingleton.elim (_ : Matrix d d 𝕜) 0, trace_zero, map_zero, ↓reduceIte,
      Finset.sum_const_zero, Real.log_zero, le_max_left]
  · simp_rw [povmLogHellingerCGF_eq_log_sum_zero ρ σ s]
    set Z₁ := ∑ y : Y, povmCGFTermZero ρ σ s M₁ y
    set Z₂ := ∑ y : Y, povmCGFTermZero ρ σ s M₂ y
    have hconv := povmCGFSum_convex_combination_le hρ hσ hs (POVM.mix M₁ M₂ ht)
      ![M₁, M₂] ![1 - t, t] (fun i ↦ by fin_cases i <;> simp [ht.1, ht.2])
      (fun y ↦ by simp [Fin.sum_univ_two])
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hconv
    have hsum_le : ∑ y : Y, povmCGFTermZero ρ σ s (POVM.mix M₁ M₂ ht) y ≤ max Z₁ Z₂ :=
      hconv.trans (by
        calc (1 - t) * Z₁ + t * Z₂
            ≤ (1 - t) * max Z₁ Z₂ + t * max Z₁ Z₂ :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht.2))
                (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1)
          _ = max Z₁ Z₂ := by ring)
    have hlog_le := Real.log_le_log (povmCGFSumZero_pos hρ hσ s (POVM.mix M₁ M₂ ht)) hsum_le
    rcases le_total Z₁ Z₂ with h12 | h21
    · rw [max_eq_right h12] at hlog_le; exact hlog_le.trans (le_max_right _ _)
    · rw [max_eq_left h21] at hlog_le; exact hlog_le.trans (le_max_left _ _)

/-- **Extremal `(card d)^2` reduction for `s ≤ 0`**: every POVM `M` is dominated in
`povmLogHellingerCGF ρ σ s` by an extremal POVM `M'` on `Fin (Fintype.card d * Fintype.card d)`. -/
theorem exists_extremal_fin_sq_ge_povmLogHellingerCGF {ρ σ : Matrix d d 𝕜}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) {s : ℝ} (hs : s ≤ 0) (M : PaperLib.Matrix.POVM d Y 𝕜) :
    ∃ M' : PaperLib.Matrix.POVM d (Fin (Fintype.card d * Fintype.card d)) 𝕜,
      IsExtremalPOVM M' ∧ povmLogHellingerCGF ρ σ s M ≤ povmLogHellingerCGF ρ σ s M' := by
  obtain ⟨n, E, w, hE_ext, hw_pos, hw_sum, hM_eq⟩ := POVM.exists_convex_combination_extremal M
  rcases isEmpty_or_nonempty d with hd | hd
  · have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hw_sum
    obtain ⟨M', _, _, hM'_ext, _, _, _⟩ := (hE_ext ⟨0, hn⟩).exists_fin_sq_embedding
    exact ⟨M', hM'_ext, by simp only [povmLogHellingerCGF_def, PaperLib.Matrix.POVM.prob_def,
      Subsingleton.elim (_ : Matrix d d 𝕜) 0, trace_zero, map_zero, ↓reduceIte,
      Finset.sum_const_zero, Real.log_zero, le_rfl]⟩
  · obtain ⟨i₀, hi₀⟩ := exists_mem_le_of_convex_combination
      (fun i : Fin n ↦ ∑ y : Y, povmCGFTermZero ρ σ s (E i) y) w (fun i ↦ (hw_pos i).le) hw_sum
    have hsum_le := (povmCGFSum_convex_combination_le hρ hσ hs M E w
      (fun i ↦ (hw_pos i).le) hM_eq).trans hi₀
    have hcgf_le : povmLogHellingerCGF ρ σ s M ≤ povmLogHellingerCGF ρ σ s (E i₀) := by
      rw [povmLogHellingerCGF_eq_log_sum_zero ρ σ s M,
        povmLogHellingerCGF_eq_log_sum_zero ρ σ s (E i₀)]
      exact Real.log_le_log (povmCGFSumZero_pos hρ hσ s M) hsum_le
    obtain ⟨M', _, _, hM'_ext, _, _, hcgf_eq⟩ := (hE_ext i₀).exists_fin_sq_embedding
    exact ⟨M', hM'_ext, hcgf_le.trans_eq (hcgf_eq ρ σ s).symm⟩

private lemma le_povmCGFSum_convex_combination {ρ σ : Matrix d d 𝕜}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {n : ℕ} (M : PaperLib.Matrix.POVM d Y 𝕜) (E : Fin n → PaperLib.Matrix.POVM d Y 𝕜)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hM : ∀ y, M y = ∑ i, w i • E i y) :
    ∑ i : Fin n, w i * ∑ y : Y, povmCGFTermZero ρ σ s (E i) y ≤
      ∑ y : Y, povmCGFTermZero ρ σ s M y := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rcases hs0.eq_or_lt with rfl | hs0_lt
  · have hterm : ∀ N : PaperLib.Matrix.POVM d Y 𝕜, povmCGFTermZero ρ σ 0 N y = N.prob ρ y :=
      fun N ↦ by
        by_cases hp0 : N.prob ρ y = 0
        · rw [povmCGFTermZero, ite_eq_left hp0, hp0]
        · rw [povmCGFTermZero, ite_eq_right hp0, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]
    simp_rw [hterm, prob_eq_sum hM ρ y, le_rfl]
  · rcases hs1.eq_or_lt with rfl | hs1_lt
    · have hterm : ∀ N : PaperLib.Matrix.POVM d Y 𝕜, povmCGFTermZero ρ σ 1 N y = N.prob σ y :=
        fun N ↦ by
          by_cases hp0 : N.prob ρ y = 0
          · rw [povmCGFTermZero, ite_eq_left hp0,
              POVM.prob_zero_of_eq_zero N σ ((POVM.prob_eq_zero_iff N hρ y).mp hp0)]
          · rw [povmCGFTermZero, ite_eq_right hp0, sub_self, Real.rpow_zero, Real.rpow_one, one_mul]
      simp_rw [hterm, prob_eq_sum hM σ y, le_rfl]
    · simp_rw [povmCGFTermZero, prob_eq_sum hM ρ y, prob_eq_sum hM σ y]
      have hle := scalar_sum_rpow_le_of_mem_Ioo hs0_lt hs1_lt w (fun i ↦ (E i).prob ρ y)
        (fun i ↦ (E i).prob σ y) hw
        (fun i ↦ (E i).prob_nonneg hρ.posSemidef y)
        (fun i ↦ (E i).prob_nonneg hσ.posSemidef y)
        (fun i ↦ by rw [POVM.prob_eq_zero_iff (E i) hρ y, POVM.prob_eq_zero_iff (E i) hσ y])
      refine hle.trans_eq ?_
      split_ifs with hp0
      · rw [hp0, Real.zero_rpow (sub_pos.mpr hs1_lt).ne', zero_mul]
      · rfl

private lemma convex_combination_le_povmLogHellingerCGF [Nonempty d] {ρ σ : Matrix d d 𝕜}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {n : ℕ} (M : PaperLib.Matrix.POVM d Y 𝕜) (E : Fin n → PaperLib.Matrix.POVM d Y 𝕜)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (hM : ∀ y, M y = ∑ i, w i • E i y) :
    ∑ i : Fin n, w i * povmLogHellingerCGF ρ σ s (E i) ≤ povmLogHellingerCGF ρ σ s M := by
  simp_rw [povmLogHellingerCGF_eq_log_sum_zero ρ σ s]
  set Z : PaperLib.Matrix.POVM d Y 𝕜 → ℝ := fun N ↦ ∑ y : Y, povmCGFTermZero ρ σ s N y
  have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (p := fun i ↦ Z (E i)) (fun i _ ↦ hw i) hw_sum
    (fun i _ ↦ povmCGFSumZero_pos hρ hσ s (E i))
  have hsum_pos : 0 < ∑ i : Fin n, w i * Z (E i) :=
    (convex_Ioi (0 : ℝ)).sum_mem (fun i _ ↦ hw i) hw_sum
      (fun i _ ↦ povmCGFSumZero_pos hρ hσ s (E i))
  have hlog_le := Real.log_le_log hsum_pos
    (le_povmCGFSum_convex_combination hρ hσ hs0 hs1 M E w hw hM)
  simpa [smul_eq_mul] using hjensen.trans hlog_le

/-- Concavity of `M ↦ povmLogHellingerCGF ρ σ s M` under POVM mixtures for `0 ≤ s ≤ 1`. -/
theorem le_povmLogHellingerCGF_mix {ρ σ : Matrix d d 𝕜} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (M₁ M₂ : PaperLib.Matrix.POVM d Y 𝕜)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * povmLogHellingerCGF ρ σ s M₁ + t * povmLogHellingerCGF ρ σ s M₂ ≤
      povmLogHellingerCGF ρ σ s (POVM.mix M₁ M₂ ht) := by
  rcases isEmpty_or_nonempty d with hd | hd
  · simp only [povmLogHellingerCGF_def, PaperLib.Matrix.POVM.prob_def,
      Subsingleton.elim (_ : Matrix d d 𝕜) 0, trace_zero, map_zero, ↓reduceIte,
      Finset.sum_const_zero, Real.log_zero, mul_zero, add_zero, le_rfl]
  · have hconv := convex_combination_le_povmLogHellingerCGF hρ hσ hs0 hs1 (POVM.mix M₁ M₂ ht)
      ![M₁, M₂] ![1 - t, t] (fun i ↦ by fin_cases i <;> simp [ht.1, ht.2])
      (by simp [Fin.sum_univ_two]) (fun y ↦ by simp [Fin.sum_univ_two])
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hconv
    exact hconv

/-- **Extremal `(card d)^2` reduction for `0 ≤ s ≤ 1`**: every POVM `M` bounds below by an
extremal POVM `M'` on `Fin (Fintype.card d * Fintype.card d)` in `povmLogHellingerCGF ρ σ s`. -/
theorem exists_extremal_fin_sq_le_povmLogHellingerCGF {ρ σ : Matrix d d 𝕜}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (M : PaperLib.Matrix.POVM d Y 𝕜) :
    ∃ M' : PaperLib.Matrix.POVM d (Fin (Fintype.card d * Fintype.card d)) 𝕜,
      IsExtremalPOVM M' ∧ povmLogHellingerCGF ρ σ s M' ≤ povmLogHellingerCGF ρ σ s M := by
  obtain ⟨n, E, w, hE_ext, hw_pos, hw_sum, hM_eq⟩ := POVM.exists_convex_combination_extremal M
  rcases isEmpty_or_nonempty d with hd | hd
  · have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hw_sum
    obtain ⟨M', _, _, hM'_ext, _, _, _⟩ := (hE_ext ⟨0, hn⟩).exists_fin_sq_embedding
    exact ⟨M', hM'_ext, by simp only [povmLogHellingerCGF_def, PaperLib.Matrix.POVM.prob_def,
      Subsingleton.elim (_ : Matrix d d 𝕜) 0, trace_zero, map_zero, ↓reduceIte,
      Finset.sum_const_zero, Real.log_zero, le_rfl]⟩
  · obtain ⟨i₀, hi₀⟩ := exists_mem_ge_of_convex_combination
      (fun i : Fin n ↦ povmLogHellingerCGF ρ σ s (E i)) w (fun i ↦ (hw_pos i).le) hw_sum
    have hcgf_le := hi₀.trans (convex_combination_le_povmLogHellingerCGF hρ hσ hs0 hs1 M E w
      (fun i ↦ (hw_pos i).le) hw_sum hM_eq)
    obtain ⟨M', _, _, hM'_ext, _, _, hcgf_eq⟩ := (hE_ext i₀).exists_fin_sq_embedding
    exact ⟨M', hM'_ext, (hcgf_eq ρ σ s).symm ▸ hcgf_le⟩

private lemma toReal_klDiv_outcomeMeasure_eq_sum_klFun [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {ρ σ : Matrix d d 𝕜} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hρ_dm : ρ.IsDensityMatrix) (hσ_dm : σ.IsDensityMatrix) (N : PaperLib.Matrix.POVM d Y 𝕜) :
    (klDiv (POVM.outcomeMeasure N ρ hρ_dm) (POVM.outcomeMeasure N σ hσ_dm)).toReal =
      ∑ y : Y, if N.prob σ y = 0 then 0
        else N.prob σ y * klFun (N.prob ρ y / N.prob σ y) := by
  have hzero : ∑ y : Y, (N.prob σ y - N.prob ρ y) = 0 := by
    rw [Finset.sum_sub_distrib, N.sum_prob_eq_one hσ_dm,
      N.sum_prob_eq_one hρ_dm, sub_self]
  calc (klDiv (POVM.outcomeMeasure N ρ hρ_dm) (POVM.outcomeMeasure N σ hσ_dm)).toReal
      = (∑ y : Y, if N.prob ρ y = 0 then 0
          else N.prob ρ y * Real.log (N.prob ρ y / N.prob σ y)) +
          ∑ y : Y, (N.prob σ y - N.prob ρ y) := by
        rw [POVM.klDiv_outcomeMeasure_eq hρ hσ hρ_dm hσ_dm N, hzero, add_zero]
    _ = ∑ y : Y, ((if N.prob ρ y = 0 then 0
          else N.prob ρ y * Real.log (N.prob ρ y / N.prob σ y)) +
          (N.prob σ y - N.prob ρ y)) := Finset.sum_add_distrib.symm
    _ = ∑ y : Y, if N.prob σ y = 0 then 0
          else N.prob σ y * klFun (N.prob ρ y / N.prob σ y) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hq0 : N.prob σ y = 0
        · have hp0 : N.prob ρ y = 0 :=
            POVM.prob_zero_of_eq_zero N ρ ((POVM.prob_eq_zero_iff N hσ y).mp hq0)
          rw [ite_eq_left hp0, ite_eq_left hq0, hp0, hq0, sub_self, add_zero]
        · have hp0 : N.prob ρ y ≠ 0 :=
            mt (POVM.prob_eq_zero_iff N hρ y).mp (mt (POVM.prob_eq_zero_iff N hσ y).mpr hq0)
          rw [ite_eq_right hp0, ite_eq_right hq0, klFun_apply]
          field_simp [hq0]; ring

private lemma scalar_klFun_perspective_sum_le {n : ℕ} (w p q : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hqp0 : ∀ i, q i = 0 → p i = 0) :
    (if ∑ i, w i * q i = 0 then 0
      else (∑ i, w i * q i) * klFun ((∑ i, w i * p i) / (∑ i, w i * q i))) ≤
      ∑ i, w i * (if q i = 0 then 0 else q i * klFun (p i / q i)) := by
  set pM := ∑ i, w i * p i
  set qM := ∑ i, w i * q i
  have hqM_nn : 0 ≤ qM := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hq i)
  by_cases hqM0 : qM = 0
  · rw [ite_eq_left hqM0]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) ?_
    by_cases hqi : q i = 0
    · rw [ite_eq_left hqi]
    · rw [ite_eq_right hqi]
      exact mul_nonneg (hq i) (klFun_nonneg (div_nonneg (hp i) (hq i)))
  · have hqM_pos : 0 < qM := lt_of_le_of_ne hqM_nn (Ne.symm hqM0)
    rw [ite_eq_right hqM0]
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ q i ≠ 0
    have hsum_q : ∑ i ∈ S, w i * q i = qM :=
      Finset.sum_filter_of_ne fun i _ hi ↦ by_contra fun hqi ↦ hi (by simp [not_not.mp hqi])
    have hsum_p : ∑ i ∈ S, w i * p i = pM :=
      Finset.sum_filter_of_ne fun i _ hi ↦
        by_contra fun hqi ↦ hi (by simp [hqp0 i (not_not.mp hqi)])
    have hjensen := convexOn_klFun.map_sum_le (t := S)
      (w := fun i ↦ (w i * q i) / qM) (p := fun i ↦ p i / q i)
      (fun i _ ↦ div_nonneg (mul_nonneg (hw i) (hq i)) hqM_pos.le)
      (by rw [← Finset.sum_div, hsum_q, div_self hqM_pos.ne'])
      (fun i _ ↦ div_nonneg (hp i) (hq i))
    have harg : (∑ i ∈ S, ((w i * q i) / qM) • (p i / q i)) = pM / qM := by
      simp only [smul_eq_mul]
      have hterm : ∀ i ∈ S, (w i * q i) / qM * (p i / q i) = (w i * p i) / qM := fun i hi ↦ by
        have hqi : q i ≠ 0 := (Finset.mem_filter.mp hi).2; field_simp [hqM_pos.ne', hqi]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, hsum_p]
    rw [harg] at hjensen
    have hmul := mul_le_mul_of_nonneg_left hjensen hqM_pos.le
    rw [Finset.mul_sum] at hmul
    refine hmul.trans_eq ?_
    have hterm_S : ∀ i ∈ S, qM * (((w i * q i) / qM) • klFun (p i / q i)) =
        w i * (if q i = 0 then 0 else q i * klFun (p i / q i)) := fun i hi ↦ by
      have hqi : q i ≠ 0 := (Finset.mem_filter.mp hi).2
      rw [ite_eq_right hqi, smul_eq_mul]; field_simp [hqM_pos.ne']
    rw [Finset.sum_congr rfl hterm_S]
    exact Finset.sum_filter_of_ne fun i _ hi ↦ by_contra fun hqi ↦ hi (by simp [not_not.mp hqi])

private lemma klDiv_outcomeMeasure_convex_combination_le [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {ρ σ : Matrix d d 𝕜} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hρ_dm : ρ.IsDensityMatrix) (hσ_dm : σ.IsDensityMatrix)
    {n : ℕ} (M : PaperLib.Matrix.POVM d Y 𝕜) (E : Fin n → PaperLib.Matrix.POVM d Y 𝕜)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hM : ∀ y, M y = ∑ i, w i • E i y) :
    (klDiv (POVM.outcomeMeasure M ρ hρ_dm) (POVM.outcomeMeasure M σ hσ_dm)).toReal ≤
      ∑ i : Fin n, w i *
        (klDiv (POVM.outcomeMeasure (E i) ρ hρ_dm)
          (POVM.outcomeMeasure (E i) σ hσ_dm)).toReal := by
  simp_rw [toReal_klDiv_outcomeMeasure_eq_sum_klFun hρ hσ hρ_dm hσ_dm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [prob_eq_sum hM ρ y, prob_eq_sum hM σ y]
  exact scalar_klFun_perspective_sum_le w (fun i ↦ (E i).prob ρ y)
    (fun i ↦ (E i).prob σ y) hw
    (fun i ↦ (E i).prob_nonneg hρ.posSemidef y)
    (fun i ↦ (E i).prob_nonneg hσ.posSemidef y)
    (fun i hqi ↦ POVM.prob_zero_of_eq_zero (E i) ρ ((POVM.prob_eq_zero_iff (E i) hσ y).mp hqi))

/-- Convexity of Born-rule Kullback–Leibler divergence under POVM mixtures. -/
theorem klDiv_outcomeMeasure_mix_le [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {ρ σ : Matrix d d 𝕜} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hρ_dm : ρ.IsDensityMatrix) (hσ_dm : σ.IsDensityMatrix)
    (M₁ M₂ : PaperLib.Matrix.POVM d Y 𝕜) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (klDiv (POVM.outcomeMeasure (POVM.mix M₁ M₂ ht) ρ hρ_dm)
        (POVM.outcomeMeasure (POVM.mix M₁ M₂ ht) σ hσ_dm)).toReal ≤
      (1 - t) * (klDiv (POVM.outcomeMeasure M₁ ρ hρ_dm) (POVM.outcomeMeasure M₁ σ hσ_dm)).toReal +
        t * (klDiv (POVM.outcomeMeasure M₂ ρ hρ_dm) (POVM.outcomeMeasure M₂ σ hσ_dm)).toReal := by
  have hconv := klDiv_outcomeMeasure_convex_combination_le hρ hσ hρ_dm hσ_dm (POVM.mix M₁ M₂ ht)
    ![M₁, M₂] ![1 - t, t] (fun i ↦ by fin_cases i <;> simp [ht.1, ht.2])
    (fun y ↦ by simp [Fin.sum_univ_two])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hconv
  exact hconv

/-- **Extremal `(card d)^2` reduction for KL divergence**: every POVM `M` is dominated in Born-rule
Kullback–Leibler divergence by an extremal POVM `M'` on `Fin (Fintype.card d * Fintype.card d)`. -/
theorem exists_extremal_fin_sq_ge_klDiv [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {ρ σ : Matrix d d 𝕜} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hρ_dm : ρ.IsDensityMatrix) (hσ_dm : σ.IsDensityMatrix)
    (M : PaperLib.Matrix.POVM d Y 𝕜) :
    ∃ M' : PaperLib.Matrix.POVM d (Fin (Fintype.card d * Fintype.card d)) 𝕜,
      IsExtremalPOVM M' ∧
        (klDiv (POVM.outcomeMeasure M ρ hρ_dm) (POVM.outcomeMeasure M σ hσ_dm)).toReal ≤
          (klDiv (POVM.outcomeMeasure M' ρ hρ_dm) (POVM.outcomeMeasure M' σ hσ_dm)).toReal := by
  obtain ⟨n, E, w, hE_ext, hw_pos, hw_sum, hM_eq⟩ := POVM.exists_convex_combination_extremal M
  obtain ⟨i₀, hi₀⟩ := exists_mem_le_of_convex_combination
    (fun i : Fin n ↦
      (klDiv (POVM.outcomeMeasure (E i) ρ hρ_dm) (POVM.outcomeMeasure (E i) σ hσ_dm)).toReal)
    w (fun i ↦ (hw_pos i).le) hw_sum
  have hkl_le := (klDiv_outcomeMeasure_convex_combination_le hρ hσ hρ_dm hσ_dm M E w
    (fun i ↦ (hw_pos i).le) hM_eq).trans hi₀
  obtain ⟨M', ι, hι_inj, hM'_ext, helem'_ι, helem'_not, _⟩ := (hE_ext i₀).exists_fin_sq_embedding
  have hkl_eq :
      (klDiv (POVM.outcomeMeasure M' ρ hρ_dm) (POVM.outcomeMeasure M' σ hσ_dm)).toReal =
      (klDiv (POVM.outcomeMeasure (E i₀) ρ hρ_dm)
        (POVM.outcomeMeasure (E i₀) σ hσ_dm)).toReal := by
    rw [POVM.klDiv_outcomeMeasure_eq hρ hσ hρ_dm hσ_dm M',
      POVM.klDiv_outcomeMeasure_eq hρ hσ hρ_dm hσ_dm (E i₀)]
    exact sum_prob_fin_eq hι_inj helem'_ι helem'_not ρ σ
      (fun p q ↦ if p = 0 then 0 else p * Real.log (p / q)) (by simp)
  exact ⟨M', hM'_ext, hkl_le.trans_eq hkl_eq.symm⟩

end ExtremalSupport

/-! ### Section 2: Non-Commuting Two-Level Qubit Witness -/

section Witnesses

/-- **Non-commuting qubit POVM witness** on `Fin 2` over `ℂ`. -/
theorem exists_qubit_noncommuting_povm_witness :
    ∃ (ρ σ : Matrix (Fin 2) (Fin 2) ℂ) (M : PaperLib.Matrix.POVM (Fin 2) (Fin 2) ℂ),
      ρ.PosDef ∧ ρ.IsDensityMatrix ∧ σ.PosDef ∧ σ.IsDensityMatrix ∧
      ρ * σ ≠ σ * ρ ∧ IsExtremalPOVM M ∧ (∀ y, M y * M y = M y) ∧
      M.prob ρ 0 = 3 / 4 ∧ M.prob ρ 1 = 1 / 4 ∧
      M.prob σ 0 = 1 / 2 ∧ M.prob σ 1 = 1 / 2 ∧
      M.prob σ 0 / M.prob ρ 0 = 2 / 3 ∧
      M.prob σ 1 / M.prob ρ 1 = 2 ∧
      povmLogHellingerCGF ρ σ (1 / 2) M < 0 := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(3 / 4 : ℂ), (1 / 4 : ℂ)]
  let σ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![(1 / 2 : ℂ), (1 / 4 : ℂ)], ![(1 / 4 : ℂ), (1 / 2 : ℂ)]]
  have hρ_pd : ρ.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [ρ]
  have hρ_dm : ρ.IsDensityMatrix :=
    isDensityMatrix_iff.mpr ⟨hρ_pd.posSemidef, by simp [ρ, Fin.sum_univ_two]; norm_num⟩
  have hσ_herm : σ.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [σ]
  have hσ_pd : σ.PosDef := PosDef.of_dotProduct_mulVec_pos hσ_herm fun x hx ↦ by
    have hns : ∀ z : ℂ, star z * z = (Complex.normSq z : ℂ) := fun z ↦ by
      simpa [Complex.normSq_eq_norm_sq] using Complex.conj_mul' z
    have hquad : star x ⬝ᵥ (σ *ᵥ x) =
        (((1 / 4 : ℝ) * (Complex.normSq (x 0) + Complex.normSq (x 1) +
          Complex.normSq (x 0 + x 1)) : ℝ) : ℂ) := by
      have h0 : star x ⬝ᵥ (σ *ᵥ x) =
          ((1 / 4 : ℝ) : ℂ) * (star (x 0) * x 0 + star (x 1) * x 1 +
            star (x 0 + x 1) * (x 0 + x 1)) := by
        simp [σ, dotProduct, mulVec, Fin.sum_univ_two]; ring
      rw [h0, hns (x 0), hns (x 1), hns (x 0 + x 1)]; push_cast; ring
    have hpos : 0 < (1 / 4 : ℝ) * (Complex.normSq (x 0) + Complex.normSq (x 1) +
        Complex.normSq (x 0 + x 1)) := by
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h; push Not at h; exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
      have h12 : 0 < Complex.normSq (x 0) + Complex.normSq (x 1) := by
        rcases hne with h0 | h1
        · linarith [Complex.normSq_pos.mpr h0, Complex.normSq_nonneg (x 1)]
        · linarith [Complex.normSq_nonneg (x 0), Complex.normSq_pos.mpr h1]
      linarith [Complex.normSq_nonneg (x 0 + x 1)]
    rw [hquad]; exact RCLike.ofReal_pos.mpr hpos
  have hσ_dm : σ.IsDensityMatrix :=
    isDensityMatrix_iff.mpr ⟨hσ_pd.posSemidef, by simp [σ]; norm_num⟩
  have hnc : ρ * σ ≠ σ * ρ := fun heq ↦ by
    have h01 := congr_fun (congr_fun heq 0) 1
    simp [ρ, σ, Matrix.mul_apply, Fin.sum_univ_two] at h01; norm_num at h01
  let M : PaperLib.Matrix.POVM (Fin 2) (Fin 2) ℂ :=
    { op := fun y ↦ if y = 0 then Matrix.diagonal ![1, 0] else Matrix.diagonal ![0, 1]
      posSemidef := fun y ↦ by
        fin_cases y <;> apply posSemidef_diagonal_iff.mpr <;> intro i <;> fin_cases i <;> simp
      sum_eq_one := by ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two] }
  have hproj : ∀ y : Fin 2, M y * M y = M y := fun y ↦ by
    fin_cases y <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [M]
  have hp0 : M.prob ρ 0 = 3 / 4 := by
    simp [PaperLib.Matrix.POVM.prob_def, M, ρ, trace, Fin.sum_univ_two]
  have hp1 : M.prob ρ 1 = 1 / 4 := by
    simp [PaperLib.Matrix.POVM.prob_def, M, ρ, trace, Fin.sum_univ_two]
  have hq0 : M.prob σ 0 = 1 / 2 := by
    simp [PaperLib.Matrix.POVM.prob_def, M, σ, trace, Fin.sum_univ_two]
  have hq1 : M.prob σ 1 = 1 / 2 := by
    simp [PaperLib.Matrix.POVM.prob_def, M, σ, trace, Fin.sum_univ_two]
  have hcgf : povmLogHellingerCGF ρ σ (1 / 2) M < 0 := by
    rw [povmLogHellingerCGF_def, Fin.sum_univ_two, hp0, hp1, hq0, hq1,
      ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
    have hsum_pos : 0 < (3 / 4 : ℝ) ^ (1 - 1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) +
        (1 / 4 : ℝ) ^ (1 - 1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by positivity
    have hsum_lt : (3 / 4 : ℝ) ^ (1 - 1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) +
        (1 / 4 : ℝ) ^ (1 - 1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) < 1 := by
      have h12 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
      rw [h12, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num)]
      have hs1 : Real.sqrt (3 / 4 * (1 / 2)) < 5 / 8 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hs2 : Real.sqrt (1 / 4 * (1 / 2)) < 3 / 8 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    exact Real.log_neg hsum_pos hsum_lt
  exact ⟨ρ, σ, M, hρ_pd, hρ_dm, hσ_pd, hσ_dm, hnc, IsExtremalPOVM.of_mul_self_eq M hproj,
    hproj, hp0, hp1, hq0, hq1, by rw [hq0, hp0]; norm_num, by rw [hq1, hp1]; norm_num, hcgf⟩

end Witnesses

end Matrix
