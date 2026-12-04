module

public import PaperLib.InformationTheory.Coding.Cazac.Basic
public import PaperLib.InformationTheory.Coding.ComplementaryCode.CodeSets
public import PaperLib.InformationTheory.Coding.ComplementaryCode.CorrelationBound
public import PaperLib.InformationTheory.Coding.ComplementaryCode.MultivariablePhase

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.Data.ZMod.Count

/-!
# Welch-Type Set-Size Upper Bounds and Boundary Sharpness for Symmetrical ZCCSs

This module proves the Welch-type set-size upper bound for unimodular symmetrical
Z-complementary code sets (`PaperLib.InformationTheory.IsSymmetricalZCCS`), bridges symmetrical
ZCCSs with type-I ZCCSs and complete complementary codes (`PaperLib.InformationTheory.IsTypeIZCCS`,
`PaperLib.InformationTheory.IsCCC`), and provides boundary sharpness witnesses:

1. **Periodic extension and splitting** (`PaperLib.InformationTheory.periodicExt`,
   `PaperLib.InformationTheory.sum_periodicCrossCorr_periodicExt`): extends length-$N$ complex rows
   to `ZMod N → ℂ` and splits ensemble periodic cross-correlation at lag $s$ into aperiodic
   matrix correlations at lags $s$ and $-(N - s)$.
2. **Structural bridges**: any unimodular symmetrical $(K, M, N, Z)$-ZCCS with $Z < N$ is a
   type-I $(K, M, Z + 1, N)$-ZCCS (`PaperLib.InformationTheory.IsSymmetricalZCCS.isTypeIZCCS`,
   `PaperLib.InformationTheory.IsSymmetricalZCCS.isOptimalTypeIZCCS_of_dvd`), and reduces to an
   $(M, N)$-CCC when $K = M$ and $Z = N - 1$
   (`PaperLib.InformationTheory.IsSymmetricalZCCS.isCCC_of_norm_eq_one`,
   `PaperLib.InformationTheory.IsSymmetricalZCCS.isCompleteComplementaryCode`).
3. **Welch-type set-size bound**
   (`PaperLib.InformationTheory.IsSymmetricalZCCS.card_le_of_norm_eq_one`):
   for $M, N \ge 1$ and $0 \le Z < N$, any unimodular symmetrical $(K, M, N, Z)$-ZCCS satisfies
   $$K \le M \left\lfloor \frac{N}{Z + 1} \right\rfloor \le
     \left\lfloor \frac{M N}{Z + 1} \right\rfloor,$$
   proved via discrete Wiener–Khinchin, Fourier inversion, and a degree-$Z$ Fejér–Toeplitz
   trigonometric polynomial barrier.
4. **Boundary sharpness**: `PaperLib.InformationTheory.unitGolayPair` at $Z = N = 2$ (`2 > 0`) and
   `PaperLib.InformationTheory.zccsDivisibilityCodes` over $\mathbb{Z}/6\mathbb{Z}$ at
   $Z = 2, N = 3$ (`3 > 2`).
-/

public section

open scoped BigOperators ZMod

namespace PaperLib.InformationTheory

/-! ### Periodic Extension and Cyclic-to-Aperiodic Correlation Splitting -/

section PeriodicBridge

/-- Periodic extension of a length-$N$ complex sequence `u : Fin N → ℂ` to `ZMod N → ℂ`. -/
def periodicExt {N : ℕ} [NeZero N] (u : Fin N → ℂ) (k : ZMod N) : ℂ :=
  u ⟨k.val, k.val_lt⟩

/-- Definitional formula for `PaperLib.InformationTheory.periodicExt`. -/
theorem periodicExt_def {N : ℕ} [NeZero N] (u : Fin N → ℂ) (k : ZMod N) :
    periodicExt u k = u ⟨k.val, k.val_lt⟩ := by
  rfl

/-- Pointwise evaluation of `PaperLib.InformationTheory.periodicExt`. -/
@[simp, grind =]
theorem periodicExt_apply {N : ℕ} [NeZero N] (u : Fin N → ℂ) (k : ZMod N) :
    periodicExt u k = u ⟨k.val, k.val_lt⟩ := by
  rfl

/-- Splitting identity expressing `PaperLib.ZMod.periodicCrossCorr` of periodically extended
sequences in terms of `PaperLib.InformationTheory.aperiodicCrossCorr`. -/
theorem periodicCrossCorr_periodicExt {N : ℕ} [NeZero N] (u v : Fin N → ℂ) (s : Fin N) :
    ZMod.periodicCrossCorr (periodicExt u) (periodicExt v) (s.1 : ZMod N) =
      if s.1 = 0 then aperiodicCrossCorr u v 0
      else aperiodicCrossCorr u v (-(s.1 : ℤ)) +
        aperiodicCrossCorr u v ((N - s.1 : ℕ) : ℤ) := by
  have hN : 0 < N := NeZero.pos N
  let f : ℕ → ℂ := fun k ↦
    if hk : k < N then u ⟨k, hk⟩ * star (v ⟨(k + s.1) % N, Nat.mod_lt _ hN⟩) else 0
  have hsum :
      (∑ k : ZMod N, periodicExt u k * star (periodicExt v (k + (s.1 : ZMod N)))) =
        ∑ k ∈ Finset.range N, f k := by
    have hz : ∀ k : ZMod N,
        periodicExt u k * star (periodicExt v (k + (s.1 : ZMod N))) = f k.val := fun k ↦ by
      dsimp only [f]
      rw [dite_eq_left k.val_lt, periodicExt_apply, periodicExt_apply]
      have hval : (k + (s.1 : ZMod N)).val = (k.val + s.1) % N := by
        rw [ZMod.val_add, ZMod.val_natCast_of_lt s.2]
      exact congrArg (u ⟨k.val, k.val_lt⟩ * star ·) (congrArg v (Fin.ext hval))
    rw [Finset.sum_congr rfl (fun k _ ↦ hz k), ZMod.sum_val_eq_sum_range]
  rw [ZMod.periodicCrossCorr_apply, hsum]
  rcases eq_or_ne s.1 0 with hs | hs
  · simp only [hs, ↓reduceIte, aperiodicCrossCorr_zero, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [f]
    rw [dite_eq_left k.2]
    simp only [hs, add_zero, Nat.mod_eq_of_lt k.2, Fin.eta]
  · simp only [hs, ↓reduceIte]
    conv_lhs =>
      rw [show N = (N - s.1) + s.1 from (Nat.sub_add_cancel s.2.le).symm, Finset.sum_range_add]
    congr 1
    · rw [aperiodicCrossCorr_of_neg u v (by omega),
        show (-(s.1 : ℤ)).natAbs = s.1 by omega, Finset.sum_fin_eq_sum_range,
        show Finset.range N = Finset.range ((N - s.1) + s.1) by congr 1; omega,
        Finset.sum_range_add]
      have htail : (∑ x ∈ Finset.range s.1,
          if hx : N - s.1 + x < N then
            if h : (N - s.1 + x) + s.1 < N then
              u ⟨N - s.1 + x, hx⟩ * star (v ⟨(N - s.1 + x) + s.1, h⟩)
            else 0
          else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          rw [Finset.mem_range] at hx
          rw [dite_eq_left (by omega), dite_eq_right (by omega)]
      rw [htail, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have his : i + s.1 < N := by omega
      simp only [f, show i < N by omega, his, ↓reduceDIte, Nat.mod_eq_of_lt his]
    · rw [aperiodicCrossCorr_of_nonneg u v (by omega),
        show ((N - s.1 : ℕ) : ℤ).natAbs = N - s.1 by omega, Finset.sum_fin_eq_sum_range,
        show Finset.range N = Finset.range (s.1 + (N - s.1)) by congr 1; omega,
        Finset.sum_range_add]
      have htail : (∑ x ∈ Finset.range (N - s.1),
          if hx : s.1 + x < N then
            if h : (s.1 + x) + (N - s.1) < N then
              u ⟨(s.1 + x) + (N - s.1), h⟩ * star (v ⟨s.1 + x, hx⟩)
            else 0
          else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          rw [Finset.mem_range] at hx
          rw [dite_eq_left (by omega), dite_eq_right (by omega)]
      rw [htail, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hiN : (N - s.1) + i < N := by omega
      have his : i + (N - s.1) < N := by omega
      have hmod : ((N - s.1) + i + s.1) % N = i := by
        rw [show (N - s.1) + i + s.1 = i + N * 1 by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      simp only [f, hiN, his, ↓reduceDIte]
      have hu_idx : (⟨(N - s.1) + i, hiN⟩ : Fin N) = ⟨i + (N - s.1), his⟩ :=
        Fin.ext (by dsimp; omega)
      have hv_idx : (⟨((N - s.1) + i + s.1) % N, Nat.mod_lt _ hN⟩ : Fin N) =
          ⟨i, by omega⟩ :=
        Fin.ext hmod
      rw [hu_idx, hv_idx]
      simp only [show i < N by omega, ↓reduceDIte]

/-- Sign-reversal identity
`codeCrossCorr C₁ C₂ (-τ) = PaperLib.Matrix.aperiodicCrossCorrSum C₁ C₂ τ`. -/
theorem codeCrossCorr_eq_aperiodicCrossCorrSum_neg {M N : ℕ}
    (C₁ C₂ : Matrix (Fin M) (Fin N) ℂ) (τ : ℤ) :
    codeCrossCorr C₁ C₂ (-τ) = Matrix.aperiodicCrossCorrSum C₁ C₂ τ := by
  rw [codeCrossCorr_apply, Matrix.aperiodicCrossCorrSum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [aperiodicCrossCorr_eq_sum_diffPairs, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  have heq : ((j₁ : ℤ) - (j₂ : ℤ) = -τ) ↔ ((j₂ : ℤ) = (j₁ : ℤ) + τ) := by omega
  simp_rw [heq]

/-- Ensemble periodic cross-correlation of periodically extended matrix rows decomposed into
`PaperLib.Matrix.aperiodicCrossCorrSum` at lags `s` and `-(N - s)`. -/
theorem sum_periodicCrossCorr_periodicExt {M N : ℕ} [NeZero N]
    (C₁ C₂ : Matrix (Fin M) (Fin N) ℂ) (s : Fin N) :
    ∑ i : Fin M,
        ZMod.periodicCrossCorr (periodicExt (C₁ i)) (periodicExt (C₂ i)) (s.1 : ZMod N) =
      if s.1 = 0 then Matrix.aperiodicCrossCorrSum C₁ C₂ 0
      else Matrix.aperiodicCrossCorrSum C₁ C₂ (s.1 : ℤ) +
        Matrix.aperiodicCrossCorrSum C₁ C₂ (-((N - s.1 : ℕ) : ℤ)) := by
  simp_rw [periodicCrossCorr_periodicExt]
  split_ifs with hs
  · have h0 := codeCrossCorr_eq_aperiodicCrossCorrSum_neg C₁ C₂ 0
    rwa [neg_zero, codeCrossCorr_apply] at h0
  · rw [Finset.sum_add_distrib]
    have h1 := codeCrossCorr_eq_aperiodicCrossCorrSum_neg C₁ C₂ (s.1 : ℤ)
    have h2 := codeCrossCorr_eq_aperiodicCrossCorrSum_neg C₁ C₂ (-((N - s.1 : ℕ) : ℤ))
    rw [codeCrossCorr_apply] at h1 h2
    rw [← h1, ← h2, neg_neg]

end PeriodicBridge

/-! ### Structural Bridges: Symmetrical ZCCS to Type-I ZCCS and CCC -/

section Bridges

/-- Any unimodular symmetrical $(K, M, N, Z)$-ZCCS with $Z < N$ is a type-I
$(K, M, Z + 1, N)$-ZCCS. -/
theorem IsSymmetricalZCCS.isTypeIZCCS {K M N Z : ℕ}
    {C : Fin K → Matrix (Fin M) (Fin N) ℂ} (hC : IsSymmetricalZCCS C Z)
    (hUnim : ∀ (k : Fin K) (i : Fin M) (j : Fin N), ‖C k i j‖ = 1) (hZN : Z < N) :
    IsTypeIZCCS K M (Z + 1) N C := by
  rw [isTypeIZCCS_def]
  refine ⟨fun s t ↦ ?_, fun s t τ hτ1 hτZ ↦ ?_⟩
  · rw [← neg_zero, codeCrossCorr_eq_aperiodicCrossCorrSum_neg]
    rcases eq_or_ne s t with rfl | hst
    · rw [← Matrix.aperiodicAutoCorrSum_apply,
        Matrix.aperiodicAutoCorrSum_zero_of_norm_eq_one (hUnim s), mul_comm, ite_eq_left rfl]
    · rw [ite_eq_right hst]
      exact hC.aperiodicCrossCorrSum_eq_zero hst (Finset.mem_insert_self 0 (symmZCZSet N Z))
  · rw [← neg_neg τ, codeCrossCorr_eq_aperiodicCrossCorrSum_neg]
    have habs : ((-τ).natAbs : ℤ) = |τ| := by rw [Int.natAbs_neg, Int.natCast_natAbs]
    have hmem : (-τ).natAbs ∈ symmZCZSet N Z := by
      rw [mem_symmZCZSet_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩
    rcases eq_or_ne s t with rfl | hst
    · rw [← Matrix.aperiodicAutoCorrSum_apply]; exact hC.aperiodicAutoCorrSum_eq_zero s hmem
    · exact hC.aperiodicCrossCorrSum_eq_zero hst (Finset.mem_insert_of_mem hmem)

/-- Any unimodular optimal symmetrical $(K, M, N, Z)$-ZCCS with $Z < N$ and $(Z + 1) \mid N$ is
also an optimal type-I $(K, M, Z + 1, N)$-ZCCS. -/
theorem IsSymmetricalZCCS.isOptimalTypeIZCCS_of_dvd {K M N Z : ℕ}
    {C : Fin K → Matrix (Fin M) (Fin N) ℂ} (hC : IsSymmetricalZCCS C Z)
    (hUnim : ∀ (k : Fin K) (i : Fin M) (j : Fin N), ‖C k i j‖ = 1)
    (hZN : Z < N) (hdvd : (Z + 1) ∣ N) (hopt : K = M * (N / (Z + 1))) :
    IsOptimalTypeIZCCS K M (Z + 1) N C :=
  PaperLib.InformationTheory.isOptimalTypeIZCCS_of_dvd (Nat.succ_pos Z) (by omega) hdvd
    (hC.isTypeIZCCS hUnim hZN) hopt

/-- Any unimodular symmetrical $(M, M, N, N - 1)$-ZCCS with $0 < N$ is an $(M, N)$-complete
complementary code (`PaperLib.InformationTheory.IsCCC`). -/
theorem IsSymmetricalZCCS.isCCC_of_norm_eq_one {M N : ℕ}
    {C : Fin M → Matrix (Fin M) (Fin N) ℂ} (hC : IsSymmetricalZCCS C (N - 1))
    (hUnim : ∀ (k : Fin M) (i : Fin M) (j : Fin N), ‖C k i j‖ = 1) (hN : 0 < N) :
    IsCCC C := by
  rw [isCCC_iff]
  intro k₁ k₂ τ
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [← Matrix.aperiodicAutoCorrSum_apply,
      Matrix.aperiodicAutoCorrSum_zero_of_norm_eq_one (hUnim k₁)]
  · have habs : (τ.natAbs : ℤ) = |τ| := Int.natCast_natAbs τ
    by_cases hlt : τ.natAbs < N
    · by_cases hτ0 : τ = 0
      · subst hτ0
        exact hC.aperiodicCrossCorrSum_eq_zero (fun h' ↦ h ⟨h', rfl⟩)
          (Finset.mem_insert_self 0 _)
      · have hmem : τ.natAbs ∈ symmZCZSet N (N - 1) := by
          rw [mem_symmZCZSet_iff]; exact Or.inl ⟨by omega, by omega, hlt⟩
        rcases eq_or_ne k₁ k₂ with rfl | hk
        · rw [← Matrix.aperiodicAutoCorrSum_apply]; exact hC.aperiodicAutoCorrSum_eq_zero k₁ hmem
        · exact hC.aperiodicCrossCorrSum_eq_zero hk (Finset.mem_insert_of_mem hmem)
    · exact Matrix.aperiodicCrossCorrSum_eq_zero_of_le (C k₁) (C k₂) (by omega)

/-- Every unimodular symmetrical $(M, M, N, N - 1)$-ZCCS with $0 < N$ is also an
`PaperLib.InformationTheory.IsCompleteComplementaryCode`. -/
theorem IsSymmetricalZCCS.isCompleteComplementaryCode {M N : ℕ}
    {C : Fin M → Matrix (Fin M) (Fin N) ℂ} (hC : IsSymmetricalZCCS C (N - 1))
    (hUnim : ∀ (k : Fin M) (i : Fin M) (j : Fin N), ‖C k i j‖ = 1) (hN : 0 < N) :
    IsCompleteComplementaryCode M M N C := by
  rw [isCompleteComplementaryCode_def]
  refine ⟨rfl, fun s t τ ↦ ?_⟩
  have hccc := isCCC_iff.mp (hC.isCCC_of_norm_eq_one hUnim hN) s t (-τ)
  rw [← neg_neg τ, codeCrossCorr_eq_aperiodicCrossCorrSum_neg, hccc]
  simp [mul_comm]

end Bridges

/-! ### Private Trigonometric, Fourier, and Periodic-Sum Helpers -/

section PrivateWelchHelpers

private lemma mul_star_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ : ℝ) : ℂ) ^ 2 := by
  change z * starRingEnd ℂ z = ((‖z‖ : ℝ) : ℂ) ^ 2
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

private lemma star_ofReal (x : ℝ) : star (x : ℂ) = (x : ℂ) :=
  Complex.conj_ofReal x

private lemma star_exp (z : ℂ) : star (Complex.exp z) = Complex.exp (star z) :=
  (Complex.exp_conj z).symm

private lemma star_stdAddChar {N : ℕ} [NeZero N] (a : ZMod N) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  have hnorm : ‖ZMod.stdAddChar a‖ = 1 := (ZMod.stdAddChar (N := N)).norm_apply a
  have hne : ZMod.stdAddChar a ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm
  apply mul_left_cancel₀ hne
  have h1 : ZMod.stdAddChar a * star (ZMod.stdAddChar a) = 1 := by
    rw [mul_star_eq_ofReal_norm_sq, hnorm]; simp
  rw [h1, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

private lemma sum_stdAddChar_mul_dft {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (k : ZMod N) :
    ∑ r : ZMod N, ZMod.stdAddChar (r * k) * (𝓕 f r) = (N : ℂ) * f k := by
  have hchar : ∀ r : ZMod N, ZMod.stdAddChar (r * k) * (𝓕 f r) =
      ZMod.stdAddChar (-(r * (-k))) • (𝓕 f r) := fun r ↦ by rw [smul_eq_mul, mul_neg, neg_neg]
  simp_rw [hchar, ← ZMod.dft_apply]
  simpa [smul_eq_mul] using congr_fun (ZMod.dft_dft f) (-k)

private lemma sum_periodicCrossCorr_periodicExt_eq_szccs {K M N Z : ℕ} [NeZero N]
    (hZN : Z < N) {C : Fin K → Matrix (Fin M) (Fin N) ℂ}
    (hUnim : ∀ (k : Fin K) (i : Fin M) (j : Fin N), ‖C k i j‖ = 1)
    (hSZCCS : IsSymmetricalZCCS C Z) (e e' : Fin K) (s : Fin N) (hs : s.1 ≤ Z) :
    ∑ l : Fin M,
        ZMod.periodicCrossCorr (periodicExt (C e l)) (periodicExt (C e' l)) (s.1 : ZMod N) =
      if e = e' ∧ s.1 = 0 then (M * N : ℂ) else 0 := by
  rw [sum_periodicCrossCorr_periodicExt]
  rcases eq_or_ne s.1 0 with hs0 | hs0
  · simp only [hs0, ↓reduceIte, and_true]
    split_ifs with hee'
    · subst hee'; rw [← Matrix.aperiodicAutoCorrSum_apply]
      exact Matrix.aperiodicAutoCorrSum_zero_of_norm_eq_one (hUnim e)
    · exact hSZCCS.aperiodicCrossCorrSum_eq_zero hee' (Finset.mem_insert_self 0 _)
  · rw [ite_eq_right hs0, ite_eq_right (fun h ↦ hs0 h.2)]
    have hmem1 : (s.1 : ℤ).natAbs ∈ symmZCZSet N Z := by
      rw [mem_symmZCZSet_iff]; exact Or.inl ⟨by omega, by omega, s.2⟩
    have hmem2 : (-((N - s.1 : ℕ) : ℤ)).natAbs ∈ symmZCZSet N Z := by
      rw [mem_symmZCZSet_iff]; exact Or.inr ⟨by omega, by omega, by omega⟩
    rcases eq_or_ne e e' with rfl | hee'
    · rw [← Matrix.aperiodicAutoCorrSum_apply, hSZCCS.aperiodicAutoCorrSum_eq_zero e hmem1,
        ← Matrix.aperiodicAutoCorrSum_apply, hSZCCS.aperiodicAutoCorrSum_eq_zero e hmem2, add_zero]
    · rw [hSZCCS.aperiodicCrossCorrSum_eq_zero hee' (Finset.mem_insert_of_mem hmem1),
        hSZCCS.aperiodicCrossCorrSum_eq_zero hee' (Finset.mem_insert_of_mem hmem2), add_zero]

private lemma sum_sin_mul_sin_eq_cos_mul_sum_sq (Z' : ℕ) :
    let θ : ℝ := Real.pi / (Z' + 2 : ℝ)
    let s : Fin (Z' + 1) → ℝ := fun k ↦ Real.sin ((k.1 + 1 : ℝ) * θ)
    (∑ j : Fin Z', s j.castSucc * s j.succ) = Real.cos θ * ∑ k : Fin (Z' + 1), s k ^ 2 := by
  intro θ s
  have hstep : ∀ k : Fin (Z' + 1), 2 * Real.cos θ * s k ^ 2 =
      s k * Real.sin ((k.1 + 2 : ℝ) * θ) + Real.sin ((k.1 : ℝ) * θ) * s k := fun k ↦ by
    dsimp only [s]
    rw [show (k.1 + 2 : ℝ) * θ = (k.1 + 1 : ℝ) * θ + θ by ring,
      show (k.1 : ℝ) * θ = (k.1 + 1 : ℝ) * θ - θ by ring, Real.sin_add, Real.sin_sub]
    ring
  have hsum_all : 2 * Real.cos θ * ∑ k : Fin (Z' + 1), s k ^ 2 =
      (∑ k : Fin (Z' + 1), s k * Real.sin ((k.1 + 2 : ℝ) * θ)) +
      (∑ k : Fin (Z' + 1), Real.sin ((k.1 : ℝ) * θ) * s k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hstep k
  have h1 : (∑ k : Fin (Z' + 1), s k * Real.sin ((k.1 + 2 : ℝ) * θ)) =
      ∑ j : Fin Z', s j.castSucc * s j.succ := by
    rw [Fin.sum_univ_castSucc]
    have hlast : Real.sin (((Fin.last Z').1 + 2 : ℝ) * θ) = 0 := by
      simp only [Fin.val_last, θ]; rw [mul_div_cancel₀ Real.pi (by positivity), Real.sin_pi]
    rw [hlast, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [s, Fin.val_castSucc, Fin.val_succ]; push_cast; ring_nf
  have h2 : (∑ k : Fin (Z' + 1), Real.sin ((k.1 : ℝ) * θ) * s k) =
      ∑ j : Fin Z', s j.castSucc * s j.succ := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, CharP.cast_eq_zero, zero_mul, Real.sin_zero, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [s, Fin.val_castSucc, Fin.val_succ]; push_cast; ring_nf
  rw [h1, h2] at hsum_all
  linarith

private noncomputable def trigTerm (φ : ℝ) (s : ℤ) : ℂ :=
  Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ))

private lemma trigTerm_add (φ : ℝ) (a b : ℤ) :
    trigTerm φ a * trigTerm φ b = trigTerm φ (a + b) := by
  rw [trigTerm, trigTerm, trigTerm, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma ofReal_cos_eq_trigTerm (φ : ℝ) :
    ((Real.cos φ : ℝ) : ℂ) = (1 / 2 : ℂ) * trigTerm φ 1 + (1 / 2 : ℂ) * trigTerm φ (-1) := by
  have h1 := Complex.exp_mul_I (φ : ℂ)
  have h2 := Complex.exp_mul_I (-(φ : ℂ))
  rw [Complex.cos_neg, Complex.sin_neg] at h2
  have e1 : trigTerm φ 1 = Complex.exp ((φ : ℂ) * Complex.I) := by
    dsimp [trigTerm]; congr 1; ring
  have e2 : trigTerm φ (-1) = Complex.exp (-(φ : ℂ) * Complex.I) := by
    dsimp [trigTerm]; congr 1; ring
  rw [e1, e2, Complex.ofReal_cos, show Complex.cos (φ : ℂ) =
    (Complex.exp ((φ : ℂ) * Complex.I) + Complex.exp (-(φ : ℂ) * Complex.I)) / 2 by
      rw [h1, h2]; ring]
  ring

private lemma sum_trigTerm_mul_eq_zero {N Z' L : ℕ} [NeZero N] (W : ZMod N → ℝ)
    (hW : ∀ s : ℕ, 1 ≤ s → s ≤ Z' + 1 →
      ∑ r : ZMod N, ZMod.stdAddChar (r * (s : ZMod N)) * (W r : ℂ) = 0)
    {s : ℤ} (hs1 : 1 ≤ s.natAbs) (hs2 : s.natAbs ≤ Z' + 1) :
    let φ : Fin N → ℝ := fun r ↦
      2 * Real.pi * (r.1 : ℝ) / (N : ℝ) - Real.pi * (L - 1 : ℝ) / (N : ℝ)
    ∑ r : Fin N, trigTerm (φ r) s * (W (r.1 : ZMod N) : ℂ) = 0 := by
  intro φ
  have hN : 0 < N := NeZero.pos N
  have hW_int : ∑ r : ZMod N, ZMod.stdAddChar (r * (s : ZMod N)) * (W r : ℂ) = 0 := by
    rcases le_or_gt 0 s with hnn | hneg
    · have hs_nat : s = (s.toNat : ℤ) := (Int.toNat_of_nonneg hnn).symm
      rw [hs_nat, Int.cast_natCast]
      exact hW s.toNat (by omega) (by omega)
    · have hneg' := congrArg star (hW (-s).toNat (by omega) (by omega))
      rw [star_zero, star_sum (R := ℂ)] at hneg'
      have hcongr : (∑ r : ZMod N, star (ZMod.stdAddChar (r * (((-s).toNat : ℕ) : ZMod N)) *
            (W r : ℂ))) =
          ∑ r : ZMod N, ZMod.stdAddChar (r * (s : ZMod N)) * (W r : ℂ) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [star_mul', star_ofReal, star_stdAddChar]
        have hs_eq : -(((-s).toNat : ℕ) : ℤ) = s := by omega
        have harg : -(r * (((-s).toNat : ℕ) : ZMod N)) = r * (s : ZMod N) := by
          calc -(r * (((-s).toNat : ℕ) : ZMod N))
              = r * (((-(((-s).toNat : ℕ) : ℤ) : ℤ) : ZMod N)) := by push_cast; ring
            _ = r * (s : ZMod N) := by rw [hs_eq]
        rw [harg]
      exact hcongr.symm.trans hneg'
  let pref : ℂ := Complex.exp (-Complex.I * (s : ℂ) * Real.pi * ((L - 1 : ℝ) : ℂ) / (N : ℂ))
  have hfactor : ∀ r : Fin N,
      trigTerm (φ r) s = pref * ZMod.stdAddChar ((r.1 : ZMod N) * (s : ZMod N)) := fun r ↦ by
    rw [show (r.1 : ZMod N) * (s : ZMod N) = (((r.1 : ℤ) * s : ℤ) : ZMod N) by push_cast; rfl,
      ZMod.stdAddChar_coe]
    dsimp only [trigTerm, pref, φ]; rw [← Complex.exp_add]
    congr 1; push_cast; field_simp [Nat.cast_ne_zero.mpr hN.ne']; ring
  simp_rw [hfactor, mul_assoc, ← Finset.mul_sum]
  have hz := ZMod.sum_val_eq_sum_range (n := N) (fun k : ℕ ↦
    ZMod.stdAddChar ((k : ZMod N) * (s : ZMod N)) * (W (k : ZMod N) : ℂ))
  rw [← Fin.sum_univ_eq_sum_range] at hz
  have hsum_zmod :
      (∑ r : Fin N, ZMod.stdAddChar ((r.1 : ZMod N) * (s : ZMod N)) * (W (r.1 : ZMod N) : ℂ)) =
        ∑ r : ZMod N, ZMod.stdAddChar (r * (s : ZMod N)) * (W r : ℂ) :=
    hz.symm.trans (Finset.sum_congr rfl fun r _ ↦ by simp only [ZMod.natCast_zmod_val])
  exact (congrArg (pref * ·) (hsum_zmod.trans hW_int)).trans (mul_zero pref)

private lemma sum_szccs_barrier_eq_zero {N Z' L : ℕ} [NeZero N] (W : ZMod N → ℝ)
    (hW : ∀ s : ℕ, 1 ≤ s → s ≤ Z' + 1 →
      ∑ r : ZMod N, ZMod.stdAddChar (r * (s : ZMod N)) * (W r : ℂ) = 0) :
    let θ : ℝ := Real.pi / (Z' + 2 : ℝ)
    let α : ℝ := Real.pi * (L + 1 : ℝ) / (N : ℝ)
    let s_vec : Fin (Z' + 1) → ℝ := fun k ↦ Real.sin ((k.1 + 1 : ℝ) * θ)
    let c₀ : ℝ := (Real.cos θ - Real.cos α) * ∑ k : Fin (Z' + 1), s_vec k ^ 2
    let Q : ℝ → ℝ := fun φ ↦
      (Real.cos φ - Real.cos α) *
        ‖∑ k : Fin (Z' + 1), (s_vec k : ℂ) * Complex.exp (Complex.I * (k.1 : ℝ) * φ)‖ ^ 2 - c₀
    let φ : Fin N → ℝ := fun r ↦
      2 * Real.pi * (r.1 : ℝ) / (N : ℝ) - Real.pi * (L - 1 : ℝ) / (N : ℝ)
    ∑ r : Fin N, Q (φ r) * W (r.1 : ZMod N) = 0 := by
  intro θ α s_vec c₀ Q φ
  have hQ_complex : ∀ x : ℝ, ((Q x : ℝ) : ℂ) =
      (∑ j : Fin (Z' + 1), ∑ k : Fin (Z' + 1), (s_vec j * s_vec k : ℂ) *
        ((1 / 2 : ℂ) * trigTerm x ((j.1 : ℤ) - (k.1 : ℤ) + 1) +
         (1 / 2 : ℂ) * trigTerm x ((j.1 : ℤ) - (k.1 : ℤ) - 1) -
         (Real.cos α : ℂ) * trigTerm x ((j.1 : ℤ) - (k.1 : ℤ)))) - (c₀ : ℂ) := by
    intro x
    have hnorm : ((‖∑ k : Fin (Z' + 1),
          (s_vec k : ℂ) * Complex.exp (Complex.I * (k.1 : ℝ) * x)‖ ^ 2 : ℝ) : ℂ) =
        ∑ j : Fin (Z' + 1), ∑ k : Fin (Z' + 1),
          (s_vec j * s_vec k : ℂ) * trigTerm x ((j.1 : ℤ) - (k.1 : ℤ)) := by
      rw [Complex.ofReal_pow, ← mul_star_eq_ofReal_norm_sq, star_sum (R := ℂ), Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [star_mul', star_ofReal, star_exp, star_mul', star_mul', star_ofReal, star_ofReal,
        show star Complex.I = -Complex.I from Complex.conj_I]
      have hexp : Complex.exp (Complex.I * (j.1 : ℝ) * x) *
          Complex.exp (-Complex.I * (k.1 : ℝ) * x) = trigTerm x ((j.1 : ℤ) - (k.1 : ℤ)) := by
        rw [← Complex.exp_add, trigTerm]; congr 1; push_cast; ring
      rw [← hexp]; push_cast; ring
    dsimp only [Q]
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sub, hnorm, ofReal_cos_eq_trigTerm,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have ha := trigTerm_add x 1 ((j.1 : ℤ) - (k.1 : ℤ))
    have hb := trigTerm_add x (-1) ((j.1 : ℤ) - (k.1 : ℤ))
    rw [show (1 : ℤ) + ((j.1 : ℤ) - (k.1 : ℤ)) = (j.1 : ℤ) - (k.1 : ℤ) + 1 by ring] at ha
    rw [show (-1 : ℤ) + ((j.1 : ℤ) - (k.1 : ℤ)) = (j.1 : ℤ) - (k.1 : ℤ) - 1 by ring] at hb
    calc (((1 / 2 : ℂ) * trigTerm x 1 + (1 / 2 : ℂ) * trigTerm x (-1)) - (Real.cos α : ℂ)) *
          ((s_vec j * s_vec k : ℂ) * trigTerm x ((j.1 : ℤ) - (k.1 : ℤ)))
        = (s_vec j * s_vec k : ℂ) *
            ((1 / 2 : ℂ) * (trigTerm x 1 * trigTerm x ((j.1 : ℤ) - (k.1 : ℤ))) +
             (1 / 2 : ℂ) * (trigTerm x (-1) * trigTerm x ((j.1 : ℤ) - (k.1 : ℤ))) -
             (Real.cos α : ℂ) * trigTerm x ((j.1 : ℤ) - (k.1 : ℤ))) := by ring
      _ = _ := by rw [ha, hb]
  let S : ℤ → ℂ := fun s ↦ ∑ r : Fin N, trigTerm (φ r) s * (W (r.1 : ZMod N) : ℂ)
  have hS_eval : ∀ s : ℤ, s.natAbs ≤ Z' + 1 → S s = if s = 0 then S 0 else 0 := fun s hs ↦ by
    split_ifs with hs0
    · rw [hs0]
    · exact sum_trigTerm_mul_eq_zero W hW (by omega) hs
  have hsum_c : (∑ r : Fin N, ((Q (φ r) : ℝ) : ℂ) * (W (r.1 : ZMod N) : ℂ)) = 0 := by
    simp_rw [hQ_complex, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    have hswap1 :
        (∑ x : Fin N, ∑ j : Fin (Z' + 1), ∑ k : Fin (Z' + 1), (s_vec j * s_vec k : ℂ) *
            ((1 / 2 : ℂ) * trigTerm (φ x) ((j.1 : ℤ) - (k.1 : ℤ) + 1) +
             (1 / 2 : ℂ) * trigTerm (φ x) ((j.1 : ℤ) - (k.1 : ℤ) - 1) -
             (Real.cos α : ℂ) * trigTerm (φ x) ((j.1 : ℤ) - (k.1 : ℤ))) *
            (W (x.1 : ZMod N) : ℂ)) =
        ∑ j : Fin (Z' + 1), ∑ k : Fin (Z' + 1), (s_vec j * s_vec k : ℂ) *
          ((1 / 2 : ℂ) * S ((j.1 : ℤ) - (k.1 : ℤ) + 1) +
           (1 / 2 : ℂ) * S ((j.1 : ℤ) - (k.1 : ℤ) - 1) -
           (Real.cos α : ℂ) * S ((j.1 : ℤ) - (k.1 : ℤ))) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hpt : ∀ x : Fin N,
          (s_vec j * s_vec k : ℂ) *
            ((1 / 2 : ℂ) * trigTerm (φ x) ((j.1 : ℤ) - (k.1 : ℤ) + 1) +
             (1 / 2 : ℂ) * trigTerm (φ x) ((j.1 : ℤ) - (k.1 : ℤ) - 1) -
             (Real.cos α : ℂ) * trigTerm (φ x) ((j.1 : ℤ) - (k.1 : ℤ))) *
            (W (x.1 : ZMod N) : ℂ) =
          (s_vec j * s_vec k : ℂ) *
            ((1 / 2 : ℂ) * (trigTerm (φ x) ((j.1 : ℤ) - (k.1 : ℤ) + 1) * (W (x.1 : ZMod N) : ℂ)) +
             (1 / 2 : ℂ) * (trigTerm (φ x) ((j.1 : ℤ) - (k.1 : ℤ) - 1) * (W (x.1 : ZMod N) : ℂ)) -
             (Real.cos α : ℂ) * (trigTerm (φ x) ((j.1 : ℤ) - (k.1 : ℤ)) *
               (W (x.1 : ZMod N) : ℂ))) := fun x ↦ by ring
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      rfl
    have hS0_eq : (∑ r : Fin N, (c₀ : ℂ) * (W (r.1 : ZMod N) : ℂ)) = (c₀ : ℂ) * S 0 := by
      rw [← Finset.mul_sum]
      exact congrArg ((c₀ : ℂ) * ·) (Finset.sum_congr rfl fun r _ ↦ by simp [trigTerm])
    have hterm_jk : ∀ j k : Fin (Z' + 1), (s_vec j * s_vec k : ℂ) *
          ((1 / 2 : ℂ) * S ((j.1 : ℤ) - (k.1 : ℤ) + 1) +
           (1 / 2 : ℂ) * S ((j.1 : ℤ) - (k.1 : ℤ) - 1) -
           (Real.cos α : ℂ) * S ((j.1 : ℤ) - (k.1 : ℤ))) =
        ((1 / 2 : ℂ) * (if (j.1 : ℤ) - (k.1 : ℤ) + 1 = 0 then (s_vec j * s_vec k : ℂ) else 0) +
         (1 / 2 : ℂ) * (if (j.1 : ℤ) - (k.1 : ℤ) - 1 = 0 then (s_vec j * s_vec k : ℂ) else 0) -
         (Real.cos α : ℂ) * (if (j.1 : ℤ) - (k.1 : ℤ) = 0 then (s_vec j * s_vec k : ℂ) else 0)) *
          S 0 := fun j k ↦ by
      rw [hS_eval ((j.1 : ℤ) - (k.1 : ℤ) + 1) (by omega),
        hS_eval ((j.1 : ℤ) - (k.1 : ℤ) - 1) (by omega),
        hS_eval ((j.1 : ℤ) - (k.1 : ℤ)) (by omega)]
      split_ifs <;> ring
    have hplus1 : (∑ j : Fin (Z' + 1), ∑ k : Fin (Z' + 1),
          if (j.1 : ℤ) - (k.1 : ℤ) + 1 = 0 then (s_vec j * s_vec k : ℂ) else 0) =
        ∑ j : Fin Z', (s_vec j.castSucc * s_vec j.succ : ℂ) := by
      rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun k _ ↦ ite_eq_right
        (fun h ↦ by simp only [Fin.val_last] at h; omega)), add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j.succ]
      · exact ite_eq_left (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
      · exact fun k _ hk ↦ ite_eq_right (fun h ↦ hk (Fin.ext (by
          simp only [Fin.val_castSucc] at h; simp only [Fin.val_succ]; omega)))
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hminus1 : (∑ j : Fin (Z' + 1), ∑ k : Fin (Z' + 1),
          if (j.1 : ℤ) - (k.1 : ℤ) - 1 = 0 then (s_vec j * s_vec k : ℂ) else 0) =
        ∑ j : Fin Z', (s_vec j.castSucc * s_vec j.succ : ℂ) := by
      rw [Fin.sum_univ_succ, Finset.sum_eq_zero (fun k _ ↦ ite_eq_right
        (fun h ↦ by simp only [Fin.val_zero] at h; omega)), zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j.castSucc]
      · rw [ite_eq_left (by simp only [Fin.val_succ, Fin.val_castSucc]; omega), mul_comm]
      · exact fun k _ hk ↦ ite_eq_right (fun h ↦ hk (Fin.ext (by
          simp only [Fin.val_succ] at h; simp only [Fin.val_castSucc]; omega)))
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hdiag : (∑ j : Fin (Z' + 1), ∑ k : Fin (Z' + 1),
          if (j.1 : ℤ) - (k.1 : ℤ) = 0 then (s_vec j * s_vec k : ℂ) else 0) =
        ∑ k : Fin (Z' + 1), (s_vec k ^ 2 : ℂ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp [sq]
      · exact fun k _ hk ↦ ite_eq_right (fun h ↦ hk (Fin.ext (by omega)))
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hreduce :
        (∑ j : Fin (Z' + 1), ∑ k : Fin (Z' + 1), (s_vec j * s_vec k : ℂ) *
          ((1 / 2 : ℂ) * S ((j.1 : ℤ) - (k.1 : ℤ) + 1) +
           (1 / 2 : ℂ) * S ((j.1 : ℤ) - (k.1 : ℤ) - 1) -
           (Real.cos α : ℂ) * S ((j.1 : ℤ) - (k.1 : ℤ)))) =
        (((∑ j : Fin Z', s_vec j.castSucc * s_vec j.succ) -
          Real.cos α * ∑ k : Fin (Z' + 1), s_vec k ^ 2 : ℝ) : ℂ) * S 0 := by
      simp_rw [hterm_jk, ← Finset.sum_mul]
      congr 1
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hplus1, hminus1, hdiag]; push_cast; ring
    rw [hswap1, hS0_eq, hreduce, ← sub_mul]
    have hcheb := congrArg Complex.ofReal (sum_sin_mul_sin_eq_cos_mul_sum_sq Z')
    have hcoeff : (((∑ j : Fin Z', s_vec j.castSucc * s_vec j.succ) -
        Real.cos α * ∑ k : Fin (Z' + 1), s_vec k ^ 2 : ℝ) : ℂ) - (c₀ : ℂ) = 0 := by
      dsimp only [c₀, θ, s_vec] at hcheb ⊢
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum,
        Complex.ofReal_pow] at hcheb ⊢
      linear_combination hcheb
    rw [hcoeff, zero_mul]
  simpa using congrArg Complex.re hsum_c

end PrivateWelchHelpers

/-! ### Welch-Type Set-Size Upper Bound for Symmetrical ZCCSs -/

section WelchBound

/-- **Welch-type set-size upper bound for unimodular symmetrical ZCCSs**:
For integers $M, N \ge 1$ and $0 \le Z < N$, any unimodular symmetrical $(K, M, N, Z)$-ZCCS
satisfies $K \le M \lfloor N / (Z + 1) \rfloor$. -/
theorem IsSymmetricalZCCS.card_le_of_norm_eq_one {K M N Z : ℕ} (hM : 0 < M) (hZN : Z < N)
    {C : Fin K → Matrix (Fin M) (Fin N) ℂ} (hC : IsSymmetricalZCCS C Z)
    (hUnim : ∀ (k : Fin K) (i : Fin M) (j : Fin N), ‖C k i j‖ = 1) :
    K ≤ M * (N / (Z + 1)) := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le Z) hZN
  obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let N : ℕ := N' + 1
  let L : ℕ := N / (Z + 1)
  have hL_pos : 0 < L := Nat.div_pos hZN (Nat.succ_pos Z)
  let v : ZMod N → Fin K → Fin M → ℂ := fun r e l ↦ 𝓕 (periodicExt (C e l)) (-r)
  have hv_ortho : ∀ e e' : Fin K, ∀ s : Fin N, s.1 ≤ Z →
      ∑ r : ZMod N, ZMod.stdAddChar (r * (s.1 : ZMod N)) *
        (∑ l : Fin M, v r e l * star (v r e' l)) =
      if e = e' ∧ s.1 = 0 then (M * N ^ 2 : ℂ) else 0 := fun e e' s hs ↦ by
    have hwk : ∀ r : ZMod N, (∑ l : Fin M, v r e l * star (v r e' l)) =
        ∑ l : Fin M, 𝓕 (ZMod.periodicCrossCorr (periodicExt (C e l))
          (periodicExt (C e' l))) r := fun r ↦
      Finset.sum_congr rfl fun l _ ↦ (ZMod.dft_periodicCrossCorr _ _ r).symm
    simp_rw [hwk, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [sum_stdAddChar_mul_dft, ← Finset.mul_sum,
      sum_periodicCrossCorr_periodicExt_eq_szccs hZN hUnim hC e e' s hs]
    split_ifs <;> ring
  let T : (Fin K → ℂ) →ₗ[ℂ] (Fin L × Fin M → ℂ) :=
    { toFun := fun x p ↦ ∑ e : Fin K, x e * v (p.1.1 : ZMod N) e p.2
      map_add' := fun x y ↦ by ext p; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by ext p; simp [mul_assoc, Finset.mul_sum] }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    let w : ZMod N → Fin M → ℂ := fun r l ↦ ∑ e : Fin K, x e * v r e l
    let W : ZMod N → ℝ := fun r ↦ ∑ l : Fin M, ‖w r l‖ ^ 2
    have hW_complex : ∀ r : ZMod N, (W r : ℂ) = ∑ e : Fin K, ∑ e' : Fin K,
        x e * star (x e') * ∑ l : Fin M, v r e l * star (v r e' l) := fun r ↦ by
      dsimp only [W]; push_cast
      simp_rw [← mul_star_eq_ofReal_norm_sq]
      have h1 : ∀ l : Fin M, w r l * star (w r l) = ∑ e : Fin K, ∑ e' : Fin K,
          x e * star (x e') * (v r e l * star (v r e' l)) := fun l ↦ by
        dsimp only [w]; rw [star_sum (R := ℂ), Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun e' _ ↦
          by rw [star_mul']; ring
      simp_rw [h1]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      exact Finset.sum_congr rfl fun e' _ ↦ by rw [Finset.mul_sum]
    have hW_zero : (∑ r : ZMod N, (W r : ℂ)) =
        (M * N ^ 2 : ℂ) * ∑ e : Fin K, ((‖x e‖ : ℝ) : ℂ) ^ 2 := by
      have hW_c : (∑ r : ZMod N, (W r : ℂ)) =
          ∑ r : ZMod N, ∑ e : Fin K, ∑ e' : Fin K,
            x e * star (x e') * ∑ l : Fin M, v r e l * star (v r e' l) :=
        Finset.sum_congr rfl fun r _ ↦ hW_complex r
      rw [hW_c, Finset.sum_comm]
      have hinner : ∀ e e' : Fin K,
          (∑ r : ZMod N, x e * star (x e') * ∑ l : Fin M, v r e l * star (v r e' l)) =
            if e = e' then (M * N ^ 2 : ℂ) * ((‖x e‖ : ℝ) : ℂ) ^ 2 else 0 := fun e e' ↦ by
        rw [← Finset.mul_sum]
        have hs0 := hv_ortho e e' ⟨0, hN⟩ (Nat.zero_le Z)
        simp only [Nat.cast_zero, mul_zero, AddChar.map_zero_eq_one, one_mul, and_true] at hs0
        rw [hs0]
        split_ifs with hee'
        · subst hee'; rw [mul_star_eq_ofReal_norm_sq, mul_comm]
        · rw [mul_zero]
      have hswap : ∀ e : Fin K, (∑ r : ZMod N, ∑ e' : Fin K,
          x e * star (x e') * ∑ l : Fin M, v r e l * star (v r e' l)) =
          (M * N ^ 2 : ℂ) * ((‖x e‖ : ℝ) : ℂ) ^ 2 := fun e ↦ by
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        simp only [hinner e, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_congr rfl fun e _ ↦ hswap e, ← Finset.mul_sum]
    have hW_shift : ∀ s : ℕ, 1 ≤ s → s ≤ Z →
        ∑ r : ZMod N, ZMod.stdAddChar (r * (s : ZMod N)) * (W r : ℂ) = 0 := fun s hs1 hsZ ↦ by
      have hW_c :
          (∑ r : ZMod N, ZMod.stdAddChar (r * (s : ZMod N)) * (W r : ℂ)) =
          ∑ r : ZMod N, ∑ e : Fin K, ∑ e' : Fin K,
            ZMod.stdAddChar (r * (s : ZMod N)) *
              (x e * star (x e') * ∑ l : Fin M, v r e l * star (v r e' l)) :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [hW_complex, Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ ↦ Finset.mul_sum _ _ _
      rw [hW_c, Finset.sum_comm]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Finset.sum_eq_zero fun e' _ ↦ ?_
      have hcomm : (∑ r : ZMod N, ZMod.stdAddChar (r * (s : ZMod N)) *
          (x e * star (x e') * ∑ l : Fin M, v r e l * star (v r e' l))) =
          x e * star (x e') * ∑ r : ZMod N, ZMod.stdAddChar (r * (s : ZMod N)) *
            ∑ l : Fin M, v r e l * star (v r e' l) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hcomm, hv_ortho e e' ⟨s, lt_of_le_of_lt hsZ hZN⟩ hsZ,
        ite_eq_right (fun h ↦ by have h2 := h.2; dsimp at h2; omega), mul_zero]
    have hW_prefix : ∀ r : Fin N, r.1 < L → W (r.1 : ZMod N) = 0 := fun r hrL ↦ by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hT0 : w (r.1 : ZMod N) l = 0 := congr_fun hx (⟨r.1, hrL⟩, l)
      rw [hT0, norm_zero, sq, mul_zero]
    have hW_all : ∀ r : Fin N, W (r.1 : ZMod N) = 0 := by
      rcases eq_or_ne Z 0 with rfl | hZ_pos
      · exact fun r ↦ hW_prefix r (show r.1 < N / (0 + 1) by rw [Nat.div_one]; exact r.2)
      · obtain ⟨Z', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hZ_pos
        let θ : ℝ := Real.pi / (Z' + 2 : ℝ)
        let α : ℝ := Real.pi * (L + 1 : ℝ) / (N : ℝ)
        let s_vec : Fin (Z' + 1) → ℝ := fun k ↦ Real.sin ((k.1 + 1 : ℝ) * θ)
        let c₀ : ℝ := (Real.cos θ - Real.cos α) * ∑ k : Fin (Z' + 1), s_vec k ^ 2
        let Q : ℝ → ℝ := fun x ↦ (Real.cos x - Real.cos α) *
          ‖∑ k : Fin (Z' + 1), (s_vec k : ℂ) * Complex.exp (Complex.I * (k.1 : ℝ) * x)‖ ^ 2 - c₀
        let φ : Fin N → ℝ := fun r ↦
          2 * Real.pi * (r.1 : ℝ) / (N : ℝ) - Real.pi * (L - 1 : ℝ) / (N : ℝ)
        have hbarrier := sum_szccs_barrier_eq_zero (L := L) W hW_shift
        change ∑ r : Fin N, Q (φ r) * W (r.1 : ZMod N) = 0 at hbarrier
        have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
        have hθ_lt_pi : θ < Real.pi :=
          div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < Z' + 2))
        have hlt_mul : N < (L + 1) * (Z' + 2) := by
          have h := Nat.lt_div_mul_add (a := N) (b := Z' + 2) (by omega)
          change N < L * (Z' + 2) + (Z' + 2) at h; linarith
        have hθ_lt_α : θ < α := by
          dsimp only [θ, α]; rw [div_lt_div_iff₀ (by positivity) (Nat.cast_pos.mpr hN)]
          have hlt_real : (N : ℝ) < (L + 1 : ℝ) * (Z' + 2 : ℝ) := by exact_mod_cast hlt_mul
          nlinarith [Real.pi_pos]
        have hα_le_pi : α ≤ Real.pi := by
          dsimp only [α]
          have hle : L + 1 ≤ N := by
            have hL2 : L ≤ N / 2 := Nat.div_le_div_left (by omega) (by omega); omega
          rw [div_le_iff₀ (Nat.cast_pos.mpr hN)]
          nlinarith [Real.pi_pos, (by exact_mod_cast hle : (L + 1 : ℝ) ≤ N)]
        have hcos_lt : Real.cos α < Real.cos θ :=
          Real.strictAntiOn_cos ⟨hθ_pos.le, hθ_lt_pi.le⟩
            ⟨(lt_trans hθ_pos hθ_lt_α).le, hα_le_pi⟩ hθ_lt_α
        have hs0_pos : 0 < s_vec 0 := by
          simpa [s_vec] using Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
        have hsum_sq_pos : 0 < ∑ k : Fin (Z' + 1), s_vec k ^ 2 :=
          lt_of_lt_of_le (sq_pos_of_pos hs0_pos)
            (Finset.single_le_sum (fun k _ ↦ sq_nonneg (s_vec k)) (Finset.mem_univ 0))
        have hc₀_pos : 0 < c₀ := mul_pos (sub_pos.mpr hcos_lt) hsum_sq_pos
        have hQ_neg : ∀ r : Fin N, L ≤ r.1 → Q (φ r) < 0 := fun r hrL ↦ by
          have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
          have hL_cast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by exact_mod_cast Nat.cast_sub hL_pos
          have hr_real : (L : ℝ) ≤ r.1 := by exact_mod_cast hrL
          have hr_hi : (r.1 : ℝ) ≤ (N : ℝ) - 1 := by
            have h1 : r.1 + 1 ≤ N := r.2
            have h2 : ((r.1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
            push_cast at h2
            linarith
          have hφ_lo : α ≤ φ r := by
            dsimp only [α, φ]; rw [div_sub_div_same, div_le_div_iff_of_pos_right hN_pos]
            nlinarith [Real.pi_pos]
          have hφ_hi : φ r ≤ 2 * Real.pi - α := by
            dsimp only [α, φ]
            have hmul_le : 2 * Real.pi * (r.1 : ℝ) - Real.pi * ((L : ℝ) - 1) ≤
                (2 * Real.pi - Real.pi * ((L : ℝ) + 1) / (N : ℝ)) * (N : ℝ) := by
              rw [sub_mul, div_mul_cancel₀ _ hN_pos.ne']
              nlinarith [Real.pi_pos]
            rw [div_sub_div_same, div_le_iff₀ hN_pos]
            exact hmul_le
          have hα_pos : 0 ≤ α := (lt_trans hθ_pos hθ_lt_α).le
          have hcos_le : Real.cos (φ r) ≤ Real.cos α := by
            rcases le_or_gt (φ r) Real.pi with hle | hgt
            · exact Real.cos_le_cos_of_nonneg_of_le_pi hα_pos hle hφ_lo
            · rw [← Real.cos_two_pi_sub (φ r)]
              exact Real.cos_le_cos_of_nonneg_of_le_pi hα_pos (by linarith) (by linarith)
          dsimp only [Q]
          nlinarith [sq_nonneg
            ‖∑ k : Fin (Z' + 1), (s_vec k : ℂ) * Complex.exp (Complex.I * (k.1 : ℝ) * φ r)‖]
        have hnonpos : ∀ r ∈ (Finset.univ : Finset (Fin N)),
            Q (φ r) * W (r.1 : ZMod N) ≤ 0 := fun r _ ↦ by
          rcases lt_or_ge r.1 L with hrL | hrL
          · rw [hW_prefix r hrL, mul_zero]
          · exact mul_nonpos_of_nonpos_of_nonneg (hQ_neg r hrL).le
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hzero := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hbarrier
        intro r
        rcases lt_or_ge r.1 L with hrL | hrL
        · exact hW_prefix r hrL
        · exact (mul_eq_zero.mp (hzero r (Finset.mem_univ r))).resolve_left (hQ_neg r hrL).ne
    have hsum_W_zero : (∑ r : ZMod N, (W r : ℂ)) = 0 := by
      have hz := ZMod.sum_val_eq_sum_range (n := N) (fun k : ℕ ↦ (W (k : ZMod N) : ℂ))
      rw [← Fin.sum_univ_eq_sum_range] at hz
      have h1 : (∑ r : ZMod N, (W r : ℂ)) =
          ∑ r : Fin N, (W (r.1 : ZMod N) : ℂ) :=
        (Finset.sum_congr rfl fun r _ ↦ by simp only [ZMod.natCast_zmod_val]).trans hz
      rw [h1]
      exact Finset.sum_eq_zero fun r _ ↦ by rw [hW_all r, Complex.ofReal_zero]
    rw [hsum_W_zero] at hW_zero
    have hMN_ne : (M * N ^ 2 : ℂ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hM.ne') (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN.ne'))
    have hx_sum : (∑ e : Fin K, ((‖x e‖ : ℝ) : ℂ) ^ 2) = 0 :=
      (mul_eq_zero.mp hW_zero.symm).resolve_left hMN_ne
    have hx_real : (∑ e : Fin K, ‖x e‖ ^ 2) = 0 := by
      simpa only [← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re,
        Complex.zero_re] using congrArg Complex.re hx_sum
    have hx_term := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ ↦ sq_nonneg ‖x e‖)).mp hx_real
    ext e
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hx_term e (Finset.mem_univ e)))
  have hfinrank := LinearMap.finrank_le_finrank_of_injective hT_inj
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hfinrank
  simp only [Fintype.card_prod, Fintype.card_fin] at hfinrank
  exact hfinrank.trans_eq (Nat.mul_comm L M)

/-- Relaxed Welch-type set-size bound $K \le \lfloor M N / (Z + 1) \rfloor$ matching the
optimality denominator in `PaperLib.InformationTheory.IsOptimalSymmetricalZCCS`. -/
theorem IsSymmetricalZCCS.card_le_div_of_norm_eq_one {K M N Z : ℕ} (hM : 0 < M) (hZN : Z < N)
    {C : Fin K → Matrix (Fin M) (Fin N) ℂ} (hC : IsSymmetricalZCCS C Z)
    (hUnim : ∀ (k : Fin K) (i : Fin M) (j : Fin N), ‖C k i j‖ = 1) :
    K ≤ (M * N) / (Z + 1) := by
  have hmul : M * (N / (Z + 1)) * (Z + 1) ≤ M * N := by
    calc M * (N / (Z + 1)) * (Z + 1) = M * ((N / (Z + 1)) * (Z + 1)) := by ring
      _ ≤ M * N := Nat.mul_le_mul_left M (Nat.div_mul_le_self N (Z + 1))
  exact (hC.card_le_of_norm_eq_one hM hZN hUnim).trans
    ((Nat.le_div_iff_mul_le (Nat.succ_pos Z)).mpr hmul)

/-- Optimality criterion under divisibility $(Z + 1) \mid N$: a unimodular symmetrical
$(K, M, N, Z)$-ZCCS with $M \ge 1$ and $Z < N$ is optimal iff $M (N / (Z + 1)) \le K$. -/
theorem IsSymmetricalZCCS.isOptimalSymmetricalZCCS_of_dvd {K M N Z : ℕ} (hM : 0 < M)
    (hZN : Z < N) (hdvd : (Z + 1) ∣ N) {C : Fin K → Matrix (Fin M) (Fin N) ℂ}
    (hC : IsSymmetricalZCCS C Z)
    (hUnim : ∀ (k : Fin K) (i : Fin M) (j : Fin N), ‖C k i j‖ = 1) :
    IsOptimalSymmetricalZCCS C Z ↔ M * (N / (Z + 1)) ≤ K := by
  rw [isOptimalSymmetricalZCCS_iff, Nat.mul_div_assoc M hdvd]
  exact ⟨fun ⟨_, hEq⟩ ↦ hEq.ge,
    fun hle ↦ ⟨hC, le_antisymm (hC.card_le_of_norm_eq_one hM hZN hUnim) hle⟩⟩

end WelchBound

/-! ### Boundary Sharpness Witnesses -/

section SharpnessWitnesses

/-- Unimodular $2 \times 2$ Golay complementary pair
$C_0 = \begin{bmatrix} 1 & 1 \\ 1 & -1 \end{bmatrix}$,
$C_1 = \begin{bmatrix} 1 & -1 \\ 1 & 1 \end{bmatrix}$. -/
def unitGolayPair : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun k ↦ _root_.Matrix.of fun i j ↦
    if k = 0 then (if i = 1 ∧ j = 1 then -1 else 1)
    else (if i = 0 ∧ j = 1 then -1 else 1)

/-- Entrywise evaluation of `PaperLib.InformationTheory.unitGolayPair`. -/
@[simp]
theorem unitGolayPair_apply (k i j : Fin 2) :
    unitGolayPair k i j =
      if k = 0 then (if i = 1 ∧ j = 1 then -1 else 1)
      else (if i = 0 ∧ j = 1 then -1 else 1) := by
  rfl

/-- Entrywise unimodularity of `PaperLib.InformationTheory.unitGolayPair`. -/
theorem norm_unitGolayPair (k i j : Fin 2) : ‖unitGolayPair k i j‖ = 1 := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp

/-- `PaperLib.InformationTheory.unitGolayPair` is a unimodular symmetrical $(2, 2, 2, 2)$-ZCCS
with $Z = N = 2$, violating $K \le M \lfloor N / (Z + 1) \rfloor$ (`2 > 0`) and witnessing that
strict $Z < N$ is necessary in
`PaperLib.InformationTheory.IsSymmetricalZCCS.card_le_of_norm_eq_one`. -/
theorem isSymmetricalZCCS_unitGolayPair_two :
    IsSymmetricalZCCS unitGolayPair 2 ∧
      (∀ k i j : Fin 2, ‖unitGolayPair k i j‖ = 1) ∧ ¬ (2 ≤ 2 * (2 / (2 + 1))) := by
  have hccc : IsCCC unitGolayPair := by
    rw [isCCC_iff]
    intro k₁ k₂ τ
    by_cases hτ : (2 : ℤ) ≤ |τ|
    · have hzero := Matrix.aperiodicCrossCorrSum_eq_zero_of_le
        (unitGolayPair k₁) (unitGolayPair k₂) hτ
      have hne : τ ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hτ; omega
      simp [hzero, hne]
    · have hlt : |τ| < 2 := not_le.mp hτ
      have hsmall : τ = -1 ∨ τ = 0 ∨ τ = 1 := by
        rcases le_or_gt 0 τ with h | h
        · rw [abs_of_nonneg h] at hlt; omega
        · rw [abs_of_neg h] at hlt; omega
      fin_cases k₁ <;> fin_cases k₂ <;> rcases hsmall with rfl | rfl | rfl <;>
        simp [Matrix.aperiodicCrossCorrSum_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨?_, norm_unitGolayPair, by decide⟩
  rw [isSymmetricalZCCS_iff]
  refine ⟨hccc.injective (by decide) (by decide), ?_, ?_⟩
  · intro k τ hτ
    have hτ0 : τ ≠ 0 := by rintro rfl; simp at hτ
    exact hccc.aperiodicAutoCorrSum_eq_zero k hτ0
  · intro k₁ k₂ hk τ _
    exact hccc.aperiodicCrossCorrSum_eq_zero hk τ

/-- Senary $(3, 2, 2, 3)$-ZCCS witness over $\mathbb{Z}/6\mathbb{Z}$ given by
$C^0 = ((0, 0, 0), (3, 0, 3))$, $C^1 = ((2, 0, 4), (5, 0, 1))$, and
$C^2 = ((4, 0, 2), (1, 0, 5))$. -/
noncomputable def zccsDivisibilityCodes : Fin 3 → Matrix (Fin 2) (Fin 3) ℂ :=
  fun k ↦ _root_.Matrix.of fun i j ↦ rootOfUnity 6 (by decide) <|
    match k, i, j with
    | 0, 0, 0 => 0 | 0, 0, 1 => 0 | 0, 0, 2 => 0
    | 0, 1, 0 => 3 | 0, 1, 1 => 0 | 0, 1, 2 => 3
    | 1, 0, 0 => 2 | 1, 0, 1 => 0 | 1, 0, 2 => 4
    | 1, 1, 0 => 5 | 1, 1, 1 => 0 | 1, 1, 2 => 1
    | 2, 0, 0 => 4 | 2, 0, 1 => 0 | 2, 0, 2 => 2
    | 2, 1, 0 => 1 | 2, 1, 1 => 0 | 2, 1, 2 => 5

/-- Entrywise unimodularity of `PaperLib.InformationTheory.zccsDivisibilityCodes`. -/
@[simp]
theorem norm_zccsDivisibilityCodes (k : Fin 3) (i : Fin 2) (j : Fin 3) :
    ‖zccsDivisibilityCodes k i j‖ = 1 := by
  dsimp only [zccsDivisibilityCodes, _root_.Matrix.of_apply]
  exact norm_rootOfUnity (by decide) _

private lemma rootOfUnity_six_three : rootOfUnity 6 (by decide) 3 = -1 := by
  rw [show (3 : ZMod 6) = ((3 : ℤ) : ZMod 6) from rfl, rootOfUnity_intCast (by decide) 3]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((3 : ℤ) : ℂ) / ((6 : ℕ) : ℂ) =
      Real.pi * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_pi_mul_I]

private lemma rootOfUnity_six_cyclotomic :
    let ω := rootOfUnity 6 (by decide) 1
    1 - ω + ω ^ 2 = 0 := by
  intro ω
  have h3 : ω ^ 3 = -1 := by
    dsimp only [ω]
    rw [← rootOfUnity_natCast_mul (by decide) 3 1, show ((3 : ℕ) : ZMod 6) * 1 = 3 by decide,
      rootOfUnity_six_three]
  have hne : ω ≠ -1 := fun heq ↦ by
    dsimp only [ω] at heq
    rw [← rootOfUnity_six_three, rootOfUnity_def, rootOfUnity_def] at heq
    exact absurd (ZMod.injective_stdAddChar heq) (by decide)
  have hne1 : ω + 1 ≠ 0 := fun h ↦ hne (by linear_combination h)
  have hprod : (ω + 1) * (1 - ω + ω ^ 2) = 0 := by
    calc (ω + 1) * (1 - ω + ω ^ 2) = ω ^ 3 + 1 := by ring
      _ = 0 := by rw [h3]; ring
  exact (mul_eq_zero.mp hprod).resolve_left hne1

private noncomputable def zmod6Cyclo (ω : ℂ) (x : ZMod 6) : ℂ :=
  match x.val with
  | 0 => 1
  | 1 => ω
  | 2 => ω - 1
  | 3 => -1
  | 4 => -ω
  | _ => 1 - ω

private lemma zmod6Cyclo_eq_rootOfUnity (x : ZMod 6) :
    zmod6Cyclo (rootOfUnity 6 (by decide) 1) x = rootOfUnity 6 (by decide) x := by
  let ω := rootOfUnity 6 (by decide) 1
  have hcyc : 1 - ω + ω ^ 2 = 0 := rootOfUnity_six_cyclotomic
  have h0 : rootOfUnity 6 (by decide) 0 = 1 := rootOfUnity_zero 6 (by decide)
  have h1 : rootOfUnity 6 (by decide) 1 = ω := rfl
  have h2 : rootOfUnity 6 (by decide) 2 = ω - 1 := by
    rw [← show ((2 : ℕ) : ZMod 6) * 1 = 2 by decide, rootOfUnity_natCast_mul (by decide) 2 1]
    change ω ^ 2 = ω - 1
    linear_combination hcyc
  have h3 : rootOfUnity 6 (by decide) 3 = -1 := rootOfUnity_six_three
  have h4 : rootOfUnity 6 (by decide) 4 = -ω := by
    rw [← show (3 : ZMod 6) + 1 = 4 by decide, rootOfUnity_add (by decide), h3]; ring
  have h5 : rootOfUnity 6 (by decide) 5 = 1 - ω := by
    rw [← show (3 : ZMod 6) + 2 = 5 by decide, rootOfUnity_add (by decide), h3, h2]; ring
  have hx : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨ x.val = 5 := by
    have := ZMod.val_lt x; omega
  rcases hx with h | h | h | h | h | h
  · have hx0 : x = 0 := @ZMod.val_injective 6 _ x 0 h
    rw [hx0]; exact h0.symm
  · have hx1 : x = 1 := @ZMod.val_injective 6 _ x 1 h
    rw [hx1]; exact h1.symm
  · have hx2 : x = 2 := @ZMod.val_injective 6 _ x 2 h
    rw [hx2]; exact h2.symm
  · have hx3 : x = 3 := @ZMod.val_injective 6 _ x 3 h
    rw [hx3]; exact h3.symm
  · have hx4 : x = 4 := @ZMod.val_injective 6 _ x 4 h
    rw [hx4]; exact h4.symm
  · have hx5 : x = 5 := @ZMod.val_injective 6 _ x 5 h
    rw [hx5]; exact h5.symm

private def zccsPhaseExp6 (s : Fin 3) (i : Fin 2) (j : Fin 3) : ZMod 6 :=
  match s, i, j with
  | 0, 0, 0 => 0 | 0, 0, 1 => 0 | 0, 0, 2 => 0
  | 0, 1, 0 => 3 | 0, 1, 1 => 0 | 0, 1, 2 => 3
  | 1, 0, 0 => 2 | 1, 0, 1 => 0 | 1, 0, 2 => 4
  | 1, 1, 0 => 5 | 1, 1, 1 => 0 | 1, 1, 2 => 1
  | 2, 0, 0 => 4 | 2, 0, 1 => 0 | 2, 0, 2 => 2
  | 2, 1, 0 => 1 | 2, 1, 1 => 0 | 2, 1, 2 => 5

private lemma zccsDivisibilityCodes_mul_star (s t : Fin 3) (i : Fin 2) (j₁ j₂ : Fin 3) :
    zccsDivisibilityCodes s i j₁ * star (zccsDivisibilityCodes t i j₂) =
      zmod6Cyclo (rootOfUnity 6 (by decide) 1)
        (zccsPhaseExp6 s i j₁ - zccsPhaseExp6 t i j₂) := by
  dsimp only [zccsDivisibilityCodes, zccsPhaseExp6, _root_.Matrix.of_apply]
  rw [rootOfUnity_mul_star (by decide) _ _, ← zmod6Cyclo_eq_rootOfUnity]

private def zmod6Coeff0 : List (ZMod 6) → ℤ
  | [] => 0
  | x :: xs =>
    (match x.val with | 0 => 1 | 2 => -1 | 3 => -1 | 5 => 1 | _ => 0) + zmod6Coeff0 xs

private def zmod6Coeff1 : List (ZMod 6) → ℤ
  | [] => 0
  | x :: xs =>
    (match x.val with | 1 => 1 | 2 => 1 | 4 => -1 | 5 => -1 | _ => 0) + zmod6Coeff1 xs

private lemma list_sum_zmod6Cyclo (ω : ℂ) (xs : List (ZMod 6)) :
    (xs.map (zmod6Cyclo ω)).sum = (zmod6Coeff0 xs : ℂ) + (zmod6Coeff1 xs : ℂ) * ω := by
  induction xs with
  | nil => simp [zmod6Coeff0, zmod6Coeff1]
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, zmod6Coeff0, zmod6Coeff1, Int.cast_add, ih]
    have ha : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 ∨ a.val = 5 := by
      have := ZMod.val_lt a; omega
    rcases ha with h | h | h | h | h | h <;>
      · dsimp only [zmod6Cyclo]; rw [h]; push_cast; ring

private def zccsOffDiagExps (s t : Fin 3) (τ : ℤ) : List (ZMod 6) :=
  (List.finRange 2).flatMap fun i ↦
    if τ = 0 then
      (List.finRange 3).map fun j ↦ zccsPhaseExp6 s i j - zccsPhaseExp6 t i j
    else if τ = 1 then
      (List.finRange 2).map fun j ↦
        zccsPhaseExp6 s i ⟨j.1 + 1, by omega⟩ - zccsPhaseExp6 t i ⟨j.1, by omega⟩
    else
      (List.finRange 2).map fun j ↦
        zccsPhaseExp6 s i ⟨j.1, by omega⟩ - zccsPhaseExp6 t i ⟨j.1 + 1, by omega⟩

private lemma zccsOffDiagExps_zero :
    ∀ (s t : Fin 3) (τ : ℤ), τ ∈ [(-1 : ℤ), 0, 1] → (τ = 0 → s ≠ t) →
      zmod6Coeff0 (zccsOffDiagExps s t τ) = 0 ∧ zmod6Coeff1 (zccsOffDiagExps s t τ) = 0 := by
  decide

private lemma codeCrossCorr_zccsDivisibilityCodes_eq_list (s t : Fin 3) (τ : ℤ)
    (hτ : τ = -1 ∨ τ = 0 ∨ τ = 1) :
    codeCrossCorr (zccsDivisibilityCodes s) (zccsDivisibilityCodes t) τ =
      ((zccsOffDiagExps s t τ).map
        (zmod6Cyclo (rootOfUnity 6 (by decide) 1))).sum := by
  rw [codeCrossCorr_apply]
  rcases hτ with rfl | rfl | rfl
  · simp only [aperiodicCrossCorr_of_neg _ _ (by decide : (-1 : ℤ) < 0), Int.natAbs_neg,
      Int.natAbs_one, zccsDivisibilityCodes_mul_star, zccsOffDiagExps,
      Fin.sum_univ_two, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      List.finRange, List.ofFn_succ, List.ofFn_zero,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil]
    norm_num [add_assoc]
  · simp only [aperiodicCrossCorr_zero, zccsDivisibilityCodes_mul_star, zccsOffDiagExps,
      Fin.sum_univ_two, Fin.sum_univ_three, Fin.val_zero,
      List.finRange, List.ofFn_succ, List.ofFn_zero,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil]
    norm_num [add_assoc]
  · simp only [aperiodicCrossCorr_of_nonneg _ _ (by decide : (0 : ℤ) ≤ 1), Int.natAbs_one,
      zccsDivisibilityCodes_mul_star, zccsOffDiagExps,
      Fin.sum_univ_two, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      List.finRange, List.ofFn_succ, List.ofFn_zero,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil]
    norm_num [add_assoc]

/-- `PaperLib.InformationTheory.zccsDivisibilityCodes` is a unimodular type-I $(3, 2, 2, 3)$-ZCCS
whose set size satisfies $K = 3 > 2 = M \lfloor N / Z \rfloor$, witnessing that
$K \le M \lfloor N / Z \rfloor$ can fail when $Z \nmid N$. -/
theorem isTypeIZCCS_zccsDivisibilityCodes :
    IsTypeIZCCS 3 2 2 3 zccsDivisibilityCodes ∧ ¬ (3 ≤ 2 * (3 / 2)) := by
  rw [isTypeIZCCS_def]
  refine ⟨⟨fun s t ↦ ?_, fun s t τ h1_le h2_lt ↦ ?_⟩, by decide⟩
  · rcases eq_or_ne s t with rfl | hst
    · rw [← neg_zero, codeCrossCorr_eq_aperiodicCrossCorrSum_neg,
        ← Matrix.aperiodicAutoCorrSum_apply,
        Matrix.aperiodicAutoCorrSum_zero_of_norm_eq_one (norm_zccsDivisibilityCodes s),
        ite_eq_left rfl]
      norm_num
    · rw [ite_eq_right hst, codeCrossCorr_zccsDivisibilityCodes_eq_list s t 0 (Or.inr (Or.inl rfl)),
        list_sum_zmod6Cyclo]
      obtain ⟨hc0, hc1⟩ := zccsOffDiagExps_zero s t 0 (by decide) (fun _ ↦ hst)
      rw [hc0, hc1]; norm_num
  · have hτ : τ = -1 ∨ τ = 0 ∨ τ = 1 := by
      rcases le_or_gt 0 τ with h | h
      · have h1' : (1 : ℤ) ≤ τ := by rwa [abs_of_nonneg h] at h1_le
        have h2' : τ < 2 := by rwa [abs_of_nonneg h] at h2_lt
        omega
      · have h1' : (1 : ℤ) ≤ -τ := by rwa [abs_of_neg h] at h1_le
        have h2' : -τ < 2 := by rwa [abs_of_neg h] at h2_lt
        omega
    have hτ_ne : τ ≠ 0 := by
      intro h0; subst h0; simp at h1_le
    rw [codeCrossCorr_zccsDivisibilityCodes_eq_list s t τ hτ, list_sum_zmod6Cyclo]
    have hmem : τ ∈ [(-1 : ℤ), 0, 1] := by
      rcases hτ with rfl | rfl | rfl <;> decide
    obtain ⟨hc0, hc1⟩ := zccsOffDiagExps_zero s t τ hmem (fun h0 ↦ absurd h0 hτ_ne)
    rw [hc0, hc1]; norm_num

end SharpnessWitnesses

end PaperLib.InformationTheory
