module

public import PaperLib.Analysis.PDE.PrimitiveEquations.PeriodicIBP
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.PSeries
import Mathlib.Data.Finsupp.Encodable

/-!
# Weighted Periodic Fourier–Hilbert Spaces and Convolution Estimates

Real Hilbert spaces `PerH`, `PerOddH`, and `PerEvenH` of Hermitian (and vertically odd/even)
$\ell^2(\mathbb{Z}^3; \mathbb{C})$ weighted Fourier sequences, Sobolev embeddings `embedPerH` /
`embedPerOdd`, modal derivatives `derivMode`, modal integration by parts, summability of
$w_2(k)^{-1}$ and the 3D $H^1$ convolution kernel $\sum_l (w_1(l) w_1(k - l))^{-1}$, and
Fourier–Sobolev multiplication operators ($H^2 \cdot L^2 \to L^2$, $H^1 \cdot H^1 \to L^2$,
$H^2 \cdot H^1 \to H^1$) with modal Leibniz rule and divergence-free skew-symmetry.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ComplexConjugate ENNReal RealInnerProductSpace

/-! ### 1. Complex $\ell^2(\mathbb{Z}^3)$ and Hermitian / parity Hilbert subspaces -/

section HilbertSpaces

/-- Complex $\ell^2(\mathbb{Z}^3; \mathbb{C})$ viewed as a real Hilbert space. -/
abbrev L2Freq : Type := lp (fun _ : Fin 3 → ℤ ↦ ℂ) 2

/-- Construct an element of `L2Freq` from a square-summable complex sequence. -/
def L2Freq.ofSummable (f : (Fin 3 → ℤ) → ℂ) (hf : Summable fun k ↦ ‖f k‖ ^ 2) : L2Freq :=
  ⟨f, (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr (by simpa using hf)⟩

@[simp] theorem L2Freq.ofSummable_apply (f : (Fin 3 → ℤ) → ℂ)
    (hf : Summable fun k ↦ ‖f k‖ ^ 2) (k : Fin 3 → ℤ) :
    L2Freq.ofSummable f hf k = f k := rfl

/-- Squared norm on `L2Freq` as the $\ell^2$ sum over $\mathbb{Z}^3$. -/
theorem norm_sq_L2Freq (u : L2Freq) : ‖u‖ ^ 2 = ∑' k, ‖u k‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) u
  simpa using h

/-- `HasSum` version of `norm_sq_L2Freq`. -/
theorem hasSum_norm_sq_L2Freq (u : L2Freq) : HasSum (fun k ↦ ‖u k‖ ^ 2) (‖u‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) u
  simpa using h

/-- Real inner product on `L2Freq` as the real part of the $\ell^2$ Hermitian pairing. -/
theorem inner_L2Freq (u v : L2Freq) :
    ⟪u, v⟫ = ∑' k, (starRingEnd ℂ (u k) * v k).re := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [Complex.inner, mul_comm]

/-- `HasSum` version of `inner_L2Freq`. -/
theorem hasSum_inner_L2Freq (u v : L2Freq) :
    HasSum (fun k ↦ (starRingEnd ℂ (u k) * v k).re) ⟪u, v⟫ := by
  have h := lp.hasSum_inner (𝕜 := ℝ) u v
  refine h.congr_fun fun k ↦ ?_
  rw [Complex.inner, mul_comm]

/-- Evaluation at a single frequency mode is a continuous linear map on `L2Freq`. -/
theorem continuous_eval_L2Freq (k : Fin 3 → ℤ) : Continuous fun u : L2Freq ↦ u k := by
  refine continuous_iff_continuousAt.mpr fun u ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, ?_⟩
  intro v hv
  rw [dist_eq_norm] at hv ⊢
  exact (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (v - u) k).trans_lt hv

private def ratFinsuppToL2 (g : (Fin 3 → ℤ) →₀ (ℚ × ℚ)) : L2Freq :=
  L2Freq.ofSummable (fun k ↦ ((g k).1 : ℂ) + ((g k).2 : ℂ) * Complex.I) <| by
    refine summable_of_ne_finset_zero (s := g.support) fun k hk ↦ ?_
    have hg0 : g k = 0 := Finsupp.notMem_support_iff.mp hk
    simp [hg0]

/-- `L2Freq` is separable, witnessed by finitely supported rational complex sequences. -/
instance separableSpace_L2Freq : SeparableSpace L2Freq := by
  refine ⟨⟨Set.range ratFinsuppToL2, countable_range _, ?_⟩⟩
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨u, hu⟩ := hUne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU u hu
  have hsum : Tendsto (fun s : Finset (Fin 3 → ℤ) ↦ ∑ b ∈ s, ‖u b‖ ^ 2) atTop (𝓝 (‖u‖ ^ 2)) :=
    hasSum_norm_sq_L2Freq u
  have heps2 : 0 < ε ^ 2 / 2 := by positivity
  rw [Metric.tendsto_atTop] at hsum
  obtain ⟨S, hS⟩ := hsum (ε ^ 2 / 2) heps2
  have htail : ∑' k, (if k ∈ S then (0 : ℝ) else ‖u k‖ ^ 2) < ε ^ 2 / 2 := by
    have hsplit : ∑' k, ‖u k‖ ^ 2 = (∑ k ∈ S, ‖u k‖ ^ 2) +
        ∑' k, (if k ∈ S then (0 : ℝ) else ‖u k‖ ^ 2) := by
      have h1 : Summable (fun k ↦ if k ∈ S then ‖u k‖ ^ 2 else (0 : ℝ)) :=
        summable_of_ne_finset_zero (s := S) fun k hk ↦ by simp [hk]
      have h2 : Summable (fun k ↦ if k ∈ S then (0 : ℝ) else ‖u k‖ ^ 2) :=
        (hasSum_norm_sq_L2Freq u).summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
          (fun k ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
      have hadd : (fun k ↦ ‖u k‖ ^ 2) = fun k ↦
          (if k ∈ S then ‖u k‖ ^ 2 else (0 : ℝ)) + (if k ∈ S then (0 : ℝ) else ‖u k‖ ^ 2) := by
        ext k; split_ifs <;> simp
      have hts : ∑' k, (if k ∈ S then ‖u k‖ ^ 2 else (0 : ℝ)) = ∑ k ∈ S, ‖u k‖ ^ 2 := by
        rw [tsum_eq_sum (s := S) fun k hk ↦ by simp [hk]]
        exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
      calc ∑' k, ‖u k‖ ^ 2
        _ = ∑' k, ((if k ∈ S then ‖u k‖ ^ 2 else (0 : ℝ)) +
            (if k ∈ S then (0 : ℝ) else ‖u k‖ ^ 2)) := by rw [hadd]
        _ = (∑' k, if k ∈ S then ‖u k‖ ^ 2 else (0 : ℝ)) +
            (∑' k, if k ∈ S then (0 : ℝ) else ‖u k‖ ^ 2) := h1.tsum_add h2
        _ = (∑ k ∈ S, ‖u k‖ ^ 2) + ∑' k, (if k ∈ S then (0 : ℝ) else ‖u k‖ ^ 2) := by rw [hts]
    have hdist := hS S Subset.rfl
    rw [Real.dist_eq, abs_lt] at hdist
    rw [norm_sq_L2Freq] at hdist
    linarith
  let δ : ℝ := ε / (2 * Real.sqrt ((S.card : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have happrox (k : Fin 3 → ℤ) : ∃ q : ℚ × ℚ,
      ‖u k - (((q.1 : ℂ) + (q.2 : ℂ) * Complex.I))‖ < δ := by
    obtain ⟨_, ⟨q1, rfl⟩, hq1⟩ :=
      Metric.mem_closure_iff.mp (Rat.denseRange_cast (u k).re) (δ / 2) (by positivity)
    obtain ⟨_, ⟨q2, rfl⟩, hq2⟩ :=
      Metric.mem_closure_iff.mp (Rat.denseRange_cast (u k).im) (δ / 2) (by positivity)
    refine ⟨(q1, q2), ?_⟩
    have hre : |(u k).re - (q1 : ℝ)| < δ / 2 := by
      simpa [Real.dist_eq] using hq1
    have him : |(u k).im - (q2 : ℝ)| < δ / 2 := by
      simpa [Real.dist_eq] using hq2
    have hle : ‖u k - ((q1 : ℂ) + (q2 : ℂ) * Complex.I)‖ ≤
        |(u k).re - (q1 : ℝ)| + |(u k).im - (q2 : ℝ)| := by
      have hsub : u k - ((q1 : ℂ) + (q2 : ℂ) * Complex.I) =
          (((u k).re - (q1 : ℝ) : ℝ) : ℂ) + (((u k).im - (q2 : ℝ) : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [hsub]
      calc ‖(((u k).re - (q1 : ℝ) : ℝ) : ℂ) + (((u k).im - (q2 : ℝ) : ℝ) : ℂ) * Complex.I‖
        _ ≤ ‖(((u k).re - (q1 : ℝ) : ℝ) : ℂ)‖ + ‖(((u k).im - (q2 : ℝ) : ℝ) : ℂ) * Complex.I‖ :=
            norm_add_le _ _
        _ = |(u k).re - (q1 : ℝ)| + |(u k).im - (q2 : ℝ)| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  choose qfun hqfun using happrox
  let g : (Fin 3 → ℤ) →₀ (ℚ × ℚ) := Finsupp.onFinset S (fun k ↦ if k ∈ S then qfun k else 0)
    fun k hk ↦ by by_contra hnot; simp [hnot] at hk
  refine ⟨ratFinsuppToL2 g, hball ?_, mem_range_self g⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hnorm_lt : ‖ratFinsuppToL2 g - u‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_L2Freq]
    have hsplit : ∑' k, ‖(ratFinsuppToL2 g - u) k‖ ^ 2 =
        (∑ k ∈ S, ‖(ratFinsuppToL2 g - u) k‖ ^ 2) +
        ∑' k, (if k ∈ S then (0 : ℝ) else ‖u k‖ ^ 2) := by
      have h1 : Summable (fun k ↦ if k ∈ S then ‖(ratFinsuppToL2 g - u) k‖ ^ 2 else (0 : ℝ)) :=
        summable_of_ne_finset_zero (s := S) fun k hk ↦ by simp [hk]
      have h2 : Summable (fun k ↦ if k ∈ S then (0 : ℝ) else ‖u k‖ ^ 2) :=
        (hasSum_norm_sq_L2Freq u).summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
          (fun k ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
      have hterm : (fun k ↦ ‖(ratFinsuppToL2 g - u) k‖ ^ 2) = fun k ↦
          (if k ∈ S then ‖(ratFinsuppToL2 g - u) k‖ ^ 2 else (0 : ℝ)) +
          (if k ∈ S then (0 : ℝ) else ‖u k‖ ^ 2) := by
        ext k
        by_cases hk : k ∈ S
        · simp [hk]
        · have hg0 : g k = 0 := by simp [g, hk]
          simp [hk, ratFinsuppToL2, hg0]
      have hts : ∑' k, (if k ∈ S then ‖(ratFinsuppToL2 g - u) k‖ ^ 2 else (0 : ℝ)) =
          ∑ k ∈ S, ‖(ratFinsuppToL2 g - u) k‖ ^ 2 := by
        rw [tsum_eq_sum (s := S) fun k hk ↦ by simp [hk]]
        exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
      calc ∑' k, ‖(ratFinsuppToL2 g - u) k‖ ^ 2
        _ = ∑' k, ((if k ∈ S then ‖(ratFinsuppToL2 g - u) k‖ ^ 2 else (0 : ℝ)) +
            (if k ∈ S then (0 : ℝ) else ‖u k‖ ^ 2)) := by rw [hterm]
        _ = (∑' k, if k ∈ S then ‖(ratFinsuppToL2 g - u) k‖ ^ 2 else (0 : ℝ)) +
            (∑' k, if k ∈ S then (0 : ℝ) else ‖u k‖ ^ 2) := h1.tsum_add h2
        _ = (∑ k ∈ S, ‖(ratFinsuppToL2 g - u) k‖ ^ 2) +
            ∑' k, (if k ∈ S then (0 : ℝ) else ‖u k‖ ^ 2) := by rw [hts]
    rw [hsplit]
    have hfin : ∑ k ∈ S, ‖(ratFinsuppToL2 g - u) k‖ ^ 2 ≤ (S.card : ℝ) * δ ^ 2 := by
      calc ∑ k ∈ S, ‖(ratFinsuppToL2 g - u) k‖ ^ 2
        _ ≤ ∑ _k ∈ S, δ ^ 2 := Finset.sum_le_sum fun k hk ↦ by
            have hgk : g k = qfun k := by simp [g, hk]
            have hlt : ‖(ratFinsuppToL2 g - u) k‖ < δ := by
              change ‖ratFinsuppToL2 g k - u k‖ < δ
              rw [norm_sub_rev]
              simpa [ratFinsuppToL2, hgk] using hqfun k
            exact sq_le_sq' (by linarith [norm_nonneg ((ratFinsuppToL2 g - u) k)]) hlt.le
        _ = (S.card : ℝ) * δ ^ 2 := by simp
    have hδsq : (S.card : ℝ) * δ ^ 2 ≤ ε ^ 2 / 4 := by
      have hden : 0 < (S.card : ℝ) + 1 := by positivity
      have hsq : δ ^ 2 = ε ^ 2 / (4 * ((S.card : ℝ) + 1)) := by
        dsimp only [δ]
        rw [div_pow, mul_pow, Real.sq_sqrt hden.le]
        ring
      rw [hsq]
      have hfrac : (S.card : ℝ) / ((S.card : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hden]; linarith
      calc (S.card : ℝ) * (ε ^ 2 / (4 * ((S.card : ℝ) + 1)))
        _ = ((S.card : ℝ) / ((S.card : ℝ) + 1)) * (ε ^ 2 / 4) := by field_simp [hden.ne']
        _ ≤ 1 * (ε ^ 2 / 4) := mul_le_mul_of_nonneg_right hfrac (by positivity)
        _ = ε ^ 2 / 4 := one_mul _
    linarith
  nlinarith [norm_nonneg (ratFinsuppToL2 g - u)]

/-- Real Hilbert subspace of Hermitian sequences `u (-k) = conj (u k)` in `L2Freq`. -/
def perHSubmodule : Submodule ℝ L2Freq where
  carrier := {u : L2Freq | ∀ k, u (-k) = starRingEnd ℂ (u k)}
  add_mem' hu hv k := by simp [hu k, hv k]
  zero_mem' k := by simp
  smul_mem' c u hu k := by
    change (c : ℂ) * u (-k) = starRingEnd ℂ ((c : ℂ) * u k)
    rw [hu k, map_mul, Complex.conj_ofReal]

/-- Real Hilbert subspace of Hermitian vertically-odd sequences in `L2Freq`. -/
def perOddHSubmodule : Submodule ℝ L2Freq where
  carrier := {u : L2Freq | (∀ k, u (-k) = starRingEnd ℂ (u k)) ∧ ∀ k, u (flipZ k) = -u k}
  add_mem' hu hv := ⟨fun k ↦ by simp [hu.1 k, hv.1 k], fun k ↦ by simp [hu.2 k, hv.2 k]; ring⟩
  zero_mem' := ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  smul_mem' c u hu := ⟨fun k ↦ by
      change (c : ℂ) * u (-k) = starRingEnd ℂ ((c : ℂ) * u k)
      rw [hu.1 k, map_mul, Complex.conj_ofReal],
    fun k ↦ by
      change (c : ℂ) * u (flipZ k) = -((c : ℂ) * u k)
      rw [hu.2 k, mul_neg]⟩

/-- Real Hilbert subspace of Hermitian vertically-even sequences in `L2Freq`. -/
def perEvenHSubmodule : Submodule ℝ L2Freq where
  carrier := {u : L2Freq | (∀ k, u (-k) = starRingEnd ℂ (u k)) ∧ ∀ k, u (flipZ k) = u k}
  add_mem' hu hv := ⟨fun k ↦ by simp [hu.1 k, hv.1 k], fun k ↦ by simp [hu.2 k, hv.2 k]⟩
  zero_mem' := ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  smul_mem' c u hu := ⟨fun k ↦ by
      change (c : ℂ) * u (-k) = starRingEnd ℂ ((c : ℂ) * u k)
      rw [hu.1 k, map_mul, Complex.conj_ofReal],
    fun k ↦ by
      change (c : ℂ) * u (flipZ k) = (c : ℂ) * u k
      rw [hu.2 k]⟩

theorem isClosed_perHSubmodule : IsClosed (perHSubmodule : Set L2Freq) := by
  have heq : (perHSubmodule : Set L2Freq) =
      ⋂ k : Fin 3 → ℤ, {u : L2Freq | u (-k) = starRingEnd ℂ (u k)} := by
    ext u; simp [perHSubmodule]
  rw [heq]
  exact isClosed_iInter fun k ↦ isClosed_eq (continuous_eval_L2Freq (-k))
    (Complex.continuous_conj.comp (continuous_eval_L2Freq k))

theorem isClosed_perOddHSubmodule : IsClosed (perOddHSubmodule : Set L2Freq) := by
  have heq : (perOddHSubmodule : Set L2Freq) =
      (perHSubmodule : Set L2Freq) ∩
        ⋂ k : Fin 3 → ℤ, {u : L2Freq | u (flipZ k) = -u k} := by
    ext u; simp [perOddHSubmodule, perHSubmodule]
  rw [heq]
  exact isClosed_perHSubmodule.inter (isClosed_iInter fun k ↦
    isClosed_eq (continuous_eval_L2Freq (flipZ k)) (continuous_neg.comp (continuous_eval_L2Freq k)))

theorem isClosed_perEvenHSubmodule : IsClosed (perEvenHSubmodule : Set L2Freq) := by
  have heq : (perEvenHSubmodule : Set L2Freq) =
      (perHSubmodule : Set L2Freq) ∩
        ⋂ k : Fin 3 → ℤ, {u : L2Freq | u (flipZ k) = u k} := by
    ext u; simp [perEvenHSubmodule, perHSubmodule]
  rw [heq]
  exact isClosed_perHSubmodule.inter (isClosed_iInter fun k ↦
    isClosed_eq (continuous_eval_L2Freq (flipZ k)) (continuous_eval_L2Freq k))

/-- Type alias for the real Hilbert space of Hermitian weighted Fourier sequences. -/
abbrev PerH : Type := perHSubmodule

/-- Type alias for the real Hilbert space of Hermitian vertically-odd weighted Fourier sequences. -/
abbrev PerOddH : Type := perOddHSubmodule

/-- Type alias for the real Hilbert space of Hermitian vertically-even weighted
Fourier sequences. -/
abbrev PerEvenH : Type := perEvenHSubmodule

instance completeSpace_PerH : CompleteSpace PerH :=
  isClosed_perHSubmodule.completeSpace_coe
instance completeSpace_PerOddH : CompleteSpace PerOddH :=
  isClosed_perOddHSubmodule.completeSpace_coe
instance completeSpace_PerEvenH : CompleteSpace PerEvenH :=
  isClosed_perEvenHSubmodule.completeSpace_coe

/-- Isometric embedding `PerOddH →ₗᵢ[ℝ] PerH`. -/
def perOddToPerH : PerOddH →ₗᵢ[ℝ] PerH where
  toFun u := ⟨u.1, u.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp] theorem perOddToPerH_val (u : PerOddH) : (perOddToPerH u).1 = u.1 := rfl

/-- Isometric embedding `PerEvenH →ₗᵢ[ℝ] PerH`. -/
def perEvenToPerH : PerEvenH →ₗᵢ[ℝ] PerH where
  toFun u := ⟨u.1, u.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp] theorem perEvenToPerH_val (u : PerEvenH) : (perEvenToPerH u).1 = u.1 := rfl

/-- Construct a `PerH` element from a square-summable Hermitian sequence. -/
def PerH.ofSummable (f : (Fin 3 → ℤ) → ℂ) (hf : Summable fun k ↦ ‖f k‖ ^ 2)
    (hherm : ∀ k, f (-k) = starRingEnd ℂ (f k)) : PerH :=
  ⟨L2Freq.ofSummable f hf, hherm⟩

/-- Construct a `PerOddH` element from a square-summable Hermitian vertically-odd sequence. -/
def PerOddH.ofSummable (f : (Fin 3 → ℤ) → ℂ) (hf : Summable fun k ↦ ‖f k‖ ^ 2)
    (hherm : ∀ k, f (-k) = starRingEnd ℂ (f k)) (hodd : ∀ k, f (flipZ k) = -f k) : PerOddH :=
  ⟨L2Freq.ofSummable f hf, hherm, hodd⟩

@[simp] theorem PerH.ofSummable_apply (f : (Fin 3 → ℤ) → ℂ) (hf : Summable fun k ↦ ‖f k‖ ^ 2)
    (hherm : ∀ k, f (-k) = starRingEnd ℂ (f k)) (k : Fin 3 → ℤ) :
    (PerH.ofSummable f hf hherm).1 k = f k := rfl

@[simp] theorem PerOddH.ofSummable_apply (f : (Fin 3 → ℤ) → ℂ) (hf : Summable fun k ↦ ‖f k‖ ^ 2)
    (hherm : ∀ k, f (-k) = starRingEnd ℂ (f k)) (hodd : ∀ k, f (flipZ k) = -f k) (k : Fin 3 → ℤ) :
    (PerOddH.ofSummable f hf hherm hodd).1 k = f k := rfl

theorem norm_sq_PerH (u : PerH) : ‖u‖ ^ 2 = ∑' k, ‖u.1 k‖ ^ 2 := norm_sq_L2Freq u.1

theorem inner_PerH (u v : PerH) : ⟪u, v⟫ = ∑' k, (starRingEnd ℂ (u.1 k) * v.1 k).re :=
  inner_L2Freq u.1 v.1

theorem norm_sq_PerOddH (u : PerOddH) : ‖u‖ ^ 2 = ∑' k, ‖u.1 k‖ ^ 2 := norm_sq_L2Freq u.1

theorem inner_PerOddH (u v : PerOddH) : ⟪u, v⟫ = ∑' k, (starRingEnd ℂ (u.1 k) * v.1 k).re :=
  inner_L2Freq u.1 v.1

/-- Symmetric lattice cube `[-N, N]^3 ⊂ ℤ^3`, invariant under `k ↦ -k` and `flipZ`. -/
def symBox (N : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)

theorem mem_symBox_iff {N : ℕ} {k : Fin 3 → ℤ} :
    k ∈ symBox N ↔ ∀ j : Fin 3, -(N : ℤ) ≤ k j ∧ k j ≤ (N : ℤ) := by
  simp [symBox, Fintype.mem_piFinset, Finset.mem_Icc]

theorem neg_mem_symBox_iff {N : ℕ} {k : Fin 3 → ℤ} : -k ∈ symBox N ↔ k ∈ symBox N := by
  simp only [mem_symBox_iff, Pi.neg_apply]
  exact ⟨fun h j ↦ ⟨by linarith [(h j).2], by linarith [(h j).1]⟩,
    fun h j ↦ ⟨by linarith [(h j).2], by linarith [(h j).1]⟩⟩

theorem flipZ_mem_symBox_iff {N : ℕ} {k : Fin 3 → ℤ} : flipZ k ∈ symBox N ↔ k ∈ symBox N := by
  simp only [mem_symBox_iff, flipZ_def]
  constructor
  · intro h j; fin_cases j
    · simpa using h 0
    · simpa using h 1
    · have h2 := h 2
      simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
      change -(N : ℤ) ≤ k 2 ∧ k 2 ≤ (N : ℤ)
      exact ⟨by linarith, by linarith⟩
  · intro h j; fin_cases j
    · simpa using h 0
    · simpa using h 1
    · have h2 := h 2
      change -(N : ℤ) ≤ ![k 0, k 1, -k 2] 2 ∧ ![k 0, k 1, -k 2] 2 ≤ (N : ℤ)
      simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      exact ⟨by linarith, by linarith⟩

/-- Symmetric Fourier truncation of `u : PerH` to `symBox N`. -/
def truncPerH (N : ℕ) (u : PerH) : PerH :=
  PerH.ofSummable (fun k ↦ if k ∈ symBox N then u.1 k else 0)
    (summable_of_ne_finset_zero (s := symBox N) fun k hk ↦ by simp [hk])
    fun k ↦ by
      by_cases hk : k ∈ symBox N
      · simp [hk, neg_mem_symBox_iff, u.2 k]
      · simp [hk, neg_mem_symBox_iff]

/-- Symmetric Fourier truncation of `u : PerOddH` to `symBox N`. -/
def truncPerOdd (N : ℕ) (u : PerOddH) : PerOddH :=
  PerOddH.ofSummable (fun k ↦ if k ∈ symBox N then u.1 k else 0)
    (summable_of_ne_finset_zero (s := symBox N) fun k hk ↦ by simp [hk])
    (fun k ↦ by
      by_cases hk : k ∈ symBox N
      · simp [hk, neg_mem_symBox_iff, u.2.1 k]
      · simp [hk, neg_mem_symBox_iff])
    (fun k ↦ by
      by_cases hk : k ∈ symBox N
      · simp [hk, flipZ_mem_symBox_iff, u.2.2 k]
      · simp [hk, flipZ_mem_symBox_iff])

@[simp] theorem truncPerH_apply (N : ℕ) (u : PerH) (k : Fin 3 → ℤ) :
    (truncPerH N u).1 k = if k ∈ symBox N then u.1 k else 0 := by
  simp only [truncPerH, PerH.ofSummable_apply]

@[simp] theorem truncPerOdd_apply (N : ℕ) (u : PerOddH) (k : Fin 3 → ℤ) :
    (truncPerOdd N u).1 k = if k ∈ symBox N then u.1 k else 0 := by
  simp only [truncPerOdd, PerOddH.ofSummable_apply]

theorem tendsto_truncPerH (u : PerH) : Tendsto (fun N ↦ truncPerH N u) atTop (𝓝 u) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsum : Tendsto (fun s : Finset (Fin 3 → ℤ) ↦ ∑ b ∈ s, ‖u.1 b‖ ^ 2) atTop (𝓝 (‖u.1‖ ^ 2)) :=
    hasSum_norm_sq_L2Freq u.1
  rw [Metric.tendsto_atTop] at hsum
  obtain ⟨S, hS⟩ := hsum (ε ^ 2) (by positivity)
  let N0 : ℕ := S.sup fun k ↦ max (k 0).natAbs (max (k 1).natAbs (k 2).natAbs)
  refine ⟨N0, fun N hN ↦ ?_⟩
  have hsub : S ⊆ symBox N := by
    intro k hk
    rw [mem_symBox_iff]
    have hle : max (k 0).natAbs (max (k 1).natAbs (k 2).natAbs) ≤ N :=
      (Finset.le_sup (f := fun k : Fin 3 → ℤ ↦ max (k 0).natAbs
        (max (k 1).natAbs (k 2).natAbs)) hk).trans hN
    intro j
    have hj : (k j).natAbs ≤ N := by
      fin_cases j
      · exact (le_max_left _ _).trans hle
      · exact ((le_max_left _ _).trans (le_max_right _ _)).trans hle
      · exact ((le_max_right _ _).trans (le_max_right _ _)).trans hle
    have habs : |k j| ≤ (N : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact Int.ofNat_le.mpr hj
    exact abs_le.mp habs
  have hdist := hS (symBox N) hsub
  rw [Real.dist_eq, norm_sq_L2Freq] at hdist
  have hsq : ‖truncPerH N u - u‖ ^ 2 = (∑' k, ‖u.1 k‖ ^ 2) - ∑ k ∈ symBox N, ‖u.1 k‖ ^ 2 := by
    rw [norm_sq_PerH]
    have h1 : Summable (fun k ↦ if k ∈ symBox N then ‖u.1 k‖ ^ 2 else (0 : ℝ)) :=
      summable_of_ne_finset_zero (s := symBox N) fun k hk ↦ by simp [hk]
    have h2 : Summable (fun k ↦ ‖(truncPerH N u - u).1 k‖ ^ 2) :=
      (hasSum_norm_sq_L2Freq (truncPerH N u - u).1).summable
    have hadd : (fun k ↦ ‖u.1 k‖ ^ 2) = fun k ↦
        (if k ∈ symBox N then ‖u.1 k‖ ^ 2 else (0 : ℝ)) + ‖(truncPerH N u - u).1 k‖ ^ 2 := by
      ext k
      change ‖u.1 k‖ ^ 2 = (if k ∈ symBox N then ‖u.1 k‖ ^ 2 else 0) +
        ‖(if k ∈ symBox N then u.1 k else 0) - u.1 k‖ ^ 2
      by_cases hk : k ∈ symBox N <;> simp [hk]
    have hts : ∑' k, (if k ∈ symBox N then ‖u.1 k‖ ^ 2 else (0 : ℝ)) =
        ∑ k ∈ symBox N, ‖u.1 k‖ ^ 2 := by
      rw [tsum_eq_sum (s := symBox N) fun k hk ↦ by simp [hk]]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
    have hsplit : ∑' k, ‖u.1 k‖ ^ 2 =
        (∑ k ∈ symBox N, ‖u.1 k‖ ^ 2) + ∑' k, ‖(truncPerH N u - u).1 k‖ ^ 2 := by
      calc ∑' k, ‖u.1 k‖ ^ 2
        _ = ∑' k, ((if k ∈ symBox N then ‖u.1 k‖ ^ 2 else (0 : ℝ)) +
            ‖(truncPerH N u - u).1 k‖ ^ 2) := by rw [hadd]
        _ = (∑' k, if k ∈ symBox N then ‖u.1 k‖ ^ 2 else (0 : ℝ)) +
            ∑' k, ‖(truncPerH N u - u).1 k‖ ^ 2 := h1.tsum_add h2
        _ = (∑ k ∈ symBox N, ‖u.1 k‖ ^ 2) +
            ∑' k, ‖(truncPerH N u - u).1 k‖ ^ 2 := by rw [hts]
    linarith
  rw [dist_eq_norm]
  have hlt : ‖truncPerH N u - u‖ ^ 2 < ε ^ 2 := by
    rw [hsq]; linarith [(abs_lt.mp hdist).1]
  nlinarith [norm_nonneg (truncPerH N u - u)]

theorem tendsto_truncPerOdd (u : PerOddH) : Tendsto (fun N ↦ truncPerOdd N u) atTop (𝓝 u) := by
  have h := tendsto_truncPerH (perOddToPerH u)
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  obtain ⟨N0, hN0⟩ := h ε hε
  refine ⟨N0, fun N hN ↦ ?_⟩
  have heq : perOddToPerH (truncPerOdd N u) = truncPerH N (perOddToPerH u) := rfl
  have hdist : dist (truncPerOdd N u) u = dist (perOddToPerH (truncPerOdd N u)) (perOddToPerH u) :=
    (perOddToPerH.isometry.dist_eq _ _).symm
  rw [hdist, heq]
  exact hN0 N hN

end HilbertSpaces

/-! ### 2. Unweighted Fourier coefficients, Sobolev embeddings, and modal derivatives -/

section ModalOperators

/-- Unweighted Fourier mode coefficient $\hat u(k) = w_m(k)^{-1/2} u_k$ for $u \in \mathrm{PerH}$
at Sobolev order $m$. -/
def modeCoeff (L₁ L₂ h : ℝ) (m : ℕ) (u : PerH) (k : Fin 3 → ℤ) : ℂ :=
  ((Real.sqrt (sobolevWeight L₁ L₂ h m k) : ℝ) : ℂ)⁻¹ * u.1 k

theorem modeCoeff_def (L₁ L₂ h : ℝ) (m : ℕ) (u : PerH) (k : Fin 3 → ℤ) :
    modeCoeff L₁ L₂ h m u k =
      ((Real.sqrt (sobolevWeight L₁ L₂ h m k) : ℝ) : ℂ)⁻¹ * u.1 k := rfl

theorem modeCoeff_zero (L₁ L₂ h : ℝ) (u : PerH) (k : Fin 3 → ℤ) :
    modeCoeff L₁ L₂ h 0 u k = u.1 k := by
  simp [modeCoeff, sobolevWeight_zero]

theorem modeCoeff_neg (L₁ L₂ h : ℝ) (m : ℕ) (u : PerH) (k : Fin 3 → ℤ) :
    modeCoeff L₁ L₂ h m u (-k) = starRingEnd ℂ (modeCoeff L₁ L₂ h m u k) := by
  simp only [modeCoeff, sobolevWeight_neg, u.2 k, map_mul, map_inv₀, Complex.conj_ofReal]

theorem modeCoeff_flipZ_of_odd (L₁ L₂ h : ℝ) (m : ℕ) (u : PerOddH) (k : Fin 3 → ℤ) :
    modeCoeff L₁ L₂ h m (perOddToPerH u) (flipZ k) =
      -modeCoeff L₁ L₂ h m (perOddToPerH u) k := by
  simp only [modeCoeff, perOddToPerH_val, sobolevWeight_flipZ, u.2.2 k, mul_neg]

theorem modeCoeff_flipZ_of_even (L₁ L₂ h : ℝ) (m : ℕ) (u : PerEvenH) (k : Fin 3 → ℤ) :
    modeCoeff L₁ L₂ h m (perEvenToPerH u) (flipZ k) =
      modeCoeff L₁ L₂ h m (perEvenToPerH u) k := by
  simp only [modeCoeff, perEvenToPerH_val, sobolevWeight_flipZ, u.2.2 k]

theorem modeCoeff_add (L₁ L₂ h : ℝ) (m : ℕ) (u v : PerH) (k : Fin 3 → ℤ) :
    modeCoeff L₁ L₂ h m (u + v) k = modeCoeff L₁ L₂ h m u k + modeCoeff L₁ L₂ h m v k := by
  simp only [modeCoeff, Submodule.coe_add, lp.coeFn_add, Pi.add_apply, mul_add]

theorem modeCoeff_sub (L₁ L₂ h : ℝ) (m : ℕ) (u v : PerH) (k : Fin 3 → ℤ) :
    modeCoeff L₁ L₂ h m (u - v) k = modeCoeff L₁ L₂ h m u k - modeCoeff L₁ L₂ h m v k := by
  simp only [modeCoeff, Submodule.coe_sub, lp.coeFn_sub, Pi.sub_apply, mul_sub]

theorem modeCoeff_smul (L₁ L₂ h : ℝ) (m : ℕ) (c : ℝ) (u : PerH) (k : Fin 3 → ℤ) :
    modeCoeff L₁ L₂ h m (c • u) k = (c : ℂ) * modeCoeff L₁ L₂ h m u k := by
  simp only [modeCoeff, Submodule.coe_smul_of_tower, lp.coeFn_smul, Pi.smul_apply,
    Complex.real_smul]
  ring

theorem norm_sq_PerH_eq_tsum_modeCoeff (L₁ L₂ h : ℝ) (m : ℕ) (u : PerH) :
    ‖u‖ ^ 2 = ∑' k, sobolevWeight L₁ L₂ h m k * ‖modeCoeff L₁ L₂ h m u k‖ ^ 2 := by
  rw [norm_sq_PerH]
  refine tsum_congr fun k ↦ ?_
  have hw := sobolevWeight_pos L₁ L₂ h m k
  have hsq : Real.sqrt (sobolevWeight L₁ L₂ h m k) ^ 2 = sobolevWeight L₁ L₂ h m k :=
    Real.sq_sqrt hw.le
  simp only [modeCoeff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.mpr hw), mul_pow, inv_pow, hsq]
  field_simp [hw.ne']

theorem inner_PerH_eq_tsum_modeCoeff (L₁ L₂ h : ℝ) (m : ℕ) (u v : PerH) :
    ⟪u, v⟫ = ∑' k, sobolevWeight L₁ L₂ h m k *
      (starRingEnd ℂ (modeCoeff L₁ L₂ h m u k) * modeCoeff L₁ L₂ h m v k).re := by
  rw [inner_PerH]
  refine tsum_congr fun k ↦ ?_
  have hw := sobolevWeight_pos L₁ L₂ h m k
  have hsq : Real.sqrt (sobolevWeight L₁ L₂ h m k) * Real.sqrt (sobolevWeight L₁ L₂ h m k) =
      sobolevWeight L₁ L₂ h m k := Real.mul_self_sqrt hw.le
  simp only [modeCoeff, map_mul, map_inv₀, Complex.conj_ofReal]
  have halg : (((Real.sqrt (sobolevWeight L₁ L₂ h m k) : ℝ) : ℂ)⁻¹ * starRingEnd ℂ (u.1 k)) *
      (((Real.sqrt (sobolevWeight L₁ L₂ h m k) : ℝ) : ℂ)⁻¹ * v.1 k) =
      (((sobolevWeight L₁ L₂ h m k)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ (u.1 k) * v.1 k) := by
    have hinv : ((Real.sqrt (sobolevWeight L₁ L₂ h m k) : ℝ) : ℂ)⁻¹ *
        ((Real.sqrt (sobolevWeight L₁ L₂ h m k) : ℝ) : ℂ)⁻¹ =
        (((sobolevWeight L₁ L₂ h m k)⁻¹ : ℝ) : ℂ) := by
      rw [← mul_inv, ← Complex.ofReal_mul, hsq, Complex.ofReal_inv]
    calc (((Real.sqrt (sobolevWeight L₁ L₂ h m k) : ℝ) : ℂ)⁻¹ * starRingEnd ℂ (u.1 k)) *
          (((Real.sqrt (sobolevWeight L₁ L₂ h m k) : ℝ) : ℂ)⁻¹ * v.1 k)
      _ = (((Real.sqrt (sobolevWeight L₁ L₂ h m k) : ℝ) : ℂ)⁻¹ *
            ((Real.sqrt (sobolevWeight L₁ L₂ h m k) : ℝ) : ℂ)⁻¹) *
            (starRingEnd ℂ (u.1 k) * v.1 k) := by ring
      _ = (((sobolevWeight L₁ L₂ h m k)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ (u.1 k) * v.1 k) := by
            rw [hinv]
  rw [halg, Complex.re_ofReal_mul, ← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]

/-- Diagonal Sobolev embedding weight $\sqrt{w_{m_1}(k) / w_{m_2}(k)} \le 1$. -/
def embedFactor (L₁ L₂ h : ℝ) (m₁ m₂ : ℕ) (k : Fin 3 → ℤ) : ℝ :=
  Real.sqrt (sobolevWeight L₁ L₂ h m₁ k / sobolevWeight L₁ L₂ h m₂ k)

theorem embedFactor_def (L₁ L₂ h : ℝ) (m₁ m₂ : ℕ) (k : Fin 3 → ℤ) :
    embedFactor L₁ L₂ h m₁ m₂ k =
      Real.sqrt (sobolevWeight L₁ L₂ h m₁ k / sobolevWeight L₁ L₂ h m₂ k) := rfl

private lemma embedFactor_pos (L₁ L₂ h : ℝ) (m₁ m₂ : ℕ) (k : Fin 3 → ℤ) :
    0 < embedFactor L₁ L₂ h m₁ m₂ k :=
  Real.sqrt_pos.mpr (div_pos (sobolevWeight_pos L₁ L₂ h m₁ k) (sobolevWeight_pos L₁ L₂ h m₂ k))

private lemma embedFactor_le_one (L₁ L₂ h : ℝ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (k : Fin 3 → ℤ) :
    embedFactor L₁ L₂ h m₁ m₂ k ≤ 1 := by
  refine Real.sqrt_le_one.mpr ((div_le_one (sobolevWeight_pos L₁ L₂ h m₂ k)).mpr ?_)
  exact pow_le_pow_right₀ (by linarith [freqSq_nonneg L₁ L₂ h k]) hm

private lemma embedFactor_neg (L₁ L₂ h : ℝ) (m₁ m₂ : ℕ) (k : Fin 3 → ℤ) :
    embedFactor L₁ L₂ h m₁ m₂ (-k) = embedFactor L₁ L₂ h m₁ m₂ k := by
  simp [embedFactor, sobolevWeight_neg]

private lemma embedFactor_flipZ (L₁ L₂ h : ℝ) (m₁ m₂ : ℕ) (k : Fin 3 → ℤ) :
    embedFactor L₁ L₂ h m₁ m₂ (flipZ k) = embedFactor L₁ L₂ h m₁ m₂ k := by
  simp [embedFactor, sobolevWeight_flipZ]

/-- Continuous Sobolev embedding `embedPerH : PerH →L[ℝ] PerH` from order `m₂` to `m₁ ≤ m₂`,
preserving `modeCoeff`. -/
def embedPerH (L₁ L₂ h : ℝ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) : PerH →L[ℝ] PerH :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ PerH.ofSummable (fun k ↦ (embedFactor L₁ L₂ h m₁ m₂ k : ℂ) * u.1 k)
        ((hasSum_norm_sq_L2Freq u.1).summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (embedFactor_pos L₁ L₂ h m₁ m₂ k), mul_pow]
          have hle : embedFactor L₁ L₂ h m₁ m₂ k ^ 2 ≤ 1 := by
            nlinarith [embedFactor_pos L₁ L₂ h m₁ m₂ k, embedFactor_le_one L₁ L₂ h hm k]
          nlinarith [sq_nonneg ‖u.1 k‖])
        fun k ↦ by
          rw [embedFactor_neg, u.2 k, map_mul, Complex.conj_ofReal]
      map_add' := fun u v ↦ by
        ext k; simp only [PerH.ofSummable_apply, Submodule.coe_add, lp.coeFn_add, Pi.add_apply,
          mul_add]
      map_smul' := fun c u ↦ by
        ext k; simp only [PerH.ofSummable_apply, Submodule.coe_smul_of_tower, lp.coeFn_smul,
          Pi.smul_apply, Complex.real_smul, RingHom.id_apply]; ring }
    1 fun u ↦ by
      rw [one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg u)
      rw [norm_sq_PerH, norm_sq_PerH]
      refine Summable.tsum_le_tsum (fun k ↦ ?_) (hasSum_norm_sq_L2Freq _).summable
        (hasSum_norm_sq_L2Freq u.1).summable
      simp only [LinearMap.coe_mk, AddHom.coe_mk, PerH.ofSummable_apply, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (embedFactor_pos L₁ L₂ h m₁ m₂ k), mul_pow]
      have hle : embedFactor L₁ L₂ h m₁ m₂ k ^ 2 ≤ 1 := by
        nlinarith [embedFactor_pos L₁ L₂ h m₁ m₂ k, embedFactor_le_one L₁ L₂ h hm k]
      nlinarith [sq_nonneg ‖u.1 k‖]

theorem embedPerH_apply_coeff (L₁ L₂ h : ℝ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (u : PerH)
    (k : Fin 3 → ℤ) :
    (embedPerH L₁ L₂ h hm u).1 k = (embedFactor L₁ L₂ h m₁ m₂ k : ℂ) * u.1 k := rfl

theorem norm_embedPerH_le (L₁ L₂ h : ℝ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (u : PerH) :
    ‖embedPerH L₁ L₂ h hm u‖ ≤ ‖u‖ := by
  have hnorm : ‖embedPerH L₁ L₂ h hm‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖embedPerH L₁ L₂ h hm u‖
    _ ≤ ‖embedPerH L₁ L₂ h hm‖ * ‖u‖ := (embedPerH L₁ L₂ h hm).le_opNorm u
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg u)
    _ = ‖u‖ := one_mul _

theorem modeCoeff_embedPerH (L₁ L₂ h : ℝ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (u : PerH) (k : Fin 3 → ℤ) :
    modeCoeff L₁ L₂ h m₁ (embedPerH L₁ L₂ h hm u) k = modeCoeff L₁ L₂ h m₂ u k := by
  simp only [modeCoeff, embedPerH_apply_coeff, embedFactor]
  rw [Real.sqrt_div (sobolevWeight_pos L₁ L₂ h m₁ k).le, Complex.ofReal_div]
  have h1 : (Real.sqrt (sobolevWeight L₁ L₂ h m₁ k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sobolevWeight_pos L₁ L₂ h m₁ k)).ne'
  field_simp [h1]

theorem embedPerH_comp (L₁ L₂ h : ℝ) {m₁ m₂ m₃ : ℕ} (h12 : m₁ ≤ m₂) (h23 : m₂ ≤ m₃) (u : PerH) :
    embedPerH L₁ L₂ h h12 (embedPerH L₁ L₂ h h23 u) = embedPerH L₁ L₂ h (h12.trans h23) u := by
  ext k
  have hmc : modeCoeff L₁ L₂ h m₁ (embedPerH L₁ L₂ h h12 (embedPerH L₁ L₂ h h23 u)) k =
      modeCoeff L₁ L₂ h m₁ (embedPerH L₁ L₂ h (h12.trans h23) u) k := by
    rw [modeCoeff_embedPerH, modeCoeff_embedPerH, modeCoeff_embedPerH]
  simp only [modeCoeff] at hmc
  have hne : ((Real.sqrt (sobolevWeight L₁ L₂ h m₁ k) : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (sobolevWeight_pos L₁ L₂ h m₁ k)).ne')
  exact mul_left_cancel₀ hne hmc

theorem injective_embedPerH (L₁ L₂ h : ℝ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    Function.Injective (embedPerH L₁ L₂ h hm) := by
  intro u v huv
  ext k
  have hk := congrArg (fun z : PerH ↦ z.1 k) huv
  simp only [embedPerH_apply_coeff] at hk
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (embedFactor_pos L₁ L₂ h m₁ m₂ k).ne') hk

theorem denseRange_embedPerH (L₁ L₂ h : ℝ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    DenseRange (embedPerH L₁ L₂ h hm) := by
  intro u
  refine mem_closure_of_tendsto (tendsto_truncPerH u) (Eventually.of_forall fun N ↦ ?_)
  let v : PerH := PerH.ofSummable
    (fun k ↦ if k ∈ symBox N then ((embedFactor L₁ L₂ h m₁ m₂ k : ℂ)⁻¹ * u.1 k) else 0)
    (summable_of_ne_finset_zero (s := symBox N) fun k hk ↦ by simp [hk])
    fun k ↦ by
      by_cases hk : k ∈ symBox N
      · simp [hk, neg_mem_symBox_iff, embedFactor_neg, u.2 k]
      · simp [hk, neg_mem_symBox_iff]
  refine ⟨v, ?_⟩
  ext k
  simp only [embedPerH_apply_coeff, v, truncPerH, PerH.ofSummable_apply]
  by_cases hk : k ∈ symBox N
  · simp only [hk, ↓reduceIte]
    rw [← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (embedFactor_pos L₁ L₂ h m₁ m₂ k).ne'), one_mul]
  · simp [hk]

/-- Continuous Sobolev embedding `embedPerOdd : PerOddH →L[ℝ] PerOddH`
from order `m₂` to `m₁ ≤ m₂`. -/
def embedPerOdd (L₁ L₂ h : ℝ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) : PerOddH →L[ℝ] PerOddH :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨(embedPerH L₁ L₂ h hm (perOddToPerH u)).1,
        (embedPerH L₁ L₂ h hm (perOddToPerH u)).2, fun k ↦ by
          rw [embedPerH_apply_coeff, embedPerH_apply_coeff, perOddToPerH_val,
            embedFactor_flipZ, u.2.2 k, mul_neg]⟩
      map_add' := fun u v ↦ by
        ext k
        simp only [Submodule.coe_add, lp.coeFn_add, Pi.add_apply]
        change (embedPerH L₁ L₂ h hm (perOddToPerH (u + v))).1 k =
          (embedPerH L₁ L₂ h hm (perOddToPerH u)).1 k +
          (embedPerH L₁ L₂ h hm (perOddToPerH v)).1 k
        rw [map_add, map_add]
        rfl
      map_smul' := fun c u ↦ by
        ext k
        simp only [Submodule.coe_smul_of_tower, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
        change (embedPerH L₁ L₂ h hm (perOddToPerH (c • u))).1 k =
          c • (embedPerH L₁ L₂ h hm (perOddToPerH u)).1 k
        rw [map_smul, map_smul]
        rfl }
    1 fun u ↦ by
      change ‖embedPerH L₁ L₂ h hm (perOddToPerH u)‖ ≤ 1 * ‖perOddToPerH u‖
      rw [one_mul]
      exact norm_embedPerH_le L₁ L₂ h hm (perOddToPerH u)

theorem perOddToPerH_embedPerOdd (L₁ L₂ h : ℝ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (u : PerOddH) :
    perOddToPerH (embedPerOdd L₁ L₂ h hm u) = embedPerH L₁ L₂ h hm (perOddToPerH u) := rfl

theorem norm_embedPerOdd_le (L₁ L₂ h : ℝ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (u : PerOddH) :
    ‖embedPerOdd L₁ L₂ h hm u‖ ≤ ‖u‖ := by
  change ‖embedPerH L₁ L₂ h hm (perOddToPerH u)‖ ≤ ‖perOddToPerH u‖
  exact norm_embedPerH_le L₁ L₂ h hm (perOddToPerH u)

theorem embedPerOdd_comp (L₁ L₂ h : ℝ) {m₁ m₂ m₃ : ℕ} (h12 : m₁ ≤ m₂) (h23 : m₂ ≤ m₃)
    (u : PerOddH) :
    embedPerOdd L₁ L₂ h h12 (embedPerOdd L₁ L₂ h h23 u) =
      embedPerOdd L₁ L₂ h (h12.trans h23) u := by
  apply perOddToPerH.injective
  simp only [perOddToPerH_embedPerOdd]
  exact embedPerH_comp L₁ L₂ h h12 h23 (perOddToPerH u)

theorem injective_embedPerOdd (L₁ L₂ h : ℝ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    Function.Injective (embedPerOdd L₁ L₂ h hm) := fun u v huv ↦ by
  apply perOddToPerH.injective
  apply injective_embedPerH L₁ L₂ h hm
  simpa only [perOddToPerH_embedPerOdd] using congrArg perOddToPerH huv

theorem denseRange_embedPerOdd (L₁ L₂ h : ℝ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    DenseRange (embedPerOdd L₁ L₂ h hm) := by
  intro u
  refine mem_closure_of_tendsto (tendsto_truncPerOdd u) (Eventually.of_forall fun N ↦ ?_)
  let v : PerOddH := PerOddH.ofSummable
    (fun k ↦ if k ∈ symBox N then ((embedFactor L₁ L₂ h m₁ m₂ k : ℂ)⁻¹ * u.1 k) else 0)
    (summable_of_ne_finset_zero (s := symBox N) fun k hk ↦ by simp [hk])
    (fun k ↦ by
      by_cases hk : k ∈ symBox N
      · simp [hk, neg_mem_symBox_iff, embedFactor_neg, u.2.1 k]
      · simp [hk, neg_mem_symBox_iff])
    (fun k ↦ by
      by_cases hk : k ∈ symBox N
      · simp [hk, flipZ_mem_symBox_iff, embedFactor_flipZ, u.2.2 k]
      · simp [hk, flipZ_mem_symBox_iff])
  refine ⟨v, ?_⟩
  ext k
  change (embedFactor L₁ L₂ h m₁ m₂ k : ℂ) * v.1 k = (truncPerOdd N u).1 k
  simp only [v, truncPerOdd, PerOddH.ofSummable_apply]
  by_cases hk : k ∈ symBox N
  · simp only [hk, ↓reduceIte]
    rw [← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (embedFactor_pos L₁ L₂ h m₁ m₂ k).ne'), one_mul]
  · simp [hk]

/-- Modal partial derivative multiplier $\frac{i \omega_j(k)}{\sqrt{1 + |\omega(k)|^2}}$. -/
def derivFactor (L₁ L₂ h : ℝ) (j : Fin 3) (k : Fin 3 → ℤ) : ℂ :=
  (Complex.I * (freqVec L₁ L₂ h k j : ℂ)) / ((Real.sqrt (1 + freqSq L₁ L₂ h k) : ℝ) : ℂ)

theorem derivFactor_def (L₁ L₂ h : ℝ) (j : Fin 3) (k : Fin 3 → ℤ) :
    derivFactor L₁ L₂ h j k =
      (Complex.I * (freqVec L₁ L₂ h k j : ℂ)) / ((Real.sqrt (1 + freqSq L₁ L₂ h k) : ℝ) : ℂ) :=
  rfl

private lemma norm_derivFactor_sq (L₁ L₂ h : ℝ) (j : Fin 3) (k : Fin 3 → ℤ) :
    ‖derivFactor L₁ L₂ h j k‖ ^ 2 = freqVec L₁ L₂ h k j ^ 2 / (1 + freqSq L₁ L₂ h k) := by
  have hpos : 0 < 1 + freqSq L₁ L₂ h k := by linarith [freqSq_nonneg L₁ L₂ h k]
  simp only [derivFactor, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, div_pow, sq_abs, Real.sq_sqrt hpos.le]

private lemma norm_derivFactor_le_one (L₁ L₂ h : ℝ) (j : Fin 3) (k : Fin 3 → ℤ) :
    ‖derivFactor L₁ L₂ h j k‖ ≤ 1 := by
  have hpos : 0 < 1 + freqSq L₁ L₂ h k := by linarith [freqSq_nonneg L₁ L₂ h k]
  have hsq : ‖derivFactor L₁ L₂ h j k‖ ^ 2 ≤ 1 := by
    rw [norm_derivFactor_sq, div_le_one hpos]
    have hle : freqVec L₁ L₂ h k j ^ 2 ≤ freqSq L₁ L₂ h k :=
      Finset.single_le_sum (f := fun i : Fin 3 ↦ freqVec L₁ L₂ h k i ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    linarith
  nlinarith [norm_nonneg (derivFactor L₁ L₂ h j k)]

private lemma derivFactor_neg (L₁ L₂ h : ℝ) (j : Fin 3) (k : Fin 3 → ℤ) :
    derivFactor L₁ L₂ h j (-k) = starRingEnd ℂ (derivFactor L₁ L₂ h j k) := by
  simp only [derivFactor, freqVec_neg, freqSq_neg, Complex.ofReal_neg, mul_neg, neg_div,
    map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

/-- Modal partial derivative `derivMode : PerH →L[ℝ] PerH` sending $H^{m+1}$ to $H^m$. -/
def derivMode (L₁ L₂ h : ℝ) (j : Fin 3) : PerH →L[ℝ] PerH :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ PerH.ofSummable (fun k ↦ derivFactor L₁ L₂ h j k * u.1 k)
        ((hasSum_norm_sq_L2Freq u.1).summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ by
          rw [norm_mul, mul_pow]
          have hle : ‖derivFactor L₁ L₂ h j k‖ ^ 2 ≤ 1 := by
            nlinarith [norm_nonneg (derivFactor L₁ L₂ h j k), norm_derivFactor_le_one L₁ L₂ h j k]
          nlinarith [sq_nonneg ‖u.1 k‖])
        fun k ↦ by rw [derivFactor_neg, u.2 k, map_mul]
      map_add' := fun u v ↦ by
        ext k; simp only [PerH.ofSummable_apply, Submodule.coe_add, lp.coeFn_add, Pi.add_apply,
          mul_add]
      map_smul' := fun c u ↦ by
        ext k; simp only [PerH.ofSummable_apply, Submodule.coe_smul_of_tower, lp.coeFn_smul,
          Pi.smul_apply, Complex.real_smul, RingHom.id_apply]; ring }
    1 fun u ↦ by
      rw [one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg u)
      rw [norm_sq_PerH, norm_sq_PerH]
      refine Summable.tsum_le_tsum (fun k ↦ ?_) (hasSum_norm_sq_L2Freq _).summable
        (hasSum_norm_sq_L2Freq u.1).summable
      simp only [LinearMap.coe_mk, AddHom.coe_mk, PerH.ofSummable_apply, norm_mul, mul_pow]
      have hle : ‖derivFactor L₁ L₂ h j k‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (derivFactor L₁ L₂ h j k), norm_derivFactor_le_one L₁ L₂ h j k]
      nlinarith [sq_nonneg ‖u.1 k‖]

theorem derivMode_apply_coeff (L₁ L₂ h : ℝ) (j : Fin 3) (u : PerH) (k : Fin 3 → ℤ) :
    (derivMode L₁ L₂ h j u).1 k = derivFactor L₁ L₂ h j k * u.1 k := rfl

theorem norm_derivMode_le (L₁ L₂ h : ℝ) (j : Fin 3) (u : PerH) :
    ‖derivMode L₁ L₂ h j u‖ ≤ ‖u‖ := by
  have hnorm : ‖derivMode L₁ L₂ h j‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖derivMode L₁ L₂ h j u‖
    _ ≤ ‖derivMode L₁ L₂ h j‖ * ‖u‖ := (derivMode L₁ L₂ h j).le_opNorm u
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg u)
    _ = ‖u‖ := one_mul _

theorem modeCoeff_derivMode (L₁ L₂ h : ℝ) (j : Fin 3) (m : ℕ) (u : PerH) (k : Fin 3 → ℤ) :
    modeCoeff L₁ L₂ h m (derivMode L₁ L₂ h j u) k =
      (Complex.I * (freqVec L₁ L₂ h k j : ℂ)) * modeCoeff L₁ L₂ h (m + 1) u k := by
  simp only [modeCoeff, derivMode_apply_coeff, derivFactor, sobolevWeight_def, pow_succ]
  rw [Real.sqrt_mul (pow_nonneg (by linarith [freqSq_nonneg L₁ L₂ h k]) m), Complex.ofReal_mul]
  have h1 : (Real.sqrt ((1 + freqSq L₁ L₂ h k) ^ m) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sobolevWeight_pos L₁ L₂ h m k)).ne'
  have h2 : (Real.sqrt (1 + freqSq L₁ L₂ h k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith [freqSq_nonneg L₁ L₂ h k])).ne'
  field_simp [h1, h2]

theorem derivMode_comm (L₁ L₂ h : ℝ) (j₁ j₂ : Fin 3) (u : PerH) :
    derivMode L₁ L₂ h j₁ (derivMode L₁ L₂ h j₂ u) =
      derivMode L₁ L₂ h j₂ (derivMode L₁ L₂ h j₁ u) := by
  ext k
  simp only [derivMode_apply_coeff]
  ring

theorem derivMode_comm_embedPerH (L₁ L₂ h : ℝ) (j : Fin 3) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (u : PerH) :
    embedPerH L₁ L₂ h hm (derivMode L₁ L₂ h j u) =
      derivMode L₁ L₂ h j (embedPerH L₁ L₂ h (Nat.succ_le_succ hm) u) := by
  ext k
  have h1 := modeCoeff_embedPerH L₁ L₂ h hm (derivMode L₁ L₂ h j u) k
  rw [modeCoeff_derivMode] at h1
  have h2 := modeCoeff_derivMode L₁ L₂ h j m₁ (embedPerH L₁ L₂ h (Nat.succ_le_succ hm) u) k
  rw [modeCoeff_embedPerH] at h2
  have hmc : modeCoeff L₁ L₂ h m₁ (embedPerH L₁ L₂ h hm (derivMode L₁ L₂ h j u)) k =
      modeCoeff L₁ L₂ h m₁ (derivMode L₁ L₂ h j (embedPerH L₁ L₂ h (Nat.succ_le_succ hm) u)) k :=
    h1.trans h2.symm
  simp only [modeCoeff] at hmc
  have hne : ((Real.sqrt (sobolevWeight L₁ L₂ h m₁ k) : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (sobolevWeight_pos L₁ L₂ h m₁ k)).ne')
  exact mul_left_cancel₀ hne hmc

/-- Exact Pythagorean norm decomposition
$\|u\|_{H^{m+1}}^2 = \|u\|_{H^m}^2 + \sum_j \|\partial_j u\|_{H^m}^2$. -/
theorem norm_sq_eq_embed_add_sum_derivMode (L₁ L₂ h : ℝ) (m : ℕ) (u : PerH) :
    ‖u‖ ^ 2 = ‖embedPerH L₁ L₂ h (Nat.le_succ m) u‖ ^ 2 +
      ∑ j : Fin 3, ‖derivMode L₁ L₂ h j u‖ ^ 2 := by
  rw [norm_sq_PerH, norm_sq_PerH]
  simp_rw [norm_sq_PerH]
  rw [← Summable.tsum_finsetSum fun j _ ↦
        (hasSum_norm_sq_L2Freq (derivMode L₁ L₂ h j u).1).summable,
    ← ((hasSum_norm_sq_L2Freq (embedPerH L₁ L₂ h (Nat.le_succ m) u).1).summable).tsum_add
      (summable_sum fun j _ ↦ (hasSum_norm_sq_L2Freq (derivMode L₁ L₂ h j u).1).summable)]
  refine tsum_congr fun k ↦ ?_
  have hpos : 0 < 1 + freqSq L₁ L₂ h k := by linarith [freqSq_nonneg L₁ L₂ h k]
  have hemb : embedFactor L₁ L₂ h m (m + 1) k ^ 2 = (1 + freqSq L₁ L₂ h k)⁻¹ := by
    rw [embedFactor, Real.sq_sqrt
      (div_nonneg (sobolevWeight_pos L₁ L₂ h m k).le (sobolevWeight_pos L₁ L₂ h (m + 1) k).le)]
    simp only [sobolevWeight_def, pow_succ]
    rw [div_mul_eq_div_div, div_self (pow_pos hpos m).ne', one_div]
  simp only [embedPerH_apply_coeff, derivMode_apply_coeff, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (embedFactor_pos L₁ L₂ h m (m + 1) k),
    hemb, norm_derivFactor_sq]
  rw [← Finset.sum_mul, ← Finset.sum_div, ← add_mul]
  change ‖u.1 k‖ ^ 2 = ((1 + freqSq L₁ L₂ h k)⁻¹ + freqSq L₁ L₂ h k / (1 + freqSq L₁ L₂ h k)) *
    ‖u.1 k‖ ^ 2
  have hsum1 : (1 + freqSq L₁ L₂ h k)⁻¹ + freqSq L₁ L₂ h k / (1 + freqSq L₁ L₂ h k) = 1 := by
    field_simp [hpos.ne']
  rw [hsum1, one_mul]

/-- Exact inner product decomposition
$\langle u, v \rangle_{H^{m+1}} = \langle u, v \rangle_{H^m} +
\sum_j \langle \partial_j u, \partial_j v \rangle_{H^m}$. -/
theorem inner_eq_embed_add_sum_derivMode (L₁ L₂ h : ℝ) (m : ℕ) (u v : PerH) :
    ⟪u, v⟫ = ⟪embedPerH L₁ L₂ h (Nat.le_succ m) u, embedPerH L₁ L₂ h (Nat.le_succ m) v⟫ +
      ∑ j : Fin 3, ⟪derivMode L₁ L₂ h j u, derivMode L₁ L₂ h j v⟫ := by
  have hpol : ∀ x y : PerH, ⟪x, y⟫ = (‖x + y‖ ^ 2 - ‖x‖ ^ 2 - ‖y‖ ^ 2) / 2 := fun x y ↦ by
    rw [norm_add_sq_real]; ring
  rw [hpol u v, hpol (embedPerH L₁ L₂ h (Nat.le_succ m) u) (embedPerH L₁ L₂ h (Nat.le_succ m) v)]
  simp_rw [hpol (derivMode L₁ L₂ h _ u) (derivMode L₁ L₂ h _ v), ← map_add]
  have h1 := norm_sq_eq_embed_add_sum_derivMode L₁ L₂ h m (u + v)
  have h2 := norm_sq_eq_embed_add_sum_derivMode L₁ L₂ h m u
  have h3 := norm_sq_eq_embed_add_sum_derivMode L₁ L₂ h m v
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  linarith

/-- Modal integration by parts in `PerH`:
$\langle \partial_j u, \iota v \rangle_{H^m} = -\langle \iota u, \partial_j v \rangle_{H^m}$. -/
theorem inner_derivMode_embedPerH (L₁ L₂ h : ℝ) (j : Fin 3) (m : ℕ) (u v : PerH) :
    ⟪derivMode L₁ L₂ h j u, embedPerH L₁ L₂ h (Nat.le_succ m) v⟫ =
      -⟪embedPerH L₁ L₂ h (Nat.le_succ m) u, derivMode L₁ L₂ h j v⟫ := by
  rw [inner_PerH, inner_PerH, ← tsum_neg]
  refine tsum_congr fun k ↦ ?_
  simp only [derivMode_apply_coeff, embedPerH_apply_coeff, derivFactor, map_mul, map_div₀,
    Complex.conj_I, Complex.conj_ofReal]
  rw [← Complex.neg_re]
  congr 1
  ring

/-- Parity preservation: horizontal modal derivatives map `PerOddH` into `PerOddH`. -/
theorem derivMode_mem_perOdd_of_horiz (L₁ L₂ h : ℝ) (i : Fin 2) (u : PerOddH) :
    (derivMode L₁ L₂ h i.castSucc (perOddToPerH u)).1 ∈ perOddHSubmodule := by
  refine ⟨(derivMode L₁ L₂ h i.castSucc (perOddToPerH u)).2, fun k ↦ ?_⟩
  rw [derivMode_apply_coeff, derivMode_apply_coeff, perOddToPerH_val]
  have hfreq : freqVec L₁ L₂ h (flipZ k) i.castSucc = freqVec L₁ L₂ h k i.castSucc := by
    rw [freqVec_flipZ]
    fin_cases i <;> simp
  have hdf : derivFactor L₁ L₂ h i.castSucc (flipZ k) = derivFactor L₁ L₂ h i.castSucc k := by
    simp only [derivFactor, hfreq, freqSq_flipZ]
  rw [hdf, u.2.2 k, mul_neg]

/-- Parity reversal: vertical modal derivative maps `PerOddH` into `PerEvenH`. -/
theorem derivMode_mem_perEven_of_odd (L₁ L₂ h : ℝ) (u : PerOddH) :
    (derivMode L₁ L₂ h 2 (perOddToPerH u)).1 ∈ perEvenHSubmodule := by
  refine ⟨(derivMode L₁ L₂ h 2 (perOddToPerH u)).2, fun k ↦ ?_⟩
  rw [derivMode_apply_coeff, derivMode_apply_coeff, perOddToPerH_val]
  have hfreq2 : freqVec L₁ L₂ h (flipZ k) 2 = -freqVec L₁ L₂ h k 2 := by
    rw [freqVec_flipZ]; simp
  have hdf : derivFactor L₁ L₂ h 2 (flipZ k) = -derivFactor L₁ L₂ h 2 k := by
    simp only [derivFactor, hfreq2, freqSq_flipZ, Complex.ofReal_neg, mul_neg, neg_div]
  rw [hdf, u.2.2 k, neg_mul_neg]

/-- Parity reversal: vertical modal derivative maps `PerEvenH` into `PerOddH`. -/
theorem derivMode_mem_perOdd_of_even (L₁ L₂ h : ℝ) (u : PerEvenH) :
    (derivMode L₁ L₂ h 2 (perEvenToPerH u)).1 ∈ perOddHSubmodule := by
  refine ⟨(derivMode L₁ L₂ h 2 (perEvenToPerH u)).2, fun k ↦ ?_⟩
  rw [derivMode_apply_coeff, derivMode_apply_coeff, perEvenToPerH_val]
  have hfreq2 : freqVec L₁ L₂ h (flipZ k) 2 = -freqVec L₁ L₂ h k 2 := by
    rw [freqVec_flipZ]; simp
  have hdf : derivFactor L₁ L₂ h 2 (flipZ k) = -derivFactor L₁ L₂ h 2 k := by
    simp only [derivFactor, hfreq2, freqSq_flipZ, Complex.ofReal_neg, mul_neg, neg_div]
  rw [hdf, u.2.2 k, neg_mul]

/-- Horizontal modal derivative restricted to `PerOddH →L[ℝ] PerOddH`. -/
def derivModeOddHoriz (L₁ L₂ h : ℝ) (i : Fin 2) : PerOddH →L[ℝ] PerOddH :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨(derivMode L₁ L₂ h i.castSucc (perOddToPerH u)).1,
        derivMode_mem_perOdd_of_horiz L₁ L₂ h i u⟩
      map_add' := fun u v ↦ by
        ext k
        simp only [Submodule.coe_add, lp.coeFn_add, Pi.add_apply]
        change (derivMode L₁ L₂ h i.castSucc (perOddToPerH (u + v))).1 k =
          (derivMode L₁ L₂ h i.castSucc (perOddToPerH u)).1 k +
          (derivMode L₁ L₂ h i.castSucc (perOddToPerH v)).1 k
        rw [map_add, map_add]
        rfl
      map_smul' := fun c u ↦ by
        ext k
        simp only [Submodule.coe_smul_of_tower, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
        change (derivMode L₁ L₂ h i.castSucc (perOddToPerH (c • u))).1 k =
          c • (derivMode L₁ L₂ h i.castSucc (perOddToPerH u)).1 k
        rw [map_smul, map_smul]
        rfl }
    1 fun u ↦ by
      change ‖derivMode L₁ L₂ h i.castSucc (perOddToPerH u)‖ ≤ 1 * ‖perOddToPerH u‖
      rw [one_mul]
      exact norm_derivMode_le L₁ L₂ h i.castSucc (perOddToPerH u)

/-- Modal partial derivative from `PerOddH` into `PerH` for any direction `j : Fin 3`. -/
def derivModeOdd (L₁ L₂ h : ℝ) (j : Fin 3) : PerOddH →L[ℝ] PerH :=
  (derivMode L₁ L₂ h j).comp perOddToPerH.toContinuousLinearMap

@[simp] theorem derivModeOdd_apply (L₁ L₂ h : ℝ) (j : Fin 3) (u : PerOddH) :
    derivModeOdd L₁ L₂ h j u = derivMode L₁ L₂ h j (perOddToPerH u) := rfl

end ModalOperators

end TauCeti.PDE
