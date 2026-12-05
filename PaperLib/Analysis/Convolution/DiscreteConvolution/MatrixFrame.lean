/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Convolution.DiscreteConvolution.MatrixInvertibility
public import PaperLib.Analysis.InnerProductSpace.MinimalFrame
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

/-!
# Matrix Convolution Frames, Dual Frames, and Riesz Bases on $\ell^2(\Lambda)^N$

This file establishes the frame-theoretic characterization of matrix discrete convolution
systems on $\ell^2(\Lambda)^N$: Bessel families, Hilbert frames, dual frames via left-inverse
transfer matrices and the algebraic Moore–Penrose pseudo-inverse, infinity of dual frames in the
strictly rectangular case $M > N$, and square Riesz bases with unique biorthogonal duals when
$M = N$.

## Main declarations

* `PaperLib.DiscreteConvolution.seqProdEquivLpProd`: canonical Hilbert-space flattening
  `SeqProd κ ι ≃ₗᵢ[ℂ] lp (fun _ : κ × ι ↦ ℂ) 2`.
* `PaperLib.DiscreteConvolution.convRowFamily`, `PaperLib.DiscreteConvolution.convColFamily`,
  `PaperLib.DiscreteConvolution.convColFamily_eq_convRowFamily_matrixAdjoint`,
  `PaperLib.DiscreteConvolution.inner_convRowFamily_eq_matrixConvApply`: convolution-generated
  families.
* `PaperLib.DiscreteConvolution.isBesselFamily_convRowFamily`,
  `PaperLib.DiscreteConvolution.analysisCLM_convRowFamily`,
  `PaperLib.DiscreteConvolution.isBesselFamily_convRowFamily_iff`: Bessel characterization.
* `PaperLib.DiscreteConvolution.isHilbertFrame_convRowFamily`,
  `PaperLib.DiscreteConvolution.isHilbertFrame_convRowFamily_iff`,
  `PaperLib.DiscreteConvolution.isHilbertFrame_convRowFamily_of_isEmpty`: Hilbert frame
  characterization.
* `PaperLib.DiscreteConvolution.comp_matrixConvCLM_eq_id_iff`,
  `PaperLib.DiscreteConvolution.hasSum_convRowFamily_smul_convColFamily_iff`,
  `PaperLib.DiscreteConvolution.dual_frames_of_comp_matrixConvCLM_eq_id`,
  `PaperLib.DiscreteConvolution.kernelOfTransfer`,
  `PaperLib.DiscreteConvolution.moorePenroseKernel`,
  `PaperLib.DiscreteConvolution.leftInverseKernelOfParam`,
  `PaperLib.DiscreteConvolution.infinite_dual_frames_of_card_lt`: dual frames and Moore–Penrose
  inverse.
* `PaperLib.DiscreteConvolution.isRieszBasis_convRowFamily`,
  `PaperLib.DiscreteConvolution.isRieszBasis_convRowFamily_iff`,
  `PaperLib.DiscreteConvolution.isRieszBasis_convRowFamily_of_isEmpty`,
  `PaperLib.DiscreteConvolution.convColFamily_moorePenroseKernel_eq_dualFamily`: square Riesz
  basis and unique dual characterization.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set Module
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Matrix

namespace PaperLib.DiscreteConvolution

section Flattening

variable {κ ι : Type*} [Fintype κ]

private theorem hasSum_seqProd_norm_sq (c : SeqProd κ ι) :
    HasSum (fun p : κ × ι ↦ ‖c p.1 p.2‖ ^ 2) (∑ j : κ, ‖c j‖ ^ 2) := by
  classical
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hsingle : ∀ j : κ,
      HasSum (fun p : κ × ι ↦ if p.1 = j then ‖c j p.2‖ ^ 2 else 0) (‖c j‖ ^ 2) := fun j ↦ by
    have hj : HasSum (fun k : ι ↦ ‖c j k‖ ^ 2) (‖c j‖ ^ 2) := by
      simpa [h2, Real.rpow_two] using lp.hasSum_norm (p := 2) (by norm_num) (c j)
    have hinj : Function.Injective (fun k : ι ↦ (j, k)) := fun _ _ h ↦ (Prod.ext_iff.mp h).2
    refine (hinj.hasSum_iff fun p hp ↦ ?_).mp (by simpa [Function.comp_def] using hj)
    rcases eq_or_ne p.1 j with h1 | h1
    · exact False.elim (hp ⟨p.2, Prod.ext h1.symm rfl⟩)
    · simp [h1]
  refine (hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset κ)) ↦ hsingle j).congr_fun fun p ↦ ?_
  rw [Finset.sum_eq_single p.1 (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ (hj h.symm).elim)
    (fun hp ↦ absurd (Finset.mem_univ p.1) hp), ite_eq_left rfl]

/-- Canonical Hilbert-space flattening `SeqProd κ ι ≃ₗᵢ[ℂ] lp (fun _ : κ × ι ↦ ℂ) 2`. -/
@[expose] def seqProdEquivLpProd : SeqProd κ ι ≃ₗᵢ[ℂ] lp (fun _ : κ × ι ↦ ℂ) 2 where
  toFun c := ⟨fun p ↦ c p.1 p.2, by
    change Memℓp (fun p : κ × ι ↦ c p.1 p.2) 2
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [memℓp_gen_iff (by norm_num), h2]
    exact (hasSum_seqProd_norm_sq c).summable.congr fun p ↦ (Real.rpow_two _).symm⟩
  invFun x := WithLp.toLp 2 fun j ↦ ⟨fun k ↦ x (j, k), by
    change Memℓp (fun k : ι ↦ x (j, k)) 2
    rw [memℓp_gen_iff (by norm_num)]
    have hinj : Function.Injective (fun k : ι ↦ (j, k)) := fun _ _ h ↦ (Prod.ext_iff.mp h).2
    exact ((lp.memℓp x).summable (by norm_num)).comp_injective hinj⟩
  left_inv c := by ext j k; rfl
  right_inv x := by ext p; rfl
  map_add' c₁ c₂ := by ext p; rfl
  map_smul' a c := by ext p; rfl
  norm_map' c := by
    change ‖(⟨fun p : κ × ι ↦ c p.1 p.2, _⟩ : lp (fun _ : κ × ι ↦ ℂ) 2)‖ = ‖c‖
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [lp.norm_eq_tsum_rpow (by norm_num), PiLp.norm_eq_of_L2, h2]
    simp only [Real.rpow_two, one_div, Real.sqrt_eq_rpow]
    rw [(hasSum_seqProd_norm_sq c).tsum_eq]

/-- Coordinate evaluation of `seqProdEquivLpProd c` at `p : κ × ι`. -/
@[simp]
theorem seqProdEquivLpProd_apply (c : SeqProd κ ι) (p : κ × ι) :
    seqProdEquivLpProd c p = c p.1 p.2 :=
  rfl

/-- Coordinate evaluation of `seqProdEquivLpProd.symm x` at `(j, k)`. -/
@[simp]
theorem seqProdEquivLpProd_symm_apply (x : lp (fun _ : κ × ι ↦ ℂ) 2) (j : κ) (k : ι) :
    seqProdEquivLpProd.symm x j k = x (j, k) :=
  rfl

/-- Image of a singleton `lp.single 2 p a` under `seqProdEquivLpProd.symm`. -/
@[simp]
theorem seqProdEquivLpProd_symm_single [DecidableEq κ] [DecidableEq ι]
    (p : κ × ι) (a : ℂ) :
    seqProdEquivLpProd.symm (lp.single 2 p a) =
      WithLp.toLp 2 (Pi.single p.1 (lp.single 2 p.2 a)) := by
  ext j k
  simp only [seqProdEquivLpProd_symm_apply, lp.single_apply, Pi.single_apply]
  rcases eq_or_ne j p.1 with rfl | hj
  · simp [Prod.ext_iff, lp.single_apply, Pi.single_apply]
  · have hne : (j, k) ≠ p := fun h ↦ hj (congrArg Prod.fst h)
    simp [hj, hne]

end Flattening

section ConvolutionFamilies

variable {m n ι : Type*} [Fintype n] [AddCommGroup ι]

/-- The row-generated convolution family `{T_k a^*_i}_{(i, k) ∈ m × ι}` in `SeqProd n ι`. -/
@[expose] def convRowFamily (A : Matrix m n (lp (fun _ : ι ↦ ℂ) 2)) :
    m × ι → SeqProd n ι :=
  fun p ↦ seqProdTranslate p.2 (matrixRowConj A p.1)

/-- The column-generated convolution family `{T_k b_i}_{(i, k) ∈ m × ι}` in `SeqProd n ι`. -/
@[expose] def convColFamily (B : Matrix n m (lp (fun _ : ι ↦ ℂ) 2)) :
    m × ι → SeqProd n ι :=
  fun p ↦ seqProdTranslate p.2 (WithLp.toLp 2 fun j ↦ B j p.1)

/-- Coordinate evaluation of `convRowFamily A p` at `(j, μ)`. -/
@[simp]
theorem convRowFamily_apply_apply (A : Matrix m n (lp (fun _ : ι ↦ ℂ) 2)) (p : m × ι)
    (j : n) (μ : ι) :
    convRowFamily A p j μ = star (A p.1 j (p.2 - μ)) := by
  change seqProdTranslate p.2 (matrixRowConj A p.1) j μ = _
  rw [seqProdTranslate_apply, seqTranslate_apply, matrixRowConj_apply, seqStar_apply, neg_sub]

/-- Coordinate evaluation of `convColFamily B p` at `(j, μ)`. -/
@[simp]
theorem convColFamily_apply_apply (B : Matrix n m (lp (fun _ : ι ↦ ℂ) 2)) (p : m × ι)
    (j : n) (μ : ι) :
    convColFamily B p j μ = B j p.1 (μ - p.2) :=
  rfl

/-- Identification `convColFamily B = convRowFamily (matrixAdjoint B)`. -/
theorem convColFamily_eq_convRowFamily_matrixAdjoint
    (B : Matrix n m (lp (fun _ : ι ↦ ℂ) 2)) :
    convColFamily B = convRowFamily (matrixAdjoint B) := by
  funext p; ext j μ; simp

/-- Inner product against `convRowFamily A p` equals pointwise matrix convolution
`matrixConvApply A c p.1 p.2`. -/
theorem inner_convRowFamily_eq_matrixConvApply
    (A : Matrix m n (lp (fun _ : ι ↦ ℂ) 2)) (c : SeqProd n ι) (p : m × ι) :
    ⟪convRowFamily A p, c⟫_ℂ = matrixConvApply A c p.1 p.2 :=
  (matrixConvApply_eq_inner A c p.1 p.2).symm

/-- Empty-source edge case: when `IsEmpty n`, `SeqProd n ι` is `{0}`, so `convRowFamily A` is an
`(α, β)`-Hilbert frame for every `0 < α ≤ β`. -/
theorem isHilbertFrame_convRowFamily_of_isEmpty [IsEmpty n]
    (A : Matrix m n (lp (fun _ : ι ↦ ℂ) 2)) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    InnerProductSpace.IsHilbertFrame ℂ (convRowFamily A) α β := by
  refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨hα, hαβ, fun c ↦ ?_⟩
  have hc0 : c = 0 := Subsingleton.elim c 0
  subst hc0; simp

/-- Empty-source edge case: when `IsEmpty n`, `convRowFamily A` is an `(α, β)`-Riesz basis of
`{0}` for every `0 < α ≤ β`. -/
theorem isRieszBasis_convRowFamily_of_isEmpty [IsEmpty n]
    (A : Matrix n n (lp (fun _ : ι ↦ ℂ) 2)) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    InnerProductSpace.IsRieszBasis ℂ (convRowFamily A) α β := by
  refine InnerProductSpace.isRieszBasis_iff.mpr
    ⟨InnerProductSpace.isRieszSequence_iff.mpr ⟨hα, hαβ, fun c ↦ ?_⟩, ?_⟩
  · have hc0 : c = 0 := Finsupp.ext fun p ↦ isEmptyElim p.1
    subst hc0; simp
  · rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
    intro x _
    have hx0 : x = 0 := Subsingleton.elim x 0
    subst hx0; exact Submodule.zero_mem _

end ConvolutionFamilies

section LatticeTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
  (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ x y : E, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ)

/-- Under `betaBound Λ J hJ A < ⊤`, `convRowFamily A` is a `(betaBound Λ J hJ A).toReal`-Bessel
family in `SeqProd n Λ`. -/
theorem isBesselFamily_convRowFamily {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) (hA : betaBound Λ J hJ A < ⊤) :
    InnerProductSpace.IsBesselFamily ℂ (convRowFamily A) (betaBound Λ J hJ A).toReal := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  refine InnerProductSpace.isBesselFamily_iff.mpr ⟨ENNReal.toReal_nonneg, fun c ↦ ?_⟩
  let y : lp (fun _ : m × Λ ↦ ℂ) 2 := seqProdEquivLpProd (matrixConvCLM Λ J hJ A hA c)
  have hy : ∀ p : m × Λ, ⟪convRowFamily A p, c⟫_ℂ = y p := fun p ↦ by
    simp [y, inner_convRowFamily_eq_matrixConvApply]
  have hsum : Summable (fun p : m × Λ ↦ ‖⟪convRowFamily A p, c⟫_ℂ‖ ^ 2) := by
    simpa [hy, h2, Real.rpow_two] using (lp.memℓp y).summable (by norm_num)
  have htsum : (∑' p : m × Λ, ‖⟪convRowFamily A p, c⟫_ℂ‖ ^ 2) =
      ‖matrixConvCLM Λ J hJ A hA c‖ ^ 2 := by
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) y
    rw [h2] at hn
    have hnorm_y : ‖y‖ ^ 2 = ‖matrixConvCLM Λ J hJ A hA c‖ ^ 2 := by simp [y]
    simpa [hy, Real.rpow_two, hnorm_y] using hn.symm
  refine ⟨hsum, ?_⟩
  rw [htsum]
  calc ‖matrixConvCLM Λ J hJ A hA c‖ ^ 2
      ≤ (‖matrixConvCLM Λ J hJ A hA‖ * ‖c‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((matrixConvCLM Λ J hJ A hA).le_opNorm c) 2
    _ = ‖matrixConvCLM Λ J hJ A hA‖ ^ 2 * ‖c‖ ^ 2 := mul_pow _ _ 2
    _ ≤ (betaBound Λ J hJ A).toReal * ‖c‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (norm_matrixConvCLM_sq_le Λ J hJ A hA) (sq_nonneg _)

private theorem analysisCLM_eq_comp {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℂ (convRowFamily A) B)
    (hA : betaBound Λ J hJ A < ⊤) :
    hv.analysisCLM =
      seqProdEquivLpProd.toLinearIsometry.toContinuousLinearMap.comp
        (matrixConvCLM Λ J hJ A hA) := by
  refine ContinuousLinearMap.ext fun c ↦ ?_
  ext p
  simp [inner_convRowFamily_eq_matrixConvApply]

/-- The analysis operator of `convRowFamily A` equals
`seqProdEquivLpProd ∘L matrixConvCLM Λ J hJ A hA`. -/
theorem analysisCLM_convRowFamily {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) (hA : betaBound Λ J hJ A < ⊤) :
    (isBesselFamily_convRowFamily Λ J hJ A hA).analysisCLM =
      seqProdEquivLpProd.toLinearIsometry.toContinuousLinearMap.comp
        (matrixConvCLM Λ J hJ A hA) :=
  analysisCLM_eq_comp Λ J hJ (isBesselFamily_convRowFamily Λ J hJ A hA) hA

/-- `convRowFamily A` is a Bessel family in `SeqProd n Λ` for some bound `B` iff
`betaBound Λ J hJ A < ⊤`. -/
theorem isBesselFamily_convRowFamily_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) :
    (∃ B : ℝ, InnerProductSpace.IsBesselFamily ℂ (convRowFamily A) B) ↔
      betaBound Λ J hJ A < ⊤ := by
  refine ⟨fun ⟨_, hv⟩ ↦ ?_, fun hA ↦ ⟨_, isBesselFamily_convRowFamily Λ J hJ A hA⟩⟩
  rw [← memℓp_matrixConvApply_iff_betaBound_lt_top Λ J hJ A]
  intro c i
  have hsum := (hv.memℓp c).summable (by norm_num)
  rw [memℓp_gen_iff (by norm_num)]
  have hinj : Function.Injective (fun k : Λ ↦ (i, k)) := fun _ _ h ↦ (Prod.ext_iff.mp h).2
  simpa [Function.comp_def, inner_convRowFamily_eq_matrixConvApply] using hsum.comp_injective hinj

/-- Under `[Nonempty n]`, `betaBound Λ J hJ A < ⊤`, and `0 < alphaBound Λ J hJ A`,
`convRowFamily A` is an `((alphaBound A).toReal, (betaBound A).toReal)`-Hilbert frame in
`SeqProd n Λ`. -/
theorem isHilbertFrame_convRowFamily {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Nonempty n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2))
    (hA : betaBound Λ J hJ A < ⊤) (hα : 0 < alphaBound Λ J hJ A) :
    InnerProductSpace.IsHilbertFrame ℂ (convRowFamily A)
      (alphaBound Λ J hJ A).toReal (betaBound Λ J hJ A).toReal := by
  have hα_lt : alphaBound Λ J hJ A < ⊤ := (alphaBound_le_betaBound Λ J hJ A).trans_lt hA
  have hα_pos : 0 < (alphaBound Λ J hJ A).toReal := ENNReal.toReal_pos hα.ne' hα_lt.ne
  have hαβ : (alphaBound Λ J hJ A).toReal ≤ (betaBound Λ J hJ A).toReal :=
    ENNReal.toReal_mono hA.ne (alphaBound_le_betaBound Λ J hJ A)
  have hv := isBesselFamily_convRowFamily Λ J hJ A hA
  refine InnerProductSpace.isHilbertFrame_iff.mpr
    ⟨hα_pos, hαβ, fun c ↦ ⟨hv.summable c, ?_, hv.tsum_le c⟩⟩
  rw [← hv.norm_analysisCLM_apply_sq, analysisCLM_convRowFamily Λ J hJ A hA]
  simpa using norm_matrixConvCLM_sq_ge Λ J hJ A hA c

/-- Under `[Nonempty n]`, `convRowFamily A` is a Hilbert frame in `SeqProd n Λ` iff
`0 < alphaBound Λ J hJ A ∧ betaBound Λ J hJ A < ⊤`. -/
theorem isHilbertFrame_convRowFamily_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Nonempty n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) :
    (∃ α β : ℝ, InnerProductSpace.IsHilbertFrame ℂ (convRowFamily A) α β) ↔
      0 < alphaBound Λ J hJ A ∧ betaBound Λ J hJ A < ⊤ := by
  refine ⟨fun ⟨α, β, hf⟩ ↦ ?_, fun ⟨hα, hA⟩ ↦ ⟨_, _, isHilbertFrame_convRowFamily Λ J hJ A hA hα⟩⟩
  obtain ⟨hαpos, _, hbound⟩ := InnerProductSpace.isHilbertFrame_iff.mp hf
  have hA : betaBound Λ J hJ A < ⊤ :=
    (isBesselFamily_convRowFamily_iff Λ J hJ A).mp ⟨β, hf.isBesselFamily⟩
  refine ⟨?_, hA⟩
  have hlow_norm : ∀ c : SeqProd n Λ, √α * ‖c‖ ≤ ‖matrixConvCLM Λ J hJ A hA c‖ := fun c ↦ by
    have hsq : α * ‖c‖ ^ 2 ≤ ‖matrixConvCLM Λ J hJ A hA c‖ ^ 2 := by
      have hnorm : ∑' p : m × Λ, ‖⟪convRowFamily A p, c⟫_ℂ‖ ^ 2 =
          ‖matrixConvCLM Λ J hJ A hA c‖ ^ 2 := by
        rw [← hf.isBesselFamily.norm_analysisCLM_apply_sq,
          analysisCLM_eq_comp Λ J hJ hf.isBesselFamily hA]
        simp
      exact hnorm ▸ (hbound c).2.1
    exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt hαpos.le]; exact hsq) (norm_nonneg _)
  let cα : ℝ≥0 := ⟨√α, Real.sqrt_nonneg α⟩
  have hanti : AntilipschitzWith cα⁻¹ (matrixConvCLM Λ J hJ A hA) :=
    (matrixConvCLM Λ J hJ A hA).antilipschitz_of_bound fun c ↦ by
      rw [NNReal.coe_inv]
      exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hαpos)).mpr (hlow_norm c)
  exact (injective_and_isClosed_range_matrixConvCLM_iff_alphaBound_pos Λ J hJ A hA).mp
    ⟨hanti.injective, hanti.isClosed_range (matrixConvCLM Λ J hJ A hA).uniformContinuous⟩

private theorem coeFn_sympFourierSeries_comp_matrixConvCLM {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2))
    (hA : betaBound Λ J hJ A < ⊤) (B : Matrix n m (lp (fun _ : Λ ↦ ℂ) 2))
    (hB : betaBound Λ J hJ B < ⊤) (c : SeqProd n Λ) (j : n) :
    (sympFourierSeries Λ J hJ
        ((matrixConvCLM Λ J hJ B hB) ((matrixConvCLM Λ J hJ A hA) c) j) :
        LatticeDualTorus Λ J → ℂ) =ᵐ[dualTorusMeasure Λ J]
      fun ξ ↦ ∑ k : n, (transferMatrix Λ J hJ B ξ * transferMatrix Λ J hJ A ξ) j k *
        sympFourierSeries Λ J hJ (c k) ξ := by
  have hBA := coeFn_sympFourierSeries_matrixConvCLM Λ J hJ B hB (matrixConvCLM Λ J hJ A hA c) j
  have hAc := ae_all_iff.mpr fun i ↦ coeFn_sympFourierSeries_matrixConvCLM Λ J hJ A hA c i
  filter_upwards [hBA, hAc] with ξ hξB hξA
  rw [hξB]
  simp_rw [hξA, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_; ring

private theorem matrixConvCLM_symm_single {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq Λ] (B : Matrix n m (lp (fun _ : Λ ↦ ℂ) 2)) (hB : betaBound Λ J hJ B < ⊤)
    (p : m × Λ) (a : ℂ) :
    matrixConvCLM Λ J hJ B hB (seqProdEquivLpProd.symm (lp.single 2 p a)) =
      a • convColFamily B p := by
  ext j k
  rw [matrixConvCLM_apply, matrixConvApply_eq_inner, PiLp.smul_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, convColFamily_apply_apply]
  have hinner : ⟪seqProdTranslate k (matrixRowConj B j),
      seqProdEquivLpProd.symm (lp.single 2 p a)⟫_ℂ =
      ⟪seqProdEquivLpProd (seqProdTranslate k (matrixRowConj B j)), lp.single 2 p a⟫_ℂ := by
    rw [← seqProdEquivLpProd.inner_map_map, seqProdEquivLpProd.apply_symm_apply]
  rw [hinner, ← inner_conj_symm, lp.inner_single_left]
  simp [RCLike.inner_apply, neg_sub, mul_comm]

/-- Unconditional `HasSum` representation of the composed convolution operator
`matrixConvCLM B ∘ matrixConvCLM A` in terms of `convRowFamily A` and `convColFamily B`. -/
theorem hasSum_convRowFamily_smul_convColFamily_comp {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2))
    (hA : betaBound Λ J hJ A < ⊤) (B : Matrix n m (lp (fun _ : Λ ↦ ℂ) 2))
    (hB : betaBound Λ J hJ B < ⊤) (c : SeqProd n Λ) :
    HasSum (fun p : m × Λ ↦ ⟪convRowFamily A p, c⟫_ℂ • convColFamily B p)
      (matrixConvCLM Λ J hJ B hB (matrixConvCLM Λ J hJ A hA c)) := by
  classical
  let T : lp (fun _ : m × Λ ↦ ℂ) 2 →L[ℂ] SeqProd n Λ :=
    (matrixConvCLM Λ J hJ B hB).comp
      seqProdEquivLpProd.symm.toLinearIsometry.toContinuousLinearMap
  let y : lp (fun _ : m × Λ ↦ ℂ) 2 := seqProdEquivLpProd (matrixConvCLM Λ J hJ A hA c)
  have hsum := T.hasSum (lp.hasSum_single (E := fun _ : m × Λ ↦ ℂ) (p := 2) (by norm_num) y)
  have hterm : (fun p : m × Λ ↦ T (lp.single 2 p (y p))) =
      fun p : m × Λ ↦ ⟪convRowFamily A p, c⟫_ℂ • convColFamily B p := funext fun p ↦ by
    have hyp : y p = ⟪convRowFamily A p, c⟫_ℂ := by
      simp [y, inner_convRowFamily_eq_matrixConvApply]
    rw [hyp]
    exact matrixConvCLM_symm_single Λ J hJ B hB p ⟪convRowFamily A p, c⟫_ℂ
  rw [hterm] at hsum
  simpa [T, y] using hsum

/-- Equivalence of `(matrixConvCLM B) ∘L (matrixConvCLM A) = id`, the a.e. transfer-matrix
left-inverse relation `transferMatrix B ξ * transferMatrix A ξ = 1`, and the unconditional frame
expansion `c = ∑' p, ⟪convRowFamily A p, c⟫ • convColFamily B p`. -/
theorem comp_matrixConvCLM_eq_id_tfae {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) (hA : betaBound Λ J hJ A < ⊤)
    (B : Matrix n m (lp (fun _ : Λ ↦ ℂ) 2)) (hB : betaBound Λ J hJ B < ⊤) :
    List.TFAE
      [(matrixConvCLM Λ J hJ B hB).comp (matrixConvCLM Λ J hJ A hA) =
        ContinuousLinearMap.id ℂ (SeqProd n Λ),
       ∀ᵐ ξ ∂(dualTorusMeasure Λ J), transferMatrix Λ J hJ B ξ * transferMatrix Λ J hJ A ξ = 1,
       ∀ c : SeqProd n Λ,
        HasSum (fun p : m × Λ ↦ ⟪convRowFamily A p, c⟫_ℂ • convColFamily B p) c] := by
  classical
  tfae_have 1 ↔ 3 := by
    refine ⟨fun h c ↦ ?_, fun h ↦ ContinuousLinearMap.ext fun c ↦ ?_⟩
    · have hc := DFunLike.congr_fun h c
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hc
      simpa [hc] using hasSum_convRowFamily_smul_convColFamily_comp Λ J hJ A hA B hB c
    · exact (hasSum_convRowFamily_smul_convColFamily_comp Λ J hJ A hA B hB c).unique (h c)
  tfae_have 1 ↔ 2 := by
    constructor
    · intro hcomp
      have hcoord : ∀ p : n × n, ∀ᵐ ξ ∂(dualTorusMeasure Λ J),
          (transferMatrix Λ J hJ B ξ * transferMatrix Λ J hJ A ξ) p.1 p.2 =
            (1 : Matrix n n ℂ) p.1 p.2 := fun ⟨j, k⟩ ↦ by
        let e0 : lp (fun _ : Λ ↦ ℂ) 2 := lp.single 2 (0 : Λ) (1 : ℂ)
        let c : SeqProd n Λ := WithLp.toLp 2 (Pi.single k e0)
        have hcomp_c : matrixConvCLM Λ J hJ B hB (matrixConvCLM Λ J hJ A hA c) = c :=
          DFunLike.congr_fun hcomp c
        have hLHS := coeFn_sympFourierSeries_comp_matrixConvCLM Λ J hJ A hA B hB c j
        rw [hcomp_c] at hLHS
        have hc_ae : ∀ k' : n,
            (sympFourierSeries Λ J hJ (c k') : LatticeDualTorus Λ J → ℂ) =ᵐ[dualTorusMeasure Λ J]
              fun _ ↦ if k' = k then (1 : ℂ) else 0 := fun k' ↦ by
          rcases eq_or_ne k' k with rfl | hne
          · rw [show c k' = lp.single 2 (0 : Λ) (1 : ℂ) by simp [c, e0], sympFourierSeries_single,
              one_smul]
            filter_upwards [coeFn_latticeDualCharBasis Λ J hJ 0] with ξ hξ; simp [hξ]
          · rw [show c k' = 0 by simp [c, hne], map_zero]
            filter_upwards [Lp.coeFn_zero ℂ 2 (dualTorusMeasure Λ J)] with ξ _; simp [hne]
        filter_upwards [hLHS, ae_all_iff.mpr hc_ae] with ξ hξL hξc
        rw [Finset.sum_eq_single k (fun k' _ hne ↦ by simp [hξc k', hne])
          (fun hk ↦ absurd (Finset.mem_univ k) hk)] at hξL
        rw [hξc k, ite_eq_left rfl, mul_one] at hξL
        rw [← hξL, hξc j, Matrix.one_apply, eq_comm]
      rw [← ae_all_iff] at hcoord
      filter_upwards [hcoord] with ξ hξ; ext j k; exact hξ (j, k)
    · intro hae
      refine ContinuousLinearMap.ext fun c ↦ ?_; ext j k
      have hcj : sympFourierSeries Λ J hJ
          ((matrixConvCLM Λ J hJ B hB) ((matrixConvCLM Λ J hJ A hA) c) j) =
          sympFourierSeries Λ J hJ (c j) := by
        refine Lp.ext ?_
        filter_upwards [coeFn_sympFourierSeries_comp_matrixConvCLM Λ J hJ A hA B hB c j,
          hae] with ξ hξ hM
        rw [hξ, hM]; simp [Matrix.one_apply]
      exact congrArg (fun f : lp (fun _ : Λ ↦ ℂ) 2 ↦ f k) ((sympFourierSeries Λ J hJ).injective hcj)
  tfae_finish

/-- `(matrixConvCLM B) ∘L (matrixConvCLM A) = id` iff
`transferMatrix B ξ * transferMatrix A ξ = 1` almost everywhere. -/
theorem comp_matrixConvCLM_eq_id_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) (hA : betaBound Λ J hJ A < ⊤)
    (B : Matrix n m (lp (fun _ : Λ ↦ ℂ) 2)) (hB : betaBound Λ J hJ B < ⊤) :
    (matrixConvCLM Λ J hJ B hB).comp (matrixConvCLM Λ J hJ A hA) =
        ContinuousLinearMap.id ℂ (SeqProd n Λ) ↔
      ∀ᵐ ξ ∂(dualTorusMeasure Λ J), transferMatrix Λ J hJ B ξ * transferMatrix Λ J hJ A ξ = 1 :=
  (comp_matrixConvCLM_eq_id_tfae Λ J hJ A hA B hB).out 1 2

/-- Unconditional frame reconstruction
`∀ c, HasSum (fun p ↦ ⟪convRowFamily A p, c⟫_ℂ • convColFamily B p) c` holds iff
`(matrixConvCLM B) ∘L (matrixConvCLM A) = id`. -/
theorem hasSum_convRowFamily_smul_convColFamily_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2))
    (hA : betaBound Λ J hJ A < ⊤) (B : Matrix n m (lp (fun _ : Λ ↦ ℂ) 2))
    (hB : betaBound Λ J hJ B < ⊤) :
    (∀ c : SeqProd n Λ, HasSum (fun p : m × Λ ↦ ⟪convRowFamily A p, c⟫_ℂ • convColFamily B p) c) ↔
      (matrixConvCLM Λ J hJ B hB).comp (matrixConvCLM Λ J hJ A hA) =
        ContinuousLinearMap.id ℂ (SeqProd n Λ) :=
  (comp_matrixConvCLM_eq_id_tfae Λ J hJ A hA B hB).out 3 1

private theorem alphaBound_pos_of_left_inv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)} (hA : betaBound Λ J hJ A < ⊤)
    (L : SeqProd m Λ →L[ℂ] SeqProd n Λ)
    (hL : L.comp (matrixConvCLM Λ J hJ A hA) = ContinuousLinearMap.id ℂ (SeqProd n Λ)) :
    0 < alphaBound Λ J hJ A := by
  let 𝒜 := matrixConvCLM Λ J hJ A hA
  have hinj : Function.Injective 𝒜 := fun c₁ c₂ hc ↦ by
    have h1 := DFunLike.congr_fun hL c₁
    have h2 := DFunLike.congr_fun hL c₂
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    exact h1.symm.trans ((congrArg L hc).trans h2)
  have hclosed : IsClosed (Set.range 𝒜) := by
    have hset : Set.range 𝒜 = (𝒜.comp L - ContinuousLinearMap.id ℂ (SeqProd m Λ)) ⁻¹' {0} := by
      ext y
      simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff, sub_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
      exact ⟨fun ⟨c, hc⟩ ↦ by rw [← hc]; exact congrArg 𝒜 (DFunLike.congr_fun hL c),
        fun hy ↦ ⟨L y, hy⟩⟩
    rw [hset]
    exact isClosed_singleton.preimage
      (𝒜.comp L - ContinuousLinearMap.id ℂ (SeqProd m Λ)).continuous
  exact (injective_and_isClosed_range_matrixConvCLM_iff_alphaBound_pos Λ J hJ A hA).mp
    ⟨hinj, hclosed⟩

/-- When `[Nonempty n]` and `(matrixConvCLM B) ∘L (matrixConvCLM A) = id`, both `convRowFamily A`
and `convColFamily B` are Hilbert frames in `SeqProd n Λ` forming a dual frame pair with reciprocal
unconditional reconstruction expansions. -/
theorem dual_frames_of_comp_matrixConvCLM_eq_id {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2))
    (hA : betaBound Λ J hJ A < ⊤) (B : Matrix n m (lp (fun _ : Λ ↦ ℂ) 2))
    (hB : betaBound Λ J hJ B < ⊤)
    (hcomp : (matrixConvCLM Λ J hJ B hB).comp (matrixConvCLM Λ J hJ A hA) =
      ContinuousLinearMap.id ℂ (SeqProd n Λ)) :
    0 < alphaBound Λ J hJ A ∧
      0 < alphaBound Λ J hJ (matrixAdjoint B) ∧
      InnerProductSpace.IsHilbertFrame ℂ (convRowFamily A)
        (alphaBound Λ J hJ A).toReal (betaBound Λ J hJ A).toReal ∧
      InnerProductSpace.IsHilbertFrame ℂ (convColFamily B)
        (alphaBound Λ J hJ (matrixAdjoint B)).toReal
        (betaBound Λ J hJ (matrixAdjoint B)).toReal ∧
      (∀ c : SeqProd n Λ,
        HasSum (fun p : m × Λ ↦ ⟪convRowFamily A p, c⟫_ℂ • convColFamily B p) c) ∧
      (∀ c : SeqProd n Λ,
        HasSum (fun p : m × Λ ↦ ⟪convColFamily B p, c⟫_ℂ • convRowFamily A p) c) := by
  have hBs : betaBound Λ J hJ (matrixAdjoint B) < ⊤ := betaBound_matrixAdjoint_lt_top Λ J hJ hB
  have hAs : betaBound Λ J hJ (matrixAdjoint A) < ⊤ := betaBound_matrixAdjoint_lt_top Λ J hJ hA
  have hcomp_adj : (matrixConvCLM Λ J hJ (matrixAdjoint A) hAs).comp
      (matrixConvCLM Λ J hJ (matrixAdjoint B) hBs) = ContinuousLinearMap.id ℂ (SeqProd n Λ) := by
    rw [← adjoint_matrixConvCLM Λ J hJ A hA, ← adjoint_matrixConvCLM Λ J hJ B hB,
      ← ContinuousLinearMap.adjoint_comp, hcomp, ContinuousLinearMap.adjoint_id]
  have hαA := alphaBound_pos_of_left_inv Λ J hJ hA (matrixConvCLM Λ J hJ B hB) hcomp
  have hαBs := alphaBound_pos_of_left_inv Λ J hJ hBs (matrixConvCLM Λ J hJ (matrixAdjoint A) hAs)
    hcomp_adj
  have hfB : InnerProductSpace.IsHilbertFrame ℂ (convColFamily B)
      (alphaBound Λ J hJ (matrixAdjoint B)).toReal
      (betaBound Λ J hJ (matrixAdjoint B)).toReal := by
    rw [convColFamily_eq_convRowFamily_matrixAdjoint]
    exact isHilbertFrame_convRowFamily Λ J hJ (matrixAdjoint B) hBs hαBs
  have hsum2 : ∀ c : SeqProd n Λ,
      HasSum (fun p : m × Λ ↦ ⟪convColFamily B p, c⟫_ℂ • convRowFamily A p) c := by
    have h' := (hasSum_convRowFamily_smul_convColFamily_iff Λ J hJ (matrixAdjoint B) hBs
      (matrixAdjoint A) hAs).mpr hcomp_adj
    simpa [convColFamily_eq_convRowFamily_matrixAdjoint] using h'
  exact ⟨hαA, hαBs, isHilbertFrame_convRowFamily Λ J hJ A hA hαA, hfB,
    (hasSum_convRowFamily_smul_convColFamily_iff Λ J hJ A hA B hB).mpr hcomp, hsum2⟩

/-- Pulls back an `n × m` matrix of `L^∞` transfer functions to an `n × m` matrix of `ℓ²(Λ)`
convolution kernels via `(sympFourierSeries Λ J hJ).symm`. -/
@[expose] def kernelOfTransfer {m n : Type*} (M : Matrix n m (Lp ℂ ⊤ (dualTorusMeasure Λ J))) :
    Matrix n m (lp (fun _ : Λ ↦ ℂ) 2) :=
  Matrix.of fun j i ↦
    (sympFourierSeries Λ J hJ).symm (((Lp.memLp (M j i)).mono_exponent le_top).toLp (M j i))

/-- Entrywise evaluation of `kernelOfTransfer Λ J hJ M`. -/
@[simp]
theorem kernelOfTransfer_apply {m n : Type*} (M : Matrix n m (Lp ℂ ⊤ (dualTorusMeasure Λ J)))
    (j : n) (i : m) :
    kernelOfTransfer Λ J hJ M j i =
      (sympFourierSeries Λ J hJ).symm (((Lp.memLp (M j i)).mono_exponent le_top).toLp (M j i)) :=
  rfl

/-- Almost-everywhere agreement of `transferMatrix Λ J hJ (kernelOfTransfer M) ξ` with `M · · ξ`. -/
theorem transferMatrix_kernelOfTransfer_ae {m n : Type*} [Finite m] [Finite n]
    (M : Matrix n m (Lp ℂ ⊤ (dualTorusMeasure Λ J))) :
    ∀ᵐ ξ ∂(dualTorusMeasure Λ J), ∀ j i,
      transferMatrix Λ J hJ (kernelOfTransfer Λ J hJ M) ξ j i = M j i ξ := by
  have hcoord : ∀ p : n × m, ∀ᵐ ξ ∂(dualTorusMeasure Λ J),
      transferMatrix Λ J hJ (kernelOfTransfer Λ J hJ M) ξ p.1 p.2 = M p.1 p.2 ξ := fun p ↦ by
    filter_upwards [((Lp.memLp (M p.1 p.2)).mono_exponent le_top).coeFn_toLp] with ξ hξ
    rw [transferMatrix_apply, kernelOfTransfer_apply, (sympFourierSeries Λ J hJ).apply_symm_apply,
      hξ]
  rw [← ae_all_iff] at hcoord
  filter_upwards [hcoord] with ξ hξ j i; exact hξ (j, i)

/-- Every kernel pulled back from `Matrix n m (Lp ℂ ⊤ (dualTorusMeasure Λ J))` satisfies
`betaBound < ⊤`. -/
theorem betaBound_kernelOfTransfer_lt_top {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (M : Matrix n m (Lp ℂ ⊤ (dualTorusMeasure Λ J))) :
    betaBound Λ J hJ (kernelOfTransfer Λ J hJ M) < ⊤ := by
  rw [← memLp_top_iff_betaBound_lt_top]
  intro j i
  rw [kernelOfTransfer_apply, (sympFourierSeries Λ J hJ).apply_symm_apply]
  exact (Lp.memLp (M j i)).ae_eq (((Lp.memLp (M j i)).mono_exponent le_top).coeFn_toLp).symm

/-- When `0 < alphaBound Λ J hJ A`, the Gram matrix `(transferMatrix A ξ)ᴴ * transferMatrix A ξ`
is invertible (unit determinant) for almost every `ξ`. -/
theorem ae_isUnit_det_gram_of_alphaBound_pos {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Nonempty n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) (hA : betaBound Λ J hJ A < ⊤)
    (hα : 0 < alphaBound Λ J hJ A) :
    ∀ᵐ ξ ∂(dualTorusMeasure Λ J),
      IsUnit (((transferMatrix Λ J hJ A ξ)ᴴ * transferMatrix Λ J hJ A ξ).det) := by
  have hα_lt : alphaBound Λ J hJ A < ⊤ := (alphaBound_le_betaBound Λ J hJ A).trans_lt hA
  have hα_pos : 0 < (alphaBound Λ J hJ A).toReal := ENNReal.toReal_pos hα.ne' hα_lt.ne
  filter_upwards [ae_essInf_le (μ := dualTorusMeasure Λ J)
      (f := fun ξ ↦ ENNReal.ofReal (minGramEig (transferMatrix Λ J hJ A ξ)))] with ξ hξ
  have hmin : (alphaBound Λ J hJ A).toReal ≤ minGramEig (transferMatrix Λ J hJ A ξ) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (minGramEig_nonneg _), ENNReal.ofReal_toReal hα_lt.ne]
    exact hξ
  have hdet_pos : 0 < RCLike.re (((transferMatrix Λ J hJ A ξ)ᴴ * transferMatrix Λ J hJ A ξ).det) :=
    lt_of_lt_of_le (pow_pos hα_pos (Fintype.card n))
      ((pow_le_pow_left₀ hα_pos.le hmin _).trans (minGramEig_pow_le_det _))
  have hne : ((transferMatrix Λ J hJ A ξ)ᴴ * transferMatrix Λ J hJ A ξ).det ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hdet_pos; exact lt_irrefl 0 hdet_pos
  exact hne.isUnit

private theorem penrose_of_gram_isUnit {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {B : Matrix m n ℂ} (hdet : IsUnit (Bᴴ * B).det) :
    let D : Matrix n m ℂ := (Bᴴ * B)⁻¹ * Bᴴ
    D * B = 1 ∧ B * D * B = B ∧ D * B * D = D ∧
      (B * D).IsHermitian ∧ (D * B).IsHermitian := by
  intro D
  have hDB : D * B = 1 := by
    dsimp only [D]; rw [Matrix.mul_assoc]; exact Matrix.nonsing_inv_mul (Bᴴ * B) hdet
  have hBDB : B * D * B = B := by rw [Matrix.mul_assoc, hDB, Matrix.mul_one]
  have hDBD : D * B * D = D := by rw [hDB, Matrix.one_mul]
  have hGinv_herm : (Bᴴ * B)⁻¹ᴴ = (Bᴴ * B)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, (Matrix.isHermitian_conjTranspose_mul_self B).eq]
  have hBD_herm : (B * D).IsHermitian := by
    change (B * D)ᴴ = B * D
    dsimp only [D]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hGinv_herm, Matrix.mul_assoc]
  exact ⟨hDB, hBDB, hDBD, hBD_herm, hDB.symm ▸ Matrix.isHermitian_one⟩

/-- Almost-everywhere Moore–Penrose characterization of `(Aξᴴ * Aξ)⁻¹ * Aξᴴ`. -/
theorem ae_isMoorePenroseInverse_gramInv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [Nonempty n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2))
    (hA : betaBound Λ J hJ A < ⊤) (hα : 0 < alphaBound Λ J hJ A) :
    ∀ᵐ ξ ∂(dualTorusMeasure Λ J),
      let Aξ := transferMatrix Λ J hJ A ξ
      let Dξ := (Aξᴴ * Aξ)⁻¹ * Aξᴴ
      Aξ.toEuclideanLin.IsMoorePenroseInverse Dξ.toEuclideanLin ∧
        Dξ.toEuclideanLin = Aξ.toEuclideanLin.moorePenroseInverse ∧
        Dξ * Aξ = 1 := by
  filter_upwards [ae_isUnit_det_gram_of_alphaBound_pos Λ J hJ A hA hα] with ξ hdet
  intro Aξ Dξ
  obtain ⟨h1, h2, h3, h4, h5⟩ := penrose_of_gram_isUnit hdet
  have hmp := Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose h2 h3 h4 h5
  exact ⟨hmp, hmp.unique Aξ.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse, h1⟩

private theorem norm_gramInv_toEuclideanLin_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [Nonempty n] {B : Matrix m n ℂ} {α : ℝ} (hα : 0 < α)
    (hmin : α ≤ minGramEig B) (hdet : IsUnit (Bᴴ * B).det) (y : EuclideanSpace ℂ m) :
    ‖((Bᴴ * B)⁻¹ * Bᴴ).toEuclideanLin y‖ ≤ √(α⁻¹) * ‖y‖ := by
  let D : Matrix n m ℂ := (Bᴴ * B)⁻¹ * Bᴴ
  obtain ⟨_, _, hDBD, hBD_herm, _⟩ := penrose_of_gram_isUnit hdet
  let P : EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ m := (B * D).toEuclideanLin
  have hP_symm : P.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hBD_herm
  have hP_idem : ∀ z, P (P z) = P z := fun z ↦ by
    have hmul : (B * D) * (B * D) = B * D := by
      calc (B * D) * (B * D) = B * (D * B * D) := by simp [Matrix.mul_assoc]
        _ = B * D := by rw [hDBD]
    simpa [P, Matrix.toLpLin_mul_same] using
      DFunLike.congr_fun (congrArg Matrix.toEuclideanLin hmul) z
  have hP_norm : ‖P y‖ ≤ ‖y‖ := by
    by_cases hPy : P y = 0
    · rw [hPy, norm_zero]; exact norm_nonneg y
    have hsq : ‖P y‖ * ‖P y‖ ≤ ‖P y‖ * ‖y‖ := by
      calc ‖P y‖ * ‖P y‖ = ‖P y‖ ^ 2 := (sq _).symm
        _ = RCLike.re ⟪P y, P y⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) (P y)).symm
        _ = RCLike.re ⟪P (P y), y⟫_ℂ := by rw [hP_symm (P y) y]
        _ = RCLike.re ⟪P y, y⟫_ℂ := by rw [hP_idem y]
        _ ≤ ‖P y‖ * ‖y‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    exact le_of_mul_le_mul_left hsq (norm_pos_iff.mpr hPy)
  have hBDy : P y = B.toEuclideanLin (D.toEuclideanLin y) := by simp [P, Matrix.toLpLin_mul_same]
  have hlow : α * ‖D.toEuclideanLin y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    calc α * ‖D.toEuclideanLin y‖ ^ 2
        ≤ minGramEig B * ‖D.toEuclideanLin y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
      _ ≤ ‖B.toEuclideanLin (D.toEuclideanLin y)‖ ^ 2 :=
          norm_toEuclideanLin_sq_ge_minGramEig B (D.toEuclideanLin y)
      _ = ‖P y‖ ^ 2 := by rw [hBDy]
      _ ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hP_norm 2
  have hsq_le : ‖D.toEuclideanLin y‖ ^ 2 ≤ α⁻¹ * ‖y‖ ^ 2 := (le_inv_mul_iff₀ hα).mpr hlow
  calc ‖D.toEuclideanLin y‖ = √(‖D.toEuclideanLin y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(α⁻¹ * ‖y‖ ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = √(α⁻¹) * ‖y‖ := by rw [Real.sqrt_mul (inv_nonneg.mpr hα.le), Real.sqrt_sq (norm_nonneg _)]

private def gramInvAt {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) (ξ : LatticeDualTorus Λ J) : Matrix n m ℂ :=
  ((transferMatrix Λ J hJ A ξ)ᴴ * transferMatrix Λ J hJ A ξ)⁻¹ * (transferMatrix Λ J hJ A ξ)ᴴ

private theorem measurable_transferMatrix_entry {m n : Type*}
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) (i : m) (j : n) :
    Measurable fun ξ ↦ transferMatrix Λ J hJ A ξ i j := by
  simpa [transferMatrix_apply] using
    (Lp.stronglyMeasurable (sympFourierSeries Λ J hJ (A i j))).measurable

private theorem measurable_gramInvAt_entry {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) (j : n) (i : m) :
    Measurable fun ξ : LatticeDualTorus Λ J ↦ gramInvAt Λ J hJ A ξ j i := by
  have hAh : ∀ r s, Measurable fun ξ ↦ (transferMatrix Λ J hJ A ξ)ᴴ r s := fun r s ↦
    continuous_star.measurable.comp (measurable_transferMatrix_entry Λ J hJ A s r)
  have hG : ∀ r s, Measurable fun ξ ↦
      ((transferMatrix Λ J hJ A ξ)ᴴ * transferMatrix Λ J hJ A ξ) r s := fun r s ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      (hAh r k).mul (measurable_transferMatrix_entry Λ J hJ A k s)
  have hdet : Measurable fun ξ ↦
      ((transferMatrix Λ J hJ A ξ)ᴴ * transferMatrix Λ J hJ A ξ).det := by
    simp only [Matrix.det_apply]
    exact Finset.measurable_sum Finset.univ fun σ _ ↦ Measurable.const_smul
      (Finset.measurable_prod Finset.univ fun k _ ↦ hG (σ k) k) _
  have hadj : ∀ r s, Measurable fun ξ ↦
      ((transferMatrix Λ J hJ A ξ)ᴴ * transferMatrix Λ J hJ A ξ).adjugate r s := fun r s ↦ by
    simp only [Matrix.adjugate_apply, Matrix.det_apply]
    refine Finset.measurable_sum Finset.univ fun σ _ ↦ Measurable.const_smul
      (Finset.measurable_prod Finset.univ fun k _ ↦ ?_) _
    simp only [Matrix.updateRow_apply]
    split_ifs with hk
    · exact measurable_const
    · exact hG (σ k) k
  have hGinv : ∀ r s, Measurable fun ξ ↦
      ((transferMatrix Λ J hJ A ξ)ᴴ * transferMatrix Λ J hJ A ξ)⁻¹ r s := fun r s ↦ by
    have heq : (fun ξ ↦ ((transferMatrix Λ J hJ A ξ)ᴴ * transferMatrix Λ J hJ A ξ)⁻¹ r s) =
        fun ξ ↦ ((transferMatrix Λ J hJ A ξ)ᴴ * transferMatrix Λ J hJ A ξ).det⁻¹ *
          ((transferMatrix Λ J hJ A ξ)ᴴ * transferMatrix Λ J hJ A ξ).adjugate r s := by
      ext ξ; rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    rw [heq]
    exact hdet.inv.mul (hadj r s)
  simp only [gramInvAt, Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦ (hGinv j k).mul (hAh k i)

private theorem ae_norm_gramInvAt_entry_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2))
    (hA : betaBound Λ J hJ A < ⊤) (hα : 0 < alphaBound Λ J hJ A) (j : n) (i : m) :
    ∀ᵐ ξ ∂(dualTorusMeasure Λ J),
      ‖gramInvAt Λ J hJ A ξ j i‖ ≤ √((alphaBound Λ J hJ A).toReal⁻¹) := by
  classical
  have hα_lt : alphaBound Λ J hJ A < ⊤ := (alphaBound_le_betaBound Λ J hJ A).trans_lt hA
  have hα_pos : 0 < (alphaBound Λ J hJ A).toReal := ENNReal.toReal_pos hα.ne' hα_lt.ne
  filter_upwards [ae_essInf_le (μ := dualTorusMeasure Λ J)
      (f := fun ξ ↦ ENNReal.ofReal (minGramEig (transferMatrix Λ J hJ A ξ))),
    ae_isUnit_det_gram_of_alphaBound_pos Λ J hJ A hA hα] with ξ hξ hdet
  have hmin : (alphaBound Λ J hJ A).toReal ≤ minGramEig (transferMatrix Λ J hJ A ξ) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (minGramEig_nonneg _), ENNReal.ofReal_toReal hα_lt.ne]
    exact hξ
  let ei : EuclideanSpace ℂ m := PiLp.single 2 i 1
  have hei : ‖ei‖ = 1 := by simp [ei, PiLp.norm_single]
  have hcol : gramInvAt Λ J hJ A ξ j i = (gramInvAt Λ J hJ A ξ).toEuclideanLin ei j := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_single, ei]
  rw [hcol]
  exact (PiLp.norm_apply_le _ j).trans (by
    simpa [gramInvAt, hei] using norm_gramInv_toEuclideanLin_le hα_pos hmin hdet ei)

private theorem ae_norm_le_eLpNorm_toReal {f : LatticeDualTorus Λ J → ℂ}
    (hf : MemLp f ⊤ (dualTorusMeasure Λ J)) :
    ∀ᵐ ξ ∂(dualTorusMeasure Λ J), ‖f ξ‖ ≤ (eLpNorm f ⊤ (dualTorusMeasure Λ J)).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (μ := dualTorusMeasure Λ J) (f := f)] with ξ hξ
  have h' : ‖f ξ‖ₑ ≤ eLpNorm f ⊤ (dualTorusMeasure Λ J) := by
    rwa [eLpNorm_exponent_top hf.aestronglyMeasurable]
  rw [eNorm_eq_nnNorm] at h'
  rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  exact h'

private def lpTopOfMatrixFn {r t : Type*}
    (F : LatticeDualTorus Λ J → Matrix r t ℂ)
    (hmeas : ∀ j i, AEStronglyMeasurable (fun ξ ↦ F ξ j i) (dualTorusMeasure Λ J))
    (hbdd : ∀ j i, ∃ K : ℝ, ∀ᵐ ξ ∂(dualTorusMeasure Λ J), ‖F ξ j i‖ ≤ K) :
    Matrix r t (Lp ℂ ⊤ (dualTorusMeasure Λ J)) :=
  Matrix.of fun j i ↦
    (MemLp.of_bound (hmeas j i) (hbdd j i).choose (hbdd j i).choose_spec).toLp
      (fun ξ ↦ F ξ j i)

private theorem coeFn_lpTopOfMatrixFn {r t : Type*} [Finite r] [Finite t]
    (F : LatticeDualTorus Λ J → Matrix r t ℂ)
    (hmeas : ∀ j i, AEStronglyMeasurable (fun ξ ↦ F ξ j i) (dualTorusMeasure Λ J))
    (hbdd : ∀ j i, ∃ K : ℝ, ∀ᵐ ξ ∂(dualTorusMeasure Λ J), ‖F ξ j i‖ ≤ K) :
    ∀ᵐ ξ ∂(dualTorusMeasure Λ J), ∀ j i,
      lpTopOfMatrixFn Λ J F hmeas hbdd j i ξ = F ξ j i := by
  have hcoord : ∀ p : r × t, ∀ᵐ ξ ∂(dualTorusMeasure Λ J),
      lpTopOfMatrixFn Λ J F hmeas hbdd p.1 p.2 ξ = F ξ p.1 p.2 := fun p ↦
    (MemLp.of_bound (hmeas p.1 p.2) (hbdd p.1 p.2).choose
      (hbdd p.1 p.2).choose_spec).coeFn_toLp
  rw [← ae_all_iff] at hcoord
  filter_upwards [hcoord] with ξ hξ j i
  exact hξ (j, i)

private def leftInverseFn {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2))
    (C : Matrix n m (Lp ℂ ⊤ (dualTorusMeasure Λ J))) (ξ : LatticeDualTorus Λ J) :
    Matrix n m ℂ :=
  gramInvAt Λ J hJ A ξ +
    (Matrix.of fun j i ↦ C j i ξ) *
      ((1 : Matrix m m ℂ) - transferMatrix Λ J hJ A ξ * gramInvAt Λ J hJ A ξ)

private theorem aestronglyMeasurable_leftInverseFn {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2))
    (C : Matrix n m (Lp ℂ ⊤ (dualTorusMeasure Λ J))) (j : n) (i : m) :
    AEStronglyMeasurable (fun ξ ↦ leftInverseFn Λ J hJ A C ξ j i) (dualTorusMeasure Λ J) := by
  refine Measurable.aestronglyMeasurable ?_
  have hD := measurable_gramInvAt_entry Λ J hJ A
  have hAm := measurable_transferMatrix_entry Λ J hJ A
  have hP : ∀ l, Measurable fun ξ ↦
      ((1 : Matrix m m ℂ) - transferMatrix Λ J hJ A ξ * gramInvAt Λ J hJ A ξ) l i := fun l ↦ by
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    exact measurable_const.sub
      (Finset.measurable_sum Finset.univ fun k _ ↦ (hAm l k).mul (hD k i))
  simp only [leftInverseFn, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
  exact (hD j i).add (Finset.measurable_sum Finset.univ fun l _ ↦
    (Lp.stronglyMeasurable (C j l)).measurable.mul (hP l))

private theorem ae_bounded_leftInverseFn {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [Nonempty n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2))
    (hA : betaBound Λ J hJ A < ⊤) (hα : 0 < alphaBound Λ J hJ A)
    (C : Matrix n m (Lp ℂ ⊤ (dualTorusMeasure Λ J))) (j : n) (i : m) :
    ∃ K : ℝ, ∀ᵐ ξ ∂(dualTorusMeasure Λ J), ‖leftInverseFn Λ J hJ A C ξ j i‖ ≤ K := by
  have htop := (memLp_top_iff_betaBound_lt_top Λ J hJ A).mpr hA
  let KA := fun r s ↦ (eLpNorm (sympFourierSeries Λ J hJ (A r s)) ⊤ (dualTorusMeasure Λ J)).toReal
  let KD := √((alphaBound Λ J hJ A).toReal⁻¹)
  let KC := fun r s ↦ (eLpNorm (C r s) ⊤ (dualTorusMeasure Λ J)).toReal
  refine ⟨KD + ∑ l : m, KC j l * (1 + ∑ k : n, KA l k * KD), ?_⟩
  have hAe := ae_all_iff.mpr fun p : m × n ↦ by
    filter_upwards [ae_norm_le_eLpNorm_toReal Λ J (htop p.1 p.2)] with ξ hξ
    simpa [transferMatrix_apply] using hξ
  have hDe := ae_all_iff.mpr fun p : n × m ↦ ae_norm_gramInvAt_entry_le Λ J hJ A hA hα p.1 p.2
  have hCe := ae_all_iff.mpr fun p : n × m ↦ ae_norm_le_eLpNorm_toReal Λ J (Lp.memLp (C p.1 p.2))
  filter_upwards [hAe, hDe, hCe] with ξ hAξ hDξ hCξ
  have hP_le : ∀ l : m,
      ‖((1 : Matrix m m ℂ) - transferMatrix Λ J hJ A ξ * gramInvAt Λ J hJ A ξ) l i‖ ≤
        1 + ∑ k : n, KA l k * KD := fun l ↦ by
    rw [Matrix.sub_apply]
    refine (norm_sub_le _ _).trans
      (add_le_add (by by_cases h : l = i <;> simp [Matrix.one_apply, h]) ?_)
    rw [Matrix.mul_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      rw [norm_mul]
      exact mul_le_mul (hAξ (l, k)) (hDξ (k, i)) (norm_nonneg _) ENNReal.toReal_nonneg)
  simp only [leftInverseFn, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
  refine (norm_add_le _ _).trans (add_le_add (hDξ (j, i)) ?_)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ by
    rw [norm_mul]
    exact mul_le_mul (hCξ (j, l)) (hP_le l) (norm_nonneg _) ENNReal.toReal_nonneg)

private def leftInverseTransferOfParam {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [Nonempty n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2))
    (hA : betaBound Λ J hJ A < ⊤) (hα : 0 < alphaBound Λ J hJ A)
    (C : Matrix n m (Lp ℂ ⊤ (dualTorusMeasure Λ J))) :
    Matrix n m (Lp ℂ ⊤ (dualTorusMeasure Λ J)) :=
  lpTopOfMatrixFn Λ J (leftInverseFn Λ J hJ A C)
    (aestronglyMeasurable_leftInverseFn Λ J hJ A C) (ae_bounded_leftInverseFn Λ J hJ A hA hα C)

/-- Parametrized left-inverse convolution kernel: for any parameter matrix
`C : Matrix n m (Lp ℂ ⊤ (dualTorusMeasure Λ J))`, the kernel corresponding to
`A†(ξ) + C(ξ) * (1 - A(ξ) * A†(ξ))`. -/
def leftInverseKernelOfParam {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [Nonempty n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2))
    (hA : betaBound Λ J hJ A < ⊤) (hα : 0 < alphaBound Λ J hJ A)
    (C : Matrix n m (Lp ℂ ⊤ (dualTorusMeasure Λ J))) : Matrix n m (lp (fun _ : Λ ↦ ℂ) 2) :=
  kernelOfTransfer Λ J hJ (leftInverseTransferOfParam Λ J hJ A hA hα C)

/-- Moore–Penrose left-inverse kernel: when `[Nonempty n]`, `betaBound < ⊤`, and `0 < alphaBound`,
the convolution kernel pulled back from `((Aξᴴ * Aξ)⁻¹ * Aξᴴ)` on the dual torus. -/
def moorePenroseKernel {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [Nonempty n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2))
    (hA : betaBound Λ J hJ A < ⊤) (hα : 0 < alphaBound Λ J hJ A) :
    Matrix n m (lp (fun _ : Λ ↦ ℂ) 2) :=
  leftInverseKernelOfParam Λ J hJ A hA hα 0

/-- Setting `C = 0` in `leftInverseKernelOfParam` recovers `moorePenroseKernel`. -/
@[simp]
theorem leftInverseKernelOfParam_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [Nonempty n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2))
    (hA : betaBound Λ J hJ A < ⊤) (hα : 0 < alphaBound Λ J hJ A) :
    leftInverseKernelOfParam Λ J hJ A hA hα 0 = moorePenroseKernel Λ J hJ A hA hα := by
  rfl

/-- Finiteness of `betaBound` for `leftInverseKernelOfParam`. -/
theorem betaBound_leftInverseKernelOfParam_lt_top {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2))
    (hA : betaBound Λ J hJ A < ⊤) (hα : 0 < alphaBound Λ J hJ A)
    (C : Matrix n m (Lp ℂ ⊤ (dualTorusMeasure Λ J))) :
    betaBound Λ J hJ (leftInverseKernelOfParam Λ J hJ A hA hα C) < ⊤ :=
  betaBound_kernelOfTransfer_lt_top Λ J hJ _

/-- Finiteness of `betaBound` for `moorePenroseKernel`. -/
theorem betaBound_moorePenroseKernel_lt_top {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [Nonempty n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2))
    (hA : betaBound Λ J hJ A < ⊤) (hα : 0 < alphaBound Λ J hJ A) :
    betaBound Λ J hJ (moorePenroseKernel Λ J hJ A hA hα) < ⊤ :=
  betaBound_leftInverseKernelOfParam_lt_top Λ J hJ A hA hα 0

/-- Almost-everywhere transfer matrix of `leftInverseKernelOfParam Λ J hJ A hA hα C`. -/
theorem transferMatrix_leftInverseKernelOfParam_ae {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2))
    (hA : betaBound Λ J hJ A < ⊤) (hα : 0 < alphaBound Λ J hJ A)
    (C : Matrix n m (Lp ℂ ⊤ (dualTorusMeasure Λ J))) :
    ∀ᵐ ξ ∂(dualTorusMeasure Λ J),
      let Aξ := transferMatrix Λ J hJ A ξ
      let Dξ := (Aξᴴ * Aξ)⁻¹ * Aξᴴ
      let Cξ := Matrix.of fun j i ↦ C j i ξ
      transferMatrix Λ J hJ (leftInverseKernelOfParam Λ J hJ A hA hα C) ξ =
        Dξ + Cξ * (1 - Aξ * Dξ) := by
  filter_upwards [transferMatrix_kernelOfTransfer_ae Λ J hJ
      (leftInverseTransferOfParam Λ J hJ A hA hα C),
    coeFn_lpTopOfMatrixFn Λ J (leftInverseFn Λ J hJ A C)
      (aestronglyMeasurable_leftInverseFn Λ J hJ A C)
      (ae_bounded_leftInverseFn Λ J hJ A hA hα C)] with ξ hker hfn
  ext j i; exact (hker j i).trans (hfn j i)

/-- Almost-everywhere transfer matrix of `moorePenroseKernel`: agrees a.e. with
`((Aξᴴ * Aξ)⁻¹ * Aξᴴ)` and its `toEuclideanLin` equals `Aξ.toEuclideanLin.moorePenroseInverse`. -/
theorem transferMatrix_moorePenroseKernel_ae {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [Nonempty n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2))
    (hA : betaBound Λ J hJ A < ⊤) (hα : 0 < alphaBound Λ J hJ A) :
    ∀ᵐ ξ ∂(dualTorusMeasure Λ J),
      transferMatrix Λ J hJ (moorePenroseKernel Λ J hJ A hA hα) ξ =
        ((transferMatrix Λ J hJ A ξ)ᴴ * transferMatrix Λ J hJ A ξ)⁻¹ *
          (transferMatrix Λ J hJ A ξ)ᴴ ∧
      (transferMatrix Λ J hJ (moorePenroseKernel Λ J hJ A hA hα) ξ).toEuclideanLin =
        (transferMatrix Λ J hJ A ξ).toEuclideanLin.moorePenroseInverse := by
  have hzero : ∀ p : n × m, ∀ᵐ ξ ∂(dualTorusMeasure Λ J),
      ((0 : Matrix n m (Lp ℂ ⊤ (dualTorusMeasure Λ J))) p.1 p.2 :
        LatticeDualTorus Λ J → ℂ) ξ = 0 := fun _ ↦ Lp.coeFn_zero ℂ ⊤ (dualTorusMeasure Λ J)
  filter_upwards [transferMatrix_leftInverseKernelOfParam_ae Λ J hJ A hA hα 0,
    ae_all_iff.mpr hzero, ae_isMoorePenroseInverse_gramInv Λ J hJ A hA hα]
    with ξ hB0 hz ⟨_, hmp_eq, _⟩
  have hC0 : (Matrix.of fun j i ↦
      ((0 : Matrix n m (Lp ℂ ⊤ (dualTorusMeasure Λ J))) j i :
        LatticeDualTorus Λ J → ℂ) ξ) = 0 := by ext j i; exact hz (j, i)
  have heq : transferMatrix Λ J hJ (moorePenroseKernel Λ J hJ A hA hα) ξ =
      gramInvAt Λ J hJ A ξ := by
    rw [← leftInverseKernelOfParam_zero, hB0, hC0, Matrix.zero_mul, add_zero]; rfl
  exact ⟨heq, heq ▸ hmp_eq⟩

/-- For every parameter matrix `C`, `matrixConvCLM (leftInverseKernelOfParam C)` is a left inverse
of `matrixConvCLM A`, yields an unconditional `HasSum` frame expansion, and generates a dual
Hilbert frame `convColFamily (leftInverseKernelOfParam C)`. -/
theorem comp_leftInverseKernelOfParam_eq_id {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [Nonempty n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2))
    (hA : betaBound Λ J hJ A < ⊤) (hα : 0 < alphaBound Λ J hJ A)
    (C : Matrix n m (Lp ℂ ⊤ (dualTorusMeasure Λ J))) :
    (matrixConvCLM Λ J hJ (leftInverseKernelOfParam Λ J hJ A hA hα C)
        (betaBound_leftInverseKernelOfParam_lt_top Λ J hJ A hA hα C)).comp
        (matrixConvCLM Λ J hJ A hA) = ContinuousLinearMap.id ℂ (SeqProd n Λ) ∧
      (∀ c : SeqProd n Λ, HasSum (fun p : m × Λ ↦ ⟪convRowFamily A p, c⟫_ℂ •
        convColFamily (leftInverseKernelOfParam Λ J hJ A hA hα C) p) c) ∧
      InnerProductSpace.IsHilbertFrame ℂ
        (convColFamily (leftInverseKernelOfParam Λ J hJ A hA hα C))
        (alphaBound Λ J hJ (matrixAdjoint (leftInverseKernelOfParam Λ J hJ A hA hα C))).toReal
        (betaBound Λ J hJ
          (matrixAdjoint (leftInverseKernelOfParam Λ J hJ A hA hα C))).toReal := by
  have hB := betaBound_leftInverseKernelOfParam_lt_top Λ J hJ A hA hα C
  have hcomp : (matrixConvCLM Λ J hJ (leftInverseKernelOfParam Λ J hJ A hA hα C) hB).comp
      (matrixConvCLM Λ J hJ A hA) = ContinuousLinearMap.id ℂ (SeqProd n Λ) := by
    rw [comp_matrixConvCLM_eq_id_iff]
    filter_upwards [transferMatrix_leftInverseKernelOfParam_ae Λ J hJ A hA hα C,
      ae_isMoorePenroseInverse_gramInv Λ J hJ A hA hα] with ξ hBξ ⟨_, _, hDA⟩
    let Aξ := transferMatrix Λ J hJ A ξ; let Dξ := gramInvAt Λ J hJ A ξ
    let Cξ := Matrix.of fun j i ↦ C j i ξ
    have hDA' : Dξ * Aξ = 1 := hDA
    rw [hBξ]; change (Dξ + Cξ * (1 - Aξ * Dξ)) * Aξ = 1
    calc (Dξ + Cξ * (1 - Aξ * Dξ)) * Aξ
        = Dξ * Aξ + Cξ * (Aξ - Aξ * (Dξ * Aξ)) := by
          simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul,
            Matrix.mul_assoc]
      _ = 1 := by rw [hDA', Matrix.mul_one, sub_self, Matrix.mul_zero, add_zero]
  obtain ⟨_, _, _, hfB, hsum1, _⟩ :=
    dual_frames_of_comp_matrixConvCLM_eq_id Λ J hJ A hA
      (leftInverseKernelOfParam Λ J hJ A hA hα C) hB hcomp
  exact ⟨hcomp, hsum1, hfB⟩

private theorem exists_injective_dual_kernels_of_card_lt {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n] (hcard : Fintype.card n < Fintype.card m)
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) (hA : betaBound Λ J hJ A < ⊤)
    (hα : 0 < alphaBound Λ J hJ A) :
    ∃ B_of : ℝ → Matrix n m (lp (fun _ : Λ ↦ ℂ) 2),
      Function.Injective B_of ∧
      (∀ t₁ t₂ : ℝ, convColFamily (B_of t₁) = convColFamily (B_of t₂) → t₁ = t₂) ∧
      (∀ t : ℝ, betaBound Λ J hJ (B_of t) < ⊤ ∧
        (∀ c : SeqProd n Λ,
          HasSum (fun p : m × Λ ↦ ⟪convRowFamily A p, c⟫_ℂ • convColFamily (B_of t) p) c) ∧
        (∃ α' β' : ℝ, InnerProductSpace.IsHilbertFrame ℂ (convColFamily (B_of t)) α' β')) := by
  let Q : LatticeDualTorus Λ J → Matrix m m ℂ := fun ξ ↦
    1 - transferMatrix Λ J hJ A ξ * gramInvAt Λ J hJ A ξ
  have htrace : ∀ᵐ ξ ∂(dualTorusMeasure Λ J), (Q ξ).trace ≠ 0 := by
    filter_upwards [ae_isMoorePenroseInverse_gramInv Λ J hJ A hA hα] with ξ ⟨_, _, hDA⟩
    have htr_prod : (transferMatrix Λ J hJ A ξ * gramInvAt Λ J hJ A ξ).trace =
        (Fintype.card n : ℂ) := by
      rw [Matrix.trace_mul_comm, show gramInvAt Λ J hJ A ξ * transferMatrix Λ J hJ A ξ = 1 from hDA,
        Matrix.trace_one]
    rw [show (Q ξ).trace = (1 : Matrix m m ℂ).trace - _ from Matrix.trace_sub _ _,
      Matrix.trace_one, htr_prod, sub_ne_zero]
    exact_mod_cast hcard.ne'
  have hi0 : ∃ i₀ : m, dualTorusMeasure Λ J {ξ | Q ξ i₀ i₀ ≠ 0} ≠ 0 := by
    by_contra! hnull
    have h0 : ∀ᵐ ξ ∂(dualTorusMeasure Λ J), ∀ i : m, Q ξ i i = 0 :=
      ae_all_iff.mpr fun i ↦ by simpa [ae_iff] using hnull i
    obtain ⟨ξ, hne, hz⟩ := (htrace.and h0).exists
    exact hne (Finset.sum_eq_zero fun i _ ↦ hz i)
  obtain ⟨i₀, hi₀⟩ := hi0; obtain ⟨j₀⟩ := ‹Nonempty n›
  let oneLp : Lp ℂ ⊤ (dualTorusMeasure Λ J) := (memLp_top_const (1 : ℂ)).toLp (fun _ ↦ 1)
  let C₀ : Matrix n m (Lp ℂ ⊤ (dualTorusMeasure Λ J)) :=
    Matrix.of fun j i ↦ if j = j₀ ∧ i = i₀ then oneLp else 0
  let B_of : ℝ → Matrix n m (lp (fun _ : Λ ↦ ℂ) 2) := fun t ↦
    leftInverseKernelOfParam Λ J hJ A hA hα ((t : ℂ) • C₀)
  have hinj_entry : ∀ t₁ t₂ : ℝ, B_of t₁ j₀ i₀ = B_of t₂ j₀ i₀ → t₁ = t₂ := fun t₁ t₂ hBt ↦ by
    have hsmul_ae : ∀ t : ℝ, ∀ p : n × m, ∀ᵐ ξ ∂(dualTorusMeasure Λ J),
        (((t : ℂ) • C₀) p.1 p.2 : Lp ℂ ⊤ (dualTorusMeasure Λ J)) ξ =
          if p.1 = j₀ ∧ p.2 = i₀ then (t : ℂ) else 0 := fun t ⟨j, i⟩ ↦ by
      filter_upwards [Lp.coeFn_smul (t : ℂ) (C₀ j i), (memLp_top_const (1 : ℂ)).coeFn_toLp,
        Lp.coeFn_zero ℂ ⊤ (dualTorusMeasure Λ J)] with ξ hs h1 h0
      dsimp only [Matrix.smul_apply]; rw [hs, Pi.smul_apply, smul_eq_mul]
      dsimp only [C₀, Matrix.of_apply]; split_ifs with hji
      · rw [h1, mul_one]
      · rw [h0, Pi.zero_apply, mul_zero]
    have hae_zero : ∀ᵐ ξ ∂(dualTorusMeasure Λ J), ((t₁ - t₂ : ℝ) : ℂ) * Q ξ i₀ i₀ = 0 := by
      filter_upwards [transferMatrix_leftInverseKernelOfParam_ae Λ J hJ A hA hα ((t₁ : ℂ) • C₀),
        transferMatrix_leftInverseKernelOfParam_ae Λ J hJ A hA hα ((t₂ : ℂ) • C₀),
        ae_all_iff.mpr (hsmul_ae t₁), ae_all_iff.mpr (hsmul_ae t₂)] with ξ hB1 hB2 hC1 hC2
      have h1 := congrArg (fun M : Matrix n m ℂ ↦ M j₀ i₀) hB1
      have h2 := congrArg (fun M : Matrix n m ℂ ↦ M j₀ i₀) hB2
      rw [show transferMatrix Λ J hJ (B_of t₁) ξ j₀ i₀ = transferMatrix Λ J hJ (B_of t₂) ξ j₀ i₀ by
        simp [transferMatrix_apply, hBt]] at h1
      have hdiff : (Matrix.of (fun j i ↦ (((t₁ : ℂ) • C₀) j i) ξ) * Q ξ) j₀ i₀ =
          (Matrix.of (fun j i ↦ (((t₂ : ℂ) • C₀) j i) ξ) * Q ξ) j₀ i₀ :=
        add_left_cancel (h1.symm.trans h2)
      have hval : ∀ t : ℝ, (∀ p : n × m, (((t : ℂ) • C₀) p.1 p.2 :
            Lp ℂ ⊤ (dualTorusMeasure Λ J)) ξ = if p.1 = j₀ ∧ p.2 = i₀ then (t : ℂ) else 0) →
          (Matrix.of (fun j i ↦ (((t : ℂ) • C₀) j i) ξ) * Q ξ) j₀ i₀ = (t : ℂ) * Q ξ i₀ i₀ :=
        fun t ht ↦ by
          rw [Matrix.mul_apply, Finset.sum_eq_single i₀
            (fun i _ hne ↦ by
              rw [Matrix.of_apply, ht (j₀, i), ite_eq_right (by simp [hne]), zero_mul])
            (fun hi ↦ absurd (Finset.mem_univ i₀) hi),
            Matrix.of_apply, ht (j₀, i₀), ite_eq_left ⟨rfl, rfl⟩]
      rw [hval t₁ hC1, hval t₂ hC2] at hdiff; push_cast; linear_combination hdiff
    by_contra hne
    have hQ0 : ∀ᵐ ξ ∂(dualTorusMeasure Λ J), Q ξ i₀ i₀ = 0 := by
      filter_upwards [hae_zero] with ξ hξ
      exact (mul_eq_zero.mp hξ).resolve_left (by exact_mod_cast sub_ne_zero.mpr hne)
    exact hi₀ (by simpa [ae_iff] using hQ0)
  refine ⟨B_of, fun t₁ t₂ h ↦ hinj_entry t₁ t₂ (by rw [h]), fun t₁ t₂ hfam ↦ hinj_entry t₁ t₂ ?_,
    fun t ↦ ?_⟩
  · ext k
    simpa [convColFamily_apply_apply] using
      congrArg (fun g : m × Λ → SeqProd n Λ ↦ g (i₀, 0) j₀ k) hfam
  · obtain ⟨_, hsum, hfr⟩ := comp_leftInverseKernelOfParam_eq_id Λ J hJ A hA hα ((t : ℂ) • C₀)
    exact ⟨betaBound_leftInverseKernelOfParam_lt_top Λ J hJ A hA hα _, hsum, _, _, hfr⟩

/-- **Item (iii) (Infinity of dual kernels when `M > N`)**: if `Fintype.card n < Fintype.card m`,
`betaBound Λ J hJ A < ⊤`, and `0 < alphaBound Λ J hJ A`, there exist infinitely many convolution
kernels `B` generating dual Hilbert frames for `convRowFamily A`. -/
theorem infinite_dual_frames_of_card_lt {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [Nonempty n] (hcard : Fintype.card n < Fintype.card m)
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) (hA : betaBound Λ J hJ A < ⊤)
    (hα : 0 < alphaBound Λ J hJ A) :
    Set.Infinite {B : Matrix n m (lp (fun _ : Λ ↦ ℂ) 2) |
      betaBound Λ J hJ B < ⊤ ∧
        (∀ c : SeqProd n Λ,
          HasSum (fun p : m × Λ ↦ ⟪convRowFamily A p, c⟫_ℂ • convColFamily B p) c) ∧
        (∃ α' β' : ℝ, InnerProductSpace.IsHilbertFrame ℂ (convColFamily B) α' β')} := by
  obtain ⟨B_of, hinj, _, hmem⟩ := exists_injective_dual_kernels_of_card_lt Λ J hJ hcard A hA hα
  exact Set.infinite_of_injective_forall_mem hinj hmem

/-- **Item (iii) (Infinity of distinct dual frame families when `M > N`)**: if
`Fintype.card n < Fintype.card m`, `betaBound Λ J hJ A < ⊤`, and `0 < alphaBound Λ J hJ A`, the
set of distinct dual Hilbert frame families `convColFamily B` for `convRowFamily A` is infinite. -/
theorem infinite_dual_frame_families_of_card_lt {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n] (hcard : Fintype.card n < Fintype.card m)
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) (hA : betaBound Λ J hJ A < ⊤)
    (hα : 0 < alphaBound Λ J hJ A) :
    Set.Infinite {g : m × Λ → SeqProd n Λ |
      ∃ B : Matrix n m (lp (fun _ : Λ ↦ ℂ) 2),
        betaBound Λ J hJ B < ⊤ ∧
        g = convColFamily B ∧
        (∀ c : SeqProd n Λ,
          HasSum (fun p : m × Λ ↦ ⟪convRowFamily A p, c⟫_ℂ • g p) c) ∧
        (∃ α' β' : ℝ, InnerProductSpace.IsHilbertFrame ℂ g α' β')} := by
  obtain ⟨B_of, _, hinj_fam, hmem⟩ :=
    exists_injective_dual_kernels_of_card_lt Λ J hJ hcard A hA hα
  refine Set.infinite_of_injective_forall_mem (f := fun t ↦ convColFamily (B_of t)) hinj_fam
    fun t ↦ ?_
  obtain ⟨hB, hsum, hfr⟩ := hmem t
  exact ⟨B_of t, hB, rfl, hsum, hfr⟩

/-- **Item (iv) (Square Riesz basis)**: for a square kernel `A` with `[Nonempty n]`,
`betaBound Λ J hJ A < ⊤`, and `0 < absDetBound Λ J hJ A`, `convRowFamily A` is an
`((alphaBound A).toReal, (betaBound A).toReal)`-Riesz basis of `SeqProd n Λ`. -/
theorem isRieszBasis_convRowFamily {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n (lp (fun _ : Λ ↦ ℂ) 2)) (hA : betaBound Λ J hJ A < ⊤)
    (hdet : 0 < absDetBound Λ J hJ A) :
    InnerProductSpace.IsRieszBasis ℂ (convRowFamily A)
      (alphaBound Λ J hJ A).toReal (betaBound Λ J hJ A).toReal := by
  have hα : 0 < alphaBound Λ J hJ A :=
    (alphaBound_pos_iff_detGramBound_pos Λ J hJ hA).mpr
      ((detGramBound_pos_iff_absDetBound_pos Λ J hJ A).mpr hdet)
  have hf := isHilbertFrame_convRowFamily Λ J hJ A hA hα
  have hbij := (bijective_matrixConvCLM_iff Λ J hJ A hA).mpr hdet
  have hsurj_ana : Function.Surjective hf.isBesselFamily.analysisCLM := by
    rw [analysisCLM_eq_comp Λ J hJ hf.isBesselFamily hA]
    exact seqProdEquivLpProd.surjective.comp hbij.2
  have hinj_syn : Function.Injective hf.isBesselFamily.synthesisCLM := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    refine ext_inner_right ℂ fun z ↦ ?_
    obtain ⟨c, rfl⟩ := hsurj_ana z
    rw [← hf.isBesselFamily.inner_synthesisCLM_left, hy, inner_zero_left, inner_zero_left]
  exact hf.isRieszBasis_of_injective_synthesisCLM hinj_syn

/-- **Item (iv) (Riesz basis characterization)**: under `[Nonempty n]`, `convRowFamily A` is a
Riesz basis of `SeqProd n Λ` iff `betaBound Λ J hJ A < ⊤ ∧ 0 < absDetBound Λ J hJ A`. -/
theorem isRieszBasis_convRowFamily_iff {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n (lp (fun _ : Λ ↦ ℂ) 2)) :
    (∃ α β : ℝ, InnerProductSpace.IsRieszBasis ℂ (convRowFamily A) α β) ↔
      betaBound Λ J hJ A < ⊤ ∧ 0 < absDetBound Λ J hJ A := by
  refine ⟨fun ⟨α, β, hb⟩ ↦ ?_, fun ⟨hA, hdet⟩ ↦ ⟨_, _, isRieszBasis_convRowFamily Λ J hJ A hA hdet⟩⟩
  have hf := hb.isHilbertFrame
  obtain ⟨hα, hA⟩ := (isHilbertFrame_convRowFamily_iff Λ J hJ A).mp ⟨α, β, hf⟩
  refine ⟨hA, (bijective_matrixConvCLM_iff Λ J hJ A hA).mp ?_⟩
  have hinj : Function.Injective (matrixConvCLM Λ J hJ A hA) :=
    ((injective_and_isClosed_range_matrixConvCLM_iff_alphaBound_pos Λ J hJ A hA).mpr hα).1
  have hinj_syn : Function.Injective hf.isBesselFamily.synthesisCLM :=
    hf.injective_synthesisCLM_of_isMinimalFamily
      ((InnerProductSpace.isRieszBasis_iff_isHilbertFrame_and_isMinimalFamily.mp hb).2)
  have hana := analysisCLM_eq_comp Λ J hJ hf.isBesselFamily hA
  have hclosed : IsClosed (Set.range hf.isBesselFamily.analysisCLM) := by
    have hclosed0 :=
      ((injective_and_isClosed_range_matrixConvCLM_iff_alphaBound_pos Λ J hJ A hA).mpr hα).2
    rw [hana, ContinuousLinearMap.coe_comp, Set.range_comp]
    exact seqProdEquivLpProd.toHomeomorph.isClosed_image.mpr hclosed0
  let R : Submodule ℂ (lp (fun _ : n × Λ ↦ ℂ) 2) :=
    LinearMap.range hf.isBesselFamily.analysisCLM.toLinearMap
  have hcompR : CompleteSpace R := hclosed.completeSpace_coe
  have horth : Rᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hadj0 : hf.isBesselFamily.synthesisCLM y = 0 := ext_inner_right ℂ fun c ↦ by
      rw [hf.isBesselFamily.inner_synthesisCLM_left, inner_zero_left]
      exact inner_eq_zero_symm.mp (hy (hf.isBesselFamily.analysisCLM c) ⟨c, rfl⟩)
    exact (Submodule.mem_bot ℂ).mpr (hinj_syn (hadj0.trans (map_zero _).symm))
  have hrange : R = ⊤ := by
    rw [← R.orthogonal_orthogonal, horth, Submodule.bot_orthogonal_eq_top]
  refine ⟨hinj, fun y ↦ ?_⟩
  obtain ⟨c, hc⟩ := LinearMap.range_eq_top.mp hrange (seqProdEquivLpProd y)
  change hf.isBesselFamily.analysisCLM c = seqProdEquivLpProd y at hc
  rw [hana] at hc
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry] at hc
  exact ⟨c, seqProdEquivLpProd.injective hc⟩

/-- For a square kernel `A` with `0 < absDetBound Λ J hJ A`, the transfer matrix of
`moorePenroseKernel Λ J hJ A hA hα` agrees a.e. with `(transferMatrix Λ J hJ A ξ)⁻¹`. -/
theorem transferMatrix_moorePenroseKernel_eq_inv_ae {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (A : Matrix n n (lp (fun _ : Λ ↦ ℂ) 2)) (hA : betaBound Λ J hJ A < ⊤)
    (hdet : 0 < absDetBound Λ J hJ A) :
    let hα := (alphaBound_pos_iff_detGramBound_pos Λ J hJ hA).mpr
      ((detGramBound_pos_iff_absDetBound_pos Λ J hJ A).mpr hdet)
    ∀ᵐ ξ ∂(dualTorusMeasure Λ J),
      transferMatrix Λ J hJ (moorePenroseKernel Λ J hJ A hA hα) ξ =
        (transferMatrix Λ J hJ A ξ)⁻¹ ∧
      transferMatrix Λ J hJ (moorePenroseKernel Λ J hJ A hA hα) ξ *
        transferMatrix Λ J hJ A ξ = 1 ∧
      transferMatrix Λ J hJ A ξ *
        transferMatrix Λ J hJ (moorePenroseKernel Λ J hJ A hA hα) ξ = 1 := by
  intro hα
  filter_upwards [transferMatrix_moorePenroseKernel_ae Λ J hJ A hA hα,
    ae_isUnit_det_gram_of_alphaBound_pos Λ J hJ A hA hα] with ξ ⟨hmp, _⟩ hGdet
  have hAdet : IsUnit (transferMatrix Λ J hJ A ξ).det := by
    rw [Matrix.det_mul] at hGdet; exact isUnit_of_mul_isUnit_right hGdet
  have hmul : transferMatrix Λ J hJ A ξ * (transferMatrix Λ J hJ A ξ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hAdet
  have hmul' : (transferMatrix Λ J hJ A ξ)⁻¹ * transferMatrix Λ J hJ A ξ = 1 :=
    Matrix.nonsing_inv_mul _ hAdet
  have hinv_eq : gramInvAt Λ J hJ A ξ = (transferMatrix Λ J hJ A ξ)⁻¹ := by
    calc gramInvAt Λ J hJ A ξ
        = gramInvAt Λ J hJ A ξ * (transferMatrix Λ J hJ A ξ * (transferMatrix Λ J hJ A ξ)⁻¹) := by
          rw [hmul, Matrix.mul_one]
      _ = (((transferMatrix Λ J hJ A ξ)ᴴ * transferMatrix Λ J hJ A ξ)⁻¹ *
            ((transferMatrix Λ J hJ A ξ)ᴴ * transferMatrix Λ J hJ A ξ)) *
            (transferMatrix Λ J hJ A ξ)⁻¹ := by simp only [gramInvAt, Matrix.mul_assoc]
      _ = (transferMatrix Λ J hJ A ξ)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hGdet, Matrix.one_mul]
  change transferMatrix Λ J hJ (moorePenroseKernel Λ J hJ A hA hα) ξ = gramInvAt Λ J hJ A ξ at hmp
  rw [hmp, hinv_eq]
  exact ⟨rfl, hmul', hmul⟩

/-- **Item (iv) (Unique dual Riesz basis)**: when `A` is a square kernel with `[Nonempty n]`,
`betaBound Λ J hJ A < ⊤`, and `0 < absDetBound Λ J hJ A`, `convColFamily (moorePenroseKernel ...)`
is the unique dual Riesz basis of `convRowFamily A`, satisfying biorthogonality, and any
left-inverse kernel `B` equals `moorePenroseKernel`. -/
theorem convColFamily_moorePenroseKernel_eq_dualFamily {n : Type*} [Fintype n] [DecidableEq n]
    [DecidableEq Λ] [Nonempty n] (A : Matrix n n (lp (fun _ : Λ ↦ ℂ) 2))
    (hA : betaBound Λ J hJ A < ⊤) (hdet : 0 < absDetBound Λ J hJ A) :
    let hα := (alphaBound_pos_iff_detGramBound_pos Λ J hJ hA).mpr
      ((detGramBound_pos_iff_absDetBound_pos Λ J hJ A).mpr hdet)
    let B_inv := moorePenroseKernel Λ J hJ A hA hα
    let hriesz := isRieszBasis_convRowFamily Λ J hJ A hA hdet
    convColFamily B_inv = hriesz.isHilbertFrame.dualFamily ∧
      (∀ (p q : n × Λ), ⟪convColFamily B_inv p, convRowFamily A q⟫_ℂ =
        if p = q then 1 else 0) ∧
      (∀ (B : Matrix n n (lp (fun _ : Λ ↦ ℂ) 2)) (hB : betaBound Λ J hJ B < ⊤),
        (matrixConvCLM Λ J hJ B hB).comp (matrixConvCLM Λ J hJ A hA) =
          ContinuousLinearMap.id ℂ (SeqProd n Λ) →
        B = B_inv ∧ convColFamily B = hriesz.isHilbertFrame.dualFamily) := by
  intro hα B_inv hriesz
  have hBinv_top := betaBound_moorePenroseKernel_lt_top Λ J hJ A hA hα
  have hcomp_inv : (matrixConvCLM Λ J hJ B_inv hBinv_top).comp (matrixConvCLM Λ J hJ A hA) =
      ContinuousLinearMap.id ℂ (SeqProd n Λ) := by
    simpa [B_inv] using (comp_leftInverseKernelOfParam_eq_id Λ J hJ A hA hα 0).1
  have hdual : convColFamily B_inv = hriesz.isHilbertFrame.dualFamily :=
    hriesz.eq_dualFamily_of_hasSum_inner
      ((hasSum_convRowFamily_smul_convColFamily_iff Λ J hJ A hA B_inv hBinv_top).mpr hcomp_inv)
  refine ⟨hdual, fun p q ↦ hdual ▸ hriesz.dualFamily_inner_eq_ite p q, fun B hB hcompB ↦ ?_⟩
  have hdualB : convColFamily B = hriesz.isHilbertFrame.dualFamily :=
    hriesz.eq_dualFamily_of_hasSum_inner
      ((hasSum_convRowFamily_smul_convColFamily_iff Λ J hJ A hA B hB).mpr hcompB)
  refine ⟨?_, hdualB⟩
  ext j i k
  simpa [convColFamily_apply_apply] using
    congrArg (fun g : n × Λ → SeqProd n Λ ↦ g (i, 0) j k) (hdualB.trans hdual.symm)

end LatticeTheory

section Witness

private abbrev stdFT := sympFourierSeries stdLattice2 sympRot2 sympRot2_skew

private abbrev stdChar := latticeDualChar stdLattice2 sympRot2 sympRot2_skew

private abbrev stdMeas := dualTorusMeasure stdLattice2 sympRot2

private theorem coeFn_stdFT_smul_single (a : ℂ) (v : stdLattice2) :
    (stdFT (a • lp.single (E := fun _ : stdLattice2 ↦ ℂ) 2 v 1) :
      LatticeDualTorus stdLattice2 sympRot2 → ℂ) =ᵐ[stdMeas] fun ξ ↦ a * stdChar v ξ := by
  classical
  rw [stdFT, map_smul, sympFourierSeries_single, one_smul]
  filter_upwards [Lp.coeFn_smul a (latticeDualCharBasis stdLattice2 sympRot2 sympRot2_skew v),
    coeFn_latticeDualCharBasis stdLattice2 sympRot2 sympRot2_skew v] with ξ h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2]

private theorem coeFn_stdFT_smul_single_zero (a : ℂ) :
    (stdFT (a • lp.single (E := fun _ : stdLattice2 ↦ ℂ) 2 0 1) :
      LatticeDualTorus stdLattice2 sympRot2 → ℂ) =ᵐ[stdMeas] fun _ ↦ a := by
  filter_upwards [coeFn_stdFT_smul_single a 0] with ξ hξ; simpa [stdChar] using hξ

private theorem coeFn_stdFT_smul_star_single (a : ℂ) (v : stdLattice2) :
    (stdFT (a • seqStar (lp.single (E := fun _ : stdLattice2 ↦ ℂ) 2 v 1)) :
      LatticeDualTorus stdLattice2 sympRot2 → ℂ) =ᵐ[stdMeas] fun ξ ↦ a * star (stdChar v ξ) := by
  classical
  rw [stdFT, map_smul]
  filter_upwards [Lp.coeFn_smul a (stdFT (seqStar (lp.single 2 v 1))),
    coeFn_sympFourierSeries_seqStar stdLattice2 sympRot2 sympRot2_skew _,
    coeFn_stdFT_smul_single 1 v] with ξ hs hst he
  rw [hs, Pi.smul_apply, smul_eq_mul, hst, show stdFT (lp.single 2 v 1) ξ = stdChar v ξ by
    simpa [stdFT, one_smul, one_mul] using he]

private theorem coeFn_stdFT_zero :
    (stdFT (0 : lp (fun _ : stdLattice2 ↦ ℂ) 2) :
      LatticeDualTorus stdLattice2 sympRot2 → ℂ) =ᵐ[stdMeas] fun _ ↦ 0 := by
  rw [stdFT, map_zero]; exact (Lp.coeFn_zero ℂ 2 _).trans (ae_of_all _ fun _ ↦ rfl)

private theorem betaBound_le_of_sum_norm_sq_ae {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n (lp (fun _ : stdLattice2 ↦ ℂ) 2)) (M : ℝ)
    (hM : ∀ᵐ ξ ∂stdMeas,
      ∑ i : m, ∑ j : n, ‖transferMatrix stdLattice2 sympRot2 sympRot2_skew A ξ i j‖ ^ 2 ≤ M) :
    betaBound stdLattice2 sympRot2 sympRot2_skew A < ⊤ := by
  refine (essSup_le_of_ae_le (ENNReal.ofReal M) ?_).trans_lt ENNReal.ofReal_lt_top
  filter_upwards [hM] with ξ hξ
  exact ENNReal.ofReal_le_ofReal ((maxGramEig_le_sum_norm_sq _).trans hξ)

/-- Concrete rectangular `3 × 2` frame and dual-frame witness on `stdLattice2` / `sympRot2`:
`convRowFamily witnessRectKernel` is a Hilbert frame admitting infinitely many dual frames,
together with two explicit distinct dual kernels `B₁ ≠ B₂` generating distinct dual frames. -/
private theorem witness_stdLattice2_frame_dual :
    betaBound stdLattice2 sympRot2 sympRot2_skew witnessRectKernel < ⊤ ∧
      0 < alphaBound stdLattice2 sympRot2 sympRot2_skew witnessRectKernel ∧
      InnerProductSpace.IsHilbertFrame ℂ (convRowFamily witnessRectKernel)
        (alphaBound stdLattice2 sympRot2 sympRot2_skew witnessRectKernel).toReal
        (betaBound stdLattice2 sympRot2 sympRot2_skew witnessRectKernel).toReal ∧
      Set.Infinite {B : Matrix (Fin 2) (Fin 3) (lp (fun _ : stdLattice2 ↦ ℂ) 2) |
        betaBound stdLattice2 sympRot2 sympRot2_skew B < ⊤ ∧
          (∀ c : SeqProd (Fin 2) stdLattice2, HasSum (fun p : Fin 3 × stdLattice2 ↦
            ⟪convRowFamily witnessRectKernel p, c⟫_ℂ • convColFamily B p) c) ∧
          (∃ α' β' : ℝ, InnerProductSpace.IsHilbertFrame ℂ (convColFamily B) α' β')} ∧
      ∃ (B₁ B₂ : Matrix (Fin 2) (Fin 3) (lp (fun _ : stdLattice2 ↦ ℂ) 2)),
        betaBound stdLattice2 sympRot2 sympRot2_skew B₁ < ⊤ ∧
        betaBound stdLattice2 sympRot2 sympRot2_skew B₂ < ⊤ ∧
        B₁ ≠ B₂ ∧ convColFamily B₁ ≠ convColFamily B₂ ∧
        (∀ c : SeqProd (Fin 2) stdLattice2, HasSum (fun p : Fin 3 × stdLattice2 ↦
          ⟪convRowFamily witnessRectKernel p, c⟫_ℂ • convColFamily B₁ p) c) ∧
        (∀ c : SeqProd (Fin 2) stdLattice2, HasSum (fun p : Fin 3 × stdLattice2 ↦
          ⟪convRowFamily witnessRectKernel p, c⟫_ℂ • convColFamily B₂ p) c) := by
  classical
  let d0 : lp (fun _ : stdLattice2 ↦ ℂ) 2 := lp.single 2 0 1
  let d1 : lp (fun _ : stdLattice2 ↦ ℂ) 2 := lp.single 2 stdE0 1
  let B₁ : Matrix (Fin 2) (Fin 3) (lp (fun _ : stdLattice2 ↦ ℂ) 2) :=
    Matrix.of ![![(1 : ℂ) • d0, 0, 0], ![0, (1 : ℂ) • d0, 0]]
  let B₂ : Matrix (Fin 2) (Fin 3) (lp (fun _ : stdLattice2 ↦ ℂ) 2) :=
    Matrix.of ![![0, 0, (1 : ℂ) • seqStar d1], ![0, (1 : ℂ) • d0, 0]]
  have hr : ∀ (i : Fin 3) (j : Fin 2), witnessRectKernel i j =
      (Matrix.of ![![(1 : ℂ) • d0, 0], ![0, (1 : ℂ) • d0], ![(1 : ℂ) • d1, 0]]) i j :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [d0, d1]; all_goals rfl
  have hA_ae : ∀ᵐ ξ ∂stdMeas, transferMatrix stdLattice2 sympRot2 sympRot2_skew
      witnessRectKernel ξ = Matrix.of ![![1, 0], ![0, 1], ![1 * stdChar stdE0 ξ, 0]] := by
    filter_upwards [coeFn_stdFT_smul_single_zero 1, coeFn_stdFT_smul_single 1 stdE0,
      coeFn_stdFT_zero] with ξ hξ0 hξ1 hξz
    ext i j; rw [transferMatrix_apply, hr i j]
    fin_cases i <;> fin_cases j <;>
    · dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      first | exact hξz | exact hξ0 | exact hξ1
  have hA : betaBound stdLattice2 sympRot2 sympRot2_skew witnessRectKernel < ⊤ := by
    refine betaBound_le_of_sum_norm_sq_ae witnessRectKernel 3 (hA_ae.mono fun ξ hξ ↦ ?_)
    rw [hξ, Fin.sum_univ_three]
    simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, one_mul, norm_one, norm_zero, stdChar]
    norm_num
  have hα : 0 < alphaBound stdLattice2 sympRot2 sympRot2_skew witnessRectKernel := by
    refine lt_of_lt_of_le zero_lt_one (le_essInf_of_ae_le _ (hA_ae.mono fun ξ hξ ↦ ?_))
    suffices 1 ≤ minGramEig (transferMatrix stdLattice2 sympRot2 sympRot2_skew
        witnessRectKernel ξ) by
      simpa using ENNReal.ofReal_le_ofReal this
    obtain ⟨v, hv1, hveq⟩ := exists_unit_eigenvector_minGramEig
      (transferMatrix stdLattice2 sympRot2 sympRot2_skew witnessRectKernel ξ)
    have hv : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = 1 := by
      have := congrArg (· ^ 2) hv1
      rwa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, one_pow] at this
    rw [← hveq, hξ, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, one_mul, zero_mul, add_zero, zero_add, norm_mul,
      stdChar, norm_latticeDualChar]
    nlinarith [sq_nonneg ‖v 0‖]
  have hframe := isHilbertFrame_convRowFamily stdLattice2 sympRot2 sympRot2_skew
    witnessRectKernel hA hα
  have hinf := infinite_dual_frames_of_card_lt stdLattice2 sympRot2 sympRot2_skew
    (by decide : Fintype.card (Fin 2) < Fintype.card (Fin 3)) witnessRectKernel hA hα
  have hB1_ae : ∀ᵐ ξ ∂stdMeas, transferMatrix stdLattice2 sympRot2 sympRot2_skew B₁ ξ =
      Matrix.of ![![1, 0, 0], ![0, 1, 0]] := by
    filter_upwards [coeFn_stdFT_smul_single_zero 1, coeFn_stdFT_zero] with ξ hξ0 hξz
    ext i j; fin_cases i <;> fin_cases j <;>
    · dsimp only [transferMatrix_apply, B₁, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
      first | exact hξz | exact hξ0
  have hB2_ae : ∀ᵐ ξ ∂stdMeas, transferMatrix stdLattice2 sympRot2 sympRot2_skew B₂ ξ =
      Matrix.of ![![0, 0, 1 * star (stdChar stdE0 ξ)], ![0, 1, 0]] := by
    filter_upwards [coeFn_stdFT_smul_single_zero 1, coeFn_stdFT_smul_star_single 1 stdE0,
      coeFn_stdFT_zero] with ξ hξ0 hξ1 hξz
    ext i j; fin_cases i <;> fin_cases j <;>
    · dsimp only [transferMatrix_apply, B₂, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
      first | exact hξz | exact hξ0 | exact hξ1
  have hB1 : betaBound stdLattice2 sympRot2 sympRot2_skew B₁ < ⊤ := by
    refine betaBound_le_of_sum_norm_sq_ae B₁ 2 (hB1_ae.mono fun ξ hξ ↦ ?_)
    rw [hξ, Fin.sum_univ_two]
    simp only [Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, norm_one, norm_zero]; norm_num
  have hB2 : betaBound stdLattice2 sympRot2 sympRot2_skew B₂ < ⊤ := by
    refine betaBound_le_of_sum_norm_sq_ae B₂ 2 (hB2_ae.mono fun ξ hξ ↦ ?_)
    rw [hξ, Fin.sum_univ_two]
    simp only [Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, one_mul, norm_one, norm_zero]; norm_num
  have hcomp1 : (matrixConvCLM stdLattice2 sympRot2 sympRot2_skew B₁ hB1).comp
      (matrixConvCLM stdLattice2 sympRot2 sympRot2_skew witnessRectKernel hA) =
      ContinuousLinearMap.id ℂ (SeqProd (Fin 2) stdLattice2) := by
    rw [comp_matrixConvCLM_eq_id_iff]; filter_upwards [hA_ae, hB1_ae] with ξ hAξ hBξ
    rw [hAξ, hBξ]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hcomp2 : (matrixConvCLM stdLattice2 sympRot2 sympRot2_skew B₂ hB2).comp
      (matrixConvCLM stdLattice2 sympRot2 sympRot2_skew witnessRectKernel hA) =
      ContinuousLinearMap.id ℂ (SeqProd (Fin 2) stdLattice2) := by
    rw [comp_matrixConvCLM_eq_id_iff]; filter_upwards [hA_ae, hB2_ae] with ξ hAξ hBξ
    have hmul_chi : (starRingEnd ℂ) (stdChar stdE0 ξ) * stdChar stdE0 ξ = 1 := by
      rw [Complex.conj_mul', stdChar, norm_latticeDualChar]; norm_num
    rw [hAξ, hBξ]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, hmul_chi]
  have hne : B₁ ≠ B₂ := fun h ↦ by
    have h00 : B₁ 0 0 0 = B₂ 0 0 0 := by rw [h]
    simp [B₁, B₂, d0] at h00
  have hfam_ne : convColFamily B₁ ≠ convColFamily B₂ := fun h ↦ by
    have h00 : convColFamily B₁ (0, 0) 0 0 = convColFamily B₂ (0, 0) 0 0 := by rw [h]
    simp [convColFamily_apply_apply, B₁, B₂, d0] at h00
  exact ⟨hA, hα, hframe, hinf, B₁, B₂, hB1, hB2, hne, hfam_ne,
    (hasSum_convRowFamily_smul_convColFamily_iff _ _ _ _ _ _ _).mpr hcomp1,
    (hasSum_convRowFamily_smul_convColFamily_iff _ _ _ _ _ _ _).mpr hcomp2⟩

/-- Concrete square `2 × 2` Riesz basis witness on `stdLattice2` / `sympRot2`:
`convRowFamily witnessSquareIsoKernel` is a Riesz basis with an explicit unique biorthogonal dual
`convColFamily B_inv`. -/
private theorem witness_stdLattice2_square_riesz :
    ∃ (hA : betaBound stdLattice2 sympRot2 sympRot2_skew witnessSquareIsoKernel < ⊤)
      (hdet : 0 < absDetBound stdLattice2 sympRot2 sympRot2_skew witnessSquareIsoKernel),
      InnerProductSpace.IsRieszBasis ℂ (convRowFamily witnessSquareIsoKernel)
        (alphaBound stdLattice2 sympRot2 sympRot2_skew witnessSquareIsoKernel).toReal
        (betaBound stdLattice2 sympRot2 sympRot2_skew witnessSquareIsoKernel).toReal ∧
      ∃ (B_inv : Matrix (Fin 2) (Fin 2) (lp (fun _ : stdLattice2 ↦ ℂ) 2)),
        betaBound stdLattice2 sympRot2 sympRot2_skew B_inv < ⊤ ∧
        convColFamily B_inv =
          (isRieszBasis_convRowFamily stdLattice2 sympRot2 sympRot2_skew
            witnessSquareIsoKernel hA hdet).isHilbertFrame.dualFamily ∧
        (∀ p q : Fin 2 × stdLattice2,
          ⟪convColFamily B_inv p, convRowFamily witnessSquareIsoKernel q⟫_ℂ =
            if p = q then 1 else 0) ∧
        (∀ c : SeqProd (Fin 2) stdLattice2, HasSum (fun p : Fin 2 × stdLattice2 ↦
          ⟪convRowFamily witnessSquareIsoKernel p, c⟫_ℂ • convColFamily B_inv p) c) := by
  classical
  let d0 : lp (fun _ : stdLattice2 ↦ ℂ) 2 := lp.single 2 0 1
  let d1 : lp (fun _ : stdLattice2 ↦ ℂ) 2 := lp.single 2 stdE0 1
  let B_inv : Matrix (Fin 2) (Fin 2) (lp (fun _ : stdLattice2 ↦ ℂ) 2) :=
    Matrix.of ![![(1 / 2 : ℂ) • seqStar d1, -(1 / 6 : ℂ) • seqStar d1], ![0, (1 / 3 : ℂ) • d0]]
  have hs : ∀ i j : Fin 2, witnessSquareIsoKernel i j =
      (Matrix.of ![![(2 : ℂ) • d1, (1 : ℂ) • d0], ![0, (3 : ℂ) • d0]]) i j :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [d0, d1]; all_goals rfl
  have hA_ae : ∀ᵐ ξ ∂stdMeas, transferMatrix stdLattice2 sympRot2 sympRot2_skew
      witnessSquareIsoKernel ξ = Matrix.of ![![2 * stdChar stdE0 ξ, 1], ![0, 3]] := by
    filter_upwards [coeFn_stdFT_smul_single_zero 1, coeFn_stdFT_zero,
      coeFn_stdFT_smul_single 2 stdE0, coeFn_stdFT_smul_single_zero 3] with ξ hξ0 hξz hξ2 hξ3
    ext i j; rw [transferMatrix_apply, hs i j]; fin_cases i <;> fin_cases j <;>
    · dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      first | exact hξ2 | exact hξ0 | exact hξz | exact hξ3
  have hA : betaBound stdLattice2 sympRot2 sympRot2_skew witnessSquareIsoKernel < ⊤ := by
    refine betaBound_le_of_sum_norm_sq_ae witnessSquareIsoKernel 14 (hA_ae.mono fun ξ hξ ↦ ?_)
    rw [hξ, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_mul, RCLike.norm_ofNat, norm_one, norm_zero, stdChar, norm_latticeDualChar, mul_one]
    norm_num
  have hdet : 0 < absDetBound stdLattice2 sympRot2 sympRot2_skew witnessSquareIsoKernel := by
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 6)
      (le_essInf_of_ae_le _ (hA_ae.mono fun ξ hξ ↦ ?_))
    dsimp only
    rw [hξ, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, sub_zero,
      ← ofReal_norm, norm_mul, RCLike.norm_ofNat, stdChar, norm_latticeDualChar, mul_one]
    norm_num
  have hriesz := isRieszBasis_convRowFamily stdLattice2 sympRot2 sympRot2_skew
    witnessSquareIsoKernel hA hdet
  have hB_ae : ∀ᵐ ξ ∂stdMeas, transferMatrix stdLattice2 sympRot2 sympRot2_skew B_inv ξ =
      Matrix.of ![![(1 / 2 : ℂ) * star (stdChar stdE0 ξ),
        -(1 / 6 : ℂ) * star (stdChar stdE0 ξ)], ![0, (1 / 3 : ℂ)]] := by
    filter_upwards [coeFn_stdFT_smul_star_single (1 / 2) stdE0,
      coeFn_stdFT_smul_star_single (-(1 / 6)) stdE0, coeFn_stdFT_zero,
      coeFn_stdFT_smul_single_zero (1 / 3)] with ξ h12 h16 hξz hξ13
    ext i j; fin_cases i <;> fin_cases j <;>
    · dsimp only [transferMatrix_apply, B_inv, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      first | exact h12 | exact h16 | exact hξz | exact hξ13
  have hB : betaBound stdLattice2 sympRot2 sympRot2_skew B_inv < ⊤ := by
    refine betaBound_le_of_sum_norm_sq_ae B_inv 1 (hB_ae.mono fun ξ hξ ↦ ?_)
    rw [hξ, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_mul, norm_neg, norm_div, norm_one, RCLike.norm_ofNat, norm_star, stdChar,
      norm_latticeDualChar, norm_zero, mul_one]; norm_num
  have hcomp : (matrixConvCLM stdLattice2 sympRot2 sympRot2_skew B_inv hB).comp
      (matrixConvCLM stdLattice2 sympRot2 sympRot2_skew witnessSquareIsoKernel hA) =
      ContinuousLinearMap.id ℂ (SeqProd (Fin 2) stdLattice2) := by
    rw [comp_matrixConvCLM_eq_id_iff]; filter_upwards [hA_ae, hB_ae] with ξ hAξ hBξ
    rw [hAξ, hBξ]; ext i j
    have hmul_chi : (starRingEnd ℂ) (stdChar stdE0 ξ) * stdChar stdE0 ξ = 1 := by
      rw [Complex.conj_mul', stdChar, norm_latticeDualChar]; norm_num
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hmul_chi
    · ring
  have huniq := (convColFamily_moorePenroseKernel_eq_dualFamily stdLattice2 sympRot2 sympRot2_skew
    witnessSquareIsoKernel hA hdet).2.2 B_inv hB hcomp
  have hsum := (hasSum_convRowFamily_smul_convColFamily_iff _ _ _ _ _ _ _).mpr hcomp
  refine ⟨hA, hdet, hriesz, B_inv, hB, huniq.2, fun p q ↦ ?_, hsum⟩
  rw [huniq.2]; exact hriesz.dualFamily_inner_eq_ite p q

end Witness

end PaperLib.DiscreteConvolution
