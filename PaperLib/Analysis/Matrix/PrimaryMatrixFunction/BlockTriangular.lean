module

public import PaperLib.Analysis.Matrix.PrimaryMatrixFunction.Frechet
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Block Upper Triangular Primary Matrix Functions and Adjoint Trace Duality

For finite complex matrices, this module establishes the block upper triangular primary matrix
function formula (Higham 2008, Theorem 1.13; Kenney and Laub 1998), its equal-diagonal Fréchet
derivative specialization (Najfeld and Havel 1995; Higham 2008, Theorem 3.6), and the
trace-inner-product adjoint identity for `PaperLib.Matrix.primaryFunDeriv`
(Higham 2008, Problem 3.2):

1. `PaperLib.Matrix.primaryFunOffDiag`: the off-diagonal Sylvester-type Cauchy integral operator
   `(2πi)⁻¹ ∮_C f(s) (s I - A₁)⁻¹ B (s I - A₂)⁻¹ ds` over a spectral cycle `C` isolating
   `spectrum ℂ A₁ ∪ spectrum ℂ A₂` inside `U`, with cycle independence
   (`primaryFunOffDiag_eq_integral`) and linearity in `B`
   (`primaryFunOffDiag_zero`, `primaryFunOffDiag_add`, `primaryFunOffDiag_smul`).
2. `PaperLib.Matrix.primaryFun_fromBlocks_zero`: for `U` open, `DifferentiableOn ℂ f U`,
   `spectrum ℂ A₁ ⊆ U`, and `spectrum ℂ A₂ ⊆ U`,
   `primaryFun U f (fromBlocks A₁ B 0 A₂) =`
   `fromBlocks (primaryFun U f A₁) (primaryFunOffDiag U f A₁ A₂ B) 0 (primaryFun U f A₂)`.
3. `PaperLib.Matrix.primaryFunOffDiag_self` and `PaperLib.Matrix.primaryFun_fromBlocks_self`:
   when `A₁ = A₂ = A`, `primaryFunOffDiag U f A A E = primaryFunDeriv U f A E` and
   `primaryFun U f (fromBlocks A E 0 A) =`
   `fromBlocks (primaryFun U f A) (primaryFunDeriv U f A E) 0 (primaryFun U f A)`.
4. `PaperLib.Matrix.conjScalarFun` (`z ↦ star (f (star z))`) and the trace-inner-product adjoint
   identities `PaperLib.Matrix.trace_conjTranspose_mul_primaryFunDeriv` and
   `PaperLib.Matrix.trace_conjTranspose_mul_primaryFunDeriv_of_conj_eq`.

## Main declarations

* `PaperLib.Matrix.primaryFunOffDiag`,
  `PaperLib.Matrix.primaryFunOffDiag_eq_integral`, `PaperLib.Matrix.primaryFunOffDiag_zero`,
  `PaperLib.Matrix.primaryFunOffDiag_add`, `PaperLib.Matrix.primaryFunOffDiag_smul`.
* `PaperLib.Matrix.primaryFun_fromBlocks_zero`.
* `PaperLib.Matrix.primaryFunOffDiag_self`, `PaperLib.Matrix.primaryFun_fromBlocks_self`.
* `PaperLib.Matrix.conjScalarFun`, `PaperLib.Matrix.conjScalarFun_apply`,
  `PaperLib.Matrix.differentiableOn_conjScalarFun`, `PaperLib.Matrix.conjScalarFun_exp`,
  `PaperLib.Matrix.trace_conjTranspose_mul_primaryFunDeriv`,
  `PaperLib.Matrix.trace_conjTranspose_mul_primaryFunDeriv_of_conj_eq`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter Matrix MeasureTheory Metric Set Topology TauCeti.Contour
open scoped InnerProductSpace Interval Matrix Real

namespace PaperLib.Matrix

/-! ## Block resolvent algebra and off-diagonal Cauchy integral operator -/

section BlockResolvent

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private theorem algebraMap_sub_fromBlocks (s : ℂ) (A₁ : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (A₂ : Matrix n n ℂ) :
    algebraMap ℂ (Matrix (m ⊕ n) (m ⊕ n) ℂ) s - fromBlocks A₁ B C A₂ =
      fromBlocks (algebraMap ℂ (Matrix m m ℂ) s - A₁) (-B) (-C)
        (algebraMap ℂ (Matrix n n ℂ) s - A₂) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]

private theorem resolvent_fromBlocks_zero (A₁ : Matrix m m ℂ) (A₂ : Matrix n n ℂ)
    (B : Matrix m n ℂ) {s : ℂ} (hs₁ : s ∉ spectrum ℂ A₁) (hs₂ : s ∉ spectrum ℂ A₂) :
    s ∉ spectrum ℂ (fromBlocks A₁ B 0 A₂) ∧
      _root_.resolvent (fromBlocks A₁ B 0 A₂) s =
        fromBlocks (_root_.resolvent A₁ s) (_root_.resolvent A₁ s * B * _root_.resolvent A₂ s)
          0 (_root_.resolvent A₂ s) := by
  have hU₁ : IsUnit (algebraMap ℂ (Matrix m m ℂ) s - A₁) :=
    _root_.spectrum.mem_resolventSet_iff.mp (_root_.spectrum.notMem_iff.mp hs₁)
  have hU₂ : IsUnit (algebraMap ℂ (Matrix n n ℂ) s - A₂) :=
    _root_.spectrum.mem_resolventSet_iff.mp (_root_.spectrum.notMem_iff.mp hs₂)
  set M₁ := algebraMap ℂ (Matrix m m ℂ) s - A₁
  set M₂ := algebraMap ℂ (Matrix n n ℂ) s - A₂
  set R₁ := _root_.resolvent A₁ s
  set R₂ := _root_.resolvent A₂ s
  have hMR₁ : M₁ * R₁ = 1 := Ring.mul_inverse_cancel _ hU₁
  have hRM₁ : R₁ * M₁ = 1 := Ring.inverse_mul_cancel _ hU₁
  have hMR₂ : M₂ * R₂ = 1 := Ring.mul_inverse_cancel _ hU₂
  have hRM₂ : R₂ * M₂ = 1 := Ring.inverse_mul_cancel _ hU₂
  set M := algebraMap ℂ (Matrix (m ⊕ n) (m ⊕ n) ℂ) s - fromBlocks A₁ B 0 A₂
  set X := fromBlocks R₁ (R₁ * B * R₂) 0 R₂
  have hM_eq : M = fromBlocks M₁ (-B) 0 M₂ := by
    simpa [M, M₁, M₂] using algebraMap_sub_fromBlocks s A₁ B 0 A₂
  have hMX : M * X = 1 := by
    rw [hM_eq]
    dsimp only [X]
    rw [fromBlocks_multiply, hMR₁, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add,
      Matrix.zero_mul, Matrix.mul_zero, hMR₂, zero_add]
    have h12 : M₁ * (R₁ * B * R₂) + -B * R₂ = 0 := by
      calc M₁ * (R₁ * B * R₂) + -B * R₂
          = ((M₁ * R₁) * B) * R₂ + (-B) * R₂ := by simp only [Matrix.mul_assoc]
        _ = ((1 : Matrix m m ℂ) * B) * R₂ + (-B) * R₂ := by rw [hMR₁]
        _ = B * R₂ - B * R₂ := by rw [Matrix.one_mul, Matrix.neg_mul, ← sub_eq_add_neg]
        _ = 0 := sub_self _
    rw [h12, fromBlocks_one]
  have hXM : X * M = 1 := by
    rw [hM_eq]
    dsimp only [X]
    rw [fromBlocks_multiply, hRM₁, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add,
      Matrix.zero_mul, Matrix.mul_zero, hRM₂, zero_add]
    have h12 : R₁ * -B + R₁ * B * R₂ * M₂ = 0 := by
      calc R₁ * -B + R₁ * B * R₂ * M₂
          = -(R₁ * B) + R₁ * B * (R₂ * M₂) := by
            rw [Matrix.mul_neg]; simp only [Matrix.mul_assoc]
        _ = -(R₁ * B) + R₁ * B * (1 : Matrix n n ℂ) := by rw [hRM₂]
        _ = -(R₁ * B) + R₁ * B := by rw [Matrix.mul_one]
        _ = 0 := neg_add_cancel _
    rw [h12, fromBlocks_one]
  have hUM : IsUnit M := ⟨⟨M, X, hMX, hXM⟩, rfl⟩
  refine ⟨_root_.spectrum.notMem_iff.mpr (_root_.spectrum.mem_resolventSet_iff.mpr hUM), ?_⟩
  rw [_root_.resolvent]
  change Ring.inverse M = X
  calc Ring.inverse M
      = Ring.inverse M * (M * X) := by rw [hMX, mul_one]
    _ = (Ring.inverse M * M) * X := (mul_assoc _ _ _).symm
    _ = X := by rw [Ring.inverse_mul_cancel _ hUM, one_mul]

private theorem spectrum_fromBlocks_zero_eq (A₁ : Matrix m m ℂ) (A₂ : Matrix n n ℂ) :
    spectrum ℂ (fromBlocks A₁ (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) A₂) =
      spectrum ℂ A₁ ∪ spectrum ℂ A₂ := by
  ext s
  simp only [mem_union]
  constructor
  · intro hs
    by_contra hnot
    push Not at hnot
    exact (resolvent_fromBlocks_zero A₁ A₂ 0 hnot.1 hnot.2).1 hs
  · rintro (hs₁ | hs₂) hs
    · have hU : IsUnit (algebraMap ℂ (Matrix (m ⊕ n) (m ⊕ n) ℂ) s -
          fromBlocks A₁ (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) A₂) :=
        _root_.spectrum.mem_resolventSet_iff.mp hs
      obtain ⟨u, hu⟩ := hU
      have hM : (u : Matrix (m ⊕ n) (m ⊕ n) ℂ) =
          fromBlocks (algebraMap ℂ (Matrix m m ℂ) s - A₁) 0 0
            (algebraMap ℂ (Matrix n n ℂ) s - A₂) := by
        simpa using hu.trans (algebraMap_sub_fromBlocks s A₁ 0 0 A₂)
      set Y : Matrix (m ⊕ n) (m ⊕ n) ℂ :=
        ((u⁻¹ : (Matrix (m ⊕ n) (m ⊕ n) ℂ)ˣ) : Matrix (m ⊕ n) (m ⊕ n) ℂ)
      have h1 : (u : Matrix (m ⊕ n) (m ⊕ n) ℂ) * Y = 1 := Units.mul_inv u
      have h2 : Y * (u : Matrix (m ⊕ n) (m ⊕ n) ℂ) = 1 := Units.inv_mul u
      rw [← Matrix.fromBlocks_toBlocks Y, hM, fromBlocks_multiply,
        ← fromBlocks_one] at h1 h2
      have h11 : (algebraMap ℂ (Matrix m m ℂ) s - A₁) * Y.toBlocks₁₁ = 1 := by
        have h := congrArg toBlocks₁₁ h1
        simpa [← fromBlocks_one] using h
      have h11' : Y.toBlocks₁₁ * (algebraMap ℂ (Matrix m m ℂ) s - A₁) = 1 := by
        have h := congrArg toBlocks₁₁ h2
        simpa [← fromBlocks_one] using h
      exact hs₁ (_root_.spectrum.mem_resolventSet_iff.mpr ⟨⟨_, Y.toBlocks₁₁, h11, h11'⟩, rfl⟩)
    · have hU : IsUnit (algebraMap ℂ (Matrix (m ⊕ n) (m ⊕ n) ℂ) s -
          fromBlocks A₁ (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) A₂) :=
        _root_.spectrum.mem_resolventSet_iff.mp hs
      obtain ⟨u, hu⟩ := hU
      have hM : (u : Matrix (m ⊕ n) (m ⊕ n) ℂ) =
          fromBlocks (algebraMap ℂ (Matrix m m ℂ) s - A₁) 0 0
            (algebraMap ℂ (Matrix n n ℂ) s - A₂) := by
        simpa using hu.trans (algebraMap_sub_fromBlocks s A₁ 0 0 A₂)
      set Y : Matrix (m ⊕ n) (m ⊕ n) ℂ :=
        ((u⁻¹ : (Matrix (m ⊕ n) (m ⊕ n) ℂ)ˣ) : Matrix (m ⊕ n) (m ⊕ n) ℂ)
      have h1 : (u : Matrix (m ⊕ n) (m ⊕ n) ℂ) * Y = 1 := Units.mul_inv u
      have h2 : Y * (u : Matrix (m ⊕ n) (m ⊕ n) ℂ) = 1 := Units.inv_mul u
      rw [← Matrix.fromBlocks_toBlocks Y, hM, fromBlocks_multiply,
        ← fromBlocks_one] at h1 h2
      have h22 : (algebraMap ℂ (Matrix n n ℂ) s - A₂) * Y.toBlocks₂₂ = 1 := by
        have h := congrArg toBlocks₂₂ h1
        simpa [← fromBlocks_one] using h
      have h22' : Y.toBlocks₂₂ * (algebraMap ℂ (Matrix n n ℂ) s - A₂) = 1 := by
        have h := congrArg toBlocks₂₂ h2
        simpa [← fromBlocks_one] using h
      exact hs₂ (_root_.spectrum.mem_resolventSet_iff.mpr ⟨⟨_, Y.toBlocks₂₂, h22, h22'⟩, rfl⟩)

private theorem spectrum_fromBlocks_zero_subset {U : Set ℂ} {A₁ : Matrix m m ℂ} {A₂ : Matrix n n ℂ}
    (hA₁ : spectrum ℂ A₁ ⊆ U) (hA₂ : spectrum ℂ A₂ ⊆ U) :
    spectrum ℂ (toEuclideanCLM (n := m ⊕ n) (𝕜 := ℂ)
      (fromBlocks A₁ (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) A₂)) ⊆ U := by
  rw [spectrum_toEuclideanCLM, spectrum_fromBlocks_zero_eq]
  exact Set.union_subset hA₁ hA₂

end BlockResolvent

section PrimaryFunOffDiag

open scoped Matrix.Norms.Elementwise

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private theorem toEuclideanCLM_resolvent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (s : ℂ) :
    toEuclideanCLM (n := ι) (𝕜 := ℂ) (_root_.resolvent A s) =
      _root_.resolvent (toEuclideanCLM (n := ι) (𝕜 := ℂ) A) s := by
  by_cases hs : s ∈ _root_.resolventSet ℂ A
  · have hsU : IsUnit (algebraMap ℂ (Matrix ι ι ℂ) s - A) :=
      _root_.spectrum.mem_resolventSet_iff.mp hs
    have hmap : toEuclideanCLM (n := ι) (𝕜 := ℂ) (algebraMap ℂ (Matrix ι ι ℂ) s - A) =
        algebraMap ℂ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) s -
          toEuclideanCLM (n := ι) (𝕜 := ℂ) A := by
      rw [map_sub, AlgHomClass.commutes]
    have hsU' : IsUnit (algebraMap ℂ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) s -
        toEuclideanCLM (n := ι) (𝕜 := ℂ) A) := by
      rw [← hmap]
      exact hsU.map (toEuclideanCLM (n := ι) (𝕜 := ℂ)).toMonoidHom
    have hmul : (algebraMap ℂ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) s -
        toEuclideanCLM (n := ι) (𝕜 := ℂ) A) *
        toEuclideanCLM (n := ι) (𝕜 := ℂ) (_root_.resolvent A s) = 1 := by
      rw [← hmap, ← map_mul, _root_.resolvent, Ring.mul_inverse_cancel _ hsU, map_one]
    calc toEuclideanCLM (n := ι) (𝕜 := ℂ) (_root_.resolvent A s)
        = (Ring.inverse (algebraMap ℂ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) s -
              toEuclideanCLM (n := ι) (𝕜 := ℂ) A) *
            (algebraMap ℂ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) s -
              toEuclideanCLM (n := ι) (𝕜 := ℂ) A)) *
            toEuclideanCLM (n := ι) (𝕜 := ℂ) (_root_.resolvent A s) := by
          rw [Ring.inverse_mul_cancel _ hsU', one_mul]
      _ = Ring.inverse (algebraMap ℂ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) s -
            toEuclideanCLM (n := ι) (𝕜 := ℂ) A) * 1 := by
          rw [mul_assoc, hmul]
      _ = _root_.resolvent (toEuclideanCLM (n := ι) (𝕜 := ℂ) A) s := by
          rw [mul_one]; rfl
  · have hs_spec : s ∈ spectrum ℂ A := hs
    have hs_spec' : s ∈ spectrum ℂ (toEuclideanCLM (n := ι) (𝕜 := ℂ) A) := by
      simpa [spectrum_toEuclideanCLM] using hs_spec
    rw [_root_.spectrum.resolvent_zero_of_mem_spectrum hs_spec,
      _root_.spectrum.resolvent_zero_of_mem_spectrum hs_spec', map_zero]

private theorem analyticAt_resolvent_matrix {A : Matrix n n ℂ} {s : ℂ} (hs : s ∉ spectrum ℂ A) :
    AnalyticAt ℂ (fun w ↦ _root_.resolvent A w) s := by
  let T := toEuclideanCLM (n := n) (𝕜 := ℂ) A
  have hsT : s ∈ (T.toLinearMap.toPMap ⊤).resolventSet := by
    rw [T.mem_resolventSet_toPMap_top_iff, _root_.spectrum.mem_resolventSet_iff,
      ← _root_.spectrum.notMem_iff, spectrum_toEuclideanCLM]
    exact hs
  have han : AnalyticAt ℂ (T.toLinearMap.toPMap ⊤).resolvent s :=
    (T.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent s hsT
  let eSymmLM : (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ map_smul _ _ _ }
  let eSymmCLM := eSymmLM.toContinuousLinearMap
  have hcomp : AnalyticAt ℂ (fun w ↦ eSymmCLM ((T.toLinearMap.toPMap ⊤).resolvent w)) s :=
    AnalyticAt.comp (eSymmCLM.analyticAt _) han
  refine hcomp.congr (Filter.eventually_of_mem
    ((_root_.spectrum.isOpen_resolventSet T).mem_nhds
      ((T.mem_resolventSet_toPMap_top_iff s).mp hsT)) fun w hw ↦ ?_)
  dsimp only [eSymmCLM, LinearMap.coe_toContinuousLinearMap', eSymmLM, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [T.resolvent_toPMap_top hw, ← toEuclideanCLM_resolvent, StarAlgEquiv.symm_apply_apply]

private def matrixMulCLM (p q r : Type*) [Fintype p] [Fintype q] [Fintype r] :
    Matrix p q ℂ →L[ℂ] Matrix q r ℂ →L[ℂ] Matrix p r ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (· * ·) Matrix.add_mul Matrix.smul_mul Matrix.mul_add
      (fun c A B ↦ Matrix.mul_smul A c B))
    (Fintype.card q : ℝ) fun A B ↦ by
      rw [Matrix.norm_le_iff (by positivity)]
      intro i j
      simp only [LinearMap.mk₂_apply]
      rw [Matrix.mul_apply]
      calc ‖∑ k : q, A i k * B k j‖
          ≤ ∑ k : q, ‖A i k * B k j‖ := norm_sum_le _ _
        _ = ∑ k : q, ‖A i k‖ * ‖B k j‖ := by
            refine Finset.sum_congr rfl fun k _ ↦ norm_mul _ _
        _ ≤ ∑ _k : q, ‖A‖ * ‖B‖ :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul ((Matrix.norm_le_iff (norm_nonneg A)).mp le_rfl i k)
                ((Matrix.norm_le_iff (norm_nonneg B)).mp le_rfl k j)
                (norm_nonneg _) (norm_nonneg _)
        _ = (Fintype.card q : ℝ) * ‖A‖ * ‖B‖ := by
            simp [Finset.sum_const, Finset.card_univ, mul_assoc]

private theorem differentiableOn_offDiagIntegrand {U : Set ℂ} {f : ℂ → ℂ} {A₁ : Matrix m m ℂ}
    {A₂ : Matrix n n ℂ} (hf : DifferentiableOn ℂ f U) (B : Matrix m n ℂ) :
    DifferentiableOn ℂ (fun s ↦ f s • (_root_.resolvent A₁ s * B * _root_.resolvent A₂ s))
      (U \ (spectrum ℂ A₁ ∪ spectrum ℂ A₂)) := by
  intro s hs
  have hs₁ : s ∉ spectrum ℂ A₁ := fun h ↦ hs.2 (Or.inl h)
  have hs₂ : s ∉ spectrum ℂ A₂ := fun h ↦ hs.2 (Or.inr h)
  have hd₁ : DifferentiableAt ℂ (fun w ↦ _root_.resolvent A₁ w) s :=
    (analyticAt_resolvent_matrix hs₁).differentiableAt
  have hd₂ : DifferentiableAt ℂ (fun w ↦ _root_.resolvent A₂ w) s :=
    (analyticAt_resolvent_matrix hs₂).differentiableAt
  have hmul₁ : DifferentiableAt ℂ (fun w ↦ _root_.resolvent A₁ w * B) s :=
    ((matrixMulCLM m m n).differentiableAt.comp s hd₁).clm_apply (differentiableAt_const B)
  have hmul : DifferentiableAt ℂ (fun w ↦ _root_.resolvent A₁ w * B * _root_.resolvent A₂ w) s :=
    ((matrixMulCLM m n n).differentiableAt.comp s hmul₁).clm_apply hd₂
  exact ((hf s hs.1).mono Set.sdiff_subset).smul hmul.differentiableWithinAt

private theorem continuousOn_offDiagIntegrand {f : ℂ → ℂ} {A₁ : Matrix m m ℂ}
    {A₂ : Matrix n n ℂ} {C : Cycle} (hf : ContinuousOn f C.trace)
    (hC : ∀ z ∈ spectrum ℂ A₁ ∪ spectrum ℂ A₂, z ∉ C.trace) (B : Matrix m n ℂ) :
    ContinuousOn (fun s ↦ f s • (_root_.resolvent A₁ s * B * _root_.resolvent A₂ s)) C.trace := by
  have hc₁ : ContinuousOn (fun s ↦ _root_.resolvent A₁ s) C.trace := fun s hs ↦
    (analyticAt_resolvent_matrix fun h ↦ hC s (Or.inl h) hs).continuousAt.continuousWithinAt
  have hc₂ : ContinuousOn (fun s ↦ _root_.resolvent A₂ s) C.trace := fun s hs ↦
    (analyticAt_resolvent_matrix fun h ↦ hC s (Or.inr h) hs).continuousAt.continuousWithinAt
  have hm₁ : ContinuousOn (fun s ↦ _root_.resolvent A₁ s * B) C.trace :=
    ((matrixMulCLM m m n).continuous.comp_continuousOn hc₁).clm_apply continuousOn_const
  exact hf.smul (((matrixMulCLM m n n).continuous.comp_continuousOn hm₁).clm_apply hc₂)

/-- The **off-diagonal Sylvester-type Cauchy integral operator**
`(2πi)⁻¹ ∮_C f(s) (s I - A₁)⁻¹ B (s I - A₂)⁻¹ ds` over a spectral cycle `C` isolating
`spectrum ℂ A₁ ∪ spectrum ℂ A₂` inside `U` (and `0` outside the valid domain). -/
def primaryFunOffDiag (U : Set ℂ) (f : ℂ → ℂ) (A₁ : Matrix m m ℂ) (A₂ : Matrix n n ℂ)
    (B : Matrix m n ℂ) : Matrix m n ℂ :=
  @dite _ (IsOpen U ∧ spectrum ℂ A₁ ⊆ U ∧ spectrum ℂ A₂ ⊆ U) (Classical.propDecidable _)
    (fun h ↦
      have hspec : spectrum ℂ (toEuclideanCLM (n := m ⊕ n) (𝕜 := ℂ)
          (fromBlocks A₁ (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) A₂)) ⊆ U := by
        rw [spectrum_toEuclideanCLM]
        intro s hs
        by_contra hsU
        have hU₁ : IsUnit (algebraMap ℂ (Matrix m m ℂ) s - A₁) :=
          _root_.spectrum.mem_resolventSet_iff.mp
            (_root_.spectrum.notMem_iff.mp fun h₁ ↦ hsU (h.2.1 h₁))
        have hU₂ : IsUnit (algebraMap ℂ (Matrix n n ℂ) s - A₂) :=
          _root_.spectrum.mem_resolventSet_iff.mp
            (_root_.spectrum.notMem_iff.mp fun h₂ ↦ hsU (h.2.2 h₂))
        have hsub : algebraMap ℂ (Matrix (m ⊕ n) (m ⊕ n) ℂ) s -
              fromBlocks A₁ (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) A₂ =
            fromBlocks (algebraMap ℂ (Matrix m m ℂ) s - A₁) 0 0
              (algebraMap ℂ (Matrix n n ℂ) s - A₂) := by
          ext i j
          rcases i with i | i <;> rcases j with j | j <;>
            simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
        have hmulR : (algebraMap ℂ (Matrix (m ⊕ n) (m ⊕ n) ℂ) s -
              fromBlocks A₁ (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) A₂) *
            fromBlocks (Ring.inverse (algebraMap ℂ (Matrix m m ℂ) s - A₁)) 0 0
              (Ring.inverse (algebraMap ℂ (Matrix n n ℂ) s - A₂)) = 1 := by
          rw [hsub, fromBlocks_multiply, Ring.mul_inverse_cancel _ hU₁,
            Ring.mul_inverse_cancel _ hU₂]
          simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_one]
        have hmulL : fromBlocks (Ring.inverse (algebraMap ℂ (Matrix m m ℂ) s - A₁)) 0 0
              (Ring.inverse (algebraMap ℂ (Matrix n n ℂ) s - A₂)) *
            (algebraMap ℂ (Matrix (m ⊕ n) (m ⊕ n) ℂ) s -
              fromBlocks A₁ (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) A₂) = 1 := by
          rw [hsub, fromBlocks_multiply, Ring.inverse_mul_cancel _ hU₁,
            Ring.inverse_mul_cancel _ hU₂]
          simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_one]
        exact hs (_root_.spectrum.mem_resolventSet_iff.mpr ⟨⟨_, _, hmulR, hmulL⟩, rfl⟩)
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • Cycle.integral
        (fun s ↦ f s • (_root_.resolvent A₁ s * B * _root_.resolvent A₂ s))
        (ContinuousLinearMap.exists_isSpectralCycle_spectrum
          (T := toEuclideanCLM (n := m ⊕ n) (𝕜 := ℂ)
            (fromBlocks A₁ (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) A₂)) h.1 hspec).choose)
    (fun _ ↦ 0)

/-- **Cycle independence of `PaperLib.Matrix.primaryFunOffDiag`:** for any cycle `C` in `U`
avoiding `spectrum ℂ A₁ ∪ spectrum ℂ A₂` that is null-homologous in `U` and has winding number `1`
on `spectrum ℂ A₁ ∪ spectrum ℂ A₂`,
`primaryFunOffDiag U f A₁ A₂ B = (2πi)⁻¹ ∮_C f(s) (s I - A₁)⁻¹ B (s I - A₂)⁻¹ ds`. -/
theorem primaryFunOffDiag_eq_integral {U : Set ℂ} {f : ℂ → ℂ} {A₁ : Matrix m m ℂ}
    {A₂ : Matrix n n ℂ} {C : Cycle} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hC : C.IsIn (U \ (spectrum ℂ A₁ ∪ spectrum ℂ A₂))) (hnull : C.IsNullHomologous U)
    (hw : ∀ z ∈ spectrum ℂ A₁ ∪ spectrum ℂ A₂, Cycle.windingNumber z C = 1)
    (B : Matrix m n ℂ) :
    primaryFunOffDiag U f A₁ A₂ B = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      Cycle.integral (fun s ↦ f s • (_root_.resolvent A₁ s * B * _root_.resolvent A₂ s)) C := by
  have hspecU : spectrum ℂ A₁ ∪ spectrum ℂ A₂ ⊆ U := fun z hz ↦ by
    by_contra hzU
    exact one_ne_zero (hw z hz ▸ Cycle.isNullHomologous_iff.mp hnull z hzU)
  have hA₁U : spectrum ℂ A₁ ⊆ U := Set.subset_union_left.trans hspecU
  have hA₂U : spectrum ℂ A₂ ⊆ U := Set.subset_union_right.trans hspecU
  rw [primaryFunOffDiag, dite_eq_left ⟨hU, hA₁U, hA₂U⟩]
  dsimp only
  set T₀ := toEuclideanCLM (n := m ⊕ n) (𝕜 := ℂ)
    (fromBlocks A₁ (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) A₂)
  set C₀ := (ContinuousLinearMap.exists_isSpectralCycle_spectrum
    (T := T₀) hU (spectrum_fromBlocks_zero_subset hA₁U hA₂U)).choose
  obtain ⟨hC₀, hC₀U, hnull₀⟩ := (ContinuousLinearMap.exists_isSpectralCycle_spectrum
    (T := T₀) hU (spectrum_fromBlocks_zero_subset hA₁U hA₂U)).choose_spec
  have hspecT₀ : spectrum ℂ T₀ = spectrum ℂ A₁ ∪ spectrum ℂ A₂ := by
    rw [spectrum_toEuclideanCLM, spectrum_fromBlocks_zero_eq]
  have hKclosed : IsClosed (spectrum ℂ A₁ ∪ spectrum ℂ A₂) := by
    rw [← spectrum_toEuclideanCLM (n := m) (𝕜 := ℂ) A₁,
      ← spectrum_toEuclideanCLM (n := n) (𝕜 := ℂ) A₂]
    exact (_root_.spectrum.isClosed _).union (_root_.spectrum.isClosed _)
  have hC₀K : C₀.IsIn (U \ (spectrum ℂ A₁ ∪ spectrum ℂ A₂)) :=
    Cycle.isIn_iff.mpr fun s hs ↦ ⟨Cycle.isIn_iff.mp hC₀U hs, fun hz ↦
      _root_.spectrum.mem_iff.mp (hspecT₀.symm ▸ hz)
        ((T₀.mem_resolventSet_toPMap_top_iff s).mp (Cycle.isIn_iff.mp hC₀.isIn_resolventSet hs))⟩
  congr 1
  refine Cycle.integral_eq_of_windingNumber_eq hU hKclosed
    (differentiableOn_offDiagIntegrand hf B) hC₀K hC hnull₀ hnull fun z hz ↦ ?_
  rw [hC₀.windingNumber_eq_one z (hspecT₀.symm ▸ hz), hw z hz]

/-- Linearity of `PaperLib.Matrix.primaryFunOffDiag` at `B = 0`. -/
@[simp, grind =]
theorem primaryFunOffDiag_zero (U : Set ℂ) (f : ℂ → ℂ) (A₁ : Matrix m m ℂ) (A₂ : Matrix n n ℂ) :
    primaryFunOffDiag U f A₁ A₂ 0 = 0 := by
  rw [primaryFunOffDiag]
  split_ifs with h
  · dsimp only
    have hint : Cycle.integral
        (fun s ↦ f s • (_root_.resolvent A₁ s * (0 : Matrix m n ℂ) * _root_.resolvent A₂ s))
        (ContinuousLinearMap.exists_isSpectralCycle_spectrum
          (T := toEuclideanCLM (n := m ⊕ n) (𝕜 := ℂ)
            (fromBlocks A₁ (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) A₂)) h.1
          (spectrum_fromBlocks_zero_subset h.2.1 h.2.2)).choose = 0 := by
      rw [Cycle.integral_eq_sum_support]
      simp
    rw [hint, smul_zero]
  · rfl

/-- Additivity of `PaperLib.Matrix.primaryFunOffDiag` in the off-diagonal block `B`. -/
theorem primaryFunOffDiag_add {U : Set ℂ} {f : ℂ → ℂ} {A₁ : Matrix m m ℂ} {A₂ : Matrix n n ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hA₁ : spectrum ℂ A₁ ⊆ U)
    (hA₂ : spectrum ℂ A₂ ⊆ U) (B₁ B₂ : Matrix m n ℂ) :
    primaryFunOffDiag U f A₁ A₂ (B₁ + B₂) =
      primaryFunOffDiag U f A₁ A₂ B₁ + primaryFunOffDiag U f A₁ A₂ B₂ := by
  rw [primaryFunOffDiag, dite_eq_left ⟨hU, hA₁, hA₂⟩,
    primaryFunOffDiag, dite_eq_left ⟨hU, hA₁, hA₂⟩,
    primaryFunOffDiag, dite_eq_left ⟨hU, hA₁, hA₂⟩, ← smul_add]
  dsimp only
  congr 1
  set T₀ := toEuclideanCLM (n := m ⊕ n) (𝕜 := ℂ)
    (fromBlocks A₁ (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) A₂)
  set C₀ := (ContinuousLinearMap.exists_isSpectralCycle_spectrum
    (T := T₀) hU (spectrum_fromBlocks_zero_subset hA₁ hA₂)).choose
  obtain ⟨hC₀, hC₀U, _⟩ := (ContinuousLinearMap.exists_isSpectralCycle_spectrum
    (T := T₀) hU (spectrum_fromBlocks_zero_subset hA₁ hA₂)).choose_spec
  have hspecT₀ : spectrum ℂ T₀ = spectrum ℂ A₁ ∪ spectrum ℂ A₂ := by
    rw [spectrum_toEuclideanCLM, spectrum_fromBlocks_zero_eq]
  have havoid : ∀ z ∈ spectrum ℂ A₁ ∪ spectrum ℂ A₂, z ∉ C₀.trace := fun z hz htr ↦
    _root_.spectrum.mem_iff.mp (hspecT₀.symm ▸ hz)
      ((T₀.mem_resolventSet_toPMap_top_iff z).mp (Cycle.isIn_iff.mp hC₀.isIn_resolventSet htr))
  have hfC : ContinuousOn f C₀.trace := hf.continuousOn.mono (Cycle.isIn_iff.mp hC₀U)
  have hcongr : Cycle.integral
        (fun s ↦ f s • (_root_.resolvent A₁ s * (B₁ + B₂) * _root_.resolvent A₂ s)) C₀ =
      Cycle.integral
        (fun s ↦ f s • (_root_.resolvent A₁ s * B₁ * _root_.resolvent A₂ s) +
          f s • (_root_.resolvent A₁ s * B₂ * _root_.resolvent A₂ s)) C₀ :=
    Cycle.integral_congr fun s _ ↦ by
      rw [Matrix.mul_add, Matrix.add_mul, smul_add]
  rw [hcongr, Cycle.integral_add (continuousOn_offDiagIntegrand hfC havoid B₁)
    (continuousOn_offDiagIntegrand hfC havoid B₂)]

/-- Scalar homogeneity of `PaperLib.Matrix.primaryFunOffDiag` in the off-diagonal block `B`. -/
@[simp, grind =]
theorem primaryFunOffDiag_smul (U : Set ℂ) (f : ℂ → ℂ) (A₁ : Matrix m m ℂ) (A₂ : Matrix n n ℂ)
    (c : ℂ) (B : Matrix m n ℂ) :
    primaryFunOffDiag U f A₁ A₂ (c • B) = c • primaryFunOffDiag U f A₁ A₂ B := by
  rw [primaryFunOffDiag, primaryFunOffDiag]
  split_ifs with h
  · dsimp only
    have hcongr : Cycle.integral
          (fun s ↦ f s • (_root_.resolvent A₁ s * (c • B) * _root_.resolvent A₂ s))
          (ContinuousLinearMap.exists_isSpectralCycle_spectrum
            (T := toEuclideanCLM (n := m ⊕ n) (𝕜 := ℂ)
              (fromBlocks A₁ (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) A₂)) h.1
            (spectrum_fromBlocks_zero_subset h.2.1 h.2.2)).choose =
        Cycle.integral
          (fun s ↦ c • (f s • (_root_.resolvent A₁ s * B * _root_.resolvent A₂ s)))
          (ContinuousLinearMap.exists_isSpectralCycle_spectrum
            (T := toEuclideanCLM (n := m ⊕ n) (𝕜 := ℂ)
              (fromBlocks A₁ (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) A₂)) h.1
            (spectrum_fromBlocks_zero_subset h.2.1 h.2.2)).choose :=
      Cycle.integral_congr fun s _ ↦ by
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]
    rw [hcongr, Cycle.integral_smul, smul_comm]
  · rw [smul_zero]

end PrimaryFunOffDiag

/-! ## Block upper triangular primary matrix function formula -/

section BlockTriangularFormula

open scoped Matrix.Norms.Elementwise

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private theorem entry_eq_inner_toEuclideanCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (i j : ι) :
    M i j = ⟪WithLp.toLp 2 (Pi.single i (1 : ℂ)),
      toEuclideanCLM (n := ι) (𝕜 := ℂ) M (WithLp.toLp 2 (Pi.single j (1 : ℂ)))⟫_ℂ := by
  rw [toEuclideanCLM_toLp, PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro b _ hbi
    simp [Pi.single_eq_of_ne hbi]
  · simp

private theorem isSpectralCycle_of_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {K : Set ℂ} {C : Cycle} (hAK : spectrum ℂ A ⊆ K)
    (hC_avoid : ∀ z ∈ K, z ∉ C.trace) (hw : ∀ z ∈ K, Cycle.windingNumber z C = 1) :
    ((toEuclideanCLM (n := ι) (𝕜 := ℂ) A).toLinearMap.toPMap ⊤).IsSpectralCycle
      (spectrum ℂ (toEuclideanCLM (n := ι) (𝕜 := ℂ) A)) C where
  isIn_resolventSet := Cycle.isIn_iff.mpr fun s hs ↦ by
    rw [(toEuclideanCLM (n := ι) (𝕜 := ℂ) A).mem_resolventSet_toPMap_top_iff,
      _root_.spectrum.mem_resolventSet_iff, ← _root_.spectrum.notMem_iff, spectrum_toEuclideanCLM]
    exact fun hsA ↦ hC_avoid s (hAK hsA) hs
  subset_spectrum := by rw [(toEuclideanCLM (n := ι) (𝕜 := ℂ) A).spectrum_toPMap_top]
  isCompact := _root_.spectrum.isCompact _
  isClosed_sdiff := by
    rw [(toEuclideanCLM (n := ι) (𝕜 := ℂ) A).spectrum_toPMap_top, Set.sdiff_self]
    exact isClosed_empty
  windingNumber_eq_one z hz := by
    rw [spectrum_toEuclideanCLM] at hz
    exact hw z (hAK hz)
  windingNumber_eq_zero s hs := by
    rw [(toEuclideanCLM (n := ι) (𝕜 := ℂ) A).spectrum_toPMap_top, Set.sdiff_self] at hs
    exact hs.elim

private theorem continuousOn_resolvent_clm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {C : Cycle} (hC : ∀ z ∈ spectrum ℂ A, z ∉ C.trace) :
    ContinuousOn (fun s ↦ _root_.resolvent (toEuclideanCLM (n := ι) (𝕜 := ℂ) A) s) C.trace := by
  let T := toEuclideanCLM (n := ι) (𝕜 := ℂ) A
  have hmem : ∀ w ∈ C.trace, w ∈ _root_.resolventSet ℂ T := fun w hw ↦ by
    rw [_root_.spectrum.mem_resolventSet_iff, ← _root_.spectrum.notMem_iff,
      spectrum_toEuclideanCLM]
    exact fun hwA ↦ hC w hwA hw
  intro s hs
  exact ((T.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono
    (fun w hw ↦ (T.mem_resolventSet_toPMap_top_iff w).mpr (hmem w hw)) s hs).congr
    (fun w hw ↦ (T.resolvent_toPMap_top (hmem w hw)).symm)
    (T.resolvent_toPMap_top (hmem s hs)).symm

private theorem eq_of_toEuclideanCLM_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ}
    (h : toEuclideanCLM (n := ι) (𝕜 := ℂ) A = toEuclideanCLM (n := ι) (𝕜 := ℂ) B) : A = B :=
  (toEuclideanCLM (n := ι) (𝕜 := ℂ)).injective h

private theorem primaryFun_entry_eq_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Set ℂ} {f : ℂ → ℂ} {A : Matrix ι ι ℂ} {C : Cycle} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U)
    (hC : ((toEuclideanCLM (n := ι) (𝕜 := ℂ) A).toLinearMap.toPMap ⊤).IsSpectralCycle
      (spectrum ℂ (toEuclideanCLM (n := ι) (𝕜 := ℂ) A)) C)
    (hCU : C.IsIn U) (hnull : C.IsNullHomologous U) (i j : ι) :
    primaryFun U f A i j = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      Cycle.integral (fun s ↦ f s * _root_.resolvent A s i j) C := by
  let entryOp : (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) →L[ℂ] ℂ :=
    (innerSL ℂ (WithLp.toLp 2 (Pi.single i (1 : ℂ)))).comp
      (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ ι) (WithLp.toLp 2 (Pi.single j (1 : ℂ))))
  have hentryOp : ∀ M : Matrix ι ι ℂ,
      entryOp (toEuclideanCLM (n := ι) (𝕜 := ℂ) M) = M i j := fun M ↦ by
    change ⟪WithLp.toLp 2 (Pi.single i (1 : ℂ)),
      toEuclideanCLM (n := ι) (𝕜 := ℂ) M (WithLp.toLp 2 (Pi.single j (1 : ℂ)))⟫_ℂ = M i j
    exact (entry_eq_inner_toEuclideanCLM M i j).symm
  have havoid : ∀ z ∈ spectrum ℂ A, z ∉ C.trace := fun z hz htr ↦
    _root_.spectrum.mem_iff.mp (by simpa [spectrum_toEuclideanCLM] using hz)
      ((toEuclideanCLM (n := ι) (𝕜 := ℂ) A).mem_resolventSet_toPMap_top_iff z |>.mp
        (Cycle.isIn_iff.mp hC.isIn_resolventSet htr))
  have hfC : ContinuousOn f C.trace := hf.continuousOn.mono (Cycle.isIn_iff.mp hCU)
  have hres_eq : ∀ s ∈ C.trace,
      ((toEuclideanCLM (n := ι) (𝕜 := ℂ) A).toLinearMap.toPMap ⊤).resolvent s =
        _root_.resolvent (toEuclideanCLM (n := ι) (𝕜 := ℂ) A) s := fun s hs ↦
    (toEuclideanCLM (n := ι) (𝕜 := ℂ) A).resolvent_toPMap_top
      (((toEuclideanCLM (n := ι) (𝕜 := ℂ) A).mem_resolventSet_toPMap_top_iff s).mp
        (Cycle.isIn_iff.mp hC.isIn_resolventSet hs))
  have hint_cont : ContinuousOn
      (fun s ↦ f s • ((toEuclideanCLM (n := ι) (𝕜 := ℂ) A).toLinearMap.toPMap ⊤).resolvent s)
      C.trace :=
    (hfC.smul (continuousOn_resolvent_clm havoid)).congr fun s hs ↦ by
      rw [hres_eq s hs]
      rfl
  have hcomm := Cycle.integral_comp_comm
    (f := fun s ↦ f s • ((toEuclideanCLM (n := ι) (𝕜 := ℂ) A).toLinearMap.toPMap ⊤).resolvent s)
    (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hint_cont hγ) entryOp
  rw [← hentryOp (primaryFun U f A), toEuclideanCLM_primaryFun,
    ContinuousLinearMap.holoCalc_eq_rieszIntegral hU hf hC hCU hnull,
    LinearPMap.rieszIntegral_def, map_smul, ← hcomm, smul_eq_mul]
  congr 1
  refine Cycle.integral_congr fun s hs ↦ ?_
  rw [hres_eq s hs, ← toEuclideanCLM_resolvent, ← map_smul, hentryOp,
    Matrix.smul_apply, smul_eq_mul]

private theorem exists_spectralCycle_pair {U : Set ℂ} {A₁ : Matrix m m ℂ} {A₂ : Matrix n n ℂ}
    (hU : IsOpen U) (hA₁ : spectrum ℂ A₁ ⊆ U) (hA₂ : spectrum ℂ A₂ ⊆ U) :
    ∃ C : Cycle, C.IsIn U ∧ C.IsNullHomologous U ∧
      (∀ z ∈ spectrum ℂ A₁ ∪ spectrum ℂ A₂, z ∉ C.trace) ∧
      (∀ z ∈ spectrum ℂ A₁ ∪ spectrum ℂ A₂, Cycle.windingNumber z C = 1) := by
  let T₀ := toEuclideanCLM (n := m ⊕ n) (𝕜 := ℂ)
    (fromBlocks A₁ (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) A₂)
  obtain ⟨C, hC₀, hCU, hnull⟩ :=
    ContinuousLinearMap.exists_isSpectralCycle_spectrum (T := T₀) hU
      (spectrum_fromBlocks_zero_subset hA₁ hA₂)
  have hspecT₀ : spectrum ℂ T₀ = spectrum ℂ A₁ ∪ spectrum ℂ A₂ := by
    rw [spectrum_toEuclideanCLM, spectrum_fromBlocks_zero_eq]
  refine ⟨C, hCU, hnull, ?_, ?_⟩
  · intro z hz htr
    have hzT : z ∈ spectrum ℂ T₀ := hspecT₀.symm ▸ hz
    exact _root_.spectrum.mem_iff.mp hzT
      ((T₀.mem_resolventSet_toPMap_top_iff z).mp (Cycle.isIn_iff.mp hC₀.isIn_resolventSet htr))
  · intro z hz
    exact hC₀.windingNumber_eq_one z (hspecT₀.symm ▸ hz)

private theorem resolvent_fromBlocks_zero_eq (A₁ : Matrix m m ℂ) (A₂ : Matrix n n ℂ)
    (B : Matrix m n ℂ) {s : ℂ} (hs₁ : s ∉ spectrum ℂ A₁) (hs₂ : s ∉ spectrum ℂ A₂) :
    _root_.resolvent (fromBlocks A₁ B 0 A₂) s =
      fromBlocks (_root_.resolvent A₁ s) (_root_.resolvent A₁ s * B * _root_.resolvent A₂ s)
        0 (_root_.resolvent A₂ s) :=
  (resolvent_fromBlocks_zero A₁ A₂ B hs₁ hs₂).2

/-- **Block upper triangular primary matrix function theorem** (Higham 2008, Theorem 1.13;
Kenney and Laub 1998): for `U` open, `DifferentiableOn ℂ f U`, `spectrum ℂ A₁ ⊆ U`, and
`spectrum ℂ A₂ ⊆ U`,
`primaryFun U f (fromBlocks A₁ B 0 A₂) =`
`fromBlocks (primaryFun U f A₁) (primaryFunOffDiag U f A₁ A₂ B) 0 (primaryFun U f A₂)`. -/
theorem primaryFun_fromBlocks_zero {U : Set ℂ} {f : ℂ → ℂ} {A₁ : Matrix m m ℂ}
    {A₂ : Matrix n n ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hA₁ : spectrum ℂ A₁ ⊆ U) (hA₂ : spectrum ℂ A₂ ⊆ U) (B : Matrix m n ℂ) :
    primaryFun U f (fromBlocks A₁ B 0 A₂) =
      fromBlocks (primaryFun U f A₁) (primaryFunOffDiag U f A₁ A₂ B) 0 (primaryFun U f A₂) := by
  obtain ⟨C, hCU, hnull, havoid, hw⟩ := exists_spectralCycle_pair hU hA₁ hA₂
  have hCK : C.IsIn (U \ (spectrum ℂ A₁ ∪ spectrum ℂ A₂)) := Cycle.isIn_iff.mpr fun s hs ↦
    ⟨Cycle.isIn_iff.mp hCU hs, fun hz ↦ havoid s hz hs⟩
  have hspec_block : spectrum ℂ (fromBlocks A₁ B 0 A₂) ⊆ spectrum ℂ A₁ ∪ spectrum ℂ A₂ := by
    intro s hs
    by_contra hsK
    exact (resolvent_fromBlocks_zero A₁ A₂ B
      (fun h ↦ hsK (Or.inl h)) (fun h ↦ hsK (Or.inr h))).1 hs
  have hC_block := isSpectralCycle_of_subset hspec_block havoid hw
  have hC₁ := isSpectralCycle_of_subset (Set.subset_union_left (t := spectrum ℂ A₂)) havoid hw
  have hC₂ := isSpectralCycle_of_subset (Set.subset_union_right (s := spectrum ℂ A₁)) havoid hw
  ext i j
  rw [primaryFun_entry_eq_integral hU hf hC_block hCU hnull i j]
  rcases i with i | i <;> rcases j with j | j
  · simp only [fromBlocks_apply₁₁]
    rw [primaryFun_entry_eq_integral hU hf hC₁ hCU hnull i j]
    congr 1
    refine Cycle.integral_congr fun s hs ↦ ?_
    rw [resolvent_fromBlocks_zero_eq A₁ A₂ B (fun h ↦ havoid s (Or.inl h) hs)
      (fun h ↦ havoid s (Or.inr h) hs), fromBlocks_apply₁₁]
  · simp only [fromBlocks_apply₁₂]
    rw [primaryFunOffDiag_eq_integral hU hf hCK hnull hw B]
    let coordLM : Matrix m n ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let coordCLM := coordLM.toContinuousLinearMap
    have hcoord : ∀ M : Matrix m n ℂ, coordCLM M = M i j := fun _ ↦ rfl
    have hfC : ContinuousOn f C.trace := hf.continuousOn.mono (Cycle.isIn_iff.mp hCU)
    have hint_cont := continuousOn_offDiagIntegrand hfC havoid B
    have hcomm := Cycle.integral_comp_comm
      (f := fun s ↦ f s • (_root_.resolvent A₁ s * B * _root_.resolvent A₂ s))
      (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hint_cont hγ) coordCLM
    have heq_int :
        coordCLM (Cycle.integral
          (fun s ↦ f s • (_root_.resolvent A₁ s * B * _root_.resolvent A₂ s)) C) =
        Cycle.integral
          (fun s ↦ coordCLM (f s • (_root_.resolvent A₁ s * B * _root_.resolvent A₂ s))) C :=
      hcomm.symm
    rw [← hcoord ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • Cycle.integral
      (fun s ↦ f s • (_root_.resolvent A₁ s * B * _root_.resolvent A₂ s)) C),
      map_smul, heq_int, smul_eq_mul]
    congr 1
    refine Cycle.integral_congr fun s hs ↦ ?_
    rw [resolvent_fromBlocks_zero_eq A₁ A₂ B (fun h ↦ havoid s (Or.inl h) hs)
      (fun h ↦ havoid s (Or.inr h) hs), hcoord, fromBlocks_apply₁₂, Matrix.smul_apply,
      smul_eq_mul]
  · simp only [fromBlocks_apply₂₁, Matrix.zero_apply]
    have hzero : Cycle.integral
        (fun s ↦ f s * _root_.resolvent (fromBlocks A₁ B 0 A₂) s (Sum.inr i) (Sum.inl j)) C =
        0 := by
      have hcongr : Cycle.integral
            (fun s ↦ f s * _root_.resolvent (fromBlocks A₁ B 0 A₂) s (Sum.inr i) (Sum.inl j)) C =
          Cycle.integral (fun _ ↦ (0 : ℂ)) C := by
        refine Cycle.integral_congr fun s hs ↦ ?_
        rw [resolvent_fromBlocks_zero_eq A₁ A₂ B (fun h ↦ havoid s (Or.inl h) hs)
          (fun h ↦ havoid s (Or.inr h) hs), fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero]
      rw [hcongr, Cycle.integral_eq_sum_support]
      simp
    rw [hzero, mul_zero]
  · simp only [fromBlocks_apply₂₂]
    rw [primaryFun_entry_eq_integral hU hf hC₂ hCU hnull i j]
    congr 1
    refine Cycle.integral_congr fun s hs ↦ ?_
    rw [resolvent_fromBlocks_zero_eq A₁ A₂ B (fun h ↦ havoid s (Or.inl h) hs)
      (fun h ↦ havoid s (Or.inr h) hs), fromBlocks_apply₂₂]

/-! ## Equal-diagonal specialization -/

/-- **Equal-diagonal identification** (Najfeld and Havel 1995; Higham 2008, Theorem 3.6):
when `A₁ = A₂ = A`, `primaryFunOffDiag U f A A E` coincides with the directional Fréchet
derivative `primaryFunDeriv U f A E`. -/
theorem primaryFunOffDiag_self {U : Set ℂ} {f : ℂ → ℂ} {A : Matrix n n ℂ}
    (hU : IsOpen U) (hA : spectrum ℂ A ⊆ U) (hf : DifferentiableOn ℂ f U)
    (E : Matrix n n ℂ) :
    primaryFunOffDiag U f A A E = primaryFunDeriv U f A E := by
  have hA_clm : spectrum ℂ (toEuclideanCLM (n := n) (𝕜 := ℂ) A) ⊆ U := by
    simpa [spectrum_toEuclideanCLM] using hA
  obtain ⟨C, hC, hCU, hnull⟩ :=
    ContinuousLinearMap.exists_isSpectralCycle_spectrum hU hA_clm
  have havoid : ∀ z ∈ spectrum ℂ A ∪ spectrum ℂ A, z ∉ C.trace := fun z hz htr ↦ by
    have hzA : z ∈ spectrum ℂ A := by simpa using hz
    exact _root_.spectrum.mem_iff.mp (by simpa [spectrum_toEuclideanCLM] using hzA)
      ((toEuclideanCLM (n := n) (𝕜 := ℂ) A).mem_resolventSet_toPMap_top_iff z |>.mp
        (Cycle.isIn_iff.mp hC.isIn_resolventSet htr))
  have hCK : C.IsIn (U \ (spectrum ℂ A ∪ spectrum ℂ A)) :=
    Cycle.isIn_iff.mpr fun s hs ↦ ⟨Cycle.isIn_iff.mp hCU hs, fun hz ↦ havoid s hz hs⟩
  have hw : ∀ z ∈ spectrum ℂ A ∪ spectrum ℂ A, Cycle.windingNumber z C = 1 := fun z hz ↦ by
    have hzA : z ∈ spectrum ℂ A := by simpa using hz
    exact hC.windingNumber_eq_one z (by simpa [spectrum_toEuclideanCLM] using hzA)
  rw [primaryFunOffDiag_eq_integral hU hf hCK hnull hw E]
  refine eq_of_toEuclideanCLM_eq ?_
  let eLM : Matrix n n ℂ →ₗ[ℂ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    { toFun := toEuclideanCLM (n := n) (𝕜 := ℂ)
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ map_smul _ _ _ }
  let eCLM := eLM.toContinuousLinearMap
  have heCLM : ∀ M : Matrix n n ℂ, eCLM M = toEuclideanCLM (n := n) (𝕜 := ℂ) M := fun _ ↦ rfl
  have hfC : ContinuousOn f C.trace := hf.continuousOn.mono (Cycle.isIn_iff.mp hCU)
  have hint_cont := continuousOn_offDiagIntegrand hfC havoid E
  have hcomm := Cycle.integral_comp_comm
    (f := fun s ↦ f s • (_root_.resolvent A s * E * _root_.resolvent A s))
    (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hint_cont hγ) eCLM
  have heq_int :
      eCLM (Cycle.integral (fun s ↦ f s • (_root_.resolvent A s * E * _root_.resolvent A s)) C) =
        Cycle.integral (fun s ↦ eCLM (f s • (_root_.resolvent A s * E * _root_.resolvent A s)))
          C := hcomm.symm
  rw [toEuclideanCLM_primaryFunDeriv,
    ContinuousLinearMap.holoCalcDeriv_eq_integral hU hf hC hCU hnull, map_smul, ← heCLM,
    heq_int]
  congr 1
  refine Cycle.integral_congr fun s _ ↦ ?_
  rw [heCLM, map_smul, map_mul, map_mul, toEuclideanCLM_resolvent]

/-- **Equal-diagonal block upper triangular formula** (Najfeld and Havel 1995; Higham 2008,
Theorem 3.6):
`primaryFun U f (fromBlocks A E 0 A) =`
`fromBlocks (primaryFun U f A) (primaryFunDeriv U f A E) 0 (primaryFun U f A)`. -/
theorem primaryFun_fromBlocks_self {U : Set ℂ} {f : ℂ → ℂ} {A : Matrix n n ℂ}
    (hU : IsOpen U) (hA : spectrum ℂ A ⊆ U) (hf : DifferentiableOn ℂ f U)
    (E : Matrix n n ℂ) :
    primaryFun U f (fromBlocks A E 0 A) =
      fromBlocks (primaryFun U f A) (primaryFunDeriv U f A E) 0 (primaryFun U f A) := by
  rw [primaryFun_fromBlocks_zero hU hf hA hA E, primaryFunOffDiag_self hU hA hf E]

end BlockTriangularFormula

/-! ## Conjugate scalar function and trace-inner-product adjoint identity -/

section AdjointTrace

/-- The **conjugate scalar function** `(conjScalarFun f)(z) = star (f (star z))`. -/
def conjScalarFun (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  star (f (star z))

/-- Evaluation lemma for `PaperLib.Matrix.conjScalarFun`. -/
@[grind =]
theorem conjScalarFun_apply (f : ℂ → ℂ) (z : ℂ) :
    conjScalarFun f z = star (f (star z)) := by
  rw [conjScalarFun]

/-- If `f` is holomorphic on `U`, then `conjScalarFun f` is holomorphic on `star '' U`. -/
theorem differentiableOn_conjScalarFun {U : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (conjScalarFun f) (star '' U) := by
  rintro z₀ ⟨w₀, hw₀U, rfl⟩
  have hfw₀ : HasDerivWithinAt f (derivWithin f U w₀) U w₀ :=
    (hf w₀ hw₀U).hasDerivWithinAt
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hfw₀
  have hstar_tendsto :
      Tendsto (fun z : ℂ ↦ star z) (𝓝[star '' U] (star w₀)) (𝓝[U] w₀) := by
    have hcont : Tendsto (fun z : ℂ ↦ star z) (𝓝 (star w₀)) (𝓝 w₀) := by
      simpa only [star_star] using continuous_star.tendsto (star w₀)
    refine tendsto_nhdsWithin_iff.mpr ⟨hcont.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    rcases hz with ⟨w, hw, rfl⟩
    simpa only [star_star] using hw
  have hd : HasDerivWithinAt (conjScalarFun f) (star (derivWithin f U w₀))
      (star '' U) (star w₀) := by
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [hstar_tendsto.eventually (@hfw₀ c hc)] with z hz
    have hdiff : star z - w₀ = star (z - star w₀) := by simp
    have hlin : (z - star w₀) • star (derivWithin f U w₀) =
        star ((star z - w₀) • derivWithin f U w₀) := by
      simp [smul_eq_mul, mul_comm]
    have hsub : conjScalarFun f z - conjScalarFun f (star w₀) -
        (z - star w₀) • star (derivWithin f U w₀) =
        star (f (star z) - f w₀ - (star z - w₀) • derivWithin f U w₀) := by
      simp only [conjScalarFun_apply, star_star, hlin, ← star_sub]
    rw [hsub, norm_star]
    refine hz.trans_eq ?_
    rw [hdiff, norm_star]
  exact hd.differentiableWithinAt

/-- The complex exponential satisfies `conjScalarFun Complex.exp = Complex.exp`. -/
theorem conjScalarFun_exp : conjScalarFun Complex.exp = Complex.exp := by
  ext z
  simp [conjScalarFun_apply, Complex.exp_conj]

private theorem deriv_star_curve (γ : ℝ → ℂ) (t : ℝ) :
    deriv (fun u ↦ star (γ u)) t = star (deriv γ t) := by
  change deriv (Complex.conjCLE ∘ γ) t = Complex.conjCLE (deriv γ t)
  by_cases hd : DifferentiableAt ℝ γ t
  · exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv
  · rw [deriv_zero_of_not_differentiableAt hd, map_zero]
    refine deriv_zero_of_not_differentiableAt fun hcomp ↦ hd ?_
    have hback : γ = Complex.conjCLE ∘ (Complex.conjCLE ∘ γ) := by
      ext u
      simp
    rw [hback]
    exact Complex.conjCLE.differentiableAt.comp t hcomp

private theorem star_intervalIntegral {g : ℝ → ℂ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) :
    star (∫ t in a..b, g t) = ∫ t in a..b, star (g t) := by
  change (Complex.conjCLE : ℂ →L[ℝ] ℂ) (∫ t in a..b, g t) =
    ∫ t in a..b, (Complex.conjCLE : ℂ →L[ℝ] ℂ) (g t)
  exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm hg).symm

private theorem isPiecewiseC1On_star (γ : PiecewiseC1ClosedCurve) :
    TauCeti.IsPiecewiseC1On (fun t ↦ star (γ t)) γ.a γ.b :=
  Complex.conjCLE.contDiff.contDiffOn.comp_isPiecewiseC1On γ.isPiecewiseC1On
    (Set.mapsTo_univ _ _)

private abbrev conjCurve (γ : PiecewiseC1ClosedCurve) : PiecewiseC1ClosedCurve :=
  PiecewiseC1ClosedCurve.of (fun t ↦ star (γ t))
    (isPiecewiseC1On_star γ) (congrArg star γ.source_eq_target)

private def conjCycle : Cycle →+ Cycle :=
  negAddMonoidHom.comp (FreeAbelianGroup.lift fun γ ↦ FreeAbelianGroup.of (conjCurve γ))

private theorem trace_conjCycle_subset (C : Cycle) :
    (conjCycle C).trace ⊆ star '' C.trace := by
  intro z hz
  dsimp only [conjCycle, AddMonoidHom.comp_apply, negAddMonoidHom_apply] at hz
  rw [Cycle.trace_neg] at hz
  have hsum : (FreeAbelianGroup.lift fun γ ↦ FreeAbelianGroup.of (conjCurve γ)) C =
      ∑ γ ∈ FreeAbelianGroup.support C,
        FreeAbelianGroup.coeff γ C • FreeAbelianGroup.of (conjCurve γ) := by
    conv_lhs => rw [FreeAbelianGroup.eq_sum_support_coeff_smul_of C]
    simp only [map_sum, map_zsmul, FreeAbelianGroup.lift_apply_of]
  rw [hsum] at hz
  have hsub := Cycle.trace_sum_subset (FreeAbelianGroup.support C)
    (fun γ ↦ FreeAbelianGroup.coeff γ C • FreeAbelianGroup.of (conjCurve γ)) hz
  simp only [mem_iUnion, exists_prop] at hsub
  obtain ⟨γ, hγ, hzγ⟩ := hsub
  have hcoeff : FreeAbelianGroup.coeff γ C ≠ 0 :=
    (FreeAbelianGroup.mem_support_iff γ C).mp hγ
  rw [Cycle.trace_zsmul _ hcoeff, Cycle.trace_of_raw] at hzγ
  rcases hzγ with ⟨t, ht, rfl⟩
  exact ⟨γ t, Cycle.mem_trace_iff.mpr ⟨γ, hγ, t, ht, rfl⟩, rfl⟩

private theorem windingNumber_star_curve (γ : PiecewiseC1ClosedCurve) {w : ℂ}
    (hγ_avoid : ∀ t ∈ [[γ.a, γ.b]], γ t ≠ star w) :
    TauCeti.Contour.windingNumber (fun t ↦ star (γ t)) γ.a γ.b w =
      - star (TauCeti.Contour.windingNumber γ γ.a γ.b (star w)) := by
  have hγ_star_avoid : ∀ t ∈ [[γ.a, γ.b]], star (γ t) ≠ w := fun t ht heq ↦
    hγ_avoid t ht (by simpa using congrArg star heq)
  have hγ_star_cont : ContinuousOn (fun t ↦ star (γ t)) [[γ.a, γ.b]] :=
    Complex.conjCLE.continuous.comp_continuousOn γ.isPiecewiseC1On.continuousOn
  have hint_γ : IntervalIntegrable (fun t ↦ (γ t - star w)⁻¹ * deriv γ t) volume γ.a γ.b := by
    have h1 := γ.isPiecewiseC1On.intervalIntegrable_deriv_smul_comp_of_mapsTo
      (s := {z : ℂ | z ≠ star w})
      ((continuousOn_id.sub continuousOn_const).inv₀ fun _ hz ↦ sub_ne_zero.mpr hz) hγ_avoid
    exact h1.congr fun t _ ↦ by simp [smul_eq_mul, mul_comm]
  rw [TauCeti.Contour.windingNumber_eq_cauchyPVAt,
    TauCeti.Contour.cauchyPVAt_eq_integral_of_avoidance hγ_star_cont hγ_star_avoid,
    TauCeti.Contour.windingNumber_eq_cauchyPVAt,
    TauCeti.Contour.cauchyPVAt_eq_integral_of_avoidance γ.isPiecewiseC1On.continuousOn hγ_avoid,
    star_mul, star_intervalIntegral hint_γ]
  have hstar_pref : star ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) =
      -((2 * (Real.pi : ℂ) * Complex.I)⁻¹) := by
    simp [mul_comm, mul_left_comm]
  have hint_eq :
      (∫ t in γ.a..γ.b, (star (γ t) - w)⁻¹ * deriv (fun u ↦ star (γ u)) t) =
        ∫ t in γ.a..γ.b, star ((γ t - star w)⁻¹ * deriv γ t) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [deriv_star_curve]
    simp
  rw [hstar_pref, hint_eq]
  ring

private theorem windingNumber_conjCycle (C : Cycle) {w : ℂ} (hstar : star w ∉ C.trace) :
    Cycle.windingNumber w (conjCycle C) = star (Cycle.windingNumber (star w) C) := by
  conv_lhs => rw [FreeAbelianGroup.eq_sum_support_coeff_smul_of C]
  conv_rhs => rw [FreeAbelianGroup.eq_sum_support_coeff_smul_of C]
  simp only [conjCycle, AddMonoidHom.comp_apply, negAddMonoidHom_apply, map_sum, map_zsmul,
    FreeAbelianGroup.lift_apply_of, map_neg, Cycle.windingNumber_of_raw, star_sum, star_zsmul]
  simp only [Cycle.windingNumber_of]
  refine Finset.sum_congr rfl fun γ hγ ↦ (?_ : _ = (_ : ℂ))
  have hγ_avoid : ∀ t ∈ [[γ.a, γ.b]], γ t ≠ star w := fun t ht heq ↦
    hstar (Cycle.mem_trace_iff.mpr ⟨γ, hγ, t, ht, heq⟩)
  simp only [windingNumber_star_curve γ hγ_avoid, neg_neg]

private theorem integral_conjCycle (g : ℂ → ℂ) (C : Cycle)
    (hg_star : ContinuousOn (fun s ↦ star (g (star s))) C.trace) :
    Cycle.integral g (conjCycle C) = - star (Cycle.integral (fun s ↦ star (g (star s))) C) := by
  conv_lhs => rw [FreeAbelianGroup.eq_sum_support_coeff_smul_of C]
  conv_rhs => rw [FreeAbelianGroup.eq_sum_support_coeff_smul_of C]
  simp only [conjCycle, AddMonoidHom.comp_apply, negAddMonoidHom_apply, map_sum, map_zsmul,
    FreeAbelianGroup.lift_apply_of, map_neg, Cycle.integral_of_raw, star_sum, star_zsmul,
    Finset.sum_neg_distrib, zsmul_neg]
  simp only [Cycle.integral_of]
  congr 1
  refine Finset.sum_congr rfl fun γ hγ ↦ (?_ : _ = (_ : ℂ))
  congr 1
  rw [star_intervalIntegral (Cycle.intervalIntegrable_of_mem_support hg_star hγ)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [deriv_star_curve]
  simp [smul_eq_mul]

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem algebraMap_sub_conjTranspose (A : Matrix n n ℂ) (s : ℂ) :
    algebraMap ℂ (Matrix n n ℂ) (star s) - Aᴴ =
      (algebraMap ℂ (Matrix n n ℂ) s - A)ᴴ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Algebra.algebraMap_eq_smul_one, Matrix.conjTranspose_apply]
  · simp [Algebra.algebraMap_eq_smul_one, Matrix.conjTranspose_apply, hij, Ne.symm hij]

private theorem isUnit_conjTranspose_iff_mat (M : Matrix n n ℂ) :
    IsUnit Mᴴ ↔ IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose,
    isUnit_iff_ne_zero, isUnit_iff_ne_zero, star_ne_zero]

private theorem spectrum_conjTranspose (A : Matrix n n ℂ) :
    spectrum ℂ Aᴴ = star '' spectrum ℂ A := by
  ext s
  constructor
  · intro hs
    refine ⟨star s, ?_, star_star s⟩
    intro hstar
    have hU : IsUnit (algebraMap ℂ (Matrix n n ℂ) (star s) - A) :=
      _root_.spectrum.mem_resolventSet_iff.mp hstar
    have hU' : IsUnit (algebraMap ℂ (Matrix n n ℂ) s - Aᴴ) := by
      have heq : algebraMap ℂ (Matrix n n ℂ) s - Aᴴ =
          (algebraMap ℂ (Matrix n n ℂ) (star s) - A)ᴴ := by
        simpa using algebraMap_sub_conjTranspose A (star s)
      rw [heq]
      exact (isUnit_conjTranspose_iff_mat _).mpr hU
    exact hs (_root_.spectrum.mem_resolventSet_iff.mpr hU')
  · rintro ⟨w, hw, rfl⟩ hs
    have hU : IsUnit (algebraMap ℂ (Matrix n n ℂ) (star w) - Aᴴ) :=
      _root_.spectrum.mem_resolventSet_iff.mp hs
    rw [algebraMap_sub_conjTranspose] at hU
    exact hw (_root_.spectrum.mem_resolventSet_iff.mpr ((isUnit_conjTranspose_iff_mat _).mp hU))

private theorem conjTranspose_resolvent (A : Matrix n n ℂ) (s : ℂ) :
    (_root_.resolvent A s)ᴴ = _root_.resolvent Aᴴ (star s) := by
  by_cases hs : s ∈ spectrum ℂ A
  · have hs' : star s ∈ spectrum ℂ Aᴴ := by
      rw [spectrum_conjTranspose]
      exact ⟨s, hs, rfl⟩
    rw [_root_.spectrum.resolvent_zero_of_mem_spectrum hs,
      _root_.spectrum.resolvent_zero_of_mem_spectrum hs', Matrix.conjTranspose_zero]
  · have hs' : star s ∉ spectrum ℂ Aᴴ := by
      rw [spectrum_conjTranspose]
      rintro ⟨w, hw, hw_eq⟩
      have hws : w = s := by simpa using congrArg star hw_eq
      exact hs (hws ▸ hw)
    have hU : IsUnit (algebraMap ℂ (Matrix n n ℂ) s - A) :=
      _root_.spectrum.mem_resolventSet_iff.mp (_root_.spectrum.notMem_iff.mp hs)
    have hU' : IsUnit (algebraMap ℂ (Matrix n n ℂ) (star s) - Aᴴ) :=
      _root_.spectrum.mem_resolventSet_iff.mp (_root_.spectrum.notMem_iff.mp hs')
    have hmul : (algebraMap ℂ (Matrix n n ℂ) (star s) - Aᴴ) * (_root_.resolvent A s)ᴴ = 1 := by
      rw [algebraMap_sub_conjTranspose, ← Matrix.conjTranspose_mul, _root_.resolvent,
        Ring.inverse_mul_cancel _ hU, Matrix.conjTranspose_one]
    calc (_root_.resolvent A s)ᴴ
        = (Ring.inverse (algebraMap ℂ (Matrix n n ℂ) (star s) - Aᴴ) *
            (algebraMap ℂ (Matrix n n ℂ) (star s) - Aᴴ)) * (_root_.resolvent A s)ᴴ := by
          rw [Ring.inverse_mul_cancel _ hU', one_mul]
      _ = Ring.inverse (algebraMap ℂ (Matrix n n ℂ) (star s) - Aᴴ) * 1 := by
          rw [mul_assoc, hmul]
      _ = _root_.resolvent Aᴴ (star s) := by rw [mul_one]; rfl

private theorem star_image_eq_preimage (U : Set ℂ) : star '' U = star ⁻¹' U := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa only [Set.mem_preimage, star_star] using hw
  · intro hz
    exact ⟨star z, hz, star_star z⟩

/-- **Trace-inner-product adjoint identity for `PaperLib.Matrix.primaryFunDeriv`**
(Higham 2008, Problem 3.2):
`(Xᴴ * primaryFunDeriv U f A E).trace =`
`((primaryFunDeriv (star '' U) (conjScalarFun f) Aᴴ X)ᴴ * E).trace`. -/
theorem trace_conjTranspose_mul_primaryFunDeriv {U : Set ℂ} {f : ℂ → ℂ} {A : Matrix n n ℂ}
    (hU : IsOpen U) (hA : spectrum ℂ A ⊆ U) (hf : DifferentiableOn ℂ f U)
    (E X : Matrix n n ℂ) :
    (Xᴴ * primaryFunDeriv U f A E).trace =
      ((primaryFunDeriv (star '' U) (conjScalarFun f) Aᴴ X)ᴴ * E).trace := by
  have hU_star : IsOpen (star '' U) := by
    rw [star_image_eq_preimage]
    exact hU.preimage Complex.conjCLE.continuous
  have hf_star : DifferentiableOn ℂ (conjScalarFun f) (star '' U) :=
    differentiableOn_conjScalarFun hf
  have hA_clm : spectrum ℂ (toEuclideanCLM (n := n) (𝕜 := ℂ) A) ⊆ U := by
    simpa [spectrum_toEuclideanCLM] using hA
  obtain ⟨C, hC, hCU, hnull⟩ :=
    ContinuousLinearMap.exists_isSpectralCycle_spectrum hU hA_clm
  have havoid : ∀ z ∈ spectrum ℂ A, z ∉ C.trace := fun z hz htr ↦
    _root_.spectrum.mem_iff.mp (by simpa [spectrum_toEuclideanCLM] using hz)
      ((toEuclideanCLM (n := n) (𝕜 := ℂ) A).mem_resolventSet_toPMap_top_iff z |>.mp
        (Cycle.isIn_iff.mp hC.isIn_resolventSet htr))
  set C_star := conjCycle C
  have hC_star_U : C_star.IsIn (star '' U) := Cycle.isIn_iff.mpr <|
    (trace_conjCycle_subset C).trans (Set.image_mono (Cycle.isIn_iff.mp hCU))
  have hC_star_null : C_star.IsNullHomologous (star '' U) := by
    rw [Cycle.isNullHomologous_iff]
    intro w hw
    have hstar_w : star w ∉ U := fun hmem ↦ hw ⟨star w, hmem, star_star w⟩
    have hstar_not_trace : star w ∉ C.trace := fun htr ↦
      hstar_w (Cycle.isIn_iff.mp hCU htr)
    rw [windingNumber_conjCycle C hstar_not_trace,
      Cycle.isNullHomologous_iff.mp hnull (star w) hstar_w, star_zero]
  have havoid_star : ∀ w ∈ spectrum ℂ Aᴴ, w ∉ C_star.trace := by
    intro w hw htr
    rw [spectrum_conjTranspose] at hw
    rcases hw with ⟨z, hz, rfl⟩
    rcases trace_conjCycle_subset C htr with ⟨z', hz', hz'_eq⟩
    have hzz' : z' = z := by simpa using congrArg star hz'_eq
    exact havoid z hz (hzz' ▸ hz')
  have hw_star : ∀ w ∈ spectrum ℂ Aᴴ, Cycle.windingNumber w C_star = 1 := by
    intro w hw
    rw [spectrum_conjTranspose] at hw
    rcases hw with ⟨z, hz, rfl⟩
    have hstar_not_trace : star (star z) ∉ C.trace := by
      simpa only [star_star] using havoid z hz
    rw [windingNumber_conjCycle C hstar_not_trace, star_star,
      hC.windingNumber_eq_one z (by simpa [spectrum_toEuclideanCLM] using hz), star_one]
  have hC_star := isSpectralCycle_of_subset (Set.Subset.rfl) havoid_star hw_star
  let trWith (M : Matrix n n ℂ) : (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) →L[ℂ] ℂ :=
    ∑ i : n, ∑ j : n, M j i •
      ((innerSL ℂ (WithLp.toLp 2 (Pi.single i (1 : ℂ)))).comp
        (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ n) (WithLp.toLp 2 (Pi.single j (1 : ℂ)))))
  have htrWith_apply : ∀ (M N : Matrix n n ℂ),
      trWith M (toEuclideanCLM (n := n) (𝕜 := ℂ) N) = (M * N).trace := fun M N ↦ by
    simp only [trWith, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, innerSL_apply_apply, smul_eq_mul,
      ← entry_eq_inner_toEuclideanCLM, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
  have hfC : ContinuousOn f C.trace := hf.continuousOn.mono (Cycle.isIn_iff.mp hCU)
  have hfC_star : ContinuousOn (conjScalarFun f) C_star.trace :=
    hf_star.continuousOn.mono (Cycle.isIn_iff.mp hC_star_U)
  have hLHS : (Xᴴ * primaryFunDeriv U f A E).trace =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        Cycle.integral (fun s ↦
          (Xᴴ * (f s • (_root_.resolvent A s * E * _root_.resolvent A s))).trace) C := by
    rw [← htrWith_apply Xᴴ (primaryFunDeriv U f A E), toEuclideanCLM_primaryFunDeriv,
      ContinuousLinearMap.holoCalcDeriv_eq_integral hU hf hC hCU hnull, map_smul, smul_eq_mul]
    congr 1
    have hres_cont := continuousOn_resolvent_clm havoid
    have hint_cont : ContinuousOn
        (fun s ↦ f s • (_root_.resolvent (toEuclideanCLM (n := n) (𝕜 := ℂ) A) s *
          toEuclideanCLM (n := n) (𝕜 := ℂ) E *
          _root_.resolvent (toEuclideanCLM (n := n) (𝕜 := ℂ) A) s)) C.trace :=
      hfC.smul ((hres_cont.mul continuousOn_const).mul hres_cont)
    have hcomm := Cycle.integral_comp_comm
      (f := fun s ↦ f s • (_root_.resolvent (toEuclideanCLM (n := n) (𝕜 := ℂ) A) s *
        toEuclideanCLM (n := n) (𝕜 := ℂ) E *
        _root_.resolvent (toEuclideanCLM (n := n) (𝕜 := ℂ) A) s))
      (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hint_cont hγ) (trWith Xᴴ)
    rw [← hcomm]
    refine Cycle.integral_congr fun s _ ↦ ?_
    rw [← toEuclideanCLM_resolvent, ← map_mul, ← map_mul, ← map_smul, htrWith_apply]
  let trRight (M : Matrix n n ℂ) : (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) →L[ℂ] ℂ :=
    ∑ i : n, ∑ j : n, M j i •
      ((innerSL ℂ (WithLp.toLp 2 (Pi.single i (1 : ℂ)))).comp
        (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ n) (WithLp.toLp 2 (Pi.single j (1 : ℂ)))))
  have htrRight_apply : ∀ (M N : Matrix n n ℂ),
      trRight M (toEuclideanCLM (n := n) (𝕜 := ℂ) N) = (N * M).trace := fun M N ↦ by
    rw [Matrix.trace_mul_comm]
    exact htrWith_apply M N
  have hRHS_mid : ((primaryFunDeriv (star '' U) (conjScalarFun f) Aᴴ X) * Eᴴ).trace =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        Cycle.integral (fun w ↦
          ((conjScalarFun f w •
            (_root_.resolvent Aᴴ w * X * _root_.resolvent Aᴴ w)) * Eᴴ).trace) C_star := by
    rw [← htrRight_apply Eᴴ (primaryFunDeriv (star '' U) (conjScalarFun f) Aᴴ X),
      toEuclideanCLM_primaryFunDeriv,
      ContinuousLinearMap.holoCalcDeriv_eq_integral hU_star hf_star hC_star hC_star_U
        hC_star_null, map_smul, smul_eq_mul]
    congr 1
    have hres_cont := continuousOn_resolvent_clm havoid_star
    have hint_cont : ContinuousOn
        (fun w ↦ conjScalarFun f w • (_root_.resolvent (toEuclideanCLM (n := n) (𝕜 := ℂ) Aᴴ) w *
          toEuclideanCLM (n := n) (𝕜 := ℂ) X *
          _root_.resolvent (toEuclideanCLM (n := n) (𝕜 := ℂ) Aᴴ) w)) C_star.trace :=
      hfC_star.smul ((hres_cont.mul continuousOn_const).mul hres_cont)
    have hcomm := Cycle.integral_comp_comm
      (f := fun w ↦ conjScalarFun f w •
        (_root_.resolvent (toEuclideanCLM (n := n) (𝕜 := ℂ) Aᴴ) w *
          toEuclideanCLM (n := n) (𝕜 := ℂ) X *
          _root_.resolvent (toEuclideanCLM (n := n) (𝕜 := ℂ) Aᴴ) w))
      (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hint_cont hγ) (trRight Eᴴ)
    rw [← hcomm]
    refine Cycle.integral_congr fun w _ ↦ ?_
    rw [← toEuclideanCLM_resolvent, ← map_mul, ← map_mul, ← map_smul, htrRight_apply]
  have hpt : ∀ s : ℂ,
      star (Xᴴ * (f s • (_root_.resolvent A s * E * _root_.resolvent A s))).trace =
        ((conjScalarFun f (star s) •
          (_root_.resolvent Aᴴ (star s) * X * _root_.resolvent Aᴴ (star s))) * Eᴴ).trace := by
    intro s
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      conjTranspose_resolvent, conjScalarFun_apply, star_star, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    congr 1
    calc (_root_.resolvent Aᴴ (star s) * (Eᴴ * _root_.resolvent Aᴴ (star s)) * X).trace
        = (X * _root_.resolvent Aᴴ (star s) * (Eᴴ * _root_.resolvent Aᴴ (star s))).trace :=
          Matrix.trace_mul_cycle _ _ _
      _ = ((X * _root_.resolvent Aᴴ (star s)) * Eᴴ * _root_.resolvent Aᴴ (star s)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (_root_.resolvent Aᴴ (star s) * (X * _root_.resolvent Aᴴ (star s)) * Eᴴ).trace :=
          Matrix.trace_mul_cycle _ _ _
      _ = (_root_.resolvent Aᴴ (star s) * X * _root_.resolvent Aᴴ (star s) * Eᴴ).trace := by
          simp only [Matrix.mul_assoc]
  have hstar_pref : star ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) =
      -((2 * (Real.pi : ℂ) * Complex.I)⁻¹) := by
    simp [mul_comm, mul_left_comm]
  have hg_star : ContinuousOn
      (fun s ↦ star (((conjScalarFun f (star s) •
        (_root_.resolvent Aᴴ (star s) * X * _root_.resolvent Aᴴ (star s))) * Eᴴ).trace))
      C.trace := by
    have hfun :
        (fun s ↦ star (((conjScalarFun f (star s) •
          (_root_.resolvent Aᴴ (star s) * X * _root_.resolvent Aᴴ (star s))) * Eᴴ).trace)) =
        fun s ↦ trWith Xᴴ (f s • (_root_.resolvent (toEuclideanCLM (n := n) (𝕜 := ℂ) A) s *
          toEuclideanCLM (n := n) (𝕜 := ℂ) E *
          _root_.resolvent (toEuclideanCLM (n := n) (𝕜 := ℂ) A) s)) := by
      ext s
      rw [← hpt s, star_star, ← toEuclideanCLM_resolvent, ← map_mul, ← map_mul, ← map_smul,
        htrWith_apply]
    rw [hfun]
    have hres_cont := continuousOn_resolvent_clm havoid
    exact (trWith Xᴴ).continuous.comp_continuousOn
      (hfC.smul ((hres_cont.mul continuousOn_const).mul hres_cont))
  have hint_eq :
      Cycle.integral (fun s ↦
        star (((conjScalarFun f (star s) •
          (_root_.resolvent Aᴴ (star s) * X * _root_.resolvent Aᴴ (star s))) * Eᴴ).trace)) C =
      Cycle.integral (fun s ↦
        (Xᴴ * (f s • (_root_.resolvent A s * E * _root_.resolvent A s))).trace) C :=
    Cycle.integral_congr fun s _ ↦ by
      rw [← hpt s, star_star]
  have hstar_eq : star (Xᴴ * primaryFunDeriv U f A E).trace =
      ((primaryFunDeriv (star '' U) (conjScalarFun f) Aᴴ X) * Eᴴ).trace := by
    rw [hLHS, hRHS_mid, integral_conjCycle _ C hg_star, star_mul, hstar_pref, hint_eq]
    ring
  have hfinal := congrArg star hstar_eq
  rw [star_star, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose] at hfinal
  conv_rhs at hfinal => rw [Matrix.trace_mul_comm]
  exact hfinal

/-- **Self-conjugate specialization of the trace-inner-product adjoint identity** (Higham 2008,
Problem 3.2): when `star (f (star z)) = f z` on `U` and `star '' U ⊆ U`,
`(Xᴴ * primaryFunDeriv U f A E).trace = ((primaryFunDeriv U f Aᴴ X)ᴴ * E).trace`. -/
theorem trace_conjTranspose_mul_primaryFunDeriv_of_conj_eq {U : Set ℂ} {f : ℂ → ℂ}
    {A : Matrix n n ℂ} (hU : IsOpen U) (hA : spectrum ℂ A ⊆ U) (hf : DifferentiableOn ℂ f U)
    (hconj : Set.EqOn (conjScalarFun f) f U) (hU_star : star '' U ⊆ U)
    (E X : Matrix n n ℂ) :
    (Xᴴ * primaryFunDeriv U f A E).trace =
      ((primaryFunDeriv U f Aᴴ X)ᴴ * E).trace := by
  have hU_star_open : IsOpen (star '' U) := by
    rw [star_image_eq_preimage]
    exact hU.preimage Complex.conjCLE.continuous
  have hA_star : spectrum ℂ Aᴴ ⊆ star '' U := by
    rw [spectrum_conjTranspose]
    exact Set.image_mono hA
  have hA_star_U : spectrum ℂ Aᴴ ⊆ U := hA_star.trans hU_star
  rw [trace_conjTranspose_mul_primaryFunDeriv hU hA hf E X,
    primaryFunDeriv_congr hU_star_open hA_star (hconj.mono hU_star),
    primaryFunDeriv_domain_indep hU_star_open hU hA_star hA_star_U (hf.mono hU_star) hf]

end AdjointTrace

end PaperLib.Matrix

end
