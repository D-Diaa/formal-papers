module

public import PaperLib.Analysis.OperatorAlgebraClassification.BasicAlgebra

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# `L²(Tr)` Basic Construction and Popa's Intertwining Projection

This module constructs the canonical `L²(Tr)` Hilbert completion on the span of rank-one
basic-construction operators `L x * e_B * L y` inside a standard representation `StandardRep M τ K`
via C⋆-matrix factorization and complete positivity of `E`, proves Popa's elementary trace bound on
rank-one positive operators, and extracts a nonzero finite-trace spectral projection
`p ∈ L(A)' ∩ R(B)'` whenever `PopaIntertwinesIn hAM hBM τ E` holds.

## Main declarations

* `VonNeumannAlgebra.exists_intertwining_proj_of_popaIntertwinesIn`: extraction of a nonzero
  projection `p ∈ L(A)' ∩ R(B)'` satisfying Popa's uniform trace bound on orthogonal families of
  partial isometries from subprojections of `e_B` into `p`.
-/

@[expose] public section

open Filter Topology TauCeti
open scoped InnerProductSpace ComplexOrder NNReal ENNReal

namespace VonNeumannAlgebra

/-! ### Section 1: `L²(Tr)` Hilbert Completion of `span(L(M) e_B L(M))` -/

section BasicL2Section

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The complex linear span of rank-one basic-construction operators `L x * e_B * L y`. -/
private noncomputable def basicSpan {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (ρ : StandardRep M τ K) (hBM : B ≤ M) : Submodule ℂ (K →L[ℂ] K) :=
  Submodule.span ℂ {T : K →L[ℂ] K | ∃ x y : M, T = ρ.L x * jonesProj ρ hBM * ρ.L y}

private lemma basicSpan_exists_rep {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (ρ : StandardRep M τ K) (hBM : B ≤ M) {T : K →L[ℂ] K} (hT : T ∈ basicSpan ρ hBM) :
    ∃ (n : ℕ) (x y : Fin n → M),
      T = ∑ i : Fin n, ρ.L (x i) * jonesProj ρ hBM * ρ.L (y i) := by
  refine Submodule.span_induction (p := fun S _ ↦
      ∃ (n : ℕ) (x y : Fin n → M),
        S = ∑ i : Fin n, ρ.L (x i) * jonesProj ρ hBM * ρ.L (y i))
    ?_ ?_ ?_ ?_ hT
  · rintro _ ⟨x, y, rfl⟩
    exact ⟨1, fun _ ↦ x, fun _ ↦ y, by simp⟩
  · exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  · rintro _ _ _ _ ⟨n₁, x₁, y₁, rfl⟩ ⟨n₂, x₂, y₂, rfl⟩
    refine ⟨n₁ + n₂, Fin.append x₁ x₂, Fin.append y₁ y₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Fin.append_right]
  · rintro c _ _ ⟨n, x, y, rfl⟩
    refine ⟨n, fun i ↦ c • x i, y, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_mul_assoc, smul_mul_assoc]

private lemma basicSpan_le_basicAlgebra {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (ρ : StandardRep M τ K) {hBM : B ≤ M}
    (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x)
    {T : K →L[ℂ] K} (hT : T ∈ basicSpan ρ hBM) : T ∈ basicAlgebra ρ hBM := by
  obtain ⟨n, x, y, rfl⟩ := basicSpan_exists_rep ρ hBM hT
  exact sum_mem fun i _ ↦
    mul_mem (mul_mem (L_mem_basicAlgebra hτ ρ hBM (x i))
      (jonesProj_mem_basicAlgebra hτ ρ E hEτ))
      (L_mem_basicAlgebra hτ ρ hBM (y i))

/-- Wrapper type carrying the `L²(Tr)` inner product structure on `basicSpan ρ hBM`. -/
private structure BasicSpanOp {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (_hτ : τ.IsTracialState) (ρ : StandardRep M τ K) {hBM : B ≤ M}
    (_E : CStarConditionalExpectation (inclusion hBM))
    (_hEτ : ∀ x : M, τ (inclusion hBM (_E x)) = τ x) where
  op : K →L[ℂ] K
  mem : op ∈ basicSpan ρ hBM

section BasicSpanOpAPI

variable {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
variable {hτ : τ.IsTracialState} {ρ : StandardRep M τ K} {hBM : B ≤ M}
variable {E : CStarConditionalExpectation (inclusion hBM)}
variable {hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x}

private lemma BasicSpanOp.ext {a b : BasicSpanOp hτ ρ E hEτ} (h : a.op = b.op) : a = b := by
  cases a; cases b; cases h; rfl

private noncomputable instance instAddCommGroupBasicSpanOp :
    AddCommGroup (BasicSpanOp hτ ρ E hEτ) where
  add a b := ⟨a.op + b.op, add_mem a.mem b.mem⟩
  add_assoc _ _ _ := BasicSpanOp.ext (add_assoc _ _ _)
  zero := ⟨0, zero_mem _⟩
  zero_add _ := BasicSpanOp.ext (zero_add _)
  add_zero _ := BasicSpanOp.ext (add_zero _)
  nsmul n a := ⟨n • a.op, nsmul_mem a.mem n⟩
  nsmul_zero _ := BasicSpanOp.ext (zero_nsmul _)
  nsmul_succ _ _ := BasicSpanOp.ext (succ_nsmul _ _)
  neg a := ⟨-a.op, neg_mem a.mem⟩
  zsmul z a := ⟨z • a.op, zsmul_mem a.mem z⟩
  zsmul_zero' _ := BasicSpanOp.ext (zero_zsmul _)
  zsmul_succ' n a := BasicSpanOp.ext (by
    change (Int.ofNat n.succ) • a.op = (Int.ofNat n) • a.op + a.op
    simp [Int.ofNat_eq_natCast, add_mul])
  zsmul_neg' n a := BasicSpanOp.ext (by
    change (Int.negSucc n) • a.op = -((Int.ofNat n.succ) • a.op)
    rw [Int.negSucc_eq, neg_zsmul]; rfl)
  neg_add_cancel _ := BasicSpanOp.ext (neg_add_cancel _)
  add_comm _ _ := BasicSpanOp.ext (add_comm _ _)

private noncomputable instance instModuleBasicSpanOp :
    Module ℂ (BasicSpanOp hτ ρ E hEτ) where
  smul c a := ⟨c • a.op, SMulMemClass.smul_mem c a.mem⟩
  one_smul _ := BasicSpanOp.ext (one_smul _ _)
  mul_smul _ _ _ := BasicSpanOp.ext (mul_smul _ _ _)
  smul_zero _ := BasicSpanOp.ext (smul_zero _)
  smul_add _ _ _ := BasicSpanOp.ext (smul_add _ _ _)
  add_smul _ _ _ := BasicSpanOp.ext (add_smul _ _ _)
  zero_smul _ := BasicSpanOp.ext (zero_smul _ _)

private lemma BasicSpanOp.op_zero : (0 : BasicSpanOp hτ ρ E hEτ).op = 0 := rfl

private lemma BasicSpanOp.op_add (a b : BasicSpanOp hτ ρ E hEτ) :
    (a + b).op = a.op + b.op := rfl

private lemma BasicSpanOp.op_smul (c : ℂ) (a : BasicSpanOp hτ ρ E hEτ) :
    (c • a).op = c • a.op := rfl

private noncomputable def BasicSpanOp.elem (hτ : τ.IsTracialState) (ρ : StandardRep M τ K)
    {hBM : B ≤ M} (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x) (x y : M) :
    BasicSpanOp hτ ρ E hEτ :=
  ⟨ρ.L x * jonesProj ρ hBM * ρ.L y, Submodule.subset_span ⟨x, y, rfl⟩⟩

private lemma inner_rankOne_apply (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x) (x y z w : M) :
    ⟪ρ.L x ρ.Ω, (ρ.L z * jonesProj ρ hBM * ρ.L w) (ρ.L (star y) ρ.Ω)⟫_ℂ =
      τ (inclusion hBM (E (star x * z) * E (w * star y))) := by
  change ⟪ρ.L x ρ.Ω, ρ.L z (jonesProj ρ hBM (ρ.L w (ρ.L (star y) ρ.Ω)))⟫_ℂ = _
  rw [← mul_apply_eq_comp (ρ.L w), ← map_mul ρ.L, jonesProj_apply_L ρ E hEτ,
    ← mul_apply_eq_comp (ρ.L z), ← map_mul ρ.L, ρ.inner_eq, ← mul_assoc,
    ← hEτ (star x * z * inclusion hBM (E (w * star y))), E.map_mul_right]

private lemma sum_inner_basicSpan_eq (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x)
    {n m : ℕ} (x y : Fin n → M) (z w : Fin m → M) :
    ∑ i : Fin n,
      ⟪ρ.L (x i) ρ.Ω,
        (∑ j : Fin m, ρ.L (z j) * jonesProj ρ hBM * ρ.L (w j))
          (ρ.L (star (y i)) ρ.Ω)⟫_ℂ =
      ∑ i : Fin n, ∑ j : Fin m,
        τ (inclusion hBM (E (star (x i) * z j) * E (w j * star (y i)))) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_apply, inner_sum]
  exact Finset.sum_congr rfl fun j _ ↦
    inner_rankOne_apply (ρ := ρ) E hEτ (x i) (y i) (z j) (w j)

private lemma map_star_expectation {M B : VonNeumannAlgebra H} {hBM : B ≤ M}
    (E : CStarConditionalExpectation (inclusion hBM)) (x : M) :
    E (star x) = star (E x) := by
  have h := E.map_star_sub_mul_sub x 1
  simp only [map_one, sub_self, mul_zero, map_zero, mul_one] at h
  exact sub_eq_zero.mp h.symm

private lemma sum_inner_basicSpan_conj (hτ : τ.IsTracialState)
    (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x)
    {n m : ℕ} (x y : Fin n → M) (z w : Fin m → M) :
    starRingEnd ℂ
      (∑ j : Fin m,
        ⟪ρ.L (z j) ρ.Ω,
          (∑ i : Fin n, ρ.L (x i) * jonesProj ρ hBM * ρ.L (y i))
            (ρ.L (star (w j)) ρ.Ω)⟫_ℂ) =
      ∑ i : Fin n,
        ⟪ρ.L (x i) ρ.Ω,
          (∑ j : Fin m, ρ.L (z j) * jonesProj ρ hBM * ρ.L (w j))
            (ρ.L (star (y i)) ρ.Ω)⟫_ℂ := by
  rw [sum_inner_basicSpan_eq (ρ := ρ) E hEτ,
    sum_inner_basicSpan_eq (ρ := ρ) E hEτ, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← RCLike.star_def, ← map_star τ, ← map_star (inclusion hBM), star_mul,
    ← map_star_expectation E, ← map_star_expectation E, star_mul, star_mul, star_star, star_star,
    map_mul (inclusion hBM), hτ.map_mul_comm, ← map_mul (inclusion hBM)]

/-- The canonical tracial inner product `⟪T₁, T₂⟫_Tr` on `BasicSpanOp`. -/
private noncomputable def basicInner (T₁ T₂ : BasicSpanOp hτ ρ E hEτ) : ℂ :=
  let h := basicSpan_exists_rep ρ hBM T₁.mem
  ∑ i : Fin h.choose,
    ⟪ρ.L (h.choose_spec.choose i) ρ.Ω,
      T₂.op (ρ.L (star (h.choose_spec.choose_spec.choose i)) ρ.Ω)⟫_ℂ

private lemma basicInner_eq_sum {T₁ T₂ : BasicSpanOp hτ ρ E hEτ}
    {n : ℕ} (x y : Fin n → M)
    (hT₁ : T₁.op = ∑ i : Fin n, ρ.L (x i) * jonesProj ρ hBM * ρ.L (y i)) :
    basicInner T₁ T₂ =
      ∑ i : Fin n, ⟪ρ.L (x i) ρ.Ω, T₂.op (ρ.L (star (y i)) ρ.Ω)⟫_ℂ := by
  obtain ⟨m, z, w, hT₂⟩ := basicSpan_exists_rep ρ hBM T₂.mem
  dsimp only [basicInner]
  have hrep := (basicSpan_exists_rep ρ hBM T₁.mem).choose_spec.choose_spec.choose_spec
  rw [hT₂, ← sum_inner_basicSpan_conj (ρ := ρ) hτ E hEτ _ _ z w, ← hrep, hT₁,
    sum_inner_basicSpan_conj (ρ := ρ) hτ E hEτ x y z w]

private lemma basicInner_elem_left (x y : M) (T₂ : BasicSpanOp hτ ρ E hEτ) :
    basicInner (BasicSpanOp.elem hτ ρ E hEτ x y) T₂ =
      ⟪ρ.L x ρ.Ω, T₂.op (ρ.L (star y) ρ.Ω)⟫_ℂ := by
  have h := basicInner_eq_sum (T₁ := BasicSpanOp.elem hτ ρ E hEτ x y) (T₂ := T₂) (n := 1)
    (fun _ ↦ x) (fun _ ↦ y) (by simp [BasicSpanOp.elem])
  simpa using h

private lemma basicInner_conj_symm (T₁ T₂ : BasicSpanOp hτ ρ E hEτ) :
    starRingEnd ℂ (basicInner T₂ T₁) = basicInner T₁ T₂ := by
  obtain ⟨n, x, y, hT₁⟩ := basicSpan_exists_rep ρ hBM T₁.mem
  obtain ⟨m, z, w, hT₂⟩ := basicSpan_exists_rep ρ hBM T₂.mem
  rw [basicInner_eq_sum z w hT₂, basicInner_eq_sum x y hT₁, hT₁, hT₂]
  exact sum_inner_basicSpan_conj (ρ := ρ) hτ E hEτ x y z w

private lemma basicInner_add_right (T₁ T₂ T₃ : BasicSpanOp hτ ρ E hEτ) :
    basicInner T₁ (T₂ + T₃) = basicInner T₁ T₂ + basicInner T₁ T₃ := by
  obtain ⟨n, x, y, hT₁⟩ := basicSpan_exists_rep ρ hBM T₁.mem
  rw [basicInner_eq_sum x y hT₁, basicInner_eq_sum x y hT₁, basicInner_eq_sum x y hT₁,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [BasicSpanOp.op_add, add_apply, inner_add_right]

private lemma basicInner_smul_right (c : ℂ) (T₁ T₂ : BasicSpanOp hτ ρ E hEτ) :
    basicInner T₁ (c • T₂) = c * basicInner T₁ T₂ := by
  obtain ⟨n, x, y, hT₁⟩ := basicSpan_exists_rep ρ hBM T₁.mem
  rw [basicInner_eq_sum x y hT₁, basicInner_eq_sum x y hT₁, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [BasicSpanOp.op_smul, smul_apply, inner_smul_right]

private lemma basicInner_add_left (T₁ T₂ T₃ : BasicSpanOp hτ ρ E hEτ) :
    basicInner (T₁ + T₂) T₃ = basicInner T₁ T₃ + basicInner T₂ T₃ := by
  rw [← basicInner_conj_symm, basicInner_add_right, map_add, basicInner_conj_symm,
    basicInner_conj_symm]

private lemma basicInner_smul_left (c : ℂ) (T₁ T₂ : BasicSpanOp hτ ρ E hEτ) :
    basicInner (c • T₁) T₂ = starRingEnd ℂ c * basicInner T₁ T₂ := by
  rw [← basicInner_conj_symm, basicInner_smul_right, map_mul, basicInner_conj_symm]

/-- Positivity of the `L²(Tr)` inner product via C⋆-matrix factorization and complete positivity
of `E`. -/
private lemma basicInner_self_nonneg (T : BasicSpanOp hτ ρ E hEτ) :
    0 ≤ basicInner T T := by
  obtain ⟨n, x, y, hT⟩ := basicSpan_exists_rep ρ hBM T.mem
  rw [basicInner_eq_sum x y hT, hT, sum_inner_basicSpan_eq (ρ := ρ) E hEτ]
  let G : CStarMatrix (Fin n) (Fin n) B :=
    CStarMatrix.ofMatrix (Matrix.of fun i j ↦ E (star (x i) * x j))
  have hG : 0 ≤ G := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro v
    exact E.sum_star_mul_map_mul_nonneg Finset.univ x v
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG
  let Cm : Fin n → Fin n → B := fun i j ↦ CStarMatrix.ofMatrix.symm C i j
  have hG_entry : ∀ i j : Fin n, E (star (x i) * x j) = ∑ k : Fin n, star (Cm k i) * Cm k j := by
    intro i j
    have hij := congrArg (fun Mmat : CStarMatrix (Fin n) (Fin n) B ↦
      CStarMatrix.ofMatrix.symm Mmat i j) hC
    rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star, Matrix.mul_apply] at hij
    simpa [G, Cm, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using hij
  have hrew : ∑ i : Fin n, ∑ j : Fin n,
        τ (inclusion hBM (E (star (x i) * x j) * E (y j * star (y i)))) =
      ∑ k : Fin n, τ (inclusion hBM (∑ j : Fin n, ∑ i : Fin n,
        star (star (Cm k j)) * E (star (star (y j)) * star (y i)) * star (Cm k i))) := by
    calc ∑ i : Fin n, ∑ j : Fin n,
            τ (inclusion hBM (E (star (x i) * x j) * E (y j * star (y i))))
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            τ (inclusion hBM (star (Cm k i) * Cm k j * E (y j * star (y i)))) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hG_entry i j, Finset.sum_mul, map_sum, map_sum]
      _ = ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
            τ (inclusion hBM (Cm k j * E (y j * star (y i)) * star (Cm k i))) := by
            rw [Finset.sum_comm]
            trans ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
                τ (inclusion hBM (star (Cm k i) * Cm k j * E (y j * star (y i))))
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              rw [mul_assoc (star (Cm k i)), map_mul (inclusion hBM), hτ.map_mul_comm,
                ← map_mul (inclusion hBM)]
      _ = ∑ k : Fin n, τ (inclusion hBM (∑ j : Fin n, ∑ i : Fin n,
            star (star (Cm k j)) * E (star (star (y j)) * star (y i)) * star (Cm k i))) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [star_star, map_sum]
  rw [hrew]
  refine Finset.sum_nonneg fun k _ ↦ τ.map_nonneg ?_
  have hpos := E.sum_star_mul_map_mul_nonneg Finset.univ (fun j : Fin n ↦ star (y j))
    (fun j : Fin n ↦ star (Cm k j))
  exact Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mpr hpos)

private lemma basicInner_self_re_nonneg (T : BasicSpanOp hτ ρ E hEτ) :
    0 ≤ (basicInner T T).re :=
  (Complex.le_def.mp (basicInner_self_nonneg T)).1

private lemma basicInner_self_eq_zero {T : BasicSpanOp hτ ρ E hEτ}
    (hT : basicInner T T = 0) : T = 0 := by
  have hzero_left : ∀ S : BasicSpanOp hτ ρ E hEτ, basicInner S T = 0 := fun S ↦ by
    by_contra hne
    let a : ℝ := (basicInner S S).re
    have ha : 0 ≤ a := basicInner_self_re_nonneg S
    let r : ℝ := 1 / (a + 1)
    have hr : 0 < r := by positivity
    let t : ℂ := (-(r : ℂ)) * basicInner S T
    have hnn : 0 ≤ (basicInner (t • S + T) (t • S + T)).re :=
      basicInner_self_re_nonneg (t • S + T)
    have hexp : basicInner (t • S + T) (t • S + T) =
        (starRingEnd ℂ t * t) * basicInner S S +
          starRingEnd ℂ t * basicInner S T + t * basicInner T S := by
      rw [basicInner_add_left, basicInner_add_right, basicInner_add_right,
        basicInner_smul_left, basicInner_smul_right, basicInner_smul_left, basicInner_smul_right,
        hT, add_zero]
      ring
    have ht_norm : starRingEnd ℂ t * t = ((r ^ 2 * ‖basicInner S T‖ ^ 2 : ℝ) : ℂ) := by
      dsimp [t]
      rw [map_mul, map_neg, Complex.conj_ofReal]
      calc -(r : ℂ) * starRingEnd ℂ (basicInner S T) * (-(r : ℂ) * basicInner S T)
          = ((r : ℂ) * (r : ℂ)) * (basicInner S T * starRingEnd ℂ (basicInner S T)) := by ring
        _ = ((r ^ 2 : ℝ) : ℂ) * ((‖basicInner S T‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast
            ring
        _ = ((r ^ 2 * ‖basicInner S T‖ ^ 2 : ℝ) : ℂ) := by rw [← Complex.ofReal_mul]
    have hcross1 : starRingEnd ℂ t * basicInner S T =
        ((-(r * ‖basicInner S T‖ ^ 2) : ℝ) : ℂ) := by
      dsimp [t]
      rw [map_mul, map_neg, Complex.conj_ofReal, neg_mul, neg_mul, mul_assoc,
        mul_comm (starRingEnd ℂ (basicInner S T)), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    have hcross2 : t * basicInner T S = ((-(r * ‖basicInner S T‖ ^ 2) : ℝ) : ℂ) := by
      have hconj := congrArg (starRingEnd ℂ) hcross1
      rw [map_mul, starRingEnd_self_apply, basicInner_conj_symm, Complex.conj_ofReal] at hconj
      exact hconj
    rw [hexp, ht_norm, hcross1, hcross2, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul,
      Complex.ofReal_re] at hnn
    have hnorm_pos : 0 < ‖basicInner S T‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hquad : 0 ≤ r ^ 2 * a - 2 * r := by
      have hfac : r ^ 2 * ‖basicInner S T‖ ^ 2 * a + -(r * ‖basicInner S T‖ ^ 2) +
          -(r * ‖basicInner S T‖ ^ 2) = ‖basicInner S T‖ ^ 2 * (r ^ 2 * a - 2 * r) := by ring
      rw [hfac] at hnn
      exact nonneg_of_mul_nonneg_right hnn hnorm_pos
    have hlt : r * a < 1 := by
      dsimp [r]
      rw [one_div_mul_eq_div, div_lt_one (by linarith)]
      linarith
    have hneg : r ^ 2 * a - 2 * r < 0 := by
      have : r ^ 2 * a - 2 * r = r * (r * a - 2) := by ring
      rw [this]
      exact mul_neg_of_pos_of_neg hr (by linarith)
    linarith
  apply BasicSpanOp.ext
  ext ξ
  refine ext_inner_left ℂ fun η ↦ ?_
  rw [BasicSpanOp.op_zero, zero_apply, inner_zero_right]
  refine ρ.denseRange.induction ?_
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const) η
  rintro _ ⟨x, rfl⟩
  refine ρ.denseRange.induction ?_
    (isClosed_eq (continuous_const.inner T.op.continuous) continuous_const) ξ
  rintro _ ⟨y, rfl⟩
  have h := hzero_left (BasicSpanOp.elem hτ ρ E hEτ x (star y))
  rwa [basicInner_elem_left, star_star] at h

@[instance_reducible]
private noncomputable def BasicSpanOp.core (hτ : τ.IsTracialState) (ρ : StandardRep M τ K)
    {hBM : B ≤ M} (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x) :
    InnerProductSpace.Core ℂ (BasicSpanOp hτ ρ E hEτ) where
  inner := basicInner
  conj_inner_symm := basicInner_conj_symm
  re_inner_nonneg := basicInner_self_re_nonneg
  definite _ h := basicInner_self_eq_zero h
  add_left := basicInner_add_left
  smul_left x y c := by
    change basicInner (c • x) y = starRingEnd ℂ c * basicInner x y
    exact basicInner_smul_left c x y

private noncomputable instance instNormedAddCommGroupBasicSpanOp :
    NormedAddCommGroup (BasicSpanOp hτ ρ E hEτ) :=
  (BasicSpanOp.core hτ ρ E hEτ).toNormedAddCommGroup

private noncomputable instance instInnerProductSpaceBasicSpanOp :
    InnerProductSpace ℂ (BasicSpanOp hτ ρ E hEτ) :=
  InnerProductSpace.ofCore (BasicSpanOp.core hτ ρ E hEτ).toCore

private lemma inner_basicSpanOp_eq (T₁ T₂ : BasicSpanOp hτ ρ E hEτ) :
    ⟪T₁, T₂⟫_ℂ = basicInner T₁ T₂ := rfl

private abbrev BasicL2 (hτ : τ.IsTracialState) (ρ : StandardRep M τ K) {hBM : B ≤ M}
    (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x) :=
  UniformSpace.Completion (BasicSpanOp hτ ρ E hEτ)

private lemma conj_mem_basicSpan {A : VonNeumannAlgebra H} (hAM : A ≤ M)
    (u : unitary A) {T : K →L[ℂ] K} (hT : T ∈ basicSpan ρ hBM) :
    ρ.L (inclusion hAM u.1) * T * ρ.L (inclusion hAM (star u.1)) ∈ basicSpan ρ hBM := by
  obtain ⟨n, x, y, rfl⟩ := basicSpan_exists_rep ρ hBM hT
  rw [Finset.mul_sum, Finset.sum_mul]
  refine sum_mem fun i _ ↦ ?_
  have hterm : ρ.L (inclusion hAM u.1) * (ρ.L (x i) * jonesProj ρ hBM * ρ.L (y i)) *
      ρ.L (inclusion hAM (star u.1)) =
      ρ.L (inclusion hAM u.1 * x i) * jonesProj ρ hBM *
        ρ.L (y i * inclusion hAM (star u.1)) := by
    simp only [map_mul, mul_assoc]
  rw [hterm]
  exact Submodule.subset_span ⟨inclusion hAM u.1 * x i, y i * inclusion hAM (star u.1), rfl⟩

/-- Left-right unitary conjugation `T ↦ L(ι u) T L(ι u*)` on `BasicSpanOp` for `u ∈ U(A)`. -/
private noncomputable def conjSpanOp (hτ : τ.IsTracialState) (ρ : StandardRep M τ K)
    {hBM : B ≤ M} (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x)
    {A : VonNeumannAlgebra H} (hAM : A ≤ M) (u : unitary A) :
    BasicSpanOp hτ ρ E hEτ →ₗᵢ[ℂ] BasicSpanOp hτ ρ E hEτ where
  toFun T :=
    { op := ρ.L (inclusion hAM u.1) * T.op * ρ.L (inclusion hAM (star u.1))
      mem := conj_mem_basicSpan hAM u T.mem }
  map_add' x y := BasicSpanOp.ext <| by
    change ρ.L _ * (x + y).op * ρ.L _ = ρ.L _ * x.op * ρ.L _ + ρ.L _ * y.op * ρ.L _
    rw [BasicSpanOp.op_add, mul_add, add_mul]
  map_smul' c x := BasicSpanOp.ext <| by
    change ρ.L _ * (c • x).op * ρ.L _ = c • (ρ.L _ * x.op * ρ.L _)
    rw [BasicSpanOp.op_smul, mul_smul_comm, smul_mul_assoc]
  norm_map' T := by
    let cT : BasicSpanOp hτ ρ E hEτ :=
      ⟨ρ.L (inclusion hAM u.1) * T.op * ρ.L (inclusion hAM (star u.1)),
        conj_mem_basicSpan hAM u T.mem⟩
    have hinner : basicInner cT cT = basicInner T T := by
      obtain ⟨n, x, y, hT⟩ := basicSpan_exists_rep ρ hBM T.mem
      have hrep : cT.op =
          ∑ i : Fin n, ρ.L (inclusion hAM u.1 * x i) * jonesProj ρ hBM *
            ρ.L (y i * inclusion hAM (star u.1)) := by
        change ρ.L (inclusion hAM u.1) * T.op * ρ.L (inclusion hAM (star u.1)) = _
        rw [hT, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by simp only [map_mul, mul_assoc]
      rw [basicInner_eq_sum _ _ hrep, basicInner_eq_sum x y hT]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have huL : star (inclusion hAM u.1) * inclusion hAM u.1 = 1 := by
        rw [← map_star, ← map_mul, (Unitary.mem_iff.mp u.2).1, map_one]
      have harg : ρ.L (inclusion hAM (star u.1))
          (ρ.L (star (y i * inclusion hAM (star u.1))) ρ.Ω) = ρ.L (star (y i)) ρ.Ω := by
        rw [star_mul, map_star, star_star, ← mul_apply_eq_comp, ← map_mul, ← mul_assoc,
          huL, one_mul]
      change ⟪ρ.L (inclusion hAM u.1 * x i) ρ.Ω,
        ρ.L (inclusion hAM u.1) (T.op (ρ.L (inclusion hAM (star u.1))
          (ρ.L (star (y i * inclusion hAM (star u.1))) ρ.Ω)))⟫_ℂ = _
      rw [harg, map_mul, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, ← map_star, ← mul_apply_eq_comp, ← map_mul,
        huL, map_one, one_apply_eq_self]
    have hsq : ‖cT‖ ^ 2 = ‖T‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
      exact congrArg Complex.re hinner
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma conjL2_norm_eq {A : VonNeumannAlgebra H} (hAM : A ≤ M)
    (u : unitary A) (T : BasicSpanOp hτ ρ E hEτ) :
    ‖((conjSpanOp hτ ρ E hEτ hAM u T : BasicSpanOp hτ ρ E hEτ) :
        BasicL2 hτ ρ E hEτ)‖ = ‖(T : BasicL2 hτ ρ E hEτ)‖ := by
  rw [UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
    (conjSpanOp hτ ρ E hEτ hAM u).norm_map]

/-- Unitary extension of `conjSpanOp` to the Hilbert completion `BasicL2`. -/
private noncomputable def conjL2 (hτ : τ.IsTracialState) (ρ : StandardRep M τ K)
    {hBM : B ≤ M} (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x)
    {A : VonNeumannAlgebra H} (hAM : A ≤ M) (u : unitary A) :
    BasicL2 hτ ρ E hEτ →ₗᵢ[ℂ] BasicL2 hτ ρ E hEτ :=
  let e : BasicSpanOp hτ ρ E hEτ →L[ℂ] BasicL2 hτ ρ E hEτ := UniformSpace.Completion.toComplL
  LinearMap.extendOfIsometry
    (e.toLinearMap.comp (conjSpanOp hτ ρ E hEτ hAM u).toLinearMap)
    (e := e.toLinearMap)
    UniformSpace.Completion.denseRange_coe
    (conjL2_norm_eq hAM u)

private lemma conjL2_coe {A : VonNeumannAlgebra H} (hAM : A ≤ M)
    (u : unitary A) (T : BasicSpanOp hτ ρ E hEτ) :
    conjL2 hτ ρ E hEτ hAM u (T : BasicL2 hτ ρ E hEτ) =
      (conjSpanOp hτ ρ E hEτ hAM u T : BasicL2 hτ ρ E hEτ) :=
  LinearMap.extendOfIsometry_eq _ UniformSpace.Completion.denseRange_coe
    (conjL2_norm_eq hAM u) T

private lemma conjSpanOp_mul {A : VonNeumannAlgebra H} (hAM : A ≤ M)
    (u v : unitary A) (T : BasicSpanOp hτ ρ E hEτ) :
    conjSpanOp hτ ρ E hEτ hAM u (conjSpanOp hτ ρ E hEτ hAM v T) =
      conjSpanOp hτ ρ E hEτ hAM (u * v) T := by
  apply BasicSpanOp.ext
  change ρ.L (inclusion hAM u.1) *
      (ρ.L (inclusion hAM v.1) * T.op * ρ.L (inclusion hAM (star v.1))) *
      ρ.L (inclusion hAM (star u.1)) =
    ρ.L (inclusion hAM (u * v).1) * T.op * ρ.L (inclusion hAM (star (u * v).1))
  have h1 : (u * v).1 = u.1 * v.1 := rfl
  rw [h1, star_mul, map_mul, map_mul, map_mul, map_mul]
  simp only [mul_assoc]

end BasicSpanOpAPI

end BasicL2Section

/-! ### Section 2: Elementary Trace Bound and Popa's Intertwining Projection -/

section PopaProjection

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Elementary trace bound on any rank-one positive element `L y * e_B * L y*` evaluated against
a finite orthogonal family of partial isometries from subprojections of `e_B` in `R(B)'`. -/
private lemma sum_inner_rankOne_le_norm_sq {M B : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful) (huw : IsUltraweakNormLimit τ)
    (ρ : StandardRep M τ K) {hBM : B ≤ M}
    (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x) (y : M)
    {n : ℕ} (U : Fin n → basicAlgebra ρ hBM) (q : Fin n → B)
    (hq : ∀ i, IsStarProjection (q i))
    (hsrc : ∀ i, (star (U i) * U i).1 = ρ.L (inclusion hBM (q i)) * jonesProj ρ hBM)
    (horth : ∀ i j, i ≠ j → (U i * star (U i)) * (U j * star (U j)) = 0) :
    ∑ i : Fin n, (⟪(U i).1 ρ.Ω,
        (ρ.L y * jonesProj ρ hBM * ρ.L (star y)) ((U i).1 ρ.Ω)⟫_ℂ).re ≤
      ‖ρ.L y ρ.Ω‖ ^ 2 := by
  have he : IsStarProjection (jonesProj ρ hBM) := isStarProjection_jonesProj ρ hBM
  have hpi : ∀ i, IsPartialIsometry (U i) := fun i ↦ by
    refine isPartialIsometry_of_isStarProjection_star_mul_self ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · rw [MulMemClass.coe_mul, hsrc i]
      calc (ρ.L (inclusion hBM (q i)) * jonesProj ρ hBM) *
              (ρ.L (inclusion hBM (q i)) * jonesProj ρ hBM)
          = ρ.L (inclusion hBM (q i)) * (jonesProj ρ hBM * ρ.L (inclusion hBM (q i))) *
              jonesProj ρ hBM := by simp only [mul_assoc]
        _ = ρ.L (inclusion hBM (q i)) * (ρ.L (inclusion hBM (q i)) * jonesProj ρ hBM) *
              jonesProj ρ hBM := by rw [(commute_L_jonesProj ρ E hEτ (q i)).eq]
        _ = (ρ.L (inclusion hBM (q i)) * ρ.L (inclusion hBM (q i))) *
              (jonesProj ρ hBM * jonesProj ρ hBM) := by simp only [mul_assoc]
        _ = ρ.L (inclusion hBM (q i)) * jonesProj ρ hBM := by
              rw [← map_mul, ← map_mul, (hq i).isIdempotentElem.eq, he.isIdempotentElem.eq]
    · rw [StarMemClass.coe_star, hsrc i, star_mul, he.isSelfAdjoint.star_eq, ← map_star,
        ← map_star, (hq i).isSelfAdjoint.star_eq, (commute_L_jonesProj ρ E hEτ (q i)).eq]
  have hUe : ∀ i, (U i).1 * jonesProj ρ hBM = (U i).1 := fun i ↦ by
    have h0 : star ((U i).1 * (1 - jonesProj ρ hBM)) * ((U i).1 * (1 - jonesProj ρ hBM)) = 0 := by
      calc star ((U i).1 * (1 - jonesProj ρ hBM)) * ((U i).1 * (1 - jonesProj ρ hBM))
          = (1 - jonesProj ρ hBM) * ((star (U i) * U i).1 * (1 - jonesProj ρ hBM)) := by
              rw [star_mul, star_sub, star_one, he.isSelfAdjoint.star_eq, MulMemClass.coe_mul,
                StarMemClass.coe_star]
              simp only [mul_assoc]
        _ = (1 - jonesProj ρ hBM) * (ρ.L (inclusion hBM (q i)) *
              (jonesProj ρ hBM * (1 - jonesProj ρ hBM))) := by rw [hsrc i]; simp only [mul_assoc]
        _ = 0 := by rw [mul_sub, mul_one, he.isIdempotentElem.eq, sub_self, mul_zero, mul_zero]
    have h1 := star_mul_self_eq_zero.mp h0
    rw [mul_sub, mul_one, sub_eq_zero] at h1
    exact h1.symm
  have hterm : ∀ i : Fin n,
      ⟪(U i).1 ρ.Ω, (ρ.L y * jonesProj ρ hBM * ρ.L (star y)) ((U i).1 ρ.Ω)⟫_ℂ =
        ⟪ρ.L y ρ.Ω, ((U i).1 * star (U i).1) (ρ.L y ρ.Ω)⟫_ℂ := fun i ↦ by
    have hmem : ρ.L (star y) * (U i).1 ∈ basicAlgebra ρ hBM :=
      mul_mem (L_mem_basicAlgebra hτ ρ hBM (star y)) (U i).2
    obtain ⟨c, hc, -⟩ :=
      existsUnique_jonesProj_mul_mul_jonesProj hτ hfaith huw ρ E hEτ hmem
    have hvec : jonesProj ρ hBM (ρ.L (star y) ((U i).1 ρ.Ω)) = ρ.L (inclusion hBM c) ρ.Ω := by
      have h := DFunLike.congr_fun hc ρ.Ω
      simp only [mul_apply_eq_comp, jonesProj_apply_Ω] at h
      exact h
    have hlhs : ⟪(U i).1 ρ.Ω, (ρ.L y * jonesProj ρ hBM * ρ.L (star y)) ((U i).1 ρ.Ω)⟫_ℂ =
        τ (star (inclusion hBM c) * inclusion hBM c) := by
      calc ⟪(U i).1 ρ.Ω, (ρ.L y * jonesProj ρ hBM * ρ.L (star y)) ((U i).1 ρ.Ω)⟫_ℂ
          = ⟪ρ.L (star y) ((U i).1 ρ.Ω),
              (jonesProj ρ hBM * jonesProj ρ hBM) (ρ.L (star y) ((U i).1 ρ.Ω))⟫_ℂ := by
              rw [he.isIdempotentElem.eq]
              change ⟪(U i).1 ρ.Ω,
                ρ.L y (jonesProj ρ hBM (ρ.L (star y) ((U i).1 ρ.Ω)))⟫_ℂ = _
              rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
                ← map_star]
        _ = ⟪jonesProj ρ hBM (ρ.L (star y) ((U i).1 ρ.Ω)),
              jonesProj ρ hBM (ρ.L (star y) ((U i).1 ρ.Ω))⟫_ℂ := by
              change ⟪_, jonesProj ρ hBM (jonesProj ρ hBM _)⟫_ℂ = _
              rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
                he.isSelfAdjoint.star_eq]
        _ = τ (star (inclusion hBM c) * inclusion hBM c) := by
              rw [hvec, ρ.inner_eq]
    have hprod : jonesProj ρ hBM * ρ.L (star y) * ((U i).1 * star (U i).1) * ρ.L y *
          jonesProj ρ hBM =
        ρ.L (inclusion hBM c * star (inclusion hBM c)) * jonesProj ρ hBM := by
      have heUs : jonesProj ρ hBM * star (U i).1 = star (U i).1 := by
        have h := congrArg star (hUe i)
        simpa [star_mul, he.isSelfAdjoint.star_eq] using h
      have heUs_mul : ∀ A : K →L[ℂ] K, jonesProj ρ hBM * (star (U i).1 * A) = star (U i).1 * A :=
        fun A ↦ by rw [← mul_assoc, heUs]
      have hc_star : jonesProj ρ hBM * (star (U i).1 * ρ.L y) * jonesProj ρ hBM =
          jonesProj ρ hBM * ρ.L (star (inclusion hBM c)) := by
        have h := congrArg star hc
        simpa [star_mul, he.isSelfAdjoint.star_eq, ← map_star, mul_assoc] using h
      calc jonesProj ρ hBM * ρ.L (star y) * ((U i).1 * star (U i).1) * ρ.L y * jonesProj ρ hBM
          = (jonesProj ρ hBM * (ρ.L (star y) * (U i).1) * jonesProj ρ hBM) *
              (jonesProj ρ hBM * (star (U i).1 * ρ.L y) * jonesProj ρ hBM) := by
              simp only [mul_assoc, heUs_mul]
        _ = (ρ.L (inclusion hBM c) * jonesProj ρ hBM) *
              (jonesProj ρ hBM * ρ.L (star (inclusion hBM c))) := by rw [hc, hc_star]
        _ = ρ.L (inclusion hBM c) * (jonesProj ρ hBM * jonesProj ρ hBM) *
              ρ.L (star (inclusion hBM c)) := by simp only [mul_assoc]
        _ = ρ.L (inclusion hBM c) * (jonesProj ρ hBM * ρ.L (inclusion hBM (star c))) := by
              rw [he.isIdempotentElem.eq, ← map_star (inclusion hBM), mul_assoc]
        _ = ρ.L (inclusion hBM c * star (inclusion hBM c)) * jonesProj ρ hBM := by
              rw [(commute_L_jonesProj ρ E hEτ (star c)).eq.symm, ← mul_assoc, ← map_mul,
                map_star]
    have hrhs : ⟪ρ.L y ρ.Ω, ((U i).1 * star (U i).1) (ρ.L y ρ.Ω)⟫_ℂ =
        τ (inclusion hBM c * star (inclusion hBM c)) := by
      have h := congrArg (fun S : K →L[ℂ] K ↦ ⟪ρ.Ω, S ρ.Ω⟫_ℂ) hprod
      have hl : ⟪ρ.Ω, (jonesProj ρ hBM * ρ.L (star y) * ((U i).1 * star (U i).1) *
          ρ.L y * jonesProj ρ hBM) ρ.Ω⟫_ℂ =
          ⟪ρ.L y ρ.Ω, ((U i).1 * star (U i).1) (ρ.L y ρ.Ω)⟫_ℂ := by
        change ⟪ρ.Ω, jonesProj ρ hBM (ρ.L (star y) (((U i).1 * star (U i).1)
          (ρ.L y (jonesProj ρ hBM ρ.Ω))))⟫_ℂ = _
        rw [jonesProj_apply_Ω, ← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.star_eq_adjoint, he.isSelfAdjoint.star_eq, jonesProj_apply_Ω,
          ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          ← map_star, star_star]
      have hr : ⟪ρ.Ω, (ρ.L (inclusion hBM c * star (inclusion hBM c)) * jonesProj ρ hBM)
          ρ.Ω⟫_ℂ = τ (inclusion hBM c * star (inclusion hBM c)) := by
        change ⟪ρ.Ω, ρ.L (inclusion hBM c * star (inclusion hBM c))
          (jonesProj ρ hBM ρ.Ω)⟫_ℂ = _
        rw [jonesProj_apply_Ω]
        have h1 : ⟪ρ.Ω, ρ.L (inclusion hBM c * star (inclusion hBM c)) ρ.Ω⟫_ℂ =
            ⟪ρ.L 1 ρ.Ω, ρ.L (inclusion hBM c * star (inclusion hBM c)) ρ.Ω⟫_ℂ := by
          rw [ρ.L_one_apply_Ω]
        rw [h1, ρ.inner_eq, star_one, one_mul]
      exact hl.symm.trans (h.trans hr)
    rw [hlhs, hrhs, hτ.map_mul_comm]
  simp_rw [hterm]
  let P : basicAlgebra ρ hBM := ∑ i : Fin n, U i * star (U i)
  have hP : IsStarProjection P :=
    (isStarProjection_finset_sum_of_pairwise_mul_eq_zero (fun i : Fin n ↦ U i * star (U i))
      (fun i ↦ (hpi i).isStarProjection_mul_star_self) horth Finset.univ).1
  have h1P_pos : (1 - P.1).IsPositive := by
    rw [← ContinuousLinearMap.nonneg_iff_isPositive]
    have hsp : IsStarProjection (1 - P.1) :=
      ⟨congrArg Subtype.val hP.one_sub.isIdempotentElem.eq,
        congrArg Subtype.val hP.one_sub.isSelfAdjoint.star_eq⟩
    have heq : 1 - P.1 = star (1 - P.1) * (1 - P.1) := by
      rw [hsp.isSelfAdjoint.star_eq, hsp.isIdempotentElem.eq]
    rw [heq]
    exact star_mul_self_nonneg (1 - P.1)
  have hle_inner : (⟪ρ.L y ρ.Ω, P.1 (ρ.L y ρ.Ω)⟫_ℂ).re ≤ ‖ρ.L y ρ.Ω‖ ^ 2 := by
    have hnn := (Complex.le_def.mp (h1P_pos.inner_nonneg_right (ρ.L y ρ.Ω))).1
    rw [Complex.zero_re, sub_apply, one_apply_eq_self, inner_sub_right,
      Complex.sub_re, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re] at hnn
    linarith
  have hsum_P : ∑ i : Fin n, (⟪ρ.L y ρ.Ω, ((U i).1 * star (U i).1) (ρ.L y ρ.Ω)⟫_ℂ).re =
      (⟪ρ.L y ρ.Ω, P.1 (ρ.L y ρ.Ω)⟫_ℂ).re := by
    have hP_coe : P.1 = ∑ i : Fin n, (U i).1 * star (U i).1 := by
      change (basicAlgebra ρ hBM).toStarSubalgebra.subtype (∑ i : Fin n, U i * star (U i)) = _
      rw [map_sum]
      rfl
    rw [hP_coe, sum_apply, inner_sum, Complex.re_sum]
  rw [hsum_P]
  exact hle_inner

private lemma exists_norm_eq_iInf_of_complete_convex_complex {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {S : Set E}
    (hne : S.Nonempty) (hc : IsComplete S)
    (hconv : ∀ x ∈ S, ∀ y ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (a : ℂ) • x + (b : ℂ) • y ∈ S) (u : E) :
    ∃ v ∈ S, ‖u - v‖ = ⨅ w : S, ‖u - w‖ :=
  @exists_norm_eq_iInf_of_complete_convex E _ (InnerProductSpace.rclikeToReal ℂ E) S hne hc
    (fun x hx y hy a b ha hb hab ↦ by simpa [Complex.real_smul] using hconv x hx y hy a b ha hb hab)
    u

private lemma exists_invariant_L2_of_popaIntertwinesIn {M A B : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (huw : IsUltraweakNormLimit τ) (ρ : StandardRep M τ K)
    {hAM : A ≤ M} {hBM : B ≤ M}
    (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x)
    (hint : PopaIntertwinesIn hAM hBM τ E) :
    ∃ (F₁ : Finset M) (δ₀ C₀ C_tr : ℝ) (d : BasicL2 hτ ρ E hEτ)
      (Xseq : ℕ → BasicSpanOp hτ ρ E hEτ),
      0 < δ₀ ∧ 0 ≤ C₀ ∧ 0 ≤ C_tr ∧
      (∀ u : unitary A, conjL2 hτ ρ E hEτ hAM u d = d) ∧
      δ₀ ≤ (⟪((∑ a ∈ F₁, BasicSpanOp.elem hτ ρ E hEτ (star a) a : BasicSpanOp hτ ρ E hEτ) :
          BasicL2 hτ ρ E hEτ), d⟫_ℂ).re ∧
      Tendsto (fun n ↦ (Xseq n : BasicL2 hτ ρ E hEτ)) atTop (𝓝 d) ∧
      (∀ n, ‖(Xseq n).op‖ ≤ C₀) ∧
      (∀ n (ξ : K), 0 ≤ ⟪ξ, (Xseq n).op ξ⟫_ℂ) ∧
      (∀ n, star (Xseq n).op = (Xseq n).op) ∧
      ∀ (n m : ℕ) (U : Fin m → basicAlgebra ρ hBM) (q : Fin m → B),
        (∀ i, IsStarProjection (q i)) →
        (∀ i, (star (U i) * U i).1 = ρ.L (inclusion hBM (q i)) * jonesProj ρ hBM) →
        (∀ i j, i ≠ j → (U i * star (U i)) * (U j * star (U j)) = 0) →
        ∑ i : Fin m, (⟪(U i).1 ρ.Ω, (Xseq n).op ((U i).1 ρ.Ω)⟫_ℂ).re ≤ C_tr := by
  rw [popaIntertwinesIn_iff, popaAsymptoticOrthogonal_iff] at hint
  push Not at hint
  obtain ⟨F₁, F₂, δ₀, hδ₀, hpopa⟩ := hint
  let T₀ : BasicSpanOp hτ ρ E hEτ := ∑ b ∈ F₂, BasicSpanOp.elem hτ ρ E hEτ b (star b)
  let S₁ : BasicSpanOp hτ ρ E hEτ := ∑ a ∈ F₁, BasicSpanOp.elem hτ ρ E hEτ (star a) a
  have hT₀_op : T₀.op = ∑ b ∈ F₂, ρ.L b * jonesProj ρ hBM * ρ.L (star b) := by
    dsimp [T₀]
    clear hpopa
    induction F₂ using Finset.cons_induction with
    | empty => simp [BasicSpanOp.op_zero]
    | cons b s hb ih => rw [Finset.sum_cons, Finset.sum_cons, BasicSpanOp.op_add, ih]; rfl
  have hS₁_lower : ∀ u : unitary A, δ₀ ≤ (⟪(S₁ : BasicL2 hτ ρ E hEτ),
      (conjSpanOp hτ ρ E hEτ hAM u T₀ : BasicL2 hτ ρ E hEτ)⟫_ℂ).re := fun u ↦ by
    obtain ⟨a₀, ha₀, b₀, hb₀, hge⟩ := hpopa u
    rw [UniformSpace.Completion.inner_coe, inner_basicSpanOp_eq]
    have hterm_val : ∀ (a b : M),
        basicInner (BasicSpanOp.elem hτ ρ E hEτ (star a) a)
          (conjSpanOp hτ ρ E hEτ hAM u (BasicSpanOp.elem hτ ρ E hEτ b (star b))) =
          τ (star (inclusion hBM (E (a * inclusion hAM u.1 * b))) *
            inclusion hBM (E (a * inclusion hAM u.1 * b))) := fun a b ↦ by
      rw [basicInner_elem_left]
      have hconj : (conjSpanOp hτ ρ E hEτ hAM u (BasicSpanOp.elem hτ ρ E hEτ b (star b))).op =
          ρ.L (inclusion hAM u.1 * b) * jonesProj ρ hBM *
            ρ.L (star (inclusion hAM u.1 * b)) := by
        change ρ.L (inclusion hAM u.1) * (ρ.L b * jonesProj ρ hBM * ρ.L (star b)) *
            ρ.L (inclusion hAM (star u.1)) = _
        rw [star_mul, map_star (inclusion hAM), map_mul, map_mul]; simp only [mul_assoc]
      rw [hconj, inner_rankOne_apply (ρ := ρ) E hEτ, star_star, ← mul_assoc,
        show star (inclusion hAM u.1 * b) * star a = star (a * inclusion hAM u.1 * b) by
          simp only [star_mul, mul_assoc],
        map_star_expectation E, map_mul (inclusion hBM),
        map_star (inclusion hBM), hτ.map_mul_comm]
    have hsum_eq : basicInner S₁ (conjSpanOp hτ ρ E hEτ hAM u T₀) =
        ∑ a ∈ F₁, ∑ b ∈ F₂,
          τ (star (inclusion hBM (E (a * inclusion hAM u.1 * b))) *
            inclusion hBM (E (a * inclusion hAM u.1 * b))) := by
      have hlin_l : ∀ (s : Finset M) (Y : BasicSpanOp hτ ρ E hEτ),
          basicInner (∑ a ∈ s, BasicSpanOp.elem hτ ρ E hEτ (star a) a) Y =
            ∑ a ∈ s, basicInner (BasicSpanOp.elem hτ ρ E hEτ (star a) a) Y := fun s Y ↦ by
        induction s using Finset.cons_induction with
        | empty =>
          have : basicInner (0 : BasicSpanOp hτ ρ E hEτ) Y = 0 := by
            have := basicInner_smul_left 0 (0 : BasicSpanOp hτ ρ E hEτ) Y
            simpa using this
          simpa using this
        | cons a s' ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, basicInner_add_left, ih]
      have hlin_r : ∀ (s : Finset M) (X : BasicSpanOp hτ ρ E hEτ),
          basicInner X (conjSpanOp hτ ρ E hEτ hAM u
              (∑ b ∈ s, BasicSpanOp.elem hτ ρ E hEτ b (star b))) =
            ∑ b ∈ s, basicInner X (conjSpanOp hτ ρ E hEτ hAM u
              (BasicSpanOp.elem hτ ρ E hEτ b (star b))) := by
        intro s X
        induction s using Finset.cons_induction with
        | empty =>
          have : basicInner X 0 = 0 := by
            have := basicInner_smul_right 0 X 0
            simpa using this
          simpa [map_zero] using this
        | cons b s' hb ih =>
          rw [Finset.sum_cons, Finset.sum_cons, map_add, basicInner_add_right, ih]
      rw [hlin_l]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hlin_r]
      exact Finset.sum_congr rfl fun b _ ↦ hterm_val a b
    rw [hsum_eq, Complex.re_sum]
    have hnn : ∀ a ∈ F₁, 0 ≤ ∑ b ∈ F₂,
        (τ (star (inclusion hBM (E (a * inclusion hAM u.1 * b))) *
          inclusion hBM (E (a * inclusion hAM u.1 * b)))).re := fun a _ ↦
      Finset.sum_nonneg fun b _ ↦
        (Complex.le_def.mp (τ.map_nonneg (star_mul_self_nonneg _))).1
    calc δ₀ ≤ (τ (star (inclusion hBM (E (a₀ * inclusion hAM u.1 * b₀))) *
            inclusion hBM (E (a₀ * inclusion hAM u.1 * b₀)))).re := hge
      _ ≤ ∑ b ∈ F₂, (τ (star (inclusion hBM (E (a₀ * inclusion hAM u.1 * b))) *
            inclusion hBM (E (a₀ * inclusion hAM u.1 * b)))).re :=
          Finset.single_le_sum
            (f := fun b ↦ (τ (star (inclusion hBM (E (a₀ * inclusion hAM u.1 * b))) *
              inclusion hBM (E (a₀ * inclusion hAM u.1 * b)))).re)
            (fun b _ ↦ (Complex.le_def.mp (τ.map_nonneg (star_mul_self_nonneg _))).1) hb₀
      _ ≤ ∑ a ∈ F₁, ∑ b ∈ F₂, (τ (star (inclusion hBM (E (a * inclusion hAM u.1 * b))) *
            inclusion hBM (E (a * inclusion hAM u.1 * b)))).re :=
          Finset.single_le_sum hnn ha₀
      _ = ∑ a ∈ F₁, (∑ b ∈ F₂, τ (star (inclusion hBM (E (a * inclusion hAM u.1 * b))) *
            inclusion hBM (E (a * inclusion hAM u.1 * b)))).re :=
          Finset.sum_congr rfl fun _ _ ↦ (Complex.re_sum _ _).symm
  let S_orb : Set (BasicSpanOp hτ ρ E hEτ) :=
    Set.range fun u : unitary A ↦ conjSpanOp hτ ρ E hEτ hAM u T₀
  let K_pre : Set (BasicSpanOp hτ ρ E hEτ) := convexHull ℝ S_orb
  let coeL2_C : BasicSpanOp hτ ρ E hEτ →L[ℂ] BasicL2 hτ ρ E hEτ := UniformSpace.Completion.toComplL
  let coeL2 : BasicSpanOp hτ ρ E hEτ →ₗ[ℝ] BasicL2 hτ ρ E hEτ :=
    coeL2_C.toLinearMap.restrictScalars ℝ
  let K_conv : Set (BasicL2 hτ ρ E hEτ) := closure (coeL2 '' K_pre)
  have hK_ne : K_conv.Nonempty :=
    ⟨coeL2 (conjSpanOp hτ ρ E hEτ hAM 1 T₀),
      subset_closure ⟨_, subset_convexHull ℝ S_orb ⟨1, rfl⟩, rfl⟩⟩
  have hK_conv : Convex ℝ K_conv := ((convex_convexHull ℝ S_orb).linear_image coeL2).closure
  have hreal_smul : ∀ (a : ℝ) (x : BasicL2 hτ ρ E hEτ), (a : ℂ) • x = a • x := fun a x ↦
    UniformSpace.Completion.induction_on x
      (isClosed_eq (continuous_const_smul (a : ℂ)) (continuous_const_smul a))
      fun T ↦ by
        rw [← UniformSpace.Completion.coe_smul (a : ℂ) T, ← UniformSpace.Completion.coe_smul a T]
        rfl
  obtain ⟨d, hd_mem, hd_min⟩ :=
    exists_norm_eq_iInf_of_complete_convex_complex hK_ne isClosed_closure.isComplete
      (fun x hx y hy a b ha hb hab ↦ by
        rw [hreal_smul a x, hreal_smul b y]
        exact hK_conv hx hy ha hb hab) 0
  have hd_le : ∀ x ∈ K_conv, ‖d‖ ≤ ‖x‖ := fun x hx ↦ by
    have h := ciInf_le (f := fun y : K_conv ↦ ‖(0 : BasicL2 hτ ρ E hEτ) - y.1‖)
      ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩ ⟨x, hx⟩
    simpa only [zero_sub, norm_neg] using hd_min.trans_le h
  have hd_inv : ∀ u : unitary A, conjL2 hτ ρ E hEτ hAM u d = d := fun u ↦ by
    have hmaps : Set.MapsTo (conjL2 hτ ρ E hEτ hAM u) K_conv K_conv := by
      have hpre : Set.MapsTo (conjSpanOp hτ ρ E hEτ hAM u) K_pre K_pre := by
        have hconv_inv :
            Convex ℝ ((conjSpanOp hτ ρ E hEτ hAM u).toLinearMap.restrictScalars ℝ ⁻¹' K_pre) :=
          (convex_convexHull ℝ S_orb).linear_preimage _
        have hsub :
            S_orb ⊆ (conjSpanOp hτ ρ E hEτ hAM u).toLinearMap.restrictScalars ℝ ⁻¹' K_pre := by
          rintro _ ⟨v, rfl⟩
          change conjSpanOp hτ ρ E hEτ hAM u (conjSpanOp hτ ρ E hEτ hAM v T₀) ∈ K_pre
          rw [conjSpanOp_mul]
          exact subset_convexHull ℝ S_orb ⟨u * v, rfl⟩
        exact convexHull_min hsub hconv_inv
      have himg : Set.MapsTo (conjL2 hτ ρ E hEτ hAM u) (coeL2 '' K_pre) (coeL2 '' K_pre) := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨conjSpanOp hτ ρ E hEτ hAM u x, hpre hx, (conjL2_coe hAM u x).symm⟩
      exact himg.closure (conjL2 hτ ρ E hEτ hAM u).continuous
    have hud_mem : conjL2 hτ ρ E hEτ hAM u d ∈ K_conv := hmaps hd_mem
    have hmid_mem : (2⁻¹ : ℝ) • (d + conjL2 hτ ρ E hEτ hAM u d) ∈ K_conv := by
      have h := hK_conv hd_mem hud_mem (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ))
        (by norm_num) (by norm_num) (by norm_num)
      rwa [← smul_add] at h
    have hmid_ge : ‖d‖ ≤ ‖(2⁻¹ : ℝ) • (d + conjL2 hτ ρ E hEτ hAM u d)‖ := hd_le _ hmid_mem
    have hpar := parallelogram_law_with_norm (𝕜 := ℂ) d (conjL2 hτ ρ E hEτ hAM u d)
    rw [(conjL2 hτ ρ E hEτ hAM u).norm_map] at hpar
    have hsum_ge : 2 * ‖d‖ ≤ ‖d + conjL2 hτ ρ E hEτ hAM u d‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)] at hmid_ge
      linarith
    have hsum_sq :
        4 * (‖d‖ * ‖d‖) ≤ ‖d + conjL2 hτ ρ E hEτ hAM u d‖ * ‖d + conjL2 hτ ρ E hEτ hAM u d‖ := by
      have := mul_self_le_mul_self (by positivity) hsum_ge
      linarith
    have hdiff_sq :
        ‖d - conjL2 hτ ρ E hEτ hAM u d‖ * ‖d - conjL2 hτ ρ E hEτ hAM u d‖ ≤ 0 := by linarith
    have hdiff0 : ‖d - conjL2 hτ ρ E hEτ hAM u d‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (d - conjL2 hτ ρ E hEτ hAM u d)]) (norm_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp hdiff0)).symm
  have hd_S₁ : δ₀ ≤ (⟪(S₁ : BasicL2 hτ ρ E hEτ), d⟫_ℂ).re := by
    have hclosed : IsClosed {ξ : BasicL2 hτ ρ E hEτ |
        δ₀ ≤ (⟪(S₁ : BasicL2 hτ ρ E hEτ), ξ⟫_ℂ).re} :=
      isClosed_le continuous_const
        (Complex.continuous_re.comp (continuous_const.inner continuous_id))
    have hconv_set : Convex ℝ {X : BasicSpanOp hτ ρ E hEτ |
        δ₀ ≤ (⟪(S₁ : BasicL2 hτ ρ E hEτ), (X : BasicL2 hτ ρ E hEτ)⟫_ℂ).re} := by
      intro x hx y hy a b ha hb hab
      change δ₀ ≤ (⟪(S₁ : BasicL2 hτ ρ E hEτ),
        ((a • x + b • y : BasicSpanOp hτ ρ E hEτ) : BasicL2 hτ ρ E hEτ)⟫_ℂ).re
      have hcoe_lin : ((a • x + b • y : BasicSpanOp hτ ρ E hEτ) : BasicL2 hτ ρ E hEτ) =
          (a : ℂ) • (x : BasicL2 hτ ρ E hEτ) + (b : ℂ) • (y : BasicL2 hτ ρ E hEτ) := by
        rw [UniformSpace.Completion.coe_add,
          show ((a • x : BasicSpanOp hτ ρ E hEτ) : BasicL2 hτ ρ E hEτ) =
              (a : ℂ) • (x : BasicL2 hτ ρ E hEτ) from
            UniformSpace.Completion.coe_smul (a : ℂ) x,
          show ((b • y : BasicSpanOp hτ ρ E hEτ) : BasicL2 hτ ρ E hEτ) =
              (b : ℂ) • (y : BasicL2 hτ ρ E hEτ) from
            UniformSpace.Completion.coe_smul (b : ℂ) y]
      change δ₀ ≤ (⟪(S₁ : BasicL2 hτ ρ E hEτ), (x : BasicL2 hτ ρ E hEτ)⟫_ℂ).re at hx
      change δ₀ ≤ (⟪(S₁ : BasicL2 hτ ρ E hEτ), (y : BasicL2 hτ ρ E hEτ)⟫_ℂ).re at hy
      rw [hcoe_lin, inner_add_right, inner_smul_right, inner_smul_right, Complex.add_re,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      nlinarith
    have hsub_K : K_pre ⊆ {X : BasicSpanOp hτ ρ E hEτ |
        δ₀ ≤ (⟪(S₁ : BasicL2 hτ ρ E hEτ), (X : BasicL2 hτ ρ E hEτ)⟫_ℂ).re} :=
      convexHull_min (by rintro _ ⟨u, rfl⟩; exact hS₁_lower u) hconv_set
    refine closure_minimal ?_ hclosed hd_mem
    rintro _ ⟨X, hX, rfl⟩
    exact hsub_K hX
  let C₀ : ℝ := ∑ b ∈ F₂, ‖b‖ ^ 2
  have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let C_tr : ℝ := ∑ b ∈ F₂, ‖ρ.L b ρ.Ω‖ ^ 2
  have hC_tr_nn : 0 ≤ C_tr := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hK_norm : ∀ X ∈ K_pre, ‖X.op‖ ≤ C₀ := by
    have hconv_b : Convex ℝ {X : BasicSpanOp hτ ρ E hEτ | ‖X.op‖ ≤ C₀} := by
      intro x hx y hy a b ha hb hab
      change ‖x.op‖ ≤ C₀ at hx
      change ‖y.op‖ ≤ C₀ at hy
      change ‖(a • x + b • y).op‖ ≤ C₀
      have hop : (a • x + b • y).op = (a : ℂ) • x.op + (b : ℂ) • y.op := rfl
      rw [hop]
      calc ‖(a : ℂ) • x.op + (b : ℂ) • y.op‖
          ≤ ‖(a : ℂ) • x.op‖ + ‖(b : ℂ) • y.op‖ := norm_add_le _ _
        _ = a * ‖x.op‖ + b * ‖y.op‖ := by
            rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * C₀ + b * C₀ := by nlinarith
        _ = C₀ := by nlinarith
    refine convexHull_min ?_ hconv_b
    rintro _ ⟨u, rfl⟩
    change ‖ρ.L (inclusion hAM u.1) * T₀.op * ρ.L (inclusion hAM (star u.1))‖ ≤ C₀
    have hnorm_u : ‖ρ.L (inclusion hAM u.1)‖ ≤ 1 := by
      calc ‖ρ.L (inclusion hAM u.1)‖ ≤ ‖inclusion hAM u.1‖ :=
            NonUnitalStarAlgHom.norm_apply_le ρ.L _
        _ = ‖u.1‖ := rfl
        _ ≤ 1 := by
            have := CStarRing.norm_star_mul_self (x := u.1)
            rw [(Unitary.mem_iff.mp u.2).1] at this
            have h1 : ‖(1 : A)‖ ≤ 1 := by
              by_cases h0 : (1 : A) = 0
              · simp [h0]
              · have hsq := CStarRing.norm_star_mul_self (x := (1 : A))
                rw [star_one, one_mul] at hsq
                nlinarith [norm_nonneg (1 : A)]
            nlinarith [norm_nonneg u.1]
    have hnorm_us : ‖ρ.L (inclusion hAM (star u.1))‖ ≤ 1 := by
      rw [map_star, map_star, norm_star]; exact hnorm_u
    have hT₀_norm : ‖T₀.op‖ ≤ C₀ := by
      rw [hT₀_op]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
      have he_le : ‖jonesProj ρ hBM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        fun ξ ↦ by rw [one_mul]; exact Submodule.norm_starProjection_apply_le _ ξ
      have hLb : ‖ρ.L b‖ ≤ ‖b‖ := NonUnitalStarAlgHom.norm_apply_le ρ.L b
      calc ‖ρ.L b * jonesProj ρ hBM * ρ.L (star b)‖
          ≤ ‖ρ.L b * jonesProj ρ hBM‖ * ‖ρ.L (star b)‖ := norm_mul_le _ _
        _ ≤ (‖ρ.L b‖ * ‖jonesProj ρ hBM‖) * ‖ρ.L (star b)‖ := by gcongr; exact norm_mul_le _ _
        _ ≤ (‖b‖ * 1) * ‖b‖ := by
            rw [map_star, norm_star]
            gcongr
        _ = ‖b‖ ^ 2 := by ring
    calc ‖ρ.L (inclusion hAM u.1) * T₀.op * ρ.L (inclusion hAM (star u.1))‖
        ≤ ‖ρ.L (inclusion hAM u.1) * T₀.op‖ * ‖ρ.L (inclusion hAM (star u.1))‖ :=
          norm_mul_le _ _
      _ ≤ (‖ρ.L (inclusion hAM u.1)‖ * ‖T₀.op‖) * ‖ρ.L (inclusion hAM (star u.1))‖ := by
          gcongr; exact norm_mul_le _ _
      _ ≤ (1 * C₀) * 1 := by gcongr
      _ = C₀ := by ring
  have hK_pos : ∀ X ∈ K_pre, ∀ ξ : K, 0 ≤ ⟪ξ, X.op ξ⟫_ℂ := fun X hX ξ ↦ by
    have hconv_p : Convex ℝ {Y : BasicSpanOp hτ ρ E hEτ | 0 ≤ ⟪ξ, Y.op ξ⟫_ℂ} := by
      intro x hx y hy a b ha hb _
      change 0 ≤ ⟪ξ, ((a : ℂ) • x.op + (b : ℂ) • y.op) ξ⟫_ℂ
      rw [add_apply, smul_apply,
        smul_apply, inner_add_right, inner_smul_right, inner_smul_right]
      exact add_nonneg (mul_nonneg (Complex.le_def.mpr ⟨by simpa using ha, by simp⟩) hx)
        (mul_nonneg (Complex.le_def.mpr ⟨by simpa using hb, by simp⟩) hy)
    refine convexHull_min ?_ hconv_p hX
    rintro _ ⟨u, rfl⟩
    change 0 ≤ ⟪ξ, (ρ.L (inclusion hAM u.1) * T₀.op * ρ.L (inclusion hAM (star u.1))) ξ⟫_ℂ
    rw [hT₀_op, Finset.mul_sum, Finset.sum_mul, sum_apply, inner_sum]
    refine Finset.sum_nonneg fun b _ ↦ ?_
    have he := isStarProjection_jonesProj ρ hBM
    let z : M := inclusion hAM u.1 * b
    have hterm : ρ.L (inclusion hAM u.1) * (ρ.L b * jonesProj ρ hBM * ρ.L (star b)) *
        ρ.L (inclusion hAM (star u.1)) = ρ.L z * jonesProj ρ hBM * ρ.L (star z) := by
      dsimp [z]
      rw [star_mul, ← map_star (inclusion hAM), map_mul, map_mul]
      simp only [mul_assoc]
    rw [hterm]
    change 0 ≤ ⟪ξ, ρ.L z (jonesProj ρ hBM (ρ.L (star z) ξ))⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, ← he.isIdempotentElem.eq, mul_apply_eq_comp,
      ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      he.isSelfAdjoint.star_eq, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow]
    exact Complex.le_def.mpr ⟨by rw [Complex.zero_re, Complex.ofReal_re]; exact sq_nonneg _,
      by rw [Complex.zero_im, Complex.ofReal_im]⟩
  have hK_tr : ∀ X ∈ K_pre, ∀ (n : ℕ) (U : Fin n → basicAlgebra ρ hBM) (q : Fin n → B),
      (∀ i, IsStarProjection (q i)) →
      (∀ i, (star (U i) * U i).1 = ρ.L (inclusion hBM (q i)) * jonesProj ρ hBM) →
      (∀ i j, i ≠ j → (U i * star (U i)) * (U j * star (U j)) = 0) →
      ∑ i : Fin n, (⟪(U i).1 ρ.Ω, X.op ((U i).1 ρ.Ω)⟫_ℂ).re ≤ C_tr :=
      fun X hX n U q hq hsrc horth ↦ by
    have hconv_t : Convex ℝ {Y : BasicSpanOp hτ ρ E hEτ |
        ∑ i : Fin n, (⟪(U i).1 ρ.Ω, Y.op ((U i).1 ρ.Ω)⟫_ℂ).re ≤ C_tr} := by
      intro x hx y hy a b ha hb hab
      change ∑ i : Fin n, (⟪(U i).1 ρ.Ω, x.op ((U i).1 ρ.Ω)⟫_ℂ).re ≤ C_tr at hx
      change ∑ i : Fin n, (⟪(U i).1 ρ.Ω, y.op ((U i).1 ρ.Ω)⟫_ℂ).re ≤ C_tr at hy
      change ∑ i : Fin n,
        (⟪(U i).1 ρ.Ω, ((a : ℂ) • x.op + (b : ℂ) • y.op) ((U i).1 ρ.Ω)⟫_ℂ).re ≤ C_tr
      have hrew : ∑ i : Fin n,
            (⟪(U i).1 ρ.Ω, ((a : ℂ) • x.op + (b : ℂ) • y.op) ((U i).1 ρ.Ω)⟫_ℂ).re =
          a * (∑ i : Fin n, (⟪(U i).1 ρ.Ω, x.op ((U i).1 ρ.Ω)⟫_ℂ).re) +
            b * (∑ i : Fin n, (⟪(U i).1 ρ.Ω, y.op ((U i).1 ρ.Ω)⟫_ℂ).re) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [add_apply, smul_apply,
          smul_apply, inner_add_right, inner_smul_right, inner_smul_right,
          Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      rw [hrew]
      nlinarith
    refine convexHull_min ?_ hconv_t hX
    rintro _ ⟨u, rfl⟩
    change ∑ i : Fin n, (⟪(U i).1 ρ.Ω,
      (ρ.L (inclusion hAM u.1) * T₀.op * ρ.L (inclusion hAM (star u.1)))
        ((U i).1 ρ.Ω)⟫_ℂ).re ≤ C_tr
    rw [hT₀_op, Finset.mul_sum, Finset.sum_mul]
    have hswap : ∑ i : Fin n, (⟪(U i).1 ρ.Ω,
          (∑ b ∈ F₂, ρ.L (inclusion hAM u.1) * (ρ.L b * jonesProj ρ hBM * ρ.L (star b)) *
            ρ.L (inclusion hAM (star u.1))) ((U i).1 ρ.Ω)⟫_ℂ).re =
        ∑ b ∈ F₂, ∑ i : Fin n, (⟪(U i).1 ρ.Ω,
          (ρ.L (inclusion hAM u.1 * b) * jonesProj ρ hBM *
            ρ.L (star (inclusion hAM u.1 * b))) ((U i).1 ρ.Ω)⟫_ℂ).re := by
      calc _ = ∑ i : Fin n, ∑ b ∈ F₂, (⟪(U i).1 ρ.Ω,
              (ρ.L (inclusion hAM u.1 * b) * jonesProj ρ hBM *
                ρ.L (star (inclusion hAM u.1 * b))) ((U i).1 ρ.Ω)⟫_ℂ).re := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [sum_apply, inner_sum, Complex.re_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            congr 3
            rw [star_mul, ← map_star (inclusion hAM), map_mul, map_mul]
            simp only [mul_assoc]
        _ = _ := Finset.sum_comm
    rw [hswap]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    have hbd := sum_inner_rankOne_le_norm_sq hτ hfaith huw ρ E hEτ
      (inclusion hAM u.1 * b) U q hq hsrc horth
    have hnorm_eq : ‖ρ.L (inclusion hAM u.1 * b) ρ.Ω‖ ^ 2 = ‖ρ.L b ρ.Ω‖ ^ 2 := by
      have h1 : ⟪ρ.L (inclusion hAM u.1 * b) ρ.Ω, ρ.L (inclusion hAM u.1 * b) ρ.Ω⟫_ℂ =
          ⟪ρ.L b ρ.Ω, ρ.L b ρ.Ω⟫_ℂ := by
        rw [ρ.inner_eq, ρ.inner_eq, star_mul, mul_assoc, ← mul_assoc (star (inclusion hAM u.1)),
          ← map_star, ← map_mul, (Unitary.mem_iff.mp u.2).1, map_one, one_mul]
      have hre := congrArg Complex.re h1
      simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re] using hre
    rwa [hnorm_eq] at hbd
  have hseq_ex : ∀ n : ℕ, ∃ X ∈ K_pre, dist (coeL2 X) d < (1 : ℝ) / (n + 1 : ℝ) := fun n ↦ by
    obtain ⟨_, ⟨X, hX, rfl⟩, hdist⟩ :=
      Metric.mem_closure_iff.mp hd_mem ((1 : ℝ) / (n + 1 : ℝ)) (by positivity)
    exact ⟨X, hX, by rwa [dist_comm]⟩
  choose Xseq hXseq_mem hXseq_dist using hseq_ex
  have hXseq_tendsto : Tendsto (fun n ↦ (Xseq n : BasicL2 hτ ρ E hEτ)) atTop (𝓝 d) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ (hXseq_dist n).trans ?_⟩
    have hn' : (1 : ℝ) / ε < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp hn'
    linarith
  have hK_sa : ∀ X ∈ K_pre, star X.op = X.op := by
    have hconv_sa : Convex ℝ {Y : BasicSpanOp hτ ρ E hEτ | star Y.op = Y.op} := by
      intro x hx y hy a b _ _ _
      change star x.op = x.op at hx
      change star y.op = y.op at hy
      change star ((a : ℂ) • x.op + (b : ℂ) • y.op) = (a : ℂ) • x.op + (b : ℂ) • y.op
      simp only [star_add, star_smul, Complex.star_def, Complex.conj_ofReal, hx, hy]
    refine convexHull_min ?_ hconv_sa
    rintro _ ⟨u, rfl⟩
    change star (ρ.L (inclusion hAM u.1) * T₀.op * ρ.L (inclusion hAM (star u.1))) =
      ρ.L (inclusion hAM u.1) * T₀.op * ρ.L (inclusion hAM (star u.1))
    have hT₀_sa : star T₀.op = T₀.op := by
      rw [hT₀_op, star_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [star_mul, star_mul, (isStarProjection_jonesProj ρ hBM).isSelfAdjoint.star_eq,
        ← map_star ρ.L, ← map_star ρ.L, star_star, mul_assoc]
    rw [star_mul, star_mul, hT₀_sa, ← map_star ρ.L, ← map_star (inclusion hAM), star_star,
      ← map_star ρ.L, ← map_star (inclusion hAM), mul_assoc]
  exact ⟨F₁, δ₀, C₀, C_tr, d, Xseq, hδ₀, hC₀_nn, hC_tr_nn, hd_inv, hd_S₁, hXseq_tendsto,
    fun n ↦ hK_norm _ (hXseq_mem n), fun n ↦ hK_pos _ (hXseq_mem n),
    fun n ↦ hK_sa _ (hXseq_mem n), fun n m U q hq hsrc horth ↦
      hK_tr _ (hXseq_mem n) m U q hq hsrc horth⟩

private lemma exists_basicOp_of_invariant_L2 {M A B : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (ρ : StandardRep M τ K)
    {hAM : A ≤ M} {hBM : B ≤ M}
    (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x)
    (F₁ : Finset M) (δ₀ C₀ C_tr : ℝ) (d : BasicL2 hτ ρ E hEτ)
    (Xseq : ℕ → BasicSpanOp hτ ρ E hEτ)
    (hδ₀ : 0 < δ₀)
    (hd_inv : ∀ u : unitary A, conjL2 hτ ρ E hEτ hAM u d = d)
    (hd_S₁ : δ₀ ≤ (⟪((∑ a ∈ F₁, BasicSpanOp.elem hτ ρ E hEτ (star a) a :
        BasicSpanOp hτ ρ E hEτ) : BasicL2 hτ ρ E hEτ), d⟫_ℂ).re)
    (hXseq_tendsto : Tendsto (fun n ↦ (Xseq n : BasicL2 hτ ρ E hEτ)) atTop (𝓝 d))
    (hXseq_norm : ∀ n, ‖(Xseq n).op‖ ≤ C₀)
    (hXseq_pos : ∀ n (ξ : K), 0 ≤ ⟪ξ, (Xseq n).op ξ⟫_ℂ)
    (hXseq_sa : ∀ n, star (Xseq n).op = (Xseq n).op)
    (hXseq_tr : ∀ (n m : ℕ) (U : Fin m → basicAlgebra ρ hBM) (q : Fin m → B),
      (∀ i, IsStarProjection (q i)) →
      (∀ i, (star (U i) * U i).1 = ρ.L (inclusion hBM (q i)) * jonesProj ρ hBM) →
      (∀ i j, i ≠ j → (U i * star (U i)) * (U j * star (U j)) = 0) →
      ∑ i : Fin m, (⟪(U i).1 ρ.Ω, (Xseq n).op ((U i).1 ρ.Ω)⟫_ℂ).re ≤ C_tr) :
    ∃ D_el : basicAlgebra ρ hBM,
      0 ≤ D_el ∧ D_el ≠ 0 ∧
      (∀ a : A, Commute D_el.1 (ρ.L (inclusion hAM a))) ∧
      ∀ (n : ℕ) (U : Fin n → basicAlgebra ρ hBM) (q : Fin n → B),
        (∀ i, IsStarProjection (q i)) →
        (∀ i, (star (U i) * U i).1 = ρ.L (inclusion hBM (q i)) * jonesProj ρ hBM) →
        (∀ i j, i ≠ j → (U i * star (U i)) * (U j * star (U j)) = 0) →
        ∑ i : Fin n, (⟪(U i).1 ρ.Ω, D_el.1 ((U i).1 ρ.Ω)⟫_ℂ).re ≤ C_tr := by
  let S₁ : BasicSpanOp hτ ρ E hEτ := ∑ a ∈ F₁, BasicSpanOp.elem hτ ρ E hEτ (star a) a
  let BallWOT : Set (K →WOT[ℂ] K) :=
    ContinuousLinearMapWOT.ofCLM ''
      ((basicAlgebra ρ hBM : Set (K →L[ℂ] K)) ∩ Metric.closedBall 0 C₀)
  have hBall_cpt : IsCompact BallWOT :=
    (basicAlgebra ρ hBM).isCompact_image_ofCLM_inter_closedBall 0 C₀
  have hmem_ball : ∀ n : ℕ, ContinuousLinearMapWOT.ofCLM (Xseq n).op ∈ BallWOT := fun n ↦
    ⟨(Xseq n).op, ⟨basicSpan_le_basicAlgebra hτ ρ E hEτ (Xseq n).mem,
      by rw [Metric.mem_closedBall, dist_zero_right]; exact hXseq_norm n⟩, rfl⟩
  have hle_princ : Filter.map (fun n ↦ ContinuousLinearMapWOT.ofCLM (Xseq n).op) atTop ≤
      𝓟 BallWOT :=
    Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hmem_ball))
  obtain ⟨D_wot, ⟨D_op, ⟨hD_mem, _⟩, rfl⟩, hcl⟩ := hBall_cpt hle_princ
  have hD_inner : ∀ z w : M,
      ⟪ρ.L z ρ.Ω, D_op (ρ.L w ρ.Ω)⟫_ℂ =
        ⟪(BasicSpanOp.elem hτ ρ E hEτ z (star w) : BasicL2 hτ ρ E hEτ), d⟫_ℂ := fun z w ↦ by
    let φ : (K →WOT[ℂ] K) → ℂ := fun T ↦
      ⟪ρ.L z ρ.Ω, ContinuousLinearMapWOT.toCLM T (ρ.L w ρ.Ω)⟫_ℂ
    have hφ_cont : Continuous φ :=
      ContinuousLinearMapWOT.continuous_inner_apply continuous_id (ρ.L w ρ.Ω) (ρ.L z ρ.Ω)
    have hcl_φ : ClusterPt (φ (ContinuousLinearMapWOT.ofCLM D_op))
        (Filter.map (fun n ↦ φ (ContinuousLinearMapWOT.ofCLM (Xseq n).op)) atTop) := by
      have h := hcl.map hφ_cont.continuousAt tendsto_map
      rwa [Filter.map_map] at h
    have htend_φ : Tendsto (fun n ↦ φ (ContinuousLinearMapWOT.ofCLM (Xseq n).op)) atTop
        (𝓝 ⟪(BasicSpanOp.elem hτ ρ E hEτ z (star w) : BasicL2 hτ ρ E hEτ), d⟫_ℂ) := by
      have hcont_in : Continuous (fun ξ : BasicL2 hτ ρ E hEτ ↦
          ⟪(BasicSpanOp.elem hτ ρ E hEτ z (star w) : BasicL2 hτ ρ E hEτ), ξ⟫_ℂ) :=
        continuous_const.inner continuous_id
      have h := hcont_in.continuousAt.tendsto.comp hXseq_tendsto
      refine h.congr fun n ↦ ?_
      change ⟪(BasicSpanOp.elem hτ ρ E hEτ z (star w) : BasicL2 hτ ρ E hEτ),
        (Xseq n : BasicL2 hτ ρ E hEτ)⟫_ℂ =
        ⟪ρ.L z ρ.Ω, (Xseq n).op (ρ.L w ρ.Ω)⟫_ℂ
      rw [UniformSpace.Completion.inner_coe, inner_basicSpanOp_eq, basicInner_elem_left, star_star]
    by_contra hne
    obtain ⟨U, V, hUo, hVo, hU, hV, hdisj⟩ := t2_separation hne
    have hev : ∀ᶠ n in atTop, φ (ContinuousLinearMapWOT.ofCLM (Xseq n).op) ∈ V :=
      htend_φ (hVo.mem_nhds hV)
    have hfreq : ∃ᶠ n in atTop, φ (ContinuousLinearMapWOT.ofCLM (Xseq n).op) ∈ U :=
      mapClusterPt_iff_frequently.mp hcl_φ U (hUo.mem_nhds hU)
    obtain ⟨n, hnU, hnV⟩ := (hfreq.and_eventually hev).exists
    exact Set.disjoint_left.mp hdisj hnU hnV
  have hD_pos : 0 ≤ D_op := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
    have hinner_nn : ∀ ξ : K, 0 ≤ ⟪ξ, D_op ξ⟫_ℂ := fun ξ ↦ by
      let φ : (K →WOT[ℂ] K) → ℂ := fun T ↦ ⟪ξ, ContinuousLinearMapWOT.toCLM T ξ⟫_ℂ
      have hφ_cont : Continuous φ :=
        ContinuousLinearMapWOT.continuous_inner_apply continuous_id ξ ξ
      have hcl_φ : ClusterPt (φ (ContinuousLinearMapWOT.ofCLM D_op))
          (Filter.map (fun n ↦ φ (ContinuousLinearMapWOT.ofCLM (Xseq n).op)) atTop) := by
        have h := hcl.map hφ_cont.continuousAt tendsto_map
        rwa [Filter.map_map] at h
      have hcl_set : IsClosed {z : ℂ | 0 ≤ z} := by
        have : {z : ℂ | 0 ≤ z} = {z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | z.im = 0} := by
          ext z
          change 0 ≤ z ↔ 0 ≤ z.re ∧ z.im = 0
          rw [Complex.le_def, Complex.zero_re, Complex.zero_im]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm⟩⟩
        rw [this]
        exact (isClosed_le continuous_const Complex.continuous_re).inter
          (isClosed_eq Complex.continuous_im continuous_const)
      by_contra hnot
      have hfreq := mapClusterPt_iff_frequently.mp hcl_φ _ (hcl_set.isOpen_compl.mem_nhds hnot)
      obtain ⟨n, hn⟩ := hfreq.exists
      exact hn (hXseq_pos n ξ)
    have hsym : D_op.IsSymmetric := by
      intro ξ η
      let φ : (K →WOT[ℂ] K) → ℂ := fun T ↦
        starRingEnd ℂ ⟪η, ContinuousLinearMapWOT.toCLM T ξ⟫_ℂ -
          ⟪ξ, ContinuousLinearMapWOT.toCLM T η⟫_ℂ
      have hφ_cont : Continuous φ :=
        (Complex.continuous_conj.comp
          (ContinuousLinearMapWOT.continuous_inner_apply continuous_id ξ η)).sub
          (ContinuousLinearMapWOT.continuous_inner_apply continuous_id η ξ)
      have hcl_φ : ClusterPt (φ (ContinuousLinearMapWOT.ofCLM D_op))
          (Filter.map (fun n ↦ φ (ContinuousLinearMapWOT.ofCLM (Xseq n).op)) atTop) := by
        have h := hcl.map hφ_cont.continuousAt tendsto_map
        rwa [Filter.map_map] at h
      have hφ_zero : ∀ n : ℕ, φ (ContinuousLinearMapWOT.ofCLM (Xseq n).op) = 0 := fun n ↦ by
        dsimp [φ]
        rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.star_eq_adjoint, hXseq_sa n, sub_self]
      have hD0 : φ (ContinuousLinearMapWOT.ofCLM D_op) = 0 := by
        by_contra hne
        have hfreq := mapClusterPt_iff_frequently.mp hcl_φ {0}ᶜ
          (isClosed_singleton.isOpen_compl.mem_nhds hne)
        obtain ⟨n, hn⟩ := hfreq.exists
        exact hn (hφ_zero n)
      dsimp [φ] at hD0
      rw [inner_conj_symm] at hD0
      exact sub_eq_zero.mp hD0
    refine ⟨hsym, fun ξ ↦ ?_⟩
    change 0 ≤ ⟪(D_op : K →ₗ[ℂ] K) ξ, ξ⟫_ℂ
    rw [hsym ξ ξ]
    exact hinner_nn ξ
  have hD_ne : D_op ≠ 0 := by
    intro h0
    have hsum : ∑ a ∈ F₁, ⟪ρ.L (star a) ρ.Ω, D_op (ρ.L (star a) ρ.Ω)⟫_ℂ =
        ⟪(S₁ : BasicL2 hτ ρ E hEτ), d⟫_ℂ := by
      have hS₁_lin : ∀ s : Finset M,
          ⟪((∑ a ∈ s, BasicSpanOp.elem hτ ρ E hEτ (star a) a : BasicSpanOp hτ ρ E hEτ) :
              BasicL2 hτ ρ E hEτ), d⟫_ℂ =
            ∑ a ∈ s, ⟪(BasicSpanOp.elem hτ ρ E hEτ (star a) a : BasicL2 hτ ρ E hEτ), d⟫_ℂ :=
        fun s ↦ by
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s' ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons, UniformSpace.Completion.coe_add, inner_add_left,
              ih]
      rw [hS₁_lin]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hD_inner (star a) (star a), star_star]
    rw [h0] at hsum
    simp only [zero_apply, inner_zero_right, Finset.sum_const_zero] at hsum
    rw [← hsum, Complex.zero_re] at hd_S₁
    linarith
  have hD_comm : ∀ a : A, Commute D_op (ρ.L (inclusion hAM a)) := by
    refine commute_of_forall_unitary
      (ρ.L.toAlgHom.comp (inclusion hAM).toAlgHom) fun u ↦ ?_
    have hconj_eq : ρ.L (inclusion hAM u.1) * D_op * ρ.L (inclusion hAM (star u.1)) = D_op := by
      apply ContinuousLinearMap.ext; intro ξ
      refine ext_inner_left ℂ fun η ↦ ?_
      refine ρ.denseRange.induction ?_
        (isClosed_eq (continuous_id.inner continuous_const)
          (continuous_id.inner continuous_const)) η
      rintro _ ⟨z, rfl⟩
      refine ρ.denseRange.induction ?_
        (isClosed_eq (continuous_const.inner
          (ρ.L (inclusion hAM u.1) * D_op * ρ.L (inclusion hAM (star u.1))).continuous)
          (continuous_const.inner D_op.continuous)) ξ
      rintro _ ⟨w, rfl⟩
      change ⟪ρ.L z ρ.Ω,
        ρ.L (inclusion hAM u.1) (D_op (ρ.L (inclusion hAM (star u.1)) (ρ.L w ρ.Ω)))⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, ← mul_apply_eq_comp (ρ.L (star (inclusion hAM u.1))), ← map_mul,
        ← mul_apply_eq_comp (ρ.L (inclusion hAM (star u.1))), ← map_mul, hD_inner, hD_inner]
      have hconj_elem :
          conjSpanOp hτ ρ E hEτ hAM (star u) (BasicSpanOp.elem hτ ρ E hEτ z (star w)) =
          BasicSpanOp.elem hτ ρ E hEτ (star (inclusion hAM u.1) * z)
            (star (inclusion hAM (star u.1) * w)) := by
        apply BasicSpanOp.ext
        change ρ.L (inclusion hAM (star u.1)) * (ρ.L z * jonesProj ρ hBM * ρ.L (star w)) *
            ρ.L (inclusion hAM (star (star u.1))) =
          ρ.L (star (inclusion hAM u.1) * z) * jonesProj ρ hBM *
            ρ.L (star (inclusion hAM (star u.1) * w))
        rw [star_star, star_mul, map_star (inclusion hAM), star_star, map_mul ρ.L, map_mul ρ.L]
        simp only [mul_assoc]
      rw [← hconj_elem, ← conjL2_coe, ← (conjL2 hτ ρ E hEτ hAM u).inner_map_map, hd_inv u]
      have hcancel : conjL2 hτ ρ E hEτ hAM u (conjL2 hτ ρ E hEτ hAM (star u)
          (BasicSpanOp.elem hτ ρ E hEτ z (star w) : BasicL2 hτ ρ E hEτ)) =
          (BasicSpanOp.elem hτ ρ E hEτ z (star w) : BasicL2 hτ ρ E hEτ) := by
        rw [conjL2_coe, conjL2_coe, conjSpanOp_mul]
        congr 1
        apply BasicSpanOp.ext
        change ρ.L (inclusion hAM (u * star u).1) * _ *
          ρ.L (inclusion hAM (star (u * star u).1)) = _
        have h1 : (u * star u).1 = 1 := (Unitary.mem_iff.mp u.2).2
        rw [h1, star_one, map_one, map_one, one_mul, mul_one]
      rw [hcancel]
    have huR : inclusion hAM (star u.1) * inclusion hAM u.1 = 1 := by
      rw [← map_mul, (Unitary.mem_iff.mp u.2).1, map_one]
    change Commute D_op (ρ.L (inclusion hAM u.1))
    rw [Commute, SemiconjBy]
    calc D_op * ρ.L (inclusion hAM u.1)
        = (ρ.L (inclusion hAM u.1) * D_op * ρ.L (inclusion hAM (star u.1))) *
            ρ.L (inclusion hAM u.1) := by rw [hconj_eq]
      _ = ρ.L (inclusion hAM u.1) * D_op *
            (ρ.L (inclusion hAM (star u.1)) * ρ.L (inclusion hAM u.1)) := by
            simp only [mul_assoc]
      _ = ρ.L (inclusion hAM u.1) * D_op := by rw [← map_mul, huR, map_one, mul_one]
  have hD_tr : ∀ (n : ℕ) (U : Fin n → basicAlgebra ρ hBM) (q : Fin n → B),
      (∀ i, IsStarProjection (q i)) →
      (∀ i, (star (U i) * U i).1 = ρ.L (inclusion hBM (q i)) * jonesProj ρ hBM) →
      (∀ i j, i ≠ j → (U i * star (U i)) * (U j * star (U j)) = 0) →
      ∑ i : Fin n, (⟪(U i).1 ρ.Ω, D_op ((U i).1 ρ.Ω)⟫_ℂ).re ≤ C_tr :=
      fun n U q hq hsrc horth ↦ by
    let ψ : (K →WOT[ℂ] K) → ℝ := fun T ↦
      ∑ i : Fin n, (⟪(U i).1 ρ.Ω, ContinuousLinearMapWOT.toCLM T ((U i).1 ρ.Ω)⟫_ℂ).re
    have hψ_cont : Continuous ψ := by
      have hterm : ∀ i : Fin n, Continuous (fun T : K →WOT[ℂ] K ↦
          (⟪(U i).1 ρ.Ω, ContinuousLinearMapWOT.toCLM T ((U i).1 ρ.Ω)⟫_ℂ).re) := fun i ↦
        Complex.continuous_re.comp
          (ContinuousLinearMapWOT.continuous_inner_apply continuous_id ((U i).1 ρ.Ω)
            ((U i).1 ρ.Ω))
      have hsum : ∀ s : Finset (Fin n), Continuous (fun T : K →WOT[ℂ] K ↦
          ∑ i ∈ s, (⟪(U i).1 ρ.Ω, ContinuousLinearMapWOT.toCLM T ((U i).1 ρ.Ω)⟫_ℂ).re) :=
        fun s ↦ by
          refine Finset.induction_on s (by simpa using continuous_const) fun i s' hi ih ↦ ?_
          convert (hterm i).add ih using 1
          ext T
          exact Finset.sum_insert hi
      exact hsum Finset.univ
    have hcl_ψ : ClusterPt (ψ (ContinuousLinearMapWOT.ofCLM D_op))
        (Filter.map (fun m ↦ ψ (ContinuousLinearMapWOT.ofCLM (Xseq m).op)) atTop) := by
      have h := hcl.map hψ_cont.continuousAt tendsto_map
      rwa [Filter.map_map] at h
    by_contra hgt
    push Not at hgt
    have hfreq := mapClusterPt_iff_frequently.mp hcl_ψ (Set.Ioi C_tr) (isOpen_Ioi.mem_nhds hgt)
    obtain ⟨m, hm⟩ := hfreq.exists
    exact not_lt.mpr (hXseq_tr m n U q hq hsrc horth) hm
  exact ⟨⟨D_op, hD_mem⟩, Subtype.coe_le_coe.mp hD_pos, fun h ↦ hD_ne (congrArg Subtype.val h),
    hD_comm, hD_tr⟩

private lemma exists_intertwining_proj_of_basicOp {M A B : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (ρ : StandardRep M τ K)
    {hAM : A ≤ M} {hBM : B ≤ M}
    (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x)
    (D_el : basicAlgebra ρ hBM) (C_tr : ℝ)
    (hD_el_pos : 0 ≤ D_el) (hD_el_ne : D_el ≠ 0) (hC_tr_nn : 0 ≤ C_tr)
    (hD_comm : ∀ a : A, Commute D_el.1 (ρ.L (inclusion hAM a)))
    (hD_tr : ∀ (n : ℕ) (U : Fin n → basicAlgebra ρ hBM) (q : Fin n → B),
      (∀ i, IsStarProjection (q i)) →
      (∀ i, (star (U i) * U i).1 = ρ.L (inclusion hBM (q i)) * jonesProj ρ hBM) →
      (∀ i j, i ≠ j → (U i * star (U i)) * (U j * star (U j)) = 0) →
      ∑ i : Fin n, (⟪(U i).1 ρ.Ω, D_el.1 ((U i).1 ρ.Ω)⟫_ℂ).re ≤ C_tr) :
    ∃ (p : basicAlgebra ρ hBM) (C : ℝ),
      IsStarProjection p ∧ p ≠ 0 ∧ 0 ≤ C ∧
      (∀ a : A, Commute p.1 (ρ.L (inclusion hAM a))) ∧
      ∀ (n : ℕ) (U : Fin n → basicAlgebra ρ hBM) (q : Fin n → B),
        (∀ i, IsStarProjection (q i)) →
        (∀ i, (star (U i) * U i).1 = ρ.L (inclusion hBM (q i)) * jonesProj ρ hBM) →
        (∀ i, StarProjection.ProjLe (U i * star (U i)) p) →
        (∀ i j, i ≠ j → (U i * star (U i)) * (U j * star (U j)) = 0) →
        ∑ i : Fin n, (τ (inclusion hBM (q i))).re ≤ C := by
  let D_op : K →L[ℂ] K := D_el.1
  let δ : ℝ := ‖D_el‖ / 2
  have hδ : 0 < δ := half_pos (norm_pos_iff.mpr hD_el_ne)
  let p : basicAlgebra ρ hBM := spectralProjGt D_el hD_el_pos δ
  have hp : IsStarProjection p := isStarProjection_spectralProjGt D_el hD_el_pos δ
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hle1 : spectralProjLe D_el hD_el_pos δ = 1 := by
      have : 1 - spectralProjLe D_el hD_el_pos δ = 0 := hp0
      exact (sub_eq_zero.mp this).symm
    have hD_le : D_el ≤ (δ : ℂ) • (1 : basicAlgebra ρ hBM) := by
      have h := spectralProjLe_mul_le D_el hD_el_pos δ
      rwa [hle1, one_mul, mul_one] at h
    have hnorm_le : ‖D_el‖ ≤ δ := by
      have h := CStarAlgebra.norm_le_norm_of_le_of_nonneg hD_le hD_el_pos
      have h1 : ‖(1 : basicAlgebra ρ hBM)‖ ≤ 1 := by
        by_cases h0 : (1 : basicAlgebra ρ hBM) = 0
        · simp [h0]
        · have hsq := CStarRing.norm_star_mul_self (x := (1 : basicAlgebra ρ hBM))
          rw [star_one, one_mul] at hsq
          nlinarith [norm_nonneg (1 : basicAlgebra ρ hBM)]
      calc ‖D_el‖ ≤ ‖(δ : ℂ) • (1 : basicAlgebra ρ hBM)‖ := h
        _ = δ * ‖(1 : basicAlgebra ρ hBM)‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
        _ ≤ δ * 1 := by gcongr
        _ = δ := mul_one δ
    have hpos : 0 < ‖D_el‖ := norm_pos_iff.mpr hD_el_ne
    have hlt : ‖D_el‖ ≤ ‖D_el‖ / 2 := hnorm_le
    linarith
  have hp_comm : ∀ a : A, Commute p.1 (ρ.L (inclusion hAM a)) := fun a ↦ by
    let La : basicAlgebra ρ hBM :=
      ⟨ρ.L (inclusion hAM a), L_mem_basicAlgebra hτ ρ hBM (inclusion hAM a)⟩
    have hc : Commute La D_el := Subtype.ext (hD_comm a).symm
    have hcle := (commute_spectralProjLe_of_commute hD_el_pos hc δ).symm
    have hcp : Commute p La := (Commute.one_left La).sub_left hcle
    exact congrArg Subtype.val hcp
  refine ⟨p, C_tr / δ, hp, hp_ne, div_nonneg hC_tr_nn hδ.le, hp_comm,
    fun n U q hq hsrc hle horth ↦ ?_⟩
  rw [le_div_iff₀ hδ, mul_comm, Finset.mul_sum]
  have hD_low : (δ : ℂ) • p ≤ p * D_el * p := le_spectralProjGt_mul D_el hD_el_pos δ
  have hpi : ∀ i, IsPartialIsometry (U i) := fun i ↦ by
    refine isPartialIsometry_of_isStarProjection_star_mul_self ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · rw [MulMemClass.coe_mul, hsrc i]
      calc (ρ.L (inclusion hBM (q i)) * jonesProj ρ hBM) *
              (ρ.L (inclusion hBM (q i)) * jonesProj ρ hBM)
          = ρ.L (inclusion hBM (q i)) * (jonesProj ρ hBM * ρ.L (inclusion hBM (q i))) *
              jonesProj ρ hBM := by simp only [mul_assoc]
        _ = ρ.L (inclusion hBM (q i)) * (ρ.L (inclusion hBM (q i)) * jonesProj ρ hBM) *
              jonesProj ρ hBM := by rw [(commute_L_jonesProj ρ E hEτ (q i)).eq]
        _ = (ρ.L (inclusion hBM (q i)) * ρ.L (inclusion hBM (q i))) *
              (jonesProj ρ hBM * jonesProj ρ hBM) := by simp only [mul_assoc]
        _ = ρ.L (inclusion hBM (q i)) * jonesProj ρ hBM := by
              rw [← map_mul, ← map_mul, (hq i).isIdempotentElem.eq,
                (isStarProjection_jonesProj ρ hBM).isIdempotentElem.eq]
    · rw [StarMemClass.coe_star, hsrc i, star_mul,
        (isStarProjection_jonesProj ρ hBM).isSelfAdjoint.star_eq, ← map_star, ← map_star,
        (hq i).isSelfAdjoint.star_eq, (commute_L_jonesProj ρ E hEτ (q i)).eq]
  have hpU : ∀ i, p * U i = U i := fun i ↦ by
    calc p * U i = p * ((U i * star (U i)) * U i) := by rw [(hpi i).mul_star_mul_self]
      _ = (p * (U i * star (U i))) * U i := by simp only [mul_assoc]
      _ = (U i * star (U i)) * U i := by
            rw [(hle i).mul_eq_right (hpi i).isStarProjection_mul_star_self hp]
      _ = U i := (hpi i).mul_star_mul_self
  have hterm_le : ∀ i : Fin n,
      δ * (τ (inclusion hBM (q i))).re ≤ (⟪(U i).1 ρ.Ω, D_op ((U i).1 ρ.Ω)⟫_ℂ).re := by
    intro i
    have hτq : (τ (inclusion hBM (q i))).re = (⟪(U i).1 ρ.Ω, (U i).1 ρ.Ω⟫_ℂ).re := by
      have h1 : ⟪(U i).1 ρ.Ω, (U i).1 ρ.Ω⟫_ℂ = τ (inclusion hBM (q i)) := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          ← mul_apply_eq_comp]
        change ⟪ρ.Ω, (star (U i) * U i).1 ρ.Ω⟫_ℂ = _
        rw [hsrc i, mul_apply_eq_comp, jonesProj_apply_Ω]
        have h1 : ⟪ρ.Ω, ρ.L (inclusion hBM (q i)) ρ.Ω⟫_ℂ =
            ⟪ρ.L 1 ρ.Ω, ρ.L (inclusion hBM (q i)) ρ.Ω⟫_ℂ := by
          rw [ρ.L_one_apply_Ω]
        rw [h1, ρ.inner_eq, star_one, one_mul]
      exact (congrArg Complex.re h1).symm
    have hp_vec : p.1 ((U i).1 ρ.Ω) = (U i).1 ρ.Ω := by
      have h := DFunLike.congr_fun (congrArg Subtype.val (hpU i)) ρ.Ω
      simpa [mul_apply_eq_comp] using h
    have hdiff_pos : ((p * D_el * p - (δ : ℂ) • p).1).IsPositive :=
      ContinuousLinearMap.nonneg_iff_isPositive.mp
        (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hD_low))
    have hnn := (Complex.le_def.mp (hdiff_pos.inner_nonneg_right ((U i).1 ρ.Ω))).1
    have hl : ⟪(U i).1 ρ.Ω, (p * D_el * p).1 ((U i).1 ρ.Ω)⟫_ℂ =
        ⟪(U i).1 ρ.Ω, D_op ((U i).1 ρ.Ω)⟫_ℂ := by
      change ⟪(U i).1 ρ.Ω, p.1 (D_op (p.1 ((U i).1 ρ.Ω)))⟫_ℂ = _
      rw [hp_vec, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        show star p.1 = p.1 from congrArg Subtype.val hp.isSelfAdjoint.star_eq, hp_vec]
    have hr : ⟪(U i).1 ρ.Ω, ((δ : ℂ) • p).1 ((U i).1 ρ.Ω)⟫_ℂ =
        (δ : ℂ) * ⟪(U i).1 ρ.Ω, (U i).1 ρ.Ω⟫_ℂ := by
      change ⟪(U i).1 ρ.Ω, (δ : ℂ) • p.1 ((U i).1 ρ.Ω)⟫_ℂ = _
      rw [hp_vec, inner_smul_right]
    have hsub : ⟪(U i).1 ρ.Ω, (p * D_el * p - (δ : ℂ) • p).1 ((U i).1 ρ.Ω)⟫_ℂ =
        ⟪(U i).1 ρ.Ω, D_op ((U i).1 ρ.Ω)⟫_ℂ - (δ : ℂ) * ⟪(U i).1 ρ.Ω, (U i).1 ρ.Ω⟫_ℂ := by
      change ⟪(U i).1 ρ.Ω, (p * D_el * p).1 ((U i).1 ρ.Ω) - ((δ : ℂ) • p).1 ((U i).1 ρ.Ω)⟫_ℂ = _
      rw [inner_sub_right, hl, hr]
    rw [hsub, Complex.zero_re, Complex.sub_re, Complex.re_ofReal_mul] at hnn
    rw [hτq]
    linarith
  exact (Finset.sum_le_sum fun i _ ↦ hterm_le i).trans (hD_tr n U q hq hsrc horth)

/-- **Popa's intertwining projection theorem**: if `A ≺_M B` (`PopaIntertwinesIn hAM hBM τ E`),
then there exist a nonzero projection `p ∈ L(A)' ∩ R(B)'` and a constant `C ≥ 0` bounding
`∑ i, (τ (ι (q i))).re ≤ C` for every finite family of partial isometries `U i ∈ R(B)'` with
source `L(ι (q i)) e_B` and pairwise orthogonal ranges under `p`. -/
theorem exists_intertwining_proj_of_popaIntertwinesIn {M A B : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (huw : IsUltraweakNormLimit τ) (ρ : StandardRep M τ K)
    {hAM : A ≤ M} {hBM : B ≤ M}
    (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x)
    (hint : PopaIntertwinesIn hAM hBM τ E) :
    ∃ (p : basicAlgebra ρ hBM) (C : ℝ),
      IsStarProjection p ∧ p ≠ 0 ∧ 0 ≤ C ∧
      (∀ a : A, Commute p.1 (ρ.L (inclusion hAM a))) ∧
      ∀ (n : ℕ) (U : Fin n → basicAlgebra ρ hBM) (q : Fin n → B),
        (∀ i, IsStarProjection (q i)) →
        (∀ i, (star (U i) * U i).1 = ρ.L (inclusion hBM (q i)) * jonesProj ρ hBM) →
        (∀ i, StarProjection.ProjLe (U i * star (U i)) p) →
        (∀ i j, i ≠ j → (U i * star (U i)) * (U j * star (U j)) = 0) →
        ∑ i : Fin n, (τ (inclusion hBM (q i))).re ≤ C := by
  obtain ⟨F₁, δ₀, C₀, C_tr, d, Xseq, hδ₀, _, hC_tr_nn, hd_inv, hd_S₁, hXseq_tendsto,
    hXseq_norm, hXseq_pos, hXseq_sa, hXseq_tr⟩ :=
    exists_invariant_L2_of_popaIntertwinesIn hτ hfaith huw ρ E hEτ hint
  obtain ⟨D_el, hD_pos, hD_ne, hD_comm, hD_tr⟩ :=
    exists_basicOp_of_invariant_L2 hτ ρ E hEτ F₁ δ₀ C₀ C_tr d Xseq hδ₀ hd_inv hd_S₁
      hXseq_tendsto hXseq_norm hXseq_pos hXseq_sa hXseq_tr
  exact exists_intertwining_proj_of_basicOp hτ ρ E hEτ D_el C_tr hD_pos hD_ne hC_tr_nn
    hD_comm hD_tr

end PopaProjection

end VonNeumannAlgebra
