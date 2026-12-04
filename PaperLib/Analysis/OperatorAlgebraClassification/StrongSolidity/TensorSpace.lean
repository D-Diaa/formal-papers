module

public import PaperLib.Analysis.OperatorAlgebraClassification.StrongSolidity.CentralState
public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
public import PaperLib.Analysis.VonNeumannAlgebra.KaplanskyDensity

import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology

/-!
# Tensor Hilbert Spaces, Unitary Decompositions, Kaplansky Bounds, and Tracial Inequalities

This module supplies the general Hilbert-space and tracial operator-algebra tools used across the
Ozawa–Popa strong solidity proof:

- `lpCongrEquiv`, `lpProdEquiv`, `lpProdEquivLeft`, `lpProdEquivRight`: canonical unitary
  identifications for `ℓ²` product spaces;
- `tensorLeftOp`, `tensorRightOp`, `lpTensorVec`: left/right amplification operators and elementary
  tensor vectors on `ℓ²(A × B)`, with mutual commutativity and triple-product norm control;
- `exists_decomp_four_unitaries`: decomposition of any element of a concrete von Neumann algebra
  into four unitaries in the algebra with coefficient bound `‖c i‖ ≤ ‖x‖ / 2`;
- `kaplansky_sot_approx` and `kaplansky_unitBall_bound`: SOT and matrix-coefficient consequences of
  Kaplansky's density theorem;
- `tracial_mul_nonneg`, `tracial_powers_stormer`, and `tracial_posPart_bound`: abstract tracial
  Powers–Størmer inequality and positive-part control for tracial states on concrete von Neumann
  algebras.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace ENNReal

namespace VonNeumannAlgebra

/-! ### Coordinate Evaluation and Extensionality on `ℓ²` -/

theorem inner_lp_single_left {α : Type*} [DecidableEq α]
    (a : α) (ξ : lp (fun _ : α ↦ ℂ) 2) :
    ⟪lp.single 2 a (1 : ℂ), ξ⟫_ℂ = ξ a := by
  rw [lp.inner_eq_tsum, tsum_eq_single a]
  · rw [lp.single_apply_self, RCLike.inner_apply, map_one, mul_one]
  · intro b hb
    simp [lp.single_apply, hb]

theorem clm_ext_lp_single {α β : Type*} [DecidableEq α]
    {S T : lp (fun _ : α ↦ ℂ) 2 →L[ℂ] lp (fun _ : β ↦ ℂ) 2}
    (h : ∀ a : α, S (lp.single 2 a (1 : ℂ)) = T (lp.single 2 a (1 : ℂ))) :
    S = T := by
  rw [← sub_eq_zero]
  have hadj : (S - T).adjoint = 0 := by
    ext1 ξ
    apply Subtype.ext; funext a
    change ((S - T).adjoint ξ) a = 0
    rw [← inner_lp_single_left, ContinuousLinearMap.adjoint_inner_right,
      FunLike.coe_sub, Pi.sub_apply, h a, sub_self, inner_zero_left]
  simpa using congrArg ContinuousLinearMap.adjoint hadj

/-! ### Unitary Reindexing and Product Identifications on `ℓ²` -/

lemma memℓp_lpCongr {α β : Type*} (e : α ≃ β) (f : lp (fun _ : α ↦ ℂ) 2) :
    Memℓp (fun b : β ↦ f (e.symm b)) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
  have hf := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  rw [h2] at hf
  exact (e.symm.summable_iff (f := fun a : α ↦ ‖f a‖ ^ (2 : ℝ))).mpr hf

/-- Unitary reindexing $\ell^2(\alpha) \simeq \ell^2(\beta)$ induced by a bijection $e$. -/
noncomputable def lpCongrEquiv {α β : Type*} (e : α ≃ β) :
    lp (fun _ : α ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : β ↦ ℂ) 2 where
  toFun f := ⟨fun b ↦ f (e.symm b), memℓp_lpCongr e f⟩
  invFun g := ⟨fun a ↦ g (e a), memℓp_lpCongr e.symm g⟩
  left_inv f := Subtype.ext (funext fun a ↦ by simp)
  right_inv g := Subtype.ext (funext fun b ↦ by simp)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  norm_map' f := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    let g : lp (fun _ : β ↦ ℂ) 2 := ⟨fun b ↦ f (e.symm b), memℓp_lpCongr e f⟩
    change ‖g‖ = ‖f‖
    have hg_sum := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) g
    have hf_sum := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
    rw [h2] at hg_sum hf_sum
    have htsum : ∑' b : β, ‖g b‖ ^ (2 : ℝ) = ∑' a : α, ‖f a‖ ^ (2 : ℝ) :=
      e.symm.tsum_eq (fun a : α ↦ ‖f a‖ ^ (2 : ℝ))
    have hsq : ‖g‖ ^ (2 : ℕ) = ‖f‖ ^ (2 : ℕ) := by
      rw [← Real.rpow_two, hg_sum, htsum, ← hf_sum, Real.rpow_two]
    exact (sq_eq_sq₀ (norm_nonneg g) (norm_nonneg f)).mp hsq

@[simp] theorem lpCongrEquiv_apply {α β : Type*} (e : α ≃ β)
    (f : lp (fun _ : α ↦ ℂ) 2) (b : β) :
    lpCongrEquiv e f b = f (e.symm b) := rfl

@[simp] theorem lpCongrEquiv_symm_apply {α β : Type*} (e : α ≃ β)
    (g : lp (fun _ : β ↦ ℂ) 2) (a : α) :
    (lpCongrEquiv e).symm g a = g (e a) := rfl

lemma memℓp_lpProd_to {C A B : Type*} (e : C × A ≃ B)
    (f : lp (fun _ : C ↦ lp (fun _ : A ↦ ℂ) 2) 2) :
    Memℓp (fun b : B ↦ f (e.symm b).1 (e.symm b).2) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
  have hprod : Summable (fun p : C × A ↦ ‖f p.1 p.2‖ ^ (2 : ℝ)) := by
    rw [summable_prod_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    refine ⟨fun c ↦ ?_, ?_⟩
    · simpa [h2] using (lp.memℓp (f c)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    · have hf := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      rw [h2] at hf
      convert hf using 1; funext c
      have hc := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (f c)
      rw [h2] at hc; exact hc.symm
  refine (e.summable_iff (f := fun b : B ↦ ‖f (e.symm b).1 (e.symm b).2‖ ^ (2 : ℝ))).mp ?_
  refine hprod.congr fun p ↦ ?_
  change ‖f p.1 p.2‖ ^ (2 : ℝ) = ‖f (e.symm (e p)).1 (e.symm (e p)).2‖ ^ (2 : ℝ)
  rw [e.symm_apply_apply]

lemma memℓp_lpProd_inv_row {C A B : Type*} (e : C × A ≃ B)
    (ξ : lp (fun _ : B ↦ ℂ) 2) (c : C) :
    Memℓp (fun a : A ↦ ξ (e (c, a))) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
  have hξ : Summable (fun p : C × A ↦ ‖ξ (e p)‖ ^ (2 : ℝ)) := by
    have h0 := (lp.memℓp ξ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    rw [h2] at h0
    exact (e.summable_iff (f := fun b : B ↦ ‖ξ b‖ ^ (2 : ℝ))).mpr h0
  have hnn : ∀ p : C × A, 0 ≤ ‖ξ (e p)‖ ^ (2 : ℝ) := fun _ ↦
    Real.rpow_nonneg (norm_nonneg _) _
  exact ((summable_prod_of_nonneg hnn).mp hξ).1 c

lemma memℓp_lpProd_inv {C A B : Type*} (e : C × A ≃ B)
    (ξ : lp (fun _ : B ↦ ℂ) 2) :
    Memℓp (fun c : C ↦ (⟨fun a ↦ ξ (e (c, a)), memℓp_lpProd_inv_row e ξ c⟩ :
      lp (fun _ : A ↦ ℂ) 2)) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
  have hξ : Summable (fun p : C × A ↦ ‖ξ (e p)‖ ^ (2 : ℝ)) := by
    have h0 := (lp.memℓp ξ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    rw [h2] at h0
    exact (e.summable_iff (f := fun b : B ↦ ‖ξ b‖ ^ (2 : ℝ))).mpr h0
  have h2nd :=
    ((summable_prod_of_nonneg (fun _ : C × A ↦ Real.rpow_nonneg (norm_nonneg _) _)).mp hξ).2
  convert h2nd using 1; funext c
  have hc := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (⟨fun a ↦ ξ (e (c, a)), memℓp_lpProd_inv_row e ξ c⟩ : lp (fun _ : A ↦ ℂ) 2)
  rw [h2] at hc; exact hc

/-- Canonical unitary identification $\ell^2(C, \ell^2(A)) \simeq \ell^2(B)$ for
$C \times A \simeq B$. -/
noncomputable def lpProdEquiv {C A B : Type*} (e : C × A ≃ B) :
    lp (fun _ : C ↦ lp (fun _ : A ↦ ℂ) 2) 2 ≃ₗᵢ[ℂ] lp (fun _ : B ↦ ℂ) 2 where
  toFun f := ⟨fun b ↦ f (e.symm b).1 (e.symm b).2, memℓp_lpProd_to e f⟩
  invFun ξ :=
    ⟨fun c ↦ ⟨fun a ↦ ξ (e (c, a)), memℓp_lpProd_inv_row e ξ c⟩,
      memℓp_lpProd_inv e ξ⟩
  left_inv f := Subtype.ext (funext fun c ↦ Subtype.ext (funext fun a ↦ by
    change f (e.symm (e (c, a))).1 (e.symm (e (c, a))).2 = f c a
    rw [e.symm_apply_apply]))
  right_inv ξ := Subtype.ext (funext fun b ↦ by
    change ξ (e ((e.symm b).1, (e.symm b).2)) = ξ b
    rw [Prod.mk.eta, e.apply_symm_apply])
  map_add' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  norm_map' f := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    let g : lp (fun _ : B ↦ ℂ) 2 :=
      ⟨fun b ↦ f (e.symm b).1 (e.symm b).2, memℓp_lpProd_to e f⟩
    change ‖g‖ = ‖f‖
    have hg_sum := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) g
    have hf_sum := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
    rw [h2] at hg_sum hf_sum
    have hrow : ∀ c : C, Summable (fun a : A ↦ ‖f c a‖ ^ (2 : ℝ)) := fun c ↦ by
      simpa [h2] using (lp.memℓp (f c)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    have htsum_eq : ∑' x : B, ‖g x‖ ^ (2 : ℝ) = ∑' c : C, ‖f c‖ ^ (2 : ℝ) := by
      rw [← e.tsum_eq]
      have hfun : (fun p : C × A ↦ ‖g (e p)‖ ^ (2 : ℝ)) =
          fun p : C × A ↦ ‖f p.1 p.2‖ ^ (2 : ℝ) := by
        funext p; change ‖f (e.symm (e p)).1 (e.symm (e p)).2‖ ^ (2 : ℝ) = _
        rw [e.symm_apply_apply]
      rw [hfun]
      have hsp : Summable (fun p : C × A ↦ ‖f p.1 p.2‖ ^ (2 : ℝ)) := by
        rw [summable_prod_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
        refine ⟨hrow, ?_⟩
        have hf' := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        rw [h2] at hf'
        convert hf' using 1; funext c
        have hc := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (f c)
        rw [h2] at hc; exact hc.symm
      rw [hsp.tsum_prod' hrow]
      congr 1; funext c
      have hc := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (f c)
      rw [h2] at hc; exact hc.symm
    have hsq : ‖g‖ ^ (2 : ℕ) = ‖f‖ ^ (2 : ℕ) := by
      rw [← Real.rpow_two, hg_sum, htsum_eq, ← hf_sum, Real.rpow_two]
    exact (sq_eq_sq₀ (norm_nonneg g) (norm_nonneg f)).mp hsq

/-- Identification $\ell^2(B, \ell^2(A)) \simeq \ell^2(A \times B)$ for left tensor operators. -/
noncomputable def lpProdEquivLeft (A B : Type*) :
    lp (fun _ : B ↦ lp (fun _ : A ↦ ℂ) 2) 2 ≃ₗᵢ[ℂ] lp (fun _ : A × B ↦ ℂ) 2 :=
  lpProdEquiv (Equiv.prodComm B A)

/-- Identification $\ell^2(A, \ell^2(B)) \simeq \ell^2(A \times B)$ for right tensor operators. -/
noncomputable def lpProdEquivRight (A B : Type*) :
    lp (fun _ : A ↦ lp (fun _ : B ↦ ℂ) 2) 2 ≃ₗᵢ[ℂ] lp (fun _ : A × B ↦ ℂ) 2 :=
  lpProdEquiv (Equiv.refl (A × B))

@[simp] theorem lpProdEquivLeft_apply {A B : Type*}
    (f : lp (fun _ : B ↦ lp (fun _ : A ↦ ℂ) 2) 2) (p : A × B) :
    lpProdEquivLeft A B f p = f p.2 p.1 := rfl

@[simp] theorem lpProdEquivLeft_symm_apply {A B : Type*}
    (ξ : lp (fun _ : A × B ↦ ℂ) 2) (b : B) (a : A) :
    (lpProdEquivLeft A B).symm ξ b a = ξ (a, b) := rfl

@[simp] theorem lpProdEquivRight_apply {A B : Type*}
    (f : lp (fun _ : A ↦ lp (fun _ : B ↦ ℂ) 2) 2) (p : A × B) :
    lpProdEquivRight A B f p = f p.1 p.2 := rfl

@[simp] theorem lpProdEquivRight_symm_apply {A B : Type*}
    (ξ : lp (fun _ : A × B ↦ ℂ) 2) (a : A) (b : B) :
    (lpProdEquivRight A B).symm ξ a b = ξ (a, b) := rfl

/-! ### Left and Right Tensor Operators and Elementary Tensor Vectors -/

/-- Left tensor amplification $S \otimes 1_B$ on $\ell^2(A \times B)$. -/
noncomputable def tensorLeftOp {A : Type*} (B : Type*)
    (S : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) :
    lp (fun _ : A × B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A × B ↦ ℂ) 2 :=
  ((lpProdEquivLeft A B).toLinearIsometry.toContinuousLinearMap.comp
    (diagLpOp (ι := B) S)).comp
    (lpProdEquivLeft A B).symm.toLinearIsometry.toContinuousLinearMap

/-- Right tensor amplification $1_A \otimes T$ on $\ell^2(A \times B)$. -/
noncomputable def tensorRightOp (A : Type*) {B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : B ↦ ℂ) 2) :
    lp (fun _ : A × B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A × B ↦ ℂ) 2 :=
  ((lpProdEquivRight A B).toLinearIsometry.toContinuousLinearMap.comp
    (diagLpOp (ι := A) T)).comp
    (lpProdEquivRight A B).symm.toLinearIsometry.toContinuousLinearMap

theorem tensorRightOp_def (A : Type*) {B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : B ↦ ℂ) 2) :
    tensorRightOp A T =
      ((lpProdEquivRight A B).toLinearIsometry.toContinuousLinearMap.comp
        (diagLpOp (ι := A) T)).comp
        (lpProdEquivRight A B).symm.toLinearIsometry.toContinuousLinearMap := rfl

lemma memℓp_lpTensorVec {A B : Type*}
    (u : lp (fun _ : A ↦ ℂ) 2) (v : lp (fun _ : B ↦ ℂ) 2) :
    Memℓp (fun p : A × B ↦ u p.1 * v p.2) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
  rw [summable_prod_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  have hu : Summable (fun a : A ↦ ‖u a‖ ^ (2 : ℝ)) := by
    simpa [h2] using (lp.memℓp u).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hv : Summable (fun b : B ↦ ‖v b‖ ^ (2 : ℝ)) := by
    simpa [h2] using (lp.memℓp v).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hmul : ∀ a b,
      ‖u a * v b‖ ^ (2 : ℝ) = ‖u a‖ ^ (2 : ℝ) * ‖v b‖ ^ (2 : ℝ) := fun a b ↦ by
    rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  refine ⟨fun a ↦ ?_, ?_⟩
  · have hrow : (fun b : B ↦ ‖u a * v b‖ ^ (2 : ℝ)) =
        fun b : B ↦ ‖u a‖ ^ (2 : ℝ) * ‖v b‖ ^ (2 : ℝ) := funext (hmul a)
    rw [hrow]
    exact hv.mul_left (‖u a‖ ^ (2 : ℝ))
  · simp_rw [hmul, tsum_mul_left]
    exact hu.mul_right (∑' b : B, ‖v b‖ ^ (2 : ℝ))

/-- Elementary tensor vector $u \otimes v \in \ell^2(A \times B)$ defined by
$(u \otimes v)(a, b) = u(a) v(b)$. -/
noncomputable def lpTensorVec {A B : Type*}
    (u : lp (fun _ : A ↦ ℂ) 2) (v : lp (fun _ : B ↦ ℂ) 2) :
    lp (fun _ : A × B ↦ ℂ) 2 :=
  ⟨fun p ↦ u p.1 * v p.2, memℓp_lpTensorVec u v⟩

@[simp] theorem lpTensorVec_apply {A B : Type*}
    (u : lp (fun _ : A ↦ ℂ) 2) (v : lp (fun _ : B ↦ ℂ) 2) (p : A × B) :
    lpTensorVec u v p = u p.1 * v p.2 := rfl

theorem lpTensorVec_add_left {A B : Type*} (u₁ u₂ : lp (fun _ : A ↦ ℂ) 2)
    (v : lp (fun _ : B ↦ ℂ) 2) :
    lpTensorVec (u₁ + u₂) v = lpTensorVec u₁ v + lpTensorVec u₂ v := by
  ext p; simp [add_mul]

theorem lpTensorVec_add_right {A B : Type*} (u : lp (fun _ : A ↦ ℂ) 2)
    (v₁ v₂ : lp (fun _ : B ↦ ℂ) 2) :
    lpTensorVec u (v₁ + v₂) = lpTensorVec u v₁ + lpTensorVec u v₂ := by
  ext p; simp [mul_add]

theorem lpTensorVec_smul_left {A B : Type*} (c : ℂ) (u : lp (fun _ : A ↦ ℂ) 2)
    (v : lp (fun _ : B ↦ ℂ) 2) :
    lpTensorVec (c • u) v = c • lpTensorVec u v := by
  ext p; simp [mul_assoc]

theorem lpTensorVec_smul_right {A B : Type*} (c : ℂ) (u : lp (fun _ : A ↦ ℂ) 2)
    (v : lp (fun _ : B ↦ ℂ) 2) :
    lpTensorVec u (c • v) = c • lpTensorVec u v := by
  ext p; simp [mul_left_comm]

@[simp] theorem lpTensorVec_zero_left {A B : Type*} (v : lp (fun _ : B ↦ ℂ) 2) :
    lpTensorVec (0 : lp (fun _ : A ↦ ℂ) 2) v = 0 := by
  ext p; simp

@[simp] theorem lpTensorVec_zero_right {A B : Type*} (u : lp (fun _ : A ↦ ℂ) 2) :
    lpTensorVec u (0 : lp (fun _ : B ↦ ℂ) 2) = 0 := by
  ext p; simp

theorem lpTensorVec_single {A B : Type*} [DecidableEq A] [DecidableEq B] (a : A) (b : B) :
    lpTensorVec (lp.single 2 a (1 : ℂ)) (lp.single 2 b (1 : ℂ)) =
      lp.single 2 (a, b) (1 : ℂ) := by
  ext ⟨a', b'⟩
  rw [lpTensorVec_apply]
  by_cases ha : a' = a
  · subst ha
    by_cases hb : b' = b
    · subst hb; simp [lp.single_apply]
    · have hne : (a', b') ≠ (a', b) := fun h ↦ hb (Prod.mk.inj h).2
      simp [lp.single_apply, hb, hne]
  · have hne : (a', b') ≠ (a, b) := fun h ↦ ha (Prod.mk.inj h).1
    simp [lp.single_apply, ha, hne]

private lemma summable_norm_inner_lp {A : Type*} (u₁ u₂ : lp (fun _ : A ↦ ℂ) 2) :
    Summable (fun a : A ↦ ‖⟪u₁ a, u₂ a⟫_ℂ‖) := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h1 : Summable (fun a : A ↦ ‖u₁ a‖ ^ 2) := by
    have h0 := (lp.memℓp u₁).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simpa [h2, Real.rpow_two] using h0
  have h2' : Summable (fun a : A ↦ ‖u₂ a‖ ^ 2) := by
    have h0 := (lp.memℓp u₂).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simpa [h2, Real.rpow_two] using h0
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ ?_) (h1.add h2')
  have hsq : 0 ≤ (‖u₁ a‖ - ‖u₂ a‖) ^ 2 := sq_nonneg _
  have hin : ‖⟪u₁ a, u₂ a⟫_ℂ‖ = ‖u₁ a‖ * ‖u₂ a‖ := by
    rw [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm]
  rw [hin]; nlinarith

theorem inner_lpTensorVec {A B : Type*}
    (u₁ u₂ : lp (fun _ : A ↦ ℂ) 2) (v₁ v₂ : lp (fun _ : B ↦ ℂ) 2) :
    ⟪lpTensorVec u₁ v₁, lpTensorVec u₂ v₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hterm : (fun p : A × B ↦ ⟪lpTensorVec u₁ v₁ p, lpTensorVec u₂ v₂ p⟫_ℂ) =
      fun p : A × B ↦ ⟪u₁ p.1, u₂ p.1⟫_ℂ * ⟪v₁ p.2, v₂ p.2⟫_ℂ := by
    funext p
    simp only [lpTensorVec_apply, RCLike.inner_apply, map_mul]
    ring
  rw [hterm]
  have hu := summable_norm_inner_lp u₁ u₂
  have hv := summable_norm_inner_lp v₁ v₂
  have hprod_norm :
      Summable (fun p : A × B ↦ ‖⟪u₁ p.1, u₂ p.1⟫_ℂ * ⟪v₁ p.2, v₂ p.2⟫_ℂ‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    simp_rw [norm_mul]
    exact ⟨fun a ↦ hv.mul_left _, by simp_rw [tsum_mul_left]; exact hu.mul_right _⟩
  have hprod :
      Summable (fun p : A × B ↦ ⟪u₁ p.1, u₂ p.1⟫_ℂ * ⟪v₁ p.2, v₂ p.2⟫_ℂ) :=
    hprod_norm.of_norm
  have hrow :
      ∀ a : A, Summable (fun b : B ↦ ⟪u₁ a, u₂ a⟫_ℂ * ⟪v₁ b, v₂ b⟫_ℂ) :=
    fun a ↦ hv.of_norm.mul_left _
  rw [hprod.tsum_prod' hrow]
  simp_rw [tsum_mul_left, tsum_mul_right]

theorem norm_lpTensorVec {A B : Type*}
    (u : lp (fun _ : A ↦ ℂ) 2) (v : lp (fun _ : B ↦ ℂ) 2) :
    ‖lpTensorVec u v‖ = ‖u‖ * ‖v‖ := by
  have hsq : ‖lpTensorVec u v‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    have h1 := congrArg Complex.re (inner_lpTensorVec u u v v)
    simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re] at h1
    rw [h1]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

theorem tensorLeftOp_lpTensorVec {A B : Type*}
    (S : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2)
    (u : lp (fun _ : A ↦ ℂ) 2) (v : lp (fun _ : B ↦ ℂ) 2) :
    tensorLeftOp B S (lpTensorVec u v) = lpTensorVec (S u) v := by
  ext ⟨a, b⟩
  change S ((lpProdEquivLeft A B).symm (lpTensorVec u v) b) a = S u a * v b
  have hrow : (lpProdEquivLeft A B).symm (lpTensorVec u v) b = v b • u := by
    ext a'; change u a' * v b = v b * u a'; ring
  rw [hrow, map_smul]; change v b * S u a = S u a * v b; ring

theorem tensorRightOp_lpTensorVec {A B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : B ↦ ℂ) 2)
    (u : lp (fun _ : A ↦ ℂ) 2) (v : lp (fun _ : B ↦ ℂ) 2) :
    tensorRightOp A T (lpTensorVec u v) = lpTensorVec u (T v) := by
  ext ⟨a, b⟩
  change T ((lpProdEquivRight A B).symm (lpTensorVec u v) a) b = u a * T v b
  have hrow : (lpProdEquivRight A B).symm (lpTensorVec u v) a = u a • v := by
    ext b'; rfl
  rw [hrow, map_smul]; rfl

theorem tensorLeftOp_add {A : Type*} (B : Type*)
    (S₁ S₂ : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) :
    tensorLeftOp B (S₁ + S₂) = tensorLeftOp B S₁ + tensorLeftOp B S₂ := by
  ext1 ξ; simp [tensorLeftOp, diagLpOp_add]

theorem tensorLeftOp_smul {A : Type*} (B : Type*) (c : ℂ)
    (S : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) :
    tensorLeftOp B (c • S) = c • tensorLeftOp B S := by
  ext1 ξ; simp [tensorLeftOp, diagLpOp_smul]

@[simp] theorem tensorLeftOp_one {A : Type*} (B : Type*) :
    tensorLeftOp B (1 : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) = 1 := by
  let _ : DecidableEq A := Classical.decEq A
  let _ : DecidableEq B := Classical.decEq B
  apply clm_ext_lp_single; rintro ⟨a, b⟩
  rw [← lpTensorVec_single, tensorLeftOp_lpTensorVec]; simp

theorem tensorLeftOp_mul {A : Type*} (B : Type*)
    (S₁ S₂ : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) :
    tensorLeftOp B (S₁ * S₂) = tensorLeftOp B S₁ * tensorLeftOp B S₂ := by
  let _ : DecidableEq A := Classical.decEq A
  let _ : DecidableEq B := Classical.decEq B
  apply clm_ext_lp_single; rintro ⟨a, b⟩
  rw [← lpTensorVec_single, mul_apply_eq_comp, tensorLeftOp_lpTensorVec,
    tensorLeftOp_lpTensorVec, tensorLeftOp_lpTensorVec, mul_apply_eq_comp]

theorem tensorLeftOp_star {A : Type*} (B : Type*)
    (S : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) :
    star (tensorLeftOp B S) = tensorLeftOp B (star S) := by
  ext1 ξ; apply ext_inner_left ℂ; intro η
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  let U := lpProdEquivLeft A B
  change ⟪U (diagLpOp (ι := B) S (U.symm η)), ξ⟫_ℂ =
    ⟪η, U (diagLpOp (ι := B) (star S) (U.symm ξ))⟫_ℂ
  have h1 : ⟪U (diagLpOp (ι := B) S (U.symm η)), ξ⟫_ℂ =
      ⟪diagLpOp (ι := B) S (U.symm η), U.symm ξ⟫_ℂ := by
    conv_lhs => rw [← U.apply_symm_apply ξ]
    exact U.inner_map_map _ _
  have h2 : ⟪η, U (diagLpOp (ι := B) (star S) (U.symm ξ))⟫_ℂ =
      ⟪U.symm η, diagLpOp (ι := B) (star S) (U.symm ξ)⟫_ℂ := by
    conv_lhs => rw [← U.apply_symm_apply η]
    exact U.inner_map_map _ _
  rw [h1, h2, ← diagLpOp_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

theorem norm_tensorLeftOp_le {A : Type*} (B : Type*)
    (S : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) :
    ‖tensorLeftOp B S‖ ≤ ‖S‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun ξ ↦ ?_
  let U := lpProdEquivLeft A B
  change ‖U (diagLpOp (ι := B) S (U.symm ξ))‖ ≤ ‖S‖ * ‖ξ‖
  rw [U.norm_map]
  calc ‖diagLpOp (ι := B) S (U.symm ξ)‖
      ≤ ‖diagLpOp (ι := B) S‖ * ‖U.symm ξ‖ := (diagLpOp (ι := B) S).le_opNorm _
    _ ≤ ‖S‖ * ‖ξ‖ := by
        rw [U.symm.norm_map]
        have hdiag : ‖diagLpOp (ι := B) S‖ ≤ ‖S‖ :=
          LinearMap.mkContinuous_norm_le _ (norm_nonneg S) _
        exact mul_le_mul_of_nonneg_right hdiag (norm_nonneg ξ)

theorem tensorRightOp_add (A : Type*) {B : Type*}
    (T₁ T₂ : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : B ↦ ℂ) 2) :
    tensorRightOp A (T₁ + T₂) = tensorRightOp A T₁ + tensorRightOp A T₂ := by
  ext1 ξ; simp [tensorRightOp, diagLpOp_add]

theorem tensorRightOp_smul (A : Type*) {B : Type*} (c : ℂ)
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : B ↦ ℂ) 2) :
    tensorRightOp A (c • T) = c • tensorRightOp A T := by
  ext1 ξ; simp [tensorRightOp, diagLpOp_smul]

@[simp] theorem tensorRightOp_one (A : Type*) {B : Type*} :
    tensorRightOp A (1 : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : B ↦ ℂ) 2) = 1 := by
  let _ : DecidableEq A := Classical.decEq A
  let _ : DecidableEq B := Classical.decEq B
  apply clm_ext_lp_single; rintro ⟨a, b⟩
  rw [← lpTensorVec_single, tensorRightOp_lpTensorVec]; simp

theorem tensorRightOp_mul (A : Type*) {B : Type*}
    (T₁ T₂ : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : B ↦ ℂ) 2) :
    tensorRightOp A (T₁ * T₂) = tensorRightOp A T₁ * tensorRightOp A T₂ := by
  let _ : DecidableEq A := Classical.decEq A
  let _ : DecidableEq B := Classical.decEq B
  apply clm_ext_lp_single; rintro ⟨a, b⟩
  rw [← lpTensorVec_single, mul_apply_eq_comp, tensorRightOp_lpTensorVec,
    tensorRightOp_lpTensorVec, tensorRightOp_lpTensorVec, mul_apply_eq_comp]

theorem tensorRightOp_star (A : Type*) {B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : B ↦ ℂ) 2) :
    star (tensorRightOp A T) = tensorRightOp A (star T) := by
  ext1 ξ; apply ext_inner_left ℂ; intro η
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  let U := lpProdEquivRight A B
  change ⟪U (diagLpOp (ι := A) T (U.symm η)), ξ⟫_ℂ =
    ⟪η, U (diagLpOp (ι := A) (star T) (U.symm ξ))⟫_ℂ
  have h1 : ⟪U (diagLpOp (ι := A) T (U.symm η)), ξ⟫_ℂ =
      ⟪diagLpOp (ι := A) T (U.symm η), U.symm ξ⟫_ℂ := by
    conv_lhs => rw [← U.apply_symm_apply ξ]
    exact U.inner_map_map _ _
  have h2 : ⟪η, U (diagLpOp (ι := A) (star T) (U.symm ξ))⟫_ℂ =
      ⟪U.symm η, diagLpOp (ι := A) (star T) (U.symm ξ)⟫_ℂ := by
    conv_lhs => rw [← U.apply_symm_apply η]
    exact U.inner_map_map _ _
  rw [h1, h2, ← diagLpOp_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

theorem norm_tensorRightOp_le (A : Type*) {B : Type*}
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : B ↦ ℂ) 2) :
    ‖tensorRightOp A T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun ξ ↦ ?_
  let U := lpProdEquivRight A B
  change ‖U (diagLpOp (ι := A) T (U.symm ξ))‖ ≤ ‖T‖ * ‖ξ‖
  rw [U.norm_map]
  calc ‖diagLpOp (ι := A) T (U.symm ξ)‖
      ≤ ‖diagLpOp (ι := A) T‖ * ‖U.symm ξ‖ := (diagLpOp (ι := A) T).le_opNorm _
    _ ≤ ‖T‖ * ‖ξ‖ := by
        rw [U.symm.norm_map]
        have hdiag : ‖diagLpOp (ι := A) T‖ ≤ ‖T‖ :=
          LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _
        exact mul_le_mul_of_nonneg_right hdiag (norm_nonneg ξ)

theorem tensorLeftOp_comm_tensorRightOp {A B : Type*}
    (S : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2)
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : B ↦ ℂ) 2) :
    tensorLeftOp B S * tensorRightOp A T = tensorRightOp A T * tensorLeftOp B S := by
  let _ : DecidableEq A := Classical.decEq A
  let _ : DecidableEq B := Classical.decEq B
  apply clm_ext_lp_single; rintro ⟨a, b⟩
  rw [← lpTensorVec_single, mul_apply_eq_comp, mul_apply_eq_comp,
    tensorRightOp_lpTensorVec, tensorLeftOp_lpTensorVec,
    tensorLeftOp_lpTensorVec, tensorRightOp_lpTensorVec]

/-- Reordering $(A \times B) \times C \simeq (A \times C) \times B$ preserves operator norms of
sums of left-right tensor products, showing that tensoring by $1_B$ in the middle does not increase
the operator norm. -/
theorem norm_sum_tensorLeft_tensorRight_triple_le {A B C ι : Type*} (s : Finset ι)
    (x : ι → (lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2))
    (y : ι → (lp (fun _ : C ↦ ℂ) 2 →L[ℂ] lp (fun _ : C ↦ ℂ) 2)) :
    ‖∑ i ∈ s, tensorLeftOp C (tensorLeftOp B (x i)) * tensorRightOp (A × B) (y i)‖ ≤
      ‖∑ i ∈ s, tensorLeftOp C (x i) * tensorRightOp A (y i)‖ := by
  let _ : DecidableEq A := Classical.decEq A
  let _ : DecidableEq B := Classical.decEq B
  let _ : DecidableEq C := Classical.decEq C
  let e : (A × B) × C ≃ (A × C) × B :=
    { toFun := fun p ↦ ((p.1.1, p.2), p.1.2)
      invFun := fun q ↦ ((q.1.1, q.2), q.1.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let U := lpCongrEquiv e
  have hU_vec : ∀ (u : lp (fun _ : A ↦ ℂ) 2) (w : lp (fun _ : B ↦ ℂ) 2)
      (v : lp (fun _ : C ↦ ℂ) 2),
      U (lpTensorVec (lpTensorVec u w) v) = lpTensorVec (lpTensorVec u v) w := fun u w v ↦ by
    ext ⟨⟨a, c⟩, b⟩
    change u a * w b * v c = u a * v c * w b
    ring
  have hconj :
      (U.toLinearIsometry.toContinuousLinearMap.comp
        (∑ i ∈ s, tensorLeftOp C (tensorLeftOp B (x i)) * tensorRightOp (A × B) (y i))).comp
        U.symm.toLinearIsometry.toContinuousLinearMap =
        tensorLeftOp B (∑ i ∈ s, tensorLeftOp C (x i) * tensorRightOp A (y i)) := by
    apply clm_ext_lp_single; rintro ⟨⟨a, c⟩, b⟩
    have hpre : U.symm (lp.single 2 ((a, c), b) (1 : ℂ)) =
        lpTensorVec (lpTensorVec (lp.single 2 a 1) (lp.single 2 b 1)) (lp.single 2 c 1) := by
      apply U.injective
      rw [U.apply_symm_apply, hU_vec, lpTensorVec_single, lpTensorVec_single]
    change U ((∑ i ∈ s, tensorLeftOp C (tensorLeftOp B (x i)) * tensorRightOp (A × B) (y i))
        (U.symm (lp.single 2 ((a, c), b) 1))) =
      tensorLeftOp B (∑ i ∈ s, tensorLeftOp C (x i) * tensorRightOp A (y i))
        (lp.single 2 ((a, c), b) 1)
    rw [hpre, sum_apply, map_sum]
    have hrhs : lp.single 2 ((a, c), b) (1 : ℂ) =
        lpTensorVec (lpTensorVec (lp.single 2 a 1) (lp.single 2 c 1)) (lp.single 2 b 1) := by
      rw [lpTensorVec_single, lpTensorVec_single]
    rw [hrhs, tensorLeftOp_lpTensorVec, sum_apply]
    have hsum_vec : ∀ (t : Finset ι) (f : ι → lp (fun _ : A × C ↦ ℂ) 2),
        lpTensorVec (∑ i ∈ t, f i) (lp.single 2 b 1) =
          ∑ i ∈ t, lpTensorVec (f i) (lp.single 2 b 1) := by
      intro t f
      classical
      refine Finset.induction_on t ?_ ?_
      · simp
      · intro i t hi ih; rw [Finset.sum_insert hi, Finset.sum_insert hi, lpTensorVec_add_left, ih]
    rw [hsum_vec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp,
      tensorRightOp_lpTensorVec, tensorLeftOp_lpTensorVec, tensorLeftOp_lpTensorVec, hU_vec,
      tensorRightOp_lpTensorVec, tensorLeftOp_lpTensorVec]
  let LHS := ∑ i ∈ s, tensorLeftOp C (tensorLeftOp B (x i)) * tensorRightOp (A × B) (y i)
  let RHS := ∑ i ∈ s, tensorLeftOp C (x i) * tensorRightOp A (y i)
  have hnorm_eq : ‖LHS‖ ≤ ‖tensorLeftOp B RHS‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ ↦ ?_
    have h1 : ‖LHS ξ‖ = ‖U (LHS (U.symm (U ξ)))‖ := by
      rw [U.symm_apply_apply, U.norm_map]
    rw [h1]
    have h2 : U (LHS (U.symm (U ξ))) = tensorLeftOp B RHS (U ξ) := by
      have := DFunLike.congr_fun hconj (U ξ)
      simpa [LHS, RHS] using this
    rw [h2]
    exact ((tensorLeftOp B RHS).le_opNorm (U ξ)).trans (by rw [U.norm_map])
  exact hnorm_eq.trans (norm_tensorLeftOp_le B RHS)

/-! ### Unitary Decomposition in a Concrete von Neumann Algebra -/

private lemma star_mem_unitary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {u : H →L[ℂ] H}
    (hu : u ∈ unitary (H →L[ℂ] H)) :
    star u ∈ unitary (H →L[ℂ] H) := by
  rw [Unitary.mem_iff] at hu ⊢
  rw [star_star]
  exact ⟨hu.2, hu.1⟩

private lemma exists_decomp_two_unitaries_selfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {a : M} (ha_sa : IsSelfAdjoint a.1) (ha_norm : ‖a.1‖ ≤ 1) :
    ∃ u : M, u.1 ∈ unitary (H →L[ℂ] H) ∧
      a.1 = (2⁻¹ : ℂ) • u.1 + (2⁻¹ : ℂ) • (star u).1 := by
  let _ := CStarAlgebra.spectralOrder (A := H →L[ℂ] H)
  let _ := CStarAlgebra.spectralOrderedRing (A := H →L[ℂ] H)
  have h1sub : 0 ≤ (1 : H →L[ℂ] H) - a.1 ^ 2 := by
    rw [sub_nonneg, ← CStarAlgebra.norm_le_one_iff_of_nonneg (a.1 ^ 2), sq, ha_sa.norm_mul_self,
      sq_le_one_iff₀ (norm_nonneg _)]
    exact ha_norm
  have hsqrt_mem : CFC.sqrt ((1 : H →L[ℂ] H) - a.1 ^ 2) ∈ M := by
    rw [CFC.sqrt_eq_real_sqrt _ h1sub, cfcₙ_eq_cfc]
    exact M.cfc_mem Real.sqrt (sub_mem (one_mem M) (pow_mem a.2 2))
  let u : M := ⟨a.1 + Complex.I • CFC.sqrt ((1 : H →L[ℂ] H) - a.1 ^ 2),
    add_mem a.2 (SMulMemClass.smul_mem Complex.I hsqrt_mem)⟩
  have hu_unit : u.1 ∈ unitary (H →L[ℂ] H) :=
    ha_sa.self_add_I_smul_cfcSqrt_sub_sq_mem_unitary a.1 ha_norm
  have hsqrt_sa : IsSelfAdjoint (CFC.sqrt ((1 : H →L[ℂ] H) - a.1 ^ 2)) :=
    (CFC.sqrt_nonneg _).isSelfAdjoint
  have hstar_u : (star u).1 = a.1 - Complex.I • CFC.sqrt ((1 : H →L[ℂ] H) - a.1 ^ 2) := by
    change star (a.1 + Complex.I • CFC.sqrt ((1 : H →L[ℂ] H) - a.1 ^ 2)) = _
    rw [star_add, ha_sa.star_eq, star_smul, Complex.star_def, Complex.conj_I, hsqrt_sa.star_eq,
      neg_smul, ← sub_eq_add_neg]
  refine ⟨u, hu_unit, ?_⟩
  rw [hstar_u]
  change a.1 = (2⁻¹ : ℂ) • (a.1 + Complex.I • CFC.sqrt ((1 : H →L[ℂ] H) - a.1 ^ 2)) +
    (2⁻¹ : ℂ) • (a.1 - Complex.I • CFC.sqrt ((1 : H →L[ℂ] H) - a.1 ^ 2))
  rw [smul_add, smul_sub, add_add_sub_cancel, ← add_smul]
  norm_num

/-- Every element $x$ of a concrete von Neumann algebra $M$ is a linear combination of four
unitaries in $M$ with coefficients bounded by $\frac{1}{2}\|x\|$. -/
theorem exists_decomp_four_unitaries {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} (x : M) :
    ∃ (c : Fin 4 → ℂ) (u : Fin 4 → M),
      (∀ j, (u j).1 ∈ unitary (H →L[ℂ] H)) ∧
      (∀ j, ‖c j‖ ≤ ‖x.1‖ / 2) ∧
      x.1 = ∑ j, c j • (u j).1 := by
  by_cases hx : x.1 = 0
  · refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ one_mem (unitary _), fun _ ↦ by simp [hx], ?_⟩
    simp [hx]
  · have hnx : 0 < ‖x.1‖ := norm_pos_iff.mpr hx
    let r : ℝ := ‖x.1‖
    let inv2r : ℂ := ((2 * r)⁻¹ : ℝ)
    have hinv2r_conj : (starRingEnd ℂ) inv2r = inv2r := Complex.conj_ofReal _
    have hinv2r_norm : ‖inv2r‖ = (2 * r)⁻¹ := by
      simp only [inv2r, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (2 * r)⁻¹)]
    let a : M := ⟨inv2r • (x.1 + star x.1),
      SMulMemClass.smul_mem inv2r (add_mem x.2 (star_mem x.2))⟩
    let b : M := ⟨(-Complex.I * inv2r) • (x.1 - star x.1),
      SMulMemClass.smul_mem (-Complex.I * inv2r) (sub_mem x.2 (star_mem x.2))⟩
    have ha_sa : IsSelfAdjoint a.1 := by
      change star (inv2r • (x.1 + star x.1)) = inv2r • (x.1 + star x.1)
      rw [star_smul, star_add, star_star, add_comm, Complex.star_def, hinv2r_conj]
    have hb_sa : IsSelfAdjoint b.1 := by
      change star ((-Complex.I * inv2r) • (x.1 - star x.1)) =
        (-Complex.I * inv2r) • (x.1 - star x.1)
      rw [star_smul, star_sub, star_star, Complex.star_def, map_mul, map_neg, Complex.conj_I,
        neg_neg, hinv2r_conj, ← neg_sub x.1 (star x.1), smul_neg, ← neg_smul, neg_mul]
    have ha_norm : ‖a.1‖ ≤ 1 := by
      change ‖inv2r • (x.1 + star x.1)‖ ≤ 1
      rw [norm_smul, hinv2r_norm]
      have h1 : ‖x.1 + star x.1‖ ≤ 2 * r := by
        calc ‖x.1 + star x.1‖ ≤ ‖x.1‖ + ‖star x.1‖ := norm_add_le _ _
          _ = 2 * r := by rw [norm_star]; ring
      calc (2 * r)⁻¹ * ‖x.1 + star x.1‖ ≤ (2 * r)⁻¹ * (2 * r) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    have hb_norm : ‖b.1‖ ≤ 1 := by
      change ‖(-Complex.I * inv2r) • (x.1 - star x.1)‖ ≤ 1
      rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, hinv2r_norm]
      have h1 : ‖x.1 - star x.1‖ ≤ 2 * r := by
        calc ‖x.1 - star x.1‖ ≤ ‖x.1‖ + ‖star x.1‖ := norm_sub_le _ _
          _ = 2 * r := by rw [norm_star]; ring
      calc (2 * r)⁻¹ * ‖x.1 - star x.1‖ ≤ (2 * r)⁻¹ * (2 * r) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    obtain ⟨u₁, hu₁_u, hu₁_eq⟩ := exists_decomp_two_unitaries_selfAdjoint ha_sa ha_norm
    obtain ⟨u₂, hu₂_u, hu₂_eq⟩ := exists_decomp_two_unitaries_selfAdjoint hb_sa hb_norm
    have hrec : x.1 = (r : ℂ) • a.1 + ((r : ℂ) * Complex.I) • b.1 := by
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnx.ne'
      change x.1 = (r : ℂ) • (inv2r • (x.1 + star x.1)) +
        ((r : ℂ) * Complex.I) • ((-Complex.I * inv2r) • (x.1 - star x.1))
      rw [smul_smul, smul_smul]
      have hc1 : (r : ℂ) * inv2r = (2⁻¹ : ℂ) := by
        simp only [inv2r, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
        field_simp [hr0]
      have hc2 : (r : ℂ) * Complex.I * (-Complex.I * inv2r) = (2⁻¹ : ℂ) := by
        have hI : Complex.I * -Complex.I = 1 := by simp
        calc (r : ℂ) * Complex.I * (-Complex.I * inv2r)
            = (r : ℂ) * (Complex.I * -Complex.I) * inv2r := by ring
          _ = (r : ℂ) * inv2r := by rw [hI, mul_one]
          _ = (2⁻¹ : ℂ) := hc1
      rw [hc1, hc2, smul_add, smul_sub, add_add_sub_cancel, ← add_smul]
      norm_num
    let u : Fin 4 → M := ![u₁, star u₁, u₂, star u₂]
    let c : Fin 4 → ℂ :=
      ![(r : ℂ) * 2⁻¹, (r : ℂ) * 2⁻¹,
        (r : ℂ) * Complex.I * 2⁻¹, (r : ℂ) * Complex.I * 2⁻¹]
    refine ⟨c, u, ?_, ?_, ?_⟩
    · intro j
      fin_cases j
      · exact hu₁_u
      · exact star_mem_unitary hu₁_u
      · exact hu₂_u
      · exact star_mem_unitary hu₂_u
    · intro j
      fin_cases j <;> simp [c, r, div_eq_mul_inv]
    · rw [hrec, hu₁_eq, hu₂_eq]
      simp [Fin.sum_univ_four, c, u, smul_add, smul_smul, add_assoc]

/-! ### Kaplansky Unit-Ball SOT and Matrix-Coefficient Bounds -/

/-- Finite-vector SOT approximation on the closed unit ball from Kaplansky's density theorem. -/
theorem kaplansky_sot_approx {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : StarSubalgebra ℂ (H →L[ℂ] H))
    {T : H →L[ℂ] H} (hT : T ∈ (S : Set (H →L[ℂ] H)).centralizer.centralizer)
    (hT_norm : ‖T‖ ≤ 1) {k : ℕ} (ξ : Fin k → H) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ∈ S, ‖A‖ ≤ 1 ∧ ∀ i : Fin k, ‖A (ξ i) - T (ξ i)‖ < ε := by
  let q := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
  have hmem : q T ∈ closure (q '' ((S : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 1)) := by
    rw [S.closure_image_toPointwiseConvergenceCLM_inter_closedBall]
    exact ⟨T, ⟨hT, by rw [Metric.mem_closedBall, dist_zero_right]; exact hT_norm⟩, rfl⟩
  let U : Set (H →Lₚₜ[ℂ] H) :=
    ⋂ i : Fin k, {F : H →Lₚₜ[ℂ] H | ‖F (ξ i) - T (ξ i)‖ < ε}
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun i ↦
      isOpen_lt ((continuous_eval_const (ξ i)).sub continuous_const).norm continuous_const
  have hT_U : q T ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq]
    intro i; change ‖T (ξ i) - T (ξ i)‖ < ε; simpa using hε
  obtain ⟨_, hFU, A, ⟨hAS, hAball⟩, rfl⟩ := mem_closure_iff.mp hmem U hU_open hT_U
  rw [Metric.mem_closedBall, dist_zero_right] at hAball
  refine ⟨A, hAS, hAball, fun i ↦ ?_⟩
  exact Set.mem_iInter.mp hFU i

/-- Matrix-coefficient unit-ball bound transferred from a unital `⋆`-subalgebra $S$ to $S''$ via
Kaplansky's density theorem. -/
theorem kaplansky_unitBall_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (ξ η : H) (C : ℝ)
    (hS : ∀ A ∈ S, ‖A‖ ≤ 1 → ‖⟪ξ, A η⟫_ℂ‖ ≤ C) :
    ∀ T ∈ (S : Set (H →L[ℂ] H)).centralizer.centralizer,
      ‖T‖ ≤ 1 → ‖⟪ξ, T η⟫_ℂ‖ ≤ C := by
  intro T hT hT_norm
  by_contra hlt
  push Not at hlt
  set δ := ‖⟪ξ, T η⟫_ℂ‖ - C
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hε : 0 < δ / (‖ξ‖ + 1) := div_pos hδ (by positivity)
  obtain ⟨A, hAS, hAnorm, hAapprox⟩ :=
    kaplansky_sot_approx S hT hT_norm (fun _ : Fin 1 ↦ η) hε
  have hdiff : ‖⟪ξ, T η⟫_ℂ - ⟪ξ, A η⟫_ℂ‖ < δ := by
    rw [← inner_sub_right]
    calc ‖⟪ξ, T η - A η⟫_ℂ‖ ≤ ‖ξ‖ * ‖T η - A η‖ := norm_inner_le_norm _ _
      _ = ‖ξ‖ * ‖A η - T η‖ := by rw [norm_sub_rev]
      _ ≤ ‖ξ‖ * (δ / (‖ξ‖ + 1)) :=
          mul_le_mul_of_nonneg_left (hAapprox 0).le (norm_nonneg ξ)
      _ < (‖ξ‖ + 1) * (δ / (‖ξ‖ + 1)) := by
          have : ‖ξ‖ < ‖ξ‖ + 1 := lt_add_one _
          exact mul_lt_mul_of_pos_right this hε
      _ = δ := mul_div_cancel₀ δ (by positivity)
  have htri : ‖⟪ξ, T η⟫_ℂ‖ ≤ ‖⟪ξ, A η⟫_ℂ‖ + ‖⟪ξ, T η⟫_ℂ - ⟪ξ, A η⟫_ℂ‖ := by
    simpa using norm_add_le ⟪ξ, A η⟫_ℂ (⟪ξ, T η⟫_ℂ - ⟪ξ, A η⟫_ℂ)
  have hAC := hS A hAS hAnorm
  linarith

/-! ### Abstract Tracial Powers–Størmer and Positive-Part Inequalities -/

private lemma one_nonneg_clm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] :
    (0 : H →L[ℂ] H) ≤ 1 := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
  refine ⟨fun _ _ ↦ rfl, fun v ↦ ?_⟩
  change (0 : ℂ) ≤ ⟪v, v⟫_ℂ
  exact Complex.le_def.mpr ⟨by simpa using (inner_self_nonneg (𝕜 := ℂ) (x := v)),
    by simpa using (inner_self_im (𝕜 := ℂ) v).symm⟩

private lemma isSelfAdjoint_cfc_real {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (f : ℝ → ℝ) (a : H →L[ℂ] H) :
    IsSelfAdjoint (cfc f a) := by
  rw [IsSelfAdjoint, ← cfc_star]
  simp

private lemma cfc_posPart_sub_negPart {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {a : H →L[ℂ] H} (ha : IsSelfAdjoint a) :
    cfc (fun t : ℝ ↦ max t 0) a - cfc (fun t : ℝ ↦ max (-t) 0) a = a := by
  have hsub := cfc_sub (f := fun t : ℝ ↦ max t 0) (g := fun t : ℝ ↦ max (-t) 0) (a := a)
    (hf := (continuous_id.max continuous_const).continuousOn)
    (hg := (continuous_neg.max continuous_const).continuousOn)
  rw [← hsub]
  have hfun : (fun t : ℝ ↦ max t 0 - max (-t) 0) = fun t : ℝ ↦ t := by
    funext t; by_cases ht : 0 ≤ t
    · simp [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht)]
    · push Not at ht; simp [max_eq_right ht.le, max_eq_left (neg_nonneg.mpr ht.le)]
  rw [hfun, cfc_id' ℝ a (ha := ha)]

private lemma cfc_posPart_add_negPart {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (a : H →L[ℂ] H) :
    cfc (fun t : ℝ ↦ max t 0) a + cfc (fun t : ℝ ↦ max (-t) 0) a =
      cfc (fun t : ℝ ↦ |t|) a := by
  have hadd := cfc_add (f := fun t : ℝ ↦ max t 0) (g := fun t : ℝ ↦ max (-t) 0) (a := a)
    (hf := (continuous_id.max continuous_const).continuousOn)
    (hg := (continuous_neg.max continuous_const).continuousOn)
  rw [← hadd]
  congr 1; funext t; by_cases ht : 0 ≤ t
  · simp [abs_of_nonneg ht, max_eq_left ht, max_eq_right (neg_nonpos.mpr ht)]
  · push Not at ht; simp [abs_of_neg ht, max_eq_right ht.le, max_eq_left (neg_nonneg.mpr ht.le)]

private lemma norm_cfc_unit_approx_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {x : H →L[ℂ] H} (hx_sa : IsSelfAdjoint x)
    {ε : ℝ} (hε : 0 < ε) :
    ‖cfc (fun t : ℝ ↦ t / Real.sqrt (t ^ 2 + ε ^ 2)) x‖ ≤ 1 := by
  let f : ℝ → ℝ := fun t ↦ t / Real.sqrt (t ^ 2 + ε ^ 2)
  have hden : ∀ t : ℝ, 0 < Real.sqrt (t ^ 2 + ε ^ 2) := fun t ↦
    Real.sqrt_pos.mpr (by positivity)
  have hf_cont : Continuous f :=
    continuous_id.div (Continuous.sqrt ((continuous_pow 2).add continuous_const))
      fun t ↦ (hden t).ne'
  have hf_abs : ∀ t : ℝ, |f t| ≤ 1 := fun t ↦ by
    dsimp [f]
    rw [abs_div, abs_of_pos (hden t), div_le_one (hden t), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hsq_le : 0 ≤ (1 : H →L[ℂ] H) - cfc f x * cfc f x := by
    have hmul : (1 : H →L[ℂ] H) - cfc f x * cfc f x =
        cfc (fun t : ℝ ↦ 1 - f t * f t) x := by
      have h1 := cfc_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun t : ℝ ↦ f t * f t) (a := x)
        (hf := continuousOn_const) (hg := (hf_cont.mul hf_cont).continuousOn)
      have h2 := cfc_mul (f := f) (g := f) (a := x)
        (hf := hf_cont.continuousOn) (hg := hf_cont.continuousOn)
      rw [h1, h2, cfc_const (r := (1 : ℝ)) (a := x) (ha := hx_sa), map_one]
    rw [hmul]
    exact cfc_nonneg fun t _ ↦ by
      have h1 := hf_abs t
      have h2 : f t * f t = |f t| ^ 2 := by rw [sq_abs, sq]
      rw [h2]; nlinarith [abs_nonneg (f t)]
  have hsa : IsSelfAdjoint (cfc f x) := isSelfAdjoint_cfc_real f x
  have hsq_nonneg : 0 ≤ cfc f x * cfc f x := by
    have h1 : cfc f x * cfc f x = star (cfc f x) * (1 : H →L[ℂ] H) * cfc f x := by
      rw [hsa.star_eq, mul_one]
    rw [h1]
    exact star_mul_mul_nonneg one_nonneg_clm
  have hnsq : ‖cfc f x * cfc f x‖ ≤ 1 :=
    opNorm_le_of_nonneg_of_le_smul_one zero_le_one hsq_nonneg (by simpa using hsq_le)
  rw [hsa.norm_mul_self] at hnsq
  nlinarith [norm_nonneg (cfc f x)]

private lemma cfc_abs_sub_unit_approx_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {a : H →L[ℂ] H} (ha : IsSelfAdjoint a)
    {ε : ℝ} (hε : 0 < ε) :
    0 ≤ (ε : ℂ) • (1 : H →L[ℂ] H) -
      (cfc (fun t : ℝ ↦ |t|) a -
        cfc (fun t : ℝ ↦ t / Real.sqrt (t ^ 2 + ε ^ 2)) a * a) := by
  let f : ℝ → ℝ := fun t ↦ t / Real.sqrt (t ^ 2 + ε ^ 2)
  have hf_cont : Continuous f :=
    continuous_id.div (Continuous.sqrt ((continuous_pow 2).add continuous_const))
      fun t ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hfa : cfc f a * a = cfc (fun t : ℝ ↦ f t * t) a := by
    have hm := cfc_mul (f := f) (g := fun t : ℝ ↦ t) (a := a)
      (hf := hf_cont.continuousOn) (hg := continuousOn_id)
    rw [hm, cfc_id' ℝ a (ha := ha)]
  have hsub1 : cfc (fun t : ℝ ↦ |t|) a - cfc (fun t : ℝ ↦ f t * t) a =
      cfc (fun t : ℝ ↦ |t| - f t * t) a :=
    (cfc_sub (f := fun t : ℝ ↦ |t|) (g := fun t : ℝ ↦ f t * t) (a := a)
      (hf := continuous_abs.continuousOn)
      (hg := (hf_cont.mul continuous_id).continuousOn)).symm
  have hconst : (ε : ℂ) • (1 : H →L[ℂ] H) = cfc (fun _ : ℝ ↦ ε) a := by
    rw [cfc_const (r := ε) (a := a), Algebra.algebraMap_eq_smul_one]; rfl
  have hsub2 : cfc (fun _ : ℝ ↦ ε) a - cfc (fun t : ℝ ↦ |t| - f t * t) a =
      cfc (fun t : ℝ ↦ ε - (|t| - f t * t)) a :=
    (cfc_sub (f := fun _ : ℝ ↦ ε) (g := fun t : ℝ ↦ |t| - f t * t) (a := a)
      (hf := continuousOn_const)
      (hg := (continuous_abs.sub (hf_cont.mul continuous_id)).continuousOn)).symm
  rw [hfa, hsub1, hconst, hsub2]
  refine cfc_nonneg fun t _ ↦ ?_
  have hden : 0 < Real.sqrt (t ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (t ^ 2 + ε ^ 2) ≤ |t| + ε := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [sq_abs t, abs_nonneg t]⟩
  have hle_abs : |t| ≤ Real.sqrt (t ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hft : |t| - f t * t = |t| * (1 - |t| / Real.sqrt (t ^ 2 + ε ^ 2)) := by
    dsimp [f]
    have : t / Real.sqrt (t ^ 2 + ε ^ 2) * t = |t| * |t| / Real.sqrt (t ^ 2 + ε ^ 2) := by
      rw [div_mul_eq_mul_div, ← sq, ← sq_abs, sq]
    rw [this]; ring
  have hbound : |t| - f t * t ≤ Real.sqrt (t ^ 2 + ε ^ 2) - |t| := by
    rw [hft]
    have h1 : 1 - |t| / Real.sqrt (t ^ 2 + ε ^ 2) =
        (Real.sqrt (t ^ 2 + ε ^ 2) - |t|) / Real.sqrt (t ^ 2 + ε ^ 2) := by
      field_simp [hden.ne']
    rw [h1, mul_div_assoc', div_le_iff₀ hden]
    nlinarith
  linarith

/-- For a positive tracial linear functional $\tau$ on a concrete von Neumann algebra $M$, the
product of two positive elements has nonnegative trace. -/
theorem tracial_mul_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {τ : M →ₗ[ℂ] ℂ} (hτ_pos : ∀ a : M, 0 ≤ a.1 → 0 ≤ τ a)
    (hτ_tr : ∀ a b : M, τ (a * b) = τ (b * a))
    {p q : M} (hp : 0 ≤ p.1) (hq : 0 ≤ q.1) :
    0 ≤ τ (p * q) := by
  let sp : M := ⟨cfc Real.sqrt p.1, M.cfc_mem Real.sqrt p.2⟩
  have hsp_sa : IsSelfAdjoint sp.1 := isSelfAdjoint_cfc_real Real.sqrt p.1
  have hsp_sq : sp * sp = p := by
    apply Subtype.ext
    change cfc Real.sqrt p.1 * cfc Real.sqrt p.1 = p.1
    rw [← cfc_mul (f := Real.sqrt) (g := Real.sqrt) (a := p.1)
      (hf := Real.continuous_sqrt.continuousOn) (hg := Real.continuous_sqrt.continuousOn)]
    have hcongr :
        cfc (fun t : ℝ ↦ Real.sqrt t * Real.sqrt t) p.1 = cfc (fun t : ℝ ↦ t) p.1 :=
      cfc_congr fun t ht ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hp ht)
    rw [hcongr, cfc_id' ℝ p.1 (ha := hp.isSelfAdjoint)]
  have hrew : τ (p * q) = τ (star sp * q * sp) := by
    have hst : star sp = sp := Subtype.ext hsp_sa.star_eq
    calc τ (p * q) = τ (sp * (sp * q)) := by rw [← hsp_sq, mul_assoc]
      _ = τ ((sp * q) * sp) := hτ_tr sp (sp * q)
      _ = τ (star sp * q * sp) := by rw [hst]
  rw [hrew]
  exact hτ_pos (star sp * q * sp) (star_mul_mul_nonneg hq)

/-- **Abstract tracial Powers–Størmer inequality:** for a tracial state $\tau$ on a concrete von
Neumann algebra $M$ and positive elements $a, b \in M$, if $\mathrm{Re}\tau(u(a - b)) \le C$
for all contractions $u \in M$, then $\mathrm{Re}\tau((a^{1/2} - b^{1/2})^2) \le C$. -/
theorem tracial_powers_stormer {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {τ : M →ₗ[ℂ] ℂ} (hτ_pos : ∀ a : M, 0 ≤ a.1 → 0 ≤ τ a)
    (hτ_tr : ∀ a b : M, τ (a * b) = τ (b * a))
    {a b : M} (ha : 0 ≤ a.1) (hb : 0 ≤ b.1) {C : ℝ}
    (hC : ∀ u : M, ‖u.1‖ ≤ 1 → (τ (u * (a - b))).re ≤ C) :
    let sa : M := ⟨cfc Real.sqrt a.1, M.cfc_mem Real.sqrt a.2⟩
    let sb : M := ⟨cfc Real.sqrt b.1, M.cfc_mem Real.sqrt b.2⟩
    (τ ((sa - sb) * (sa - sb))).re ≤ C := by
  intro sa sb
  have hsa_pos : 0 ≤ sa.1 := cfc_nonneg fun t _ ↦ Real.sqrt_nonneg t
  have hsb_pos : 0 ≤ sb.1 := cfc_nonneg fun t _ ↦ Real.sqrt_nonneg t
  have hsa_sq : sa * sa = a := by
    apply Subtype.ext
    change cfc Real.sqrt a.1 * cfc Real.sqrt a.1 = a.1
    rw [← cfc_mul (f := Real.sqrt) (g := Real.sqrt) (a := a.1)
      (hf := Real.continuous_sqrt.continuousOn) (hg := Real.continuous_sqrt.continuousOn)]
    have hcongr :
        cfc (fun t : ℝ ↦ Real.sqrt t * Real.sqrt t) a.1 = cfc (fun t : ℝ ↦ t) a.1 :=
      cfc_congr fun t ht ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg ha ht)
    rw [hcongr, cfc_id' ℝ a.1 (ha := ha.isSelfAdjoint)]
  have hsb_sq : sb * sb = b := by
    apply Subtype.ext
    change cfc Real.sqrt b.1 * cfc Real.sqrt b.1 = b.1
    rw [← cfc_mul (f := Real.sqrt) (g := Real.sqrt) (a := b.1)
      (hf := Real.continuous_sqrt.continuousOn) (hg := Real.continuous_sqrt.continuousOn)]
    have hcongr :
        cfc (fun t : ℝ ↦ Real.sqrt t * Real.sqrt t) b.1 = cfc (fun t : ℝ ↦ t) b.1 :=
      cfc_congr fun t ht ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hb ht)
    rw [hcongr, cfc_id' ℝ b.1 (ha := hb.isSelfAdjoint)]
  let x : M := sa - sb
  let y : M := sa + sb
  have hx_sa : IsSelfAdjoint x.1 := hsa_pos.isSelfAdjoint.sub hsb_pos.isSelfAdjoint
  have hy_pos : 0 ≤ y.1 := add_nonneg hsa_pos hsb_pos
  have hy_sub_x : 0 ≤ (y - x).1 := by
    have : (y - x).1 = sb.1 + sb.1 := by
      change (sa.1 + sb.1) - (sa.1 - sb.1) = sb.1 + sb.1; abel
    rw [this]; exact add_nonneg hsb_pos hsb_pos
  have hy_add_x : 0 ≤ (y + x).1 := by
    have : (y + x).1 = sa.1 + sa.1 := by
      change (sa.1 + sb.1) + (sa.1 - sb.1) = sa.1 + sa.1; abel
    rw [this]; exact add_nonneg hsa_pos hsa_pos
  let xp : M := ⟨cfc (fun t : ℝ ↦ max t 0) x.1, M.cfc_mem _ x.2⟩
  let xm : M := ⟨cfc (fun t : ℝ ↦ max (-t) 0) x.1, M.cfc_mem _ x.2⟩
  have hxp_pos : 0 ≤ xp.1 := cfc_nonneg fun t _ ↦ le_max_right t 0
  have hxm_pos : 0 ≤ xm.1 := cfc_nonneg fun t _ ↦ le_max_right (-t) 0
  have hx_decomp : xp - xm = x := Subtype.ext (cfc_posPart_sub_negPart hx_sa)
  have habs_eq : (xp + xm).1 = cfc (fun t : ℝ ↦ |t|) x.1 := cfc_posPart_add_negPart x.1
  have hxx_le : (τ (x * x)).re ≤ (τ ((xp + xm) * y)).re := by
    have h1 : 0 ≤ (τ (xp * (y - x))).re := by
      simpa using (Complex.le_def.mp (tracial_mul_nonneg hτ_pos hτ_tr hxp_pos hy_sub_x)).1
    have h2 : 0 ≤ (τ (xm * (y + x))).re := by
      simpa using (Complex.le_def.mp (tracial_mul_nonneg hτ_pos hτ_tr hxm_pos hy_add_x)).1
    have hsum : (xp + xm) * y - x * x = xp * (y - x) + xm * (y + x) := by
      calc (xp + xm) * y - x * x = (xp + xm) * y - (xp - xm) * x := by rw [hx_decomp]
        _ = xp * (y - x) + xm * (y + x) := by noncomm_ring
    have hre : ((τ ((xp + xm) * y)).re - (τ (x * x)).re) =
        (τ (xp * (y - x))).re + (τ (xm * (y + x))).re := by
      rw [← Complex.sub_re, ← map_sub, hsum, map_add, Complex.add_re]
    linarith
  have hτy_nonneg : 0 ≤ (τ y).re := by
    simpa using (Complex.le_def.mp (hτ_pos y hy_pos)).1
  have hstep : ∀ ε > 0, (τ (x * x)).re ≤ C + ε * (τ y).re := fun ε hε ↦ by
    let f : ℝ → ℝ := fun t ↦ t / Real.sqrt (t ^ 2 + ε ^ 2)
    have hf_cont : Continuous f :=
      continuous_id.div (Continuous.sqrt ((continuous_pow 2).add continuous_const))
        fun t ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    let u : M := ⟨cfc f x.1, M.cfc_mem f x.2⟩
    have hu_norm : ‖u.1‖ ≤ 1 := norm_cfc_unit_approx_le_one hx_sa hε
    have hu_comm : u * x = x * u := by
      apply Subtype.ext
      change cfc f x.1 * x.1 = x.1 * cfc f x.1
      have h1 := cfc_mul (f := f) (g := fun t : ℝ ↦ t) (a := x.1)
        (hf := hf_cont.continuousOn) (hg := continuousOn_id)
      have h2 := cfc_mul (f := fun t : ℝ ↦ t) (g := f) (a := x.1)
        (hf := continuousOn_id) (hg := hf_cont.continuousOn)
      rw [cfc_id' ℝ x.1 (ha := hx_sa)] at h1 h2
      rw [← h1, ← h2]
      congr 1; funext t; ring
    have htrace_u : τ (u * (a - b)) = τ ((u * x) * y) := by
      have h2ab : (2 : ℂ) • (a - b) = x * y + y * x := by
        have : x * y + y * x = (sa * sa - sb * sb) + (sa * sa - sb * sb) := by
          dsimp [x, y]; noncomm_ring
        rw [this, hsa_sq, hsb_sq, two_smul]
      have h2t : (2 : ℂ) * τ (u * (a - b)) = (2 : ℂ) * τ ((u * x) * y) := by
        calc (2 : ℂ) * τ (u * (a - b))
            = τ (u * ((2 : ℂ) • (a - b))) := by rw [mul_smul_comm, map_smul, smul_eq_mul]
          _ = τ (u * (x * y) + u * (y * x)) := by rw [h2ab, mul_add]
          _ = τ ((u * x) * y) + τ (x * (u * y)) := by
              rw [map_add, mul_assoc, ← mul_assoc u y x, hτ_tr (u * y) x]
          _ = τ ((u * x) * y) + τ ((u * x) * y) := by
              rw [← mul_assoc x u y, ← hu_comm]
          _ = (2 : ℂ) * τ ((u * x) * y) := by ring
      exact mul_left_cancel₀ two_ne_zero h2t
    have herr_nonneg : 0 ≤ ((ε : ℂ) • (1 : M) - ((xp + xm) - u * x)).1 := by
      change 0 ≤ (ε : ℂ) • (1 : H →L[ℂ] H) - ((xp + xm).1 - cfc f x.1 * x.1)
      rw [habs_eq]
      exact cfc_abs_sub_unit_approx_le hx_sa hε
    have hdiff_le : (τ (((xp + xm) - u * x) * y)).re ≤ ε * (τ y).re := by
      have hpos : 0 ≤ (τ (((ε : ℂ) • (1 : M) - ((xp + xm) - u * x)) * y)).re := by
        simpa using (Complex.le_def.mp
          (tracial_mul_nonneg hτ_pos hτ_tr herr_nonneg hy_pos)).1
      rw [sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, Complex.sub_re,
        smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        at hpos
      linarith
    have hsplit : (τ ((xp + xm) * y)).re =
        (τ ((u * x) * y)).re + (τ (((xp + xm) - u * x) * y)).re := by
      rw [← Complex.add_re, ← map_add, ← add_mul, add_sub_cancel]
    have hCu := hC u hu_norm
    rw [htrace_u] at hCu
    linarith
  by_contra hlt
  push Not at hlt
  set η := (τ (x * x)).re - C
  have hη : 0 < η := sub_pos.mpr hlt
  have hε : 0 < η / (2 * ((τ y).re + 1)) := div_pos hη (by positivity)
  have h1 := hstep (η / (2 * ((τ y).re + 1))) hε
  have h2 : η / (2 * ((τ y).re + 1)) * (τ y).re < η / 2 := by
    have : (τ y).re < (τ y).re + 1 := lt_add_one _
    calc η / (2 * ((τ y).re + 1)) * (τ y).re
        < η / (2 * ((τ y).re + 1)) * ((τ y).re + 1) := mul_lt_mul_of_pos_left this hε
      _ = η / 2 := by field_simp [show (τ y).re + 1 ≠ 0 by positivity]
  linarith

/-- **Positive-part control under a tracial state:** if $h \in M$ is self-adjoint with
$\mathrm{Re}\tau(h) = 1$ and $\mathrm{Re}\tau(zh) \le 1 + \delta$ for all contractions
$z \in M$, then the positive and negative parts $h_+, h_-$ satisfy
$\mathrm{Re}\tau(h_-) \le \delta / 2$, $1 \le \mathrm{Re}\tau(h_+) \le 1 + \delta / 2$,
and $\|\tau(z(h_+ - h))\| \le (\delta / 2)\|z\|$ for every $z \in M$. -/
theorem tracial_posPart_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {τ : M →ₗ[ℂ] ℂ} (hτ_pos : ∀ a : M, 0 ≤ a.1 → 0 ≤ τ a) (hτ_one : τ 1 = 1)
    (hτ_tr : ∀ a b : M, τ (a * b) = τ (b * a))
    {h : M} (hh_sa : IsSelfAdjoint h.1) (hh_tr : (τ h).re = 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbound : ∀ z : M, ‖z.1‖ ≤ 1 → (τ (z * h)).re ≤ 1 + δ) :
    let hp : M := ⟨cfc (fun t : ℝ ↦ max t 0) h.1, M.cfc_mem _ h.2⟩
    let hm : M := ⟨cfc (fun t : ℝ ↦ max (-t) 0) h.1, M.cfc_mem _ h.2⟩
    h = hp - hm ∧ 0 ≤ hp.1 ∧ 0 ≤ hm.1 ∧
      (τ hm).re ≤ δ / 2 ∧
      1 ≤ (τ hp).re ∧ (τ hp).re ≤ 1 + δ / 2 ∧
      ∀ z : M, ‖τ (z * (hp - h))‖ ≤ (δ / 2) * ‖z.1‖ := by
  intro hp hm
  have hhp_pos : 0 ≤ hp.1 := cfc_nonneg fun t _ ↦ le_max_right t 0
  have hhm_pos : 0 ≤ hm.1 := cfc_nonneg fun t _ ↦ le_max_right (-t) 0
  have hh_eq : h = hp - hm := (Subtype.ext (cfc_posPart_sub_negPart hh_sa)).symm
  have habs_eq : (hp + hm).1 = cfc (fun t : ℝ ↦ |t|) h.1 := cfc_posPart_add_negPart h.1
  have habs_le : (τ (hp + hm)).re ≤ 1 + δ := by
    have hstep : ∀ ε > 0, (τ (hp + hm)).re ≤ 1 + δ + ε := fun ε hε ↦ by
      let f : ℝ → ℝ := fun t ↦ t / Real.sqrt (t ^ 2 + ε ^ 2)
      let u : M := ⟨cfc f h.1, M.cfc_mem f h.2⟩
      have hu_norm : ‖u.1‖ ≤ 1 := norm_cfc_unit_approx_le_one hh_sa hε
      have herr : 0 ≤ ((ε : ℂ) • (1 : M) - ((hp + hm) - u * h)).1 := by
        change 0 ≤ (ε : ℂ) • (1 : H →L[ℂ] H) - ((hp + hm).1 - cfc f h.1 * h.1)
        rw [habs_eq]
        exact cfc_abs_sub_unit_approx_le hh_sa hε
      have hpos : 0 ≤ (τ ((ε : ℂ) • (1 : M) - ((hp + hm) - u * h))).re := by
        simpa using (Complex.le_def.mp (hτ_pos _ herr)).1
      rw [map_sub, map_smul, hτ_one, smul_eq_mul, mul_one, map_sub, Complex.sub_re,
        Complex.ofReal_re, Complex.sub_re] at hpos
      have hbu := hbound u hu_norm
      linarith
    by_contra hlt
    push Not at hlt
    have := hstep (((τ (hp + hm)).re - (1 + δ)) / 2) (by linarith)
    linarith
  have hsub_tr : (τ hp).re - (τ hm).re = 1 := by
    rw [← Complex.sub_re, ← map_sub, ← hh_eq, hh_tr]
  have hadd_tr : (τ hp).re + (τ hm).re ≤ 1 + δ := by
    rw [← Complex.add_re, ← map_add]; exact habs_le
  have hhm_nonneg : 0 ≤ (τ hm).re := by
    simpa using (Complex.le_def.mp (hτ_pos hm hhm_pos)).1
  have hhm_le : (τ hm).re ≤ δ / 2 := by linarith
  have hhp_ge : 1 ≤ (τ hp).re := by linarith
  have hhp_le : (τ hp).re ≤ 1 + δ / 2 := by linarith
  refine ⟨hh_eq, hhp_pos, hhm_pos, hhm_le, hhp_ge, hhp_le, fun z ↦ ?_⟩
  have hdiff : hp - h = hm := by rw [hh_eq]; abel
  rw [hdiff]
  let sm : M := ⟨cfc Real.sqrt hm.1, M.cfc_mem Real.sqrt hm.2⟩
  have hsm_sa : IsSelfAdjoint sm.1 := isSelfAdjoint_cfc_real Real.sqrt hm.1
  have hsm_sq : sm * sm = hm := by
    apply Subtype.ext
    change cfc Real.sqrt hm.1 * cfc Real.sqrt hm.1 = hm.1
    rw [← cfc_mul (f := Real.sqrt) (g := Real.sqrt) (a := hm.1)
      (hf := Real.continuous_sqrt.continuousOn) (hg := Real.continuous_sqrt.continuousOn)]
    have hcongr :
        cfc (fun t : ℝ ↦ Real.sqrt t * Real.sqrt t) hm.1 = cfc (fun t : ℝ ↦ t) hm.1 :=
      cfc_congr fun t ht ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hhm_pos ht)
    rw [hcongr, cfc_id' ℝ hm.1 (ha := hhm_pos.isSelfAdjoint)]
  have hcs_sq : ‖τ (z * hm)‖ ^ 2 ≤ (τ (sm * (star z * z) * sm)).re * (τ hm).re := by
    let c0 : ℂ := τ (z * hm)
    let A0 : ℝ := (τ (sm * (star z * z) * sm)).re
    let B0 : ℝ := (τ hm).re
    have hsm_star : star sm = sm := Subtype.ext hsm_sa.star_eq
    have hhm_star : star hm = hm := Subtype.ext hhm_pos.isSelfAdjoint.star_eq
    have hτ_conj : ∀ a : M, τ (star a) = star (τ a) := fun a ↦ by
      have ha_eq : ∀ b : M, IsSelfAdjoint b.1 → (τ b).im = 0 := fun b hb ↦ by
        let bp : M := ⟨cfc (fun t : ℝ ↦ max t 0) b.1, M.cfc_mem _ b.2⟩
        let bm : M := ⟨cfc (fun t : ℝ ↦ max (-t) 0) b.1, M.cfc_mem _ b.2⟩
        have hb_eq : b = bp - bm := (Subtype.ext (cfc_posPart_sub_negPart hb)).symm
        have hp0 : 0 ≤ bp.1 := cfc_nonneg fun t _ ↦ le_max_right t 0
        have hm0 : 0 ≤ bm.1 := cfc_nonneg fun t _ ↦ le_max_right (-t) 0
        have hp_im : (τ bp).im = 0 := by
          simpa using (Complex.le_def.mp (hτ_pos bp hp0)).2.symm
        have hm_im : (τ bm).im = 0 := by
          simpa using (Complex.le_def.mp (hτ_pos bm hm0)).2.symm
        rw [hb_eq, map_sub, Complex.sub_im, hp_im, hm_im, sub_zero]
      let a1 : M := a + star a
      let a2 : M := (-Complex.I) • (a - star a)
      have h1 : (τ a1).im = 0 := ha_eq a1 (by
        change star (a.1 + star a.1) = a.1 + star a.1
        rw [star_add, star_star, add_comm])
      have h2 : (τ a2).im = 0 := ha_eq a2 (by
        change star ((-Complex.I) • (a.1 - star a.1)) = (-Complex.I) • (a.1 - star a.1)
        rw [star_smul, star_sub, star_star, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
          ← neg_sub a.1 (star a.1), smul_neg, ← neg_smul])
      simp only [a1, a2, map_add, map_sub, map_smul, smul_eq_mul, Complex.add_im, Complex.mul_im,
        Complex.neg_re, Complex.I_re, neg_zero, Complex.neg_im, Complex.I_im, zero_mul,
        Complex.sub_re, Complex.sub_im, neg_one_mul, zero_add] at h1 h2
      apply Complex.ext
      · change (τ (star a)).re = (τ a).re; linarith
      · change (τ (star a)).im = -(τ a).im; linarith
    have hA : (τ (z * sm * star (z * sm))).re = A0 := by
      change (τ (z * sm * star (z * sm))).re = (τ (sm * (star z * z) * sm)).re
      congr 1
      calc τ (z * sm * star (z * sm))
          = τ (star (z * sm) * (z * sm)) := hτ_tr _ _
        _ = τ (sm * (star z * z) * sm) := by
            rw [star_mul, hsm_star]; congr 1
    have hquad : ∀ t : ℝ,
        0 ≤ A0 + 2 * ‖c0‖ ^ 2 * t + (‖c0‖ ^ 2 * B0) * t ^ 2 := fun t ↦ by
      let w : M := z * sm + (t : ℂ) • (c0 • sm)
      have hw_pos : 0 ≤ (w * star w).1 := by
        change 0 ≤ w.1 * star w.1
        have : w.1 * star w.1 = star (star w.1) * (1 : H →L[ℂ] H) * star w.1 := by
          rw [star_star, mul_one]
        rw [this]
        exact star_mul_mul_nonneg one_nonneg_clm
      have ht : 0 ≤ (τ (w * star w)).re := by
        simpa using (Complex.le_def.mp (hτ_pos (w * star w) hw_pos)).1
      have hexp : w * star w =
          z * sm * star (z * sm) +
          ((t : ℂ) * star c0) • (z * hm) +
          ((t : ℂ) * c0) • star (z * hm) +
          ((t : ℂ) ^ 2 * (c0 * star c0)) • hm := by
        dsimp only [w]
        rw [star_add, star_smul, star_smul, hsm_star,
          show star (t : ℂ) = (t : ℂ) from Complex.conj_ofReal t, add_mul, mul_add, mul_add]
        have h1 : z * sm * ((t : ℂ) • (star c0 • sm)) =
            ((t : ℂ) * star c0) • (z * hm) := by
          rw [mul_smul_comm, mul_smul_comm, smul_smul, mul_assoc, hsm_sq]
        have h2 : (t : ℂ) • (c0 • sm) * star (z * sm) =
            ((t : ℂ) * c0) • star (z * hm) := by
          rw [smul_mul_assoc, smul_mul_assoc, smul_smul, star_mul, hsm_star, ← mul_assoc,
            hsm_sq, star_mul, hhm_star]
        have h3 : (t : ℂ) • (c0 • sm) * ((t : ℂ) • (star c0 • sm)) =
            ((t : ℂ) ^ 2 * (c0 * star c0)) • hm := by
          rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_smul, smul_smul,
            smul_smul, hsm_sq]
          congr 1; ring
        rw [h1, h2, h3]; abel
      rw [hexp, map_add, map_add, map_add, map_smul, map_smul, map_smul, hτ_conj (z * hm)] at ht
      simp only [Complex.add_re, smul_eq_mul] at ht
      rw [hA] at ht
      have hcc : c0 * star c0 = ((‖c0‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hcc' : star c0 * c0 = ((‖c0‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, hcc]
      have hre1 : ((t : ℂ) * star c0 * c0).re = ‖c0‖ ^ 2 * t := by
        rw [mul_assoc, hcc', ← Complex.ofReal_mul, Complex.ofReal_re]; ring
      have hre2 : ((t : ℂ) * c0 * star c0).re = ‖c0‖ ^ 2 * t := by
        rw [mul_assoc, hcc, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
      have hre3 : ((t : ℂ) ^ 2 * (c0 * star c0) * τ hm).re = (‖c0‖ ^ 2 * B0) * t ^ 2 := by
        rw [hcc, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        change t ^ 2 * ‖c0‖ ^ 2 * B0 = _; ring
      change 0 ≤ A0 + ((t : ℂ) * star c0 * c0).re + ((t : ℂ) * c0 * star c0).re +
        ((t : ℂ) ^ 2 * (c0 * star c0) * τ hm).re at ht
      rw [hre1, hre2, hre3] at ht
      linarith
    by_cases hc0 : ‖c0‖ = 0
    · change ‖c0‖ ^ 2 ≤ A0 * B0
      have hA0_nonneg : 0 ≤ A0 := by simpa using hquad 0
      rw [hc0, zero_pow two_ne_zero]; exact mul_nonneg hA0_nonneg hhm_nonneg
    · have hc0_pos : 0 < ‖c0‖ := lt_of_le_of_ne (norm_nonneg c0) (Ne.symm hc0)
      by_cases hB0 : B0 = 0
      · have hlin : ∀ t : ℝ, 0 ≤ A0 + 2 * ‖c0‖ ^ 2 * t := fun t ↦ by
          have := hquad t; rw [hB0] at this; simpa using this
        have h1 := hlin (-(A0 + 1) / (2 * ‖c0‖ ^ 2))
        have h2 : 2 * ‖c0‖ ^ 2 * (-(A0 + 1) / (2 * ‖c0‖ ^ 2)) = -(A0 + 1) :=
          mul_div_cancel₀ _ (by positivity)
        linarith
      · have hB0_pos : 0 < B0 := lt_of_le_of_ne hhm_nonneg (Ne.symm hB0)
        have hmin := hquad (-(1 / B0))
        have hcalc : A0 + 2 * ‖c0‖ ^ 2 * -(1 / B0) + ‖c0‖ ^ 2 * B0 * (-(1 / B0)) ^ 2 =
            A0 - ‖c0‖ ^ 2 / B0 := by
          field_simp [hB0]; ring
        rw [hcalc] at hmin
        change ‖c0‖ ^ 2 ≤ A0 * B0
        have : ‖c0‖ ^ 2 / B0 ≤ A0 := by linarith
        rwa [div_le_iff₀ hB0_pos] at this
  have hbound_sm : (τ (sm * (star z * z) * sm)).re ≤ ‖z.1‖ ^ 2 * (τ hm).re := by
    have hzz : 0 ≤ ((‖z.1‖ ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) - star z.1 * z.1 := by
      have hsa : IsSelfAdjoint (star z.1 * z.1) := by
        change star (star z.1 * z.1) = _; rw [star_mul, star_star]
      have h1 := selfAdjoint_opNorm_smul_one_sub_nonneg hsa.star_eq
      rwa [CStarRing.norm_star_mul_self, ← sq] at h1
    have hsm_zz : 0 ≤ ((‖z.1‖ ^ 2 : ℝ) : ℂ) • hm.1 - (sm * (star z * z) * sm).1 := by
      have heq : ((‖z.1‖ ^ 2 : ℝ) : ℂ) • hm.1 - (sm * (star z * z) * sm).1 =
          star sm.1 *
            (((‖z.1‖ ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) - star z.1 * z.1) * sm.1 := by
        rw [hsm_sa.star_eq, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
        have hsq1 : sm.1 * sm.1 = hm.1 := congrArg Subtype.val hsm_sq
        rw [hsq1]; rfl
      rw [heq]; exact star_mul_mul_nonneg hzz
    have hpos : 0 ≤ (τ (((‖z.1‖ ^ 2 : ℝ) : ℂ) • hm - sm * (star z * z) * sm)).re := by
      simpa using (Complex.le_def.mp
        (hτ_pos (((‖z.1‖ ^ 2 : ℝ) : ℂ) • hm - sm * (star z * z) * sm) hsm_zz)).1
    rw [map_sub, map_smul, Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hpos
    linarith
  have hsq : ‖τ (z * hm)‖ ^ 2 ≤ (δ / 2 * ‖z.1‖) ^ 2 := by
    calc ‖τ (z * hm)‖ ^ 2 ≤ (τ (sm * (star z * z) * sm)).re * (τ hm).re := hcs_sq
      _ ≤ (‖z.1‖ ^ 2 * (τ hm).re) * (τ hm).re :=
          mul_le_mul_of_nonneg_right hbound_sm hhm_nonneg
      _ = ((τ hm).re * ‖z.1‖) ^ 2 := by ring
      _ ≤ (δ / 2 * ‖z.1‖) ^ 2 := by
          exact pow_le_pow_left₀ (mul_nonneg hhm_nonneg (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hhm_le (norm_nonneg _)) 2
  nlinarith [norm_nonneg (τ (z * hm)), mul_nonneg (by linarith : 0 ≤ δ / 2) (norm_nonneg z.1)]

end VonNeumannAlgebra
