module

public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.Analysis.Distribution.TestFunction.ExtDeriv

import TauCeti.Analysis.Calculus.DifferentialForm.Basic

/-!
# Coordinate-Free `(p, q)`-Bidegree Projections, Conjugation, and Test-Form `∂`/`∂̄`

Coordinate-free slot-level and `(p, q)`-bidegree projections and complex conjugation on
continuous alternating forms `V [⋀^Fin k]→L[ℝ] ℂ` over a complex normed space `V`, lifted to
test forms `𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)` together with the Dolbeault operators `∂` and `∂̄`.

## Main declarations

* **Slot-level bidegree projections**: `Complex.slotBidegreeProjCLM`,
  `Complex.slotBidegreeProjCLM_apply`, `Complex.norm_slotBidegreeProjCLM_apply_le`,
  `Complex.slotBidegreeProjCLM_comp_perm`, `Complex.slotBidegreeProjCLM_update_smul`,
  `Complex.sum_slotBidegreeProjCLM`, `Complex.slotBidegreeProjCLM_bidegreeProjCLM`,
  `Complex.slotBidegreeProjCLM_alternatizeUncurryFin`.
* **Pointwise bidegree projections and conjugation**: `Complex.bidegreeProjCLM`,
  `Complex.bidegreeProjCLM_apply_eq_sum_slotBidegreeProjCLM`,
  `Complex.bidegreeProjCLM_eq_zero_of_add_ne`, `Complex.sum_bidegreeProjCLM`,
  `Complex.bidegreeProjCLM_bidegreeProjCLM`, `Complex.bidegreeProjCLM_idem`,
  `Complex.IsPureBidegreeForm`, `Complex.isPureBidegreeForm_fderiv`, `Complex.conjFormCLM`,
  `Complex.conjFormCLM_bidegreeProjCLM`, `Complex.exists_isPureBidegreeForm_complex`,
  `Complex.exists_not_isPureBidegreeForm_complex`.
* **Test-form projections, `∂`, `∂̄`, and conjugation**: `Complex.testFormBidegreeProjCLM`,
  `Complex.testFormConjCLM`, `Complex.testFormDelCLM`, `Complex.testFormDbarCLM`,
  `Complex.testFormDelCLM_add_testFormDbarCLM`, `Complex.testFormDelCLM_testFormDelCLM`,
  `Complex.testFormDbarCLM_testFormDbarCLM`, `Complex.testFormDelCLM_dbar_add_dbar_del`,
  `Complex.testFormConjCLM_testFormDelCLM`, `Complex.testFormConjCLM_testFormDbarCLM`.
-/

public section

open ComplexConjugate Finset TopologicalSpace
open scoped Distributions

namespace Complex

/-! ### Coordinate-Free `(p, q)`-Bidegree Projection and Conjugation -/

section PointwiseBidegree

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private lemma eq_zero_of_eq_neg {z : ℂ} (h : z = -z) : z = 0 := by
  have h2 : (2 : ℂ) * z = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private def slotWeight {k : ℕ} (S : Finset (Fin k)) (r : Fin k) (b : Bool) : ℂ :=
  if b then (if r ∈ S then -I else I) else 1

private def slotVec (b : Bool) (v : V) : V :=
  if b then I • v else v

private noncomputable def slotVecCLM (b : Bool) : V →L[ℝ] V :=
  if b then (I • ContinuousLinearMap.id ℝ V) else ContinuousLinearMap.id ℝ V

private lemma slotVecCLM_apply (b : Bool) (v : V) : slotVecCLM b v = slotVec b v := by
  cases b <;> rfl

private lemma norm_slotVec (b : Bool) (v : V) : ‖slotVec b v‖ = ‖v‖ := by
  cases b <;> simp [slotVec, norm_smul]

private lemma norm_slotWeight {k : ℕ} (S : Finset (Fin k)) (r : Fin k) (b : Bool) :
    ‖slotWeight S r b‖ = 1 := by
  cases b <;> by_cases hr : r ∈ S <;> simp [slotWeight, hr]

private noncomputable def slotProjMLM {k : ℕ} (S : Finset (Fin k)) (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ V) ℂ :=
  (2 : ℂ)⁻¹ ^ k • ∑ ε : Fin k → Bool,
    (∏ r : Fin k, slotWeight S r (ε r)) •
      α.toContinuousMultilinearMap.compContinuousLinearMap (fun r ↦ slotVecCLM (ε r))

private lemma slotProjMLM_apply {k : ℕ} (S : Finset (Fin k)) (α : V [⋀^Fin k]→L[ℝ] ℂ)
    (v : Fin k → V) :
    slotProjMLM S α v =
      (2 : ℂ)⁻¹ ^ k * ∑ ε : Fin k → Bool,
        (∏ r : Fin k, slotWeight S r (ε r)) * α (fun r ↦ slotVec (ε r) (v r)) := by
  simp only [slotProjMLM, smul_apply, sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, slotVecCLM_apply, smul_eq_mul]
  rfl

private lemma norm_slotProjMLM_apply_le {k : ℕ} (S : Finset (Fin k)) (α : V [⋀^Fin k]→L[ℝ] ℂ)
    (v : Fin k → V) : ‖slotProjMLM S α v‖ ≤ ‖α‖ * ∏ r : Fin k, ‖v r‖ := by
  rw [slotProjMLM_apply, norm_mul, norm_pow, norm_inv, Complex.norm_ofNat]
  calc
    (2 : ℝ)⁻¹ ^ k * ‖∑ ε : Fin k → Bool,
        (∏ r : Fin k, slotWeight S r (ε r)) * α (fun r ↦ slotVec (ε r) (v r))‖
      ≤ (2 : ℝ)⁻¹ ^ k * ∑ ε : Fin k → Bool,
          ‖(∏ r : Fin k, slotWeight S r (ε r)) * α (fun r ↦ slotVec (ε r) (v r))‖ := by
        gcongr; exact norm_sum_le _ _
    _ ≤ (2 : ℝ)⁻¹ ^ k * ∑ _ε : Fin k → Bool, (‖α‖ * ∏ r : Fin k, ‖v r‖) := by
        gcongr with ε
        rw [norm_mul, norm_prod]
        simp only [norm_slotWeight, Finset.prod_const_one, one_mul]
        simpa [norm_slotVec] using α.le_opNorm (fun r ↦ slotVec (ε r) (v r))
    _ = ‖α‖ * ∏ r : Fin k, ‖v r‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
          Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]

private lemma slotProjMLM_add {k : ℕ} (S : Finset (Fin k)) (α β : V [⋀^Fin k]→L[ℝ] ℂ)
    (v : Fin k → V) : slotProjMLM S (α + β) v = slotProjMLM S α v + slotProjMLM S β v := by
  simp only [slotProjMLM_apply, ContinuousAlternatingMap.add_apply, mul_add,
    Finset.sum_add_distrib]

private lemma slotProjMLM_smul {k : ℕ} (S : Finset (Fin k)) (c : ℂ) (α : V [⋀^Fin k]→L[ℝ] ℂ)
    (v : Fin k → V) : slotProjMLM S (c • α) v = c * slotProjMLM S α v := by
  simp only [slotProjMLM_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma slotProjMLM_comp_perm {k : ℕ} (S : Finset (Fin k)) (α : V [⋀^Fin k]→L[ℝ] ℂ)
    (σ : Equiv.Perm (Fin k)) (v : Fin k → V) :
    slotProjMLM S α (v ∘ σ) =
      (Equiv.Perm.sign σ : ℂ) * slotProjMLM (S.map σ.toEmbedding) α v := by
  rw [slotProjMLM_apply, slotProjMLM_apply]
  have hreindex :
      (∑ ε : Fin k → Bool,
          (∏ r : Fin k, slotWeight S r (ε r)) * α (fun r ↦ slotVec (ε r) ((v ∘ σ) r))) =
        ∑ ε : Fin k → Bool,
          (∏ r : Fin k, slotWeight (S.map σ.toEmbedding) r (ε r)) *
            α (fun r ↦ slotVec (ε (σ r)) (v (σ r))) := by
    refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl Bool)) _ _ fun ε ↦ ?_
    congr 1
    · exact Fintype.prod_equiv σ _ _ fun r ↦ by simp [slotWeight]
    · congr 1; funext r; simp
  rw [hreindex, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  have hperm := α.toAlternatingMap.map_perm (fun r ↦ slotVec (ε r) (v r)) σ
  change (∏ r : Fin k, slotWeight (S.map σ.toEmbedding) r (ε r)) *
      α.toAlternatingMap ((fun r ↦ slotVec (ε r) (v r)) ∘ σ) = _
  rw [hperm, Units.smul_def, zsmul_eq_mul]
  change (∏ r : Fin k, slotWeight (S.map σ.toEmbedding) r (ε r)) *
      ((Equiv.Perm.sign σ : ℂ) * α (fun r ↦ slotVec (ε r) (v r))) = _
  ring

variable (V) in
/-- Coordinate-free `S`-slot bidegree projection on continuous alternating `k`-forms
`V [⋀^Fin k]→L[ℝ] ℂ` over a complex normed space `V`, projecting slots in `S` to their
`ℂ`-linear part and slots outside `S` to their `ℂ`-antilinear part. -/
noncomputable def slotBidegreeProjCLM (k : ℕ) (S : Finset (Fin k)) :
    (V [⋀^Fin k]→L[ℝ] ℂ) →L[ℂ] ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ V) ℂ :=
  LinearMap.mkContinuous
    { toFun := slotProjMLM S
      map_add' := fun α β ↦ by ext v; exact slotProjMLM_add S α β v
      map_smul' := fun c α ↦ by ext v; exact slotProjMLM_smul S c α v }
    1
    fun α ↦ by
      rw [one_mul]
      exact ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg α)
        (norm_slotProjMLM_apply_le S α)

/-- Explicit unfolding of `Complex.slotBidegreeProjCLM` at an alternating form and tuple of
vectors. -/
theorem slotBidegreeProjCLM_def {k : ℕ} (S : Finset (Fin k)) (α : V [⋀^Fin k]→L[ℝ] ℂ)
    (v : Fin k → V) :
    slotBidegreeProjCLM V k S α v =
      (2 : ℂ)⁻¹ ^ k * ∑ ε : Fin k → Bool,
        (∏ r : Fin k, if ε r then (if r ∈ S then -I else I) else 1) *
          α (fun r ↦ if ε r then I • v r else v r) :=
  slotProjMLM_apply S α v

/-- Explicit evaluation formula for `Complex.slotBidegreeProjCLM`. -/
theorem slotBidegreeProjCLM_apply {k : ℕ} (S : Finset (Fin k)) (α : V [⋀^Fin k]→L[ℝ] ℂ)
    (v : Fin k → V) :
    slotBidegreeProjCLM V k S α v =
      (2 : ℂ)⁻¹ ^ k * ∑ ε : Fin k → Bool,
        (∏ r : Fin k, if ε r then (if r ∈ S then -I else I) else 1) *
          α (fun r ↦ if ε r then I • v r else v r) :=
  slotProjMLM_apply S α v

/-- Norm bound for `Complex.slotBidegreeProjCLM`. -/
theorem norm_slotBidegreeProjCLM_apply_le {k : ℕ} (S : Finset (Fin k))
    (α : V [⋀^Fin k]→L[ℝ] ℂ) (v : Fin k → V) :
    ‖slotBidegreeProjCLM V k S α v‖ ≤ ‖α‖ * ∏ r : Fin k, ‖v r‖ :=
  norm_slotProjMLM_apply_le S α v

/-- Permutation equivariance of `Complex.slotBidegreeProjCLM`. -/
theorem slotBidegreeProjCLM_comp_perm {k : ℕ} (S : Finset (Fin k)) (α : V [⋀^Fin k]→L[ℝ] ℂ)
    (σ : Equiv.Perm (Fin k)) (v : Fin k → V) :
    slotBidegreeProjCLM V k S α (v ∘ σ) =
      (Equiv.Perm.sign σ : ℂ) * slotBidegreeProjCLM V k (S.map σ.toEmbedding) α v :=
  slotProjMLM_comp_perm S α σ v

/-- `Complex.slotBidegreeProjCLM V k S α` is `ℂ`-linear in slots `j ∈ S` and `ℂ`-antilinear
in slots `j ∉ S`. -/
theorem slotBidegreeProjCLM_update_smul {k : ℕ} (S : Finset (Fin k)) (α : V [⋀^Fin k]→L[ℝ] ℂ)
    (v : Fin k → V) (j : Fin k) (c : ℂ) (x : V) :
    slotBidegreeProjCLM V k S α (Function.update v j (c • x)) =
      (if j ∈ S then c else star c) * slotBidegreeProjCLM V k S α (Function.update v j x) := by
  change slotProjMLM S α (Function.update v j (c • x)) =
    (if j ∈ S then c else star c) * slotProjMLM S α (Function.update v j x)
  have hI : slotProjMLM S α (Function.update v j (I • x)) =
      (if j ∈ S then I else -I) * slotProjMLM S α (Function.update v j x) := by
    rw [slotProjMLM_apply, slotProjMLM_apply, mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    let flip : (Fin k → Bool) ≃ (Fin k → Bool) :=
      { toFun := fun ε ↦ Function.update ε j (!ε j)
        invFun := fun ε ↦ Function.update ε j (!ε j)
        left_inv := fun ε ↦ by
          funext r; rcases eq_or_ne r j with rfl | hr
          · simp
          · simp [Function.update_of_ne hr]
        right_inv := fun ε ↦ by
          funext r; rcases eq_or_ne r j with rfl | hr
          · simp
          · simp [Function.update_of_ne hr] }
    refine Fintype.sum_equiv flip _ _ fun ε ↦ ?_
    have hvec : (fun r ↦ slotVec (ε r) (Function.update v j (I • x) r)) =
        Function.update (fun r ↦ slotVec (flip ε r) (Function.update v j x r)) j
          ((if ε j then (-1 : ℝ) else 1) • slotVec (flip ε j) x) := by
      funext r; rcases eq_or_ne r j with rfl | hr
      · cases hε : ε r <;> simp [flip, slotVec, hε, smul_smul]
      · simp [flip, Function.update_of_ne hr]
    rw [hvec, α.map_update_smul, Complex.real_smul]
    have hupd : Function.update (fun r ↦ slotVec (flip ε r) (Function.update v j x r)) j
        (slotVec (flip ε j) x) = fun r ↦ slotVec (flip ε r) (Function.update v j x r) := by
      funext r; rcases eq_or_ne r j with rfl | hr
      · simp
      · simp [Function.update_of_ne hr]
    rw [hupd]
    have hprod : (∏ r : Fin k, slotWeight S r (ε r)) *
        ((if ε j then (-1 : ℝ) else 1 : ℝ) : ℂ) =
        (if j ∈ S then I else -I) * ∏ r : Fin k, slotWeight S r (flip ε r) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      have hrest : ∏ r ∈ Finset.univ.erase j, slotWeight S r (ε r) =
          ∏ r ∈ Finset.univ.erase j, slotWeight S r (flip ε r) :=
        Finset.prod_congr rfl fun r hr ↦ by
          simp [flip, Function.update_of_ne (Finset.ne_of_mem_erase hr)]
      rw [hrest]
      have hhead : slotWeight S j (ε j) * ((if ε j then (-1 : ℝ) else 1 : ℝ) : ℂ) =
          (if j ∈ S then I else -I) * slotWeight S j (flip ε j) := by
        cases hε : ε j <;> by_cases hj : j ∈ S <;> simp [flip, slotWeight, hε, hj]
      linear_combination (∏ r ∈ Finset.univ.erase j, slotWeight S r (flip ε r)) * hhead
    linear_combination α (fun r ↦ slotVec (flip ε r) (Function.update v j x r)) * hprod
  have hcx : c • x = c.re • x + c.im • (I • x) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  rw [hcx, (slotProjMLM S α).map_update_add,
    (slotProjMLM S α).map_update_smul, (slotProjMLM S α).map_update_smul, hI]
  simp only [Complex.real_smul]
  by_cases hj : j ∈ S
  · simp only [hj, ↓reduceIte]
    calc
      (c.re : ℂ) * slotProjMLM S α (Function.update v j x) +
          (c.im : ℂ) * (I * slotProjMLM S α (Function.update v j x))
        = (c.re + c.im * I) * slotProjMLM S α (Function.update v j x) := by ring
      _ = c * slotProjMLM S α (Function.update v j x) := by rw [Complex.re_add_im]
  · simp only [hj, ↓reduceIte]
    calc
      (c.re : ℂ) * slotProjMLM S α (Function.update v j x) +
          (c.im : ℂ) * (-I * slotProjMLM S α (Function.update v j x))
        = (c.re - c.im * I) * slotProjMLM S α (Function.update v j x) := by ring
      _ = star c * slotProjMLM S α (Function.update v j x) := by
          rw [Complex.star_def, ← Complex.re_add_im (conj c), Complex.conj_re, Complex.conj_im,
            Complex.ofReal_neg]
          ring

private lemma sum_slotProjMLM_powersetCard_alternating {k p : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℂ)
    (v : Fin k → V) {i j : Fin k} (hv : v i = v j) (hij : i ≠ j) :
    (∑ S ∈ Finset.univ.powersetCard p, slotProjMLM S α) v = 0 := by
  let τ : Equiv.Perm (Fin k) := Equiv.swap i j
  have hvτ : v ∘ τ = v := by
    funext r
    rcases eq_or_ne r i with rfl | hri
    · simp [τ, hv]
    · rcases eq_or_ne r j with rfl | hrj
      · simp [τ, hv]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne hri hrj]
  have hterm : ∀ S : Finset (Fin k),
      slotProjMLM S α v = -slotProjMLM (S.map τ.toEmbedding) α v := fun S ↦ by
    have h := slotProjMLM_comp_perm S α τ v
    rw [hvτ, Equiv.Perm.sign_swap hij, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, neg_one_mul] at h
    exact h
  rw [sum_apply]
  refine eq_zero_of_eq_neg ?_
  calc
    ∑ S ∈ Finset.univ.powersetCard p, slotProjMLM S α v
      = ∑ S ∈ Finset.univ.powersetCard p, (-slotProjMLM (S.map τ.toEmbedding) α v) :=
        Finset.sum_congr rfl fun S _ ↦ hterm S
    _ = -(∑ S ∈ Finset.univ.powersetCard p, slotProjMLM (S.map τ.toEmbedding) α v) := by
        rw [Finset.sum_neg_distrib]
    _ = -(∑ S ∈ Finset.univ.powersetCard p, slotProjMLM S α v) := by
        congr 1
        refine Finset.sum_nbij' (fun S ↦ S.map τ.toEmbedding) (fun S ↦ S.map τ.toEmbedding)
          (fun S hS ↦ by simpa [Finset.mem_powersetCard] using hS)
          (fun S hS ↦ by simpa [Finset.mem_powersetCard] using hS)
          (fun S _ ↦ by ext r; simp [τ]) (fun S _ ↦ by ext r; simp [τ]) (fun _ _ ↦ rfl)

private noncomputable def bidegreeProjFun {k : ℕ} (p q : ℕ) (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    V [⋀^Fin k]→L[ℝ] ℂ :=
  if p + q = k then
    ⟨∑ S ∈ Finset.univ.powersetCard p, slotProjMLM S α,
      fun v _ _ hv hij ↦ sum_slotProjMLM_powersetCard_alternating α v hv hij⟩
  else 0

private lemma bidegreeProjFun_apply {k : ℕ} (p q : ℕ) (α : V [⋀^Fin k]→L[ℝ] ℂ) (v : Fin k → V) :
    bidegreeProjFun p q α v =
      if p + q = k then ∑ S ∈ Finset.univ.powersetCard p, slotProjMLM S α v else 0 := by
  by_cases hpq : p + q = k <;> simp [bidegreeProjFun, hpq]

variable (V) in
/-- Coordinate-free `(p, q)`-bidegree projection on continuous alternating `k`-forms
`V [⋀^Fin k]→L[ℝ] ℂ` over a complex normed space `V`, vanishing when `p + q ≠ k`. -/
noncomputable def bidegreeProjCLM (k p q : ℕ) :
    (V [⋀^Fin k]→L[ℝ] ℂ) →L[ℂ] (V [⋀^Fin k]→L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := bidegreeProjFun p q
      map_add' := fun α β ↦ by
        ext v
        rw [bidegreeProjFun_apply, ContinuousAlternatingMap.add_apply,
          bidegreeProjFun_apply, bidegreeProjFun_apply]
        split_ifs
        · rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun S _ ↦ slotProjMLM_add S α β v
        · simp
      map_smul' := fun c α ↦ by
        ext v
        rw [bidegreeProjFun_apply, RingHom.id_apply, ContinuousAlternatingMap.smul_apply,
          bidegreeProjFun_apply, smul_eq_mul]
        split_ifs
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun S _ ↦ slotProjMLM_smul S c α v
        · simp }
    (Nat.choose k p : ℝ)
    fun α ↦ by
      refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      change ‖bidegreeProjFun p q α v‖ ≤ _
      rw [bidegreeProjFun_apply]
      split_ifs
      · calc
          ‖∑ S ∈ Finset.univ.powersetCard p, slotProjMLM S α v‖
            ≤ ∑ S ∈ Finset.univ.powersetCard p, ‖slotProjMLM S α v‖ := norm_sum_le _ _
          _ ≤ ∑ _S ∈ Finset.univ.powersetCard p, (‖α‖ * ∏ r : Fin k, ‖v r‖) :=
              Finset.sum_le_sum fun S _ ↦ norm_slotProjMLM_apply_le S α v
          _ = (Nat.choose k p : ℝ) * ‖α‖ * ∏ r : Fin k, ‖v r‖ := by simp [mul_assoc]
      · rw [norm_zero]; positivity

/-- Explicit unfolding of `Complex.bidegreeProjCLM` at an alternating form and tuple of vectors. -/
theorem bidegreeProjCLM_def {k : ℕ} (p q : ℕ) (α : V [⋀^Fin k]→L[ℝ] ℂ) (v : Fin k → V) :
    bidegreeProjCLM V k p q α v =
      if p + q = k then
        ∑ S ∈ Finset.univ.powersetCard p,
          (2 : ℂ)⁻¹ ^ k * ∑ ε : Fin k → Bool,
            (∏ r : Fin k, if ε r then (if r ∈ S then -I else I) else 1) *
              α (fun r ↦ if ε r then I • v r else v r)
      else 0 := by
  change bidegreeProjFun p q α v = _
  rw [bidegreeProjFun_apply]
  split_ifs
  · exact Finset.sum_congr rfl fun S _ ↦ slotProjMLM_apply S α v
  · rfl

/-- Explicit evaluation formula for `Complex.bidegreeProjCLM`. -/
theorem bidegreeProjCLM_apply {k : ℕ} (p q : ℕ) (α : V [⋀^Fin k]→L[ℝ] ℂ) (v : Fin k → V) :
    bidegreeProjCLM V k p q α v =
      if p + q = k then
        ∑ S ∈ Finset.univ.powersetCard p,
          (2 : ℂ)⁻¹ ^ k * ∑ ε : Fin k → Bool,
            (∏ r : Fin k, if ε r then (if r ∈ S then -I else I) else 1) *
              α (fun r ↦ if ε r then I • v r else v r)
      else 0 :=
  bidegreeProjCLM_def p q α v

private lemma bidegreeProjCLM_apply_eq_sum_slotProjMLM {k : ℕ} (p q : ℕ)
    (α : V [⋀^Fin k]→L[ℝ] ℂ) (v : Fin k → V) :
    bidegreeProjCLM V k p q α v =
      if p + q = k then ∑ S ∈ Finset.univ.powersetCard p, slotProjMLM S α v else 0 :=
  bidegreeProjFun_apply p q α v

/-- `Complex.bidegreeProjCLM` is the sum of `Complex.slotBidegreeProjCLM` over `p`-element
slot subsets when `p + q = k`, and zero otherwise. -/
theorem bidegreeProjCLM_apply_eq_sum_slotBidegreeProjCLM {k : ℕ} (p q : ℕ)
    (α : V [⋀^Fin k]→L[ℝ] ℂ) (v : Fin k → V) :
    bidegreeProjCLM V k p q α v =
      if p + q = k then
        ∑ S ∈ Finset.univ.powersetCard p, slotBidegreeProjCLM V k S α v
      else 0 :=
  bidegreeProjFun_apply p q α v

variable (V) in
/-- The `(p, q)`-bidegree projection vanishes whenever `p + q ≠ k`. -/
@[simp]
theorem bidegreeProjCLM_eq_zero_of_add_ne {k p q : ℕ} (hpq : p + q ≠ k) :
    bidegreeProjCLM V k p q = 0 := by
  ext α v; simp [bidegreeProjCLM_apply_eq_sum_slotProjMLM, hpq]

private lemma sum_slotProjMLM_univ {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℂ) (v : Fin k → V) :
    ∑ S : Finset (Fin k), slotProjMLM S α v = α v := by
  simp_rw [slotProjMLM_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ ε : Fin k → Bool,
      ∑ S : Finset (Fin k), (∏ r : Fin k, slotWeight S r (ε r)) =
        if ε = fun _ ↦ false then (2 : ℂ) ^ k else 0 := fun ε ↦ by
    have hbij :
        ∑ S : Finset (Fin k), (∏ r : Fin k, slotWeight S r (ε r)) =
          ∑ χ : Fin k → Bool, ∏ r : Fin k,
            (if ε r then (if χ r then -I else I) else (1 : ℂ)) := by
      refine Fintype.sum_equiv
        { toFun := fun S r ↦ decide (r ∈ S)
          invFun := fun χ ↦ Finset.univ.filter fun r ↦ χ r = true
          left_inv := fun S ↦ by ext r; simp
          right_inv := fun χ ↦ by funext r; cases h : χ r <;> simp [h] }
        _ _ fun S ↦ Finset.prod_congr rfl fun r _ ↦ by
          by_cases hr : r ∈ S <;> simp [slotWeight, hr]
    rw [hbij, ← Fintype.prod_sum (fun (r : Fin k) (b : Bool) ↦
      if ε r then (if b then -I else I) else (1 : ℂ))]
    have hfac : ∀ r : Fin k,
        (∑ b : Bool, if ε r then (if b then -I else I) else (1 : ℂ)) =
          if ε r then 0 else 2 := fun r ↦ by
      cases ε r <;> simp [one_add_one_eq_two]
    simp_rw [hfac]
    by_cases hε : ε = fun _ ↦ false
    · subst hε; simp
    · simp only [hε, ↓reduceIte]
      have hex : ∃ r : Fin k, ε r = true := by
        by_contra hall; push Not at hall
        exact hε (funext fun r ↦ Bool.eq_false_iff.mpr (hall r))
      obtain ⟨r₀, hr₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])
  have hsum :
      (∑ ε : Fin k → Bool, ∑ S : Finset (Fin k),
          (∏ r : Fin k, slotWeight S r (ε r)) * α (fun r ↦ slotVec (ε r) (v r))) =
        (2 : ℂ) ^ k * α v := by
    simp_rw [← Finset.sum_mul, hinner]
    rw [Finset.sum_eq_single (fun _ : Fin k ↦ false)]
    · simp [slotVec]
    · intro ε _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]

/-- Summing `Complex.slotBidegreeProjCLM` over all slot subsets `S ⊆ Fin k` recovers `α`. -/
theorem sum_slotBidegreeProjCLM {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℂ) (v : Fin k → V) :
    ∑ S : Finset (Fin k), slotBidegreeProjCLM V k S α v = α v :=
  sum_slotProjMLM_univ α v

/-- Every continuous alternating `k`-form is the sum of its `(p, k - p)`-bidegree components. -/
theorem sum_bidegreeProjCLM {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    ∑ p ∈ Finset.range (k + 1), bidegreeProjCLM V k p (k - p) α = α := by
  ext v
  rw [ContinuousAlternatingMap.sum_apply]
  have hstep :
      ∑ p ∈ Finset.range (k + 1), bidegreeProjCLM V k p (k - p) α v =
        ∑ p ∈ Finset.range (k + 1), ∑ S ∈ Finset.univ.powersetCard p, slotProjMLM S α v :=
    Finset.sum_congr rfl fun p hp ↦ by
      have hpk : p + (k - p) = k :=
        Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
      simp only [bidegreeProjCLM_apply_eq_sum_slotProjMLM, hpk, ↓reduceIte]
  rw [hstep]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset (Fin k))))
    (t := Finset.range (k + 1)) (g := Finset.card)
    (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)))
    (f := fun S ↦ slotProjMLM S α v)
  rw [← sum_slotProjMLM_univ α v, ← hfib]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S; simp [Finset.mem_powersetCard]

private lemma map_slotVec_comp {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℂ)
    (ε₁ ε₂ : Fin k → Bool) (v : Fin k → V) :
    α (fun r ↦ slotVec (ε₁ r) (slotVec (ε₂ r) (v r))) =
      (∏ r : Fin k, if ε₁ r && ε₂ r then (-1 : ℂ) else 1) *
        α (fun r ↦ slotVec (xor (ε₁ r) (ε₂ r)) (v r)) := by
  have hvec : (fun r ↦ slotVec (ε₁ r) (slotVec (ε₂ r) (v r))) =
      fun r ↦ (if ε₁ r && ε₂ r then (-1 : ℝ) else 1) • slotVec (xor (ε₁ r) (ε₂ r)) (v r) := by
    funext r; cases ε₁ r <;> cases ε₂ r <;> simp [slotVec, smul_smul]
  rw [hvec, α.map_smul_univ]
  simp only [Complex.real_smul]; congr 1; push_cast
  exact Finset.prod_congr rfl fun r _ ↦ by cases ε₁ r <;> cases ε₂ r <;> simp

private lemma slotProjMLM_apply_slotProjMLM {k : ℕ} (S' S : Finset (Fin k))
    (α : V [⋀^Fin k]→L[ℝ] ℂ) (v : Fin k → V) :
    (2 : ℂ)⁻¹ ^ k * ∑ ε' : Fin k → Bool,
        (∏ r : Fin k, slotWeight S' r (ε' r)) *
          slotProjMLM S α (fun r ↦ slotVec (ε' r) (v r)) =
      if S' = S then slotProjMLM S α v else 0 := by
  have hstep1 :
      ∑ ε' : Fin k → Bool,
          (∏ r : Fin k, slotWeight S' r (ε' r)) *
            slotProjMLM S α (fun r ↦ slotVec (ε' r) (v r)) =
        ∑ δ : Fin k → Bool,
          ((2 : ℂ)⁻¹ ^ k * ∑ ε : Fin k → Bool,
            ∏ r : Fin k, slotWeight S' r (xor (ε r) (δ r)) * slotWeight S r (ε r) *
              (if ε r && xor (ε r) (δ r) then (-1 : ℂ) else 1)) *
            α (fun r ↦ slotVec (δ r) (v r)) := by
    have hexp : ∀ ε' : Fin k → Bool,
        (∏ r : Fin k, slotWeight S' r (ε' r)) *
            slotProjMLM S α (fun r ↦ slotVec (ε' r) (v r)) =
          ∑ ε : Fin k → Bool, (2 : ℂ)⁻¹ ^ k *
            ((∏ r : Fin k, slotWeight S' r (ε' r)) * (∏ r : Fin k, slotWeight S r (ε r)) *
              (∏ r : Fin k, if ε r && ε' r then (-1 : ℂ) else 1)) *
            α (fun r ↦ slotVec (xor (ε r) (ε' r)) (v r)) := fun ε' ↦ by
      rw [slotProjMLM_apply, ← mul_assoc, mul_comm _ ((2 : ℂ)⁻¹ ^ k), mul_assoc, Finset.mul_sum,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun ε _ ↦ by rw [map_slotVec_comp]; ring
    simp_rw [hexp]; rw [Finset.sum_comm]
    have hbij : ∀ ε : Fin k → Bool,
        (∑ ε' : Fin k → Bool, (2 : ℂ)⁻¹ ^ k *
            ((∏ r : Fin k, slotWeight S' r (ε' r)) * (∏ r : Fin k, slotWeight S r (ε r)) *
              (∏ r : Fin k, if ε r && ε' r then (-1 : ℂ) else 1)) *
            α (fun r ↦ slotVec (xor (ε r) (ε' r)) (v r))) =
          ∑ δ : Fin k → Bool, (2 : ℂ)⁻¹ ^ k *
            (∏ r : Fin k, slotWeight S' r (xor (ε r) (δ r)) * slotWeight S r (ε r) *
              (if ε r && xor (ε r) (δ r) then (-1 : ℂ) else 1)) *
            α (fun r ↦ slotVec (δ r) (v r)) := fun ε ↦ by
      refine Fintype.sum_equiv
        { toFun := fun ε' r ↦ xor (ε r) (ε' r)
          invFun := fun δ r ↦ xor (ε r) (δ r)
          left_inv := fun ε' ↦ by funext r; dsimp; cases ε r <;> cases ε' r <;> rfl
          right_inv := fun δ ↦ by funext r; dsimp; cases ε r <;> cases δ r <;> rfl }
        _ _ fun ε' ↦ ?_
      have hxor : ∀ r : Fin k, xor (ε r) (xor (ε r) (ε' r)) = ε' r := fun r ↦ by
        cases ε r <;> cases ε' r <;> rfl
      simp only [Equiv.coe_fn_mk, hxor, Finset.prod_mul_distrib]
    simp_rw [hbij]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun δ _ ↦ by rw [← Finset.sum_mul, Finset.mul_sum]
  rw [hstep1]
  have hfactor : ∀ δ : Fin k → Bool,
      (2 : ℂ)⁻¹ ^ k * ∑ ε : Fin k → Bool,
          ∏ r : Fin k, slotWeight S' r (xor (ε r) (δ r)) * slotWeight S r (ε r) *
            (if ε r && xor (ε r) (δ r) then (-1 : ℂ) else 1) =
        if S' = S then ∏ r : Fin k, slotWeight S r (δ r) else 0 := fun δ ↦ by
    rw [← Fintype.prod_sum (fun (r : Fin k) (b : Bool) ↦
      slotWeight S' r (xor b (δ r)) * slotWeight S r b *
        (if b && xor b (δ r) then (-1 : ℂ) else 1))]
    have hslot : ∀ r : Fin k,
        (∑ b : Bool, slotWeight S' r (xor b (δ r)) * slotWeight S r b *
            (if b && xor b (δ r) then (-1 : ℂ) else 1)) =
          if (r ∈ S' ↔ r ∈ S) then 2 * slotWeight S r (δ r) else 0 := fun r ↦ by
      cases δ r <;> by_cases h1 : r ∈ S' <;> by_cases h2 : r ∈ S <;>
        simp [slotWeight, h1, h2] <;> ring
    simp_rw [hslot]
    by_cases hSS : S' = S
    · subst hSS
      simp only [iff_self, ↓reduceIte, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
    · simp only [hSS, ↓reduceIte]
      have hex : ∃ r : Fin k, ¬ (r ∈ S' ↔ r ∈ S) := by
        by_contra hall; push Not at hall; exact hSS (Finset.ext hall)
      obtain ⟨r₀, hr₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀]), mul_zero]
  simp_rw [hfactor]
  by_cases hSS : S' = S
  · subst hSS; simp only [↓reduceIte]; rw [slotProjMLM_apply]
  · simp [hSS]

private lemma slotProjMLM_bidegreeProjCLM {k : ℕ} (S' : Finset (Fin k)) {p q : ℕ}
    (hpq : p + q = k) (α : V [⋀^Fin k]→L[ℝ] ℂ) (v : Fin k → V) :
    slotProjMLM S' (bidegreeProjCLM V k p q α) v =
      if S'.card = p then slotProjMLM S' α v else 0 := by
  rw [slotProjMLM_apply]
  have hinner :
      (∑ ε : Fin k → Bool,
          (∏ r : Fin k, slotWeight S' r (ε r)) *
            bidegreeProjCLM V k p q α (fun r ↦ slotVec (ε r) (v r))) =
        ∑ S ∈ Finset.univ.powersetCard p, ∑ ε : Fin k → Bool,
          (∏ r : Fin k, slotWeight S' r (ε r)) *
            slotProjMLM S α (fun r ↦ slotVec (ε r) (v r)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ε _ ↦ by
      simp only [bidegreeProjCLM_apply_eq_sum_slotProjMLM, hpq, ↓reduceIte, Finset.mul_sum]
  rw [hinner, Finset.mul_sum]
  simp_rw [slotProjMLM_apply_slotProjMLM]
  by_cases hcard : S'.card = p
  · simp only [hcard, ↓reduceIte]
    rw [Finset.sum_eq_single S']
    · simp
    · intro S _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩) hnot
  · simp only [hcard, ↓reduceIte]
    exact Finset.sum_eq_zero fun S hS ↦ by
      have hne : S' ≠ S := fun hEq ↦ hcard (hEq ▸ (Finset.mem_powersetCard.mp hS).2)
      simp [hne]

/-- Extracting the `S`-slot component of `Complex.bidegreeProjCLM V k p q α` keeps it when
`p + q = k` and `#S = p`, and annihilates it otherwise. -/
theorem slotBidegreeProjCLM_bidegreeProjCLM {k : ℕ} (S : Finset (Fin k)) (p q : ℕ)
    (α : V [⋀^Fin k]→L[ℝ] ℂ) (v : Fin k → V) :
    slotBidegreeProjCLM V k S (bidegreeProjCLM V k p q α) v =
      if p + q = k ∧ S.card = p then slotBidegreeProjCLM V k S α v else 0 := by
  by_cases hpq : p + q = k
  · simp only [hpq, true_and]
    exact slotProjMLM_bidegreeProjCLM S hpq α v
  · simp [hpq]

/-- Orthogonality and idempotence of `Complex.bidegreeProjCLM`. -/
@[simp]
theorem bidegreeProjCLM_bidegreeProjCLM {k : ℕ} (p' q' p q : ℕ) (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    bidegreeProjCLM V k p' q' (bidegreeProjCLM V k p q α) =
      if p' = p ∧ q' = q then bidegreeProjCLM V k p q α else 0 := by
  by_cases hpq : p + q = k
  · by_cases hpq' : p' + q' = k
    · ext v
      simp only [bidegreeProjCLM_apply_eq_sum_slotProjMLM, hpq', ↓reduceIte]
      have hterm : ∀ S' ∈ Finset.univ.powersetCard p',
          slotProjMLM S' (bidegreeProjCLM V k p q α) v =
            if p' = p then slotProjMLM S' α v else 0 := fun S' hS' ↦ by
        rw [slotProjMLM_bidegreeProjCLM S' hpq, (Finset.mem_powersetCard.mp hS').2]
      rw [Finset.sum_congr rfl hterm]
      by_cases hpp : p' = p
      · have hqq : q' = q := by omega
        simp [hpp, hqq, bidegreeProjCLM_apply_eq_sum_slotProjMLM, hpq]
      · simp [hpp]
    · have hne : ¬ (p' = p ∧ q' = q) := fun ⟨h1, h2⟩ ↦ hpq' (h1 ▸ h2 ▸ hpq)
      simp [bidegreeProjCLM_eq_zero_of_add_ne V hpq', hne]
  · simp [bidegreeProjCLM_eq_zero_of_add_ne V hpq]

/-- Idempotence of `Complex.bidegreeProjCLM`. -/
theorem bidegreeProjCLM_idem {k : ℕ} (p q : ℕ) (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    bidegreeProjCLM V k p q (bidegreeProjCLM V k p q α) = bidegreeProjCLM V k p q α := by
  simp

/-- A continuous alternating `k`-form `α` is pure of bidegree `(p, q)` when
`bidegreeProjCLM V k p q α = α`. -/
def IsPureBidegreeForm {k : ℕ} (p q : ℕ) (α : V [⋀^Fin k]→L[ℝ] ℂ) : Prop :=
  bidegreeProjCLM V k p q α = α

/-- Explicit unfolding of `Complex.IsPureBidegreeForm`. -/
theorem isPureBidegreeForm_def {k : ℕ} (p q : ℕ) (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    IsPureBidegreeForm p q α = (bidegreeProjCLM V k p q α = α) := by rfl

/-- Characterization of `Complex.IsPureBidegreeForm`. -/
@[simp, grind =]
theorem isPureBidegreeForm_iff {k : ℕ} (p q : ℕ) (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    IsPureBidegreeForm p q α ↔ bidegreeProjCLM V k p q α = α := by rfl

/-- The zero `k`-form is pure of every bidegree `(p, q)`. -/
theorem isPureBidegreeForm_zero {k : ℕ} (p q : ℕ) :
    IsPureBidegreeForm p q (0 : V [⋀^Fin k]→L[ℝ] ℂ) := by
  simp [isPureBidegreeForm_iff]

/-- The image of `bidegreeProjCLM V k p q` is pure of bidegree `(p, q)`. -/
theorem isPureBidegreeForm_bidegreeProjCLM {k : ℕ} (p q : ℕ) (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    IsPureBidegreeForm p q (bidegreeProjCLM V k p q α) := by
  simp [isPureBidegreeForm_iff]

/-- Sum of two pure `(p, q)`-forms is pure of bidegree `(p, q)`. -/
theorem IsPureBidegreeForm.add {k p q : ℕ} {α β : V [⋀^Fin k]→L[ℝ] ℂ}
    (hα : IsPureBidegreeForm p q α) (hβ : IsPureBidegreeForm p q β) :
    IsPureBidegreeForm p q (α + β) := by
  rw [isPureBidegreeForm_iff, map_add, hα, hβ]

/-- Negation of a pure `(p, q)`-form is pure of bidegree `(p, q)`. -/
theorem IsPureBidegreeForm.neg {k p q : ℕ} {α : V [⋀^Fin k]→L[ℝ] ℂ}
    (hα : IsPureBidegreeForm p q α) : IsPureBidegreeForm p q (-α) := by
  rw [isPureBidegreeForm_iff, map_neg, hα]

/-- Difference of two pure `(p, q)`-forms is pure of bidegree `(p, q)`. -/
theorem IsPureBidegreeForm.sub {k p q : ℕ} {α β : V [⋀^Fin k]→L[ℝ] ℂ}
    (hα : IsPureBidegreeForm p q α) (hβ : IsPureBidegreeForm p q β) :
    IsPureBidegreeForm p q (α - β) := by
  rw [isPureBidegreeForm_iff, map_sub, hα, hβ]

/-- Complex scalar multiple of a pure `(p, q)`-form is pure of bidegree `(p, q)`. -/
theorem IsPureBidegreeForm.smul {k p q : ℕ} {α : V [⋀^Fin k]→L[ℝ] ℂ}
    (hα : IsPureBidegreeForm p q α) (c : ℂ) : IsPureBidegreeForm p q (c • α) := by
  rw [isPureBidegreeForm_iff, map_smul, hα]

/-- A pure `(p, q)`-form of degree `k ≠ p + q` must be zero. -/
theorem IsPureBidegreeForm.eq_zero_of_add_ne {k p q : ℕ} {α : V [⋀^Fin k]→L[ℝ] ℂ}
    (hα : IsPureBidegreeForm p q α) (hpq : p + q ≠ k) : α = 0 := by
  have h1 : bidegreeProjCLM V k p q α = α := hα
  rw [← h1, bidegreeProjCLM_eq_zero_of_add_ne V hpq, zero_apply]

/-- Projecting a pure `(p, q)`-form onto a distinct bidegree `(p', q')` yields zero. -/
theorem IsPureBidegreeForm.bidegreeProjCLM_eq_zero_of_ne {k p q p' q' : ℕ}
    {α : V [⋀^Fin k]→L[ℝ] ℂ} (hα : IsPureBidegreeForm p q α) (hne : p' ≠ p ∨ q' ≠ q) :
    bidegreeProjCLM V k p' q' α = 0 := by
  have h1 : ¬ (p' = p ∧ q' = q) := fun ⟨hp, hq⟩ ↦ hne.elim (· hp) (· hq)
  have h2 : bidegreeProjCLM V k p q α = α := hα
  rw [← h2, bidegreeProjCLM_bidegreeProjCLM]
  simp only [h1, ↓reduceIte]

variable (V) in
/-- Pointwise complex conjugation on continuous alternating `k`-forms `V [⋀^Fin k]→L[ℝ] ℂ`,
as a continuous real-linear involution. -/
noncomputable def conjFormCLM (k : ℕ) : (V [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] (V [⋀^Fin k]→L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun α ↦ Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap α
      map_add' := fun α β ↦ by ext v; simp
      map_smul' := fun r α ↦ by ext v; simp }
    1
    fun α ↦ by
      rw [one_mul]
      refine ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg α) fun v ↦ ?_
      change ‖star (α v)‖ ≤ ‖α‖ * ∏ r : Fin k, ‖v r‖
      rw [norm_star]; exact α.le_opNorm v

/-- Explicit unfolding of `Complex.conjFormCLM`. -/
theorem conjFormCLM_def {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    conjFormCLM V k α = Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap α := by
  rfl

/-- Pointwise evaluation of `Complex.conjFormCLM`. -/
@[simp, grind =]
theorem conjFormCLM_apply {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℂ) (v : Fin k → V) :
    conjFormCLM V k α v = star (α v) := by rfl

/-- Complex conjugate-linearity of `Complex.conjFormCLM`. -/
@[simp, grind =]
theorem conjFormCLM_smul {k : ℕ} (c : ℂ) (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    conjFormCLM V k (c • α) = star c • conjFormCLM V k α := by
  ext v; simp

/-- `Complex.conjFormCLM` is an involution. -/
@[simp, grind =]
theorem conjFormCLM_conjFormCLM {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    conjFormCLM V k (conjFormCLM V k α) = α := by
  ext v; simp

/-- Complex conjugation intertwines `bidegreeProjCLM V k p q` with `bidegreeProjCLM V k q p`. -/
theorem conjFormCLM_bidegreeProjCLM {k : ℕ} (p q : ℕ) (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    conjFormCLM V k (bidegreeProjCLM V k p q α) = bidegreeProjCLM V k q p (conjFormCLM V k α) := by
  ext v
  simp only [conjFormCLM_apply, bidegreeProjCLM_apply_eq_sum_slotProjMLM]
  by_cases hpq : p + q = k
  · have hqp : q + p = k := by omega
    simp only [hpq, hqp, ↓reduceIte, star_sum]
    have hslot : ∀ S : Finset (Fin k),
        star (slotProjMLM S α v) = slotProjMLM Sᶜ (conjFormCLM V k α) v := fun S ↦ by
      rw [slotProjMLM_apply, slotProjMLM_apply, star_mul', star_pow, star_inv₀, star_ofNat,
        star_sum]
      congr 1
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [star_mul', star_prod]; congr 1
      exact Finset.prod_congr rfl fun r _ ↦ by
        cases ε r <;> by_cases hr : r ∈ S <;> simp [slotWeight, hr]
    simp_rw [hslot]
    refine Finset.sum_nbij' (fun S ↦ Sᶜ) (fun S ↦ Sᶜ)
      (fun S hS ↦ ?_) (fun S hS ↦ ?_) (fun S _ ↦ compl_compl S) (fun S _ ↦ compl_compl S)
      (fun _ _ ↦ rfl) <;>
    · simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.card_compl,
        Fintype.card_fin] at hS ⊢
      omega
  · have hqp : q + p ≠ k := by omega
    simp [hpq, hqp]

/-- Complex conjugation maps pure `(p, q)`-forms to pure `(q, p)`-forms. -/
theorem IsPureBidegreeForm.conjFormCLM {k p q : ℕ} {α : V [⋀^Fin k]→L[ℝ] ℂ}
    (hα : IsPureBidegreeForm p q α) : IsPureBidegreeForm q p (conjFormCLM V k α) := by
  have h1 : bidegreeProjCLM V k p q α = α := hα
  rw [isPureBidegreeForm_iff, ← conjFormCLM_bidegreeProjCLM, h1]

end PointwiseBidegree

private noncomputable def holOneFormComplex : ℂ [⋀^Fin 1]→L[ℝ] ℂ :=
  let mlm : (Fin 1 → ℂ) →ₘₗ[ℝ] ℂ :=
    { toFun := fun v ↦ v 0
      map_update_add' := fun v i x y ↦ by fin_cases i; simp
      map_update_smul' := fun v i c x ↦ by fin_cases i; simp }
  ⟨mlm.mkContinuous 1 fun v ↦ by simp [mlm],
    fun _ i j _ hij ↦ absurd (Subsingleton.elim i j) hij⟩

private lemma isPureBidegreeForm_holOneFormComplex :
    IsPureBidegreeForm 1 0 holOneFormComplex := by
  rw [isPureBidegreeForm_iff]
  ext v
  rw [bidegreeProjCLM_def]
  have hcard : (Finset.univ.powersetCard 1 : Finset (Finset (Fin 1))) = {Finset.univ} := by
    ext S; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ Finset.eq_univ_of_card S (by simpa using h), fun h ↦ by simp [h]⟩
  simp only [↓reduceIte, hcard, Finset.sum_singleton]
  have hsum :
      (∑ ε : Fin 1 → Bool,
          (∏ r : Fin 1, if ε r then (if r ∈ (Finset.univ : Finset (Fin 1)) then -I else I) else 1) *
            holOneFormComplex (fun r ↦ if ε r then I • v r else v r)) =
        2 * v 0 := by
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ (fun b : Bool ↦
      (if b then (-I : ℂ) else 1) * (if b then I * v 0 else v 0)) fun ε ↦ by
        simp [holOneFormComplex, smul_eq_mul]]
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, one_mul]
    linear_combination -(v 0) * I_sq
  rw [hsum, pow_one, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]
  rfl

/-- Positive non-vacuity witness for `Complex.IsPureBidegreeForm` on `ℂ`:
the identity `1`-form `dz` is a nonzero pure `(1, 0)`-form. -/
theorem exists_isPureBidegreeForm_complex :
    ∃ α : ℂ [⋀^Fin 1]→L[ℝ] ℂ, α ≠ 0 ∧ IsPureBidegreeForm 1 0 α := by
  refine ⟨holOneFormComplex, ?_, isPureBidegreeForm_holOneFormComplex⟩
  intro h0
  have h1 := congrArg (fun f : ℂ [⋀^Fin 1]→L[ℝ] ℂ ↦ f (fun _ ↦ 1)) h0
  exact one_ne_zero h1

/-- Negative non-vacuity witness for `Complex.IsPureBidegreeForm` on `ℂ`:
the conjugate `1`-form `d(conj z)` is not pure of bidegree `(1, 0)`. -/
theorem exists_not_isPureBidegreeForm_complex :
    ∃ α : ℂ [⋀^Fin 1]→L[ℝ] ℂ, ¬ IsPureBidegreeForm 1 0 α := by
  refine ⟨conjFormCLM ℂ 1 holOneFormComplex, fun h10 ↦ ?_⟩
  have h01 : IsPureBidegreeForm 0 1 (conjFormCLM ℂ 1 holOneFormComplex) :=
    isPureBidegreeForm_holOneFormComplex.conjFormCLM
  have hzero : conjFormCLM ℂ 1 holOneFormComplex = 0 := by
    have h10' : bidegreeProjCLM ℂ 1 1 0 (conjFormCLM ℂ 1 holOneFormComplex) =
        conjFormCLM ℂ 1 holOneFormComplex := h10
    rw [← h10', h01.bidegreeProjCLM_eq_zero_of_ne (Or.inl one_ne_zero)]
  have h1 := congrArg (fun f : ℂ [⋀^Fin 1]→L[ℝ] ℂ ↦ f (fun _ ↦ 1)) hzero
  simp [holOneFormComplex] at h1

/-! ### Exterior Derivative Shift and Test-Form `∂`, `∂̄`, and Conjugation -/

section TestFormDolbeault

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private def pullSubset {k : ℕ} (T : Finset (Fin (k + 1))) (i : Fin (k + 1)) : Finset (Fin k) :=
  Finset.univ.filter fun r ↦ i.succAbove r ∈ T

private lemma mem_pullSubset {k : ℕ} (T : Finset (Fin (k + 1))) (i : Fin (k + 1)) (r : Fin k) :
    r ∈ pullSubset T i ↔ i.succAbove r ∈ T := by
  simp [pullSubset]

private lemma card_pullSubset {k : ℕ} (T : Finset (Fin (k + 1))) (i : Fin (k + 1)) :
    (pullSubset T i).card = if i ∈ T then T.card - 1 else T.card := by
  have hmap : (pullSubset T i).map (Fin.succAboveEmb i) = T.erase i := by
    ext x
    simp only [Finset.mem_map, mem_pullSubset, Fin.succAboveEmb_apply, Finset.mem_erase]
    exact ⟨fun ⟨r, hr, hrx⟩ ↦ hrx ▸ ⟨Fin.succAbove_ne i r, hr⟩,
      fun ⟨hne, hx⟩ ↦ let ⟨r, hr⟩ := Fin.exists_succAbove_eq hne; ⟨r, hr ▸ hx, hr⟩⟩
  rw [← Finset.card_map (Fin.succAboveEmb i), hmap]
  split_ifs with hi
  · exact Finset.card_erase_of_mem hi
  · rw [Finset.erase_eq_of_notMem hi]

private lemma slotProjMLM_alternatizeUncurryFin {k : ℕ} (T : Finset (Fin (k + 1)))
    (L : V →L[ℝ] V [⋀^Fin k]→L[ℝ] ℂ) (v : Fin (k + 1) → V) :
    slotProjMLM T (ContinuousAlternatingMap.alternatizeUncurryFin L) v =
      ∑ i : Fin (k + 1), (-1 : ℂ) ^ (i : ℕ) *
        ((2 : ℂ)⁻¹ * ∑ b : Bool,
          slotWeight T i b *
            slotProjMLM (pullSubset T i) (L (slotVec b (v i))) (v ∘ i.succAbove)) := by
  rw [slotProjMLM_apply]
  have hsum1 :
      (∑ ε : Fin (k + 1) → Bool,
          (∏ r : Fin (k + 1), slotWeight T r (ε r)) *
            ContinuousAlternatingMap.alternatizeUncurryFin L (fun r ↦ slotVec (ε r) (v r))) =
        ∑ i : Fin (k + 1), ∑ ε : Fin (k + 1) → Bool,
          (∏ r : Fin (k + 1), slotWeight T r (ε r)) *
            ((-1 : ℂ) ^ (i : ℕ) * L (slotVec (ε i) (v i))
              (fun r ↦ slotVec (ε (i.succAbove r)) (v (i.succAbove r)))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]; rfl
  rw [hsum1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let e : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) :=
    { toFun := fun ε ↦ (ε i, fun r ↦ ε (i.succAbove r))
      invFun := fun p ↦ i.insertNth p.1 p.2
      left_inv := fun ε ↦ by
        funext j
        rcases eq_or_ne j i with rfl | hji
        · simp
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hji; simp
      right_inv := fun ⟨b, ε'⟩ ↦ by ext <;> simp }
  have hterm : ∀ ε : Fin (k + 1) → Bool,
      (∏ r : Fin (k + 1), slotWeight T r (ε r)) *
        ((-1 : ℂ) ^ (i : ℕ) *
          L (slotVec (ε i) (v i)) (fun r ↦ slotVec (ε (i.succAbove r)) (v (i.succAbove r)))) =
        (-1 : ℂ) ^ (i : ℕ) * (slotWeight T i (e ε).1 *
          ((∏ r : Fin k, slotWeight (pullSubset T i) r ((e ε).2 r)) *
            L (slotVec (e ε).1 (v i)) (fun r ↦ slotVec ((e ε).2 r) (v (i.succAbove r))))) := by
    intro ε
    have hprod : (∏ r : Fin (k + 1), slotWeight T r (ε r)) =
        slotWeight T i (ε i) * ∏ r : Fin k, slotWeight (pullSubset T i) r (ε (i.succAbove r)) := by
      rw [Fin.prod_univ_succAbove _ i]
      congr 1; exact Finset.prod_congr rfl fun r _ ↦ by simp [slotWeight, mem_pullSubset]
    rw [hprod]; simp only [e, Equiv.coe_fn_mk]; ring
  rw [Finset.sum_congr rfl fun ε _ ↦ hterm ε,
    Fintype.sum_equiv e _ (fun p ↦ (-1 : ℂ) ^ (i : ℕ) * (slotWeight T i p.1 *
      ((∏ r : Fin k, slotWeight (pullSubset T i) r (p.2 r)) *
        L (slotVec p.1 (v i)) (fun r ↦ slotVec (p.2 r) (v (i.succAbove r)))))) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  simp_rw [slotProjMLM_apply, Function.comp_apply, pow_succ', Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Action of `Complex.slotBidegreeProjCLM` on `ContinuousAlternatingMap.alternatizeUncurryFin`,
decomposing into Wirtinger-type holomorphic and antiholomorphic directional evaluations. -/
theorem slotBidegreeProjCLM_alternatizeUncurryFin {k : ℕ} (T : Finset (Fin (k + 1)))
    (L : V →L[ℝ] V [⋀^Fin k]→L[ℝ] ℂ) (v : Fin (k + 1) → V) :
    slotBidegreeProjCLM V (k + 1) T (ContinuousAlternatingMap.alternatizeUncurryFin L) v =
      ∑ i : Fin (k + 1), (-1 : ℂ) ^ (i : ℕ) *
        ((2 : ℂ)⁻¹ *
          ((if i ∈ T then -I else I) *
              slotBidegreeProjCLM V k (Finset.univ.filter fun r ↦ i.succAbove r ∈ T)
                (L (I • v i)) (v ∘ i.succAbove) +
            slotBidegreeProjCLM V k (Finset.univ.filter fun r ↦ i.succAbove r ∈ T)
              (L (v i)) (v ∘ i.succAbove))) := by
  change slotProjMLM T (ContinuousAlternatingMap.alternatizeUncurryFin L) v = _
  rw [slotProjMLM_alternatizeUncurryFin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool]
  simp [slotWeight, slotVec, pullSubset, slotBidegreeProjCLM]

/-- The `S`-slot projection of a pure `(p, q)`-form vanishes whenever `#S ≠ p`. -/
theorem IsPureBidegreeForm.slotBidegreeProjCLM_eq_zero {k p q : ℕ} {α : V [⋀^Fin k]→L[ℝ] ℂ}
    (hα : IsPureBidegreeForm p q α) (S : Finset (Fin k)) (hcard : S.card ≠ p) (v : Fin k → V) :
    slotBidegreeProjCLM V k S α v = 0 := by
  by_cases hpq : p + q = k
  · have hα' : bidegreeProjCLM V k p q α = α := hα
    rw [← hα', slotBidegreeProjCLM_bidegreeProjCLM]; simp [hcard]
  · rw [hα.eq_zero_of_add_ne hpq, map_zero]; rfl

private lemma bidegreeProjCLM_alternatizeUncurryFin_eq_zero {k p q p' q' : ℕ}
    {L : V →L[ℝ] V [⋀^Fin k]→L[ℝ] ℂ} (hL : ∀ w, IsPureBidegreeForm p q (L w))
    (hp' : p' ≠ p) (hp'1 : p' ≠ p + 1) :
    bidegreeProjCLM V (k + 1) p' q' (ContinuousAlternatingMap.alternatizeUncurryFin L) = 0 := by
  ext v
  rw [bidegreeProjCLM_apply_eq_sum_slotProjMLM]
  change _ = (0 : ℂ)
  split_ifs
  · refine Finset.sum_eq_zero fun T hT ↦ ?_
    rw [slotProjMLM_alternatizeUncurryFin]
    have hTcard : T.card = p' := (Finset.mem_powersetCard.mp hT).2
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : (pullSubset T i).card ≠ p := by
      rw [card_pullSubset, hTcard]
      split_ifs with hi
      · have hpos : 0 < T.card := Finset.card_pos.mpr ⟨i, hi⟩; omega
      · exact hp'
    have hinner : ∀ b : Bool,
        slotProjMLM (pullSubset T i) (L (slotVec b (v i))) (v ∘ i.succAbove) = 0 :=
      fun b ↦ (hL _).slotBidegreeProjCLM_eq_zero _ hne _
    simp [hinner]
  · rfl

/-- The Fréchet derivative of a field of pure `(p, q)`-forms takes values in pure
`(p, q)`-forms. -/
theorem isPureBidegreeForm_fderiv {k p q : ℕ}
    {ω : V → V [⋀^Fin k]→L[ℝ] ℂ} (hω : ∀ y, IsPureBidegreeForm p q (ω y))
    {x : V} (hdiff : DifferentiableAt ℝ ω x) (w : V) :
    IsPureBidegreeForm p q (fderiv ℝ ω x w) := by
  let P : (V [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] (V [⋀^Fin k]→L[ℝ] ℂ) :=
    (bidegreeProjCLM V k p q).restrictScalars ℝ
  have hcomp : (fun y ↦ P (ω y)) = ω := funext fun y ↦ hω y
  have hf : fderiv ℝ (fun y ↦ P (ω y)) x = P.comp (fderiv ℝ ω x) :=
    (P.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
  have hval : fderiv ℝ (fun y ↦ P (ω y)) x w = P (fderiv ℝ ω x w) := by rw [hf]; rfl
  change P (fderiv ℝ ω x w) = fderiv ℝ ω x w
  rw [← hval, hcomp]

private lemma extDeriv_eq_add_of_isPureBidegreeForm {k p q : ℕ} (hpq : p + q = k)
    {ω : V → V [⋀^Fin k]→L[ℝ] ℂ} (hω : ∀ x, IsPureBidegreeForm p q (ω x))
    (hdiff : ∀ x, DifferentiableAt ℝ ω x) (x : V) :
    extDeriv ω x =
      bidegreeProjCLM V (k + 1) (p + 1) q (extDeriv ω x) +
        bidegreeProjCLM V (k + 1) p (q + 1) (extDeriv ω x) := by
  have hL : ∀ w, IsPureBidegreeForm p q (fderiv ℝ ω x w) :=
    isPureBidegreeForm_fderiv hω (hdiff x)
  conv_lhs => rw [← sum_bidegreeProjCLM (extDeriv ω x)]
  have hsub : ({p, p + 1} : Finset ℕ) ⊆ Finset.range (k + 2) := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_singleton.mp hr']; exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_subset hsub (fun r _ hnot ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact bidegreeProjCLM_alternatizeUncurryFin_eq_zero hL hnot.1 hnot.2),
    Finset.sum_pair (by omega : p ≠ p + 1)]
  have hq1 : k + 1 - (p + 1) = q := by omega
  have hq2 : k + 1 - p = q + 1 := by omega
  rw [hq1, hq2]
  exact add_comm _ _

private lemma testFunction_sum_apply {ι : Type*} {Ω : Opens V} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) (f : ι → 𝓓(Ω, F)) (x : V) :
    ((∑ i ∈ s, f i : 𝓓(Ω, F)) : V → F) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change f a x + ((∑ i ∈ s, f i : 𝓓(Ω, F)) : V → F) x = _
    rw [ih]

private lemma postcompCLM_monoCLM {Ω Ω' : Opens V} {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (ω : 𝓓(Ω', F)) :
    TestFunction.postcompCLM L (TestFunction.monoCLM ℝ ω : 𝓓(Ω, F)) =
      TestFunction.monoCLM ℝ (TestFunction.postcompCLM L ω) := by
  by_cases h : Ω' ≤ Ω
  · ext x : 1; simp [TestFunction.monoCLM_apply, h]
  · have H : ¬ ((⊤ : ℕ∞) ≤ ⊤ ∧ Ω' ≤ Ω) := fun hh ↦ h hh.2
    simp [TestFunction.monoCLM_eq_zero H]

/-- The `(p, q)`-bidegree projection on test `k`-forms `𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)`, defined by
postcomposing pointwise with `Complex.bidegreeProjCLM`. -/
noncomputable def testFormBidegreeProjCLM (Ω : Opens V) (k p q : ℕ) :
    𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ) :=
  TestFunction.postcompCLM ((bidegreeProjCLM V k p q).restrictScalars ℝ)

/-- Explicit unfolding of `Complex.testFormBidegreeProjCLM`. -/
theorem testFormBidegreeProjCLM_def (Ω : Opens V) (k p q : ℕ) :
    testFormBidegreeProjCLM Ω k p q =
      TestFunction.postcompCLM ((bidegreeProjCLM V k p q).restrictScalars ℝ) := by rfl

/-- Pointwise evaluation of `Complex.testFormBidegreeProjCLM`. -/
@[simp, grind =]
theorem testFormBidegreeProjCLM_apply {Ω : Opens V} {k : ℕ} (p q : ℕ)
    (ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)) (x : V) :
    testFormBidegreeProjCLM Ω k p q ω x = bidegreeProjCLM V k p q (ω x) := by rfl

/-- `testFormBidegreeProjCLM` vanishes whenever `p + q ≠ k`. -/
@[simp]
theorem testFormBidegreeProjCLM_eq_zero_of_add_ne (Ω : Opens V) {k p q : ℕ} (hpq : p + q ≠ k) :
    testFormBidegreeProjCLM Ω k p q = 0 := by
  ext ω x : 2; simp [bidegreeProjCLM_eq_zero_of_add_ne V hpq]

/-- Complex-linearity of `Complex.testFormBidegreeProjCLM`. -/
@[simp]
theorem testFormBidegreeProjCLM_smul_complex {Ω : Opens V} {k : ℕ} (p q : ℕ) (c : ℂ)
    (ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)) :
    testFormBidegreeProjCLM Ω k p q (c • ω) = c • testFormBidegreeProjCLM Ω k p q ω := by
  ext x : 1; simp

/-- Orthogonality and idempotence of `Complex.testFormBidegreeProjCLM`. -/
@[simp]
theorem testFormBidegreeProjCLM_testFormBidegreeProjCLM {Ω : Opens V} {k : ℕ} (p' q' p q : ℕ)
    (ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)) :
    testFormBidegreeProjCLM Ω k p' q' (testFormBidegreeProjCLM Ω k p q ω) =
      if p' = p ∧ q' = q then testFormBidegreeProjCLM Ω k p q ω else 0 := by
  ext x : 1
  simp only [testFormBidegreeProjCLM_apply, bidegreeProjCLM_bidegreeProjCLM]
  split_ifs <;> rfl

/-- Idempotence of `Complex.testFormBidegreeProjCLM`. -/
theorem testFormBidegreeProjCLM_idem {Ω : Opens V} {k : ℕ} (p q : ℕ)
    (ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)) :
    testFormBidegreeProjCLM Ω k p q (testFormBidegreeProjCLM Ω k p q ω) =
      testFormBidegreeProjCLM Ω k p q ω := by
  simp

/-- Every test `k`-form is the sum of its `(p, k - p)`-bidegree components. -/
theorem sum_testFormBidegreeProjCLM {Ω : Opens V} {k : ℕ} (ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)) :
    ∑ p ∈ Finset.range (k + 1), testFormBidegreeProjCLM Ω k p (k - p) ω = ω := by
  ext x : 1
  rw [testFunction_sum_apply]
  exact sum_bidegreeProjCLM (ω x)

/-- Bidegree projection does not enlarge the topological support of a test form. -/
theorem tsupport_testFormBidegreeProjCLM_subset {Ω : Opens V} {k : ℕ} (p q : ℕ)
    (ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)) :
    tsupport (testFormBidegreeProjCLM Ω k p q ω : V → V [⋀^Fin k]→L[ℝ] ℂ) ⊆ tsupport ω :=
  tsupport_comp_subset (map_zero ((bidegreeProjCLM V k p q).restrictScalars ℝ)) ω

/-- `testFormBidegreeProjCLM` commutes with extension of test forms along open inclusions. -/
@[simp]
theorem testFormBidegreeProjCLM_monoCLM {Ω Ω' : Opens V} {k : ℕ} (p q : ℕ)
    (ω : 𝓓(Ω', V [⋀^Fin k]→L[ℝ] ℂ)) :
    testFormBidegreeProjCLM Ω k p q (TestFunction.monoCLM ℝ ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)) =
      TestFunction.monoCLM ℝ (testFormBidegreeProjCLM Ω' k p q ω) :=
  postcompCLM_monoCLM _ ω

/-- Pointwise complex conjugation on test `k`-forms `𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)`. -/
noncomputable def testFormConjCLM (Ω : Opens V) (k : ℕ) :
    𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ) :=
  TestFunction.postcompCLM (conjFormCLM V k)

/-- Explicit unfolding of `Complex.testFormConjCLM`. -/
theorem testFormConjCLM_def (Ω : Opens V) (k : ℕ) :
    testFormConjCLM Ω k = TestFunction.postcompCLM (conjFormCLM V k) := by rfl

/-- Pointwise evaluation of `Complex.testFormConjCLM`. -/
@[simp, grind =]
theorem testFormConjCLM_apply {Ω : Opens V} {k : ℕ} (ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)) (x : V) :
    testFormConjCLM Ω k ω x = conjFormCLM V k (ω x) := by rfl

/-- Conjugate-linearity of `Complex.testFormConjCLM` with respect to complex scalars. -/
@[simp]
theorem testFormConjCLM_smul_complex {Ω : Opens V} {k : ℕ} (c : ℂ)
    (ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)) :
    testFormConjCLM Ω k (c • ω) = star c • testFormConjCLM Ω k ω := by
  ext x : 1; simp

/-- `Complex.testFormConjCLM` is an involution. -/
@[simp]
theorem testFormConjCLM_testFormConjCLM {Ω : Opens V} {k : ℕ} (ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)) :
    testFormConjCLM Ω k (testFormConjCLM Ω k ω) = ω := by
  ext x : 1; simp

/-- Conjugation on test forms swaps the `(p, q)` and `(q, p)` bidegree projections. -/
theorem testFormConjCLM_testFormBidegreeProjCLM {Ω : Opens V} {k : ℕ} (p q : ℕ)
    (ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)) :
    testFormConjCLM Ω k (testFormBidegreeProjCLM Ω k p q ω) =
      testFormBidegreeProjCLM Ω k q p (testFormConjCLM Ω k ω) := by
  ext x : 1; exact conjFormCLM_bidegreeProjCLM p q (ω x)

/-- Conjugation on test forms commutes with extension along open inclusions. -/
@[simp]
theorem testFormConjCLM_monoCLM {Ω Ω' : Opens V} {k : ℕ} (ω : 𝓓(Ω', V [⋀^Fin k]→L[ℝ] ℂ)) :
    testFormConjCLM Ω k (TestFunction.monoCLM ℝ ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)) =
      TestFunction.monoCLM ℝ (testFormConjCLM Ω' k ω) :=
  postcompCLM_monoCLM _ ω

/-- Conjugation does not enlarge the topological support of a test form. -/
theorem tsupport_testFormConjCLM_subset {Ω : Opens V} {k : ℕ} (ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)) :
    tsupport (testFormConjCLM Ω k ω : V → V [⋀^Fin k]→L[ℝ] ℂ) ⊆ tsupport ω :=
  tsupport_comp_subset (map_zero (conjFormCLM V k)) ω

private lemma testFormConjCLM_extDerivCLM {Ω : Opens V} {k : ℕ} (ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)) :
    testFormConjCLM Ω (k + 1) (TestFunction.extDerivCLM ω) =
      TestFunction.extDerivCLM (testFormConjCLM Ω k ω) := by
  ext x : 1
  rw [testFormConjCLM_apply, TestFunction.extDerivCLM_apply, TestFunction.extDerivCLM_apply]
  have hfun : (testFormConjCLM Ω k ω : V → V [⋀^Fin k]→L[ℝ] ℂ) =
      fun y ↦ Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap (ω y) := rfl
  rw [hfun, ContinuousLinearMap.extDeriv_compContinuousAlternatingMap
    Complex.conjCLE.toContinuousLinearMap (ω.contDiff.differentiable (by simp) x)]
  rfl

private lemma extDerivCLM_smul_complex {Ω : Opens V} {k : ℕ} (c : ℂ)
    (ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)) :
    TestFunction.extDerivCLM (c • ω) = c • TestFunction.extDerivCLM ω := by
  ext x : 1
  change TestFunction.extDerivCLM (c • ω) x = c • TestFunction.extDerivCLM ω x
  rw [TestFunction.extDerivCLM_apply, TestFunction.extDerivCLM_apply]
  exact TauCeti.extDeriv_smul_field c (ω : V → V [⋀^Fin k]→L[ℝ] ℂ)

/-- The Dolbeault `∂`-operator on test `k`-forms `𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)`, sending each
`(p, k - p)`-component to the `(p + 1, k - p)`-component of its exterior derivative. -/
noncomputable def testFormDelCLM (Ω : Opens V) (k : ℕ) :
    𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℂ) :=
  ∑ p ∈ Finset.range (k + 1),
    testFormBidegreeProjCLM Ω (k + 1) (p + 1) (k - p) ∘L
      TestFunction.extDerivCLM ∘L testFormBidegreeProjCLM Ω k p (k - p)

/-- Explicit unfolding of `Complex.testFormDelCLM`. -/
theorem testFormDelCLM_def (Ω : Opens V) (k : ℕ) :
    testFormDelCLM Ω k =
      ∑ p ∈ Finset.range (k + 1),
        testFormBidegreeProjCLM Ω (k + 1) (p + 1) (k - p) ∘L
          TestFunction.extDerivCLM ∘L testFormBidegreeProjCLM Ω k p (k - p) := by rfl

/-- The Dolbeault `∂̄`-operator on test `k`-forms `𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)`, sending each
`(p, k - p)`-component to the `(p, k - p + 1)`-component of its exterior derivative. -/
noncomputable def testFormDbarCLM (Ω : Opens V) (k : ℕ) :
    𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] 𝓓(Ω, V [⋀^Fin (k + 1)]→L[ℝ] ℂ) :=
  ∑ p ∈ Finset.range (k + 1),
    testFormBidegreeProjCLM Ω (k + 1) p (k - p + 1) ∘L
      TestFunction.extDerivCLM ∘L testFormBidegreeProjCLM Ω k p (k - p)

/-- Explicit unfolding of `Complex.testFormDbarCLM`. -/
theorem testFormDbarCLM_def (Ω : Opens V) (k : ℕ) :
    testFormDbarCLM Ω k =
      ∑ p ∈ Finset.range (k + 1),
        testFormBidegreeProjCLM Ω (k + 1) p (k - p + 1) ∘L
          TestFunction.extDerivCLM ∘L testFormBidegreeProjCLM Ω k p (k - p) := by rfl

/-- On a pure `(p, q)` test form (with `p + q = k`), `∂` is the `(p + 1, q)`-projection of `d`. -/
theorem testFormDelCLM_of_isPure {Ω : Opens V} {k p q : ℕ} (hpq : p + q = k)
    {ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)} (hω : testFormBidegreeProjCLM Ω k p q ω = ω) :
    testFormDelCLM Ω k ω =
      testFormBidegreeProjCLM Ω (k + 1) (p + 1) q (TestFunction.extDerivCLM ω) := by
  rw [testFormDelCLM_def, FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single p]
  · have hq : k - p = q := by omega
    simp [hq, hω]
  · intro r _ hrp
    simp only [ContinuousLinearMap.comp_apply]
    rw [← hω, testFormBidegreeProjCLM_testFormBidegreeProjCLM]
    simp [hrp]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- On a pure `(p, q)` test form (with `p + q = k`), `∂̄` is the `(p, q + 1)`-projection of `d`. -/
theorem testFormDbarCLM_of_isPure {Ω : Opens V} {k p q : ℕ} (hpq : p + q = k)
    {ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)} (hω : testFormBidegreeProjCLM Ω k p q ω = ω) :
    testFormDbarCLM Ω k ω =
      testFormBidegreeProjCLM Ω (k + 1) p (q + 1) (TestFunction.extDerivCLM ω) := by
  rw [testFormDbarCLM_def, FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single p]
  · have hq : k - p = q := by omega
    simp [hq, hω]
  · intro r _ hrp
    simp only [ContinuousLinearMap.comp_apply]
    rw [← hω, testFormBidegreeProjCLM_testFormBidegreeProjCLM]
    simp [hrp]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- **Dolbeault–de Rham splitting `∂ + ∂̄ = d`** on test forms. -/
theorem testFormDelCLM_add_testFormDbarCLM {Ω : Opens V} {k : ℕ} (ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)) :
    testFormDelCLM Ω k ω + testFormDbarCLM Ω k ω = TestFunction.extDerivCLM ω := by
  rw [testFormDelCLM_def, testFormDbarCLM_def, FunLike.coe_sum, FunLike.coe_sum,
    Finset.sum_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
  have hterm : ∀ p ∈ Finset.range (k + 1),
      (testFormBidegreeProjCLM Ω (k + 1) (p + 1) (k - p) ∘L TestFunction.extDerivCLM ∘L
        testFormBidegreeProjCLM Ω k p (k - p)) ω +
      (testFormBidegreeProjCLM Ω (k + 1) p (k - p + 1) ∘L TestFunction.extDerivCLM ∘L
        testFormBidegreeProjCLM Ω k p (k - p)) ω =
      TestFunction.extDerivCLM (testFormBidegreeProjCLM Ω k p (k - p) ω) := fun p hp ↦ by
    have hpk : p + (k - p) = k :=
      Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
    ext x : 1
    change bidegreeProjCLM V (k + 1) (p + 1) (k - p)
        (TestFunction.extDerivCLM (testFormBidegreeProjCLM Ω k p (k - p) ω) x) +
      bidegreeProjCLM V (k + 1) p (k - p + 1)
        (TestFunction.extDerivCLM (testFormBidegreeProjCLM Ω k p (k - p) ω) x) =
      TestFunction.extDerivCLM (testFormBidegreeProjCLM Ω k p (k - p) ω) x
    simp only [TestFunction.extDerivCLM_apply]
    exact (extDeriv_eq_add_of_isPureBidegreeForm hpk
      (fun y ↦ isPureBidegreeForm_bidegreeProjCLM p (k - p) (ω y))
      (fun y ↦ (testFormBidegreeProjCLM Ω k p (k - p) ω).contDiff.differentiable (by simp) y)
      x).symm
  rw [Finset.sum_congr rfl hterm, ← map_sum, sum_testFormBidegreeProjCLM]

private lemma testFormDelDbar_sq_of_isPure {Ω : Opens V} {k p q : ℕ} (hpq : p + q = k)
    {ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)} (hω : testFormBidegreeProjCLM Ω k p q ω = ω) :
    testFormDelCLM Ω (k + 1) (testFormDelCLM Ω k ω) = 0 ∧
      testFormDbarCLM Ω (k + 1) (testFormDbarCLM Ω k ω) = 0 ∧
      testFormDelCLM Ω (k + 1) (testFormDbarCLM Ω k ω) +
        testFormDbarCLM Ω (k + 1) (testFormDelCLM Ω k ω) = 0 := by
  have hp_del : testFormBidegreeProjCLM Ω (k + 1) (p + 1) q (testFormDelCLM Ω k ω) =
      testFormDelCLM Ω k ω := by rw [testFormDelCLM_of_isPure hpq hω, testFormBidegreeProjCLM_idem]
  have hp_dbar : testFormBidegreeProjCLM Ω (k + 1) p (q + 1) (testFormDbarCLM Ω k ω) =
      testFormDbarCLM Ω k ω := by
    rw [testFormDbarCLM_of_isPure hpq hω, testFormBidegreeProjCLM_idem]
  have hdd : testFormDelCLM Ω (k + 1) (testFormDelCLM Ω k ω) +
      (testFormDelCLM Ω (k + 1) (testFormDbarCLM Ω k ω) +
        testFormDbarCLM Ω (k + 1) (testFormDelCLM Ω k ω)) +
      testFormDbarCLM Ω (k + 1) (testFormDbarCLM Ω k ω) = 0 := by
    have h0 := TestFunction.extDerivCLM_extDerivCLM ω
    rw [← testFormDelCLM_add_testFormDbarCLM (TestFunction.extDerivCLM ω),
      ← testFormDelCLM_add_testFormDbarCLM ω, map_add, map_add] at h0
    abel_nf at h0 ⊢; exact h0
  have hp1 : testFormBidegreeProjCLM Ω (k + 2) (p + 2) q
      (testFormDelCLM Ω (k + 1) (testFormDelCLM Ω k ω)) =
      testFormDelCLM Ω (k + 1) (testFormDelCLM Ω k ω) := by
    rw [testFormDelCLM_of_isPure (by omega : (p + 1) + q = k + 1) hp_del,
      testFormBidegreeProjCLM_idem]
  have hp2 : testFormBidegreeProjCLM Ω (k + 2) (p + 1) (q + 1)
      (testFormDelCLM Ω (k + 1) (testFormDbarCLM Ω k ω) +
        testFormDbarCLM Ω (k + 1) (testFormDelCLM Ω k ω)) =
      testFormDelCLM Ω (k + 1) (testFormDbarCLM Ω k ω) +
        testFormDbarCLM Ω (k + 1) (testFormDelCLM Ω k ω) := by
    rw [map_add, testFormDelCLM_of_isPure (by omega : p + (q + 1) = k + 1) hp_dbar,
      testFormDbarCLM_of_isPure (by omega : (p + 1) + q = k + 1) hp_del,
      testFormBidegreeProjCLM_idem, testFormBidegreeProjCLM_idem]
  have hp3 : testFormBidegreeProjCLM Ω (k + 2) p (q + 2)
      (testFormDbarCLM Ω (k + 1) (testFormDbarCLM Ω k ω)) =
      testFormDbarCLM Ω (k + 1) (testFormDbarCLM Ω k ω) := by
    rw [testFormDbarCLM_of_isPure (by omega : p + (q + 1) = k + 1) hp_dbar,
      testFormBidegreeProjCLM_idem]
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg (testFormBidegreeProjCLM Ω (k + 2) (p + 2) q) hdd
    rw [map_add, map_add, map_zero, ← hp1, ← hp2, ← hp3] at h; simpa [hp1] using h
  · have h := congrArg (testFormBidegreeProjCLM Ω (k + 2) p (q + 2)) hdd
    rw [map_add, map_add, map_zero, ← hp1, ← hp2, ← hp3] at h; simpa [hp3] using h
  · have h := congrArg (testFormBidegreeProjCLM Ω (k + 2) (p + 1) (q + 1)) hdd
    rw [map_add, map_add, map_zero, ← hp1, ← hp2, ← hp3] at h; simpa [hp2] using h

/-- **Dolbeault identity `∂² = 0`** on test forms. -/
@[simp]
theorem testFormDelCLM_testFormDelCLM {Ω : Opens V} {k : ℕ} (ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)) :
    testFormDelCLM Ω (k + 1) (testFormDelCLM Ω k ω) = 0 := by
  rw [← sum_testFormBidegreeProjCLM ω, map_sum, map_sum]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hpk : p + (k - p) = k := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
  exact (testFormDelDbar_sq_of_isPure hpk (testFormBidegreeProjCLM_idem p (k - p) ω)).1

/-- **Dolbeault identity `∂̄² = 0`** on test forms. -/
@[simp]
theorem testFormDbarCLM_testFormDbarCLM {Ω : Opens V} {k : ℕ} (ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)) :
    testFormDbarCLM Ω (k + 1) (testFormDbarCLM Ω k ω) = 0 := by
  rw [← sum_testFormBidegreeProjCLM ω, map_sum, map_sum]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hpk : p + (k - p) = k := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
  exact (testFormDelDbar_sq_of_isPure hpk (testFormBidegreeProjCLM_idem p (k - p) ω)).2.1

/-- **Dolbeault anticommutation `∂ ∂̄ + ∂̄ ∂ = 0`** on test forms. -/
theorem testFormDelCLM_dbar_add_dbar_del {Ω : Opens V} {k : ℕ} (ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)) :
    testFormDelCLM Ω (k + 1) (testFormDbarCLM Ω k ω) +
      testFormDbarCLM Ω (k + 1) (testFormDelCLM Ω k ω) = 0 := by
  rw [← sum_testFormBidegreeProjCLM ω, map_sum, map_sum, map_sum, map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hpk : p + (k - p) = k := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
  exact (testFormDelDbar_sq_of_isPure hpk (testFormBidegreeProjCLM_idem p (k - p) ω)).2.2

/-- Complex-linearity of `Complex.testFormDelCLM`. -/
@[simp]
theorem testFormDelCLM_smul_complex {Ω : Opens V} {k : ℕ} (c : ℂ) (ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)) :
    testFormDelCLM Ω k (c • ω) = c • testFormDelCLM Ω k ω := by
  rw [testFormDelCLM_def, FunLike.coe_sum, Finset.sum_apply, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    simp only [ContinuousLinearMap.comp_apply, testFormBidegreeProjCLM_smul_complex,
      extDerivCLM_smul_complex]

/-- Complex-linearity of `Complex.testFormDbarCLM`. -/
@[simp]
theorem testFormDbarCLM_smul_complex {Ω : Opens V} {k : ℕ} (c : ℂ) (ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)) :
    testFormDbarCLM Ω k (c • ω) = c • testFormDbarCLM Ω k ω := by
  rw [testFormDbarCLM_def, FunLike.coe_sum, Finset.sum_apply, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    simp only [ContinuousLinearMap.comp_apply, testFormBidegreeProjCLM_smul_complex,
      extDerivCLM_smul_complex]

/-- Complex conjugation intertwines `∂` with `∂̄`: `conj (∂ ω) = ∂̄ (conj ω)`. -/
theorem testFormConjCLM_testFormDelCLM {Ω : Opens V} {k : ℕ} (ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)) :
    testFormConjCLM Ω (k + 1) (testFormDelCLM Ω k ω) =
      testFormDbarCLM Ω k (testFormConjCLM Ω k ω) := by
  rw [testFormDelCLM_def, testFormDbarCLM_def, FunLike.coe_sum, FunLike.coe_sum,
    Finset.sum_apply, Finset.sum_apply, map_sum]
  have hstep : ∀ p ∈ Finset.range (k + 1),
      testFormConjCLM Ω (k + 1)
          ((testFormBidegreeProjCLM Ω (k + 1) (p + 1) (k - p) ∘L TestFunction.extDerivCLM ∘L
            testFormBidegreeProjCLM Ω k p (k - p)) ω) =
        (testFormBidegreeProjCLM Ω (k + 1) (k - p) (p + 1) ∘L TestFunction.extDerivCLM ∘L
          testFormBidegreeProjCLM Ω k (k - p) p) (testFormConjCLM Ω k ω) := fun p _ ↦ by
    simp only [ContinuousLinearMap.comp_apply, testFormConjCLM_testFormBidegreeProjCLM,
      testFormConjCLM_extDerivCLM]
  rw [Finset.sum_congr rfl hstep]
  refine Finset.sum_nbij' (fun p ↦ k - p) (fun q ↦ k - q)
    (fun p hp ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hp; omega))
    (fun q hq ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hq; omega))
    (fun p hp ↦ by have := Finset.mem_range.mp hp; omega)
    (fun q hq ↦ by have := Finset.mem_range.mp hq; omega)
    fun p hp ↦ by rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))]

/-- Complex conjugation intertwines `∂̄` with `∂`: `conj (∂̄ ω) = ∂ (conj ω)`. -/
theorem testFormConjCLM_testFormDbarCLM {Ω : Opens V} {k : ℕ} (ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)) :
    testFormConjCLM Ω (k + 1) (testFormDbarCLM Ω k ω) =
      testFormDelCLM Ω k (testFormConjCLM Ω k ω) := by
  have h := congrArg (testFormConjCLM Ω (k + 1))
    (testFormConjCLM_testFormDelCLM (testFormConjCLM Ω k ω))
  simpa using h.symm

/-- `testFormDelCLM` commutes with extension of test forms along open inclusions. -/
@[simp]
theorem testFormDelCLM_monoCLM {Ω Ω' : Opens V} {k : ℕ} (ω : 𝓓(Ω', V [⋀^Fin k]→L[ℝ] ℂ)) :
    testFormDelCLM Ω k (TestFunction.monoCLM ℝ ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)) =
      TestFunction.monoCLM ℝ (testFormDelCLM Ω' k ω) := by
  rw [testFormDelCLM_def, testFormDelCLM_def, FunLike.coe_sum, FunLike.coe_sum,
    Finset.sum_apply, Finset.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    simp only [ContinuousLinearMap.comp_apply, testFormBidegreeProjCLM_monoCLM,
      TestFunction.extDerivCLM_monoCLM]

/-- `testFormDbarCLM` commutes with extension of test forms along open inclusions. -/
@[simp]
theorem testFormDbarCLM_monoCLM {Ω Ω' : Opens V} {k : ℕ} (ω : 𝓓(Ω', V [⋀^Fin k]→L[ℝ] ℂ)) :
    testFormDbarCLM Ω k (TestFunction.monoCLM ℝ ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)) =
      TestFunction.monoCLM ℝ (testFormDbarCLM Ω' k ω) := by
  rw [testFormDbarCLM_def, testFormDbarCLM_def, FunLike.coe_sum, FunLike.coe_sum,
    Finset.sum_apply, Finset.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    simp only [ContinuousLinearMap.comp_apply, testFormBidegreeProjCLM_monoCLM,
      TestFunction.extDerivCLM_monoCLM]

private lemma tsupport_testFunction_finset_sum_subset {ι : Type*} {Ω : Opens V} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) (f : ι → 𝓓(Ω, F)) {U : Set V}
    (hf : ∀ i ∈ s, tsupport (f i : V → F) ⊆ U) :
    tsupport ((∑ i ∈ s, f i : 𝓓(Ω, F)) : V → F) ⊆ U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hcoe : ((f a + ∑ i ∈ s, f i : 𝓓(Ω, F)) : V → F) =
        (f a : V → F) + ((∑ i ∈ s, f i : 𝓓(Ω, F)) : V → F) := rfl
    rw [hcoe]
    exact (tsupport_add _ _).trans <| Set.union_subset (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `testFormDelCLM` does not enlarge the topological support of a test form. -/
theorem tsupport_testFormDelCLM_subset {Ω : Opens V} {k : ℕ} (ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)) :
    tsupport (testFormDelCLM Ω k ω : V → V [⋀^Fin (k + 1)]→L[ℝ] ℂ) ⊆ tsupport ω := by
  rw [testFormDelCLM_def, FunLike.coe_sum, Finset.sum_apply]
  exact tsupport_testFunction_finset_sum_subset _ _ fun p _ ↦
    (tsupport_testFormBidegreeProjCLM_subset _ _ _).trans <|
      (TestFunction.tsupport_extDerivCLM_subset _).trans
        (tsupport_testFormBidegreeProjCLM_subset _ _ _)

/-- `testFormDbarCLM` does not enlarge the topological support of a test form. -/
theorem tsupport_testFormDbarCLM_subset {Ω : Opens V} {k : ℕ} (ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)) :
    tsupport (testFormDbarCLM Ω k ω : V → V [⋀^Fin (k + 1)]→L[ℝ] ℂ) ⊆ tsupport ω := by
  rw [testFormDbarCLM_def, FunLike.coe_sum, Finset.sum_apply]
  exact tsupport_testFunction_finset_sum_subset _ _ fun p _ ↦
    (tsupport_testFormBidegreeProjCLM_subset _ _ _).trans <|
      (TestFunction.tsupport_extDerivCLM_subset _).trans
        (tsupport_testFormBidegreeProjCLM_subset _ _ _)

end TestFormDolbeault

end Complex
