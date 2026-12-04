module

public import PaperLib.Geometry.SpaceForm.Quermassintegral.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PaperLib.Geometry.GeometricFlow.DeSitterDet
import PaperLib.Geometry.GeometricFlow.DeSitterForms
import PaperLib.Geometry.GeometricFlow.DeSitterGraphs
import PaperLib.Geometry.SpaceForm.Quermassintegral.ModelBalls

/-!
# Solanes–Teufel First Variation Formula for De Sitter Curvature Integrals

Proof under standard Lean axioms of the Solanes–Teufel Lorentzian Reilly first variation formula
for all normalized curvature integrals $I_k^*(K_t) = \int_{\partial^+ K_t} E_k(\kappa^*)\,d\mu$
($0 \le k \le n$, $n \ge 1$) along any smooth $1$-parameter family of spacelike coordinate slabs
in de Sitter space $\overline{\mathbb{S}_+^{n,1}}$.

## Main results

* `PaperLib.SpaceForm.solanes_teufel_deSitter_variation`: first variation formula for
  `SpaceForm.deSitterCurvIntegral k (SpaceForm.deSitterCoordSlab (ρ t))` for all $0 \le k \le n$.

## References

* G. Solanes and E. Teufel, *Integral geometry in constant curvature Lorentz spaces*,
  Manuscripta Math. 118 (2005), 411–423.
* C. Gerhardt, *Inverse curvature flows in hyperbolic space*,
  J. Differential Geom. 89 (2011), 487–527.
-/

public section
open PaperLib.Geometry.GeometricFlow
noncomputable section

open Filter Function MeasureTheory Metric Module Set TauCeti
open scoped Matrix RealInnerProductSpace Topology

namespace PaperLib.SpaceForm

/-! ### 1. Finite-Sum Continuity, Integrability, and Determinant Calculus Helpers -/

private lemma continuousOn_finset_sum_real {X ι : Type*} [TopologicalSpace X] {S : Set X}
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
  continuousOn_univ.mp (continuousOn_finset_sum_real s f fun i hi ↦ (hf i hi).continuousOn)

private lemma hasDerivWithinAt_finset_prod_real {ι : Type*} [DecidableEq ι] {I : Set ℝ} {t₀ : ℝ}
    (s : Finset ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ)
    (hf : ∀ i ∈ s, HasDerivWithinAt (f i) (f' i) I t₀) :
    HasDerivWithinAt (fun t ↦ ∏ i ∈ s, f i t)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j t₀) * f' i) I t₀ := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivWithinAt_const t₀ I (1 : ℝ)
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hmul := hfa.mul hfs
    have hfun : (fun t ↦ ∏ i ∈ insert a s, f i t) = fun t ↦ f a t * ∏ i ∈ s, f i t :=
      funext fun t ↦ Finset.prod_insert ha
    rw [hfun]
    refine hmul.congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, mul_comm (f' a)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    have herase : (insert a s).erase i = insert a (s.erase i) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hx, h⟩ ↦ h.elim Or.inl (fun hxs ↦ Or.inr ⟨hx, hxs⟩),
        fun h ↦ h.elim (fun hxa ↦ ⟨hxa ▸ hne, Or.inl hxa⟩)
          (fun ⟨hx, hxs⟩ ↦ ⟨hx, Or.inr hxs⟩)⟩
    rw [herase, Finset.prod_insert (by simp [ha]), mul_assoc]

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma continuous_det2 {n : ℕ} {X : Type*} [TopologicalSpace X]
    {v₀ v₁ : X → SpaceForm.DeSitterAmbient n}
    {w : Fin n → X → SpaceForm.DeSitterAmbient n}
    (hv₀ : Continuous v₀) (hv₁ : Continuous v₁) (hw : ∀ i, Continuous (w i)) :
    Continuous (fun x ↦ det2 (v₀ x) (v₁ x) (fun i ↦ w i x)) := by
  let row : Fin (n + 2) → X → SpaceForm.DeSitterAmbient n := Fin.cons v₀ (Fin.cons v₁ w)
  have hrow_eq : ∀ x, Fin.cons (v₀ x) (Fin.cons (v₁ x) (fun i ↦ w i x)) = fun r ↦ row r x :=
    fun x ↦ funext fun r ↦ Fin.cases rfl (fun r' ↦ Fin.cases rfl (fun _ ↦ rfl) r') r
  have h : (fun x ↦ det2 (v₀ x) (v₁ x) (fun i ↦ w i x)) =
      fun x ↦ Matrix.det (Matrix.of fun r c : Fin (n + 2) ↦
        Fin.cons (α := fun _ ↦ ℝ) (row r x).1 (fun j ↦ (row r x).2 j) c) :=
    funext fun x ↦ by simp only [det2_def, hrow_eq x]; rfl
  rw [h]
  refine Continuous.matrix_det (continuous_pi fun r ↦ continuous_pi fun c ↦ ?_)
  have hrow : Continuous (row r) := Fin.cases hv₀ (Fin.cases hv₁ hw) r
  refine Fin.cases (continuous_fst.comp hrow) (fun j ↦ ?_) c
  exact (PiLp.continuous_apply 2 _ j).comp (continuous_snd.comp hrow)

private lemma continuousOn_det2 {n : ℕ} {X : Type*} [TopologicalSpace X] {S : Set X}
    {v₀ v₁ : X → SpaceForm.DeSitterAmbient n}
    {w : Fin n → X → SpaceForm.DeSitterAmbient n}
    (hv₀ : ContinuousOn v₀ S) (hv₁ : ContinuousOn v₁ S) (hw : ∀ i, ContinuousOn (w i) S) :
    ContinuousOn (fun x ↦ det2 (v₀ x) (v₁ x) (fun i ↦ w i x)) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_det2 (continuousOn_iff_continuous_domRestrict.mp hv₀)
    (continuousOn_iff_continuous_domRestrict.mp hv₁)
    (fun i ↦ continuousOn_iff_continuous_domRestrict.mp (hw i))

private lemma hasDerivWithinAt_det2 {n : ℕ} {I : Set ℝ} {t₀ : ℝ}
    {v₀ v₁ : ℝ → SpaceForm.DeSitterAmbient n}
    {w : Fin n → ℝ → SpaceForm.DeSitterAmbient n}
    {v₀' v₁' : SpaceForm.DeSitterAmbient n}
    {w' : Fin n → SpaceForm.DeSitterAmbient n}
    (hv₀ : HasDerivWithinAt v₀ v₀' I t₀) (hv₁ : HasDerivWithinAt v₁ v₁' I t₀)
    (hw : ∀ i, HasDerivWithinAt (w i) (w' i) I t₀) :
    HasDerivWithinAt (fun t ↦ det2 (v₀ t) (v₁ t) (fun i ↦ w i t))
      (det2 v₀' (v₁ t₀) (fun i ↦ w i t₀) +
        det2 (v₀ t₀) v₁' (fun i ↦ w i t₀) +
        ∑ m : Fin n, det2 (v₀ t₀) (v₁ t₀) (Function.update (fun i ↦ w i t₀) m (w' m))) I t₀ := by
  let vec : Fin (n + 2) → ℝ → SpaceForm.DeSitterAmbient n := Fin.cons v₀ (Fin.cons v₁ w)
  let vec' : Fin (n + 2) → SpaceForm.DeSitterAmbient n := Fin.cons v₀' (Fin.cons v₁' w')
  have hvec : ∀ a : Fin (n + 2), HasDerivWithinAt (vec a) (vec' a) I t₀ := fun a ↦
    Fin.cases hv₀ (Fin.cases hv₁ hw) a
  have hdet_eq : (fun t ↦ det2 (v₀ t) (v₁ t) (fun i ↦ w i t)) =
      fun t ↦ ∑ σ : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign σ : ℝ) *
        ∏ a : Fin (n + 2),
          Fin.cons (α := fun _ ↦ ℝ) (vec a t).1 (fun j ↦ (vec a t).2 j) (σ a) := by
    funext t
    have hvec_eq : Fin.cons (v₀ t) (Fin.cons (v₁ t) (fun i ↦ w i t)) = fun a ↦ vec a t :=
      funext fun a ↦ Fin.cases rfl (fun a' ↦ Fin.cases rfl (fun _ ↦ rfl) a') a
    rw [det2_def, hvec_eq]
    change Matrix.det (Matrix.of fun a c : Fin (n + 2) ↦
        Fin.cons (α := fun _ ↦ ℝ) (vec a t).1 (fun j ↦ (vec a t).2 j) c) = _
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  have hcoord : ∀ (a : Fin (n + 2)) (c : Fin (n + 2)),
      HasDerivWithinAt (fun t ↦ Fin.cons (α := fun _ ↦ ℝ) (vec a t).1 (fun j ↦ (vec a t).2 j) c)
        (Fin.cons (α := fun _ ↦ ℝ) (vec' a).1 (fun j ↦ (vec' a).2 j) c) I t₀ := fun a c ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) c
    · simp only [Fin.cons_zero]
      exact ((ContinuousLinearMap.fst ℝ ℝ (SpaceForm.EuclideanAmbient n)).hasFDerivAt
        (x := vec a t₀)).comp_hasDerivWithinAt t₀ (hvec a)
    · simp only [Fin.cons_succ]
      have hproj : HasFDerivAt (fun x : SpaceForm.DeSitterAmbient n ↦ x.2 j)
          ((EuclideanSpace.proj j).comp
            (ContinuousLinearMap.snd ℝ ℝ (SpaceForm.EuclideanAmbient n))) (vec a t₀) :=
        ((EuclideanSpace.proj j).comp
          (ContinuousLinearMap.snd ℝ ℝ (SpaceForm.EuclideanAmbient n))).hasFDerivAt
      exact hproj.comp_hasDerivWithinAt t₀ (hvec a)
  have hsum : HasDerivWithinAt
      (fun t ↦ ∑ σ : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign σ : ℝ) *
        ∏ a : Fin (n + 2),
          Fin.cons (α := fun _ ↦ ℝ) (vec a t).1 (fun j ↦ (vec a t).2 j) (σ a))
      (∑ σ : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign σ : ℝ) *
        ∑ k : Fin (n + 2),
          (∏ a ∈ Finset.univ.erase k,
              Fin.cons (α := fun _ ↦ ℝ) (vec a t₀).1 (fun j ↦ (vec a t₀).2 j) (σ a)) *
            Fin.cons (α := fun _ ↦ ℝ) (vec' k).1 (fun j ↦ (vec' k).2 j) (σ k)) I t₀ := by
    refine HasDerivWithinAt.fun_sum fun σ _ ↦ ?_
    refine (hasDerivWithinAt_finset_prod_real Finset.univ _ _
      fun a _ ↦ hcoord a (σ a)).const_mul _
  rw [hdet_eq]
  refine hsum.congr_deriv ?_
  have hswap : ∀ k : Fin (n + 2),
      ∑ σ : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign σ : ℝ) *
        ((∏ a ∈ Finset.univ.erase k,
            Fin.cons (α := fun _ ↦ ℝ) (vec a t₀).1 (fun j ↦ (vec a t₀).2 j) (σ a)) *
          Fin.cons (α := fun _ ↦ ℝ) (vec' k).1 (fun j ↦ (vec' k).2 j) (σ k)) =
      ambientDet n (Function.update (fun a ↦ vec a t₀) k (vec' k)) := fun k ↦ by
    change _ = Matrix.det (Matrix.of fun a c : Fin (n + 2) ↦
      Fin.cons (α := fun _ ↦ ℝ) (Function.update (fun a ↦ vec a t₀) k (vec' k) a).1
        (fun j ↦ (Function.update (fun a ↦ vec a t₀) k (vec' k) a).2 j) c)
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), mul_comm]
    congr 1
    · simp [Function.update]
    · refine Finset.prod_congr rfl fun a ha ↦ ?_
      have hne : a ≠ k := Finset.ne_of_mem_erase ha
      simp [Function.update, hne]
  calc ∑ σ : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign σ : ℝ) *
          ∑ k : Fin (n + 2),
            (∏ a ∈ Finset.univ.erase k,
                Fin.cons (α := fun _ ↦ ℝ) (vec a t₀).1 (fun j ↦ (vec a t₀).2 j) (σ a)) *
              Fin.cons (α := fun _ ↦ ℝ) (vec' k).1 (fun j ↦ (vec' k).2 j) (σ k)
      = ∑ k : Fin (n + 2), ∑ σ : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign σ : ℝ) *
          ((∏ a ∈ Finset.univ.erase k,
              Fin.cons (α := fun _ ↦ ℝ) (vec a t₀).1 (fun j ↦ (vec a t₀).2 j) (σ a)) *
            Fin.cons (α := fun _ ↦ ℝ) (vec' k).1 (fun j ↦ (vec' k).2 j) (σ k)) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ k : Fin (n + 2), ambientDet n (Function.update (fun a ↦ vec a t₀) k (vec' k)) :=
        Finset.sum_congr rfl fun k _ ↦ hswap k
    _ = det2 v₀' (v₁ t₀) (fun i ↦ w i t₀) + det2 (v₀ t₀) v₁' (fun i ↦ w i t₀) +
        ∑ m : Fin n, det2 (v₀ t₀) (v₁ t₀) (Function.update (fun i ↦ w i t₀) m (w' m)) := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
        congr 1
        · congr 1
          · simp only [det2_def]; congr 1; funext a
            refine Fin.cases ?_ (fun a' ↦ Fin.cases ?_ (fun i ↦ ?_) a') a <;>
              simp [vec, vec', Function.update]
          · simp only [det2_def]; congr 1; funext a
            refine Fin.cases ?_ (fun a' ↦ Fin.cases ?_ (fun i ↦ ?_) a') a
            · simp [vec, Function.update]
            · simp [vec', Function.update]
            · have hne : i.succ.succ ≠ Fin.succ (0 : Fin (n + 1)) := fun h ↦
                Fin.succ_ne_zero i (Fin.succ_injective _ h)
              simp only [Function.update_of_ne hne, Fin.cons_succ, vec]
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [det2_def]; congr 1; funext a
          refine Fin.cases ?_ (fun a' ↦ Fin.cases ?_ (fun i ↦ ?_) a') a
          · simp [vec, Function.update, Ne.symm (Fin.succ_ne_zero m.succ)]
          · have hne : Fin.succ (0 : Fin (n + 1)) ≠ m.succ.succ := fun h ↦
              (Fin.succ_ne_zero m) (Fin.succ_injective _ h).symm
            simp only [Function.update_of_ne hne, Fin.cons_succ, Fin.cons_zero, vec]
          · by_cases hi : i = m
            · subst hi; simp [vec', Function.update]
            · have hne : i.succ.succ ≠ m.succ.succ := fun h ↦
                hi (Fin.succ_injective _ (Fin.succ_injective _ h))
              simp only [Function.update_of_ne hne, Function.update_of_ne hi, Fin.cons_succ, vec]

/-! ### 2. Continuity of Weighted Principal Curvatures, Mixed Partials, and Lorentz Speed -/

private lemma continuous_deSitterCurv_weighted {n : ℕ} (hn : 1 ≤ n)
    {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ) {k : ℕ} (hk : k ≤ n) :
    Continuous (fun θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 ↦
      normElemSymm k
        (SpaceForm.deSitterPrincipalCurvatures (SpaceForm.deSitterCoordSlab ρ) θ) *
        (Real.cosh (ρ θ) ^ n * SpaceForm.deSitterTilt ρ θ)) := by
  let V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.vandermonde (fun j : Fin (n + 1) ↦ (j : ℝ))
  have hVdet : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne (ne_of_gt hj)))
  have hVmul : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hVdet)
  let k' : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  let Φ : Fin (n + 1) → Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ := fun j θ ↦
    sphereFormContract (θ : SpaceForm.EuclideanAmbient n)
      (dsExtNu ρ (θ : SpaceForm.EuclideanAmbient n))
      (dsExtY ρ (θ : SpaceForm.EuclideanAmbient n))
      (fun r ↦ fderiv ℝ (dsExtZ ρ (j : ℝ)) (θ : SpaceForm.EuclideanAmbient n)
        (EuclideanSpace.single r 1))
  have hΦ_cont : ∀ j : Fin (n + 1), Continuous (Φ j) := fun j ↦ by
    have hθ_cont : Continuous (fun θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 ↦
        (θ : SpaceForm.EuclideanAmbient n)) := continuous_subtype_val
    have hθ_ne : ∀ θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1,
        (θ : SpaceForm.EuclideanAmbient n) ≠ 0 := fun θ h0 ↦ by
      have h1 := norm_eq_of_mem_sphere θ; simp [h0] at h1
    have hNu_c : Continuous (fun θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 ↦
        dsExtNu ρ (θ : SpaceForm.EuclideanAmbient n)) :=
      (contDiffOn_dsExtNu hρ).continuousOn.comp_continuous hθ_cont hθ_ne
    have hY_c : Continuous (fun θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 ↦
        dsExtY ρ (θ : SpaceForm.EuclideanAmbient n)) :=
      (contDiffOn_dsExtY hρ).continuousOn.comp_continuous hθ_cont hθ_ne
    have hZ_c : ∀ r : Fin (n + 1), Continuous
        (fun θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 ↦
          fderiv ℝ (dsExtZ ρ (j : ℝ)) (θ : SpaceForm.EuclideanAmbient n)
            (EuclideanSpace.single r 1)) := fun r ↦ by
      have hfd : ContinuousOn (fderiv ℝ (dsExtZ ρ (j : ℝ))) {x | x ≠ 0} := by
        have h1 := (contDiffOn_dsExtZ hρ (j : ℝ)).continuousOn_fderivWithin
          isOpen_ne.uniqueDiffOn (by simp)
        exact h1.congr fun x hx ↦ (fderivWithin_of_isOpen isOpen_ne hx).symm
      exact ((ContinuousLinearMap.apply ℝ _
        (EuclideanSpace.single r (1 : ℝ))).continuous.comp_continuousOn hfd).comp_continuous
        hθ_cont hθ_ne
    refine continuous_finset_sum_real Finset.univ _ fun i _ ↦ ?_
    exact (continuous_const.mul ((PiLp.continuous_apply 2 _ i).comp hθ_cont)).mul
      (continuous_det2 hNu_c hY_c fun r ↦ hZ_c (i.succAbove r))
  have hexpr : (fun θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 ↦
      normElemSymm k
        (SpaceForm.deSitterPrincipalCurvatures (SpaceForm.deSitterCoordSlab ρ) θ) *
        (Real.cosh (ρ θ) ^ n * SpaceForm.deSitterTilt ρ θ)) =
      fun θ ↦ (n.choose k : ℝ)⁻¹ * ∑ j : Fin (n + 1), (V⁻¹) k' j * Φ j θ := by
    funext θ
    have hlin : ∑ j : Fin (n + 1), (V⁻¹) k' j * Φ j θ =
        (n.choose k : ℝ) *
          (normElemSymm k
            (SpaceForm.deSitterPrincipalCurvatures (SpaceForm.deSitterCoordSlab ρ) θ) *
            (Real.cosh (ρ θ) ^ n * SpaceForm.deSitterTilt ρ θ)) := by
      have hΦ_eq : ∀ j : Fin (n + 1), Φ j θ =
          ∑ m : Fin (n + 1), V j m *
            ((n.choose (m : ℕ) : ℝ) *
              (normElemSymm (m : ℕ)
                (SpaceForm.deSitterPrincipalCurvatures (SpaceForm.deSitterCoordSlab ρ) θ) *
                (Real.cosh (ρ θ) ^ n * SpaceForm.deSitterTilt ρ θ))) := fun j ↦ by
        dsimp only [Φ]
        rw [sphereFormContract_dsExtZ_eq hn hρ θ (j : ℝ), Finset.sum_mul,
          ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [V, Matrix.vandermonde_apply]; ring
      simp_rw [hΦ_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ m : Fin (n + 1),
          ∑ j : Fin (n + 1), (V⁻¹) k' j * (V j m *
            ((n.choose (m : ℕ) : ℝ) *
              (normElemSymm (m : ℕ)
                (SpaceForm.deSitterPrincipalCurvatures (SpaceForm.deSitterCoordSlab ρ) θ) *
                (Real.cosh (ρ θ) ^ n * SpaceForm.deSitterTilt ρ θ)))) =
          (if k' = m then 1 else 0) *
            ((n.choose (m : ℕ) : ℝ) *
              (normElemSymm (m : ℕ)
                (SpaceForm.deSitterPrincipalCurvatures (SpaceForm.deSitterCoordSlab ρ) θ) *
                (Real.cosh (ρ θ) ^ n * SpaceForm.deSitterTilt ρ θ))) := fun m ↦ by
        simp_rw [← mul_assoc, ← Finset.sum_mul]
        have hent : (∑ j : Fin (n + 1), (V⁻¹) k' j * V j m) = (V⁻¹ * V) k' m := rfl
        rw [hent, hVmul, Matrix.one_apply]
      simp_rw [hinner]
      simp [k']
    rw [hlin, inv_mul_cancel_left₀ hch_pos.ne']
  rw [hexpr]
  exact continuous_const.mul (continuous_finset_sum_real Finset.univ _ fun j _ ↦
    continuous_const.mul (hΦ_cont j))

private lemma convex_nontrivial_mem_closure_interior {I : Set ℝ} {t₀ : ℝ}
    (hI : Convex ℝ I) (ht₀ : t₀ ∈ I) (hsub : ¬I.Subsingleton) :
    t₀ ∈ closure (interior I) := by
  obtain ⟨t₁, ht₁, hne⟩ := (Set.not_subsingleton_iff.mp hsub).exists_ne t₀
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hdist_pos : 0 < |t₁ - t₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let δ : ℝ := min (1 / 2) (ε / (2 * |t₁ - t₀|))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let s : ℝ := (1 - δ) * t₀ + δ * t₁
  have hs_int : s ∈ interior I := by
    rw [mem_interior]
    refine ⟨Ioo (min t₀ t₁) (max t₀ t₁), fun x hx ↦ hI.ordConnected.out
      (by cases min_cases t₀ t₁ <;> simp_all) (by cases max_cases t₀ t₁ <;> simp_all)
      (Ioo_subset_Icc_self hx), isOpen_Ioo, ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_right hlt.le, max_eq_left hlt.le]
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [min_eq_left hgt.le, max_eq_right hgt.le]
      exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨s, hs_int, ?_⟩
  rw [Real.dist_eq, show t₀ - s = -(δ * (t₁ - t₀)) by dsimp only [s]; ring, abs_neg,
    abs_mul, abs_of_pos hδ_pos]
  calc δ * |t₁ - t₀| ≤ (ε / (2 * |t₁ - t₀|)) * |t₁ - t₀| :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hdist_pos.le
    _ = ε / 2 := by field_simp [hdist_pos.ne']
    _ < ε := half_lt_self hε

private lemma hasDerivWithinAt_fderiv_comm {n : ℕ} {I : Set ℝ} {t₀ : ℝ}
    (hI : Convex ℝ I) (ht₀ : t₀ ∈ I) (hsub : ¬I.Subsingleton) (huniqI : UniqueDiffOn ℝ I)
    {F : ℝ × SpaceForm.EuclideanAmbient n → SpaceForm.DeSitterAmbient n}
    (hF : ContDiffOn ℝ ⊤ F (I ×ˢ {x | x ≠ 0}))
    {x : SpaceForm.EuclideanAmbient n} (hx : x ≠ 0) (v : SpaceForm.EuclideanAmbient n) :
    HasDerivWithinAt (fun t ↦ fderiv ℝ (fun y ↦ F (t, y)) x v)
      (fderiv ℝ (fun y ↦ fderivWithin ℝ F (I ×ˢ {z | z ≠ 0}) (t₀, y) (1, 0)) x v) I t₀ := by
  let D : Set (ℝ × SpaceForm.EuclideanAmbient n) := I ×ˢ {z | z ≠ 0}
  have huniqD : UniqueDiffOn ℝ D := huniqI.prod isOpen_ne.uniqueDiffOn
  have hF_fd : ∀ t ∈ I, ∀ y : SpaceForm.EuclideanAmbient n, y ≠ 0 →
      fderiv ℝ (fun z ↦ F (t, z)) y =
        (fderivWithin ℝ F D (t, y)).comp
          (ContinuousLinearMap.inr ℝ ℝ (SpaceForm.EuclideanAmbient n)) := fun t ht y hy ↦ by
    have hFd := (hF.differentiableOn (by simp) (t, y) ⟨ht, hy⟩).hasFDerivWithinAt
    have hinr : HasFDerivAt (fun z : SpaceForm.EuclideanAmbient n ↦ (t, z))
        (ContinuousLinearMap.inr ℝ ℝ (SpaceForm.EuclideanAmbient n)) y :=
      (hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)
    have hcomp := hFd.comp y hinr.hasFDerivWithinAt
      (fun z hz ↦ show (t, z) ∈ D from ⟨ht, hz⟩)
    exact (hcomp.hasFDerivAt (isOpen_ne.mem_nhds hy)).fderiv
  have hF1 : ContDiffOn ℝ ⊤ (fderivWithin ℝ F D) D :=
    hF.fderivWithin huniqD (by simp)
  have h_dt : HasDerivWithinAt (fun t ↦ fderivWithin ℝ F D (t, x) (0, v))
      (fderivWithin ℝ (fderivWithin ℝ F D) D (t₀, x) (1, 0) (0, v)) I t₀ := by
    have h2 := (hF1.differentiableOn (by simp) (t₀, x) ⟨ht₀, hx⟩).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun t : ℝ ↦ (t, x))
        ((1 : ℝ), (0 : SpaceForm.EuclideanAmbient n)) I t₀ :=
      (hasDerivWithinAt_id t₀ I).prodMk (hasDerivWithinAt_const t₀ I x)
    have hcomp := h2.comp_hasDerivWithinAt t₀ hline (fun t ht ↦ show (t, x) ∈ D from ⟨ht, hx⟩)
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply ℝ _ ((0 : ℝ), v)).hasFDerivAt.comp_hasDerivWithinAt t₀ hcomp
  have h_dx : fderiv ℝ (fun y ↦ fderivWithin ℝ F D (t₀, y) (1, 0)) x v =
      fderivWithin ℝ (fderivWithin ℝ F D) D (t₀, x) (0, v) (1, 0) := by
    have h2 := (hF1.differentiableOn (by simp) (t₀, x) ⟨ht₀, hx⟩).hasFDerivWithinAt
    have hinr : HasFDerivAt (fun y : SpaceForm.EuclideanAmbient n ↦ (t₀, y))
        (ContinuousLinearMap.inr ℝ ℝ (SpaceForm.EuclideanAmbient n)) x :=
      (hasFDerivAt_const t₀ x).prodMk (hasFDerivAt_id x)
    have hcomp := h2.comp x hinr.hasFDerivWithinAt
      (fun y hy ↦ show (t₀, y) ∈ D from ⟨ht₀, hy⟩)
    have hev := (ContinuousLinearMap.apply ℝ _
      ((1 : ℝ), (0 : SpaceForm.EuclideanAmbient n))).hasFDerivAt.comp
      x (hcomp.hasFDerivAt (isOpen_ne.mem_nhds hx))
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.inr_apply] using
      congrArg (fun L ↦ L v) hev.fderiv
  have hsymm : fderivWithin ℝ (fderivWithin ℝ F D) D (t₀, x) (1, 0) (0, v) =
      fderivWithin ℝ (fderivWithin ℝ F D) D (t₀, x) (0, v) (1, 0) := by
    let G : ℝ → SpaceForm.DeSitterAmbient n := fun t ↦
      fderivWithin ℝ (fderivWithin ℝ F D) D (t, x) (1, 0) (0, v) -
        fderivWithin ℝ (fderivWithin ℝ F D) D (t, x) (0, v) (1, 0)
    have hF2_cont : ContinuousOn (fderivWithin ℝ (fderivWithin ℝ F D) D) D :=
      hF1.continuousOn_fderivWithin huniqD (by simp)
    have hG_cont : ContinuousOn G I := by
      have hline : ContinuousOn (fun t : ℝ ↦ (t, x)) I :=
        continuousOn_id.prodMk continuousOn_const
      have hcomp := hF2_cont.comp hline (fun t ht ↦ show (t, x) ∈ D from ⟨ht, hx⟩)
      have h1 : ContinuousOn
          (fun t ↦ fderivWithin ℝ (fderivWithin ℝ F D) D (t, x) (1, 0) (0, v)) I :=
        ((ContinuousLinearMap.apply ℝ _ ((0 : ℝ), v)).continuous.comp
          (ContinuousLinearMap.apply ℝ _
            ((1 : ℝ), (0 : SpaceForm.EuclideanAmbient n))).continuous).comp_continuousOn hcomp
      have h2 : ContinuousOn
          (fun t ↦ fderivWithin ℝ (fderivWithin ℝ F D) D (t, x) (0, v) (1, 0)) I :=
        ((ContinuousLinearMap.apply ℝ _
            ((1 : ℝ), (0 : SpaceForm.EuclideanAmbient n))).continuous.comp
          (ContinuousLinearMap.apply ℝ _ ((0 : ℝ), v)).continuous).comp_continuousOn hcomp
      exact h1.sub h2
    have hG_int : ∀ t ∈ interior I, G t = 0 := fun t ht ↦ by
      have hopen : IsOpen (interior I ×ˢ {z : SpaceForm.EuclideanAmbient n | z ≠ 0}) :=
        isOpen_interior.prod isOpen_ne
      have hsubD : interior I ×ˢ {z : SpaceForm.EuclideanAmbient n | z ≠ 0} ⊆ D :=
        Set.prod_mono interior_subset subset_rfl
      have hD_nhds : D ∈ 𝓝 (t, x) :=
        Filter.mem_of_superset (hopen.mem_nhds ⟨ht, hx⟩) hsubD
      have hF_at : ContDiffAt ℝ 2 F (t, x) :=
        (hF.of_le (by simp : (2 : WithTop ℕ∞) ≤ ⊤)).contDiffAt hD_nhds
      have heq1 : fderivWithin ℝ F D =ᶠ[𝓝 (t, x)] fderiv ℝ F := by
        filter_upwards [hopen.mem_nhds ⟨ht, hx⟩] with q hq
        exact fderivWithin_of_mem_nhds (Filter.mem_of_superset (hopen.mem_nhds hq) hsubD)
      have heq2 : fderivWithin ℝ (fderivWithin ℝ F D) D (t, x) = fderiv ℝ (fderiv ℝ F) (t, x) := by
        rw [fderivWithin_of_mem_nhds hD_nhds, heq1.fderiv_eq]
      dsimp only [G]
      rw [heq2, (hF_at.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, v), sub_self]
    have ht₀_cl : t₀ ∈ closure (interior I) :=
      convex_nontrivial_mem_closure_interior hI ht₀ hsub
    have hne_bot : (𝓝[interior I] t₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht₀_cl
    have htend1 : Tendsto G (𝓝[interior I] t₀) (𝓝 (G t₀)) :=
      (hG_cont.continuousWithinAt ht₀).mono interior_subset
    have htend2 : Tendsto G (𝓝[interior I] t₀) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t ht; exact (hG_int t ht).symm)
    exact sub_eq_zero.mp (tendsto_nhds_unique htend1 htend2)
  rw [h_dx, ← hsymm]
  refine h_dt.congr (fun t ht ↦ ?_) ?_
  · rw [hF_fd t ht x hx]; rfl
  · rw [hF_fd t₀ ht₀ x hx]; rfl

private lemma inner_dsExtGrad_sphere_self {n : ℕ}
    {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ)
    (θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1) :
    ⟪dsExtGrad ρ (θ : SpaceForm.EuclideanAmbient n), (θ : SpaceForm.EuclideanAmbient n)⟫ = 0 := by
  have hθn : ‖(θ : SpaceForm.EuclideanAmbient n)‖ = 1 := norm_eq_of_mem_sphere θ
  have hθne : (θ : SpaceForm.EuclideanAmbient n) ≠ 0 := by intro h0; simp [h0] at hθn
  have hinner : ⟪dsExtGrad ρ (θ : SpaceForm.EuclideanAmbient n),
      (θ : SpaceForm.EuclideanAmbient n)⟫ =
      fderiv ℝ (SpaceForm.sphereRadialExt ρ) (θ : SpaceForm.EuclideanAmbient n)
        (θ : SpaceForm.EuclideanAmbient n) := by simp [dsExtGrad_def, hθn]
  rw [hinner]
  have hconst : (fun r : ℝ ↦ SpaceForm.sphereRadialExt ρ
      (r • (θ : SpaceForm.EuclideanAmbient n))) =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ ρ θ := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with r hr
    rw [SpaceForm.sphereRadialExt_def]
    have hrne : r • (θ : SpaceForm.EuclideanAmbient n) ≠ 0 := smul_ne_zero (ne_of_gt hr) hθne
    simp only [hrne, ↓reduceDIte]
    congr 1; apply Subtype.ext
    simp [norm_smul, Real.norm_of_nonneg (le_of_lt hr), hθn, smul_smul,
      inv_mul_cancel₀ (ne_of_gt hr)]
  have hd : HasFDerivAt (SpaceForm.sphereRadialExt ρ)
      (fderiv ℝ (SpaceForm.sphereRadialExt ρ) (θ : SpaceForm.EuclideanAmbient n))
      ((1 : ℝ) • (θ : SpaceForm.EuclideanAmbient n)) := by
    rw [one_smul]
    exact ((hρ.1.differentiableOn (by simp) _ hθne).differentiableAt
      (isOpen_ne.mem_nhds hθne)).hasFDerivAt
  have hsm : HasDerivAt (fun r : ℝ ↦ r • (θ : SpaceForm.EuclideanAmbient n))
      (θ : SpaceForm.EuclideanAmbient n) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const (θ : SpaceForm.EuclideanAmbient n)
  have hcomp : HasDerivAt
      (fun r : ℝ ↦ SpaceForm.sphereRadialExt ρ (r • (θ : SpaceForm.EuclideanAmbient n)))
      (fderiv ℝ (SpaceForm.sphereRadialExt ρ) (θ : SpaceForm.EuclideanAmbient n)
        (θ : SpaceForm.EuclideanAmbient n)) 1 := by
    simpa only [Function.comp_def] using hd.comp_hasDerivAt 1 hsm
  exact hcomp.unique ((hasDerivAt_const (1 : ℝ) (ρ θ)).congr_of_eventuallyEq hconst)

private lemma lorentzForm_pair_hasDerivWithinAt_zero {n : ℕ} {I : Set ℝ} {t₀ : ℝ}
    (huniq : UniqueDiffWithinAt ℝ I t₀)
    {u v : ℝ → SpaceForm.DeSitterAmbient n} {u' v' : SpaceForm.DeSitterAmbient n} {c : ℝ}
    (hu : HasDerivWithinAt u u' I t₀) (hv : HasDerivWithinAt v v' I t₀)
    (hconst : ∀ t ∈ I, TauCeti.lorentzForm (u t) (v t) = c) (ht₀ : t₀ ∈ I) :
    TauCeti.lorentzForm u' (v t₀) + TauCeti.lorentzForm (u t₀) v' = 0 := by
  have hu1 : HasDerivWithinAt (fun t ↦ (u t).1) u'.1 I t₀ :=
    ((ContinuousLinearMap.fst ℝ ℝ (SpaceForm.EuclideanAmbient n)).hasFDerivAt
      (x := u t₀)).comp_hasDerivWithinAt t₀ hu
  have hv1 : HasDerivWithinAt (fun t ↦ (v t).1) v'.1 I t₀ :=
    ((ContinuousLinearMap.fst ℝ ℝ (SpaceForm.EuclideanAmbient n)).hasFDerivAt
      (x := v t₀)).comp_hasDerivWithinAt t₀ hv
  have hu2 : HasDerivWithinAt (fun t ↦ (u t).2) u'.2 I t₀ :=
    ((ContinuousLinearMap.snd ℝ ℝ (SpaceForm.EuclideanAmbient n)).hasFDerivAt
      (x := u t₀)).comp_hasDerivWithinAt t₀ hu
  have hv2 : HasDerivWithinAt (fun t ↦ (v t).2) v'.2 I t₀ :=
    ((ContinuousLinearMap.snd ℝ ℝ (SpaceForm.EuclideanAmbient n)).hasFDerivAt
      (x := v t₀)).comp_hasDerivWithinAt t₀ hv
  have hL : HasDerivWithinAt (fun t ↦ TauCeti.lorentzForm (u t) (v t))
      ((⟪(u t₀).2, v'.2⟫ + ⟪u'.2, (v t₀).2⟫) - (u'.1 * (v t₀).1 + (u t₀).1 * v'.1)) I t₀ := by
    have h1 := hu1.fun_mul hv1
    have h2 := hu2.inner ℝ hv2
    simpa only [TauCeti.lorentzForm_apply] using h2.fun_sub h1
  have h0 : HasDerivWithinAt (fun t ↦ TauCeti.lorentzForm (u t) (v t)) 0 I t₀ :=
    (hasDerivWithinAt_const t₀ I c).congr (fun t ht ↦ hconst t ht) (hconst t₀ ht₀)
  have heq : ((⟪(u t₀).2, v'.2⟫ + ⟪u'.2, (v t₀).2⟫) -
      (u'.1 * (v t₀).1 + (u t₀).1 * v'.1)) = 0 :=
    (hL.derivWithin huniq).symm.trans (h0.derivWithin huniq)
  rw [TauCeti.lorentzForm_apply, TauCeti.lorentzForm_apply]
  linarith

private lemma lorentzForm_timeDerivs {n : ℕ} {I : Set ℝ} {t₀ : ℝ}
    (huniqI : UniqueDiffOn ℝ I) (ht₀ : t₀ ∈ I)
    {ρ : ℝ → Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hfam : SpaceForm.IsSmoothDeSitterFamily I ρ)
    (θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1) :
    let D : Set (ℝ × SpaceForm.EuclideanAmbient n) := I ×ˢ {z | z ≠ 0}
    let Ydot : SpaceForm.DeSitterAmbient n :=
      fderivWithin ℝ (fun q : ℝ × SpaceForm.EuclideanAmbient n ↦ dsExtY (ρ q.1) q.2) D
        (t₀, (θ : SpaceForm.EuclideanAmbient n)) (1, 0)
    let Nudot : SpaceForm.DeSitterAmbient n :=
      fderivWithin ℝ (fun q : ℝ × SpaceForm.EuclideanAmbient n ↦ dsExtNu (ρ q.1) q.2) D
        (t₀, (θ : SpaceForm.EuclideanAmbient n)) (1, 0)
    TauCeti.lorentzForm Ydot (dsExtY (ρ t₀) (θ : SpaceForm.EuclideanAmbient n)) = 0 ∧
    TauCeti.lorentzForm Nudot (dsExtNu (ρ t₀) (θ : SpaceForm.EuclideanAmbient n)) = 0 ∧
    -TauCeti.lorentzForm Ydot (dsExtNu (ρ t₀) (θ : SpaceForm.EuclideanAmbient n)) =
      derivWithin (fun t ↦ ρ t θ) I t₀ / SpaceForm.deSitterTilt (ρ t₀) θ ∧
    TauCeti.lorentzForm Nudot (dsExtY (ρ t₀) (θ : SpaceForm.EuclideanAmbient n)) =
      derivWithin (fun t ↦ ρ t θ) I t₀ / SpaceForm.deSitterTilt (ρ t₀) θ := by
  intro D Ydot Nudot
  have hθn : ‖(θ : SpaceForm.EuclideanAmbient n)‖ = 1 := norm_eq_of_mem_sphere θ
  have hθne : (θ : SpaceForm.EuclideanAmbient n) ≠ 0 := by intro h0; simp [h0] at hθn
  have hline : HasDerivWithinAt (fun t : ℝ ↦ (t, (θ : SpaceForm.EuclideanAmbient n)))
      ((1 : ℝ), (0 : SpaceForm.EuclideanAmbient n)) I t₀ :=
    (hasDerivWithinAt_id t₀ I).prodMk (hasDerivWithinAt_const t₀ I _)
  have hYd : HasDerivWithinAt (fun t ↦ dsExtY (ρ t) (θ : SpaceForm.EuclideanAmbient n))
      Ydot I t₀ := by
    simpa only [Function.comp_def] using
      ((contDiffOn_dsExtY_family hfam).differentiableOn (by simp) _
        ⟨ht₀, hθne⟩).hasFDerivWithinAt.comp_hasDerivWithinAt t₀ hline (fun t ht ↦ ⟨ht, hθne⟩)
  have hNd : HasDerivWithinAt (fun t ↦ dsExtNu (ρ t) (θ : SpaceForm.EuclideanAmbient n))
      Nudot I t₀ := by
    simpa only [Function.comp_def] using
      ((contDiffOn_dsExtNu_family huniqI hfam).differentiableOn (by simp) _
        ⟨ht₀, hθne⟩).hasFDerivWithinAt.comp_hasDerivWithinAt t₀ hline (fun t ht ↦ ⟨ht, hθne⟩)
  have hρd : HasDerivWithinAt (fun t ↦ ρ t θ) (derivWithin (fun t ↦ ρ t θ) I t₀) I t₀ := by
    have hF := ((hfam.1.differentiableOn (by simp) _
      ⟨ht₀, hθne⟩).hasFDerivWithinAt).comp_hasDerivWithinAt t₀ hline (fun t ht ↦ ⟨ht, hθne⟩)
    have hF' : HasDerivWithinAt (fun t ↦ ρ t θ)
        (fderivWithin ℝ (fun q : ℝ × SpaceForm.EuclideanAmbient n ↦
          SpaceForm.sphereRadialExt (ρ q.1) q.2) D (t₀, (θ : SpaceForm.EuclideanAmbient n)) (1, 0))
        I t₀ :=
      hF.congr (fun t _ ↦ by simp [SpaceForm.sphereRadialExt_of_mem_sphere])
        (by simp [SpaceForm.sphereRadialExt_of_mem_sphere])
    rwa [hF'.derivWithin (huniqI t₀ ht₀)]
  have hYY : TauCeti.lorentzForm Ydot (dsExtY (ρ t₀) (θ : SpaceForm.EuclideanAmbient n)) = 0 := by
    have h := lorentzForm_pair_hasDerivWithinAt_zero (huniqI t₀ ht₀) hYd hYd
      (fun t _ ↦ lorentzForm_dsExtY_self hθne) ht₀
    rw [TauCeti.lorentzForm_comm (dsExtY (ρ t₀) (θ : SpaceForm.EuclideanAmbient n)) Ydot] at h
    linarith
  have hNN : TauCeti.lorentzForm Nudot (dsExtNu (ρ t₀) (θ : SpaceForm.EuclideanAmbient n)) = 0 := by
    have h := lorentzForm_pair_hasDerivWithinAt_zero (huniqI t₀ ht₀) hNd hNd
      (fun t ht ↦ lorentzForm_dsExtNu_self (hfam.2 t ht) hθne) ht₀
    rw [TauCeti.lorentzForm_comm (dsExtNu (ρ t₀) (θ : SpaceForm.EuclideanAmbient n)) Nudot] at h
    linarith
  have hYN_sum : TauCeti.lorentzForm Ydot (dsExtNu (ρ t₀) (θ : SpaceForm.EuclideanAmbient n)) +
      TauCeti.lorentzForm (dsExtY (ρ t₀) (θ : SpaceForm.EuclideanAmbient n)) Nudot = 0 :=
    lorentzForm_pair_hasDerivWithinAt_zero (huniqI t₀ ht₀) hYd hNd
      (fun t ht ↦ lorentzForm_dsExtY_dsExtNu (hfam.2 t ht) hθne) ht₀
  have hYdot_eq : Ydot =
      (derivWithin (fun t ↦ ρ t θ) I t₀ * Real.cosh (ρ t₀ θ),
        (derivWithin (fun t ↦ ρ t θ) I t₀ * Real.sinh (ρ t₀ θ)) •
          (θ : SpaceForm.EuclideanAmbient n)) := by
    have h1 : HasDerivWithinAt (fun t ↦ Real.sinh (ρ t θ))
        (Real.cosh (ρ t₀ θ) * derivWithin (fun t ↦ ρ t θ) I t₀) I t₀ := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_sinh (ρ t₀ θ)).comp_hasDerivWithinAt t₀ hρd
    have h2 : HasDerivWithinAt (fun t ↦ Real.cosh (ρ t θ) • (θ : SpaceForm.EuclideanAmbient n))
        ((Real.sinh (ρ t₀ θ) * derivWithin (fun t ↦ ρ t θ) I t₀) •
          (θ : SpaceForm.EuclideanAmbient n)) I t₀ := by
      have h2a : HasDerivWithinAt (fun t ↦ Real.cosh (ρ t θ))
          (Real.sinh (ρ t₀ θ) * derivWithin (fun t ↦ ρ t θ) I t₀) I t₀ := by
        simpa only [Function.comp_def] using
          (Real.hasDerivAt_cosh (ρ t₀ θ)).comp_hasDerivWithinAt t₀ hρd
      exact h2a.smul_const _
    have h12 : HasDerivWithinAt
        (fun t ↦ (Real.sinh (ρ t θ), Real.cosh (ρ t θ) • (θ : SpaceForm.EuclideanAmbient n)))
        (Real.cosh (ρ t₀ θ) * derivWithin (fun t ↦ ρ t θ) I t₀,
          (Real.sinh (ρ t₀ θ) * derivWithin (fun t ↦ ρ t θ) I t₀) •
            (θ : SpaceForm.EuclideanAmbient n)) I t₀ :=
      h1.prodMk h2
    have hYd2 : HasDerivWithinAt (fun t ↦ dsExtY (ρ t) (θ : SpaceForm.EuclideanAmbient n))
        (derivWithin (fun t ↦ ρ t θ) I t₀ * Real.cosh (ρ t₀ θ),
          (derivWithin (fun t ↦ ρ t θ) I t₀ * Real.sinh (ρ t₀ θ)) •
            (θ : SpaceForm.EuclideanAmbient n)) I t₀ := by
      refine (h12.congr (fun t _ ↦ by simp [dsExtY_def, hθn])
        (by simp [dsExtY_def, hθn])).congr_deriv ?_
      exact Prod.ext (by dsimp; rw [mul_comm]) (by dsimp; rw [mul_comm])
    exact (hYd.derivWithin (huniqI t₀ ht₀)).symm.trans (hYd2.derivWithin (huniqI t₀ ht₀))
  have hgrad_θ := inner_dsExtGrad_sphere_self (hfam.2 t₀ ht₀) θ
  have hYNu : -TauCeti.lorentzForm Ydot (dsExtNu (ρ t₀) (θ : SpaceForm.EuclideanAmbient n)) =
      derivWithin (fun t ↦ ρ t θ) I t₀ / SpaceForm.deSitterTilt (ρ t₀) θ := by
    have hθg : ⟪(θ : SpaceForm.EuclideanAmbient n),
        dsExtGrad (ρ t₀) (θ : SpaceForm.EuclideanAmbient n)⟫ = 0 := by
      rw [real_inner_comm]; exact hgrad_θ
    rw [hYdot_eq, dsExtNu_def, hθn, inv_one, one_smul, SpaceForm.sphereRadialExt_of_mem_sphere,
      dsExtTilt_sphere]
    rw [TauCeti.lorentzForm_apply]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hθn, one_pow, mul_one, hθg, mul_zero,
      add_zero]
    rw [div_eq_mul_inv]
    have hcs := Real.cosh_sq_sub_sinh_sq (ρ t₀ θ)
    set dr := derivWithin (fun t ↦ ρ t θ) I t₀
    set c := Real.cosh (ρ t₀ θ)
    set s := Real.sinh (ρ t₀ θ)
    set v := SpaceForm.deSitterTilt (ρ t₀) θ
    calc -(v⁻¹ * (s * (dr * s)) - dr * c * (v⁻¹ * c))
        = dr * v⁻¹ * (c ^ 2 - s ^ 2) := by ring
      _ = dr * v⁻¹ := by rw [hcs, mul_one]
  refine ⟨hYY, hNN, hYNu, ?_⟩
  rw [TauCeti.lorentzForm_comm (dsExtY (ρ t₀) (θ : SpaceForm.EuclideanAmbient n)) Nudot] at hYN_sum
  linarith

private lemma lorentzForm_fderiv_dsExtZ_orth {n : ℕ}
    {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ)
    (θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1) (s : ℝ)
    (v : SpaceForm.EuclideanAmbient n) :
    TauCeti.lorentzForm (fderiv ℝ (dsExtZ ρ s) (θ : SpaceForm.EuclideanAmbient n) v)
      (dsExtNu ρ (θ : SpaceForm.EuclideanAmbient n)) = 0 ∧
    TauCeti.lorentzForm (fderiv ℝ (dsExtZ ρ s) (θ : SpaceForm.EuclideanAmbient n) v)
      (dsExtY ρ (θ : SpaceForm.EuclideanAmbient n)) = 0 := by
  have hθne : (θ : SpaceForm.EuclideanAmbient n) ≠ 0 := by
    intro h0; have h1 := norm_eq_of_mem_sphere θ; simp [h0] at h1
  have hdY := ((contDiffOn_dsExtY hρ).differentiableOn (by simp) _ hθne).differentiableAt
    (isOpen_ne.mem_nhds hθne) |>.hasFDerivAt
  have hdN := ((contDiffOn_dsExtNu hρ).differentiableOn (by simp) _ hθne).differentiableAt
    (isOpen_ne.mem_nhds hθne) |>.hasFDerivAt
  have hZ : HasFDerivAt (dsExtZ ρ s)
      (fderiv ℝ (dsExtY ρ) (θ : SpaceForm.EuclideanAmbient n) +
        s • fderiv ℝ (dsExtNu ρ) (θ : SpaceForm.EuclideanAmbient n))
      (θ : SpaceForm.EuclideanAmbient n) := hdY.add (hdN.const_smul s)
  have hZf : fderiv ℝ (dsExtZ ρ s) (θ : SpaceForm.EuclideanAmbient n) v =
      fderiv ℝ (dsExtY ρ) (θ : SpaceForm.EuclideanAmbient n) v +
        s • fderiv ℝ (dsExtNu ρ) (θ : SpaceForm.EuclideanAmbient n) v := by
    simp [hZ.fderiv]
  rw [hZf]
  exact ⟨by rw [TauCeti.lorentzForm_comm, map_add, map_smul, smul_eq_mul,
      lorentzForm_dsExtNu_fderiv_dsExtY hρ hθne v,
      lorentzForm_dsExtNu_fderiv_dsExtNu hρ hθne v, mul_zero, add_zero],
    by rw [TauCeti.lorentzForm_comm, map_add, map_smul, smul_eq_mul,
      lorentzForm_dsExtY_fderiv_dsExtY hρ hθne v,
      lorentzForm_dsExtY_fderiv_dsExtNu hρ hθne v, mul_zero, add_zero]⟩

/-! ### 3. Solanes–Teufel First Variation Formula -/

/-- **Solanes–Teufel first variation formula for de Sitter curvature integrals** (proved under
standard Lean axioms): along any smooth 1-parameter family of spacelike coordinate slabs
`deSitterCoordSlab (ρ t)` on a convex real interval `I` with `t₀ ∈ I`, every normalized
curvature integral $I_k^*$ ($0 \le k \le n$, $n \ge 1$) differentiates via the Lorentzian Reilly
formula. -/
theorem solanes_teufel_deSitter_variation {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} {t₀ : ℝ}
    (hI : Convex ℝ I) (ht₀ : t₀ ∈ I)
    {ρ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hfam : SpaceForm.IsSmoothDeSitterFamily I ρ) :
    ∀ k : ℕ, k ≤ n →
      HasDerivWithinAt
        (fun t ↦ SpaceForm.deSitterCurvIntegral k (SpaceForm.deSitterCoordSlab (ρ t)))
        ((n - k : ℝ) * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
            normElemSymm (k + 1)
              (SpaceForm.deSitterPrincipalCurvatures (SpaceForm.deSitterCoordSlab (ρ t₀)) θ) *
              (derivWithin (fun t ↦ ρ t θ) I t₀ * Real.cosh (ρ t₀ θ) ^ n)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere +
          (k : ℝ) * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
            normElemSymm (k - 1)
              (SpaceForm.deSitterPrincipalCurvatures (SpaceForm.deSitterCoordSlab (ρ t₀)) θ) *
              (derivWithin (fun t ↦ ρ t θ) I t₀ * Real.cosh (ρ t₀ θ) ^ n)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) I t₀ := by
  let S := Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1
  let μ : Measure S := (volume : Measure (SpaceForm.EuclideanAmbient n)).toSphere
  by_cases hsub : I.Subsingleton
  · intro k _
    rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_eq_empty.mpr fun t ht ↦ hsub ht ht₀,
      nhdsWithin_empty]
    exact tendsto_bot
  · obtain ⟨t₁, ht₁, hne₁⟩ := (Set.not_subsingleton_iff.mp hsub).exists_ne t₀
    have huniqI : UniqueDiffOn ℝ I := uniqueDiffOn_convex hI <| by
      have hlt : min t₀ t₁ < max t₀ t₁ := by
        rcases lt_or_gt_of_ne hne₁ with h | h <;> simp [h.le, h]
      exact ⟨(min t₀ t₁ + max t₀ t₁) / 2, mem_interior.mpr ⟨Ioo (min t₀ t₁) (max t₀ t₁),
        fun x hx ↦ hI.ordConnected.out (by cases min_cases t₀ t₁ <;> simp_all)
          (by cases max_cases t₀ t₁ <;> simp_all) (Ioo_subset_Icc_self hx),
        isOpen_Ioo, ⟨by linarith, by linarith⟩⟩⟩
    let D : Set (ℝ × SpaceForm.EuclideanAmbient n) := I ×ˢ {x | x ≠ 0}
    have huniqD : UniqueDiffOn ℝ D := huniqI.prod isOpen_ne.uniqueDiffOn
    have hθ_ne : ∀ θ : S, (θ : SpaceForm.EuclideanAmbient n) ≠ 0 := fun θ h0 ↦ by
      have h1 := norm_eq_of_mem_sphere θ; simp [h0] at h1
    obtain ⟨a, b, hJsub, hJmem⟩ : ∃ a b : ℝ, Icc a b ⊆ I ∧ Icc a b ∈ 𝓝[I] t₀ := by
      by_cases hR : ∃ b ∈ I, t₀ < b
      · rcases hR with ⟨b, hbI, htb⟩
        by_cases hL : ∃ a ∈ I, a < t₀
        · rcases hL with ⟨a, haI, hat⟩
          exact ⟨a, b, fun x hx ↦ hI.ordConnected.out haI hbI hx, mem_nhdsWithin.mpr
            ⟨Ioo a b, isOpen_Ioo, ⟨hat, htb⟩, fun _ hx ↦ Ioo_subset_Icc_self hx.1⟩⟩
        · push Not at hL
          exact ⟨t₀, b, fun x hx ↦ hI.ordConnected.out ht₀ hbI hx,
            mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, htb, fun x hx ↦ ⟨hL x hx.2, hx.1.le⟩⟩⟩
      · push Not at hR
        exact ⟨t₁, t₀, fun x hx ↦ hI.ordConnected.out ht₁ ht₀ hx, mem_nhdsWithin.mpr
          ⟨Ioi t₁, isOpen_Ioi, lt_of_le_of_ne (hR t₁ ht₁) hne₁, fun x hx ↦ ⟨hx.1.le, hR x hx.2⟩⟩⟩
    let J (m : ℕ) : ℝ := ∫ θ : S,
      normElemSymm m
        (SpaceForm.deSitterPrincipalCurvatures (SpaceForm.deSitterCoordSlab (ρ t₀)) θ) *
        (derivWithin (fun t ↦ ρ t θ) I t₀ * Real.cosh (ρ t₀ θ) ^ n) ∂μ
    have hρdot_cont : Continuous (fun θ : S ↦ derivWithin (fun t ↦ ρ t θ) I t₀) := by
      have hF1 : ContinuousOn (fderivWithin ℝ (fun q : ℝ × SpaceForm.EuclideanAmbient n ↦
          SpaceForm.sphereRadialExt (ρ q.1) q.2) D) D :=
        hfam.1.continuousOn_fderivWithin huniqD (by simp)
      have heq : (fun θ : S ↦ derivWithin (fun t ↦ ρ t θ) I t₀) = fun θ : S ↦
          fderivWithin ℝ (fun q : ℝ × SpaceForm.EuclideanAmbient n ↦
            SpaceForm.sphereRadialExt (ρ q.1) q.2) D (t₀, (θ : SpaceForm.EuclideanAmbient n))
            (1, 0) := funext fun θ ↦ by
        have hline : HasDerivWithinAt (fun t : ℝ ↦ (t, (θ : SpaceForm.EuclideanAmbient n)))
            ((1 : ℝ), (0 : SpaceForm.EuclideanAmbient n)) I t₀ :=
          (hasDerivWithinAt_id t₀ I).prodMk (hasDerivWithinAt_const t₀ I _)
        have hcomp := ((hfam.1.differentiableOn (by simp) _
          ⟨ht₀, hθ_ne θ⟩).hasFDerivWithinAt).comp_hasDerivWithinAt t₀ hline
          (fun t ht ↦ ⟨ht, hθ_ne θ⟩)
        have hcomp' : HasDerivWithinAt (fun t ↦ ρ t θ)
            (fderivWithin ℝ (fun q : ℝ × SpaceForm.EuclideanAmbient n ↦
              SpaceForm.sphereRadialExt (ρ q.1) q.2) D (t₀, (θ : SpaceForm.EuclideanAmbient n))
              (1, 0)) I t₀ :=
          hcomp.congr (fun t _ ↦ by simp [SpaceForm.sphereRadialExt_of_mem_sphere])
            (by simp [SpaceForm.sphereRadialExt_of_mem_sphere])
        exact hcomp'.derivWithin (huniqI t₀ ht₀)
      rw [heq]
      exact ((ContinuousLinearMap.apply ℝ ℝ
        ((1 : ℝ), (0 : SpaceForm.EuclideanAmbient n))).continuous.comp_continuousOn
        hF1).comp_continuous (continuous_const.prodMk continuous_subtype_val)
        (fun θ ↦ ⟨ht₀, hθ_ne θ⟩)
    have hInt_J : ∀ m ≤ n, Integrable (fun θ : S ↦
        normElemSymm m
          (SpaceForm.deSitterPrincipalCurvatures (SpaceForm.deSitterCoordSlab (ρ t₀)) θ) *
          (derivWithin (fun t ↦ ρ t θ) I t₀ * Real.cosh (ρ t₀ θ) ^ n)) μ := fun m hm ↦ by
      have hcw := continuous_deSitterCurv_weighted hn (hfam.2 t₀ ht₀) hm
      have htilt_c : Continuous (fun θ : S ↦ SpaceForm.deSitterTilt (ρ t₀) θ) := by
        have hrad_c : Continuous (fun θ : S ↦
            dsExtTilt (ρ t₀) (θ : SpaceForm.EuclideanAmbient n)) := by
          have hg_c : Continuous (fun θ : S ↦
              dsExtGrad (ρ t₀) (θ : SpaceForm.EuclideanAmbient n)) := by
            have hfd := ((hfam.2 t₀ ht₀).1.continuousOn_fderivWithin isOpen_ne.uniqueDiffOn
              (by simp)).congr fun x hx ↦ (fderivWithin_of_isOpen isOpen_ne hx).symm
            have hfc : Continuous (fun θ : S ↦
                fderiv ℝ (SpaceForm.sphereRadialExt (ρ t₀)) (θ : SpaceForm.EuclideanAmbient n)) :=
              hfd.comp_continuous continuous_subtype_val hθ_ne
            exact (continuous_norm.comp continuous_subtype_val).smul
              ((InnerProductSpace.toDual ℝ (SpaceForm.EuclideanAmbient n)).symm.continuous.comp hfc)
          have hρ_ext_c : Continuous (fun θ : S ↦
              SpaceForm.sphereRadialExt (ρ t₀) (θ : SpaceForm.EuclideanAmbient n)) :=
            (hfam.2 t₀ ht₀).1.continuousOn.comp_continuous continuous_subtype_val hθ_ne
          refine Real.continuous_sqrt.comp (continuous_const.sub
            ((hg_c.inner hg_c).div ((Real.continuous_cosh.comp hρ_ext_c).pow 2)
              fun θ ↦ (pow_pos (Real.cosh_pos _) 2).ne'))
        exact hrad_c.congr fun θ ↦ dsExtTilt_sphere (ρ t₀) θ
      have htilt_ne : ∀ θ : S, SpaceForm.deSitterTilt (ρ t₀) θ ≠ 0 := fun θ ↦ by
        rw [← dsExtTilt_sphere]; exact (dsExtTilt_pos (hfam.2 t₀ ht₀) (hθ_ne θ)).ne'
      have hcont : Continuous (fun θ : S ↦
          normElemSymm m
            (SpaceForm.deSitterPrincipalCurvatures (SpaceForm.deSitterCoordSlab (ρ t₀)) θ) *
            (derivWithin (fun t ↦ ρ t θ) I t₀ * Real.cosh (ρ t₀ θ) ^ n)) := by
        have heq : (fun θ : S ↦
            normElemSymm m
              (SpaceForm.deSitterPrincipalCurvatures (SpaceForm.deSitterCoordSlab (ρ t₀)) θ) *
              (derivWithin (fun t ↦ ρ t θ) I t₀ * Real.cosh (ρ t₀ θ) ^ n)) =
            fun θ ↦ (normElemSymm m
              (SpaceForm.deSitterPrincipalCurvatures (SpaceForm.deSitterCoordSlab (ρ t₀)) θ) *
              (Real.cosh (ρ t₀ θ) ^ n * SpaceForm.deSitterTilt (ρ t₀) θ)) *
              (derivWithin (fun t ↦ ρ t θ) I t₀ / SpaceForm.deSitterTilt (ρ t₀) θ) :=
          funext fun θ ↦ by field_simp [htilt_ne θ]
        rw [heq]
        exact hcw.mul (hρdot_cont.div htilt_c htilt_ne)
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine hasDerivWithinAt_of_poly_sum
      (F := fun k t ↦ SpaceForm.deSitterCurvIntegral k (SpaceForm.deSitterCoordSlab (ρ t)))
      (G := fun k ↦ (n - k : ℝ) * J (k + 1) + (k : ℝ) * J (k - 1)) (fun s ↦ ?_)
    let Y_fam : ℝ × SpaceForm.EuclideanAmbient n → SpaceForm.DeSitterAmbient n :=
      fun q ↦ dsExtY (ρ q.1) q.2
    let Nu_fam : ℝ × SpaceForm.EuclideanAmbient n → SpaceForm.DeSitterAmbient n :=
      fun q ↦ dsExtNu (ρ q.1) q.2
    let Z_fam : ℝ × SpaceForm.EuclideanAmbient n → SpaceForm.DeSitterAmbient n :=
      fun q ↦ dsExtZ (ρ q.1) s q.2
    have hY_smooth : ContDiffOn ℝ ⊤ Y_fam D := contDiffOn_dsExtY_family hfam
    have hNu_smooth : ContDiffOn ℝ ⊤ Nu_fam D := contDiffOn_dsExtNu_family huniqI hfam
    have hZ_smooth : ContDiffOn ℝ ⊤ Z_fam D := contDiffOn_dsExtZ_family huniqI hfam s
    have hZ_fderiv_eq : ∀ t ∈ I, ∀ x : SpaceForm.EuclideanAmbient n, x ≠ 0 →
        ∀ v : SpaceForm.EuclideanAmbient n,
          fderiv ℝ (dsExtZ (ρ t) s) x v = fderivWithin ℝ Z_fam D (t, x) (0, v) :=
      fun t ht x hx v ↦ by
        have hFd := (hZ_smooth.differentiableOn (by simp) (t, x) ⟨ht, hx⟩).hasFDerivWithinAt
        have hinr : HasFDerivAt (fun y : SpaceForm.EuclideanAmbient n ↦ (t, y))
            (ContinuousLinearMap.inr ℝ ℝ (SpaceForm.EuclideanAmbient n)) x :=
          (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
        have hcomp := hFd.comp x hinr.hasFDerivWithinAt
          (fun y hy ↦ show (t, y) ∈ D from ⟨ht, hy⟩)
        simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inr_apply] using
          congrArg (fun L ↦ L v) (hcomp.hasFDerivAt (isOpen_ne.mem_nhds hx)).fderiv
    let Φ : ℝ → S → ℝ := fun t θ ↦
      sphereFormContract (θ : SpaceForm.EuclideanAmbient n)
        (Nu_fam (t, (θ : SpaceForm.EuclideanAmbient n)))
        (Y_fam (t, (θ : SpaceForm.EuclideanAmbient n)))
        (fun j ↦ fderiv ℝ (dsExtZ (ρ t) s) (θ : SpaceForm.EuclideanAmbient n)
          (EuclideanSpace.single j 1))
    let Φ' : ℝ → S → ℝ := fun t θ ↦
      ∑ j : Fin (n + 1), ((-1 : ℝ) ^ (j : ℕ)) * (θ : SpaceForm.EuclideanAmbient n) j *
        (det2 (fderivWithin ℝ Nu_fam D (t, (θ : SpaceForm.EuclideanAmbient n)) (1, 0))
            (Y_fam (t, (θ : SpaceForm.EuclideanAmbient n)))
            (fun r ↦ fderivWithin ℝ Z_fam D (t, (θ : SpaceForm.EuclideanAmbient n))
              (0, EuclideanSpace.single (j.succAbove r) 1)) +
          det2 (Nu_fam (t, (θ : SpaceForm.EuclideanAmbient n)))
            (fderivWithin ℝ Y_fam D (t, (θ : SpaceForm.EuclideanAmbient n)) (1, 0))
            (fun r ↦ fderivWithin ℝ Z_fam D (t, (θ : SpaceForm.EuclideanAmbient n))
              (0, EuclideanSpace.single (j.succAbove r) 1)) +
          ∑ m : Fin n, det2 (Nu_fam (t, (θ : SpaceForm.EuclideanAmbient n)))
            (Y_fam (t, (θ : SpaceForm.EuclideanAmbient n)))
            (Function.update
              (fun r ↦ fderivWithin ℝ Z_fam D (t, (θ : SpaceForm.EuclideanAmbient n))
                (0, EuclideanSpace.single (j.succAbove r) 1))
              m (fderivWithin ℝ (fderivWithin ℝ Z_fam D) D (t, (θ : SpaceForm.EuclideanAmbient n))
                (1, 0) (0, EuclideanSpace.single (j.succAbove m) 1))))
    have hΦ_d : ∀ t ∈ I, ∀ θ : S, HasDerivWithinAt (fun u ↦ Φ u θ) (Φ' t θ) I t :=
      fun t ht θ ↦ by
        have hline : HasDerivWithinAt (fun u : ℝ ↦ (u, (θ : SpaceForm.EuclideanAmbient n)))
            ((1 : ℝ), (0 : SpaceForm.EuclideanAmbient n)) I t :=
          (hasDerivWithinAt_id t I).prodMk (hasDerivWithinAt_const t I _)
        have hNu_d : HasDerivWithinAt (fun u ↦ Nu_fam (u, (θ : SpaceForm.EuclideanAmbient n)))
            (fderivWithin ℝ Nu_fam D (t, (θ : SpaceForm.EuclideanAmbient n)) (1, 0)) I t := by
          simpa only [Function.comp_def] using
            (hNu_smooth.differentiableOn (by simp) _
              ⟨ht, hθ_ne θ⟩).hasFDerivWithinAt.comp_hasDerivWithinAt t hline
              (fun u hu ↦ ⟨hu, hθ_ne θ⟩)
        have hY_d : HasDerivWithinAt (fun u ↦ Y_fam (u, (θ : SpaceForm.EuclideanAmbient n)))
            (fderivWithin ℝ Y_fam D (t, (θ : SpaceForm.EuclideanAmbient n)) (1, 0)) I t := by
          simpa only [Function.comp_def] using
            (hY_smooth.differentiableOn (by simp) _
              ⟨ht, hθ_ne θ⟩).hasFDerivWithinAt.comp_hasDerivWithinAt t hline
              (fun u hu ↦ ⟨hu, hθ_ne θ⟩)
        have hZ1 : ContDiffOn ℝ ⊤ (fderivWithin ℝ Z_fam D) D :=
          hZ_smooth.fderivWithin huniqD (by simp)
        have hZ_d : ∀ j : Fin (n + 1), HasDerivWithinAt
            (fun u ↦ fderivWithin ℝ Z_fam D (u, (θ : SpaceForm.EuclideanAmbient n))
              (0, EuclideanSpace.single j 1))
            (fderivWithin ℝ (fderivWithin ℝ Z_fam D) D (t, (θ : SpaceForm.EuclideanAmbient n))
              (1, 0) (0, EuclideanSpace.single j 1)) I t := fun j ↦ by
          simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
            (ContinuousLinearMap.apply ℝ _
              ((0 : ℝ), EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp_hasDerivWithinAt t
              ((hZ1.differentiableOn (by simp) _
                ⟨ht, hθ_ne θ⟩).hasFDerivWithinAt.comp_hasDerivWithinAt t hline
                (fun u hu ↦ ⟨hu, hθ_ne θ⟩))
        have hΦ_alt : HasDerivWithinAt
            (fun u ↦ ∑ j : Fin (n + 1),
              ((-1 : ℝ) ^ (j : ℕ)) * (θ : SpaceForm.EuclideanAmbient n) j *
              det2 (Nu_fam (u, (θ : SpaceForm.EuclideanAmbient n)))
                (Y_fam (u, (θ : SpaceForm.EuclideanAmbient n)))
                (fun r ↦ fderivWithin ℝ Z_fam D (u, (θ : SpaceForm.EuclideanAmbient n))
                  (0, EuclideanSpace.single (j.succAbove r) 1)))
            (Φ' t θ) I t := by
          refine HasDerivWithinAt.fun_sum fun j _ ↦ ?_
          exact (hasDerivWithinAt_det2 hNu_d hY_d fun r ↦ hZ_d (j.succAbove r)).const_mul _
        refine hΦ_alt.congr (fun u hu ↦ ?_) ?_
        · dsimp only [Φ]; rw [sphereFormContract_def]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 2; funext r; exact hZ_fderiv_eq u hu _ (hθ_ne θ) _
        · dsimp only [Φ]; rw [sphereFormContract_def]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 2; funext r; exact hZ_fderiv_eq t ht _ (hθ_ne θ) _
    have hι_c : Continuous (fun p : ℝ × S ↦ (p.1, (p.2 : SpaceForm.EuclideanAmbient n))) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have hι_m : MapsTo (fun p : ℝ × S ↦ (p.1, (p.2 : SpaceForm.EuclideanAmbient n)))
        (I ×ˢ (univ : Set S)) D := fun p hp ↦ ⟨hp.1, hθ_ne p.2⟩
    have hΦ'_c : ContinuousOn (fun p : ℝ × S ↦ Φ' p.1 p.2) (I ×ˢ (univ : Set S)) := by
      have hZ1 : ContDiffOn ℝ ⊤ (fderivWithin ℝ Z_fam D) D :=
        hZ_smooth.fderivWithin huniqD (by simp)
      have hNu_c : ContinuousOn (fun p : ℝ × S ↦ Nu_fam (p.1, (p.2 : SpaceForm.EuclideanAmbient n)))
          (I ×ˢ (univ : Set S)) := hNu_smooth.continuousOn.comp hι_c.continuousOn hι_m
      have hY_c : ContinuousOn (fun p : ℝ × S ↦ Y_fam (p.1, (p.2 : SpaceForm.EuclideanAmbient n)))
          (I ×ˢ (univ : Set S)) := hY_smooth.continuousOn.comp hι_c.continuousOn hι_m
      have hNud_c : ContinuousOn (fun p : ℝ × S ↦
          fderivWithin ℝ Nu_fam D (p.1, (p.2 : SpaceForm.EuclideanAmbient n)) (1, 0))
          (I ×ˢ (univ : Set S)) :=
        ((ContinuousLinearMap.apply ℝ _
          ((1 : ℝ), (0 : SpaceForm.EuclideanAmbient n))).continuous.comp_continuousOn
          (hNu_smooth.continuousOn_fderivWithin huniqD (by simp))).comp hι_c.continuousOn hι_m
      have hYd_c : ContinuousOn (fun p : ℝ × S ↦
          fderivWithin ℝ Y_fam D (p.1, (p.2 : SpaceForm.EuclideanAmbient n)) (1, 0))
          (I ×ˢ (univ : Set S)) :=
        ((ContinuousLinearMap.apply ℝ _
          ((1 : ℝ), (0 : SpaceForm.EuclideanAmbient n))).continuous.comp_continuousOn
          (hY_smooth.continuousOn_fderivWithin huniqD (by simp))).comp hι_c.continuousOn hι_m
      have hZd_c : ∀ j : Fin (n + 1), ContinuousOn (fun p : ℝ × S ↦
          fderivWithin ℝ Z_fam D (p.1, (p.2 : SpaceForm.EuclideanAmbient n))
            (0, EuclideanSpace.single j 1)) (I ×ˢ (univ : Set S)) := fun j ↦
        ((ContinuousLinearMap.apply ℝ _
          ((0 : ℝ), EuclideanSpace.single j (1 : ℝ))).continuous.comp_continuousOn
          (hZ_smooth.continuousOn_fderivWithin huniqD (by simp))).comp hι_c.continuousOn hι_m
      have hZdd_c : ∀ j : Fin (n + 1), ContinuousOn (fun p : ℝ × S ↦
          fderivWithin ℝ (fderivWithin ℝ Z_fam D) D (p.1, (p.2 : SpaceForm.EuclideanAmbient n))
            (1, 0) (0, EuclideanSpace.single j 1)) (I ×ˢ (univ : Set S)) := fun j ↦
        (((ContinuousLinearMap.apply ℝ _
            ((0 : ℝ), EuclideanSpace.single j (1 : ℝ))).continuous.comp
          (ContinuousLinearMap.apply ℝ _
            ((1 : ℝ), (0 : SpaceForm.EuclideanAmbient n))).continuous).comp_continuousOn
          (hZ1.continuousOn_fderivWithin huniqD (by simp))).comp hι_c.continuousOn hι_m
      refine continuousOn_finset_sum_real Finset.univ _ fun j _ ↦ ?_
      refine (continuousOn_const.mul ((PiLp.continuous_apply 2 _ j).comp
        (continuous_subtype_val.comp continuous_snd)).continuousOn).mul ?_
      refine ((continuousOn_det2 hNud_c hY_c fun r ↦ hZd_c (j.succAbove r)).add
        (continuousOn_det2 hNu_c hYd_c fun r ↦ hZd_c (j.succAbove r))).add ?_
      refine continuousOn_finset_sum_real Finset.univ _ fun m _ ↦ ?_
      refine continuousOn_det2 hNu_c hY_c fun r ↦ ?_
      by_cases hr : r = m
      · subst hr; simpa using hZdd_c (j.succAbove r)
      · simpa [hr] using hZd_c (j.succAbove r)
    obtain ⟨C, hC⟩ := ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn
      (hΦ'_c.mono (prod_mono hJsub subset_rfl))).isBounded.subset_closedBall 0
    have hInt_Φ : ∀ t ∈ I, Integrable (Φ t) μ := fun t ht ↦ by
      have hΦ_eq : Φ t = fun θ : S ↦
          ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) * s ^ k) *
            (normElemSymm k
              (SpaceForm.deSitterPrincipalCurvatures (SpaceForm.deSitterCoordSlab (ρ t)) θ) *
              (Real.cosh (ρ t θ) ^ n * SpaceForm.deSitterTilt (ρ t) θ)) := funext fun θ ↦ by
        dsimp only [Φ]
        rw [sphereFormContract_dsExtZ_eq hn (hfam.2 t ht) θ s, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hΦ_eq]
      exact integrable_finset_sum_real _ _ fun k hk ↦
        ((continuous_deSitterCurv_weighted hn (hfam.2 t ht)
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).const_mul _
    have hInt_poly : ∀ t ∈ I,
        (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * s ^ k *
          SpaceForm.deSitterCurvIntegral k (SpaceForm.deSitterCoordSlab (ρ t))) =
        ∫ θ : S, Φ t θ ∂μ := fun t ht ↦ by
      have hrad : SpaceForm.deSitterRadialHeight (SpaceForm.deSitterCoordSlab (ρ t)) = ρ t :=
        funext fun ψ ↦ SpaceForm.deSitterRadialHeight_coordSlab (fun χ ↦ ((hfam.2 t ht).2 χ).1.le) ψ
      have hterm : ∀ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * s ^ k *
            SpaceForm.deSitterCurvIntegral k (SpaceForm.deSitterCoordSlab (ρ t)) =
          ∫ θ : S, ((n.choose k : ℝ) * s ^ k) *
            (normElemSymm k
              (SpaceForm.deSitterPrincipalCurvatures (SpaceForm.deSitterCoordSlab (ρ t)) θ) *
              (Real.cosh (ρ t θ) ^ n * SpaceForm.deSitterTilt (ρ t) θ)) ∂μ := fun k _ ↦ by
        rw [SpaceForm.deSitterCurvIntegral_def, hrad, ← integral_const_mul]
      rw [Finset.sum_congr rfl hterm, ← integral_finset_sum_real]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
        dsimp only [Φ]
        rw [sphereFormContract_dsExtZ_eq hn (hfam.2 t ht) θ s, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      · intro k hk
        exact ((continuous_deSitterCurv_weighted hn (hfam.2 t ht)
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).const_mul _
    have hDeriv_int : HasDerivWithinAt (fun t ↦ ∫ θ : S, Φ t θ ∂μ) (∫ θ : S, Φ' t₀ θ ∂μ) I t₀ := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      refine Filter.Tendsto.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [slope_def_module, ← integral_sub (hInt_Φ t ht.1) (hInt_Φ t₀ ht₀), ← integral_smul]
        simp [slope_def_module])
        (MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max C 0)
          (by filter_upwards [self_mem_nhdsWithin] with t ht
              exact (((hInt_Φ t ht.1).sub (hInt_Φ t₀ ht₀)).smul (t - t₀)⁻¹).aestronglyMeasurable)
          ?_ (integrable_const _) (Filter.Eventually.of_forall fun θ ↦
            hasDerivWithinAt_iff_tendsto_slope.mp (hΦ_d t₀ ht₀ θ)))
      have hJdiff : Icc a b \ {t₀} ∈ 𝓝[I \ {t₀}] t₀ := by
        rw [mem_nhdsWithin] at hJmem ⊢; rcases hJmem with ⟨U, hU, ht₀U, hsubU⟩
        exact ⟨U, hU, ht₀U, fun x hx ↦ ⟨hsubU ⟨hx.1, hx.2.1⟩, hx.2.2⟩⟩
      filter_upwards [hJdiff] with t ht
      refine Filter.Eventually.of_forall fun θ ↦ ?_
      have hbd := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu ↦ (hΦ_d u (hJsub hu) θ).mono hJsub) (fun u hu ↦ by
          have hmem : Φ' u θ ∈ closedBall (0 : ℝ) C :=
            hC (mem_image_of_mem (fun p : ℝ × S ↦ Φ' p.1 p.2) (Set.mk_mem_prod hu (mem_univ θ)))
          simpa [mem_closedBall, dist_zero_right] using hmem) (mem_of_mem_nhdsWithin ht₀ hJmem) ht.1
      rw [slope_def_module, norm_smul, norm_inv]
      calc ‖t - t₀‖⁻¹ * ‖Φ t θ - Φ t₀ θ‖ ≤ ‖t - t₀‖⁻¹ * (C * ‖t - t₀‖) := by gcongr
        _ = C := by
          rw [mul_comm C, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ht.2))]
        _ ≤ max C 0 := le_max_left C 0
    have hDeriv_poly : HasDerivWithinAt
        (fun t ↦ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * s ^ k *
          SpaceForm.deSitterCurvIntegral k (SpaceForm.deSitterCoordSlab (ρ t)))
        (∫ θ : S, Φ' t₀ θ ∂μ) I t₀ :=
      hDeriv_int.congr hInt_poly (hInt_poly t₀ ht₀)
    refine hDeriv_poly.congr_deriv ?_
    let w : SpaceForm.EuclideanAmbient n → SpaceForm.DeSitterAmbient n :=
      fun x ↦ fderivWithin ℝ Z_fam D (t₀, x) (1, 0)
    have hw_smooth : ContDiffOn ℝ 1 w {x | x ≠ 0} := by
      have hZ1 : ContDiffOn ℝ ⊤ (fderivWithin ℝ Z_fam D) D :=
        hZ_smooth.fderivWithin huniqD (by simp)
      have hmap : ContDiffOn ℝ ⊤ (fun x : SpaceForm.EuclideanAmbient n ↦ (t₀, x)) {x | x ≠ 0} :=
        contDiffOn_const.prodMk contDiffOn_id
      have hcomp := ((ContinuousLinearMap.apply ℝ _
        ((1 : ℝ), (0 : SpaceForm.EuclideanAmbient n))).contDiff.comp_contDiffOn
        (hZ1.comp hmap (fun x hx ↦ show (t₀, x) ∈ D from ⟨ht₀, hx⟩)))
      exact hcomp.of_le le_top
    have hcomm : ∀ (θ : S) (j : Fin (n + 1)),
        fderivWithin ℝ (fderivWithin ℝ Z_fam D) D (t₀, (θ : SpaceForm.EuclideanAmbient n))
          (1, 0) (0, EuclideanSpace.single j 1) =
        fderiv ℝ w (θ : SpaceForm.EuclideanAmbient n) (EuclideanSpace.single j 1) := fun θ j ↦ by
      have h1 := hasDerivWithinAt_fderiv_comm hI ht₀ hsub huniqI hZ_smooth (hθ_ne θ)
        (EuclideanSpace.single j 1)
      have hZ1 : ContDiffOn ℝ ⊤ (fderivWithin ℝ Z_fam D) D :=
        hZ_smooth.fderivWithin huniqD (by simp)
      have hline : HasDerivWithinAt (fun u : ℝ ↦ (u, (θ : SpaceForm.EuclideanAmbient n)))
          ((1 : ℝ), (0 : SpaceForm.EuclideanAmbient n)) I t₀ :=
        (hasDerivWithinAt_id t₀ I).prodMk (hasDerivWithinAt_const t₀ I _)
      have h2 : HasDerivWithinAt
          (fun u ↦ fderiv ℝ (dsExtZ (ρ u) s) (θ : SpaceForm.EuclideanAmbient n)
            (EuclideanSpace.single j 1))
          (fderivWithin ℝ (fderivWithin ℝ Z_fam D) D (t₀, (θ : SpaceForm.EuclideanAmbient n))
            (1, 0) (0, EuclideanSpace.single j 1)) I t₀ := by
        have h2a : HasDerivWithinAt
            (fun u ↦ fderivWithin ℝ Z_fam D (u, (θ : SpaceForm.EuclideanAmbient n))
              (0, EuclideanSpace.single j 1))
            (fderivWithin ℝ (fderivWithin ℝ Z_fam D) D (t₀, (θ : SpaceForm.EuclideanAmbient n))
              (1, 0) (0, EuclideanSpace.single j 1)) I t₀ := by
          simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
            (ContinuousLinearMap.apply ℝ _
              ((0 : ℝ), EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp_hasDerivWithinAt t₀
              ((hZ1.differentiableOn (by simp) _
                ⟨ht₀, hθ_ne θ⟩).hasFDerivWithinAt.comp_hasDerivWithinAt t₀ hline
                (fun u hu ↦ ⟨hu, hθ_ne θ⟩))
        exact h2a.congr (fun u hu ↦ hZ_fderiv_eq u hu _ (hθ_ne θ) _)
          (hZ_fderiv_eq t₀ ht₀ _ (hθ_ne θ) _)
      exact (h2.derivWithin (huniqI t₀ ht₀)).symm.trans (h1.derivWithin (huniqI t₀ ht₀))
    have hΦ'_simp : ∀ θ : S,
        Φ' t₀ θ = ∑ j : Fin (n + 1), ((-1 : ℝ) ^ (j : ℕ)) * (θ : SpaceForm.EuclideanAmbient n) j *
          ∑ m : Fin n, det2 (dsExtNu (ρ t₀) (θ : SpaceForm.EuclideanAmbient n))
            (dsExtY (ρ t₀) (θ : SpaceForm.EuclideanAmbient n))
            (Function.update
              (fun r ↦ fderiv ℝ (dsExtZ (ρ t₀) s) (θ : SpaceForm.EuclideanAmbient n)
                (EuclideanSpace.single (j.succAbove r) 1))
              m (fderiv ℝ w (θ : SpaceForm.EuclideanAmbient n)
                (EuclideanSpace.single (j.succAbove m) 1))) := fun θ ↦ by
      have hρt₀ := hfam.2 t₀ ht₀
      have hlt := lorentzForm_timeDerivs huniqI ht₀ hfam θ
      have hν_self := lorentzForm_dsExtNu_self hρt₀ (hθ_ne θ)
      have hY_self := lorentzForm_dsExtY_self (ρ := ρ t₀) (hθ_ne θ)
      have hνY : TauCeti.lorentzForm (dsExtNu (ρ t₀) (θ : SpaceForm.EuclideanAmbient n))
          (dsExtY (ρ t₀) (θ : SpaceForm.EuclideanAmbient n)) = 0 := by
        rw [TauCeti.lorentzForm_comm]; exact lorentzForm_dsExtY_dsExtNu hρt₀ (hθ_ne θ)
      dsimp only [Φ']
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      have harg_eq : (fun r : Fin n ↦ fderivWithin ℝ Z_fam D
          (t₀, (θ : SpaceForm.EuclideanAmbient n)) (0, EuclideanSpace.single (j.succAbove r) 1)) =
          fun r ↦ fderiv ℝ (dsExtZ (ρ t₀) s) (θ : SpaceForm.EuclideanAmbient n)
            (EuclideanSpace.single (j.succAbove r) 1) := funext fun r ↦
        (hZ_fderiv_eq t₀ ht₀ _ (hθ_ne θ) _).symm
      rw [harg_eq]
      have hterm1 : det2 (fderivWithin ℝ Nu_fam D (t₀, (θ : SpaceForm.EuclideanAmbient n)) (1, 0))
          (dsExtY (ρ t₀) (θ : SpaceForm.EuclideanAmbient n))
          (fun r ↦ fderiv ℝ (dsExtZ (ρ t₀) s) (θ : SpaceForm.EuclideanAmbient n)
            (EuclideanSpace.single (j.succAbove r) 1)) = 0 := by
        rw [det2_eq_neg_lorentzForm_left hν_self hY_self hνY
          (fun r ↦ (lorentzForm_fderiv_dsExtZ_orth hρt₀ θ s _).1)
          (fun r ↦ (lorentzForm_fderiv_dsExtZ_orth hρt₀ θ s _).2), hlt.2.1, neg_zero, zero_mul]
      have hterm2 : det2 (dsExtNu (ρ t₀) (θ : SpaceForm.EuclideanAmbient n))
          (fderivWithin ℝ Y_fam D (t₀, (θ : SpaceForm.EuclideanAmbient n)) (1, 0))
          (fun r ↦ fderiv ℝ (dsExtZ (ρ t₀) s) (θ : SpaceForm.EuclideanAmbient n)
            (EuclideanSpace.single (j.succAbove r) 1)) = 0 := by
        rw [det2_eq_lorentzForm_right hν_self hY_self hνY
          (fun r ↦ (lorentzForm_fderiv_dsExtZ_orth hρt₀ θ s _).1)
          (fun r ↦ (lorentzForm_fderiv_dsExtZ_orth hρt₀ θ s _).2), hlt.1, zero_mul]
      rw [hterm1, hterm2, zero_add, zero_add]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hcomm θ (j.succAbove m)]
    have hIBP := integral_toSphere_det2_fderiv_eq hn
      ((contDiffOn_dsExtNu (hfam.2 t₀ ht₀)).of_le le_top)
      ((contDiffOn_dsExtY (hfam.2 t₀ ht₀)).of_le le_top)
      hw_smooth
      ((contDiffOn_dsExtZ (hfam.2 t₀ ht₀) s).of_le le_top)
    have hLHS_eq : (∫ θ : S, Φ' t₀ θ ∂μ) =
        (∫ θ : S,
          (∑ j : Fin (n + 1), ((-1 : ℝ) ^ (j : ℕ)) * (θ : SpaceForm.EuclideanAmbient n) j *
            ∑ m : Fin n, det2 (w (θ : SpaceForm.EuclideanAmbient n))
              (dsExtY (ρ t₀) (θ : SpaceForm.EuclideanAmbient n))
              (Function.update
                (fun r ↦ fderiv ℝ (dsExtZ (ρ t₀) s) (θ : SpaceForm.EuclideanAmbient n)
                  (EuclideanSpace.single (j.succAbove r) 1))
                m (fderiv ℝ (dsExtNu (ρ t₀)) (θ : SpaceForm.EuclideanAmbient n)
                  (EuclideanSpace.single (j.succAbove m) 1)))) ∂μ) +
        (∫ θ : S,
          (∑ j : Fin (n + 1), ((-1 : ℝ) ^ (j : ℕ)) * (θ : SpaceForm.EuclideanAmbient n) j *
            ∑ m : Fin n, det2 (dsExtNu (ρ t₀) (θ : SpaceForm.EuclideanAmbient n))
              (w (θ : SpaceForm.EuclideanAmbient n))
              (Function.update
                (fun r ↦ fderiv ℝ (dsExtZ (ρ t₀) s) (θ : SpaceForm.EuclideanAmbient n)
                  (EuclideanSpace.single (j.succAbove r) 1))
                m (fderiv ℝ (dsExtY (ρ t₀)) (θ : SpaceForm.EuclideanAmbient n)
                  (EuclideanSpace.single (j.succAbove m) 1)))) ∂μ) := by
      rw [← hIBP]
      exact integral_congr_ae (Filter.Eventually.of_forall hΦ'_simp)
    have hw_eq : ∀ θ : S,
        w (θ : SpaceForm.EuclideanAmbient n) =
          fderivWithin ℝ Y_fam D (t₀, (θ : SpaceForm.EuclideanAmbient n)) (1, 0) +
            s • fderivWithin ℝ Nu_fam D (t₀, (θ : SpaceForm.EuclideanAmbient n)) (1, 0) :=
      fun θ ↦ by
        have hline : HasDerivWithinAt (fun u : ℝ ↦ (u, (θ : SpaceForm.EuclideanAmbient n)))
            ((1 : ℝ), (0 : SpaceForm.EuclideanAmbient n)) I t₀ :=
          (hasDerivWithinAt_id t₀ I).prodMk (hasDerivWithinAt_const t₀ I _)
        have hZ_d : HasDerivWithinAt (fun u ↦ Z_fam (u, (θ : SpaceForm.EuclideanAmbient n)))
            (w (θ : SpaceForm.EuclideanAmbient n)) I t₀ := by
          simpa only [Function.comp_def] using
            (hZ_smooth.differentiableOn (by simp) _
              ⟨ht₀, hθ_ne θ⟩).hasFDerivWithinAt.comp_hasDerivWithinAt t₀ hline
              (fun u hu ↦ ⟨hu, hθ_ne θ⟩)
        have hY_d : HasDerivWithinAt (fun u ↦ Y_fam (u, (θ : SpaceForm.EuclideanAmbient n)))
            (fderivWithin ℝ Y_fam D (t₀, (θ : SpaceForm.EuclideanAmbient n)) (1, 0)) I t₀ := by
          simpa only [Function.comp_def] using
            (hY_smooth.differentiableOn (by simp) _
              ⟨ht₀, hθ_ne θ⟩).hasFDerivWithinAt.comp_hasDerivWithinAt t₀ hline
              (fun u hu ↦ ⟨hu, hθ_ne θ⟩)
        have hN_d : HasDerivWithinAt (fun u ↦ Nu_fam (u, (θ : SpaceForm.EuclideanAmbient n)))
            (fderivWithin ℝ Nu_fam D (t₀, (θ : SpaceForm.EuclideanAmbient n)) (1, 0)) I t₀ := by
          simpa only [Function.comp_def] using
            (hNu_smooth.differentiableOn (by simp) _
              ⟨ht₀, hθ_ne θ⟩).hasFDerivWithinAt.comp_hasDerivWithinAt t₀ hline
              (fun u hu ↦ ⟨hu, hθ_ne θ⟩)
        exact (hZ_d.derivWithin (huniqI t₀ ht₀)).symm.trans
          ((hY_d.add (hN_d.const_smul s)).derivWithin (huniqI t₀ ht₀))
    have hTermA : ∀ θ : S,
        (∑ j : Fin (n + 1), ((-1 : ℝ) ^ (j : ℕ)) * (θ : SpaceForm.EuclideanAmbient n) j *
          ∑ m : Fin n, det2 (w (θ : SpaceForm.EuclideanAmbient n))
            (dsExtY (ρ t₀) (θ : SpaceForm.EuclideanAmbient n))
            (Function.update
              (fun r ↦ fderiv ℝ (dsExtZ (ρ t₀) s) (θ : SpaceForm.EuclideanAmbient n)
                (EuclideanSpace.single (j.succAbove r) 1))
              m (fderiv ℝ (dsExtNu (ρ t₀)) (θ : SpaceForm.EuclideanAmbient n)
                (EuclideanSpace.single (j.succAbove m) 1)))) =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * s ^ k *
          ((n - k : ℝ) *
            (normElemSymm (k + 1)
              (SpaceForm.deSitterPrincipalCurvatures (SpaceForm.deSitterCoordSlab (ρ t₀)) θ) *
              (derivWithin (fun t ↦ ρ t θ) I t₀ * Real.cosh (ρ t₀ θ) ^ n))) := fun θ ↦ by
      have hρt₀ := hfam.2 t₀ ht₀
      have hlt := lorentzForm_timeDerivs huniqI ht₀ hfam θ
      have hν_self := lorentzForm_dsExtNu_self hρt₀ (hθ_ne θ)
      have hY_self := lorentzForm_dsExtY_self (ρ := ρ t₀) (hθ_ne θ)
      have hνY : TauCeti.lorentzForm (dsExtNu (ρ t₀) (θ : SpaceForm.EuclideanAmbient n))
          (dsExtY (ρ t₀) (θ : SpaceForm.EuclideanAmbient n)) = 0 := by
        rw [TauCeti.lorentzForm_comm]; exact lorentzForm_dsExtY_dsExtNu hρt₀ (hθ_ne θ)
      have hwν : -TauCeti.lorentzForm (w (θ : SpaceForm.EuclideanAmbient n))
          (dsExtNu (ρ t₀) (θ : SpaceForm.EuclideanAmbient n)) =
          derivWithin (fun t ↦ ρ t θ) I t₀ / SpaceForm.deSitterTilt (ρ t₀) θ := by
        rw [hw_eq θ, TauCeti.lorentzForm_comm, map_add, map_smul, smul_eq_mul,
          TauCeti.lorentzForm_comm (dsExtNu (ρ t₀) _), TauCeti.lorentzForm_comm (dsExtNu (ρ t₀) _),
          hlt.2.1, mul_zero, add_zero, hlt.2.2.1]
      have hfactor : ∀ (j : Fin (n + 1)) (m : Fin n),
          det2 (w (θ : SpaceForm.EuclideanAmbient n))
            (dsExtY (ρ t₀) (θ : SpaceForm.EuclideanAmbient n))
            (Function.update
              (fun r ↦ fderiv ℝ (dsExtZ (ρ t₀) s) (θ : SpaceForm.EuclideanAmbient n)
                (EuclideanSpace.single (j.succAbove r) 1))
              m (fderiv ℝ (dsExtNu (ρ t₀)) (θ : SpaceForm.EuclideanAmbient n)
                (EuclideanSpace.single (j.succAbove m) 1))) =
          (derivWithin (fun t ↦ ρ t θ) I t₀ / SpaceForm.deSitterTilt (ρ t₀) θ) *
            det2 (dsExtNu (ρ t₀) (θ : SpaceForm.EuclideanAmbient n))
              (dsExtY (ρ t₀) (θ : SpaceForm.EuclideanAmbient n))
              (Function.update
                (fun r ↦ fderiv ℝ (dsExtZ (ρ t₀) s) (θ : SpaceForm.EuclideanAmbient n)
                  (EuclideanSpace.single (j.succAbove r) 1))
                m (fderiv ℝ (dsExtNu (ρ t₀)) (θ : SpaceForm.EuclideanAmbient n)
                  (EuclideanSpace.single (j.succAbove m) 1))) := fun j m ↦ by
        rw [det2_eq_neg_lorentzForm_left hν_self hY_self hνY, hwν]
        · intro r; by_cases hr : r = m
          · subst hr; simp only [Function.update_self]
            rw [TauCeti.lorentzForm_comm]
            exact lorentzForm_dsExtNu_fderiv_dsExtNu hρt₀ (hθ_ne θ) _
          · simp only [Function.update_of_ne hr]
            exact (lorentzForm_fderiv_dsExtZ_orth hρt₀ θ s _).1
        · intro r; by_cases hr : r = m
          · subst hr; simp only [Function.update_self]
            rw [TauCeti.lorentzForm_comm]
            exact lorentzForm_dsExtY_fderiv_dsExtNu hρt₀ (hθ_ne θ) _
          · simp only [Function.update_of_ne hr]
            exact (lorentzForm_fderiv_dsExtZ_orth hρt₀ θ s _).2
      simp_rw [hfactor, ← Finset.mul_sum]
      have hpull : ∀ j : Fin (n + 1),
          ((-1 : ℝ) ^ (j : ℕ)) * (θ : SpaceForm.EuclideanAmbient n) j *
            ((derivWithin (fun t ↦ ρ t θ) I t₀ / SpaceForm.deSitterTilt (ρ t₀) θ) *
              ∑ m : Fin n, det2 (dsExtNu (ρ t₀) (θ : SpaceForm.EuclideanAmbient n))
                (dsExtY (ρ t₀) (θ : SpaceForm.EuclideanAmbient n))
                (Function.update
                  (fun r ↦ fderiv ℝ (dsExtZ (ρ t₀) s) (θ : SpaceForm.EuclideanAmbient n)
                    (EuclideanSpace.single (j.succAbove r) 1))
                  m (fderiv ℝ (dsExtNu (ρ t₀)) (θ : SpaceForm.EuclideanAmbient n)
                    (EuclideanSpace.single (j.succAbove m) 1)))) =
          (derivWithin (fun t ↦ ρ t θ) I t₀ / SpaceForm.deSitterTilt (ρ t₀) θ) *
            (((-1 : ℝ) ^ (j : ℕ)) * (θ : SpaceForm.EuclideanAmbient n) j *
              ∑ m : Fin n, det2 (dsExtNu (ρ t₀) (θ : SpaceForm.EuclideanAmbient n))
                (dsExtY (ρ t₀) (θ : SpaceForm.EuclideanAmbient n))
                (Function.update
                  (fun r ↦ fderiv ℝ (dsExtZ (ρ t₀) s) (θ : SpaceForm.EuclideanAmbient n)
                    (EuclideanSpace.single (j.succAbove r) 1))
                  m (fderiv ℝ (dsExtNu (ρ t₀)) (θ : SpaceForm.EuclideanAmbient n)
                    (EuclideanSpace.single (j.succAbove m) 1)))) := fun j ↦ by ring
      simp_rw [hpull, ← Finset.mul_sum]
      rw [sum_sphereFormContract_update_dsExtNu_eq hn hρt₀ θ s]
      have htilt_ne : SpaceForm.deSitterTilt (ρ t₀) θ ≠ 0 := by
        rw [← dsExtTilt_sphere]; exact (dsExtTilt_pos hρt₀ (hθ_ne θ)).ne'
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      field_simp [htilt_ne]
    have hTermB : ∀ θ : S,
        (∑ j : Fin (n + 1), ((-1 : ℝ) ^ (j : ℕ)) * (θ : SpaceForm.EuclideanAmbient n) j *
          ∑ m : Fin n, det2 (dsExtNu (ρ t₀) (θ : SpaceForm.EuclideanAmbient n))
            (w (θ : SpaceForm.EuclideanAmbient n))
            (Function.update
              (fun r ↦ fderiv ℝ (dsExtZ (ρ t₀) s) (θ : SpaceForm.EuclideanAmbient n)
                (EuclideanSpace.single (j.succAbove r) 1))
              m (fderiv ℝ (dsExtY (ρ t₀)) (θ : SpaceForm.EuclideanAmbient n)
                (EuclideanSpace.single (j.succAbove m) 1)))) =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * s ^ k *
          ((k : ℝ) *
            (normElemSymm (k - 1)
              (SpaceForm.deSitterPrincipalCurvatures (SpaceForm.deSitterCoordSlab (ρ t₀)) θ) *
              (derivWithin (fun t ↦ ρ t θ) I t₀ * Real.cosh (ρ t₀ θ) ^ n))) := fun θ ↦ by
      have hρt₀ := hfam.2 t₀ ht₀
      have hlt := lorentzForm_timeDerivs huniqI ht₀ hfam θ
      have hν_self := lorentzForm_dsExtNu_self hρt₀ (hθ_ne θ)
      have hY_self := lorentzForm_dsExtY_self (ρ := ρ t₀) (hθ_ne θ)
      have hνY : TauCeti.lorentzForm (dsExtNu (ρ t₀) (θ : SpaceForm.EuclideanAmbient n))
          (dsExtY (ρ t₀) (θ : SpaceForm.EuclideanAmbient n)) = 0 := by
        rw [TauCeti.lorentzForm_comm]; exact lorentzForm_dsExtY_dsExtNu hρt₀ (hθ_ne θ)
      have hwY : TauCeti.lorentzForm (w (θ : SpaceForm.EuclideanAmbient n))
          (dsExtY (ρ t₀) (θ : SpaceForm.EuclideanAmbient n)) =
          s * (derivWithin (fun t ↦ ρ t θ) I t₀ / SpaceForm.deSitterTilt (ρ t₀) θ) := by
        rw [hw_eq θ, TauCeti.lorentzForm_comm, map_add, map_smul, smul_eq_mul,
          TauCeti.lorentzForm_comm (dsExtY (ρ t₀) _), TauCeti.lorentzForm_comm (dsExtY (ρ t₀) _),
          hlt.1, zero_add, hlt.2.2.2]
      have hfactor : ∀ (j : Fin (n + 1)) (m : Fin n),
          det2 (dsExtNu (ρ t₀) (θ : SpaceForm.EuclideanAmbient n))
            (w (θ : SpaceForm.EuclideanAmbient n))
            (Function.update
              (fun r ↦ fderiv ℝ (dsExtZ (ρ t₀) s) (θ : SpaceForm.EuclideanAmbient n)
                (EuclideanSpace.single (j.succAbove r) 1))
              m (fderiv ℝ (dsExtY (ρ t₀)) (θ : SpaceForm.EuclideanAmbient n)
                (EuclideanSpace.single (j.succAbove m) 1))) =
          (derivWithin (fun t ↦ ρ t θ) I t₀ / SpaceForm.deSitterTilt (ρ t₀) θ) *
            (s * det2 (dsExtNu (ρ t₀) (θ : SpaceForm.EuclideanAmbient n))
              (dsExtY (ρ t₀) (θ : SpaceForm.EuclideanAmbient n))
              (Function.update
                (fun r ↦ fderiv ℝ (dsExtZ (ρ t₀) s) (θ : SpaceForm.EuclideanAmbient n)
                  (EuclideanSpace.single (j.succAbove r) 1))
                m (fderiv ℝ (dsExtY (ρ t₀)) (θ : SpaceForm.EuclideanAmbient n)
                  (EuclideanSpace.single (j.succAbove m) 1)))) := fun j m ↦ by
        rw [det2_eq_lorentzForm_right hν_self hY_self hνY, hwY]
        · ring
        · intro r; by_cases hr : r = m
          · subst hr; simp only [Function.update_self]
            rw [TauCeti.lorentzForm_comm]
            exact lorentzForm_dsExtNu_fderiv_dsExtY hρt₀ (hθ_ne θ) _
          · simp only [Function.update_of_ne hr]
            exact (lorentzForm_fderiv_dsExtZ_orth hρt₀ θ s _).1
        · intro r; by_cases hr : r = m
          · subst hr; simp only [Function.update_self]
            rw [TauCeti.lorentzForm_comm]
            exact lorentzForm_dsExtY_fderiv_dsExtY hρt₀ (hθ_ne θ) _
          · simp only [Function.update_of_ne hr]
            exact (lorentzForm_fderiv_dsExtZ_orth hρt₀ θ s _).2
      simp_rw [hfactor, ← Finset.mul_sum]
      have hpull : ∀ j : Fin (n + 1),
          ((-1 : ℝ) ^ (j : ℕ)) * (θ : SpaceForm.EuclideanAmbient n) j *
            ((derivWithin (fun t ↦ ρ t θ) I t₀ / SpaceForm.deSitterTilt (ρ t₀) θ) *
              (s * ∑ m : Fin n, det2 (dsExtNu (ρ t₀) (θ : SpaceForm.EuclideanAmbient n))
                (dsExtY (ρ t₀) (θ : SpaceForm.EuclideanAmbient n))
                (Function.update
                  (fun r ↦ fderiv ℝ (dsExtZ (ρ t₀) s) (θ : SpaceForm.EuclideanAmbient n)
                    (EuclideanSpace.single (j.succAbove r) 1))
                  m (fderiv ℝ (dsExtY (ρ t₀)) (θ : SpaceForm.EuclideanAmbient n)
                    (EuclideanSpace.single (j.succAbove m) 1))))) =
          (derivWithin (fun t ↦ ρ t θ) I t₀ / SpaceForm.deSitterTilt (ρ t₀) θ) *
            (s * (((-1 : ℝ) ^ (j : ℕ)) * (θ : SpaceForm.EuclideanAmbient n) j *
              ∑ m : Fin n, det2 (dsExtNu (ρ t₀) (θ : SpaceForm.EuclideanAmbient n))
                (dsExtY (ρ t₀) (θ : SpaceForm.EuclideanAmbient n))
                (Function.update
                  (fun r ↦ fderiv ℝ (dsExtZ (ρ t₀) s) (θ : SpaceForm.EuclideanAmbient n)
                    (EuclideanSpace.single (j.succAbove r) 1))
                  m (fderiv ℝ (dsExtY (ρ t₀)) (θ : SpaceForm.EuclideanAmbient n)
                    (EuclideanSpace.single (j.succAbove m) 1))))) := fun j ↦ by ring
      simp_rw [hpull, ← Finset.mul_sum]
      rw [smul_sum_sphereFormContract_update_dsExtY_eq hn hρt₀ θ s]
      have htilt_ne : SpaceForm.deSitterTilt (ρ t₀) θ ≠ 0 := by
        rw [← dsExtTilt_sphere]; exact (dsExtTilt_pos hρt₀ (hθ_ne θ)).ne'
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      field_simp [htilt_ne]
    rw [hLHS_eq, integral_congr_ae (Filter.Eventually.of_forall hTermA),
      integral_congr_ae (Filter.Eventually.of_forall hTermB),
      integral_finset_sum_real, integral_finset_sum_real, ← Finset.sum_add_distrib]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [integral_const_mul]
      dsimp only [J]; ring
    · intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact ((hInt_J (k - 1) (Nat.sub_le k 1 |>.trans hkn)).const_mul _).const_mul _
    · intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hkeq : k = n
      · subst hkeq; simp
      · exact ((hInt_J (k + 1) (by omega)).const_mul _).const_mul _

end PaperLib.SpaceForm
