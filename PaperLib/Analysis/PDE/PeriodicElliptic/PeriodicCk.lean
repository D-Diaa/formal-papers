module

public import PaperLib.Analysis.Holder.Equiv
public import PaperLib.Analysis.Holder.PeriodicC2
public import PaperLib.Analysis.Holder.Scale
public import TauCeti.Analysis.Holder.Product

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Holder.CompLinear

/-!
# Higher-Order Periodic Hölder Spaces and Smooth Lifting

Constructs the `T`-periodic higher-order Banach-valued Hölder spaces
`PaperLib.PeriodicHolder.PeriodicCkHolderSpace T k β E` ($C_T^{k,\beta}(\mathbb{R}, E)$) as the
closed submodule `PaperLib.PeriodicHolder.periodicCkHolderSubmodule` inside
`TauCeti.CkHolderSpace k β ℝ E`.

## Main declarations

* `PaperLib.PeriodicHolder.periodicCkHolderSubmodule`,
  `PaperLib.PeriodicHolder.isClosed_periodicCkHolderSubmodule`,
  `PaperLib.PeriodicHolder.instCompleteSpace_periodicCkHolderSubmodule`.
* `PaperLib.PeriodicHolder.PeriodicCkHolderSpace`, `iteratedDerivBCF`, `norm_def`.
* `PaperLib.PeriodicHolder.PeriodicCkHolderSpace.evalCLM`, `const`, `constL`, `reflectL`,
  `phaseShiftL`, `toHolderL`, `ofOrderLeL`, `ofExponentLeL`, `derivL`, `topIteratedDerivL`,
  `meanL`, `realMeanL`.
* `PaperLib.PeriodicHolder.periodicCk0EquivHolder`,
  `PaperLib.PeriodicHolder.periodicCk1EquivC1`,
  `PaperLib.PeriodicHolder.periodicCk2EquivC2`.
* `PaperLib.PeriodicHolder.PeriodicCkHolderSpace.antiderivFromZeroL`,
  `deriv_antiderivFromZeroL`, `antiderivFromZeroL_apply_zero`,
  `apply_eq_add_antiderivFromZeroL_of_hasDerivAt`,
  `eq_constL_add_antiderivFromZeroL_of_hasDerivAt`, `eq_constL_add_antiderivFromZeroL`,
  `exists_contDiffOn_periodicCk_succ_of_deriv`.
* `PaperLib.PeriodicHolder.PeriodicCkHolderSpace.compPeriodicCk₂`, `mulBL`, `mulBL_apply`,
  `contDiff_mulBL_sq`.
* `PaperLib.PeriodicHolder.exists_ckHolderSpace_not_mem_periodicCkHolderSubmodule`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology TauCeti
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff

namespace PaperLib.PeriodicHolder

/-! ### 1. Super-Lipschitz Degeneracy and 1D Derivative Helpers -/

section Helpers
private theorem holderWith_constant_of_one_lt {F : Type*} [NormedAddCommGroup F]
    {C β : ℝ≥0} (hβ : 1 < β) {g : ℝ → F} (hg : HolderWith C β g) (x y : ℝ) : g x = g y := by
  by_cases hxy : x = y
  · exact hxy ▸ rfl
  set d : ℝ := dist x y; have hd_pos : 0 < d := dist_pos.mpr hxy
  have hβ1 : 0 < (β : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hβ)
  have hbound (n : ℕ) (hn : 1 ≤ n) :
      dist (g x) (g y) ≤ (C : ℝ) * d ^ (β : ℝ) * ((n : ℝ) ^ ((β : ℝ) - 1))⁻¹ := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let z : ℕ → ℝ := fun j ↦ x + ((j : ℝ) / n) * (y - x)
    have hstep (j : ℕ) : dist (g (z j)) (g (z (j + 1))) ≤ (C : ℝ) * (d / n) ^ (β : ℝ) := by
      have hdz : dist (z j) (z (j + 1)) = d / n := by
        rw [Real.dist_eq, show z j - z (j + 1) = -((n : ℝ)⁻¹ * (y - x)) by
          dsimp [z]; push_cast; field_simp [hn_pos.ne']; ring,
          abs_neg, abs_mul, abs_inv, abs_of_pos hn_pos, abs_sub_comm, ← Real.dist_eq]; ring
      simpa only [hdz] using hg.dist_le (z j) (z (j + 1))
    have htri (m : ℕ) : dist (g (z 0)) (g (z m)) ≤
        ∑ j ∈ Finset.range m, dist (g (z j)) (g (z (j + 1))) := by
      induction m with | zero => simp | succ m ih =>
        exact (dist_triangle _ (g (z m)) _).trans (by rw [Finset.sum_range_succ]; gcongr)
    have hsum := (htri n).trans (Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ hstep j)
    rw [show z 0 = x from by simp [z], show z n = y from by simp [z, div_self hn_pos.ne'],
      Finset.card_range, nsmul_eq_mul] at hsum
    refine hsum.trans_eq ?_
    rw [div_eq_mul_inv, Real.mul_rpow hd_pos.le (inv_nonneg.mpr hn_pos.le), Real.inv_rpow hn_pos.le]
    calc (n : ℝ) * ((C : ℝ) * (d ^ (β : ℝ) * ((n : ℝ) ^ (β : ℝ))⁻¹))
        = (C : ℝ) * d ^ (β : ℝ) * ((n : ℝ) * ((n : ℝ) ^ (β : ℝ))⁻¹) := by ring
      _ = _ := by rw [Real.rpow_sub hn_pos, Real.rpow_one, inv_div, div_eq_mul_inv]
  have hlim : Tendsto (fun n : ℕ ↦
      (C : ℝ) * d ^ (β : ℝ) * (((n + 1 : ℕ) : ℝ) ^ ((β : ℝ) - 1))⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hβ1).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))))
  exact dist_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
    fun n ↦ hbound (n + 1) (Nat.le_add_left 1 n)) dist_nonneg)

private theorem eq_const_of_bounded_fderiv_const {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {h : ℝ → F} {M : ℝ} (hM : ∀ x, ‖h x‖ ≤ M) (hdiff : Differentiable ℝ h)
    {L : ℝ →L[ℝ] F} (hL : ∀ x, fderiv ℝ h x = L) (x : ℝ) : h x = h 0 := by
  have hsub : ∀ y, h y - L y = h 0 := fun y ↦ by
    simpa using is_const_of_fderiv_eq_zero (fun z ↦ (hdiff z).sub L.differentiableAt)
      (fun z ↦ by rw [((hdiff z).hasFDerivAt.sub L.hasFDerivAt).fderiv, hL z, sub_self]) y 0
  have hL1 : L 1 = 0 := by
    by_contra hne; have hpos : 0 < ‖L 1‖ := norm_pos_iff.mpr hne
    have hr : ‖L (((2 * |M| + 1) / ‖L 1‖) • (1 : ℝ))‖ ≤ 2 * M := by
      rw [show L (((2 * |M| + 1) / ‖L 1‖) • (1 : ℝ)) =
        h (((2 * |M| + 1) / ‖L 1‖) • (1 : ℝ)) - h 0 by rw [← hsub _]; abel]
      exact (norm_sub_le _ _).trans (by linarith [hM (((2 * |M| + 1) / ‖L 1‖) • 1), hM 0])
    rw [L.map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by positivity) hpos),
      div_mul_cancel₀ _ hpos.ne'] at hr; linarith [le_abs_self M]
  simpa [show L x = 0 by rw [show x = x • (1 : ℝ) by simp, L.map_smul, hL1, smul_zero]] using
    hsub x

private theorem ckHolderSpace_eq_const_of_one_lt {k : ℕ} {β : ℝ≥0} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hβ : 1 < β)
    (f : CkHolderSpace k β ℝ E) (t : ℝ) : f t = f 0 := by
  have hstep : ∀ d ≤ k, ∀ x : ℝ,
      _root_.iteratedFDeriv ℝ (k - d) f x = _root_.iteratedFDeriv ℝ (k - d) f 0 := by
    intro d; induction d with
    | zero => exact fun _ x ↦
        holderWith_constant_of_one_lt hβ f.memHolder_iteratedFDeriv.holderWith x 0
    | succ d ih =>
      intro hd x; have hm_lt : k - (d + 1) < k := by omega
      have ih' (z : ℝ) : _root_.iteratedFDeriv ℝ (k - (d + 1) + 1) f z =
          _root_.iteratedFDeriv ℝ (k - (d + 1) + 1) f 0 := by
        rw [show k - (d + 1) + 1 = k - d by omega]; exact ih (by omega) z
      exact eq_const_of_bounded_fderiv_const (M := ‖f‖)
        (fun z ↦ f.norm_iteratedFDeriv_apply_le hm_lt.le z)
        (f.contDiff.differentiable_iteratedFDeriv (by exact_mod_cast hm_lt))
        (L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k - (d + 1) + 1) ↦ ℝ) E)
          (_root_.iteratedFDeriv ℝ (k - (d + 1) + 1) f 0))
        (fun z ↦ by rw [fderiv_iteratedFDeriv, Function.comp_apply, ih' z]) x
  have h0 := hstep k le_rfl t; rw [Nat.sub_self] at h0
  simpa [iteratedFDeriv_zero_eq_comp] using congrArg (continuousMultilinearCurryFin0 ℝ ℝ E) h0

private theorem norm_compLeftContinuousBounded_piField {i : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (u : ℝ →ᵇ (ℝ [×i]→L[ℝ] E)) :
    ‖((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin i) E).symm.toContinuousLinearEquiv :
        (ℝ [×i]→L[ℝ] E) →L[ℝ] E).compLeftContinuousBounded ℝ u‖ = ‖u‖ := by
  let e := (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin i) E).symm
  have hpt : ∀ t, ((e.toContinuousLinearEquiv : (ℝ [×i]→L[ℝ] E) →L[ℝ] E).compLeftContinuousBounded
      ℝ u) t = e (u t) := fun t ↦ by simp
  refine le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg u)).mpr fun t ↦ ?_)
    ((BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun t ↦ ?_)
  · rw [hpt t, e.norm_map]; exact u.norm_coe_le_norm t
  · have ht := ((e.toContinuousLinearEquiv : (ℝ [×i]→L[ℝ] E) →L[ℝ] E).compLeftContinuousBounded
      ℝ u).norm_coe_le_norm t; rwa [hpt t, e.norm_map] at ht

private theorem memHolder_iteratedFDeriv_iff_iteratedDeriv {β : ℝ≥0} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (f : ℝ → E) :
    MemHolder β (_root_.iteratedFDeriv ℝ k f) ↔ MemHolder β (iteratedDeriv k f) :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨C, by rw [iteratedDeriv_eq_equiv_comp]; exact
    (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) E).symm.isometry.comp_holderWith hC⟩,
   fun ⟨C, hC⟩ ↦ ⟨C, by rw [iteratedFDeriv_eq_equiv_comp]; exact
    (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) E).isometry.comp_holderWith hC⟩⟩

private theorem nnHolderNorm_iteratedFDeriv_eq_iteratedDeriv {β : ℝ≥0} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (f : ℝ → E) :
    nnHolderNorm β (_root_.iteratedFDeriv ℝ k f) = nnHolderNorm β (iteratedDeriv k f) := by
  rw [iteratedFDeriv_eq_equiv_comp, Function.comp_def]
  exact HolderSpace.nnHolderNorm_comp_linearIsometryEquiv
    (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) E) (iteratedDeriv k f)

private theorem norm_ofBCF_eq {T : ℝ} {β : ℝ≥0} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ →ᵇ E} (hf : MemHolder β (f : ℝ → E)) (hp : Function.Periodic f T) :
    ‖PeriodicHolderSpace.ofBoundedContinuousFunction f hf hp‖ =
      ‖f‖ + (nnHolderNorm β (f : ℝ → E) : ℝ) := by
  rw [PeriodicHolderSpace.norm_def,
    PeriodicHolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction,
    show (PeriodicHolderSpace.ofBoundedContinuousFunction f hf hp : ℝ → E) = f from
      funext fun t ↦ PeriodicHolderSpace.ofBoundedContinuousFunction_apply f hf hp t]

private theorem norm_bcf_and_sem_le {T : ℝ} {β : ℝ≥0} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ →ᵇ E} {h : PeriodicHolderSpace T β E}
    (hf : ∀ t, f t = h t) {g : ℝ → E} (hg : ∀ t, g t = h t) :
    ‖f‖ + (nnHolderNorm β g : ℝ) ≤ ‖h‖ := by
  rw [PeriodicHolderSpace.norm_def, show g = h from funext hg]
  exact add_le_add ((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun t ↦ by
    rw [hf t, ← PeriodicHolderSpace.toBoundedContinuousFunction_apply]
    exact h.toBoundedContinuousFunction.norm_coe_le_norm t) le_rfl
end Helpers

/-! ### 2. The Closed Periodic Submodule and `PeriodicCkHolderSpace` -/

section PeriodicSubmodule
variable (T : ℝ) (k : ℕ) (β : ℝ≥0) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
private def ckEvalCLM (t : ℝ) : CkHolderSpace k β ℝ E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f t, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
    1 fun f ↦ by rw [one_mul]; exact f.norm_apply_le t
private theorem ckEvalCLM_apply (t : ℝ) (f : CkHolderSpace k β ℝ E) :
    ckEvalCLM k β E t f = f t := rfl
/-- The `ℝ`-submodule of `T`-periodic functions inside `CkHolderSpace k β ℝ E`. -/
def periodicCkHolderSubmodule : Submodule ℝ (CkHolderSpace k β ℝ E) where
  carrier := {f | Function.Periodic f T}
  zero_mem' t := by simp
  add_mem' hf hg t := by simp [hf t, hg t]
  smul_mem' c f hf t := by simp [hf t]
variable {T k β E} in
theorem mem_periodicCkHolderSubmodule_iff {f : CkHolderSpace k β ℝ E} :
    f ∈ periodicCkHolderSubmodule T k β E ↔ ∀ t : ℝ, f (t + T) = f t := Iff.rfl
/-- `periodicCkHolderSubmodule T k β E` is closed in `CkHolderSpace k β ℝ E`. -/
theorem isClosed_periodicCkHolderSubmodule :
    IsClosed (periodicCkHolderSubmodule T k β E : Set (CkHolderSpace k β ℝ E)) := by
  have h : (periodicCkHolderSubmodule T k β E : Set (CkHolderSpace k β ℝ E)) =
      ⋂ t : ℝ, (ckEvalCLM k β E (t + T) - ckEvalCLM k β E t) ⁻¹' {0} := by
    ext f; simp [mem_periodicCkHolderSubmodule_iff, ckEvalCLM_apply, sub_eq_zero]
  rw [h]; exact isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (ContinuousLinearMap.continuous _)
/-- The periodic `C^{k,β}` submodule is complete whenever `E` is complete. -/
instance instCompleteSpace_periodicCkHolderSubmodule [CompleteSpace E] :
    CompleteSpace (periodicCkHolderSubmodule T k β E) :=
  (isClosed_periodicCkHolderSubmodule T k β E).completeSpace_coe
end PeriodicSubmodule

/-- The Banach space `C_T^{k,β}(ℝ, E)` of `T`-periodic `C^k` functions `ℝ → E` with bounded
iterated derivatives through order `k` and globally `β`-Hölder `k`-th derivative, carrying the
exact `ℓ¹`-sum norm `‖u‖ = ∑ i ≤ k, ‖D^i u‖_∞ + [D^k u]_β` inherited from `CkHolderSpace`. -/
structure PeriodicCkHolderSpace (T : ℝ) (k : ℕ) (β : ℝ≥0) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying element of `periodicCkHolderSubmodule T k β E`. -/
  toSubmodule : periodicCkHolderSubmodule T k β E

namespace PeriodicCkHolderSpace
section Basic
variable {T : ℝ} {k m : ℕ} {β γ : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The underlying element of `TauCeti.CkHolderSpace k β ℝ E`. -/
@[expose] def toCkHolderSpace (u : PeriodicCkHolderSpace T k β E) : CkHolderSpace k β ℝ E :=
  u.toSubmodule.1
/-- Construct a `PeriodicCkHolderSpace` element from a `T`-periodic `CkHolderSpace` element. -/
@[expose] def ofCkHolderSpace (f : CkHolderSpace k β ℝ E) (hf : Function.Periodic f T) :
    PeriodicCkHolderSpace T k β E := ⟨⟨f, mem_periodicCkHolderSubmodule_iff.mpr hf⟩⟩
/-- Construct a `PeriodicCkHolderSpace` element from a `T`-periodic `C^k` function. -/
def ofContDiff (f : ℝ → E) (hf : ContDiff ℝ k f)
    (hbdd : ∀ i ≤ k, ∃ C, ∀ x : ℝ, ‖_root_.iteratedFDeriv ℝ i f x‖ ≤ C)
    (hholder : MemHolder β (_root_.iteratedFDeriv ℝ k f)) (hp : Function.Periodic f T) :
    PeriodicCkHolderSpace T k β E :=
  ofCkHolderSpace (CkHolderSpace.ofContDiff f hf hbdd hholder) fun t ↦ by
    simpa only [CkHolderSpace.coe_ofContDiff] using hp t
/-- Coercion from `PeriodicCkHolderSpace T k β E` to functions `ℝ → E`. -/
instance : FunLike (PeriodicCkHolderSpace T k β E) ℝ E where
  coe u := u.toCkHolderSpace
  coe_injective u v h := by
    cases u; cases v; congr 1; exact Subtype.ext (CkHolderSpace.ext fun t ↦ congrFun h t)
/-- Extensionality by pointwise equality on `ℝ`. -/
@[ext] theorem ext {u v : PeriodicCkHolderSpace T k β E} (h : ∀ t : ℝ, u t = v t) : u = v :=
  DFunLike.ext u v h

section SimpAPI
variable (u v : PeriodicCkHolderSpace T k β E) (t : ℝ)
@[simp] theorem toCkHolderSpace_apply : u.toCkHolderSpace t = u t := rfl
@[simp] theorem coe_toCkHolderSpace : (u.toCkHolderSpace : ℝ → E) = u := rfl
@[simp] theorem toCkHolderSpace_ofCkHolderSpace (f : CkHolderSpace k β ℝ E)
    (hf : Function.Periodic f T) : (ofCkHolderSpace f hf).toCkHolderSpace = f := rfl
@[simp] theorem ofCkHolderSpace_apply (f : CkHolderSpace k β ℝ E)
    (hf : Function.Periodic f T) (t : ℝ) : ofCkHolderSpace f hf t = f t := rfl
@[simp] theorem ofContDiff_apply (f : ℝ → E) (hf : ContDiff ℝ k f)
    (hbdd : ∀ i ≤ k, ∃ C, ∀ x : ℝ, ‖_root_.iteratedFDeriv ℝ i f x‖ ≤ C)
    (hholder : MemHolder β (_root_.iteratedFDeriv ℝ k f)) (hp : Function.Periodic f T) (t : ℝ) :
    ofContDiff f hf hbdd hholder hp t = f t :=
  congrFun (CkHolderSpace.coe_ofContDiff f hf hbdd hholder) t
@[simp] theorem coe_ofContDiff (f : ℝ → E) (hf : ContDiff ℝ k f)
    (hbdd : ∀ i ≤ k, ∃ C, ∀ x : ℝ, ‖_root_.iteratedFDeriv ℝ i f x‖ ≤ C)
    (hholder : MemHolder β (_root_.iteratedFDeriv ℝ k f)) (hp : Function.Periodic f T) :
    ⇑(ofContDiff f hf hbdd hholder hp) = f := funext (ofContDiff_apply f hf hbdd hholder hp)
/-- Injectivity of `toCkHolderSpace`. -/
theorem toCkHolderSpace_injective :
    Function.Injective (toCkHolderSpace : PeriodicCkHolderSpace T k β E → CkHolderSpace k β ℝ E) :=
  fun _ _ h ↦ ext fun s ↦ by rw [← toCkHolderSpace_apply, ← toCkHolderSpace_apply, h]
/-- The underlying function of `u` is `T`-periodic. -/
theorem periodic : Function.Periodic u T := mem_periodicCkHolderSubmodule_iff.mp u.toSubmodule.2
@[simp, grind =] theorem apply_add_period : u (t + T) = u t := u.periodic t
@[simp, grind =] theorem apply_sub_period : u (t - T) = u t := u.periodic.sub_eq t
/-- The underlying function of `u` is `C^k`. -/
theorem contDiff : ContDiff ℝ k (u : ℝ → E) := u.toCkHolderSpace.contDiff
/-- The underlying function of `u` is continuous. -/
theorem continuous : Continuous (u : ℝ → E) := u.contDiff.continuous
/-- The `k`-th Fréchet derivative of `u` is globally `β`-Hölder continuous. -/
theorem memHolder_iteratedFDeriv : MemHolder β (_root_.iteratedFDeriv ℝ k u) :=
  u.toCkHolderSpace.memHolder_iteratedFDeriv
/-- The `k`-th derivative of `u` is globally `β`-Hölder continuous. -/
theorem memHolder_iteratedDeriv : MemHolder β (iteratedDeriv k (u : ℝ → E)) :=
  (memHolder_iteratedFDeriv_iff_iteratedDeriv k (u : ℝ → E)).mp u.memHolder_iteratedFDeriv
end SimpAPI

/-- Zero element of `PeriodicCkHolderSpace T k β E`. -/
instance : Zero (PeriodicCkHolderSpace T k β E) := ⟨⟨0⟩⟩
/-- Addition on `PeriodicCkHolderSpace T k β E`. -/
instance : Add (PeriodicCkHolderSpace T k β E) := ⟨fun u v ↦ ⟨u.toSubmodule + v.toSubmodule⟩⟩
/-- Negation on `PeriodicCkHolderSpace T k β E`. -/
instance : Neg (PeriodicCkHolderSpace T k β E) := ⟨fun u ↦ ⟨-u.toSubmodule⟩⟩
/-- Subtraction on `PeriodicCkHolderSpace T k β E`. -/
instance : Sub (PeriodicCkHolderSpace T k β E) := ⟨fun u v ↦ ⟨u.toSubmodule - v.toSubmodule⟩⟩
/-- Real scalar multiplication on `PeriodicCkHolderSpace T k β E`. -/
instance : SMul ℝ (PeriodicCkHolderSpace T k β E) := ⟨fun c u ↦ ⟨c • u.toSubmodule⟩⟩
/-- Natural scalar multiplication on `PeriodicCkHolderSpace T k β E`. -/
instance : SMul ℕ (PeriodicCkHolderSpace T k β E) := ⟨fun n u ↦ ⟨n • u.toSubmodule⟩⟩
/-- Integer scalar multiplication on `PeriodicCkHolderSpace T k β E`. -/
instance : SMul ℤ (PeriodicCkHolderSpace T k β E) := ⟨fun n u ↦ ⟨n • u.toSubmodule⟩⟩

section AlgSimp
variable (u v : PeriodicCkHolderSpace T k β E) (c t : ℝ) (n : ℕ) (m : ℤ)
@[simp] theorem toCkHolderSpace_zero :
    (0 : PeriodicCkHolderSpace T k β E).toCkHolderSpace = 0 := rfl
@[simp] theorem toCkHolderSpace_add :
    (u + v).toCkHolderSpace = u.toCkHolderSpace + v.toCkHolderSpace := rfl
@[simp] theorem toCkHolderSpace_neg : (-u).toCkHolderSpace = -u.toCkHolderSpace := rfl
@[simp] theorem toCkHolderSpace_sub :
    (u - v).toCkHolderSpace = u.toCkHolderSpace - v.toCkHolderSpace := rfl
@[simp] theorem toCkHolderSpace_smul : (c • u).toCkHolderSpace = c • u.toCkHolderSpace := rfl
@[simp] theorem toCkHolderSpace_nsmul : (n • u).toCkHolderSpace = n • u.toCkHolderSpace := rfl
@[simp] theorem toCkHolderSpace_zsmul : (m • u).toCkHolderSpace = m • u.toCkHolderSpace := rfl
@[simp, grind =] theorem zero_apply : (0 : PeriodicCkHolderSpace T k β E) t = 0 := by
  rw [← toCkHolderSpace_apply, toCkHolderSpace_zero, CkHolderSpace.coe_zero, Pi.zero_apply]
@[simp, grind =] theorem add_apply : (u + v) t = u t + v t := by
  rw [← toCkHolderSpace_apply, toCkHolderSpace_add, CkHolderSpace.coe_add, Pi.add_apply]; rfl
@[simp, grind =] theorem neg_apply : (-u) t = -u t := by
  rw [← toCkHolderSpace_apply, toCkHolderSpace_neg, ← neg_one_smul ℝ u.toCkHolderSpace,
    CkHolderSpace.coe_smul, Pi.smul_apply, neg_one_smul]; rfl
@[simp, grind =] theorem sub_apply : (u - v) t = u t - v t := by
  rw [← toCkHolderSpace_apply, toCkHolderSpace_sub, sub_eq_add_neg, CkHolderSpace.coe_add,
    ← neg_one_smul ℝ v.toCkHolderSpace, CkHolderSpace.coe_smul, Pi.add_apply, Pi.smul_apply,
    neg_one_smul, ← sub_eq_add_neg]; rfl
@[simp, grind =] theorem smul_apply : (c • u) t = c • u t := by
  rw [← toCkHolderSpace_apply, toCkHolderSpace_smul, CkHolderSpace.coe_smul, Pi.smul_apply]; rfl
end AlgSimp

/-- Additive commutative group structure on `PeriodicCkHolderSpace T k β E`. -/
instance : AddCommGroup (PeriodicCkHolderSpace T k β E) :=
  Function.Injective.addCommGroup toCkHolderSpace toCkHolderSpace_injective toCkHolderSpace_zero
    toCkHolderSpace_add toCkHolderSpace_neg toCkHolderSpace_sub
    (fun u n ↦ toCkHolderSpace_nsmul u n) (fun u m ↦ toCkHolderSpace_zsmul u m)
/-- Real module structure on `PeriodicCkHolderSpace T k β E`. -/
instance : Module ℝ (PeriodicCkHolderSpace T k β E) := Function.Injective.module ℝ
  ({ toFun := toCkHolderSpace, map_zero' := toCkHolderSpace_zero,
     map_add' := toCkHolderSpace_add } : PeriodicCkHolderSpace T k β E →+ CkHolderSpace k β ℝ E)
  toCkHolderSpace_injective fun c u ↦ toCkHolderSpace_smul u c

/-- The bounded continuous `i`-th derivative field `iteratedDeriv i u : ℝ →ᵇ E`. -/
def iteratedDerivBCF (u : PeriodicCkHolderSpace T k β E) (i : Fin (k + 1)) : ℝ →ᵇ E :=
  ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin i) E).symm.toContinuousLinearEquiv :
      (ℝ [×i]→L[ℝ] E) →L[ℝ] E).compLeftContinuousBounded ℝ (u.toCkHolderSpace.iteratedFDeriv i)
@[simp, grind =] theorem iteratedDerivBCF_apply (u : PeriodicCkHolderSpace T k β E)
    (i : Fin (k + 1)) (t : ℝ) : u.iteratedDerivBCF i t = iteratedDeriv i (u : ℝ → E) t := by
  change (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin i) E).symm
    (u.toCkHolderSpace.iteratedFDeriv i t) = _
  rw [← CkHolderSpace.iteratedFDeriv_eq, iteratedDeriv_eq_iteratedFDeriv]; rfl
@[simp] theorem norm_iteratedDerivBCF (u : PeriodicCkHolderSpace T k β E) (i : Fin (k + 1)) :
    ‖u.iteratedDerivBCF i‖ = ‖u.toCkHolderSpace.iteratedFDeriv i‖ :=
  norm_compLeftContinuousBounded_piField _
/-- Each bounded derivative `u.iteratedDerivBCF i` is `T`-periodic. -/
theorem periodic_iteratedDerivBCF (u : PeriodicCkHolderSpace T k β E) (i : Fin (k + 1)) :
    Function.Periodic (u.iteratedDerivBCF i) T := fun t ↦ by
  simp only [iteratedDerivBCF_apply]; exact u.periodic.iteratedDeriv i t
@[simp] theorem iteratedDerivBCF_zero (i : Fin (k + 1)) :
    (0 : PeriodicCkHolderSpace T k β E).iteratedDerivBCF i = 0 := by
  ext t; simp [iteratedDerivBCF_apply, show (⇑(0 : PeriodicCkHolderSpace T k β E)) = 0 from
    funext zero_apply]
@[simp] theorem iteratedDerivBCF_add (u v : PeriodicCkHolderSpace T k β E) (i : Fin (k + 1)) :
    (u + v).iteratedDerivBCF i = u.iteratedDerivBCF i + v.iteratedDerivBCF i := by
  ext t; simp only [iteratedDerivBCF_apply, _root_.add_apply]
  rw [show (⇑(u + v) : ℝ → E) = ⇑u + ⇑v from funext (add_apply u v),
    iteratedDeriv_add (u.contDiff.contDiffAt.of_le (by exact_mod_cast i.is_le))
      (v.contDiff.contDiffAt.of_le (by exact_mod_cast i.is_le))]
@[simp] theorem iteratedDerivBCF_neg (u : PeriodicCkHolderSpace T k β E) (i : Fin (k + 1)) :
    (-u).iteratedDerivBCF i = -u.iteratedDerivBCF i := by
  ext t; simp only [iteratedDerivBCF_apply, _root_.neg_apply]
  rw [show (⇑(-u) : ℝ → E) = -⇑u from funext (neg_apply u), iteratedDeriv_neg]
@[simp] theorem iteratedDerivBCF_sub (u v : PeriodicCkHolderSpace T k β E) (i : Fin (k + 1)) :
    (u - v).iteratedDerivBCF i = u.iteratedDerivBCF i - v.iteratedDerivBCF i := by
  rw [sub_eq_add_neg, iteratedDerivBCF_add, iteratedDerivBCF_neg, ← sub_eq_add_neg]
@[simp] theorem iteratedDerivBCF_smul (c : ℝ) (u : PeriodicCkHolderSpace T k β E)
    (i : Fin (k + 1)) : (c • u).iteratedDerivBCF i = c • u.iteratedDerivBCF i := by
  ext t; simp only [iteratedDerivBCF_apply, _root_.smul_apply]
  rw [show (⇑(c • u) : ℝ → E) = c • ⇑u from funext (smul_apply u c),
    iteratedDeriv_const_smul (u.contDiff.contDiffAt.of_le (by exact_mod_cast i.is_le)) c]

/-- Exact norm inherited from `TauCeti.CkHolderSpace`: `‖u‖ = ‖u.toCkHolderSpace‖`. -/
instance instNorm : Norm (PeriodicCkHolderSpace T k β E) := ⟨fun u ↦ ‖u.toCkHolderSpace‖⟩
/-- Definitional norm identity `‖u‖ = ‖u.toCkHolderSpace‖`. -/
theorem norm_eq_toCkHolderSpace (u : PeriodicCkHolderSpace T k β E) :
    ‖u‖ = ‖u.toCkHolderSpace‖ := rfl
/-- Explicit sum formula `‖u‖ = ∑ i : Fin (k + 1), ‖u.iteratedDerivBCF i‖ + [D^k u]_β`. -/
theorem norm_def (u : PeriodicCkHolderSpace T k β E) :
    ‖u‖ = ∑ i : Fin (k + 1), ‖u.iteratedDerivBCF i‖ +
      (nnHolderNorm β (iteratedDeriv k (u : ℝ → E)) : ℝ) := by
  rw [norm_eq_toCkHolderSpace, CkHolderSpace.norm_eq]; simp_rw [norm_iteratedDerivBCF]
  rw [nnHolderNorm_iteratedFDeriv_eq_iteratedDeriv, coe_toCkHolderSpace]
/-- Normed additive commutative group structure on `PeriodicCkHolderSpace T k β E`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (PeriodicCkHolderSpace T k β E) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := fun u ↦ norm_nonneg u.toCkHolderSpace
      norm_smul := fun (c : ℝ) u ↦ norm_smul c u.toCkHolderSpace
      norm_triangle := fun u v ↦ norm_add_le u.toCkHolderSpace v.toCkHolderSpace
      norm_eq_zero_iff := fun u ↦ by
        rw [norm_eq_toCkHolderSpace, norm_eq_zero]
        exact ⟨fun h ↦ toCkHolderSpace_injective h, fun h ↦ by rw [h, toCkHolderSpace_zero]⟩ }
/-- Real normed space structure on `PeriodicCkHolderSpace T k β E`. -/
instance instNormedSpace : NormedSpace ℝ (PeriodicCkHolderSpace T k β E) where
  norm_smul_le c u := (norm_smul c u.toCkHolderSpace).le
private theorem isometry_toSubmodule :
    Isometry (toSubmodule : PeriodicCkHolderSpace T k β E → periodicCkHolderSubmodule T k β E) :=
  Isometry.of_dist_eq fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact (Submodule.norm_coe (u.toSubmodule - v.toSubmodule)).symm
/-- `PeriodicCkHolderSpace T k β E` is a Banach space whenever `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (PeriodicCkHolderSpace T k β E) :=
  (isometry_toSubmodule.isUniformInducing.completeSpace_congr (fun s ↦ ⟨⟨s⟩, rfl⟩)).2 inferInstance
/-- Each bounded derivative field satisfies `‖u.iteratedDerivBCF i‖ ≤ ‖u‖`. -/
theorem norm_iteratedDerivBCF_le (u : PeriodicCkHolderSpace T k β E) (i : Fin (k + 1)) :
    ‖u.iteratedDerivBCF i‖ ≤ ‖u‖ := by
  rw [norm_iteratedDerivBCF, norm_eq_toCkHolderSpace]
  exact u.toCkHolderSpace.norm_iteratedFDeriv_le i
/-- Pointwise norm bound `‖u t‖ ≤ ‖u‖`. -/
theorem norm_apply_le (u : PeriodicCkHolderSpace T k β E) (t : ℝ) : ‖u t‖ ≤ ‖u‖ :=
  u.toCkHolderSpace.norm_apply_le t
/-- Pointwise bound `‖iteratedDeriv i u t‖ ≤ ‖u‖` for `i ≤ k`. -/
theorem norm_iteratedDeriv_apply_le (u : PeriodicCkHolderSpace T k β E) {i : ℕ} (hi : i ≤ k)
    (t : ℝ) : ‖iteratedDeriv i (u : ℝ → E) t‖ ≤ ‖u‖ := by
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact u.toCkHolderSpace.norm_iteratedFDeriv_apply_le hi t
/-- Global `β`-Hölder seminorm bound on `iteratedDeriv k u`. -/
theorem nnHolderNorm_iteratedDeriv_le (u : PeriodicCkHolderSpace T k β E) :
    (nnHolderNorm β (iteratedDeriv k (u : ℝ → E)) : ℝ) ≤ ‖u‖ := by
  rw [← nnHolderNorm_iteratedFDeriv_eq_iteratedDeriv, ← coe_toCkHolderSpace]
  exact u.toCkHolderSpace.nnHolderNorm_iteratedFDeriv_le
private theorem holderWith_iteratedDeriv_of_lt (u : PeriodicCkHolderSpace T k β E) {j : ℕ}
    (hj : j < k) : HolderWith (3 * ‖u.toCkHolderSpace‖₊) β (iteratedDeriv j (u : ℝ → E)) := by
  by_cases hβ : β ≤ 1
  · rw [iteratedDeriv_eq_equiv_comp]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin j) E).symm.isometry.comp_holderWith
      (u.toCkHolderSpace.holderWith_iteratedFDeriv_of_le hβ hj.le)
  · push Not at hβ
    have hc : (u : ℝ → E) = fun _ ↦ u 0 :=
      funext (ckHolderSpace_eq_const_of_one_lt hβ u.toCkHolderSpace)
    rw [show iteratedDeriv j (u : ℝ → E) = fun _ ↦ if j = 0 then u 0 else 0 from
      funext fun t ↦ by rw [hc, iteratedDeriv_const]]
    exact (HolderWith.const : HolderWith 0 β _).mono bot_le

/-! ### 3. Continuous Linear Operators, Inclusions, and Mean Functionals -/

/-- Canonical isometric inclusion `PeriodicCkHolderSpace T k β E →L[ℝ] CkHolderSpace k β ℝ E`. -/
def toCkHolderSpaceL : PeriodicCkHolderSpace T k β E →L[ℝ] CkHolderSpace k β ℝ E :=
  LinearMap.mkContinuous
    { toFun := toCkHolderSpace, map_add' := toCkHolderSpace_add,
      map_smul' := fun c u ↦ toCkHolderSpace_smul u c } 1 fun u ↦ by rw [one_mul]; exact le_rfl
@[simp] theorem toCkHolderSpaceL_apply (u : PeriodicCkHolderSpace T k β E) :
    toCkHolderSpaceL u = u.toCkHolderSpace := by rfl
/-- Operator norm bound `‖toCkHolderSpaceL‖ ≤ 1`. -/
theorem norm_toCkHolderSpaceL_le_one :
    ‖toCkHolderSpaceL (T := T) (k := k) (β := β) (E := E)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Evaluation at `t : ℝ` as a continuous `ℝ`-linear map. -/
def evalCLM (t : ℝ) : PeriodicCkHolderSpace T k β E →L[ℝ] E :=
  (ckEvalCLM k β E t).comp toCkHolderSpaceL
@[simp, grind =] theorem evalCLM_apply (t : ℝ) (u : PeriodicCkHolderSpace T k β E) :
    evalCLM t u = u t := by
  change ckEvalCLM k β E t (toCkHolderSpaceL u) = u t; rw [ckEvalCLM_apply]; rfl
@[simp] theorem evalCLM_add_period (t : ℝ) :
    evalCLM (T := T) (k := k) (β := β) (E := E) (t + T) = evalCLM t := by
  ext u; simp [u.apply_add_period t]
/-- Operator norm bound `‖evalCLM t‖ ≤ 1`. -/
theorem norm_evalCLM_le_one (t : ℝ) :
    ‖evalCLM (T := T) (k := k) (β := β) (E := E) t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by simpa using u.norm_apply_le t

/-- Constant function as an element of `PeriodicCkHolderSpace T k β E`. -/
def const (a : E) : PeriodicCkHolderSpace T k β E :=
  ofContDiff (fun _ : ℝ ↦ a) contDiff_const
    (fun i _ ↦ ⟨‖a‖, fun _ ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const]; split_ifs <;> simp⟩)
    (by rcases eq_or_ne k 0 with rfl | hk0
        · rw [iteratedFDeriv_zero_eq_comp]; exact memHolder_const'
        · rw [iteratedFDeriv_const_of_ne hk0]; exact memHolder_zero)
    fun _ ↦ rfl
@[simp, grind =] theorem const_apply (a : E) (t : ℝ) :
    const (T := T) (k := k) (β := β) a t = a := ofContDiff_apply ..
@[simp] theorem norm_const (a : E) : ‖const (T := T) (k := k) (β := β) a‖ = ‖a‖ := by
  have hfun : (const (T := T) (k := k) (β := β) a : ℝ → E) = fun _ ↦ a := funext (const_apply a)
  have h0 : ‖(const (T := T) (k := k) (β := β) a).iteratedDerivBCF 0‖ = ‖a‖ :=
    le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg a)).2 fun t ↦ by
      rw [iteratedDerivBCF_apply, Fin.val_zero, iteratedDeriv_zero, const_apply])
      (by simpa [iteratedDerivBCF_apply, const_apply] using
        ((const (T := T) (k := k) (β := β) a).iteratedDerivBCF 0).norm_coe_le_norm 0)
  have hsucc (j : Fin k) : ‖(const (T := T) (k := k) (β := β) a).iteratedDerivBCF j.succ‖ = 0 := by
    rw [norm_eq_zero]; ext t; rw [iteratedDerivBCF_apply, hfun, iteratedDeriv_const]; simp
  have hsem :
      nnHolderNorm β (iteratedDeriv k (const (T := T) (k := k) (β := β) a : ℝ → E)) = 0 := by
    rw [hfun]; rcases eq_or_ne k 0 with rfl | hk0
    · simp only [iteratedDeriv_zero]; exact nnHolderNorm_const ℝ β a
    · rw [show iteratedDeriv k (fun _ : ℝ ↦ a) = fun _ ↦ (0 : E) from
        funext fun _ ↦ by simp [iteratedDeriv_const, hk0]]; exact nnHolderNorm_const ℝ β 0
  rw [norm_def, Fin.sum_univ_succ, h0]; simp [hsucc, hsem]
@[simp] theorem const_zero : const (T := T) (k := k) (β := β) (0 : E) = 0 := ext fun _ ↦ by simp
@[simp] theorem const_neg (a : E) : const (T := T) (k := k) (β := β) (-a) = -const a :=
  ext fun _ ↦ by simp
@[simp] theorem const_add (a b : E) : const (T := T) (k := k) (β := β) (a + b) =
    const a + const b := ext fun _ ↦ by simp
@[simp] theorem const_smul (c : ℝ) (a : E) : const (T := T) (k := k) (β := β) (c • a) =
    c • const a := ext fun _ ↦ by simp

/-- Constant-function embedding `E →L[ℝ] PeriodicCkHolderSpace T k β E`. -/
def constL : E →L[ℝ] PeriodicCkHolderSpace T k β E :=
  LinearMap.mkContinuous { toFun := const, map_add' := const_add, map_smul' := const_smul }
    1 fun a ↦ by simp
@[simp] theorem constL_apply (a : E) : constL (T := T) (k := k) (β := β) a = const a := by rfl
/-- Operator norm bound `‖constL‖ ≤ 1`. -/
theorem norm_constL_le_one : ‖constL (T := T) (k := k) (β := β) (E := E)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _
@[simp] theorem norm_constL [Nontrivial E] :
    ‖constL (T := T) (k := k) (β := β) (E := E)‖ = 1 := by
  obtain ⟨a, ha⟩ := exists_ne (0 : E); refine le_antisymm norm_constL_le_one ?_
  simpa only [constL_apply, norm_const, le_mul_iff_one_le_left (norm_pos_iff.mpr ha)] using
    (constL (T := T) (k := k) (β := β) (E := E)).le_opNorm a
@[simp] theorem norm_evalCLM [Nontrivial E] (t : ℝ) :
    ‖evalCLM (T := T) (k := k) (β := β) (E := E) t‖ = 1 := by
  obtain ⟨a, ha⟩ := exists_ne (0 : E); refine le_antisymm (norm_evalCLM_le_one t) ?_
  simpa only [evalCLM_apply, const_apply, norm_const, le_mul_iff_one_le_left (norm_pos_iff.mpr ha)]
    using (evalCLM (T := T) (k := k) (β := β) (E := E) t).le_opNorm (const a)
/-- The subspace of constant functions `Set.range constL` is closed in `PeriodicCkHolderSpace`. -/
theorem isClosed_range_constL :
    IsClosed (Set.range (constL (T := T) (k := k) (β := β) (E := E))) := by
  have h : Set.range (constL (T := T) (k := k) (β := β) (E := E)) =
      ⋂ t : ℝ, (evalCLM (T := T) (k := k) (β := β) (E := E) t -
        evalCLM (T := T) (k := k) (β := β) (E := E) 0) ⁻¹' {0} := by
    ext u; simp only [mem_range, mem_iInter, mem_preimage, mem_singleton_iff, _root_.sub_apply,
      evalCLM_apply, sub_eq_zero]
    exact ⟨fun ⟨a, ha⟩ t ↦ by rw [← ha]; simp, fun hu ↦ ⟨u 0, ext fun t ↦ by simp [hu t]⟩⟩
  rw [h]; exact isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (ContinuousLinearMap.continuous _)
/-- Nontriviality of `PeriodicCkHolderSpace T k β E` when `E` is nontrivial. -/
instance instNontrivial [Nontrivial E] : Nontrivial (PeriodicCkHolderSpace T k β E) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne E
  exact ⟨const a, const b, fun h ↦ hab (by simpa using DFunLike.congr_fun h 0)⟩

private def reflectCk (u : PeriodicCkHolderSpace T k β E) : PeriodicCkHolderSpace T k β E :=
  ofCkHolderSpace (CkHolderSpace.compLinearL (-ContinuousLinearMap.id ℝ ℝ) u.toCkHolderSpace)
    fun t ↦ by
      simp only [CkHolderSpace.compLinearL_apply, _root_.neg_apply, ContinuousLinearMap.id_apply,
        toCkHolderSpace_apply]
      rw [neg_add, ← sub_eq_add_neg, u.apply_sub_period]
private theorem reflectCk_apply (u : PeriodicCkHolderSpace T k β E) (t : ℝ) :
    reflectCk u t = u (-t) :=
  CkHolderSpace.compLinearL_apply (-ContinuousLinearMap.id ℝ ℝ) u.toCkHolderSpace t
/-- Isometric reflection operator `(reflectL u) t = u (-t)` on `PeriodicCkHolderSpace T k β E`. -/
def reflectL : PeriodicCkHolderSpace T k β E →L[ℝ] PeriodicCkHolderSpace T k β E :=
  LinearMap.mkContinuous
    { toFun := reflectCk, map_add' := fun _ _ ↦ ext fun _ ↦ by simp [reflectCk_apply],
      map_smul' := fun _ _ ↦ ext fun _ ↦ by simp [reflectCk_apply] }
    1 fun u ↦ by
      rw [one_mul]; change ‖CkHolderSpace.compLinearL (-ContinuousLinearMap.id ℝ ℝ)
        u.toCkHolderSpace‖ ≤ ‖u‖
      have hn : ‖-ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := by simp
      have hmax : (max 1 ‖-ContinuousLinearMap.id ℝ ℝ‖) ^ k *
          max 1 (‖-ContinuousLinearMap.id ℝ ℝ‖ ^ (β : ℝ)) ≤ 1 := by
        rw [max_eq_left hn, max_eq_left (Real.rpow_le_one (norm_nonneg _) hn β.coe_nonneg),
          one_pow, one_mul]
      exact ((CkHolderSpace.compLinearL (k := k) (α := β) (F := E)
        (-ContinuousLinearMap.id ℝ ℝ)).le_opNorm u.toCkHolderSpace).trans
        (mul_le_of_le_one_left (norm_nonneg _)
          ((CkHolderSpace.norm_compLinearL_le (-ContinuousLinearMap.id ℝ ℝ)).trans hmax))
@[simp, grind =] theorem reflectL_apply (u : PeriodicCkHolderSpace T k β E) (t : ℝ) :
    reflectL u t = u (-t) := reflectCk_apply u t
@[simp] theorem reflectL_reflectL (u : PeriodicCkHolderSpace T k β E) :
    reflectL (reflectL u) = u := by ext t; simp
/-- `reflectL` is a linear isometry: `‖reflectL u‖ = ‖u‖`. -/
@[simp] theorem norm_reflectL (u : PeriodicCkHolderSpace T k β E) : ‖reflectL u‖ = ‖u‖ := by
  have hle (v : PeriodicCkHolderSpace T k β E) : ‖reflectL v‖ ≤ ‖v‖ := (reflectL.le_opNorm v).trans
    (mul_le_of_le_one_left (norm_nonneg v) (LinearMap.mkContinuous_norm_le _ zero_le_one _))
  exact le_antisymm (hle u) (by simpa only [reflectL_reflectL] using hle (reflectL u))

private theorem holderWith_sub_const {F : Type*} [NormedAddCommGroup F] {C β : ℝ≥0} {g : ℝ → F}
    (hg : HolderWith C β g) (θ : ℝ) : HolderWith C β (fun t ↦ g (t - θ)) := fun x y ↦ by
  simpa only [edist_dist, Real.dist_eq, sub_sub_sub_cancel_right] using hg (x - θ) (y - θ)
private def phaseShiftCk (θ : ℝ) (u : PeriodicCkHolderSpace T k β E) :
    PeriodicCkHolderSpace T k β E :=
  ofContDiff (fun t ↦ u (t - θ)) (u.contDiff.comp (contDiff_id.sub contDiff_const))
    (fun i hi ↦ ⟨‖u‖, fun t ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_comp_sub_const]
      exact u.norm_iteratedDeriv_apply_le hi (t - θ)⟩)
    ((memHolder_iteratedFDeriv_iff_iteratedDeriv k _).mpr <| by
      rw [iteratedDeriv_comp_sub_const]
      exact ⟨_, holderWith_sub_const u.memHolder_iteratedDeriv.holderWith θ⟩)
    fun t ↦ by dsimp only; rw [add_sub_right_comm, u.apply_add_period]
private theorem phaseShiftCk_apply (θ : ℝ) (u : PeriodicCkHolderSpace T k β E) (t : ℝ) :
    phaseShiftCk θ u t = u (t - θ) := ofContDiff_apply ..
/-- Phase shift operator `(phaseShiftL θ u)(t) = u (t - θ)` on `PeriodicCkHolderSpace T k β E`. -/
def phaseShiftL (θ : ℝ) : PeriodicCkHolderSpace T k β E →L[ℝ] PeriodicCkHolderSpace T k β E :=
  LinearMap.mkContinuous
    { toFun := phaseShiftCk θ, map_add' := fun _ _ ↦ ext fun _ ↦ by simp [phaseShiftCk_apply],
      map_smul' := fun _ _ ↦ ext fun _ ↦ by simp [phaseShiftCk_apply] }
    1 fun u ↦ by
      rw [one_mul, norm_def, norm_def u]
      have hfun : (phaseShiftCk θ u : ℝ → E) = fun t ↦ u (t - θ) := funext (phaseShiftCk_apply θ u)
      have hfield (i : Fin (k + 1)) :
          ‖(phaseShiftCk θ u).iteratedDerivBCF i‖ ≤ ‖u.iteratedDerivBCF i‖ :=
        (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun t ↦ by
          rw [iteratedDerivBCF_apply, hfun, iteratedDeriv_comp_sub_const]; dsimp only
          rw [← iteratedDerivBCF_apply u i (t - θ)]
          exact (u.iteratedDerivBCF i).norm_coe_le_norm _
      have hsem : (nnHolderNorm β (iteratedDeriv k (phaseShiftCk θ u : ℝ → E)) : ℝ) ≤
          nnHolderNorm β (iteratedDeriv k (u : ℝ → E)) := by
        rw [hfun, iteratedDeriv_comp_sub_const]
        exact_mod_cast (holderWith_sub_const u.memHolder_iteratedDeriv.holderWith θ).nnholderNorm_le
      exact add_le_add (Finset.sum_le_sum fun i _ ↦ hfield i) hsem
@[simp, grind =] theorem phaseShiftL_apply (θ : ℝ) (u : PeriodicCkHolderSpace T k β E)
    (t : ℝ) : phaseShiftL θ u t = u (t - θ) := phaseShiftCk_apply θ u t
@[simp] theorem phaseShiftL_phaseShiftL (θ₁ θ₂ : ℝ) (u : PeriodicCkHolderSpace T k β E) :
    phaseShiftL θ₁ (phaseShiftL θ₂ u) = phaseShiftL (θ₁ + θ₂) u := by ext t; simp [sub_sub]
@[simp] theorem phaseShiftL_zero : phaseShiftL (T := T) (k := k) (β := β) (E := E) 0 =
    ContinuousLinearMap.id ℝ _ := by ext u t; simp
@[simp] theorem phaseShiftL_period : phaseShiftL (T := T) (k := k) (β := β) (E := E) T =
    ContinuousLinearMap.id ℝ _ := by ext u t; simp
/-- `phaseShiftL θ` is a linear isometry: `‖phaseShiftL θ u‖ = ‖u‖`. -/
@[simp] theorem norm_phaseShiftL (θ : ℝ) (u : PeriodicCkHolderSpace T k β E) :
    ‖phaseShiftL θ u‖ = ‖u‖ := by
  have hle (φ : ℝ) (v : PeriodicCkHolderSpace T k β E) : ‖phaseShiftL φ v‖ ≤ ‖v‖ :=
    (phaseShiftL φ |>.le_opNorm v).trans
      (mul_le_of_le_one_left (norm_nonneg v) (LinearMap.mkContinuous_norm_le _ zero_le_one _))
  refine le_antisymm (hle θ u) ?_
  calc ‖u‖ = ‖phaseShiftL (-θ) (phaseShiftL θ u)‖ := by
        rw [phaseShiftL_phaseShiftL, neg_add_cancel, phaseShiftL_zero]; rfl
    _ ≤ ‖phaseShiftL θ u‖ := hle (-θ) _

private def topIteratedDerivFun (u : PeriodicCkHolderSpace T k β E) : PeriodicHolderSpace T β E :=
  PeriodicHolderSpace.ofBoundedContinuousFunction (u.iteratedDerivBCF (Fin.last k))
    (by rw [show (u.iteratedDerivBCF (Fin.last k) : ℝ → E) = iteratedDeriv k (u : ℝ → E) from
          funext fun t ↦ u.iteratedDerivBCF_apply (Fin.last k) t]; exact u.memHolder_iteratedDeriv)
    (u.periodic_iteratedDerivBCF (Fin.last k))
private theorem norm_topIteratedDerivFun_le (u : PeriodicCkHolderSpace T k β E) :
    ‖topIteratedDerivFun u‖ ≤ ‖u‖ := by
  rw [topIteratedDerivFun, norm_ofBCF_eq, norm_def, show (u.iteratedDerivBCF (Fin.last k) : ℝ → E) =
    iteratedDeriv k (u : ℝ → E) from funext fun t ↦ u.iteratedDerivBCF_apply (Fin.last k) t]
  exact add_le_add (Finset.single_le_sum (fun i _ ↦ norm_nonneg _)
    (Finset.mem_univ (Fin.last k))) le_rfl
/-- Top iterated derivative operator `u ↦ iteratedDeriv k u` into `PeriodicHolderSpace T β E`. -/
def topIteratedDerivL : PeriodicCkHolderSpace T k β E →L[ℝ] PeriodicHolderSpace T β E :=
  LinearMap.mkContinuous
    { toFun := topIteratedDerivFun,
      map_add' := fun _ _ ↦ PeriodicHolderSpace.ext fun _ ↦ by
        simp [topIteratedDerivFun, iteratedDerivBCF_add],
      map_smul' := fun _ _ ↦ PeriodicHolderSpace.ext fun _ ↦ by
        simp [topIteratedDerivFun, iteratedDerivBCF_smul] }
    1 fun u ↦ by rw [one_mul]; exact norm_topIteratedDerivFun_le u
@[simp, grind =] theorem topIteratedDerivL_apply (u : PeriodicCkHolderSpace T k β E) (t : ℝ) :
    topIteratedDerivL u t = iteratedDeriv k (u : ℝ → E) t := by
  change PeriodicHolderSpace.ofBoundedContinuousFunction (u.iteratedDerivBCF (Fin.last k)) _ _ t = _
  simp
/-- Operator norm bound `‖topIteratedDerivL‖ ≤ 1`. -/
theorem norm_topIteratedDerivL_le_one : ‖topIteratedDerivL (T := T) (k := k) (β := β) (E := E)‖ ≤
    1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
/-- Pointwise norm bound `‖topIteratedDerivL u‖ ≤ ‖u‖`. -/
theorem norm_topIteratedDerivL_apply_le (u : PeriodicCkHolderSpace T k β E) :
    ‖topIteratedDerivL u‖ ≤ ‖u‖ := norm_topIteratedDerivFun_le u

private def toHolderFun (u : PeriodicCkHolderSpace T k β E) : PeriodicHolderSpace T β E :=
  PeriodicHolderSpace.ofBoundedContinuousFunction (u.iteratedDerivBCF 0)
    (by rw [show (u.iteratedDerivBCF 0 : ℝ → E) = u from funext fun t ↦ by
          rw [iteratedDerivBCF_apply, Fin.val_zero, iteratedDeriv_zero]]
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simpa only [iteratedDeriv_zero] using u.memHolder_iteratedDeriv
        · simpa only [iteratedDeriv_zero] using (holderWith_iteratedDeriv_of_lt u hk).memHolder)
    (u.periodic_iteratedDerivBCF 0)
private theorem toHolderFun_apply (u : PeriodicCkHolderSpace T k β E) (t : ℝ) :
    toHolderFun u t = u t := by
  rw [toHolderFun, PeriodicHolderSpace.ofBoundedContinuousFunction_apply, iteratedDerivBCF_apply,
    Fin.val_zero, iteratedDeriv_zero]
private theorem norm_toHolderFun_le (u : PeriodicCkHolderSpace T k β E) :
    ‖toHolderFun u‖ ≤ 4 * ‖u‖ := by
  rw [toHolderFun, norm_ofBCF_eq, show (u.iteratedDerivBCF 0 : ℝ → E) = u from funext fun t ↦ by
    rw [iteratedDerivBCF_apply, Fin.val_zero, iteratedDeriv_zero]]
  have h0 : ‖u.iteratedDerivBCF 0‖ ≤ ‖u‖ := u.norm_iteratedDerivBCF_le 0
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hsem : (nnHolderNorm β (u : ℝ → E) : ℝ) ≤ ‖u‖ := by
      simpa only [iteratedDeriv_zero] using u.nnHolderNorm_iteratedDeriv_le
    linarith [norm_nonneg u]
  · have hh : HolderWith (3 * ‖u.toCkHolderSpace‖₊) β (u : ℝ → E) := by
      simpa only [iteratedDeriv_zero] using holderWith_iteratedDeriv_of_lt u hk
    have hsem : (nnHolderNorm β (u : ℝ → E) : ℝ) ≤ 3 * ‖u‖ := by exact_mod_cast hh.nnholderNorm_le
    linarith
/-- Canonical order-zero embedding `PeriodicCkHolderSpace T k β E →L[ℝ] PeriodicHolderSpace T β E`
of operator norm at most `4`. -/
def toHolderL : PeriodicCkHolderSpace T k β E →L[ℝ] PeriodicHolderSpace T β E :=
  LinearMap.mkContinuous
    { toFun := toHolderFun,
      map_add' := fun _ _ ↦ PeriodicHolderSpace.ext fun _ ↦ by simp [toHolderFun_apply],
      map_smul' := fun _ _ ↦ PeriodicHolderSpace.ext fun _ ↦ by simp [toHolderFun_apply] }
    4 norm_toHolderFun_le
@[simp, grind =] theorem toHolderL_apply (u : PeriodicCkHolderSpace T k β E) (t : ℝ) :
    toHolderL u t = u t := toHolderFun_apply u t
/-- Operator norm bound `‖toHolderL‖ ≤ 4`. -/
theorem norm_toHolderL_le : ‖toHolderL (T := T) (k := k) (β := β) (E := E)‖ ≤ 4 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _
/-- Pointwise norm bound `‖toHolderL u‖ ≤ 4 * ‖u‖`. -/
theorem norm_toHolderL_apply_le (u : PeriodicCkHolderSpace T k β E) : ‖toHolderL u‖ ≤ 4 * ‖u‖ :=
  norm_toHolderFun_le u
/-- Injectivity of `toHolderL`. -/
theorem toHolderL_injective : Function.Injective (toHolderL (T := T) (k := k) (β := β) (E := E)) :=
  fun _ _ h ↦ ext fun t ↦ by simpa using DFunLike.congr_fun h t

private def ofOrderLeCk (hkm : k ≤ m) (hβ : β ≤ 1) (u : PeriodicCkHolderSpace T m β E) :
    PeriodicCkHolderSpace T k β E :=
  ofCkHolderSpace (CkHolderSpace.ofOrderLeL hkm hβ u.toCkHolderSpace)
    fun t ↦ by simp [u.apply_add_period t]
private theorem ofOrderLeCk_apply (hkm : k ≤ m) (hβ : β ≤ 1)
    (u : PeriodicCkHolderSpace T m β E) (t : ℝ) : ofOrderLeCk hkm hβ u t = u t := by
  change (CkHolderSpace.ofOrderLeL hkm hβ u.toCkHolderSpace) t = u t; simp
/-- Multi-step order-lowering inclusion for `k ≤ m` and `β ≤ 1`. -/
def ofOrderLeL (hkm : k ≤ m) (hβ : β ≤ 1) :
    PeriodicCkHolderSpace T m β E →L[ℝ] PeriodicCkHolderSpace T k β E :=
  LinearMap.mkContinuous
    { toFun := ofOrderLeCk hkm hβ,
      map_add' := fun _ _ ↦ ext fun _ ↦ by simp [ofOrderLeCk_apply],
      map_smul' := fun _ _ ↦ ext fun _ ↦ by simp [ofOrderLeCk_apply] }
    3 fun u ↦ CkHolderSpace.norm_ofOrderLeL_apply_le hkm hβ u.toCkHolderSpace
@[simp, grind =] theorem ofOrderLeL_apply (hkm : k ≤ m) (hβ : β ≤ 1)
    (u : PeriodicCkHolderSpace T m β E) (t : ℝ) : ofOrderLeL hkm hβ u t = u t :=
  ofOrderLeCk_apply hkm hβ u t
@[simp, grind =] theorem ofOrderLeL_rfl (hβ : β ≤ 1) : ofOrderLeL (T := T) (k := k) (m := k)
    (β := β) (E := E) le_rfl hβ = ContinuousLinearMap.id ℝ _ := by ext u t; simp
@[simp, grind =] theorem ofOrderLeL_comp {n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) (hβ : β ≤ 1) :
    (ofOrderLeL (T := T) (β := β) (E := E) hkm hβ).comp (ofOrderLeL hmn hβ) =
      ofOrderLeL (hkm.trans hmn) hβ := by ext u t; simp
/-- Injectivity of `ofOrderLeL hkm hβ`. -/
theorem ofOrderLeL_injective (hkm : k ≤ m) (hβ : β ≤ 1) :
    Function.Injective (ofOrderLeL (T := T) (E := E) hkm hβ) := fun _ _ h ↦
  ext fun t ↦ by simpa using DFunLike.congr_fun h t
/-- Operator norm bound `‖ofOrderLeL hkm hβ‖ ≤ 3`. -/
theorem norm_ofOrderLeL_le (hkm : k ≤ m) (hβ : β ≤ 1) :
    ‖ofOrderLeL (T := T) (k := k) (m := m) (β := β) (E := E) hkm hβ‖ ≤ 3 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

private def ofExponentLeCk (hγβ : γ ≤ β) (u : PeriodicCkHolderSpace T k β E) :
    PeriodicCkHolderSpace T k γ E :=
  ofCkHolderSpace (CkHolderSpace.ofExponentLeL hγβ u.toCkHolderSpace)
    fun t ↦ by simp [u.apply_add_period t]
private theorem ofExponentLeCk_apply (hγβ : γ ≤ β)
    (u : PeriodicCkHolderSpace T k β E) (t : ℝ) : ofExponentLeCk hγβ u t = u t := by
  change (CkHolderSpace.ofExponentLeL hγβ u.toCkHolderSpace) t = u t; simp
/-- Exponent-lowering inclusion for `γ ≤ β`. -/
def ofExponentLeL (hγβ : γ ≤ β) :
    PeriodicCkHolderSpace T k β E →L[ℝ] PeriodicCkHolderSpace T k γ E :=
  LinearMap.mkContinuous
    { toFun := ofExponentLeCk hγβ,
      map_add' := fun _ _ ↦ ext fun _ ↦ by simp [ofExponentLeCk_apply],
      map_smul' := fun _ _ ↦ ext fun _ ↦ by simp [ofExponentLeCk_apply] }
    3 fun u ↦ CkHolderSpace.norm_ofExponentLeL_apply_le hγβ u.toCkHolderSpace
@[simp, grind =] theorem ofExponentLeL_apply (hγβ : γ ≤ β)
    (u : PeriodicCkHolderSpace T k β E) (t : ℝ) : ofExponentLeL hγβ u t = u t :=
  ofExponentLeCk_apply hγβ u t
@[simp, grind =] theorem ofExponentLeL_rfl : ofExponentLeL (T := T) (k := k) (β := β) (E := E)
    le_rfl = ContinuousLinearMap.id ℝ _ := by ext u t; simp
@[simp, grind =] theorem ofExponentLeL_comp {δ : ℝ≥0} (hδγ : δ ≤ γ) (hγβ : γ ≤ β) :
    (ofExponentLeL (T := T) (k := k) (E := E) hδγ).comp (ofExponentLeL hγβ) =
      ofExponentLeL (hδγ.trans hγβ) := by ext u t; simp
/-- Injectivity of `ofExponentLeL hγβ`. -/
theorem ofExponentLeL_injective (hγβ : γ ≤ β) :
    Function.Injective (ofExponentLeL (T := T) (k := k) (E := E) hγβ) := fun _ _ h ↦
  ext fun t ↦ by simpa using DFunLike.congr_fun h t
/-- Operator norm bound `‖ofExponentLeL hγβ‖ ≤ 3`. -/
theorem norm_ofExponentLeL_le (hγβ : γ ≤ β) :
    ‖ofExponentLeL (T := T) (k := k) (β := β) (γ := γ) (E := E) hγβ‖ ≤ 3 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

private def derivCk (hβ : β ≤ 1) (u : PeriodicCkHolderSpace T (k + 1) β E) :
    PeriodicCkHolderSpace T k β E :=
  ofContDiff (deriv (u : ℝ → E)) (by
      rw [← iteratedDeriv_one, iteratedDeriv_eq_equiv_comp]
      exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 1) E).symm.contDiff.comp
        (u.contDiff.iteratedFDeriv_right (by norm_cast)))
    (fun i hi ↦ ⟨‖u‖, fun t ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← iteratedDeriv_succ']
      exact u.norm_iteratedDeriv_apply_le (Nat.add_le_add_right hi 1) t⟩)
    ((memHolder_iteratedFDeriv_iff_iteratedDeriv k _).mpr <| by
      rw [← iteratedDeriv_succ']
      exact (memHolder_iteratedFDeriv_iff_iteratedDeriv (k + 1) _).mp
        (u.toCkHolderSpace.holderWith_iteratedFDeriv_of_le hβ le_rfl).memHolder) u.periodic.deriv
private theorem derivCk_apply (hβ : β ≤ 1) (u : PeriodicCkHolderSpace T (k + 1) β E) (t : ℝ) :
    derivCk hβ u t = deriv u t := ofContDiff_apply ..
private theorem norm_derivCk_le (hβ : β ≤ 1) (u : PeriodicCkHolderSpace T (k + 1) β E) :
    ‖derivCk hβ u‖ ≤ ‖u‖ := by
  rw [norm_def, norm_def u]
  have hfun : (derivCk hβ u : ℝ → E) = deriv (u : ℝ → E) := funext (derivCk_apply hβ u)
  have hfield (i : Fin (k + 1)) : ‖(derivCk hβ u).iteratedDerivBCF i‖ =
      ‖u.iteratedDerivBCF i.succ‖ := by
    congr 1; ext t; rw [iteratedDerivBCF_apply, hfun, ← iteratedDeriv_succ',
      iteratedDerivBCF_apply]; rfl
  have hsem : nnHolderNorm β (iteratedDeriv k (derivCk hβ u : ℝ → E)) =
      nnHolderNorm β (iteratedDeriv (k + 1) (u : ℝ → E)) := by rw [hfun, ← iteratedDeriv_succ']
  simp_rw [hfield, hsem]; nth_rw 2 [Fin.sum_univ_succ]
  linarith [norm_nonneg (u.iteratedDerivBCF 0)]
/-- Differentiation operator `PeriodicCkHolderSpace T (k + 1) β E →L[ℝ] ...` (`β ≤ 1`). -/
def derivL (hβ : β ≤ 1) :
    PeriodicCkHolderSpace T (k + 1) β E →L[ℝ] PeriodicCkHolderSpace T k β E :=
  LinearMap.mkContinuous
    { toFun := derivCk hβ,
      map_add' := fun u v ↦ ext fun t ↦ by
        simp only [derivCk_apply, add_apply]
        rw [show (⇑(u + v) : ℝ → E) = ⇑u + ⇑v from funext (add_apply u v),
          deriv_add (u.contDiff.differentiable (by norm_cast) t)
            (v.contDiff.differentiable (by norm_cast) t)],
      map_smul' := fun c u ↦ ext fun t ↦ by
        simp only [derivCk_apply, smul_apply, RingHom.id_apply]
        rw [show (⇑(c • u) : ℝ → E) = c • ⇑u from funext (smul_apply u c),
          deriv_const_smul c (u.contDiff.differentiable (by norm_cast) t)] }
    1 fun u ↦ by rw [one_mul]; exact norm_derivCk_le hβ u
@[simp, grind =] theorem derivL_apply (hβ : β ≤ 1) (u : PeriodicCkHolderSpace T (k + 1) β E)
    (t : ℝ) : derivL hβ u t = deriv u t := derivCk_apply hβ u t
/-- Operator norm bound `‖derivL hβ‖ ≤ 1`. -/
theorem norm_derivL_le_one (hβ : β ≤ 1) :
    ‖derivL (T := T) (k := k) (β := β) (E := E) hβ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private def meanFun (T : ℝ) (u : PeriodicCkHolderSpace T k β E) : E :=
  T⁻¹ • ∫ s in (0 : ℝ)..T, u s
/-- Period-mean functional `u ↦ T⁻¹ • ∫ s in 0..T, u s` (`0 < T`). -/
def meanL (hT : 0 < T) : PeriodicCkHolderSpace T k β E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := meanFun T,
      map_add' := fun u v ↦ by
        simp_rw [meanFun, add_apply]
        rw [intervalIntegral.integral_add (u.continuous.intervalIntegrable _ _)
          (v.continuous.intervalIntegrable _ _), smul_add],
      map_smul' := fun c u ↦ by
        simp_rw [meanFun, smul_apply]
        rw [intervalIntegral.integral_smul, RingHom.id_apply, smul_comm] }
    1 fun u ↦ by
      rw [one_mul]; change ‖T⁻¹ • ∫ s in (0 : ℝ)..T, u s‖ ≤ ‖u‖
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
        (f := (u : ℝ → E)) (C := ‖u‖) fun s _ ↦ u.norm_apply_le s
      rw [sub_zero, abs_of_pos hT] at hint
      exact (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hT.le)).trans_eq
        (by field_simp [hT.ne'])
/-- Definitional unfolding `meanL hT u = T⁻¹ • ∫ s in 0..T, u s`. -/
theorem meanL_def (hT : 0 < T) (u : PeriodicCkHolderSpace T k β E) :
    meanL hT u = T⁻¹ • ∫ s in (0 : ℝ)..T, u s := by rfl
/-- Operator norm bound `‖meanL hT‖ ≤ 1`. -/
theorem norm_meanL_le_one (hT : 0 < T) : ‖meanL (T := T) (k := k) (β := β) (E := E) hT‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _
@[simp] theorem meanL_const [CompleteSpace E] (hT : 0 < T) (a : E) :
    meanL hT (const (T := T) (k := k) (β := β) a) = a := by
  rw [meanL_def]; simp_rw [const_apply]
  rw [intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ hT.ne', one_smul]
@[simp] theorem meanL_phaseShiftL (hT : 0 < T) (θ : ℝ) (u : PeriodicCkHolderSpace T k β E) :
    meanL hT (phaseShiftL θ u) = meanL hT u := by
  rw [meanL_def, meanL_def]; congr 1
  have hsub := intervalIntegral.integral_comp_sub_right (u : ℝ → E) θ (a := 0) (b := T)
  rw [zero_sub, sub_eq_add_neg, add_comm T] at hsub
  simpa only [phaseShiftL_apply] using hsub.trans (by
    simpa only [zero_add] using u.periodic.intervalIntegral_add_eq (-θ) 0)
@[simp] theorem meanL_reflectL (hT : 0 < T) (u : PeriodicCkHolderSpace T k β E) :
    meanL hT (reflectL u) = meanL hT u := by
  rw [meanL_def, meanL_def]; congr 1
  have hneg := intervalIntegral.integral_comp_neg (u : ℝ → E) (a := 0) (b := T)
  have hper := u.periodic.intervalIntegral_add_eq (-T) 0
  rw [neg_zero] at hneg; rw [neg_add_cancel, zero_add] at hper
  simpa only [reflectL_apply] using hneg.trans hper

/-- Scalar period-mean functional `u ↦ T⁻¹ * ∫ s in 0..T, u s` (`0 < T`). -/
def realMeanL (hT : 0 < T) : PeriodicCkHolderSpace T k β ℝ →L[ℝ] ℝ := meanL hT
/-- Definitional unfolding `realMeanL hT u = T⁻¹ * ∫ s in 0..T, u s`. -/
theorem realMeanL_def (hT : 0 < T) (u : PeriodicCkHolderSpace T k β ℝ) :
    realMeanL hT u = T⁻¹ * ∫ s in (0 : ℝ)..T, u s := by rfl
/-- Operator norm bound `‖realMeanL hT‖ ≤ 1`. -/
theorem norm_realMeanL_le_one (hT : 0 < T) : ‖realMeanL (T := T) (k := k) (β := β) hT‖ ≤ 1 :=
  norm_meanL_le_one hT
@[simp] theorem realMeanL_const (hT : 0 < T) (c : ℝ) :
    realMeanL hT (const (T := T) (k := k) (β := β) c) = c := meanL_const hT c
@[simp] theorem realMeanL_phaseShiftL (hT : 0 < T) (θ : ℝ) (u : PeriodicCkHolderSpace T k β ℝ) :
    realMeanL hT (phaseShiftL θ u) = realMeanL hT u := meanL_phaseShiftL hT θ u
@[simp] theorem realMeanL_reflectL (hT : 0 < T) (u : PeriodicCkHolderSpace T k β ℝ) :
    realMeanL hT (reflectL u) = realMeanL hT u := meanL_reflectL hT u
end Basic
end PeriodicCkHolderSpace

/-! ### 4. Canonical Equivalences at Orders `k = 0, 1, 2` -/

section OrderEquiv
variable {T : ℝ} {β : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_bcf_le_of_eq {f : ℝ →ᵇ E} {h : PeriodicHolderSpace T β E}
    (hf : ∀ t, f t = h t) : ‖f‖ ≤ ‖h‖ := by
  rw [PeriodicHolderSpace.norm_def]
  exact ((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun t ↦ by
    rw [hf t, ← PeriodicHolderSpace.toBoundedContinuousFunction_apply]
    exact h.toBoundedContinuousFunction.norm_coe_le_norm t).trans
    (le_add_of_nonneg_right (NNReal.coe_nonneg _))

private def ck0InvFun (v : PeriodicHolderSpace T β E) : PeriodicCkHolderSpace T 0 β E :=
  PeriodicCkHolderSpace.ofCkHolderSpace (CkHolderSpace.equivHolderSpaceLIE.symm v.toHolderSpace)
    fun t ↦ by simp [v.apply_add_period t]
private theorem ck0InvFun_apply (v : PeriodicHolderSpace T β E) (t : ℝ) :
    ck0InvFun v t = v t := by
  change (CkHolderSpace.equivHolderSpaceLIE.symm v.toHolderSpace) t = v t; simp
private def ck0InvL : PeriodicHolderSpace T β E →L[ℝ] PeriodicCkHolderSpace T 0 β E :=
  LinearMap.mkContinuous
    { toFun := ck0InvFun,
      map_add' := fun _ _ ↦ PeriodicCkHolderSpace.ext fun _ ↦ by simp [ck0InvFun_apply],
      map_smul' := fun _ _ ↦ PeriodicCkHolderSpace.ext fun _ ↦ by simp [ck0InvFun_apply] }
    1 fun v ↦ by
      rw [one_mul]; change ‖CkHolderSpace.equivHolderSpaceLIE.symm v.toHolderSpace‖ ≤ ‖v‖
      rw [CkHolderSpace.norm_equivHolderSpaceLIE_symm]; rfl
private theorem ck0InvL_apply (v : PeriodicHolderSpace T β E) (t : ℝ) : ck0InvL v t = v t :=
  ck0InvFun_apply v t
/-- Canonical continuous `ℝ`-linear equivalence
`PeriodicCkHolderSpace T 0 β E ≃L[ℝ] PeriodicHolderSpace T β E`. -/
def periodicCk0EquivHolder : PeriodicCkHolderSpace T 0 β E ≃L[ℝ] PeriodicHolderSpace T β E :=
  ContinuousLinearEquiv.equivOfInverse
    (PeriodicCkHolderSpace.toHolderL (T := T) (k := 0) (β := β) (E := E)) ck0InvL
    (fun _ ↦ PeriodicCkHolderSpace.ext fun _ ↦ by simp [ck0InvL_apply])
    fun _ ↦ PeriodicHolderSpace.ext fun _ ↦ by simp [ck0InvL_apply]
@[simp, grind =] theorem periodicCk0EquivHolder_apply (u : PeriodicCkHolderSpace T 0 β E)
    (t : ℝ) : periodicCk0EquivHolder u t = u t := by
  change PeriodicCkHolderSpace.toHolderL u t = u t; exact PeriodicCkHolderSpace.toHolderL_apply u t
@[simp, grind =] theorem periodicCk0EquivHolder_symm_apply (v : PeriodicHolderSpace T β E)
    (t : ℝ) : periodicCk0EquivHolder.symm v t = v t := ck0InvL_apply v t
/-- `periodicCk0EquivHolder` is a linear isometry: `‖periodicCk0EquivHolder u‖ = ‖u‖`. -/
theorem norm_periodicCk0EquivHolder (u : PeriodicCkHolderSpace T 0 β E) :
    ‖periodicCk0EquivHolder u‖ = ‖u‖ := by
  rw [PeriodicHolderSpace.norm_def, PeriodicCkHolderSpace.norm_def, Fin.sum_univ_one]
  have hfun : (periodicCk0EquivHolder u : ℝ → E) = u := funext (periodicCk0EquivHolder_apply u)
  have hbcf : (periodicCk0EquivHolder u).toBoundedContinuousFunction = u.iteratedDerivBCF 0 := by
    ext t; simp
  rw [hbcf, hfun, iteratedDeriv_zero]

private theorem contDiff_of_periodicC1 (v : PeriodicC1HolderSpace T β E) :
    ContDiff ℝ 1 (v : ℝ → E) :=
  contDiff_one_iff_deriv.mpr ⟨fun t ↦ (v.hasDerivAt t).differentiableAt,
    by simpa only [show deriv (v : ℝ → E) = v.derivHolder from funext v.deriv_eq] using
      v.derivHolder.continuous⟩
private def ofC1Holder (v : PeriodicC1HolderSpace T β E) : PeriodicCkHolderSpace T 1 β E :=
  PeriodicCkHolderSpace.ofContDiff (v : ℝ → E) (contDiff_of_periodicC1 v)
    (fun i hi ↦ match i with
      | 0 => ⟨‖v.toHolder‖, fun t ↦ by
          rw [norm_iteratedFDeriv_zero]; exact v.toHolder.norm_apply_le t⟩
      | 1 => ⟨‖v.derivHolder‖, fun t ↦ by
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one, v.deriv_eq]
          exact v.derivHolder.norm_apply_le t⟩
      | n + 2 => absurd hi (by omega))
    ((memHolder_iteratedFDeriv_iff_iteratedDeriv 1 (v : ℝ → E)).mpr <| by
      rw [iteratedDeriv_one]; simpa only [show deriv (v : ℝ → E) = v.derivHolder from
        funext v.deriv_eq] using v.derivHolder.memHolder) v.periodic
private theorem ofC1Holder_apply (v : PeriodicC1HolderSpace T β E) (t : ℝ) :
    ofC1Holder v t = v t := PeriodicCkHolderSpace.ofContDiff_apply ..
private theorem norm_ofC1Holder_le (v : PeriodicC1HolderSpace T β E) : ‖ofC1Holder v‖ ≤ ‖v‖ := by
  rw [PeriodicCkHolderSpace.norm_def, Fin.sum_univ_two, PeriodicC1HolderSpace.norm_def]
  have hfun : (ofC1Holder v : ℝ → E) = v := funext (ofC1Holder_apply v)
  have h0 : ‖(ofC1Holder v).iteratedDerivBCF 0‖ ≤ ‖v.toHolder‖ := norm_bcf_le_of_eq fun t ↦ by
    rw [PeriodicCkHolderSpace.iteratedDerivBCF_apply, Fin.val_zero, iteratedDeriv_zero, hfun]; rfl
  have h1 : ‖(ofC1Holder v).iteratedDerivBCF 1‖ +
      (nnHolderNorm β (iteratedDeriv 1 (ofC1Holder v : ℝ → E)) : ℝ) ≤ ‖v.derivHolder‖ :=
    norm_bcf_and_sem_le (fun _ ↦ by simp [hfun, iteratedDeriv_one, v.deriv_eq])
      fun _ ↦ by simp [hfun, iteratedDeriv_one, v.deriv_eq]
  linarith
private def ck1ToL : PeriodicCkHolderSpace T 1 β E →L[ℝ] PeriodicC1HolderSpace T β E :=
  let f (u : PeriodicCkHolderSpace T 1 β E) : PeriodicC1HolderSpace T β E :=
    ⟨PeriodicCkHolderSpace.toHolderL u, PeriodicCkHolderSpace.topIteratedDerivL u, fun t ↦ by
      rw [show (PeriodicCkHolderSpace.toHolderL u : ℝ → E) = u from funext fun s ↦ by simp,
        show PeriodicCkHolderSpace.topIteratedDerivL u t = deriv (u : ℝ → E) t by
          simp [iteratedDeriv_one]]
      exact (u.contDiff.differentiable one_ne_zero t).hasDerivAt⟩
  have hfa (x : PeriodicCkHolderSpace T 1 β E) (t : ℝ) : f x t = x t :=
    PeriodicCkHolderSpace.toHolderL_apply x t
  LinearMap.mkContinuous
    { toFun := f,
      map_add' := fun _ _ ↦ PeriodicC1HolderSpace.ext fun _ ↦ by simp [hfa],
      map_smul' := fun _ _ ↦ PeriodicC1HolderSpace.ext fun _ ↦ by simp [hfa] }
    5 fun u ↦ by
      change ‖PeriodicCkHolderSpace.toHolderL u‖ + ‖PeriodicCkHolderSpace.topIteratedDerivL u‖ ≤
        5 * ‖u‖
      linarith [PeriodicCkHolderSpace.norm_toHolderL_apply_le u,
        PeriodicCkHolderSpace.norm_topIteratedDerivL_apply_le u]
private def ck1InvL : PeriodicC1HolderSpace T β E →L[ℝ] PeriodicCkHolderSpace T 1 β E :=
  LinearMap.mkContinuous
    { toFun := ofC1Holder,
      map_add' := fun _ _ ↦ PeriodicCkHolderSpace.ext fun _ ↦ by simp [ofC1Holder_apply],
      map_smul' := fun _ _ ↦ PeriodicCkHolderSpace.ext fun _ ↦ by simp [ofC1Holder_apply] }
    1 fun v ↦ by rw [one_mul]; exact norm_ofC1Holder_le v
private theorem ck1ToL_apply (u : PeriodicCkHolderSpace T 1 β E) (t : ℝ) : ck1ToL u t = u t := by
  change PeriodicCkHolderSpace.toHolderL u t = u t; simp
private theorem ck1InvL_apply (v : PeriodicC1HolderSpace T β E) (t : ℝ) : ck1InvL v t = v t :=
  ofC1Holder_apply v t
/-- Canonical continuous `ℝ`-linear equivalence
`PeriodicCkHolderSpace T 1 β E ≃L[ℝ] PeriodicC1HolderSpace T β E`. -/
def periodicCk1EquivC1 : PeriodicCkHolderSpace T 1 β E ≃L[ℝ] PeriodicC1HolderSpace T β E :=
  ContinuousLinearEquiv.equivOfInverse ck1ToL ck1InvL
    (fun u ↦ PeriodicCkHolderSpace.ext fun t ↦ by rw [ck1InvL_apply, ck1ToL_apply])
    (fun v ↦ PeriodicC1HolderSpace.ext fun t ↦ by rw [ck1ToL_apply, ck1InvL_apply])
@[simp, grind =] theorem periodicCk1EquivC1_apply (u : PeriodicCkHolderSpace T 1 β E)
    (t : ℝ) : periodicCk1EquivC1 u t = u t := ck1ToL_apply u t
@[simp, grind =] theorem periodicCk1EquivC1_symm_apply
    (v : PeriodicC1HolderSpace T β E) (t : ℝ) : periodicCk1EquivC1.symm v t = v t :=
  ck1InvL_apply v t

private def toC2DerivHolder (u : PeriodicCkHolderSpace T 2 β E) : PeriodicHolderSpace T β E :=
  PeriodicHolderSpace.ofBoundedContinuousFunction (u.iteratedDerivBCF 1)
    (by rw [show (u.iteratedDerivBCF 1 : ℝ → E) = iteratedDeriv 1 (u : ℝ → E) from
          funext fun t ↦ by simp]
        exact (PeriodicCkHolderSpace.holderWith_iteratedDeriv_of_lt u
          (by norm_num : 1 < 2)).memHolder)
    (u.periodic_iteratedDerivBCF 1)
private theorem toC2DerivHolder_apply (u : PeriodicCkHolderSpace T 2 β E) (t : ℝ) :
    toC2DerivHolder u t = deriv (u : ℝ → E) t := by
  rw [toC2DerivHolder, PeriodicHolderSpace.ofBoundedContinuousFunction_apply,
    PeriodicCkHolderSpace.iteratedDerivBCF_apply, Fin.val_one, iteratedDeriv_one]
private def ofC2Holder (v : PeriodicC2HolderSpace T β E) : PeriodicCkHolderSpace T 2 β E :=
  PeriodicCkHolderSpace.ofContDiff (v : ℝ → E) (by
      rw [← one_add_one_eq_two, contDiff_nat_succ_iff_contDiff_one_iteratedDeriv]
      refine ⟨contDiff_of_periodicC1 v.toC1, ?_⟩
      rw [iteratedDeriv_one, show deriv (v : ℝ → E) = v.derivC1 from
        funext fun t ↦ (v.deriv_eq t).trans (v.derivC1_apply t).symm]
      exact contDiff_of_periodicC1 v.derivC1)
    (fun i hi ↦ match i with
      | 0 => ⟨‖v.toHolder‖, fun t ↦ by
          rw [norm_iteratedFDeriv_zero, ← PeriodicC2HolderSpace.toHolder_apply v t]
          exact v.toHolder.norm_apply_le t⟩
      | 1 => ⟨‖v.derivHolder‖, fun t ↦ by
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one, v.deriv_eq]
          exact v.derivHolder.norm_apply_le t⟩
      | 2 => ⟨‖v.secondDerivHolder‖, fun t ↦ by
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ, iteratedDeriv_one,
            show deriv (v : ℝ → E) = v.derivHolder from funext v.deriv_eq, v.deriv_deriv_eq]
          exact v.secondDerivHolder.norm_apply_le t⟩
      | n + 3 => absurd hi (by omega))
    ((memHolder_iteratedFDeriv_iff_iteratedDeriv 2 (v : ℝ → E)).mpr <| by
      rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (v : ℝ → E) = v.derivHolder from
        funext v.deriv_eq]
      simpa only [show deriv (v.derivHolder : ℝ → E) = v.secondDerivHolder from
        funext v.deriv_deriv_eq] using v.secondDerivHolder.memHolder) v.periodic
private theorem ofC2Holder_apply (v : PeriodicC2HolderSpace T β E) (t : ℝ) :
    ofC2Holder v t = v t := PeriodicCkHolderSpace.ofContDiff_apply ..
private theorem norm_ofC2Holder_le (v : PeriodicC2HolderSpace T β E) : ‖ofC2Holder v‖ ≤ ‖v‖ := by
  rw [PeriodicCkHolderSpace.norm_def, Fin.sum_univ_three, PeriodicC2HolderSpace.norm_def]
  have hfun : (ofC2Holder v : ℝ → E) = v := funext (ofC2Holder_apply v)
  have hdrv : deriv (v : ℝ → E) = v.derivHolder := funext v.deriv_eq
  have h0 : ‖(ofC2Holder v).iteratedDerivBCF 0‖ ≤ ‖v.toHolder‖ := norm_bcf_le_of_eq fun t ↦ by
    rw [PeriodicCkHolderSpace.iteratedDerivBCF_apply, Fin.val_zero, iteratedDeriv_zero, hfun,
      ← PeriodicC2HolderSpace.toHolder_apply v t]
  have h1 : ‖(ofC2Holder v).iteratedDerivBCF 1‖ ≤ ‖v.derivHolder‖ := norm_bcf_le_of_eq fun t ↦ by
    rw [PeriodicCkHolderSpace.iteratedDerivBCF_apply, Fin.val_one, iteratedDeriv_one, hfun,
      v.deriv_eq]
  have h2 : ‖(ofC2Holder v).iteratedDerivBCF 2‖ +
      (nnHolderNorm β (iteratedDeriv 2 (ofC2Holder v : ℝ → E)) : ℝ) ≤ ‖v.secondDerivHolder‖ :=
    norm_bcf_and_sem_le (fun _ ↦ by simp [hfun, iteratedDeriv_succ, hdrv, v.deriv_deriv_eq])
      fun _ ↦ by simp [hfun, iteratedDeriv_succ, hdrv, v.deriv_deriv_eq]
  linarith
private def ck2ToL : PeriodicCkHolderSpace T 2 β E →L[ℝ] PeriodicC2HolderSpace T β E :=
  let toC2 (u : PeriodicCkHolderSpace T 2 β E) : PeriodicC2HolderSpace T β E :=
    ⟨⟨PeriodicCkHolderSpace.toHolderL u, toC2DerivHolder u, fun t ↦ by
        rw [show (PeriodicCkHolderSpace.toHolderL u : ℝ → E) = u from funext fun s ↦ by simp,
          toC2DerivHolder_apply]
        exact (u.contDiff.differentiable (by norm_num) t).hasDerivAt⟩,
      ⟨toC2DerivHolder u, PeriodicCkHolderSpace.topIteratedDerivL u, fun t ↦ by
        rw [show (toC2DerivHolder u : ℝ → E) = deriv (u : ℝ → E) from
            funext (toC2DerivHolder_apply u),
          show PeriodicCkHolderSpace.topIteratedDerivL u t = iteratedDeriv 2 (u : ℝ → E) t by simp,
          iteratedDeriv_succ, iteratedDeriv_one]
        have hd1 := u.contDiff.differentiable_iteratedDeriv 1 (by norm_num)
        rw [iteratedDeriv_one] at hd1; exact (hd1 t).hasDerivAt⟩, rfl⟩
  have hca (x : PeriodicCkHolderSpace T 2 β E) (t : ℝ) : toC2 x t = x t :=
    PeriodicCkHolderSpace.toHolderL_apply x t
  LinearMap.mkContinuous
    { toFun := toC2,
      map_add' := fun _ _ ↦ PeriodicC2HolderSpace.ext fun _ ↦ by simp [hca],
      map_smul' := fun _ _ ↦ PeriodicC2HolderSpace.ext fun _ ↦ by simp [hca] }
    9 fun u ↦ by
      change ‖toC2 u‖ ≤ 9 * ‖u‖; rw [PeriodicC2HolderSpace.norm_def]
      have heq0 : (toC2 u).toHolder = PeriodicCkHolderSpace.toHolderL u :=
        PeriodicHolderSpace.ext fun _ ↦ by
          rw [PeriodicC2HolderSpace.toHolder_apply, hca, PeriodicCkHolderSpace.toHolderL_apply]
      have heq1 : (toC2 u).derivHolder = toC2DerivHolder u := PeriodicHolderSpace.ext fun _ ↦ by
        rw [← PeriodicC2HolderSpace.deriv_eq, show (toC2 u : ℝ → E) = u from funext (hca u),
          toC2DerivHolder_apply]
      have heq2 : (toC2 u).secondDerivHolder = PeriodicCkHolderSpace.topIteratedDerivL u :=
        PeriodicHolderSpace.ext fun t ↦ by
          rw [← PeriodicC2HolderSpace.deriv_deriv_eq, show ((toC2 u).derivHolder : ℝ → E) =
              deriv (u : ℝ → E) from funext fun s ↦ by rw [heq1, toC2DerivHolder_apply],
            show deriv (deriv (u : ℝ → E)) t = iteratedDeriv 2 (u : ℝ → E) t by
              simp [iteratedDeriv_succ], PeriodicCkHolderSpace.topIteratedDerivL_apply]
      have h2 : ‖toC2DerivHolder u‖ ≤ 4 * ‖u‖ := by
        rw [toC2DerivHolder, norm_ofBCF_eq, show (u.iteratedDerivBCF 1 : ℝ → E) =
          iteratedDeriv 1 (u : ℝ → E) from funext fun _ ↦ by simp]
        have hsem : (nnHolderNorm β (iteratedDeriv 1 (u : ℝ → E)) : ℝ) ≤ 3 * ‖u‖ :=
          NNReal.coe_le_coe.mpr (PeriodicCkHolderSpace.holderWith_iteratedDeriv_of_lt u
            (by norm_num : 1 < 2)).nnholderNorm_le
        linarith [u.norm_iteratedDerivBCF_le 1]
      rw [heq0, heq1, heq2]
      linarith [PeriodicCkHolderSpace.norm_toHolderL_apply_le u,
        PeriodicCkHolderSpace.norm_topIteratedDerivL_apply_le u]
private def ck2InvL : PeriodicC2HolderSpace T β E →L[ℝ] PeriodicCkHolderSpace T 2 β E :=
  LinearMap.mkContinuous
    { toFun := ofC2Holder,
      map_add' := fun _ _ ↦ PeriodicCkHolderSpace.ext fun _ ↦ by simp [ofC2Holder_apply],
      map_smul' := fun _ _ ↦ PeriodicCkHolderSpace.ext fun _ ↦ by simp [ofC2Holder_apply] }
    1 fun v ↦ by rw [one_mul]; exact norm_ofC2Holder_le v
private theorem ck2ToL_apply (u : PeriodicCkHolderSpace T 2 β E) (t : ℝ) : ck2ToL u t = u t := by
  change PeriodicCkHolderSpace.toHolderL u t = u t; simp
private theorem ck2InvL_apply (v : PeriodicC2HolderSpace T β E) (t : ℝ) : ck2InvL v t = v t :=
  ofC2Holder_apply v t
/-- Canonical continuous `ℝ`-linear equivalence
`PeriodicCkHolderSpace T 2 β E ≃L[ℝ] PeriodicC2HolderSpace T β E`. -/
def periodicCk2EquivC2 : PeriodicCkHolderSpace T 2 β E ≃L[ℝ] PeriodicC2HolderSpace T β E :=
  ContinuousLinearEquiv.equivOfInverse ck2ToL ck2InvL
    (fun u ↦ PeriodicCkHolderSpace.ext fun t ↦ by rw [ck2InvL_apply, ck2ToL_apply])
    (fun v ↦ PeriodicC2HolderSpace.ext fun t ↦ by rw [ck2ToL_apply, ck2InvL_apply])
@[simp, grind =] theorem periodicCk2EquivC2_apply (u : PeriodicCkHolderSpace T 2 β E)
    (t : ℝ) : periodicCk2EquivC2 u t = u t := ck2ToL_apply u t
@[simp, grind =] theorem periodicCk2EquivC2_symm_apply
    (v : PeriodicC2HolderSpace T β E) (t : ℝ) : periodicCk2EquivC2.symm v t = v t :=
  ck2InvL_apply v t
end OrderEquiv

/-! ### 5. Zero-Anchored Periodic Antiderivative and Smooth Lifting -/

namespace PeriodicCkHolderSpace
section Antideriv
variable {T : ℝ} {k : ℕ} {β : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def zeroMeanPart (hT : 0 < T) (v : PeriodicCkHolderSpace T k β E) :
    PeriodicCkHolderSpace T k β E := v - const (meanL hT v)
private theorem zeroMeanPart_apply (hT : 0 < T) (v : PeriodicCkHolderSpace T k β E) (t : ℝ) :
    zeroMeanPart hT v t = v t - meanL hT v := by simp [zeroMeanPart]
private theorem norm_zeroMeanPart_le (hT : 0 < T) (v : PeriodicCkHolderSpace T k β E) :
    ‖zeroMeanPart hT v‖ ≤ 2 * ‖v‖ := by
  have hm : ‖meanL hT v‖ ≤ ‖v‖ := ((meanL (T := T) (k := k) (β := β) (E := E) hT).le_opNorm
    v).trans (mul_le_of_le_one_left (norm_nonneg v) (norm_meanL_le_one hT))
  have h1 := norm_sub_le v (const (meanL hT v)); rw [norm_const] at h1; exact h1.trans (by linarith)

variable [CompleteSpace E]
private def antiderivFun (hT : 0 < T) (v : PeriodicCkHolderSpace T k β E) (t : ℝ) : E :=
  ∫ s in (0 : ℝ)..t, zeroMeanPart hT v s
private theorem hasDerivAt_antiderivFun (hT : 0 < T) (v : PeriodicCkHolderSpace T k β E)
    (t : ℝ) : HasDerivAt (antiderivFun hT v) (zeroMeanPart hT v t) t :=
  intervalIntegral.integral_hasDerivAt_right ((zeroMeanPart hT v).continuous.intervalIntegrable _ _)
    ((zeroMeanPart hT v).continuous.stronglyMeasurableAtFilter _ _)
    (zeroMeanPart hT v).continuous.continuousAt
private theorem deriv_antiderivFun (hT : 0 < T) (v : PeriodicCkHolderSpace T k β E) :
    deriv (antiderivFun hT v) = zeroMeanPart hT v :=
  funext fun t ↦ (hasDerivAt_antiderivFun hT v t).deriv
private theorem periodic_antiderivFun (hT : 0 < T) (v : PeriodicCkHolderSpace T k β E) :
    Function.Periodic (antiderivFun hT v) T := fun t ↦ by
  have hz : ∫ r in (0 : ℝ)..T, zeroMeanPart hT v r = 0 := by
    simp_rw [zeroMeanPart_apply]
    rw [intervalIntegral.integral_sub (v.continuous.intervalIntegrable _ _)
        ((continuous_const : Continuous fun _ : ℝ ↦ meanL hT v).intervalIntegrable _ _),
      intervalIntegral.integral_const, sub_zero, meanL_def, smul_smul, mul_inv_cancel₀ hT.ne',
      one_smul, sub_self]
  dsimp only [antiderivFun]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      ((zeroMeanPart hT v).continuous.intervalIntegrable 0 t)
      ((zeroMeanPart hT v).continuous.intervalIntegrable t (t + T)),
    (zeroMeanPart hT v).periodic.intervalIntegral_add_eq t 0, zero_add, hz, add_zero]
private theorem norm_antiderivFun_le (hT : 0 < T) (v : PeriodicCkHolderSpace T k β E) (t : ℝ) :
    ‖antiderivFun hT v t‖ ≤ 2 * T * ‖v‖ := by
  set m : ℤ := ⌊t / T⌋; set r : ℝ := t - (m : ℝ) * T
  have hr0 : 0 ≤ r := by linarith [(le_div_iff₀ hT).mp (Int.floor_le (t / T))]
  rw [show antiderivFun hT v t = antiderivFun hT v r from by
    have h := (periodic_antiderivFun hT v).int_mul m r
    rwa [show r + (m : ℝ) * T = t by ring] at h, antiderivFun]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := r)
    (f := fun q ↦ zeroMeanPart hT v q) (C := 2 * ‖v‖)
    fun q _ ↦ ((zeroMeanPart hT v).norm_apply_le q).trans (norm_zeroMeanPart_le hT v)
  rw [sub_zero, abs_of_nonneg hr0] at hint
  exact hint.trans
    (by nlinarith [norm_nonneg v, (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))])

private def antiderivCk (hT : 0 < T) (v : PeriodicCkHolderSpace T k β E) :
    PeriodicCkHolderSpace T (k + 1) β E :=
  ofContDiff (antiderivFun hT v) (by
      have hcd : ContDiff ℝ ((k : ℕ∞) + 1) (antiderivFun hT v) := by
        rw [contDiff_succ_iff_deriv]
        refine ⟨fun t ↦ (hasDerivAt_antiderivFun hT v t).differentiableAt, by simp, ?_⟩
        rw [deriv_antiderivFun]; exact (zeroMeanPart hT v).contDiff
      exact_mod_cast hcd)
    (fun i hi ↦ match i with
      | 0 => ⟨2 * T * ‖v‖, fun t ↦ by
          rw [norm_iteratedFDeriv_zero]; exact norm_antiderivFun_le hT v t⟩
      | j + 1 => ⟨2 * ‖v‖, fun t ↦ by
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ', deriv_antiderivFun]
          exact ((zeroMeanPart hT v).norm_iteratedDeriv_apply_le (by omega) t).trans
            (norm_zeroMeanPart_le hT v)⟩)
    ((memHolder_iteratedFDeriv_iff_iteratedDeriv (k + 1) _).mpr <| by
      rw [iteratedDeriv_succ', deriv_antiderivFun]
      exact (zeroMeanPart hT v).memHolder_iteratedDeriv) (periodic_antiderivFun hT v)
private theorem antiderivCk_apply (hT : 0 < T) (v : PeriodicCkHolderSpace T k β E) (t : ℝ) :
    antiderivCk hT v t = antiderivFun hT v t := ofContDiff_apply ..
private theorem norm_antiderivCk_le (hT : 0 < T) (v : PeriodicCkHolderSpace T k β E) :
    ‖antiderivCk hT v‖ ≤ (2 * T + 2) * ‖v‖ := by
  have hfun : (antiderivCk hT v : ℝ → E) = antiderivFun hT v := funext (antiderivCk_apply hT v)
  have h0 : ‖(antiderivCk hT v).iteratedDerivBCF 0‖ ≤ 2 * T * ‖v‖ :=
    (BoundedContinuousFunction.norm_le (by positivity)).2 fun t ↦ by
      rw [iteratedDerivBCF_apply, Fin.val_zero, iteratedDeriv_zero, hfun]
      exact norm_antiderivFun_le hT v t
  have hsucc (j : Fin (k + 1)) : ‖(antiderivCk hT v).iteratedDerivBCF j.succ‖ =
      ‖(zeroMeanPart hT v).iteratedDerivBCF j‖ := by
    congr 1; ext t; rw [iteratedDerivBCF_apply, hfun, Fin.val_succ, iteratedDeriv_succ',
      deriv_antiderivFun, iteratedDerivBCF_apply]
  have hsem : nnHolderNorm β (iteratedDeriv (k + 1) (antiderivCk hT v : ℝ → E)) =
      nnHolderNorm β (iteratedDeriv k (zeroMeanPart hT v : ℝ → E)) := by
    rw [hfun, iteratedDeriv_succ', deriv_antiderivFun]
  rw [norm_def, Fin.sum_univ_succ]; simp_rw [hsucc, hsem]
  have hzm := norm_zeroMeanPart_le hT v; rw [norm_def] at hzm; linarith
/-- Periodic zero-anchored antiderivative CLM
`PeriodicCkHolderSpace T k β E →L[ℝ] PeriodicCkHolderSpace T (k + 1) β E` for `0 < T`. -/
def antiderivFromZeroL (hT : 0 < T) :
    PeriodicCkHolderSpace T k β E →L[ℝ] PeriodicCkHolderSpace T (k + 1) β E :=
  LinearMap.mkContinuous
    { toFun := antiderivCk hT,
      map_add' := fun u v ↦ ext fun t ↦ by
        rw [antiderivCk_apply, add_apply, antiderivCk_apply, antiderivCk_apply, antiderivFun,
          antiderivFun, antiderivFun]
        simp_rw [show ∀ s, zeroMeanPart hT (u + v) s = zeroMeanPart hT u s + zeroMeanPart hT v s
          from fun s ↦ by simp only [zeroMeanPart_apply, add_apply, map_add]; abel]
        exact intervalIntegral.integral_add ((zeroMeanPart hT u).continuous.intervalIntegrable _ _)
          ((zeroMeanPart hT v).continuous.intervalIntegrable _ _),
      map_smul' := fun c u ↦ ext fun t ↦ by
        rw [antiderivCk_apply, smul_apply, RingHom.id_apply, antiderivCk_apply, antiderivFun,
          antiderivFun]
        simp_rw [show ∀ s, zeroMeanPart hT (c • u) s = c • zeroMeanPart hT u s from fun s ↦ by
          simp only [zeroMeanPart_apply, smul_apply, map_smul, smul_sub]]
        exact intervalIntegral.integral_smul c _ }
    (2 * T + 2) (norm_antiderivCk_le hT)
/-- Pointwise formula `(antiderivFromZeroL hT v) t = ∫ s in 0..t, (v s - T⁻¹ • ∫_0^T v)`. -/
theorem antiderivFromZeroL_apply (hT : 0 < T) (v : PeriodicCkHolderSpace T k β E) (t : ℝ) :
    antiderivFromZeroL hT v t = ∫ s in (0 : ℝ)..t, (v s - T⁻¹ • ∫ r in (0 : ℝ)..T, v r) := by
  change antiderivCk hT v t = ∫ s in (0 : ℝ)..t, (v s - T⁻¹ • ∫ r in (0 : ℝ)..T, v r)
  rw [antiderivCk_apply, antiderivFun]; simp_rw [zeroMeanPart_apply, meanL_def]
@[simp] theorem antiderivFromZeroL_apply_zero (hT : 0 < T) (v : PeriodicCkHolderSpace T k β E) :
    antiderivFromZeroL hT v 0 = 0 := by
  rw [antiderivFromZeroL_apply, intervalIntegral.integral_same]
/-- Derivative statement `HasDerivAt (antiderivFromZeroL hT v) (v t - T⁻¹ • ∫_0^T v) t`. -/
theorem hasDerivAt_antiderivFromZeroL (hT : 0 < T) (v : PeriodicCkHolderSpace T k β E) (t : ℝ) :
    HasDerivAt (antiderivFromZeroL hT v : ℝ → E) (v t - T⁻¹ • ∫ r in (0 : ℝ)..T, v r) t := by
  rw [show (antiderivFromZeroL hT v : ℝ → E) = antiderivFun hT v from
    funext fun s ↦ antiderivCk_apply hT v s]
  simpa only [zeroMeanPart_apply, meanL_def] using hasDerivAt_antiderivFun hT v t
/-- Derivative formula `deriv (antiderivFromZeroL hT v) t = v t - T⁻¹ • ∫ r in 0..T, v r`. -/
theorem deriv_antiderivFromZeroL (hT : 0 < T) (v : PeriodicCkHolderSpace T k β E) (t : ℝ) :
    deriv (antiderivFromZeroL hT v : ℝ → E) t = v t - T⁻¹ • ∫ r in (0 : ℝ)..T, v r :=
  (hasDerivAt_antiderivFromZeroL hT v t).deriv
/-- Operator norm bound `‖antiderivFromZeroL hT‖ ≤ 2 * T + 2`. -/
theorem norm_antiderivFromZeroL_le (hT : 0 < T) : ‖antiderivFromZeroL (T := T) (k := k) (β := β)
    (E := E) hT‖ ≤ 2 * T + 2 := LinearMap.mkContinuous_norm_le _ (by positivity) _
/-- Pointwise reconstruction from any `C_T^{k₂,β}` derivative without restricting `β ≤ 1`. -/
theorem apply_eq_add_antiderivFromZeroL_of_hasDerivAt (hT : 0 < T) {k₁ k₂ : ℕ}
    {f : PeriodicCkHolderSpace T k₁ β E} {g : PeriodicCkHolderSpace T k₂ β E}
    (hfg : ∀ t : ℝ, HasDerivAt (f : ℝ → E) (g t) t) (t : ℝ) :
    f t = f 0 + antiderivFromZeroL hT g t := by
  have hg_int : ∫ r in (0 : ℝ)..T, g r = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hfg r)
      (g.continuous.intervalIntegrable _ _)]
    have hp := f.apply_add_period 0; rw [zero_add] at hp; rw [hp, sub_self]
  have hdiff : ∀ s : ℝ, HasDerivAt (fun r ↦ f r - (f 0 + antiderivFromZeroL hT g r)) 0 s :=
    fun s ↦ by
      have ha := hasDerivAt_antiderivFromZeroL hT g s; rw [hg_int, smul_zero, sub_zero] at ha
      convert (hfg s).sub ((hasDerivAt_const s (f 0)).add ha) using 1; simp
  simpa only [antiderivFromZeroL_apply_zero, add_zero, sub_self, sub_eq_zero] using
    is_const_of_deriv_eq_zero (fun s ↦ (hdiff s).differentiableAt)
      (fun s ↦ (hdiff s).deriv) t 0
/-- Exact reconstruction `u = constL (u 0) + antiderivFromZeroL hT v` from `HasDerivAt`. -/
theorem eq_constL_add_antiderivFromZeroL_of_hasDerivAt (hT : 0 < T)
    {u : PeriodicCkHolderSpace T (k + 1) β E} {v : PeriodicCkHolderSpace T k β E}
    (huv : ∀ t : ℝ, HasDerivAt (u : ℝ → E) (v t) t) :
    u = constL (u 0) + antiderivFromZeroL hT v :=
  ext fun t ↦ by simpa using apply_eq_add_antiderivFromZeroL_of_hasDerivAt hT huv t
/-- Exact reconstruction `u = constL (u 0) + antiderivFromZeroL hT (derivL hβ u)` (`β ≤ 1`). -/
theorem eq_constL_add_antiderivFromZeroL (hT : 0 < T) (hβ : β ≤ 1)
    (u : PeriodicCkHolderSpace T (k + 1) β E) :
    u = constL (u 0) + antiderivFromZeroL hT (derivL hβ u) :=
  eq_constL_add_antiderivFromZeroL_of_hasDerivAt hT fun t ↦ by
    rw [derivL_apply]; exact (u.contDiff.differentiable (by norm_cast) t).hasDerivAt
/-- **Smoothness bootstrapping along differentiation:** `C^n` parameter dependence lifts along
differentiation from `PeriodicCkHolderSpace T k β E` to `PeriodicCkHolderSpace T (k + 1) β E`. -/
theorem exists_contDiffOn_periodicCk_succ_of_deriv (hT : 0 < T) {n : WithTop ℕ∞} {s : Set ℝ}
    {f g : ℝ → PeriodicCkHolderSpace T k β E}
    (hf : ContDiffOn ℝ n f s) (hg : ContDiffOn ℝ n g s)
    (hderiv : ∀ ζ ∈ s, ∀ t : ℝ, HasDerivAt (f ζ : ℝ → E) (g ζ t) t) :
    ∃ F : ℝ → PeriodicCkHolderSpace T (k + 1) β E,
      ContDiffOn ℝ n F s ∧ ∀ ζ ∈ s, ∀ t : ℝ, F ζ t = f ζ t := by
  refine ⟨fun ζ ↦ constL (evalCLM 0 (f ζ)) + antiderivFromZeroL hT (g ζ),
    ((constL.comp (evalCLM 0)).contDiff.comp_contDiffOn hf).add
      ((antiderivFromZeroL hT).contDiff.comp_contDiffOn hg), fun ζ hζ t ↦ ?_⟩
  simp only [add_apply, constL_apply, const_apply, evalCLM_apply]
  exact (apply_eq_add_antiderivFromZeroL_of_hasDerivAt hT (hderiv ζ hζ) t).symm
end Antideriv

/-! ### 6. Continuous Bilinear Pairing and Pointwise Multiplication (`β ≤ 1`) -/

section BilinearAndMul
variable {T : ℝ} {k : ℕ} {β : ℝ≥0} {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
private def compCk₂Fun (B : E →L[ℝ] F →L[ℝ] G) (hβ : β ≤ 1)
    (u : PeriodicCkHolderSpace T k β E) (v : PeriodicCkHolderSpace T k β F) :
    PeriodicCkHolderSpace T k β G :=
  ofCkHolderSpace (B.compCkHolder₂ hβ u.toCkHolderSpace v.toCkHolderSpace) fun t ↦ by
    simp only [ContinuousLinearMap.compCkHolder₂_apply, toCkHolderSpace_apply]
    rw [u.apply_add_period t, v.apply_add_period t]
private theorem compCk₂Fun_apply (B : E →L[ℝ] F →L[ℝ] G) (hβ : β ≤ 1)
    (u : PeriodicCkHolderSpace T k β E) (v : PeriodicCkHolderSpace T k β F) (t : ℝ) :
    compCk₂Fun B hβ u v t = B (u t) (v t) :=
  B.compCkHolder₂_apply hβ u.toCkHolderSpace v.toCkHolderSpace t
/-- Pointwise bilinear pairing on `PeriodicCkHolderSpace` for `β ≤ 1`. -/
def compPeriodicCk₂ (B : E →L[ℝ] F →L[ℝ] G) (hβ : β ≤ 1) : PeriodicCkHolderSpace T k β E →L[ℝ]
    PeriodicCkHolderSpace T k β F →L[ℝ] PeriodicCkHolderSpace T k β G :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (compCk₂Fun B hβ)
    (fun _ _ _ ↦ ext fun _ ↦ by simp [compCk₂Fun_apply])
    (fun _ _ _ ↦ ext fun _ ↦ by simp [compCk₂Fun_apply])
    (fun _ _ _ ↦ ext fun _ ↦ by simp [compCk₂Fun_apply])
    (fun _ _ _ ↦ ext fun _ ↦ by simp [compCk₂Fun_apply])) ((k + 7) * 2 ^ k * ‖B‖) fun u v ↦
      B.norm_compCkHolder₂_apply_le hβ u.toCkHolderSpace v.toCkHolderSpace
@[simp, grind =] theorem compPeriodicCk₂_apply (B : E →L[ℝ] F →L[ℝ] G) (hβ : β ≤ 1)
    (u : PeriodicCkHolderSpace T k β E) (v : PeriodicCkHolderSpace T k β F) (t : ℝ) :
    compPeriodicCk₂ B hβ u v t = B (u t) (v t) := compCk₂Fun_apply B hβ u v t
/-- Operator-style norm bound for `compPeriodicCk₂ B hβ u v`. -/
theorem norm_compPeriodicCk₂_apply_le (B : E →L[ℝ] F →L[ℝ] G) (hβ : β ≤ 1)
    (u : PeriodicCkHolderSpace T k β E) (v : PeriodicCkHolderSpace T k β F) :
    ‖compPeriodicCk₂ B hβ u v‖ ≤ (k + 7) * 2 ^ k * ‖B‖ * ‖u‖ * ‖v‖ :=
  B.norm_compCkHolder₂_apply_le hβ u.toCkHolderSpace v.toCkHolderSpace
/-- Continuous bilinear pointwise multiplication on `PeriodicCkHolderSpace T k β ℝ` (`β ≤ 1`). -/
def mulBL (hβ : β ≤ 1) : PeriodicCkHolderSpace T k β ℝ →L[ℝ]
    PeriodicCkHolderSpace T k β ℝ →L[ℝ] PeriodicCkHolderSpace T k β ℝ :=
  compPeriodicCk₂ (ContinuousLinearMap.mul ℝ ℝ) hβ
@[simp, grind =] theorem mulBL_apply (hβ : β ≤ 1) (u v : PeriodicCkHolderSpace T k β ℝ)
    (t : ℝ) : mulBL hβ u v t = u t * v t :=
  compPeriodicCk₂_apply (ContinuousLinearMap.mul ℝ ℝ) hβ u v t
/-- Norm bound for pointwise multiplication `mulBL hβ u v`. -/
theorem norm_mulBL_apply_le (hβ : β ≤ 1) (u v : PeriodicCkHolderSpace T k β ℝ) :
    ‖mulBL hβ u v‖ ≤ (k + 7) * 2 ^ k * ‖u‖ * ‖v‖ := by
  have hB : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun x ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ by simp [Real.norm_eq_abs]
  refine (norm_compPeriodicCk₂_apply_le _ hβ u v).trans ?_
  calc (k + 7 : ℝ) * 2 ^ k * ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖u‖ * ‖v‖
      ≤ (k + 7 : ℝ) * 2 ^ k * 1 * ‖u‖ * ‖v‖ := by gcongr
    _ = _ := by ring
/-- Pointwise multiplication `mulBL` is commutative. -/
theorem mulBL_comm (hβ : β ≤ 1) (u v : PeriodicCkHolderSpace T k β ℝ) :
    mulBL hβ u v = mulBL hβ v u := ext fun t ↦ by simp [mul_comm]
/-- The squaring map `u ↦ mulBL hβ u u` on `PeriodicCkHolderSpace T k β ℝ` is `C^∞`. -/
theorem contDiff_mulBL_sq (hβ : β ≤ 1) : ContDiff ℝ ⊤
    (fun u : PeriodicCkHolderSpace T k β ℝ ↦ mulBL hβ u u) :=
  (mulBL hβ).isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id)
end BilinearAndMul

/-! ### 7. Non-Vacuity and Sharpness Witnesses -/

section Witnesses
private theorem abs_iteratedDeriv_cos_sin_le (j : ℕ) (s : ℝ) :
    |iteratedDeriv j Real.cos s| ≤ 1 ∧ |iteratedDeriv j Real.sin s| ≤ 1 := by
  induction j generalizing s with
  | zero => exact ⟨Real.abs_cos_le_one s, Real.abs_sin_le_one s⟩
  | succ j ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ',
      show deriv Real.cos = fun q ↦ -Real.sin q from funext fun _ ↦ Real.deriv_cos,
      show deriv Real.sin = Real.cos from Real.deriv_sin, iteratedDeriv_fun_neg, abs_neg]
    exact ⟨(ih s).2, (ih s).1⟩
/-- Cosine test element in `PeriodicCkHolderSpace (2 * π) k β ℝ` (`β ≤ 1`). -/
def cosCk (k : ℕ) {β : ℝ≥0} (hβ : β ≤ 1) : PeriodicCkHolderSpace (2 * Real.pi) k β ℝ :=
  ofContDiff Real.cos Real.contDiff_cos (fun i _ ↦ ⟨1, fun t ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      exact (abs_iteratedDeriv_cos_sin_le i t).1⟩)
    ((memHolder_iteratedFDeriv_iff_iteratedDeriv k _).mpr <| (holderWith_of_lipschitzWith hβ
      zero_le_one (fun t ↦ by simpa [Real.norm_eq_abs] using (abs_iteratedDeriv_cos_sin_le k t).1)
      (lipschitzWith_of_nnNorm_deriv_le
        ((Real.contDiff_cos : ContDiff ℝ ⊤ Real.cos).differentiable_iteratedDeriv k (by simp))
        fun t ↦ by
          rw [← iteratedDeriv_succ, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one,
            Real.norm_eq_abs]
          exact (abs_iteratedDeriv_cos_sin_le (k + 1) t).1)).memHolder) Real.cos_periodic
@[simp, grind =] theorem cosCk_apply (k : ℕ) {β : ℝ≥0} (hβ : β ≤ 1) (t : ℝ) :
    cosCk k hβ t = Real.cos t := ofContDiff_apply ..
/-- **Positive non-vacuity witness:** `Real.cos` inhabits `PeriodicCkHolderSpace (2 * π) k β ℝ`. -/
private theorem periodicCk_cos_witness (k : ℕ) {β : ℝ≥0} (hβ : β ≤ 1) : let u := cosCk k hβ
    u ≠ 0 ∧ u 0 = 1 ∧ u Real.pi = -1 ∧ realMeanL Real.two_pi_pos u = 0 ∧
      (∀ t : ℝ, antiderivFromZeroL Real.two_pi_pos u t = Real.sin t) ∧
      (mulBL hβ u u) 0 = 1 ∧ (mulBL hβ u u) (Real.pi / 2) = 0 := by
  refine ⟨fun h ↦ by have h0 := DFunLike.congr_fun h 0; simp at h0, by simp, by simp [Real.cos_pi],
    ?_, ?_, by simp, by simp [Real.cos_pi_div_two]⟩
  · rw [realMeanL_def]; simp_rw [cosCk_apply]
    rw [integral_cos, Real.sin_two_pi, Real.sin_zero, sub_self, mul_zero]
  · intro t; rw [antiderivFromZeroL_apply]; simp_rw [cosCk_apply]
    rw [integral_cos, Real.sin_two_pi, Real.sin_zero, sub_self, smul_zero]
    simp_rw [sub_zero]; rw [integral_cos, Real.sin_zero, sub_zero]
end Witnesses
end PeriodicCkHolderSpace

private theorem norm_iteratedDeriv_sin_half_le (i : ℕ) (t : ℝ) :
    ‖iteratedDeriv i (fun s : ℝ ↦ Real.sin (s / 2)) t‖ ≤ 1 := by
  rw [show (fun s : ℝ ↦ Real.sin (s / 2)) = fun s : ℝ ↦ Real.sin ((1 / 2 : ℝ) * s) by
        funext s; ring_nf,
    iteratedDeriv_comp_const_mul Real.contDiff_sin (1 / 2 : ℝ), Real.norm_eq_abs, abs_mul,
    abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans
    (PeriodicCkHolderSpace.abs_iteratedDeriv_cos_sin_le i _).2
/-- **Negative periodicity witness:** `t ↦ Real.sin (t / 2)` belongs to `CkHolderSpace k β ℝ ℝ`
but NOT to `periodicCkHolderSubmodule (2 * π) k β ℝ`. -/
theorem exists_ckHolderSpace_not_mem_periodicCkHolderSubmodule (k : ℕ) {β : ℝ≥0} (hβ : β ≤ 1) :
    ∃ f : CkHolderSpace k β ℝ ℝ, f ∉ periodicCkHolderSubmodule (2 * Real.pi) k β ℝ := by
  have hcd : ContDiff ℝ ⊤ (fun s : ℝ ↦ Real.sin (s / 2)) :=
    Real.contDiff_sin.comp (contDiff_id.div_const 2)
  have hlip : LipschitzWith 1 (iteratedDeriv k (fun s : ℝ ↦ Real.sin (s / 2))) :=
    lipschitzWith_of_nnNorm_deriv_le (hcd.differentiable_iteratedDeriv k (by simp)) fun t ↦ by
      rw [← iteratedDeriv_succ, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
      exact norm_iteratedDeriv_sin_half_le (k + 1) t
  let f : CkHolderSpace k β ℝ ℝ := CkHolderSpace.ofContDiff (fun s : ℝ ↦ Real.sin (s / 2))
    (hcd.of_le le_top) (fun i _ ↦ ⟨1, fun t ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact norm_iteratedDeriv_sin_half_le i t⟩)
    ((memHolder_iteratedFDeriv_iff_iteratedDeriv k _).mpr <| (holderWith_of_lipschitzWith hβ
      zero_le_one (norm_iteratedDeriv_sin_half_le k) hlip).memHolder)
  refine ⟨f, fun hf ↦ ?_⟩
  have h := (mem_periodicCkHolderSubmodule_iff.mp hf) Real.pi
  have hev : ∀ s : ℝ, f s = Real.sin (s / 2) :=
    fun s ↦ congrFun (CkHolderSpace.coe_ofContDiff _ _ _ _) s
  rw [hev, hev, show (Real.pi + 2 * Real.pi) / 2 = Real.pi / 2 + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi_div_two] at h; norm_num at h

namespace PeriodicCkHolderSpace
/-- **Negative surjectivity witness:** `const 1` is nonzero and outside `Set.range (derivL hβ)`. -/
private theorem periodicCk_derivL_not_surjective_witness (k : ℕ) {β : ℝ≥0} (hβ : β ≤ 1) :
    let c := const (T := 2 * Real.pi) (k := k) (β := β) (1 : ℝ)
    c ≠ 0 ∧ c ∉ Set.range (derivL (T := 2 * Real.pi) (k := k) (β := β) (E := ℝ) hβ) := by
  refine ⟨fun h ↦ by have h0 := DFunLike.congr_fun h 0; simp at h0, ?_⟩
  rintro ⟨v, hv⟩
  have hm := congrArg (realMeanL Real.two_pi_pos) hv; rw [realMeanL_const, realMeanL_def] at hm
  have hvint : ∫ s in (0 : ℝ)..(2 * Real.pi), derivL hβ v s = 0 := by
    simp_rw [derivL_apply]
    have hcd1 : ContDiff ℝ 1 (v : ℝ → ℝ) := v.contDiff.of_le (by norm_cast; omega)
    have hcont : Continuous (deriv (v : ℝ → ℝ)) := by
      simpa only [← iteratedDeriv_one] using hcd1.continuous_iteratedDeriv 1 le_rfl
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (hcd1.differentiable one_ne_zero s).hasDerivAt) (hcont.intervalIntegrable _ _)]
    have hp := v.apply_add_period 0; rw [zero_add] at hp; rw [hp, sub_self]
  rw [hvint, mul_zero] at hm; norm_num at hm

/-- **Low-regularity sharpness witness:** `t ↦ |Real.sin t|` belongs to
`PeriodicHolderSpace (2 * π) β ℝ` (`β ≤ 1`) but not to `Set.range toHolderL` at order `k + 1`. -/
private theorem absSin_not_in_range_toHolderL_witness (k : ℕ) {β : ℝ≥0} (hβ : β ≤ 1) :
    ∃ g : PeriodicHolderSpace (2 * Real.pi) β ℝ,
      (∀ t : ℝ, g t = |Real.sin t|) ∧
        g ∉ Set.range (toHolderL (T := 2 * Real.pi) (k := k + 1) (β := β) (E := ℝ)) := by
  have hlip : LipschitzWith 1 (fun t : ℝ ↦ |Real.sin t|) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [Real.dist_eq, NNReal.coe_one, one_mul] using
        (abs_abs_sub_abs_le (Real.sin x) (Real.sin y)).trans
          (by simpa [Real.dist_eq] using LipschitzWith.dist_le_mul Real.lipschitzWith_sin x y)
  let gBcf : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : ℝ ↦ |Real.sin t|) hlip.continuous 1 fun t ↦ by
      rw [Real.norm_eq_abs, abs_abs]; exact Real.abs_sin_le_one t
  have hg_mem : MemHolder β (gBcf : ℝ → ℝ) := by
    rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    exact (holderWith_of_lipschitzWith hβ zero_le_one
      (fun t ↦ by rw [Real.norm_eq_abs, abs_abs]; exact Real.abs_sin_le_one t) hlip).memHolder
  have hg_per : Function.Periodic gBcf (2 * Real.pi) := fun t ↦ by
    simp only [gBcf, BoundedContinuousFunction.coe_ofNormedAddCommGroup, Real.sin_add_two_pi]
  let g : PeriodicHolderSpace (2 * Real.pi) β ℝ :=
    PeriodicHolderSpace.ofBoundedContinuousFunction gBcf hg_mem hg_per
  have hg (t : ℝ) : g t = |Real.sin t| := by
    change PeriodicHolderSpace.ofBoundedContinuousFunction gBcf hg_mem hg_per t = |Real.sin t|
    rw [PeriodicHolderSpace.ofBoundedContinuousFunction_apply,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  refine ⟨g, hg, fun ⟨u, hu⟩ ↦ ?_⟩
  have heq : (u : ℝ → ℝ) = fun t ↦ |Real.sin t| := funext fun t ↦ by
    have ht := DFunLike.congr_fun hu t; rw [toHolderL_apply] at ht; exact ht.trans (hg t)
  have hd := (show DifferentiableAt ℝ (fun t : ℝ ↦ |Real.sin t|) 0 from by
    rw [← heq]; exact u.contDiff.differentiable (by norm_cast) 0).hasDerivAt.tendsto_slope_zero
  have hd_even : Tendsto (fun t : ℝ ↦ -(t⁻¹ • |Real.sin t|)) (𝓝[≠] 0)
      (𝓝 (deriv (fun t : ℝ ↦ |Real.sin t|) 0)) := by
    have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝[≠] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (continuousAt_neg (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ ht ↦ neg_ne_zero.mpr ht⟩
    simpa [Function.comp_def, slope_def_field, Real.sin_neg, abs_neg, neg_div] using hd.comp hneg
  have hd_pos : Tendsto (fun t : ℝ ↦ t⁻¹ • |Real.sin t|) (𝓝[>] 0) (𝓝 1) := by
    have hev : (fun t : ℝ ↦ t⁻¹ • |Real.sin t|) =ᶠ[𝓝[>] 0] (fun t : ℝ ↦ t⁻¹ • Real.sin t) := by
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
      simp [abs_of_nonneg (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).le]
    have hsin := (Real.hasDerivAt_sin 0).tendsto_slope_zero_right
    simp only [Real.sin_zero, sub_zero, zero_add, Real.cos_zero] at hsin
    exact hsin.congr' hev.symm
  have hd0 : deriv (fun t : ℝ ↦ |Real.sin t|) 0 = 0 := by
    have h1 := tendsto_nhds_unique (hd.congr fun t ↦ by simp) hd_even.neg; linarith
  have hd1 : deriv (fun t : ℝ ↦ |Real.sin t|) 0 = 1 := tendsto_nhds_unique
    ((hd.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).congr fun t ↦ by simp) hd_pos
  linarith

end PeriodicCkHolderSpace
end PaperLib.PeriodicHolder
end
