module

public import PaperLib.Geometry.Manifold.ChartForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Cohomology
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Holomorphic
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Naturality

import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Pointwise `(p, 0)` Alternating Forms and Holomorphic `p`-Forms on Complex Manifolds

Foundational theory of `(p, 0)` alternating forms and global holomorphic differential `p`-forms on
complex manifolds, proved under standard Lean axioms:

- **Pointwise `(p, 0)` forms**: `ℂ`-linearity in every slot (`isOfType_p_zero_iff`), canonical
  `ℂ`-linear equivalence `complexOfIsOfTypeEquiv` with `V [⋀^Fin p]→L[ℂ] F`, and basis expansion
  and linear pullback minor formulas (`eq_sum_basisForm_restrictScalars`,
  `basisForm_restrictScalars_compContinuousLinearMap`).
- **Holomorphic `p`-forms**: `TauCeti.SmoothForm.IsHolomorphic`, closure under `∂`, wedge product,
  and holomorphic pullback, the complex vector space `ComplexManifold.HolomorphicForm` and its
  Dolbeault identification `ComplexManifold.holomorphicFormEquivDolbeaultCohomologyZero`, and the
  maximal-atlas chart characterization `TauCeti.SmoothForm.isHolomorphic_iff_forall_inChart`.

## Main declarations

- `ContinuousAlternatingMap.IsOfType.{curryLeft_apply_eq,map_update_apply}`,
  `ContinuousAlternatingMap.{isOfType_p_zero_iff,restrictScalars_isOfType}`,
  `ContinuousAlternatingMap.{toComplexOfIsOfType,pZeroSubmodule,mem_pZeroSubmodule,
  complexOfIsOfTypeEquiv}`,
  `ContinuousAlternatingMap.eq_sum_basisForm_restrictScalars`,
  `ContinuousAlternatingMap.basisForm_restrictScalars_compContinuousLinearMap`.
- `TauCeti.SmoothForm.{IsHolomorphic,isHolomorphic_def,isHolomorphic_iff}`,
  `TauCeti.SmoothForm.IsHolomorphic.{isOfType,delBar_eq_zero,add,smul,mextDerivₗ_eq_del,
  mextDerivₗ,wedgeWith,mpullback}`,
  `TauCeti.SmoothForm.{isHolomorphic_zero,isHolomorphic_zero_iff}`,
  `TauCeti.SmoothForm.IsOfType.delBar_apply_eq_zero_iff_inChartAt`,
  `TauCeti.SmoothForm.isHolomorphic_iff_forall_inChart`.
- `ComplexManifold.{HolomorphicForm,mem_holomorphicForm,holomorphicFormEquivClosedForms,
  holomorphicFormEquivDolbeaultCohomologyZero}`.
-/

public section

noncomputable section

open Complex Filter Set Topology TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Finset Manifold Matrix TauCeti.ComplexManifold

/-! ### 1. Pointwise `(p, 0)` Alternating Forms and Complex-Multilinear Equivalence -/

namespace ContinuousAlternatingMap

section PointwisePZero

variable {V F : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F]

private lemma alternatingDerivation_cons {n : ℕ} (J : V →L[ℝ] V) (η : V [⋀^Fin (n + 1)]→L[ℝ] F)
    (u : V) (w : Fin n → V) :
    J.alternatingDerivation η (Matrix.vecCons u w) =
      η (Matrix.vecCons (J u) w) +
        ∑ i : Fin n, η (Matrix.vecCons u (Function.update w i (J (w i)))) := by
  rw [ContinuousLinearMap.alternatingDerivation_apply, Fin.sum_univ_succ]; congr 1
  · congr 1; ext j; cases j using Fin.cases <;> simp
  · refine Finset.sum_congr rfl fun i _ ↦ congrArg η ?_
    ext j; cases j using Fin.cases with
    | zero => simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
    | succ k => rcases eq_or_ne k i with rfl | hki <;> simp [*, Function.update_of_ne]

/-- An `(n + 1, 0)`-form `η` satisfies `η (Fin.cons (J u) w) = I • η (Fin.cons u w)`. -/
theorem IsOfType.curryLeft_apply_eq [ContinuousConstSMul ℝ F] {n : ℕ} {J : V →L[ℝ] V}
    (hJ : ∀ v, J (J v) = -v) {η : V [⋀^Fin (n + 1)]→L[ℝ] F} (hη : η.IsOfType J (n + 1) 0)
    (u : V) (w : Fin n → V) : η (Fin.cons (J u) w) = Complex.I • η (Fin.cons u w) := by
  have hcons (x : V) (y : Fin n → V) : Fin.cons x y = Matrix.vecCons x y :=
    funext fun i ↦ by cases i using Fin.cases <;> rfl
  rw [hcons, hcons]
  let ψ : V [⋀^Fin n]→L[ℝ] F :=
    curryLeftTopologicalLinear ℂ u η + Complex.I • curryLeftTopologicalLinear ℂ (J u) η
  have hψ_deriv : J.alternatingDerivation ψ = (((n + 2 : ℕ) : ℂ) * Complex.I) • ψ := by
    ext v
    have h1 := congrArg (· (Matrix.vecCons u v)) hη.alternatingDerivation_eq
    have h2 := congrArg (· (Matrix.vecCons (J u) v)) hη.alternatingDerivation_eq
    rw [alternatingDerivation_cons] at h1 h2
    have hneg : η (Matrix.vecCons (J (J u)) v) = -η (Matrix.vecCons u v) := by
      let cv : Fin (n + 1) → V := Matrix.vecCons u v
      have hcon : Matrix.vecCons (-u) v = Function.update cv 0 (-u) := by
        ext j; cases j using Fin.cases <;> simp [cv]
      rw [hJ u, hcon]; change η (Function.update cv 0 (-cv 0)) = -η cv
      conv_rhs => rw [← Function.update_eq_self (0 : Fin (n + 1)) cv]
      exact η.toAlternatingMap.map_update_neg cv 0 (cv 0)
    rw [hneg] at h2; simp only [smul_apply, Nat.cast_add, Nat.cast_one] at h1 h2
    have h1' : ∑ i : Fin n, η (Matrix.vecCons u (Function.update v i (J (v i)))) =
        (((n : ℂ) + 1) * Complex.I) • η (Matrix.vecCons u v) - η (Matrix.vecCons (J u) v) := by
      simpa using eq_sub_of_add_eq' h1
    have h2' : ∑ i : Fin n, η (Matrix.vecCons (J u) (Function.update v i (J (v i)))) =
        (((n : ℂ) + 1) * Complex.I) • η (Matrix.vecCons (J u) v) + η (Matrix.vecCons u v) := by
      simpa using (eq_add_of_neg_add_eq h2).trans (add_comm _ _)
    have hsum : J.alternatingDerivation ψ v =
        ∑ i : Fin n, η (Matrix.vecCons u (Function.update v i (J (v i)))) +
          Complex.I • ∑ i : Fin n, η (Matrix.vecCons (J u) (Function.update v i (J (v i)))) := by
      rw [ContinuousLinearMap.alternatingDerivation_apply]
      simp only [ψ, add_apply, smul_apply, curryLeftTopologicalLinear_apply,
        curryLeftTopological_apply_apply, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [hsum, h1', h2']; simp only [ψ, add_apply, smul_apply, curryLeftTopologicalLinear_apply,
      curryLeftTopological_apply_apply]
    rw [smul_add, smul_smul, show Complex.I * (((n : ℂ) + 1) * Complex.I) = -((n : ℂ) + 1) by
        rw [mul_left_comm, Complex.I_mul_I]; ring,
      sub_eq_add_neg, ← neg_one_smul ℂ, smul_add, smul_smul,
      ← show -(1 : ℂ) + -((n : ℂ) + 1) = (((n + 2 : ℕ) : ℂ) * Complex.I) * Complex.I by
        push_cast; rw [mul_assoc, Complex.I_mul_I]; ring,
      ← show (((n : ℂ) + 1) * Complex.I) + Complex.I = ((n + 2 : ℕ) : ℂ) * Complex.I by
        push_cast; ring, add_smul, add_smul]; abel
  let c : ℂ := ((n + 2 : ℕ) : ℂ) * Complex.I
  let g : Polynomial ℂ := ∏ pq ∈ Finset.antidiagonal n,
    (Polynomial.X - Polynomial.C (((pq.1 : ℂ) - pq.2) * Complex.I))
  have hg_eval : g.eval c • ψ = 0 := by
    have hg0 : Polynomial.aeval (J.alternatingDerivation : Module.End ℂ (V [⋀^Fin n]→L[ℝ] F))
        g = 0 := ContinuousLinearMap.aeval_alternatingDerivation_eq_zero hJ fun p q hpq ↦ by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_antidiagonal.2 (show (p, q).1 + (p, q).2 = n from hpq))
        (by simp)
    have h1 := LinearMap.congr_fun hg0 ψ
    rwa [Module.End.aeval_apply_of_mem_apply_eq_smul hψ_deriv, LinearMap.zero_apply] at h1
  have hne : g.eval c ≠ 0 := by
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]; intro pq hpq
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, c, ← sub_mul]
    have hpqn : (pq.1 : ℂ) + pq.2 = n := by exact_mod_cast Finset.mem_antidiagonal.1 hpq
    rw [show ((n + 2 : ℕ) : ℂ) - ((pq.1 : ℂ) - pq.2) = ((2 * pq.2 + 2 : ℕ) : ℂ) by
      push_cast; linear_combination -hpqn]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) Complex.I_ne_zero
  have h0 : η (Matrix.vecCons u w) + Complex.I • η (Matrix.vecCons (J u) w) = 0 := by
    simpa [ψ, curryLeftTopologicalLinear_apply, curryLeftTopological_apply_apply] using
      congrArg (· w) ((smul_eq_zero.1 hg_eval).resolve_left hne)
  have h1 := congrArg (fun y : F ↦ -Complex.I • y) h0
  simp only [smul_add, smul_smul, neg_mul, Complex.I_mul_I, _root_.neg_neg, one_smul,
    smul_zero] at h1
  exact (eq_neg_of_add_eq_zero_right h1).trans (by rw [neg_smul, _root_.neg_neg])

omit [Module ℂ F] [IsScalarTower ℝ ℂ F] [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F] in
private lemma map_update_swap_zero {p : ℕ} (η : V [⋀^Fin (p + 1)]→L[ℝ] F) (v : Fin (p + 1) → V)
    (i : Fin (p + 1)) (u : V) :
    η (Function.update v i u) = (Equiv.Perm.sign (Equiv.swap (0 : Fin (p + 1)) i)) •
      η (Fin.cons u (fun j : Fin p ↦ v (Equiv.swap (0 : Fin (p + 1)) i j.succ))) := by
  let σ : Equiv.Perm (Fin (p + 1)) := Equiv.swap 0 i
  have harg : (Function.update v i u) ∘ σ = Fin.cons u (fun j : Fin p ↦ v (σ j.succ)) := by
    ext k; cases k using Fin.cases with
    | zero => simp [σ]
    | succ j =>
      have hne : σ j.succ ≠ i := fun h ↦
        Fin.succ_ne_zero j (σ.injective (h.trans (Equiv.swap_apply_left 0 i).symm))
      simp [Function.update_of_ne hne]
  have hperm := η.toAlternatingMap.map_perm (Function.update v i u) σ; rw [harg] at hperm
  have h1 := congrArg (fun y : F ↦ Equiv.Perm.sign σ • y) hperm
  rw [smul_smul, ← map_mul, Equiv.swap_mul_self, map_one, one_smul] at h1; exact h1.symm

/-- For an almost complex structure `J² = -1`, every form `η` of bidegree `(p, 0)` satisfies
`η (update v i (J (v i))) = I • η v` in every slot `i`. -/
theorem IsOfType.map_update_apply [ContinuousConstSMul ℝ F] {p : ℕ} {J : V →L[ℝ] V}
    (hJ : ∀ v, J (J v) = -v) {η : V [⋀^Fin p]→L[ℝ] F} (hη : η.IsOfType J p 0) (v : Fin p → V)
    (i : Fin p) : η (Function.update v i (J (v i))) = Complex.I • η v := by
  cases p with
  | zero => exact Fin.elim0 i
  | succ p =>
    rw [map_update_swap_zero η v i (J (v i)), hη.curryLeft_apply_eq hJ]
    conv_rhs => rw [← Function.update_eq_self i v, map_update_swap_zero η v i (v i)]
    rw [smul_comm]

/-- A continuous `ℝ`-alternating `p`-form on a complex topological vector space has bidegree
`(p, 0)` for multiplication by `i` iff it is `ℂ`-linear in every slot. -/
theorem isOfType_p_zero_iff {p : ℕ} (η : V [⋀^Fin p]→L[ℝ] F) [Module ℂ V] [IsScalarTower ℝ ℂ V]
    [ContinuousConstSMul ℂ V] [ContinuousConstSMul ℝ F] :
    η.IsOfType (Complex.I • ContinuousLinearMap.id ℝ V) p 0 ↔
      ∀ (v : Fin p → V) (i : Fin p) (c : ℂ), η (Function.update v i (c • v i)) = c • η v := by
  constructor
  · intro hη v i c
    have hI : η.toAlternatingMap (Function.update v i (Complex.I • v i)) = Complex.I • η v :=
      hη.map_update_apply (fun w ↦ by simp [smul_smul]) v i
    change η.toAlternatingMap (Function.update v i (c • v i)) = _
    rw [(Complex.re_smul_add_im_smul c (v i)).symm, η.toAlternatingMap.map_update_add,
      η.toAlternatingMap.map_update_smul, η.toAlternatingMap.map_update_smul, hI,
      Function.update_eq_self, ← smul_comm Complex.I c.im (η v), smul_comm Complex.I c.im]
    exact Complex.re_smul_add_im_smul c (η v)
  · intro hη; rw [ContinuousAlternatingMap.isOfType_iff]; refine ⟨rfl, ?_⟩; ext v
    rw [ContinuousLinearMap.alternatingDerivation_apply, smul_apply]
    have hterm : ∀ i : Fin p,
        η (Function.update v i ((Complex.I • ContinuousLinearMap.id ℝ V) (v i))) =
          Complex.I • η v := fun i ↦ hη v i Complex.I
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; match_scalars; simp

/-- A `ℂ`-multilinear continuous alternating `p`-form restricts scalars to an `ℝ`-alternating form
of bidegree `(p, 0)`. -/
theorem restrictScalars_isOfType {p : ℕ} [Module ℂ V] [IsScalarTower ℝ ℂ V]
    [ContinuousConstSMul ℂ V] (α : V [⋀^Fin p]→L[ℂ] F) :
    (α.restrictScalars ℝ).IsOfType (Complex.I • ContinuousLinearMap.id ℝ V) p 0 := by
  rw [ContinuousAlternatingMap.isOfType_iff]; refine ⟨rfl, ?_⟩; ext v
  rw [ContinuousLinearMap.alternatingDerivation_apply, smul_apply]
  have hterm : ∀ i : Fin p,
      (α.restrictScalars ℝ) (Function.update v i (Complex.I • v i)) = Complex.I • α v := fun i ↦ by
    change α.toAlternatingMap (Function.update v i (Complex.I • v i)) = Complex.I • α v
    rw [α.toAlternatingMap.map_update_smul, Function.update_eq_self]; rfl
  simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, hterm, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, coe_restrictScalars, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    Nat.cast_zero, sub_zero]

section ComplexEquiv

variable [Module ℂ V] [IsScalarTower ℝ ℂ V] [ContinuousConstSMul ℂ V] [ContinuousConstSMul ℝ F]

/-- Lift a continuous `ℝ`-alternating `p`-form of bidegree `(p, 0)` to a continuous `ℂ`-alternating
`p`-form with the same underlying function. -/
def toComplexOfIsOfType {p : ℕ} (η : V [⋀^Fin p]→L[ℝ] F)
    (hη : η.IsOfType (Complex.I • ContinuousLinearMap.id ℝ V) p 0) : V [⋀^Fin p]→L[ℂ] F where
  toFun := η
  map_update_add' m i x y := η.toAlternatingMap.map_update_add m i x y
  map_update_smul' m i c x := by
    let m' := Function.update m i x
    rw [show Function.update m i (c • x) = Function.update m' i (c • m' i) by
      simp [m', Function.update_idem]]
    convert (isOfType_p_zero_iff η).1 hη m' i c
  map_eq_zero_of_eq' v i j hv hij := η.map_eq_zero_of_eq' v (i := i) (j := j) hv hij
  cont := η.cont

@[simp, grind =] theorem toComplexOfIsOfType_apply {p : ℕ} (η : V [⋀^Fin p]→L[ℝ] F)
    (hη : η.IsOfType (Complex.I • ContinuousLinearMap.id ℝ V) p 0) (v : Fin p → V) :
    toComplexOfIsOfType η hη v = η v := by rfl

@[simp, grind =] theorem restrictScalars_toComplexOfIsOfType {p : ℕ} (η : V [⋀^Fin p]→L[ℝ] F)
    (hη : η.IsOfType (Complex.I • ContinuousLinearMap.id ℝ V) p 0) :
    (toComplexOfIsOfType η hη).restrictScalars ℝ = η := by ext v; rfl

@[simp, grind =] theorem toComplexOfIsOfType_restrictScalars {p : ℕ} (α : V [⋀^Fin p]→L[ℂ] F) :
    toComplexOfIsOfType (α.restrictScalars ℝ) (restrictScalars_isOfType α) = α := by ext v; rfl

variable (V F) in
omit [ContinuousConstSMul ℝ F] in
/-- The `ℂ`-submodule of `V [⋀^Fin p]→L[ℝ] F` consisting of `(p, 0)`-forms for multiplication by
`i`. -/
def pZeroSubmodule (p : ℕ) : Submodule ℂ (V [⋀^Fin p]→L[ℝ] F) where
  carrier := {η | η.IsOfType (Complex.I • ContinuousLinearMap.id ℝ V) p 0}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, ContinuousAlternatingMap.isOfType_iff]; exact ⟨rfl, by simp⟩
  add_mem' ha hb := ha.add hb; smul_mem' c _ h := h.smul c

omit [ContinuousConstSMul ℝ F] in
@[simp, grind =] theorem mem_pZeroSubmodule {p : ℕ} (η : V [⋀^Fin p]→L[ℝ] F) :
    η ∈ pZeroSubmodule V F p ↔
      η.IsOfType (Complex.I • ContinuousLinearMap.id ℝ V) p 0 := by rfl

variable (V F) in
/-- Canonical `ℂ`-linear equivalence between `(p, 0)`-forms on `V` and `V [⋀^Fin p]→L[ℂ] F`. -/
def complexOfIsOfTypeEquiv (p : ℕ) : pZeroSubmodule V F p ≃ₗ[ℂ] (V [⋀^Fin p]→L[ℂ] F) where
  toFun η := toComplexOfIsOfType η.1 (by simpa [pZeroSubmodule] using η.2)
  map_add' _ _ := by ext v; rfl
  map_smul' _ _ := by ext v; rfl
  invFun α := ⟨α.restrictScalars ℝ, (mem_pZeroSubmodule _).mpr (restrictScalars_isOfType α)⟩
  left_inv η := Subtype.ext
    (restrictScalars_toComplexOfIsOfType η.1 (by simpa [pZeroSubmodule] using η.2))
  right_inv α := toComplexOfIsOfType_restrictScalars α

@[simp, grind =] theorem complexOfIsOfTypeEquiv_apply {p : ℕ} (η : pZeroSubmodule V F p)
    (v : Fin p → V) : complexOfIsOfTypeEquiv V F p η v = η.1 v := by rfl

@[simp, grind =] theorem complexOfIsOfTypeEquiv_symm_apply {p : ℕ} (α : V [⋀^Fin p]→L[ℂ] F) :
    (complexOfIsOfTypeEquiv V F p).symm α =
      ⟨α.restrictScalars ℝ, (mem_pZeroSubmodule _).mpr (restrictScalars_isOfType α)⟩ := by rfl

end ComplexEquiv

end PointwisePZero

section BasisExpansion

variable {ι E : Type*} [Fintype ι] [LinearOrder ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- Every `(p, 0)` continuous alternating form `η : E [⋀^Fin p]→L[ℝ] ℂ` expands in any finite
ordered `ℂ`-basis `b` of `E`. -/
theorem eq_sum_basisForm_restrictScalars {p : ℕ} (b : Module.Basis ι ℂ E)
    {η : E [⋀^Fin p]→L[ℝ] ℂ} (hη : η.IsOfType (Complex.I • ContinuousLinearMap.id ℝ E) p 0) :
    η = ∑ I : Fin p ↪o ι, η (fun j ↦ b (I j)) • (basisForm b I).restrictScalars ℝ := by
  ext v; simpa [sum_apply, smul_apply] using
    congrArg (fun A : E [⋀^Fin p]→L[ℂ] ℂ ↦ A v) (eq_sum_basisForm b (toComplexOfIsOfType η hη))

omit [Fintype ι] in
/-- Pullback of `(basisForm b I).restrictScalars ℝ` along `L : E' →L[ℂ] E` expands with `p × p`
minor determinants. -/
theorem basisForm_restrictScalars_compContinuousLinearMap {ι' E' : Type*} [Fintype ι']
    [LinearOrder ι'] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
    {p : ℕ} (b : Module.Basis ι ℂ E) (b' : Module.Basis ι' ℂ E') (I : Fin p ↪o ι)
    (L : E' →L[ℂ] E) :
    ((basisForm b I).restrictScalars ℝ).compContinuousLinearMap (L.restrictScalars ℝ) =
      ∑ J : Fin p ↪o ι', (Matrix.of fun a c : Fin p ↦ b.repr (L (b' (J c))) (I a)).det •
        (basisForm b' J).restrictScalars ℝ := by
  ext v; simpa [sum_apply, smul_apply] using
    congrArg (fun A : E' [⋀^Fin p]→L[ℂ] ℂ ↦ A v) (basisForm_compContinuousLinearMap b b' I L)

end BasisExpansion

end ContinuousAlternatingMap

/-! ### 2. Holomorphic `p`-Forms on Complex Manifolds and Chart Characterization -/

section HolomorphicManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {p : ℕ}

namespace TauCeti.SmoothForm

/-- A smooth `p`-form on a complex manifold is **holomorphic** if it has bidegree `(p, 0)` and
satisfies `∂bar φ = 0`. -/
def IsHolomorphic (φ : SmoothForm 𝓘(ℝ, E) M F p) : Prop :=
  φ.IsOfType (ofComplexManifold E M) p 0 ∧ (ofComplexManifold E M).delBar φ = 0

/-- Definition equivalence for `SmoothForm.IsHolomorphic`. -/
theorem isHolomorphic_def (φ : SmoothForm 𝓘(ℝ, E) M F p) : φ.IsHolomorphic ↔
    φ.IsOfType (ofComplexManifold E M) p 0 ∧ (ofComplexManifold E M).delBar φ = 0 := by rfl

/-- Characterization equivalence for `SmoothForm.IsHolomorphic`. -/
theorem isHolomorphic_iff (φ : SmoothForm 𝓘(ℝ, E) M F p) : φ.IsHolomorphic ↔
    φ.IsOfType (ofComplexManifold E M) p 0 ∧ (ofComplexManifold E M).delBar φ = 0 := by rfl

/-- Extract the `(p, 0)` bidegree condition from `SmoothForm.IsHolomorphic`. -/
theorem IsHolomorphic.isOfType {φ : SmoothForm 𝓘(ℝ, E) M F p} (hφ : φ.IsHolomorphic) :
    φ.IsOfType (ofComplexManifold E M) p 0 := hφ.1

/-- Extract `∂bar φ = 0` from `SmoothForm.IsHolomorphic`. -/
theorem IsHolomorphic.delBar_eq_zero {φ : SmoothForm 𝓘(ℝ, E) M F p} (hφ : φ.IsHolomorphic) :
    (ofComplexManifold E M).delBar φ = 0 := hφ.2

@[simp] theorem isHolomorphic_zero : (0 : SmoothForm 𝓘(ℝ, E) M F p).IsHolomorphic :=
  ⟨isOfType_zero_iff.mpr rfl, map_zero _⟩

/-- Sums of holomorphic `p`-forms are holomorphic. -/
theorem IsHolomorphic.add {φ ψ : SmoothForm 𝓘(ℝ, E) M F p}
    (hφ : φ.IsHolomorphic) (hψ : ψ.IsHolomorphic) : (φ + ψ).IsHolomorphic :=
  ⟨hφ.1.add hψ.1, by rw [map_add, hφ.2, hψ.2, add_zero]⟩

/-- Scalar multiples of holomorphic `p`-forms are holomorphic. -/
theorem IsHolomorphic.smul {φ : SmoothForm 𝓘(ℝ, E) M F p} (hφ : φ.IsHolomorphic) (c : ℂ) :
    (c • φ).IsHolomorphic := ⟨hφ.1.smul c, by rw [map_smul, hφ.2, smul_zero]⟩

/-- On holomorphic forms, the exterior derivative `d` agrees with `∂`. -/
theorem IsHolomorphic.mextDerivₗ_eq_del {φ : SmoothForm 𝓘(ℝ, E) M F p} (hφ : φ.IsHolomorphic) :
    mextDerivₗ 𝓘(ℝ, E) p φ = (ofComplexManifold E M).del φ := by
  rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold, hφ.2, add_zero]

/-- The exterior derivative of a holomorphic `p`-form is holomorphic. -/
theorem IsHolomorphic.mextDerivₗ {φ : SmoothForm 𝓘(ℝ, E) M F p} (hφ : φ.IsHolomorphic) :
    (TauCeti.mextDerivₗ 𝓘(ℝ, E) p φ).IsHolomorphic := by
  rw [hφ.mextDerivₗ_eq_del]; refine ⟨hφ.1.del, ?_⟩
  rw [delBar_del_ofComplexManifold, hφ.2, map_zero, neg_zero]

/-- The wedge product of two holomorphic forms along a `ℂ`-bilinear pairing is holomorphic. -/
theorem IsHolomorphic.wedgeWith {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [NormedAddCommGroup F₃] [NormedSpace ℂ F₃]
    {r : ℕ} (μ : F₁ →L[ℂ] F₂ →L[ℂ] F₃) {φ : SmoothForm 𝓘(ℝ, E) M F₁ p}
    {ψ : SmoothForm 𝓘(ℝ, E) M F₂ r} (hφ : φ.IsHolomorphic) (hψ : ψ.IsHolomorphic) :
    (SmoothForm.wedgeWith (μ.bilinearRestrictScalars ℝ) φ ψ).IsHolomorphic := by
  refine ⟨hφ.1.wedgeWith (fun c a b ↦ by change μ (c • a) b = c • μ a b; simp)
    (fun c a b ↦ by change μ a (c • b) = c • μ a b; simp) hψ.1, ?_⟩
  rw [SmoothAlmostComplexStructure.delBar_wedgeWith (ofComplexManifold E M)
    (μ := μ.bilinearRestrictScalars ℝ) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) φ ψ,
    hφ.2, hψ.2, show SmoothForm.wedgeWith (μ.bilinearRestrictScalars ℝ)
      (0 : SmoothForm 𝓘(ℝ, E) M F₁ (p + 1)) ψ = 0 by ext; simp,
    show SmoothForm.wedgeWith (μ.bilinearRestrictScalars ℝ)
      φ (0 : SmoothForm 𝓘(ℝ, E) M F₂ (r + 1)) = 0 by ext; simp,
    map_zero, map_zero, smul_zero, add_zero]

/-- Pullback of a holomorphic `p`-form along a holomorphic map is holomorphic. -/
theorem IsHolomorphic.mpullback {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E') ∞ M']
    {u : M → M'} (huℂ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ u)
    {φ : SmoothForm 𝓘(ℝ, E') M' F p} (hφ : φ.IsHolomorphic) :
    (SmoothForm.mpullback u (by simpa using huℂ.restrictScalars ℝ :
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ u) φ).IsHolomorphic := by
  have hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') u :=
    isPseudoholomorphic_ofComplexManifold_iff.mpr (huℂ.mdifferentiable (by simp))
  refine ⟨hφ.1.mpullback _ hJ, ?_⟩; rw [← mpullback_delBar _ _ hJ, hφ.2, map_zero]

/-- A smooth `0`-form is holomorphic iff its underlying function is holomorphic. -/
theorem isHolomorphic_zero_iff {φ : SmoothForm 𝓘(ℝ, E) M F 0} :
    φ.IsHolomorphic ↔ MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) (fun y ↦ φ.1 y 0) :=
  ⟨fun h ↦ (delBar_ofComplexManifold_eq_zero_iff φ).1 h.2,
    fun h ↦ ⟨isOfType_zero_zero φ _, (delBar_ofComplexManifold_eq_zero_iff φ).2 h⟩⟩

end TauCeti.SmoothForm

namespace ComplexManifold

variable (E M F) in
/-- The complex vector space of global holomorphic `p`-forms on a complex manifold `M`. -/
def HolomorphicForm (p : ℕ) : Submodule ℂ (SmoothForm 𝓘(ℝ, E) M F p) where
  carrier := {φ | φ.IsHolomorphic}
  zero_mem' := SmoothForm.isHolomorphic_zero; add_mem' hφ hψ := hφ.add hψ
  smul_mem' c _ hφ := hφ.smul c

@[simp, grind =] theorem mem_holomorphicForm (φ : SmoothForm 𝓘(ℝ, E) M F p) :
    φ ∈ HolomorphicForm E M F p ↔ φ.IsHolomorphic := by rfl

/-- Canonical `ℂ`-linear equivalence between `HolomorphicForm E M F p` and
`Dolbeault.closedForms E M F p 0`. -/
def holomorphicFormEquivClosedForms :
    HolomorphicForm E M F p ≃ₗ[ℂ] Dolbeault.closedForms E M F p 0 where
  toFun φ := ⟨⟨φ.1, ((ofComplexManifold E M).mem_typeForms p 0 φ.1).2 φ.2.1⟩,
    (Dolbeault.mem_closedForms p 0 _).2 φ.2.2⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun φ := ⟨φ.1.1, ((ofComplexManifold E M).mem_typeForms p 0 φ.1.1).1 φ.1.2,
    (Dolbeault.mem_closedForms p 0 _).1 φ.2⟩
  left_inv _ := rfl; right_inv _ := rfl

@[simp, grind =] theorem coe_holomorphicFormEquivClosedForms (φ : HolomorphicForm E M F p) :
    ((holomorphicFormEquivClosedForms φ).1 : SmoothForm 𝓘(ℝ, E) M F p) = φ.1 := by rfl

@[simp, grind =] theorem coe_holomorphicFormEquivClosedForms_symm
    (φ : Dolbeault.closedForms E M F p 0) :
    ((holomorphicFormEquivClosedForms.symm φ : HolomorphicForm E M F p) :
      SmoothForm 𝓘(ℝ, E) M F p) = φ.1.1 := by rfl

/-- Canonical `ℂ`-linear equivalence between `HolomorphicForm E M F p` and `H^(p, 0)_∂bar(M; F)`. -/
def holomorphicFormEquivDolbeaultCohomologyZero :
    HolomorphicForm E M F p ≃ₗ[ℂ] dolbeaultCohomology E M F p 0 :=
  holomorphicFormEquivClosedForms.trans (dolbeaultCohomology.mkZeroEquiv p)

theorem holomorphicFormEquivDolbeaultCohomologyZero_def :
    (holomorphicFormEquivDolbeaultCohomologyZero :
      HolomorphicForm E M F p ≃ₗ[ℂ] dolbeaultCohomology E M F p 0) =
      holomorphicFormEquivClosedForms.trans (dolbeaultCohomology.mkZeroEquiv p) := by rfl

/-! #### Chart characterization of `∂bar φ = 0` for `(p, 0)`-forms -/

section ChartDelBar

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
private lemma removeNth_update_ne {p : ℕ} {v : Fin (p + 1) → E} {j i : Fin (p + 1)}
    (hji : j ≠ i) (f : E → E) : ∃ k : Fin p,
      j.removeNth (Function.update v i (f (v i))) =
        Function.update (j.removeNth v) k (f (j.removeNth v k)) := by
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hji.symm
  refine ⟨k, funext fun m ↦ ?_⟩; rcases eq_or_ne m k with rfl | hmk
  · simp [Fin.removeNth, hk]
  · rw [Fin.removeNth_apply, Function.update_of_ne (hk ▸ j.succAbove_right_injective.ne hmk),
      Function.update_of_ne hmk]; rfl

private lemma clm_I_comp_sign_eq {D : E →L[ℝ] E [⋀^Fin p]→L[ℝ] F} {s : ℂ} (hs : s = 1 ∨ s = -1)
    (u : E) :
    let L : E →L[ℝ] E := Complex.I • ContinuousLinearMap.id ℝ E
    let Ds : E →L[ℝ] E [⋀^Fin p]→L[ℝ] F := (2 : ℂ)⁻¹ • (D + (s * Complex.I) • D.comp L)
    Ds (L u) = (-s * Complex.I) • Ds u := by
  intro L Ds; have hL_sq : L (L u) = -u := by simp [L, smul_smul]
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hc : (-s * Complex.I) * (s * Complex.I) = 1 := by
    rw [show (-s * Complex.I) * (s * Complex.I) = -(s * s * (Complex.I * Complex.I)) by ring,
      hs2, Complex.I_mul_I]; ring
  ext w; simp only [Ds, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply]
  rw [hL_sq, D.map_neg, ContinuousAlternatingMap.neg_apply, smul_neg, ← neg_smul]
  conv_lhs => rw [← neg_mul, smul_add, smul_smul]
  conv_rhs => rw [smul_comm (-s * Complex.I), smul_add, smul_smul, hc, one_smul, add_comm]
  rw [smul_add, smul_smul]

private lemma antilinear_part_typeProjection_extDeriv_eq {D : E →L[ℝ] E [⋀^Fin p]→L[ℝ] F}
    (hD : ∀ w : E, (D w).IsOfType (Complex.I • ContinuousLinearMap.id ℝ E) p 0) :
    let L : E →L[ℝ] E := Complex.I • ContinuousLinearMap.id ℝ E
    let D01 : E →L[ℝ] E [⋀^Fin p]→L[ℝ] F := (2 : ℂ)⁻¹ • (D + Complex.I • D.comp L)
    L.typeProjection p 1 (ContinuousAlternatingMap.alternatizeUncurryFin D) =
      ContinuousAlternatingMap.alternatizeUncurryFin D01 := by
  intro L D01
  let D10 : E →L[ℝ] E [⋀^Fin p]→L[ℝ] F := (2 : ℂ)⁻¹ • (D - Complex.I • D.comp L)
  have hL_sq : ∀ w : E, L (L w) = -w := fun w ↦ by simp [L, smul_smul]
  have hD_sum : D = D10 + D01 := by
    ext w v; simp only [D10, D01, add_apply, smul_apply, sub_apply]
    rw [← smul_add, sub_add_add_cancel, ← two_smul ℂ, smul_smul]; norm_num
  have h10_eq (u : E) : D10 (L u) = Complex.I • D10 u := by
    simpa [D10, L, sub_eq_add_neg] using clm_I_comp_sign_eq (D := D) (Or.inr rfl) u
  have h01_eq (u : E) : D01 (L u) = -Complex.I • D01 u := by
    simpa [D01, L] using clm_I_comp_sign_eq (D := D) (Or.inl rfl) u
  have h10_type : (ContinuousAlternatingMap.alternatizeUncurryFin D10).IsOfType L (p + 1) 0 := by
    rw [ContinuousAlternatingMap.isOfType_iff]; refine ⟨rfl, ?_⟩; ext v
    rw [ContinuousLinearMap.alternatingDerivation_apply, ContinuousAlternatingMap.smul_apply]
    have hD10_type (u : E) : (D10 u).IsOfType L p 0 :=
      ((hD u).sub ((hD (L u)).smul Complex.I)).smul (2 : ℂ)⁻¹
    simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    have hterm (i : Fin (p + 1)) :
        ∑ j : Fin (p + 1), (-1 : ℤ) ^ (j : ℕ) • D10 (Function.update v i (L (v i)) j)
            (j.removeNth (Function.update v i (L (v i)))) =
          Complex.I • ∑ j : Fin (p + 1), (-1 : ℤ) ^ (j : ℕ) • D10 (v j) (j.removeNth v) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases eq_or_ne j i with rfl | hji
      · have hrem : j.removeNth (Function.update v j (L (v j))) = j.removeNth v := by
          ext k; simp [Fin.removeNth]
        rw [Function.update_self, hrem, smul_comm, h10_eq (v j)]; rfl
      · obtain ⟨k, hk⟩ := removeNth_update_ne (v := v) hji L
        rw [Function.update_of_ne hji, hk, (hD10_type (v j)).map_update_apply hL_sq, smul_comm]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm, Nat.cast_zero, sub_zero]
  have h01_type : (ContinuousAlternatingMap.alternatizeUncurryFin D01).IsOfType L p 1 := by
    rw [ContinuousAlternatingMap.isOfType_iff]; refine ⟨rfl, ?_⟩; ext v
    rw [ContinuousLinearMap.alternatingDerivation_apply, ContinuousAlternatingMap.smul_apply]
    have hD01_type (u : E) : (D01 u).IsOfType L p 0 :=
      ((hD u).add ((hD (L u)).smul Complex.I)).smul (2 : ℂ)⁻¹
    simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply]; rw [Finset.sum_comm]
    have hinner (j : Fin (p + 1)) :
        ∑ i : Fin (p + 1), (-1 : ℤ) ^ (j : ℕ) • D01 (Function.update v i (L (v i)) j)
            (j.removeNth (Function.update v i (L (v i)))) =
          (((p : ℂ) - 1) * Complex.I) • ((-1 : ℤ) ^ (j : ℕ) • D01 (v j) (j.removeNth v)) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      have hdiag : (-1 : ℤ) ^ (j : ℕ) • D01 (Function.update v j (L (v j)) j)
            (j.removeNth (Function.update v j (L (v j)))) =
          (-Complex.I) • ((-1 : ℤ) ^ (j : ℕ) • D01 (v j) (j.removeNth v)) := by
        have hrem : j.removeNth (Function.update v j (L (v j))) = j.removeNth v := by
          ext k; simp [Fin.removeNth]
        rw [Function.update_self, hrem, h01_eq, smul_comm]; rfl
      have hoff : ∀ i ∈ Finset.univ.erase j, (-1 : ℤ) ^ (j : ℕ) •
            D01 (Function.update v i (L (v i)) j) (j.removeNth (Function.update v i (L (v i)))) =
          Complex.I • ((-1 : ℤ) ^ (j : ℕ) • D01 (v j) (j.removeNth v)) := fun i hi ↦ by
        obtain ⟨k, hk⟩ := removeNth_update_ne (v := v) (Finset.ne_of_mem_erase hi).symm L
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi).symm, hk,
          (hD01_type (v j)).map_update_apply hL_sq, smul_comm]
      rw [Finset.sum_congr rfl hoff, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, hdiag, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_smul, ← add_smul,
        show (p : ℂ) * Complex.I + -Complex.I = ((p : ℂ) - 1) * Complex.I by ring]
    simp_rw [hinner, ← Finset.smul_sum]; simp only [Nat.cast_one]
  have hdec : ContinuousAlternatingMap.alternatizeUncurryFin D =
      ContinuousAlternatingMap.alternatizeUncurryFin D10 +
        ContinuousAlternatingMap.alternatizeUncurryFin D01 := by
    rw [hD_sum]; ext v; simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rw [hdec, map_add, h10_type.typeProjection_of_ne (by simp), h01_type.typeProjection_self,
    zero_add]

private lemma alternatizeUncurryFin_antilinear_eq_zero_iff {D : E →L[ℝ] E [⋀^Fin p]→L[ℝ] F}
    (hD : ∀ w : E, (D w).IsOfType (Complex.I • ContinuousLinearMap.id ℝ E) p 0) :
    let L : E →L[ℝ] E := Complex.I • ContinuousLinearMap.id ℝ E
    let D01 : E →L[ℝ] E [⋀^Fin p]→L[ℝ] F := (2 : ℂ)⁻¹ • (D + Complex.I • D.comp L)
    ContinuousAlternatingMap.alternatizeUncurryFin D01 = 0 ↔
      ∀ w : E, D (Complex.I • w) = Complex.I • D w := by
  intro L D01; have hL_sq : ∀ w : E, L (L w) = -w := fun w ↦ by simp [L, smul_smul]
  have h01_eq (u : E) : D01 (Complex.I • u) = -Complex.I • D01 u := by
    simpa [D01, L] using clm_I_comp_sign_eq (D := D) (Or.inl rfl) u
  have hcancel (w : E) (u : Fin p → E) :
      ContinuousAlternatingMap.alternatizeUncurryFin D01 (Fin.cons w u) + Complex.I •
          ContinuousAlternatingMap.alternatizeUncurryFin D01 (Fin.cons (Complex.I • w) u) =
        (2 : ℂ) • D01 w u := by
    cases p with
    | zero =>
      rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,
        ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_one, Fin.sum_univ_one]
      have hrem (x : E) : (0 : Fin 1).removeNth (Fin.cons x u : Fin 1 → E) = u :=
        funext fun k ↦ Fin.elim0 k
      simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.cons_zero, hrem]
      rw [h01_eq w, ContinuousAlternatingMap.smul_apply, smul_smul, mul_neg, Complex.I_mul_I,
        _root_.neg_neg, one_smul, two_smul]
    | succ q =>
      have hD01_type (x : E) : (D01 x).IsOfType L (q + 1) 0 :=
        ((hD x).add ((hD (L x)).smul Complex.I)).smul (2 : ℂ)⁻¹
      rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,
        ContinuousAlternatingMap.alternatizeUncurryFin_apply]
      conv_lhs => arg 1; rw [Fin.sum_univ_succ]
      conv_lhs => arg 2; arg 2; rw [Fin.sum_univ_succ]
      have hrem0 (x : E) : (0 : Fin (q + 2)).removeNth (Fin.cons x u : Fin (q + 2) → E) = u := rfl
      have hrem_s (x : E) (i : Fin (q + 1)) :
          (i.succ).removeNth (Fin.cons x u : Fin (q + 2) → E) = Fin.cons x (i.removeNth u) := by
        funext k; cases k using Fin.cases with
        | zero => simp [Fin.removeNth] | succ m => simp [Fin.removeNth, Fin.succ_succAbove_succ]
      simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.cons_zero, hrem0, Fin.val_succ, pow_succ,
        mul_neg_one, Fin.cons_succ, hrem_s]
      have htail :
          (∑ i : Fin (q + 1), -((-1 : ℤ) ^ (i : ℕ)) • D01 (u i) (Fin.cons w (i.removeNth u))) +
            Complex.I • ∑ i : Fin (q + 1), -((-1 : ℤ) ^ (i : ℕ)) •
              D01 (u i) (Fin.cons (Complex.I • w) (i.removeNth u)) = 0 := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        let v' : Fin (q + 1) → E := Fin.cons w (i.removeNth u)
        have hupd : Fin.cons (Complex.I • w) (i.removeNth u) = Function.update v' 0 (L (v' 0)) := by
          ext k; cases k using Fin.cases with | zero => simp [v', L] | succ m => simp [v']
        rw [hupd, show Fin.cons w (i.removeNth u) = v' from rfl,
          (hD01_type (u i)).map_update_apply hL_sq, neg_smul, neg_smul, smul_neg,
          smul_comm Complex.I _ _, smul_smul, Complex.I_mul_I, neg_one_smul, smul_neg,
          _root_.neg_neg, neg_add_cancel]
      have hhead : D01 w u + Complex.I • D01 (Complex.I • w) u = (2 : ℂ) • D01 w u := by
        rw [h01_eq w, ContinuousAlternatingMap.smul_apply, smul_smul, mul_neg, Complex.I_mul_I,
          _root_.neg_neg, one_smul, two_smul]
      rw [smul_add, add_add_add_comm, hhead, htail, add_zero]
  constructor
  · intro h0 w; ext u
    have h1 : (2 : ℂ) • D01 w u = 0 := by simpa [h0] using (hcancel w u).symm
    simp only [D01, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply] at h1
    have h2 : D w u + Complex.I • D (Complex.I • w) u = 0 := by simpa [L, smul_smul] using h1
    have h3 := congrArg (fun y : F ↦ -Complex.I • y) h2
    simp only [smul_add, smul_smul, neg_mul, Complex.I_mul_I, _root_.neg_neg, one_smul,
      smul_zero] at h3
    simpa [neg_smul] using (eq_neg_of_add_eq_zero_left h3).symm
  · intro hC; ext v
    have h0 : D01 = 0 := by
      ext w u; simp only [D01, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply]
      change (2 : ℂ)⁻¹ • (D w u + Complex.I • D (Complex.I • w) u) = 0
      rw [hC w, ContinuousAlternatingMap.smul_apply, smul_smul, Complex.I_mul_I, neg_one_smul,
        add_neg_cancel, smul_zero]
    rw [h0]; simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]

section LocalCLMs

variable (E F) in
private def alternatingDerivationI (p : ℕ) : (E [⋀^Fin p]→L[ℝ] F) →L[ℂ] (E [⋀^Fin p]→L[ℝ] F) :=
  let L : E →L[ℝ] E := Complex.I • ContinuousLinearMap.id ℝ E
  let T_clm := (ContinuousAlternatingMap.fderivCompContinuousLinearMapCLM F
    (ContinuousLinearMap.id ℝ E) (ι := Fin p)).flip L
  { toFun := L.alternatingDerivation, map_add' := fun a b ↦ map_add L.alternatingDerivation a b
    map_smul' := fun c a ↦ map_smul L.alternatingDerivation c a
    cont := by
      rw [show (L.alternatingDerivation : _ → _) = T_clm from funext fun η ↦
        ContinuousLinearMap.alternatingDerivation_eq_fderivCompContinuousLinearMap L η]
      exact T_clm.continuous }

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] in
private lemma continuous_aeval_clm {N : Type*} [TopologicalSpace N] [AddCommGroup N] [Module ℂ N]
    [IsTopologicalAddGroup N] [ContinuousConstSMul ℂ N] (T : N →L[ℂ] N) (g : Polynomial ℂ) :
    Continuous (fun x : N ↦ Polynomial.aeval (T : Module.End ℂ N) g x) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply]; exact hp.add hq
  | monomial n a =>
    have hpow : ∀ k (x : N), (T.toLinearMap ^ k) x = (T^[k]) x := fun k ↦ by
      induction k with
      | zero => intro x; simp
      | succ k ih => intro x; exact (LinearMap.comp_apply _ _ x).trans (ih (T x))
    rw [show (fun x : N ↦ Polynomial.aeval (T : Module.End ℂ N) (Polynomial.monomial n a) x) =
        fun x ↦ a • (T^[n]) x from funext fun x ↦ by
      rw [Polynomial.aeval_monomial]; change (algebraMap ℂ (Module.End ℂ N) a)
        ((T.toLinearMap ^ n) x) = _; rw [Module.algebraMap_end_apply, hpow]]
    exact (T.continuous.iterate n).const_smul a

variable (E F) in
private def typeProjectionPZeroCLM (p : ℕ) : (E [⋀^Fin p]→L[ℝ] F) →L[ℂ] (E [⋀^Fin p]→L[ℝ] F) :=
  let L : E →L[ℝ] E := Complex.I • ContinuousLinearMap.id ℝ E
  { toFun := L.typeProjection p 0, map_add' := fun a b ↦ map_add (L.typeProjection p 0) a b
    map_smul' := fun c a ↦ map_smul (L.typeProjection p 0) c a
    cont := by
      rw [show (L.typeProjection p 0 : (E [⋀^Fin p]→L[ℝ] F) → E [⋀^Fin p]→L[ℝ] F) = fun η ↦
          Polynomial.aeval ((alternatingDerivationI E F p : _ →L[ℂ] _).toLinearMap)
            (ContinuousLinearMap.typePolynomial p p 0) η from funext fun η ↦
        (LinearMap.congr_fun (ContinuousLinearMap.typeProjection_eq_aeval L p 0) η).symm ▸ rfl]
      exact continuous_aeval_clm (alternatingDerivationI E F p) _ }

variable (E F) in
private def toComplexProjCLM (p : ℕ) : (E [⋀^Fin p]→L[ℝ] F) →L[ℂ] (E [⋀^Fin p]→L[ℂ] F) :=
  let P := typeProjectionPZeroCLM E F p
  LinearMap.mkContinuous
    { toFun := fun η ↦ ContinuousAlternatingMap.toComplexOfIsOfType (P η)
        (ContinuousLinearMap.isOfType_typeProjection (fun v ↦ by simp [smul_smul]) (by omega) η)
      map_add' := fun a b ↦ by ext v; exact congrArg (· v) (map_add P a b)
      map_smul' := fun c a ↦ by ext v; exact congrArg (· v) (map_smul P c a) }
    ‖P‖ fun η ↦ (ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦
      (P η).le_opNorm v).trans (P.le_opNorm η)

variable (E F) in
private def restrictScalarsComplexCLM (p : ℕ) :
    (E [⋀^Fin p]→L[ℂ] F) →L[ℂ] (E [⋀^Fin p]→L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := (·.restrictScalars ℝ)
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
    1 fun α ↦ by
      rw [one_mul]; exact ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg _) α.le_opNorm

private lemma differentiableAt_complex_of_real {f : E → F} {z₀ : E}
    (hfR : DifferentiableAt ℝ f z₀) :
    DifferentiableAt ℂ f z₀ ↔
      ∀ w : E, fderiv ℝ f z₀ (Complex.I • w) = Complex.I • fderiv ℝ f z₀ w := by
  refine ⟨fun h w ↦ by rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]; simp, fun hI ↦ ?_⟩
  let Lℂ : E →L[ℂ] F :=
    { toFun := fderiv ℝ f z₀, map_add' := (fderiv ℝ f z₀).map_add, cont := (fderiv ℝ f z₀).cont
      map_smul' := fun c w ↦ by
        change fderiv ℝ f z₀ (c • w) = c • fderiv ℝ f z₀ w
        rw [← Complex.re_smul_add_im_smul c w, map_add, map_smul, map_smul, hI w]
        exact Complex.re_smul_add_im_smul c (fderiv ℝ f z₀ w) }
  exact ⟨Lℂ, hasFDerivAt_iff_isLittleO_nhds_zero.2 <| by
    simpa [Lℂ] using hasFDerivAt_iff_isLittleO_nhds_zero.1 hfR.hasFDerivAt⟩

end LocalCLMs

private lemma inChartAt_isOfType {φ : SmoothForm 𝓘(ℝ, E) M F p}
    (hφ : φ.IsOfType (ofComplexManifold E M) p 0) (x : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x).target) : (RoughForm.inChartAt (I := 𝓘(ℝ, E)) φ.1 x z).IsOfType
      (Complex.I • ContinuousLinearMap.id ℝ E) p 0 := by
  have h := hφ.apply ((extChartAt 𝓘(ℝ, E) x).symm z); rw [toEndomorphism_ofComplexManifold] at h
  have heq : RoughForm.inChartAt (I := 𝓘(ℝ, E)) φ.1 x z =
      (φ.1 ((extChartAt 𝓘(ℝ, E) x).symm z)).compContinuousLinearMap
        (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) z) := by
    ext v; rw [RoughForm.inChartAt_apply]
    exact (ContinuousAlternatingMap.compContinuousLinearMap_apply _ _ _).symm
  rw [heq]; exact h.compContinuousLinearMap fun w ↦
    (mfderivWithin_extChartAt_symm_smul ℝ (𝕜' := ℂ) hz Complex.I w).symm

end ChartDelBar

end ComplexManifold

open ComplexManifold

namespace TauCeti.SmoothForm

/-- Pointwise `∂bar` vanishing on a smooth `(p, 0)`-form at `x` is equivalent to
`ℂ`-differentiability of its preferred-chart coordinate expression at `extChartAt 𝓘(ℝ, E) x x`. -/
theorem IsOfType.delBar_apply_eq_zero_iff_inChartAt {φ : SmoothForm 𝓘(ℝ, E) M F p}
    (hφ : φ.IsOfType (ofComplexManifold E M) p 0) (x : M) :
    ((ofComplexManifold E M).delBar φ).1 x = 0 ↔
      DifferentiableAt ℂ (RoughForm.inChartAt (I := 𝓘(ℝ, E)) φ.1 x) (extChartAt 𝓘(ℝ, E) x x) := by
  set z₀ := extChartAt 𝓘(ℝ, E) x x; set f := RoughForm.inChartAt (I := 𝓘(ℝ, E)) φ.1 x
  have hf_diffR : DifferentiableAt ℝ f z₀ := ((φ.isSmoothForm.contDiffWithinAt_inChartAt_self
    x).differentiableWithinAt (by simp)).differentiableAt (by simp)
  have hD_type : ∀ w : E, (fderiv ℝ f z₀ w).IsOfType (Complex.I • ContinuousLinearMap.id ℝ E) p 0 :=
    fun w ↦ by
      let T_clm : (E [⋀^Fin p]→L[ℝ] F) →L[ℝ] (E [⋀^Fin p]→L[ℝ] F) :=
        (alternatingDerivationI E F p).restrictScalars ℝ
      have heq : (fun z ↦ T_clm (f z)) =ᶠ[𝓝 z₀] fun z ↦ ((p : ℂ) * Complex.I) • f z :=
        (Filter.eventually_of_mem ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x).mem_nhds
          (mem_extChartAt_target (I := 𝓘(ℝ, E)) x)) fun z hz ↦ inChartAt_isOfType hφ x hz).mono
            fun z hz ↦ by simpa [T_clm, alternatingDerivationI] using hz.alternatingDerivation_eq
      have hderiv := ((hf_diffR.hasFDerivAt.const_smul ((p : ℂ) * Complex.I)).congr_of_eventuallyEq
        heq).unique (T_clm.hasFDerivAt.comp z₀ hf_diffR.hasFDerivAt)
      rw [ContinuousAlternatingMap.isOfType_iff]; refine ⟨rfl, ?_⟩
      simpa [T_clm, alternatingDerivationI] using (congrArg (fun L : E →L[ℝ] _ ↦ L w) hderiv).symm
  simp only [hφ.delBar_eq, coe_typeProjection, mextDerivₗ_apply, mextDeriv_def, extDerivWithin,
    toEndomorphism_ofComplexManifold, f, z₀, 𝓘(ℝ, E).range_eq_univ, fderivWithin_univ]
  change (Complex.I • ContinuousLinearMap.id ℝ E).typeProjection p 1
      (ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ f z₀)) = 0 ↔ DifferentiableAt ℂ f z₀
  have hanti := alternatizeUncurryFin_antilinear_eq_zero_iff hD_type
  dsimp only at hanti; rw [antilinear_part_typeProjection_extDeriv_eq hD_type]
  exact hanti.trans (differentiableAt_complex_of_real hf_diffR).symm

/-- **Chart characterization of holomorphic `p`-forms.** On a complex manifold with
finite-dimensional model space `E`, a smooth `(p, 0)`-form `φ` is holomorphic iff its chart
expression `RoughForm.inChart φ.1 e` is `ℂ`-differentiable on `e.target` for every holomorphic
chart `e` of the maximal complex atlas. -/
theorem isHolomorphic_iff_forall_inChart [FiniteDimensional ℂ E]
    (φ : SmoothForm 𝓘(ℝ, E) M F p) :
    φ.IsHolomorphic ↔ φ.IsOfType (ofComplexManifold E M) p 0 ∧
      ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M,
        DifferentiableOn ℂ (RoughForm.inChart (I := 𝓘(ℝ, E)) φ.1 e) e.target := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  refine ⟨fun ⟨htype, hdel⟩ ↦ ⟨htype, fun e he z hz ↦ ?_⟩,
      fun ⟨htype, hall⟩ ↦ ⟨htype, Subtype.ext <| funext fun x ↦ ?_⟩⟩
  · let x := e.symm z; let e' := chartAt E x; let T := e' ∘ e.symm
    have hdiff_x := (htype.delBar_apply_eq_zero_iff_inChartAt x).1 (by rw [hdel]; rfl)
    have he'_mem : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M := IsManifold.chart_mem_maximalAtlas x
    let toR {f} (hf : f ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) :
        f ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M := StructureGroupoid.maximalAtlas_mono
      (contDiffGroupoid_le (by simp)) (IsManifold.maximalAtlas_subset_restrictScalars ℝ hf)
    have hT_open : IsOpen (e.target ∩ e.symm ⁻¹' e'.source) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target e'.open_source
    have hz_mem : z ∈ e.target ∩ e.symm ⁻¹' e'.source := ⟨hz, mem_chart_source E x⟩
    have hT_diff : DifferentiableOn ℂ T (e.target ∩ e.symm ⁻¹' e'.source) :=
      (((contMDiffOn_of_mem_maximalAtlas he'_mem).comp ((contMDiffOn_symm_of_mem_maximalAtlas
        he).mono inter_subset_left) inter_subset_right).contDiffOn).differentiableOn (by simp)
    have hfT_diff : DifferentiableAt ℂ (fderiv ℂ T) z := (((hT_diff.contDiffOn_of_finiteDimensional
      (n := ∞) hT_open).fderiv_of_isOpen hT_open (m := 1) (by simp)).differentiableOn
      (by simp)).differentiableAt (hT_open.mem_nhds hz_mem)
    have hcomp_in : DifferentiableAt ℂ
        (fun w ↦ toComplexProjCLM E F p (RoughForm.inChartAt (I := 𝓘(ℝ, E)) φ.1 x (T w))) z :=
      (toComplexProjCLM E F p).differentiableAt.comp z (hdiff_x.comp z
        ((hT_diff z hz_mem).differentiableAt (hT_open.mem_nhds hz_mem)))
    let pullFn : E → E [⋀^Fin p]→L[ℝ] F := fun w ↦ (restrictScalarsComplexCLM E F p)
      (ContinuousAlternatingMap.compContinuousLinearMapCLM (fderiv ℂ T w)
        (toComplexProjCLM E F p (RoughForm.inChartAt (I := 𝓘(ℝ, E)) φ.1 x (T w))))
    have hC_diff : DifferentiableAt ℂ (fun L : E →L[ℂ] E ↦
        (ContinuousAlternatingMap.compContinuousLinearMapCLM L :
          (E [⋀^Fin p]→L[ℂ] F) →L[ℂ] (E [⋀^Fin p]→L[ℂ] F))) (fderiv ℂ T z) :=
      (ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM ∞).differentiable (by simp) _
    have hpull : DifferentiableAt ℂ pullFn z :=
      (restrictScalarsComplexCLM E F p).differentiableAt.comp z
        ((hC_diff.comp z hfT_diff).clm_apply hcomp_in)
    have heq : RoughForm.inChart (I := 𝓘(ℝ, E)) φ.1 e =ᶠ[𝓝 z] pullFn := by
      filter_upwards [hT_open.mem_nhds hz_mem] with w hw
      rw [RoughForm.inChart_eq_compContinuousLinearMap_of_boundaryless (φ := φ.1)
        (toR he'_mem) (toR he) (by simpa using hw.1) hw.2, RoughForm.inChart_chartAt]
      have htype_Tw := inChartAt_isOfType htype x (by simpa [e'] using e'.map_source hw.2)
      have hfderiv_eq : fderiv ℝ T w = (fderiv ℂ T w).restrictScalars ℝ :=
        ((hT_diff w hw).differentiableAt (hT_open.mem_nhds hw)).hasFDerivAt.restrictScalars ℝ
          |>.fderiv
      have hproj_eq : (toComplexProjCLM E F p (RoughForm.inChartAt (I := 𝓘(ℝ, E)) φ.1 x
          (T w))).restrictScalars ℝ = RoughForm.inChartAt (I := 𝓘(ℝ, E)) φ.1 x (T w) := by
        dsimp only [T, e']; ext v
        simpa [toComplexProjCLM, typeProjectionPZeroCLM] using
          congrArg (· v) htype_Tw.typeProjection_self
      ext v
      change (RoughForm.inChartAt (I := 𝓘(ℝ, E)) φ.1 x (T w)) (fun j ↦ fderiv ℝ T w (v j)) =
        pullFn w v
      rw [← hproj_eq, ContinuousAlternatingMap.coe_restrictScalars, hfderiv_eq]; rfl
    exact (hpull.congr_of_eventuallyEq heq).differentiableWithinAt
  · exact (htype.delBar_apply_eq_zero_iff_inChartAt x).2 <| by
      have h := hall (chartAt E x) (IsManifold.chart_mem_maximalAtlas x)
        (chartAt E x x) (mem_chart_target E x)
      rw [RoughForm.inChart_chartAt] at h
      convert h.differentiableAt ((chartAt E x).open_target.mem_nhds (mem_chart_target E x))
      simp [extChartAt]

end TauCeti.SmoothForm

end HolomorphicManifold
