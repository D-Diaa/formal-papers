/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.Geodesic
public import PaperLib.Geometry.PseudoRiemannian.SymmetricTensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.NondegenerateMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Killing Tensors and Geodesic Polynomial First Integrals

Intrinsic theory of Killing tensors of arbitrary rank `m : ℕ`, geodesic polynomial conservation
laws, low-rank characterizations, collineation constructions, and 4D Minkowski witnesses on smooth
pseudo-Riemannian manifolds `(M, g)` of arbitrary signature, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PseudoRiemannian.symmetrizedCovDeriv`, `symmetrizedCovDeriv_eq_zero_iff_apply_self`,
  `IsKillingTensor`, `killingTensorSubmodule`: Killing tensors `∇_{(a} K_{b_1 ... b_m)} = 0`.
- `PseudoRiemannian.IsKillingTensor.symMul`, `IsKillingTensor.symMulPow`,
  `isKillingTensor_metricSymTensor`: algebraic closure under symmetrized products and metric
  witness.
- `PseudoRiemannian.hasDerivWithinAt_apply_curveVelocityWithin_of_isPseudoGeodesicCurveOn`,
  `IsKillingTensor.hasDerivWithinAt_apply_curveVelocityWithin_eq_zero`,
  `IsKillingTensor.apply_curveVelocityWithin_const_of_isPseudoGeodesicCurveOn`: geodesic polynomial
  conservation law.
- `PseudoRiemannian.isKillingTensor_ofVectorField_iff`, `isKillingTensor_ofSymBilin_iff`,
  `isKillingTensor_ofSymBilin_iff_apply_self`, `covDeriv_symCovDerivForm_diag`,
  `isKillingTensor_symCovDerivForm_of_affineCollineation`,
  `isKillingTensor_symCovDerivForm_add_of_conformal_projective`,
  `symCovDerivForm_smul_of_isKillingField`, `isKillingField_lorentzGrad_of_hessian_eq_zero`,
  `isKillingTensor_symCovDerivForm_smul_of_hessian_eq_zero`: degree bridges and constructions.
- `PseudoRiemannian.minkowskiBoostField`, `minkowskiBoostKillingTensor`,
  `mem_killingTensorSubmodule_minkowskiBoostKillingTensor`,
  `not_isKillingTensor_minkowskiTimeScaledMetric`: 4D Minkowski spacetime witnesses.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

namespace PseudoRiemannian

/-! ### 5. Symmetrized Covariant Derivative and Killing Tensors -/

section KillingDef

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

private lemma update_succ_perm {m : ℕ} [DecidableEq (Fin (m + 1))] {V : Type*}
    (v : Fin (m + 1) → V) (k : Fin (m + 1)) (σ : Equiv.Perm (Fin (m + 1))) (w : V) :
    (σ.symm k = 0 ∧ (fun i : Fin m ↦ Function.update v k w (σ i.succ)) =
        fun i ↦ v (σ i.succ)) ∨
      ∃ i₀ : Fin m, σ.symm k = i₀.succ ∧
        Function.update v k w (σ 0) = v (σ 0) ∧
        (fun i : Fin m ↦ Function.update v k w (σ i.succ)) =
          Function.update (fun i ↦ v (σ i.succ)) i₀ w := by
  rcases Fin.eq_zero_or_eq_succ (σ.symm k) with h0 | ⟨i₀, hi₀⟩
  · refine Or.inl ⟨h0, funext fun i ↦ ?_⟩
    have hne : σ i.succ ≠ k := fun heq ↦ Fin.succ_ne_zero i ((σ.eq_symm_apply.mpr heq).trans h0)
    simp [hne]
  · refine Or.inr ⟨i₀, hi₀, ?_, funext fun i ↦ ?_⟩
    · have h0 : σ 0 ≠ k := fun heq ↦ Fin.succ_ne_zero i₀ ((σ.eq_symm_apply.mpr heq).trans hi₀).symm
      simp [h0]
    · by_cases hi : i = i₀
      · subst hi
        have hk : σ i.succ = k := by rw [← hi₀, σ.apply_symm_apply]
        rw [Function.update_self, hk, Function.update_self]
      · have hne : σ i.succ ≠ k := fun heq ↦ hi <|
          Fin.succ_injective m ((σ.eq_symm_apply.mpr heq).trans hi₀)
        simp [hi, hne]

/-- The **symmetrized covariant derivative** `(∇ K)_sym` of a smooth symmetric `(0, m)` tensor
field `K` at `x : M`, as a symmetric `(m + 1)`-linear continuous form on `T_x M`. -/
def symmetrizedCovDeriv {m : ℕ}
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (K : SmoothSymTensorField I M m) (x : M) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) ↦ TangentSpace I x) ℝ :=
  let M_map : _root_.MultilinearMap (RingHom.id ℝ)
      (fun _ : Fin (m + 1) ↦ TangentSpace I x) ℝ :=
    { toFun := fun v ↦ (1 / ((m + 1).factorial : ℝ)) *
        ∑ σ : Equiv.Perm (Fin (m + 1)),
          covDeriv cov K x (v (σ 0)) (fun i ↦ v (σ i.succ))
      map_update_add' := fun v k a b ↦ by
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rcases update_succ_perm v k σ (a + b) with ⟨h0, h1⟩ | ⟨i₀, hi₀, h0, h1⟩
        · have h_a := (update_succ_perm v k σ a).resolve_right
            (fun ⟨i, hi, _⟩ ↦ Fin.succ_ne_zero i (hi.symm.trans h0))
          have h_b := (update_succ_perm v k σ b).resolve_right
            (fun ⟨i, hi, _⟩ ↦ Fin.succ_ne_zero i (hi.symm.trans h0))
          have hk : σ 0 = k := by rw [← h0, σ.apply_symm_apply]
          rw [h1, h_a.2, h_b.2, hk, Function.update_self, Function.update_self,
            Function.update_self, covDeriv_add_dir, _root_.add_apply]
        · have h_a := (update_succ_perm v k σ a).resolve_left
            (fun ⟨h, _⟩ ↦ Fin.succ_ne_zero i₀ (hi₀.symm.trans h))
          have h_b := (update_succ_perm v k σ b).resolve_left
            (fun ⟨h, _⟩ ↦ Fin.succ_ne_zero i₀ (hi₀.symm.trans h))
          obtain ⟨j₀, hj₀, h0a, h1a⟩ := h_a
          obtain ⟨l₀, hl₀, h0b, h1b⟩ := h_b
          have hj : j₀ = i₀ := Fin.succ_injective m (hj₀.symm.trans hi₀)
          have hl : l₀ = i₀ := Fin.succ_injective m (hl₀.symm.trans hi₀)
          rw [h0, h1, h0a, h1a, h0b, h1b, hj, hl, (covDeriv cov K x (v (σ 0))).map_update_add]
      map_update_smul' := fun v k r a ↦ by
        rw [RingHom.id_apply, smul_eq_mul, mul_left_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rcases update_succ_perm v k σ (r • a) with ⟨h0, h1⟩ | ⟨i₀, hi₀, h0, h1⟩
        · have h_a := (update_succ_perm v k σ a).resolve_right
            (fun ⟨i, hi, _⟩ ↦ Fin.succ_ne_zero i (hi.symm.trans h0))
          have hk : σ 0 = k := by rw [← h0, σ.apply_symm_apply]
          rw [h1, h_a.2, hk, Function.update_self, Function.update_self, covDeriv_smul_dir,
            _root_.smul_apply, smul_eq_mul]
        · have h_a := (update_succ_perm v k σ a).resolve_left
            (fun ⟨h, _⟩ ↦ Fin.succ_ne_zero i₀ (hi₀.symm.trans h))
          obtain ⟨j₀, hj₀, h0a, h1a⟩ := h_a
          have hj : j₀ = i₀ := Fin.succ_injective m (hj₀.symm.trans hi₀)
          rw [h0, h1, h0a, h1a, hj, (covDeriv cov K x (v (σ 0))).map_update_smul, smul_eq_mul] }
  { M_map with cont := M_map.continuous_of_finiteDimensional }

/-- Definitional unfolding of `symmetrizedCovDeriv`. -/
theorem symmetrizedCovDeriv_def {m : ℕ}
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (K : SmoothSymTensorField I M m) (x : M) (v : Fin (m + 1) → TangentSpace I x) :
    symmetrizedCovDeriv cov K x v = (1 / ((m + 1).factorial : ℝ)) *
      ∑ σ : Equiv.Perm (Fin (m + 1)),
        covDeriv cov K x (v (σ 0)) (fun i ↦ v (σ i.succ)) := by rfl

/-- Pointwise evaluation of `symmetrizedCovDeriv`. -/
@[simp, grind =]
theorem symmetrizedCovDeriv_apply {m : ℕ}
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (K : SmoothSymTensorField I M m) (x : M) (v : Fin (m + 1) → TangentSpace I x) :
    symmetrizedCovDeriv cov K x v = (1 / ((m + 1).factorial : ℝ)) *
      ∑ σ : Equiv.Perm (Fin (m + 1)),
        covDeriv cov K x (v (σ 0)) (fun i ↦ v (σ i.succ)) := by rfl

/-- Total symmetry of `symmetrizedCovDeriv cov K x`. -/
theorem symmetrizedCovDeriv_symm {m : ℕ}
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (K : SmoothSymTensorField I M m) (x : M) (τ : Equiv.Perm (Fin (m + 1)))
    (v : Fin (m + 1) → TangentSpace I x) :
    symmetrizedCovDeriv cov K x (v ∘ τ) = symmetrizedCovDeriv cov K x v := by
  simp only [symmetrizedCovDeriv_apply]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ)
    (fun σ ↦ covDeriv cov K x (v (σ 0)) (fun i ↦ v (σ i.succ)))

/-- Diagonal evaluation of `symmetrizedCovDeriv`: `(∇ K)_sym(u, ..., u) = (∇_u K)(u, ..., u)`. -/
theorem symmetrizedCovDeriv_apply_diag {m : ℕ}
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (K : SmoothSymTensorField I M m) (x : M) (u : TangentSpace I x) :
    symmetrizedCovDeriv cov K x (fun _ ↦ u) = covDeriv cov K x u (fun _ ↦ u) := by
  rw [symmetrizedCovDeriv_apply, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, one_div,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

/-- **Diagonal polarization criterion for `symmetrizedCovDeriv`**: `symmetrizedCovDeriv cov K x = 0`
iff `(∇_u K)(u, ..., u) = 0` for every tangent vector `u ∈ T_x M`. -/
theorem symmetrizedCovDeriv_eq_zero_iff_apply_self {m : ℕ}
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    (K : SmoothSymTensorField I M m) (x : M) :
    symmetrizedCovDeriv cov K x = 0 ↔
      ∀ u : TangentSpace I x, covDeriv cov K x u (fun _ ↦ u) = 0 := by
  rw [symmetric_continuousMultilinearMap_eq_zero_iff_apply_self _
    (symmetrizedCovDeriv_symm cov K x)]
  simp only [symmetrizedCovDeriv_apply_diag]

/-- A smooth totally symmetric `(0, m)` tensor field `K` is a **Killing tensor** for the
pseudo-Riemannian metric `g` if its symmetrized Levi-Civita covariant derivative vanishes
everywhere: `∇_{(a} K_{b_1 ... b_m)} = 0`. -/
def IsKillingTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {m : ℕ}
    (K : SmoothSymTensorField I M m) : Prop :=
  ∀ x : M, symmetrizedCovDeriv g.leviCivitaConnection K x = 0

/-- Definitional unfolding of `IsKillingTensor`. -/
theorem isKillingTensor_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {m : ℕ}
    (K : SmoothSymTensorField I M m) :
    IsKillingTensor g K ↔ ∀ x : M, symmetrizedCovDeriv g.leviCivitaConnection K x = 0 :=
  Iff.rfl

/-- Characterization of `IsKillingTensor`. -/
@[simp, grind =]
theorem isKillingTensor_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {m : ℕ}
    (K : SmoothSymTensorField I M m) :
    IsKillingTensor g K ↔ ∀ x : M, symmetrizedCovDeriv g.leviCivitaConnection K x = 0 :=
  Iff.rfl

/-- **Diagonal characterization of Killing tensors**: `K` is a Killing tensor of `g` iff
`(∇_u K)(u, ..., u) = 0` for all `x ∈ M` and `u ∈ T_x M`. -/
theorem isKillingTensor_iff_apply_self (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {m : ℕ} (K : SmoothSymTensorField I M m) :
    IsKillingTensor g K ↔
      ∀ (x : M) (u : TangentSpace I x),
        covDeriv g.leviCivitaConnection K x u (fun _ ↦ u) = 0 := by
  simp_rw [isKillingTensor_iff, symmetrizedCovDeriv_eq_zero_iff_apply_self]

/-- The zero tensor field of rank `m` is a Killing tensor. -/
theorem isKillingTensor_zero (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (m : ℕ) :
    IsKillingTensor g (0 : SmoothSymTensorField I M m) := by
  rw [isKillingTensor_iff_apply_self]; intro x u; simp

/-- Sum of two Killing tensors of rank `m` is a Killing tensor. -/
theorem IsKillingTensor.add {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {m : ℕ}
    {K₁ K₂ : SmoothSymTensorField I M m} (h₁ : IsKillingTensor g K₁)
    (h₂ : IsKillingTensor g K₂) : IsKillingTensor g (K₁ + K₂) := by
  rw [isKillingTensor_iff_apply_self] at h₁ h₂ ⊢
  intro x u; rw [covDeriv_add, _root_.add_apply, h₁ x u, h₂ x u, add_zero]

/-- Real scalar multiple of a Killing tensor is a Killing tensor. -/
theorem IsKillingTensor.smul {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {m : ℕ}
    (c : ℝ) {K : SmoothSymTensorField I M m} (h : IsKillingTensor g K) :
    IsKillingTensor g (c • K) := by
  rw [isKillingTensor_iff_apply_self] at h ⊢
  intro x u; rw [covDeriv_smul, _root_.smul_apply, smul_eq_mul, h x u, mul_zero]

/-- The real vector subspace of Killing tensors of rank `m` on `(M, g)`. -/
def killingTensorSubmodule (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (m : ℕ) :
    Submodule ℝ (SmoothSymTensorField I M m) where
  carrier := {K | IsKillingTensor g K}
  zero_mem' := isKillingTensor_zero g m
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ h := h.smul c

/-- Carrier set of `killingTensorSubmodule`. -/
theorem killingTensorSubmodule_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (m : ℕ) :
    (killingTensorSubmodule g m : Set (SmoothSymTensorField I M m)) =
      {K | IsKillingTensor g K} := by rfl

/-- Membership in `killingTensorSubmodule` iff `IsKillingTensor`. -/
@[simp, grind =]
theorem mem_killingTensorSubmodule_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {m : ℕ} (K : SmoothSymTensorField I M m) :
    K ∈ killingTensorSubmodule g m ↔ IsKillingTensor g K := by rfl

end KillingDef

/-! ### 6. Closure, Metric Witness, and Geodesic Conservation -/

section ClosureAndGeodesics

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- **Algebraic closure of Killing tensors**: the symmetrized product `K₁ ⊙ K₂` of two Killing
tensors is a Killing tensor. -/
theorem IsKillingTensor.symMul {m₁ m₂ : ℕ} {K₁ : SmoothSymTensorField I M m₁}
    {K₂ : SmoothSymTensorField I M m₂} (h₁ : IsKillingTensor g K₁)
    (h₂ : IsKillingTensor g K₂) : IsKillingTensor g (K₁.symMul K₂) := by
  rw [isKillingTensor_iff_apply_self] at h₁ h₂ ⊢
  intro x u; rw [covDeriv_symMul_diag, h₁ x u, h₂ x u]; ring

/-- The `m`-fold symmetrized power of a rank-`1` Killing tensor is a rank-`m` Killing tensor. -/
theorem IsKillingTensor.symMulPow {K : SmoothSymTensorField I M 1} (hK : IsKillingTensor g K)
    (m : ℕ) : IsKillingTensor g (K.symMulPow m) := by
  induction m with
  | zero =>
    rw [SmoothSymTensorField.symMulPow_zero, isKillingTensor_iff_apply_self]; intro x u; simp
  | succ m ih =>
    rw [SmoothSymTensorField.symMulPow_succ]
    exact ih.symMul hK

/-- The metric `g` itself is a rank-`2` Killing tensor (`∇g = 0`). -/
theorem isKillingTensor_metricSymTensor
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsKillingTensor g (SmoothSymTensorField.metricSymTensor g) := by
  rw [isKillingTensor_iff_apply_self]
  intro x u
  let U := FiberBundle.extend E u
  have hU : MDiffAt (T% U) x := mdifferentiableAt_extend I E u
  have hev := covDeriv_apply g.leviCivitaConnection (SmoothSymTensorField.metricSymTensor g) x u
    (W := fun _ ↦ U) (fun _ ↦ hU)
  have hfun : (fun y ↦ SmoothSymTensorField.metricSymTensor g y (fun _ ↦ U y)) =
      fun y ↦ g y (U y) (U y) :=
    funext fun y ↦ SmoothSymTensorField.metricSymTensor_apply g y (fun _ ↦ U y)
  have hm := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hU hU u
  simp only [U, extend_apply_self] at hev hm
  rw [hev, hfun, hm, Fin.sum_univ_two]
  simp only [SmoothSymTensorField.metricSymTensor_apply, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  ring

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private lemma eval_sum_smul {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {m : ℕ} {ι : Type*} [Fintype ι]
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ V) ℝ)
    (c : Fin m → ι → ℝ) (F : Fin m → ι → V) :
    L (fun i ↦ ∑ k, c i k • F i k) =
      ∑ α : Fin m → ι, (∏ i : Fin m, c i (α i)) * L (fun i ↦ F i (α i)) := by
  classical
  rw [L.map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [L.map_smul_univ, smul_eq_mul]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private lemma eval_update_sum_smul {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {m : ℕ} {ι : Type*} [Fintype ι]
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ V) ℝ)
    (c : Fin m → ι → ℝ) (F : ι → V) (i : Fin m) (d : ι → ℝ) (G : ι → V) :
    L (Function.update (fun j ↦ ∑ k, c j k • F k) i (∑ k, d k • G k)) =
      ∑ α : Fin m → ι, d (α i) * (∏ j ∈ Finset.univ.erase i, c j (α j)) *
        L (Function.update (fun j ↦ F (α j)) i (G (α i))) := by
  classical
  have hupd : Function.update (fun j ↦ ∑ k, c j k • F k) i (∑ k, d k • G k) =
      fun j ↦ ∑ k, (if j = i then d k else c j k) • (if j = i then G k else F k) := by
    ext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [hupd, eval_sum_smul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hprod : ∏ j ∈ Finset.univ.erase i, (if j = i then d (α j) else c j (α j)) =
      ∏ j ∈ Finset.univ.erase i, c j (α j) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  have harg : (fun j ↦ if j = i then G (α j) else F (α j)) =
      Function.update (fun j ↦ F (α j)) i (G (α i)) := by
    ext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  simp only [↓reduceIte, hprod, harg]

private lemma hasDerivWithinAt_finset_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) {u : Set ℝ} {t : ℝ} (hf : ∀ i ∈ s, DifferentiableWithinAt ℝ (f i) u t) :
    HasDerivWithinAt (fun r ↦ ∏ i ∈ s, f i r)
      (∑ i ∈ s, derivWithin (f i) u t * ∏ j ∈ s.erase i, f j t) u t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivWithinAt_const t u (1 : ℝ)
  | @insert a s ha ih =>
    have ih' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfa := (hf a (Finset.mem_insert_self a s)).hasDerivWithinAt
    have hfun : (fun r ↦ ∏ i ∈ insert a s, f i r) = fun r ↦ f a r * ∏ i ∈ s, f i r := by
      funext r; exact Finset.prod_insert ha
    refine hfun ▸ (hfa.mul ih').congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    have hrest : ∑ i ∈ s, derivWithin (f i) u t * ∏ j ∈ (insert a s).erase i, f j t =
        ∑ i ∈ s, f a t * (derivWithin (f i) u t * ∏ j ∈ s.erase i, f j t) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne,
        Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
      ring
    rw [hrest]

/-- Along any geodesic `γ` of `g` on `s`, the derivative within `s` of
`t ↦ K_{γ(t)}(γ'(t), ..., γ'(t))` is `(∇_{γ'(t)} K)(γ'(t), ..., γ'(t))`. -/
theorem hasDerivWithinAt_apply_curveVelocityWithin_of_isPseudoGeodesicCurveOn {m : ℕ}
    (K : SmoothSymTensorField I M m) {γ : ℝ → M} {s : Set ℝ}
    (hγ : g.IsPseudoGeodesicCurveOn γ s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun r ↦ K (γ r) (fun _ ↦ curveVelocityWithin I γ s r))
      (covDeriv g.leviCivitaConnection K (γ t) (curveVelocityWithin I γ s t)
        (fun _ ↦ curveVelocityWithin I γ s t)) s t := by
  classical
  set cov := g.leviCivitaConnection
  set V : ∀ r, TangentSpace I (γ r) := curveVelocityWithin I γ s
  let x₀ := γ t
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  let b := Module.finBasis ℝ E
  let d := Module.finrank ℝ E
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  obtain ⟨F, hF, hFeq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b hx₀
  have hγd : MDifferentiableOn 𝓘(ℝ, ℝ) I γ s := hγ.mdifferentiableOn
  have hVcoord : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V x₀) s t :=
    differentiableWithinAt_sectionCoord_curveVelocityWithin γ hγ.uniqueDiffOn hγ.contMDiffOn ht hx₀
  let a : Fin d → ℝ → ℝ := fun k r ↦ b.coord k (sectionCoord ℝ (F := E) γ V x₀ r)
  have ha (k : Fin d) : DifferentiableWithinAt ℝ (a k) s t :=
    (b.coord k).toContinuousLinearMap.differentiableAt.comp_differentiableWithinAt t hVcoord
  have hnear_base : ∀ᶠ r in 𝓝[s] t, γ r ∈ e.baseSet :=
    (hγd t ht).continuousWithinAt.preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds hx₀)
  have hnear_F : ∀ᶠ r in 𝓝[s] t, ∀ k : Fin d, F k (γ r) = e.localFrame b k (γ r) :=
    Filter.eventually_all.2 fun k ↦ (hγd t ht).continuousWithinAt.eventually (hFeq k)
  have hV_ev : V =ᶠ[𝓝[s] t] fun r ↦ ∑ k : Fin d, a k r • F k (γ r) := by
    filter_upwards [hnear_base, hnear_F] with r hrb hrF
    refine (b.eq_sum_repr_continuousLinearMapAt_smul_localFrame hrb (V r)).trans
      (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [hrF k, ← b.coord_apply, ← sectionCoord_apply]
  have hVt : V t = ∑ k : Fin d, a k t • F k x₀ := hV_ev.self_of_nhdsWithin ht
  have ha_coeff (k : Fin d) : a k t = e.localFrameCoeff I b k x₀ (V t) := by
    have hcoeff := e.localFrameCoeff_apply_of_mem_baseSet (I := I) b hx₀
      (FiberBundle.extend E (V t : TangentSpace I x₀)) k
    rw [FiberBundle.extend_apply_self] at hcoeff
    rw [hcoeff]
    simp [a, sectionCoord_apply, b.coord_apply, Bundle.Trivialization.basisAt,
      e.linearMapAt_def_of_mem (R := ℝ) hx₀, e, x₀]
  have hK_ev : (fun r ↦ K (γ r) (fun _ ↦ V r)) =ᶠ[𝓝[s] t]
      fun r ↦ ∑ α : Fin m → Fin d,
        (∏ i : Fin m, a (α i) r) * K (γ r) (fun i ↦ F (α i) (γ r)) := by
    filter_upwards [hV_ev] with r hr
    rw [show (fun (_ : Fin m) ↦ V r) = fun _ ↦ ∑ k, a k r • F k (γ r) from funext fun _ ↦ hr,
      eval_sum_smul (L := K (γ r)) (c := fun _ k ↦ a k r) (F := fun _ k ↦ F k (γ r))]
  have hderiv_K : HasDerivWithinAt (fun r ↦ K (γ r) (fun _ ↦ V r))
      (∑ α : Fin m → Fin d,
        ((∑ i : Fin m, derivWithin (a (α i)) s t * ∏ j ∈ Finset.univ.erase i, a (α j) t) *
            K x₀ (fun i ↦ F (α i) x₀) +
          (∏ i : Fin m, a (α i) t) *
            mvfderiv I (fun y ↦ K y (fun i ↦ F (α i) y)) x₀ (V t))) s t := by
    refine (HasDerivWithinAt.fun_sum fun α _ ↦ ?_).congr_of_eventuallyEq hK_ev
      (hK_ev.self_of_nhdsWithin ht)
    have hprod := hasDerivWithinAt_finset_prod_real Finset.univ (fun i r ↦ a (α i) r)
      fun i _ ↦ ha (α i)
    have hKF :=
      (K.contMDiff (X := fun i ↦ F (α i)) (fun i ↦ hF (α i)) (γ t)).mdifferentiableAt (by simp)
    exact hprod.mul (hasDerivWithinAt_comp_curve hKF
      (hasMFDerivWithinAt_curveVelocityWithin (hγd t ht)))
  have hFcoord (k : Fin d) : DifferentiableWithinAt ℝ
      (sectionCoord ℝ (F := E) γ (fun r ↦ F k (γ r)) x₀) s t :=
    differentiableWithinAt_sectionCoord γ (fun r ↦ F k (γ r))
      (((hF k x₀).mdifferentiableAt (by simp)).comp_mdifferentiableWithinAt t (hγd t ht)) hx₀
  have haFcoord (k : Fin d) : DifferentiableWithinAt ℝ
      (sectionCoord ℝ (F := E) γ (fun r ↦ a k r • F k (γ r)) x₀) s t := by
    rw [sectionCoord_fun_smul]; exact (ha k).smul (hFcoord k)
  have hda_sum : ∑ k : Fin d, derivWithin (a k) s t • F k x₀ =
      -∑ k : Fin d, a k t • cov (F k) x₀ (V t) := by
    have h0_V : cov.alongCurveWithin γ V s t = 0 := by
      rw [← accelerationWithin_def, hγ.accelerationWithin_eq_zero t ht]
    have hsum_along : ∑ k : Fin d,
        cov.alongCurveWithin γ (fun r ↦ a k r • F k (γ r)) s t = 0 :=
      (alongCurveWithin_sum cov γ Finset.univ (fun (k : Fin d) r ↦ a k r • F k (γ r))
        (fun k _ ↦ haFcoord k)).symm.trans
        ((alongCurveWithin_congr cov γ V hV_ev hVt).symm.trans h0_V)
    have h2 : ∑ k : Fin d, (derivWithin (a k) s t • F k x₀ + a k t • cov (F k) x₀ (V t)) = 0 := by
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).symm.trans hsum_along
      rw [alongCurveWithin_smul cov γ _ (a k) s (ha k) (hFcoord k),
        alongCurveWithin_pullback_curveVelocityWithin cov γ (F k) (hγ.uniqueDiffOn t ht)
          (hγd t ht) ((hF k x₀).mdifferentiableAt (by simp))]
    rw [Finset.sum_add_distrib] at h2
    exact eq_neg_of_add_eq_zero_left h2
  have hpart1 :
      ∑ α : Fin m → Fin d,
        (∑ i : Fin m, derivWithin (a (α i)) s t * ∏ j ∈ Finset.univ.erase i, a (α j) t) *
          K x₀ (fun i ↦ F (α i) x₀) =
      -∑ α : Fin m → Fin d, (∏ i : Fin m, a (α i) t) *
        ∑ i : Fin m, K x₀ (Function.update (fun j ↦ F (α j) x₀) i (cov (F (α i)) x₀ (V t))) := by
    have hA : ∑ α : Fin m → Fin d,
        (∑ i : Fin m, derivWithin (a (α i)) s t * ∏ j ∈ Finset.univ.erase i, a (α j) t) *
          K x₀ (fun i ↦ F (α i) x₀) =
        ∑ i : Fin m, K x₀ (Function.update (fun _ ↦ V t) i
          (∑ k : Fin d, derivWithin (a k) s t • F k x₀)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hVt, eval_update_sum_smul (K x₀) (fun _ k ↦ a k t) (fun k ↦ F k x₀) i
        (fun k ↦ derivWithin (a k) s t) (fun k ↦ F k x₀)]
      simp only [Function.update_eq_self]
    have hB : ∑ i : Fin m, K x₀ (Function.update (fun _ ↦ V t) i
        (-∑ k : Fin d, a k t • cov (F k) x₀ (V t))) =
        -∑ α : Fin m → Fin d, (∏ i : Fin m, a (α i) t) *
          ∑ i : Fin m,
            K x₀ (Function.update (fun j ↦ F (α j) x₀) i (cov (F (α i)) x₀ (V t))) := by
      have hneg_upd (i : Fin m) :
          K x₀ (Function.update (fun _ ↦ V t) i (-∑ k, a k t • cov (F k) x₀ (V t))) =
            -K x₀ (Function.update (fun _ ↦ V t) i (∑ k, a k t • cov (F k) x₀ (V t))) := by
        simpa [neg_one_smul] using (K x₀).map_update_smul (fun _ ↦ V t) i (-1 : ℝ)
          (∑ k, a k t • cov (F k) x₀ (V t))
      simp_rw [hneg_upd, Finset.sum_neg_distrib]
      congr 1
      have hC : ∀ i : Fin m,
          K x₀ (Function.update (fun _ ↦ V t) i (∑ k, a k t • cov (F k) x₀ (V t))) =
            ∑ α : Fin m → Fin d, (∏ j : Fin m, a (α j) t) *
              K x₀ (Function.update (fun j ↦ F (α j) x₀) i (cov (F (α i)) x₀ (V t))) := by
        intro i
        rw [show (fun _ : Fin m ↦ V t) = fun _ ↦ ∑ k, a k t • F k x₀ from funext fun _ ↦ hVt,
          eval_update_sum_smul (K x₀) (fun _ k ↦ a k t) (fun k ↦ F k x₀) i
            (fun k ↦ a k t) (fun k ↦ cov (F k) x₀ (V t))]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.mul_prod_erase Finset.univ (fun j ↦ a (α j) t) (Finset.mem_univ i)]
      simp_rw [hC, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hA, hda_sum, hB]
  refine hderiv_K.congr_deriv ?_
  rw [Finset.sum_add_distrib, hpart1, neg_add_eq_sub, sub_eq_add_neg]
  rw [covDeriv_eq_sum_localFrameCoeff cov K x₀ (V t) e b hx₀ hF hFeq (fun _ ↦ V t)]
  simp_rw [← ha_coeff, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Along a geodesic `γ` of `g` on `s`, the polynomial evaluation
`t ↦ K_{γ(t)}(γ'(t), ..., γ'(t))` of a Killing tensor `K` has zero within-set derivative at
every parameter in `s`. -/
theorem IsKillingTensor.hasDerivWithinAt_apply_curveVelocityWithin_eq_zero {m : ℕ}
    {K : SmoothSymTensorField I M m} (hK : IsKillingTensor g K)
    {γ : ℝ → M} {s : Set ℝ} (hγ : g.IsPseudoGeodesicCurveOn γ s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun r ↦ K (γ r) (fun _ ↦ curveVelocityWithin I γ s r)) 0 s t := by
  have hdiag := (isKillingTensor_iff_apply_self g K).1 hK (γ t) (curveVelocityWithin I γ s t)
  simpa only [hdiag] using
    hasDerivWithinAt_apply_curveVelocityWithin_of_isPseudoGeodesicCurveOn K hγ ht

/-- **Geodesic conservation law for Killing tensors**: if `K` is a Killing tensor of `(M, g)`
and `γ` is a geodesic of `g` on a preconnected parameter set `s`, then
`t ↦ K_{γ(t)}(γ'(t), ..., γ'(t))` is constant on `s`. -/
theorem IsKillingTensor.apply_curveVelocityWithin_const_of_isPseudoGeodesicCurveOn {m : ℕ}
    {K : SmoothSymTensorField I M m} (hK : IsKillingTensor g K)
    {γ : ℝ → M} {s : Set ℝ} (hγ : g.IsPseudoGeodesicCurveOn γ s)
    (hconn : IsPreconnected s) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    K (γ a) (fun _ ↦ curveVelocityWithin I γ s a) =
      K (γ b) (fun _ ↦ curveVelocityWithin I γ s b) :=
  IsPreconnected.eq_of_hasDerivWithinAt_zero hconn
    (fun _ ht ↦ hK.hasDerivWithinAt_apply_curveVelocityWithin_eq_zero hγ ht) ha hb

end ClosureAndGeodesics

/-! ### 7. Degree `1` and `2` Bridges and Reducible Constructions -/

section DegreeBridgesAndConstructions

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

omit [T2Space M] in
private lemma isKillingField_iff_apply_self
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : Π y : M, TangentSpace I y) :
    g.IsKillingField g.leviCivitaConnection V ↔
      ∀ (x : M) (v : TangentSpace I x), g x (g.leviCivitaConnection V x v) v = 0 := by
  rw [g.isKillingField_iff_apply]
  refine ⟨fun h x v ↦ ?_, fun h x v w ↦ ?_⟩
  · have hd := h x v v
    rw [g.apply_comm x v (g.leviCivitaConnection V x v)] at hd
    linarith
  · have hd := h x (v + w)
    simp only [map_add, _root_.add_apply, h] at hd
    rw [g.apply_comm x (g.leviCivitaConnection V x w) v] at hd
    linarith

/-- **Rank-1 Killing tensor bridge**: the lowered 1-form of a smooth vector field `V` is a
Killing tensor iff `V` is a Killing vector field of `g`. -/
theorem isKillingTensor_ofVectorField_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V)) :
    IsKillingTensor g (SmoothSymTensorField.ofVectorField g V hV) ↔
      g.IsKillingField g.leviCivitaConnection V := by
  rw [isKillingTensor_iff_apply_self, isKillingField_iff_apply_self]
  simp only [covDeriv_ofVectorField_diag]

/-- **Rank-2 Killing tensor diagonal characterization**: `ofSymBilin B` is a Killing tensor iff
`(∇_u B)(u, u) = 0` for all `x ∈ M` and `u ∈ T_x M`. -/
theorem isKillingTensor_ofSymBilin_iff_apply_self
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hsym : ∀ x u v, B x u v = B x v u)
    (hB : ∀ X Y : Π y : M, TangentSpace I y, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
      ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ B y (X y) (Y y))) :
    IsKillingTensor g (SmoothSymTensorField.ofSymBilin B hsym hB) ↔
      ∀ (x : M) (u : TangentSpace I x),
        g.leviCivitaConnection.derivBilinearTensor B x u u u = 0 := by
  rw [isKillingTensor_iff_apply_self]
  simp only [covDeriv_ofSymBilin_eq_derivBilinearTensor]

/-- **Rank-2 Killing tensor cyclic characterization**: `ofSymBilin B` is a Killing tensor iff
`(∇_u B)(v, w) + (∇_v B)(w, u) + (∇_w B)(u, v) = 0` for all `x ∈ M` and `u, v, w ∈ T_x M`. -/
theorem isKillingTensor_ofSymBilin_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hsym : ∀ x u v, B x u v = B x v u)
    (hB : ∀ X Y : Π y : M, TangentSpace I y, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
      ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ B y (X y) (Y y))) :
    IsKillingTensor g (SmoothSymTensorField.ofSymBilin B hsym hB) ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        g.leviCivitaConnection.derivBilinearTensor B x u v w +
          g.leviCivitaConnection.derivBilinearTensor B x v w u +
          g.leviCivitaConnection.derivBilinearTensor B x w u v = 0 := by
  let K := SmoothSymTensorField.ofSymBilin B hsym hB
  let D := g.leviCivitaConnection.derivBilinearTensor B
  have hcyc (x : M) (u v w : TangentSpace I x) :
      symmetrizedCovDeriv g.leviCivitaConnection K x ![u, v, w] =
        (1 / 3 : ℝ) * (D x u v w + D x v w u + D x w u v) := by
    have hperm : ∀ σ : Equiv.Perm (Fin 3),
        covDeriv g.leviCivitaConnection K x (![u, v, w] (σ 0))
            (fun i ↦ ![u, v, w] (σ i.succ)) =
          D x (![u, v, w] (σ 1)) (![u, v, w] (σ 2)) (![u, v, w] (σ 0)) := fun σ ↦ by
      rw [covDeriv_ofSymBilin_eq_derivBilinearTensor]; rfl
    have hswap (a b c : TangentSpace I x) : D x a b c = D x b a c := by
      rw [g.leviCivitaConnection.derivBilinearTensor_apply_comm hsym a b]
    have h3 : (∑ σ : Equiv.Perm (Fin 3),
        D x (![u, v, w] (σ 1)) (![u, v, w] (σ 2)) (![u, v, w] (σ 0))) =
        2 * (D x u v w + D x v w u + D x w u v) := by
      have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
          {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
            Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by decide
      rw [huniv]
      repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]
      dsimp only [Equiv.Perm.coe_one, id_eq, Equiv.Perm.coe_mul, Function.comp_apply]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1),
        Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2),
        Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
        Matrix.cons_val_zero, Matrix.cons_val_one,
        show ∀ (a b c : TangentSpace I x), ![a, b, c] (2 : Fin 3) = c from fun _ _ _ ↦ rfl]
      rw [hswap w v u, hswap u w v, hswap u v w]
      ring
    rw [symmetrizedCovDeriv_apply]
    simp_rw [hperm]
    rw [h3]; norm_num; ring
  constructor
  · intro hK x u v w
    have h0 := congrArg (fun L ↦ L ![u, v, w]) (hK x)
    rw [_root_.zero_apply, hcyc] at h0
    linarith
  · intro h x
    ext p
    have hp : p = ![p 0, p 1, p 2] := by ext i; fin_cases i <;> rfl
    rw [hp, _root_.zero_apply, hcyc, h x (p 0) (p 1) (p 2), mul_zero]

/-- **Diagonal second-covariant-derivative identity** for `symCovDerivForm g hV`:
`covDeriv cov (symCovDerivForm g hV) x u (fun _ ↦ u) = g_x(∇²V(u, u) + R(V, u) u, u)`. -/
theorem covDeriv_symCovDerivForm_diag
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V))
    (x : M) (u : TangentSpace I x) :
    covDeriv g.leviCivitaConnection (SmoothSymTensorField.symCovDerivForm g hV) x u (fun _ ↦ u) =
      g x (g.leviCivitaConnection.secondCovariantDerivative g.leviCivitaConnection V x u u +
        g.leviCivitaConnection.curvatureTensor x (V x) u u) u := by
  set cov := g.leviCivitaConnection
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hskew : g x (cov.curvatureTensor x (V x) (U x) (U x)) (U x) = 0 := by
    have h := g.isLeviCivitaConnection_leviCivitaConnection.apply_curvatureTensor_eq_neg
      x (V x) (U x) (U x) (U x)
    rw [g.apply_comm x (U x)] at h
    linarith
  have heval := covDeriv_apply cov (SmoothSymTensorField.symCovDerivForm g hV) x (U x)
    (W := fun _ ↦ U) (fun _ ↦ hU.mdifferentiableAt (by simp))
  have hdiag : (fun y ↦ (SmoothSymTensorField.symCovDerivForm g hV) y (fun _ ↦ U y)) =
      fun y ↦ g y (cov V y (U y)) (U y) :=
    funext fun y ↦ SmoothSymTensorField.symCovDerivForm_apply_diag g hV y (U y)
  have hm := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
    ((cov.contMDiff_apply hU hV).mdifferentiableAt (by simp))
    (hU.mdifferentiableAt (by simp)) (U x)
  have hsum : (∑ i : Fin 2, (SmoothSymTensorField.symCovDerivForm g hV) x
      (Function.update (fun _ ↦ U x) i (cov U x (U x)))) =
      g x (cov V x (cov U x (U x))) (U x) + g x (cov V x (U x)) (cov U x (U x)) := by
    rw [Fin.sum_univ_two]
    simp only [SmoothSymTensorField.symCovDerivForm_apply, g.lieDerivMetric_apply,
      Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    rw [g.apply_comm x (U x) (cov V x (cov U x (U x))),
      g.apply_comm x (cov U x (U x)) (cov V x (U x))]
    ring
  rw [heval, hdiag, hm, hsum, map_add, _root_.add_apply, hskew, add_zero,
    cov.secondCovariantDerivative_apply cov hV x hU (U x), map_sub, _root_.sub_apply]
  ring

/-- **Affine collineation Killing-tensor construction**: any smooth vector field `V` whose
symmetrized Lie derivative of the Levi-Civita connection vanishes along the diagonal,
`∇²V(u, u) + R(V, u) u = 0`, generates a rank-`2` Killing tensor `symCovDerivForm g hV`. -/
theorem isKillingTensor_symCovDerivForm_of_affineCollineation
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V))
    (hAC : ∀ (x : M) (u : TangentSpace I x),
      g.leviCivitaConnection.secondCovariantDerivative g.leviCivitaConnection V x u u +
        g.leviCivitaConnection.curvatureTensor x (V x) u u = 0) :
    IsKillingTensor g (SmoothSymTensorField.symCovDerivForm g hV) := by
  rw [isKillingTensor_iff_apply_self]
  intro x u
  rw [covDeriv_symCovDerivForm_diag, hAC x u, map_zero, _root_.zero_apply]

/-- **Conformal plus projective compensation construction**: if `Y` is a conformal Killing
vector field (`𝓛_Y g = 2 ψ g`) with smooth `ψ`, `X` is a projective collineation
(`(∇²X + R(X, ·))(u, u) = 2 dφ(u) u`), and `dψ + 2 dφ = 0`, then `Y + X` generates a rank-`2`
Killing tensor `symCovDerivForm g (hY.add_section hX)`. -/
theorem isKillingTensor_symCovDerivForm_add_of_conformal_projective
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {Y X : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) (hX : CMDiff ∞ (T% X))
    {ψ φ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (hCKV : ∀ (x : M) (u v : TangentSpace I x),
      g.lieDerivMetric g.leviCivitaConnection Y x u v = 2 * ψ x * g x u v)
    (hPC : ∀ (x : M) (u : TangentSpace I x),
      g.leviCivitaConnection.secondCovariantDerivative g.leviCivitaConnection X x u u +
        g.leviCivitaConnection.curvatureTensor x (X x) u u =
        (2 * mvfderiv I φ x u) • u)
    (hcomp : ∀ (x : M) (u : TangentSpace I x), mvfderiv I ψ x u + 2 * mvfderiv I φ x u = 0) :
    IsKillingTensor g (SmoothSymTensorField.symCovDerivForm g (hY.add_section hX)) := by
  set cov := g.leviCivitaConnection
  rw [SmoothSymTensorField.symCovDerivForm_add g hY hX, isKillingTensor_iff_apply_self]
  intro x u
  rw [covDeriv_add, _root_.add_apply]
  have hY_diag : covDeriv cov (SmoothSymTensorField.symCovDerivForm g hY) x u (fun _ ↦ u) =
      mvfderiv I ψ x u * g x u u := by
    let U := FiberBundle.extend E u
    have hU : MDiffAt (T% U) x := mdifferentiableAt_extend I E u
    have hev := covDeriv_apply cov (SmoothSymTensorField.symCovDerivForm g hY) x u
      (W := fun _ ↦ U) (fun _ ↦ hU)
    have hdiag : (fun y ↦ (SmoothSymTensorField.symCovDerivForm g hY) y (fun _ ↦ U y)) =
        fun y ↦ ψ y * g y (U y) (U y) := funext fun y ↦ by
      rw [SmoothSymTensorField.symCovDerivForm_apply, hCKV]; ring
    have hsum : (∑ i : Fin 2, (SmoothSymTensorField.symCovDerivForm g hY) x
        (Function.update (fun _ ↦ u) i (cov U x u))) =
        ψ x * (g x (cov U x u) u + g x u (cov U x u)) := by
      rw [Fin.sum_univ_two]
      simp only [SmoothSymTensorField.symCovDerivForm_apply, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      rw [show g.leviCivitaConnection = cov from rfl, hCKV, hCKV]
      ring
    have hm := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
      hU hU u
    simp only [U, extend_apply_self] at hev hm
    rw [hev, hdiag, mvfderiv_fun_mul (hψ.mdifferentiableAt (by simp))
      (g.mdifferentiableAt_apply hU hU), _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
      smul_eq_mul, smul_eq_mul, hm, hsum]
    simp only [U, extend_apply_self]
    ring
  have hX_diag : covDeriv cov (SmoothSymTensorField.symCovDerivForm g hX) x u (fun _ ↦ u) =
      2 * mvfderiv I φ x u * g x u u := by
    rw [covDeriv_symCovDerivForm_diag, hPC x u, map_smul, _root_.smul_apply, smul_eq_mul]
  rw [hY_diag, hX_diag]
  linear_combination g x u u * hcomp x u

omit [T2Space M] in
/-- For any smooth scalar `S` and smooth Killing vector field `V`,
`symCovDerivForm g (hS.smul_section hV_sm)` equals the symmetrized tensor product
`ofVectorField g (lorentzGrad g S) ⊙ ofVectorField g V`. -/
theorem symCovDerivForm_smul_of_isKillingField
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {S : M → ℝ} (hS : ContMDiff I 𝓘(ℝ) ∞ S)
    {V : Π y : M, TangentSpace I y} (hV_sm : CMDiff ∞ (T% V))
    (hV : g.IsKillingField g.leviCivitaConnection V) :
    SmoothSymTensorField.symCovDerivForm g (hS.smul_section hV_sm) =
      (SmoothSymTensorField.ofVectorField g (lorentzGrad g S) (contMDiff_lorentzGrad g hS)).symMul
        (SmoothSymTensorField.ofVectorField g V hV_sm) := by
  ext x v
  rw [SmoothSymTensorField.symCovDerivForm_apply, g.lieDerivMetric_apply,
    g.leviCivitaConnection.covariantDerivative_smul_section_apply
      (hS.mdifferentiableAt (by simp)) (hV_sm.mdifferentiableAt (by simp)),
    g.leviCivitaConnection.covariantDerivative_smul_section_apply
      (hS.mdifferentiableAt (by simp)) (hV_sm.mdifferentiableAt (by simp))]
  have hKV := (g.isKillingField_iff_apply g.leviCivitaConnection V).1 hV x (v 0) (v 1)
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin (1 + 1)))) = {1, Equiv.swap 0 1} := by
    decide
  rw [SmoothSymTensorField.symMul_apply, huniv,
    Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
  simp only [SmoothSymTensorField.ofVectorField_apply, apply_lorentzGrad_apply,
    show Fin.castAdd 1 (0 : Fin 1) = (0 : Fin 2) from rfl,
    show Fin.natAdd 1 (0 : Fin 1) = (1 : Fin 2) from rfl,
    Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right,
    map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    g.apply_comm x (v 0) (V x), show ((1 + 1 : ℕ).factorial : ℝ) = 2 by norm_num]
  linear_combination (1 / 2 : ℝ) * S x * hKV

omit [T2Space M] in
/-- A smooth scalar function `S` with vanishing Hessian has a parallel (hence Killing)
gradient vector field `grad_g S`. -/
theorem isKillingField_lorentzGrad_of_hessian_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {S : M → ℝ}
    (hhess : ∀ x : M, g.hessian S x = 0) :
    g.IsKillingField g.leviCivitaConnection (lorentzGrad g S) := by
  rw [g.isKillingField_iff_apply]
  intro x u v
  have h1 := congrArg (fun B : LinearMap.BilinForm ℝ (TangentSpace I x) ↦ B u v) (hhess x)
  have h2 := congrArg (fun B : LinearMap.BilinForm ℝ (TangentSpace I x) ↦ B v u) (hhess x)
  simp only [g.hessian_apply, LinearMap.zero_apply] at h1 h2
  rw [g.apply_comm x u, h1, h2, add_zero]

/-- **Product of a gradient Killing field and a Killing field**: if `S` has vanishing Hessian and
`V` is a smooth Killing field, then `S • V` generates a rank-`2` Killing tensor
`symCovDerivForm g (hS.smul_section hV_sm)` equal to `ofVectorField (grad_g S) ⊙ ofVectorField V`.
-/
theorem isKillingTensor_symCovDerivForm_smul_of_hessian_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {S : M → ℝ} (hS : ContMDiff I 𝓘(ℝ) ∞ S) (hhess : ∀ x : M, g.hessian S x = 0)
    {V : Π y : M, TangentSpace I y} (hV_sm : CMDiff ∞ (T% V))
    (hV : g.IsKillingField g.leviCivitaConnection V) :
    IsKillingTensor g (SmoothSymTensorField.symCovDerivForm g (hS.smul_section hV_sm)) := by
  rw [symCovDerivForm_smul_of_isKillingField g hS hV_sm hV]
  have hKS : IsKillingTensor g
      (SmoothSymTensorField.ofVectorField g (lorentzGrad g S) (contMDiff_lorentzGrad g hS)) :=
    (isKillingTensor_ofVectorField_iff g (contMDiff_lorentzGrad g hS)).2
      (isKillingField_lorentzGrad_of_hessian_eq_zero g hhess)
  exact hKS.symMul ((isKillingTensor_ofVectorField_iff g hV_sm).2 hV)

end DegreeBridgesAndConstructions

/-! ### 8. Concrete Minkowski Spacetime Witnesses -/

section MinkowskiWitnesses

private def e4 (i : Fin 4) : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ i

/-- Smooth timelike translation vector field `∂_t = e₀` on 4D Minkowski spacetime. -/
def minkowskiTimeTransField :
    Π y : EuclideanSpace ℝ (Fin 4), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y :=
  fun y ↦ (NormedSpace.fromTangentSpace y).symm (e4 0)

/-- Smooth Lorentz boost vector field `x₁ ∂_t + t ∂_{x₁}` in the `(t, x₁)` plane of 4D
Minkowski spacetime. -/
def minkowskiBoostField :
    Π y : EuclideanSpace ℝ (Fin 4), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y :=
  fun y ↦ y 1 • (NormedSpace.fromTangentSpace y).symm (e4 0) +
    y 0 • (NormedSpace.fromTangentSpace y).symm (e4 1)

/-- Smoothness of `minkowskiTimeTransField`. -/
theorem contMDiff_minkowskiTimeTransField : CMDiff ∞ (T% minkowskiTimeTransField) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const

/-- Smoothness of `minkowskiBoostField`. -/
theorem contMDiff_minkowskiBoostField : CMDiff ∞ (T% minkowskiBoostField) := by
  rw [contMDiff_vectorSpace_iff_contDiff (n := ∞)]
  have h1 : ContDiff ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) y) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
  have h0 : ContDiff ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) y) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
  exact (h1.smul contDiff_const).add (h0.smul contDiff_const)

private theorem leviCivitaConnection_minkowskiMetric4_eq_fderiv
    {W : Π y : EuclideanSpace ℝ (Fin 4), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y}
    {x : EuclideanSpace ℝ (Fin 4)}
    (hW : DifferentiableAt ℝ (W : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) x)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    minkowskiMetric4.leviCivitaConnection W x u =
      (NormedSpace.fromTangentSpace x).symm (fderiv ℝ W x (NormedSpace.fromTangentSpace x u)) := by
  have hmd := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hW
  rw [TauCeti.Manifold.minkowskiMetric4_def,
    TauCeti.Manifold.leviCivitaConnection_constNondegenerateMetric_apply _ _ _ hmd u]
  let φ := tangentSpaceCastModel (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) x
  refine φ.injective ?_
  have hf := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space (x := x) hW (φ u)
  rwa [ContinuousLinearEquiv.symm_apply_apply] at hf

private lemma e4_ofLp (i j : Fin 4) : (e4 i).ofLp j = if i = j then 1 else 0 := by
  simp [e4, EuclideanSpace.basisFun_apply, eq_comm]

/-- `minkowskiTimeTransField` is a Killing vector field on 4D Minkowski space. -/
theorem isKillingField_minkowskiTimeTransField :
    minkowskiMetric4.IsKillingField minkowskiMetric4.leviCivitaConnection
      minkowskiTimeTransField := by
  rw [isKillingField_iff_apply_self]
  intro x u
  have hdiff : DifferentiableAt ℝ
      (minkowskiTimeTransField : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) x :=
    differentiableAt_const (e4 0)
  have hf0 : fderiv ℝ
      (minkowskiTimeTransField : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) x = 0 :=
    fderiv_const_apply (e4 0)
  rw [leviCivitaConnection_minkowskiMetric4_eq_fderiv hdiff u, hf0,
    _root_.zero_apply, map_zero, map_zero, _root_.zero_apply]

/-- `minkowskiBoostField` is a Killing vector field on 4D Minkowski space. -/
theorem isKillingField_minkowskiBoostField :
    minkowskiMetric4.IsKillingField minkowskiMetric4.leviCivitaConnection minkowskiBoostField := by
  rw [isKillingField_iff_apply_self]
  intro x u
  have hfn : (minkowskiBoostField : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) =
      fun y ↦ EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) y • e4 0 +
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) y • e4 1 := rfl
  have hdiff : DifferentiableAt ℝ
      (minkowskiBoostField : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) x :=
    hfn ▸ (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).differentiableAt.smul_const (e4 0)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).differentiableAt.smul_const (e4 1)))
  have hderiv : fderiv ℝ
      (minkowskiBoostField : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) x =
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight (e4 0) +
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight (e4 1) := by
    rw [hfn]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt.smul_const (e4 0)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.smul_const (e4 1))).fderiv
  rw [leviCivitaConnection_minkowskiMetric4_eq_fderiv hdiff u, hderiv,
    TauCeti.Manifold.minkowskiMetric4_apply]
  simp only [ContinuousLinearEquiv.apply_symm_apply, _root_.add_apply,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.proj, PiLp.proj_apply,
    minkowskiBilin4CLM_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e4_ofLp]
  norm_num; ring

/-- Non-trivial reducible rank-`2` Killing tensor on 4D Minkowski spacetime obtained by
symmetrizing the translation 1-form `∂_t^♭` and the Lorentz boost 1-form `(x₁ ∂_t + t ∂_{x₁})^♭`.
-/
def minkowskiBoostKillingTensor :
    SmoothSymTensorField 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) 2 :=
  (SmoothSymTensorField.ofVectorField minkowskiMetric4 minkowskiTimeTransField
      contMDiff_minkowskiTimeTransField).symMul
    (SmoothSymTensorField.ofVectorField minkowskiMetric4 minkowskiBoostField
      contMDiff_minkowskiBoostField)

/-- The boost-translation product tensor lies in `killingTensorSubmodule minkowskiMetric4 2`. -/
theorem mem_killingTensorSubmodule_minkowskiBoostKillingTensor :
    minkowskiBoostKillingTensor ∈ killingTensorSubmodule minkowskiMetric4 2 := by
  rw [mem_killingTensorSubmodule_iff]
  exact ((isKillingTensor_ofVectorField_iff minkowskiMetric4
      contMDiff_minkowskiTimeTransField).2 isKillingField_minkowskiTimeTransField).symMul
    ((isKillingTensor_ofVectorField_iff minkowskiMetric4
      contMDiff_minkowskiBoostField).2 isKillingField_minkowskiBoostField)

/-- The Minkowski metric lies in `killingTensorSubmodule minkowskiMetric4 2`. -/
theorem mem_killingTensorSubmodule_minkowskiMetric4 :
    SmoothSymTensorField.metricSymTensor minkowskiMetric4 ∈
      killingTensorSubmodule minkowskiMetric4 2 :=
  isKillingTensor_metricSymTensor minkowskiMetric4

/-- `minkowskiBoostKillingTensor` is non-trivial and is not a constant scalar multiple of the
Minkowski metric. -/
theorem minkowskiBoostKillingTensor_ne_smul_metric (c : ℝ) :
    minkowskiBoostKillingTensor ≠ c • SmoothSymTensorField.metricSymTensor minkowskiMetric4 := by
  intro h
  let t0_1 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (e4 1) :=
    (NormedSpace.fromTangentSpace (e4 1)).symm (e4 0)
  let t0_0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (0 : EuclideanSpace ℝ (Fin 4)) :=
    (NormedSpace.fromTangentSpace (0 : EuclideanSpace ℝ (Fin 4))).symm (e4 0)
  have h1 := congrArg (fun K : SmoothSymTensorField 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
    (EuclideanSpace ℝ (Fin 4)) 2 ↦ K (e4 1) (fun _ ↦ t0_1)) h
  have h2 := congrArg (fun K : SmoothSymTensorField 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
    (EuclideanSpace ℝ (Fin 4)) 2 ↦ K 0 (fun _ ↦ t0_0)) h
  dsimp only [minkowskiBoostKillingTensor] at h1 h2
  rw [SmoothSymTensorField.symMul_apply_diag, SmoothSymTensorField.smul_apply,
    _root_.smul_apply, smul_eq_mul, SmoothSymTensorField.ofVectorField_apply,
    SmoothSymTensorField.ofVectorField_apply, SmoothSymTensorField.metricSymTensor_apply,
    TauCeti.Manifold.minkowskiMetric4_apply, TauCeti.Manifold.minkowskiMetric4_apply,
    TauCeti.Manifold.minkowskiMetric4_apply] at h1
  rw [SmoothSymTensorField.symMul_apply_diag, SmoothSymTensorField.smul_apply,
    _root_.smul_apply, smul_eq_mul, SmoothSymTensorField.ofVectorField_apply,
    SmoothSymTensorField.ofVectorField_apply, SmoothSymTensorField.metricSymTensor_apply,
    TauCeti.Manifold.minkowskiMetric4_apply, TauCeti.Manifold.minkowskiMetric4_apply,
    TauCeti.Manifold.minkowskiMetric4_apply] at h2
  simp only [t0_1, t0_0, minkowskiTimeTransField, minkowskiBoostField, map_add, map_smul,
    ContinuousLinearEquiv.apply_symm_apply, minkowskiBilin4CLM_apply, PiLp.zero_apply,
    e4_ofLp] at h1 h2
  norm_num at h1 h2
  simp only [e4_ofLp] at h1
  norm_num at h1; linarith

/-- Smoothness of the time-rescaled Minkowski bilinear form `y 0 • minkowskiMetric4 y` evaluated on
smooth vector fields. -/
theorem contMDiff_minkowskiTimeScaled_eval
    (X Y : Π y : EuclideanSpace ℝ (Fin 4), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y)
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 0 • minkowskiMetric4 y) (X y) (Y y)) := by
  have hp : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) y) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contMDiff
  have hg : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞
      (fun y : EuclideanSpace ℝ (Fin 4) ↦
        (SmoothSymTensorField.metricSymTensor minkowskiMetric4) y (fun i ↦ ![X, Y] i y)) :=
    (SmoothSymTensorField.metricSymTensor minkowskiMetric4).contMDiff (X := ![X, Y]) fun i ↦ by
      rcases i with ⟨_ | _ | n, hn⟩
      · exact hX
      · exact hY
      · omega
  have hfun : (fun y : EuclideanSpace ℝ (Fin 4) ↦
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) y *
        (SmoothSymTensorField.metricSymTensor minkowskiMetric4) y (fun i ↦ ![X, Y] i y)) =
      fun y ↦ (y 0 • minkowskiMetric4 y) (X y) (Y y) :=
    funext fun y ↦ by simp [SmoothSymTensorField.metricSymTensor_apply, EuclideanSpace.proj]
  exact hfun ▸ hp.mul hg

/-- Negative witness on 4D Minkowski spacetime: the time-rescaled metric `t • g_M` is not a
Killing tensor. -/
theorem not_isKillingTensor_minkowskiTimeScaledMetric :
    ¬ IsKillingTensor minkowskiMetric4 (SmoothSymTensorField.ofSymBilin
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0 • minkowskiMetric4 x)
      (fun x u v ↦ by simp only [_root_.smul_apply, smul_eq_mul, minkowskiMetric4.apply_comm x u v])
      contMDiff_minkowskiTimeScaled_eval) := by
  set K_ts := SmoothSymTensorField.ofSymBilin
    (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0 • minkowskiMetric4 x)
    (fun x u v ↦ by simp only [_root_.smul_apply, smul_eq_mul, minkowskiMetric4.apply_comm x u v])
    contMDiff_minkowskiTimeScaled_eval
  intro hK
  rw [isKillingTensor_iff_apply_self] at hK
  let W : Π y : EuclideanSpace ℝ (Fin 4), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y :=
    minkowskiTimeTransField
  have hW : MDiffAt (T% W) (0 : EuclideanSpace ℝ (Fin 4)) :=
    contMDiff_minkowskiTimeTransField.mdifferentiableAt (by simp)
  have h0 := hK (0 : EuclideanSpace ℝ (Fin 4)) (W 0)
  rw [covDeriv_apply minkowskiMetric4.leviCivitaConnection K_ts (0 : EuclideanSpace ℝ (Fin 4)) (W 0)
    (W := fun _ ↦ W) (fun _ ↦ hW)] at h0
  have hdiffW : DifferentiableAt ℝ
      (W : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) 0 :=
    differentiableAt_const (e4 0)
  have hf0 : fderiv ℝ (W : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) 0 = 0 :=
    fderiv_const_apply (e4 0)
  have hcov0 :
      minkowskiMetric4.leviCivitaConnection W (0 : EuclideanSpace ℝ (Fin 4)) (W 0) = 0 := by
    rw [leviCivitaConnection_minkowskiMetric4_eq_fderiv hdiffW (W 0), hf0,
      _root_.zero_apply, map_zero]
  have hfun : (fun y : EuclideanSpace ℝ (Fin 4) ↦ K_ts y (fun _ ↦ W y)) =
      -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) → ℝ) := by
    funext y
    dsimp only [K_ts, Pi.neg_apply]
    rw [SmoothSymTensorField.ofSymBilin_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
      TauCeti.Manifold.minkowskiMetric4_apply]
    simp only [W, minkowskiTimeTransField, ContinuousLinearEquiv.apply_symm_apply,
      minkowskiBilin4CLM_apply, e4_ofLp, EuclideanSpace.proj, PiLp.proj_apply]
    norm_num
  have hsum0 : (∑ i : Fin 2, K_ts 0
      (Function.update (fun _ ↦ W 0) i
        (minkowskiMetric4.leviCivitaConnection W 0 (W 0)))) = 0 := by
    rw [hcov0]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simpa using (K_ts 0).map_update_smul (fun _ ↦ W 0) i (0 : ℝ) (W 0)
  rw [hfun, hsum0, sub_zero, mvfderiv_neg, _root_.neg_apply, mvfderiv_eq_fderiv,
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).fderiv] at h0
  have hval : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4))
      (NormedSpace.fromTangentSpace 0 (W 0)) = 1 := by
    simp [W, minkowskiTimeTransField, e4_ofLp, EuclideanSpace.proj]
  change -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4))
    (NormedSpace.fromTangentSpace 0 (W 0)) = 0 at h0
  rw [hval] at h0
  norm_num at h0

end MinkowskiWitnesses

end PseudoRiemannian

end
