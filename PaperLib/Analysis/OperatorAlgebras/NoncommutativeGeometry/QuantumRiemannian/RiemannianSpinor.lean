module

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.QuantumRiemannian.BimoduleConnection
public import Mathlib.Basic.Complex.Basic

/-!
# Generalized Bimodule Metrics, Riemannian Structures, Spinors, and Dirac Operators

Over a commutative ring `k` and an associative unital `k`-algebra `A` equipped with a first-order
differential calculus `d : BimoduleDerivation k A Ω`, this module develops the metric, Riemannian,
and spinorial layer of module-theoretic quantum Riemannian geometry:

- Left and right metric contraction maps (`leftMetricContract`, `rightMetricContract`), generalized
  bimodule metrics (`BimoduleMetric`), and uniqueness of the inverse metric
  (`BimoduleMetric.inv_unique`).
- Symmetry (`IsMetricSymmetric`), metric compatibility (`IsMetricCompatible`), and noncommutative
  Riemannian structures (`RiemannianStructure`).
- Iterated Clifford multiplication (`cliffordIter2`, `cliffordIter3`), Clifford relations
  (`SatisfiesCliffordRelations`), Clifford compatibility (`IsCliffordCompatible`), spinorial
  structures (`SpinorialStructure`), and the Dirac operator (`diracOperator`) with its Leibniz
  rule (`diracOperator_smul`).
- Concrete 1D flat polynomial Riemannian and spinorial structures (`polynomialMetric`,
  `polynomialRiemannianStructure`, `polynomialSpinorialStructure`,
  `complexPolynomialSpinorialStructure`) providing `[Nontrivial]` positive and negative witnesses.

## Main declarations

- `TauCeti.leftMetricContract`, `TauCeti.rightMetricContract`, `TauCeti.BimoduleMetric`,
  `TauCeti.BimoduleMetric.inv_unique`, `TauCeti.BimoduleMetric.ext_metric`
- `TauCeti.IsMetricSymmetric`, `TauCeti.metricCompatMap`, `TauCeti.IsMetricCompatible`,
  `TauCeti.RiemannianStructure`
- `TauCeti.cliffordIter2`, `TauCeti.cliffordIter3`, `TauCeti.SatisfiesCliffordRelations`,
  `TauCeti.IsCliffordCompatible`, `TauCeti.SpinorialStructure`,
  `TauCeti.diracOperator`, `TauCeti.diracOperator_smul`
- `TauCeti.polynomialMetric`, `TauCeti.polynomialRiemannianStructure`,
  `TauCeti.polynomialSpinorialStructure`, `TauCeti.complexPolynomialSpinorialStructure`
-/

public section

namespace TauCeti

open MulOpposite BalancedTensorProduct

universe u v w w'

/-! ### Generalized bimodule metrics and inverse metrics -/

section MetricContractions

attribute [local instance 100]
  leftModule rightModule leftSMulCommClass rightSMulCommClass outerSMulCommClass

variable {k : Type u} {A : Type v} {Ω : Type w}
  [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup Ω] [Module k Ω] [Module A Ω] [Module Aᵐᵒᵖ Ω]
  [SMulCommClass A k Ω] [SMulCommClass Aᵐᵒᵖ k Ω] [SMulCommClass A Aᵐᵒᵖ Ω]

section LeftContract

variable [IsScalarTower k Aᵐᵒᵖ Ω]

/-- Left metric contraction `(Ω ⊗_A Ω) ⊗_A Ω → Ω` associated with a left `A`-linear pairing
`gInv : Ω ⊗_A Ω → A`, sending `(ω₁ ⊗_A ω₂) ⊗_A ω₃ ↦ op (gInv (ω₂ ⊗_A ω₃)) • ω₁`. -/
noncomputable def leftMetricContract (gInv : BalancedTensorProduct k A Ω Ω →ₗ[k] A)
    (hgL : ∀ (a : A) (x : BalancedTensorProduct k A Ω Ω),
      let _ := leftModule (k := k) (A := A) (M := Ω) (N := Ω) A
      gInv (a • x) = a * gInv x) :
    BalancedTensorProduct k A (BalancedTensorProduct k A Ω Ω) Ω →ₗ[k] Ω :=
  (rid k A Ω).toLinearMap ∘ₗ
    map LinearMap.id gInv (fun _ _ ↦ rfl) (fun a y ↦ hgL a y) ∘ₗ
    assoc.toLinearMap

@[simp] theorem leftMetricContract_tmul (gInv : BalancedTensorProduct k A Ω Ω →ₗ[k] A)
    (hgL : ∀ (a : A) (x : BalancedTensorProduct k A Ω Ω),
      let _ := leftModule (k := k) (A := A) (M := Ω) (N := Ω) A
      gInv (a • x) = a * gInv x) (ω₁ ω₂ ω₃ : Ω) :
    leftMetricContract gInv hgL (tmul k A (tmul k A ω₁ ω₂) ω₃) =
      op (gInv (tmul k A ω₂ ω₃)) • ω₁ := by
  simp [leftMetricContract]

end LeftContract

section RightContract

variable [IsScalarTower k A Ω]

/-- Right metric contraction `Ω ⊗_A (Ω ⊗_A Ω) → Ω` associated with a right `A`-linear pairing
`gInv : Ω ⊗_A Ω → A`, sending `ω₁ ⊗_A (ω₂ ⊗_A ω₃) ↦ gInv (ω₁ ⊗_A ω₂) • ω₃`. -/
noncomputable def rightMetricContract (gInv : BalancedTensorProduct k A Ω Ω →ₗ[k] A)
    (hgR : ∀ (a : A) (x : BalancedTensorProduct k A Ω Ω),
      let _ := rightModule (k := k) (A := A) (M := Ω) (N := Ω) Aᵐᵒᵖ
      gInv (op a • x) = gInv x * a) :
    BalancedTensorProduct k A Ω (BalancedTensorProduct k A Ω Ω) →ₗ[k] Ω :=
  (lid k A Ω).toLinearMap ∘ₗ
    map gInv LinearMap.id
      (fun a y ↦ by simpa only [MulOpposite.smul_eq_mul_unop, unop_op] using hgR a y)
      (fun _ _ ↦ rfl) ∘ₗ
    assoc.symm.toLinearMap

@[simp] theorem rightMetricContract_tmul (gInv : BalancedTensorProduct k A Ω Ω →ₗ[k] A)
    (hgR : ∀ (a : A) (x : BalancedTensorProduct k A Ω Ω),
      let _ := rightModule (k := k) (A := A) (M := Ω) (N := Ω) Aᵐᵒᵖ
      gInv (op a • x) = gInv x * a) (ω₁ ω₂ ω₃ : Ω) :
    rightMetricContract gInv hgR (tmul k A ω₁ (tmul k A ω₂ ω₃)) =
      gInv (tmul k A ω₁ ω₂) • ω₃ := by
  simp [rightMetricContract]

end RightContract

end MetricContractions

section MetricDef

attribute [local instance 100]
  leftModule rightModule leftSMulCommClass rightSMulCommClass outerSMulCommClass

/-- A generalized bimodule metric on an `A`-bimodule `Ω`: a central element
`metric ∈ Ω ⊗_A Ω` together with a bimodule pairing `inv : Ω ⊗_A Ω → A` satisfying the left and
right metric contraction identities. -/
structure BimoduleMetric (k : Type u) (A : Type v) (Ω : Type w)
    [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup Ω] [Module k Ω] [Module A Ω] [Module Aᵐᵒᵖ Ω]
    [IsScalarTower k A Ω] [IsScalarTower k Aᵐᵒᵖ Ω]
    [SMulCommClass A k Ω] [SMulCommClass Aᵐᵒᵖ k Ω] [SMulCommClass A Aᵐᵒᵖ Ω] where
  /-- The metric element `g ∈ Ω ⊗_A Ω`. -/
  metric : BalancedTensorProduct k A Ω Ω
  /-- Centrality of the metric element: `a • g = op a • g`. -/
  metric_central (a : A) :
    let _ := leftModule (k := k) (A := A) (M := Ω) (N := Ω) A
    let _ := rightModule (k := k) (A := A) (M := Ω) (N := Ω) Aᵐᵒᵖ
    a • metric = op a • metric
  /-- The inverse metric pairing `g⁻¹ : Ω ⊗_A Ω → A`. -/
  inv : BalancedTensorProduct k A Ω Ω →ₗ[k] A
  /-- Left `A`-linearity of the inverse metric. -/
  inv_smul_left (a : A) (x : BalancedTensorProduct k A Ω Ω) :
    let _ := leftModule (k := k) (A := A) (M := Ω) (N := Ω) A
    inv (a • x) = a * inv x
  /-- Right `A`-linearity of the inverse metric. -/
  inv_smul_right (a : A) (x : BalancedTensorProduct k A Ω Ω) :
    let _ := rightModule (k := k) (A := A) (M := Ω) (N := Ω) Aᵐᵒᵖ
    inv (op a • x) = inv x * a
  /-- Left contraction identity `(id ⊗_A g⁻¹)(g ⊗_A ω) = ω`. -/
  left_contract (ω : Ω) :
    leftMetricContract inv inv_smul_left (tmul k A metric ω) = ω
  /-- Right contraction identity `(g⁻¹ ⊗_A id)(ω ⊗_A g) = ω`. -/
  right_contract (ω : Ω) :
    rightMetricContract inv inv_smul_right (tmul k A ω metric) = ω

end MetricDef

section MetricAPI

attribute [local instance 100]
  leftModule rightModule leftSMulCommClass rightSMulCommClass outerSMulCommClass

variable {k : Type u} {A : Type v} {Ω : Type w}
  [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup Ω] [Module k Ω] [Module A Ω] [Module Aᵐᵒᵖ Ω]
  [IsScalarTower k A Ω] [IsScalarTower k Aᵐᵒᵖ Ω]
  [SMulCommClass A k Ω] [SMulCommClass Aᵐᵒᵖ k Ω] [SMulCommClass A Aᵐᵒᵖ Ω]

namespace BimoduleMetric

/-- Two bimodule metrics are equal when their metric elements and inverse pairings agree. -/
@[ext] theorem ext {g₁ g₂ : BimoduleMetric k A Ω}
    (hm : g₁.metric = g₂.metric) (hi : g₁.inv = g₂.inv) : g₁ = g₂ := by
  cases g₁; cases g₂; cases hm; cases hi; rfl

@[simp] theorem inv_tmul_smul_left (g : BimoduleMetric k A Ω) (a : A) (ω₁ ω₂ : Ω) :
    g.inv (tmul k A (a • ω₁) ω₂) = a * g.inv (tmul k A ω₁ ω₂) := by
  rw [← smul_tmul_left A a ω₁ ω₂, g.inv_smul_left]

@[simp] theorem inv_tmul_smul_right (g : BimoduleMetric k A Ω) (a : A) (ω₁ ω₂ : Ω) :
    g.inv (tmul k A ω₁ (op a • ω₂)) = g.inv (tmul k A ω₁ ω₂) * a := by
  rw [← smul_tmul_right Aᵐᵒᵖ (op a) ω₁ ω₂, g.inv_smul_right]

/-- The `A`-bimodule map `A → Ω ⊗_A Ω` sending `a ↦ a • g.metric`. -/
def metricHom (g : BimoduleMetric k A Ω) :
    BimoduleLinearMap k A A (BalancedTensorProduct k A Ω Ω) where
  toLinearMap :=
    { toFun := fun a ↦ a • g.metric
      map_add' := fun a b ↦ add_smul a b g.metric
      map_smul' := fun r a ↦ by
        have _ := leftIsScalarTower (k := k) (A := A) (M := Ω) (N := Ω) A
        simp [smul_assoc] }
  map_smul_left' a b := by simp [mul_smul]
  map_smul_right' a b := by
    change (b * a) • g.metric = op a • (b • g.metric)
    rw [mul_smul, g.metric_central a, smul_comm]

@[simp] theorem metricHom_apply (g : BimoduleMetric k A Ω) (a : A) :
    g.metricHom a = a • g.metric := by rfl

/-- The inverse metric `g.inv` bundled as a `BimoduleLinearMap`. -/
def invHom (g : BimoduleMetric k A Ω) :
    BimoduleLinearMap k A (BalancedTensorProduct k A Ω Ω) A where
  toLinearMap := g.inv
  map_smul_left' a x := g.inv_smul_left a x
  map_smul_right' a x := by
    simpa only [MulOpposite.smul_eq_mul_unop, unop_op] using g.inv_smul_right a x

@[simp] theorem invHom_apply (g : BimoduleMetric k A Ω) (x : BalancedTensorProduct k A Ω Ω) :
    g.invHom x = g.inv x := by rfl

/-- Explicit left contraction formula for a metric presented as a finite sum of pure tensors. -/
theorem left_contract_sum {ι : Type*} (g : BimoduleMetric k A Ω) (s : Finset ι)
    (g₁ g₂ : ι → Ω) (hg : g.metric = ∑ i ∈ s, tmul k A (g₁ i) (g₂ i)) (ω : Ω) :
    ∑ i ∈ s, op (g.inv (tmul k A (g₂ i) ω)) • g₁ i = ω := by
  have h := g.left_contract ω
  rw [hg] at h
  have hlin : leftMetricContract g.inv g.inv_smul_left
      (tmul k A (∑ i ∈ s, tmul k A (g₁ i) (g₂ i)) ω) =
      ∑ i ∈ s, op (g.inv (tmul k A (g₂ i) ω)) • g₁ i := by
    have htmul : tmul k A (∑ i ∈ s, tmul k A (g₁ i) (g₂ i)) ω =
        ∑ i ∈ s, tmul k A (tmul k A (g₁ i) (g₂ i)) ω := by
      simp only [← mk_apply, map_sum, LinearMap.sum_apply]
    rw [htmul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact leftMetricContract_tmul g.inv g.inv_smul_left (g₁ i) (g₂ i) ω
  exact hlin.symm.trans h

/-- Explicit right contraction formula for a metric presented as a finite sum of pure tensors. -/
theorem right_contract_sum {ι : Type*} (g : BimoduleMetric k A Ω) (s : Finset ι)
    (g₁ g₂ : ι → Ω) (hg : g.metric = ∑ i ∈ s, tmul k A (g₁ i) (g₂ i)) (ω : Ω) :
    ∑ i ∈ s, g.inv (tmul k A ω (g₁ i)) • g₂ i = ω := by
  have h := g.right_contract ω
  rw [hg] at h
  have hlin : rightMetricContract g.inv g.inv_smul_right
      (tmul k A ω (∑ i ∈ s, tmul k A (g₁ i) (g₂ i))) =
      ∑ i ∈ s, g.inv (tmul k A ω (g₁ i)) • g₂ i := by
    have htmul : tmul k A ω (∑ i ∈ s, tmul k A (g₁ i) (g₂ i)) =
        ∑ i ∈ s, tmul k A ω (tmul k A (g₁ i) (g₂ i)) := by
      simp only [← mk_apply, map_sum]
    rw [htmul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact rightMetricContract_tmul g.inv g.inv_smul_right ω (g₁ i) (g₂ i)
  exact hlin.symm.trans h

/-- Uniqueness of the inverse metric: two bimodule metrics with the same metric element have the
same inverse metric pairing. -/
theorem inv_unique {g₁ g₂ : BimoduleMetric k A Ω} (h : g₁.metric = g₂.metric) :
    g₁.inv = g₂.inv := by
  have haux : ∀ (z : BalancedTensorProduct k A Ω Ω) (ω η : Ω),
      g₁.inv (tmul k A ω (leftMetricContract g₂.inv g₂.inv_smul_left (tmul k A z η))) =
        g₂.inv (tmul k A (rightMetricContract g₁.inv g₁.inv_smul_right (tmul k A ω z)) η) := by
    intro z ω η
    induction z using induction_on with
    | ht x y =>
      rw [leftMetricContract_tmul, rightMetricContract_tmul, inv_tmul_smul_right,
        inv_tmul_smul_left]
    | ha z₁ z₂ hz₁ hz₂ =>
      simp only [add_tmul, tmul_add, map_add, hz₁, hz₂]
  apply hom_ext
  intro ω η
  calc
    g₁.inv (tmul k A ω η)
      = g₁.inv (tmul k A ω (leftMetricContract g₂.inv g₂.inv_smul_left
          (tmul k A g₁.metric η))) := by rw [h, g₂.left_contract]
    _ = g₂.inv (tmul k A (rightMetricContract g₁.inv g₁.inv_smul_right
          (tmul k A ω g₁.metric)) η) := haux g₁.metric ω η
    _ = g₂.inv (tmul k A ω η) := by rw [g₁.right_contract]

/-- Two bimodule metrics with the same metric element are equal. -/
theorem ext_metric {g₁ g₂ : BimoduleMetric k A Ω} (h : g₁.metric = g₂.metric) : g₁ = g₂ :=
  ext h (inv_unique h)

end BimoduleMetric

/-! ### Noncommutative Riemannian structures -/

/-- Symmetry of a generalized braiding `sigma : Ω ⊗_A Ω → Ω ⊗_A Ω` with respect to a bimodule
metric `g`: `g⁻¹ ∘ sigma = g⁻¹`. -/
def IsMetricSymmetric (g : BimoduleMetric k A Ω)
    (sigma : BalancedTensorProduct k A Ω Ω →ₗ[k] BalancedTensorProduct k A Ω Ω) : Prop :=
  ∀ x, g.inv (sigma x) = g.inv x

theorem isMetricSymmetric_iff_tmul (g : BimoduleMetric k A Ω)
    (sigma : BalancedTensorProduct k A Ω Ω →ₗ[k] BalancedTensorProduct k A Ω Ω) :
    IsMetricSymmetric g sigma ↔
      ∀ ω₁ ω₂ : Ω, g.inv (sigma (tmul k A ω₁ ω₂)) = g.inv (tmul k A ω₁ ω₂) := by
  refine ⟨fun h ω₁ ω₂ ↦ h (tmul k A ω₁ ω₂), fun h x ↦ ?_⟩
  induction x using induction_on with
  | ht ω₁ ω₂ => exact h ω₁ ω₂
  | ha x y hx hy => simp only [map_add, hx, hy]

/-- The map `rid ∘ (id ⊗_A g⁻¹) : Ω ⊗_A (Ω ⊗_A Ω) → Ω` appearing in metric compatibility. -/
noncomputable def metricCompatMap (g : BimoduleMetric k A Ω) :
    BalancedTensorProduct k A Ω (BalancedTensorProduct k A Ω Ω) →ₗ[k] Ω :=
  (rid k A Ω).toLinearMap ∘ₗ
    map LinearMap.id g.inv (fun _ _ ↦ rfl) (fun a y ↦ g.inv_smul_left a y)

@[simp] theorem metricCompatMap_tmul (g : BimoduleMetric k A Ω)
    (ω : Ω) (x : BalancedTensorProduct k A Ω Ω) :
    metricCompatMap g (tmul k A ω x) = op (g.inv x) • ω := by
  simp [metricCompatMap]

/-- Metric compatibility of a bimodule connection `nabla` on `Ω` with a bimodule metric `g`:
`rid ((id ⊗_A g⁻¹) (nabla^⊗ x)) = d (g⁻¹ x)` for all `x ∈ Ω ⊗_A Ω`. -/
def IsMetricCompatible (d : BimoduleDerivation k A Ω) (g : BimoduleMetric k A Ω)
    (nabla : BimoduleConnection d Ω) : Prop :=
  ∀ x : BalancedTensorProduct k A Ω Ω,
    metricCompatMap g ((nabla.tensor nabla) x) = d (g.inv x)

theorem isMetricCompatible_iff_tmul (d : BimoduleDerivation k A Ω) (g : BimoduleMetric k A Ω)
    (nabla : BimoduleConnection d Ω) :
    IsMetricCompatible d g nabla ↔
      ∀ ω₁ ω₂ : Ω,
        metricCompatMap g ((nabla.tensor nabla) (tmul k A ω₁ ω₂)) = d (g.inv (tmul k A ω₁ ω₂)) := by
  refine ⟨fun h ω₁ ω₂ ↦ h (tmul k A ω₁ ω₂), fun h x ↦ ?_⟩
  induction x using induction_on with
  | ht ω₁ ω₂ => exact h ω₁ ω₂
  | ha x y hx hy => simp only [map_add, hx, hy]

/-- A noncommutative Riemannian structure on a first-order differential calculus `d`, consisting of
a bimodule metric and a symmetric metric-compatible bimodule connection on `Ω`. -/
structure RiemannianStructure (d : BimoduleDerivation k A Ω) where
  /-- The generalized bimodule metric on `Ω`. -/
  metric : BimoduleMetric k A Ω
  /-- The bimodule connection on `Ω`. -/
  connection : BimoduleConnection d Ω
  /-- Symmetry `g⁻¹ ∘ σ = g⁻¹`. -/
  symmetric : IsMetricSymmetric metric connection.braiding
  /-- Metric compatibility `rid ∘ (id ⊗_A g⁻¹) ∘ ∇^⊗ = d ∘ g⁻¹`. -/
  compatible : IsMetricCompatible d metric connection

namespace RiemannianStructure

variable {d : BimoduleDerivation k A Ω}

@[simp] theorem inv_braiding (R : RiemannianStructure d) (x : BalancedTensorProduct k A Ω Ω) :
    R.metric.inv (R.connection.braiding x) = R.metric.inv x := R.symmetric x

theorem compatible_apply (R : RiemannianStructure d) (x : BalancedTensorProduct k A Ω Ω) :
    metricCompatMap R.metric ((R.connection.tensor R.connection) x) = d (R.metric.inv x) :=
  R.compatible x

end RiemannianStructure

end MetricAPI

/-! ### Iterated Clifford maps, spinorial structures, and Dirac operators -/

section CliffordIter

attribute [local instance 100]
  leftModule rightModule leftSMulCommClass rightSMulCommClass outerSMulCommClass

variable {k : Type u} {A : Type v} {Ω : Type w} {E : Type w'}
  [CommRing k] [Semiring A]
  [AddCommGroup Ω] [Module k Ω] [Module A Ω] [Module Aᵐᵒᵖ Ω]
  [SMulCommClass A k Ω] [SMulCommClass Aᵐᵒᵖ k Ω] [SMulCommClass A Aᵐᵒᵖ Ω]
  [AddCommGroup E] [Module k E] [Module A E]

/-- Twice-iterated Clifford multiplication `(Ω ⊗_A Ω) ⊗_A E → E`, sending
`(ω₁ ⊗_A ω₂) ⊗_A s ↦ gamma (ω₁ ⊗_A gamma (ω₂ ⊗_A s))`. -/
def cliffordIter2 (gamma : BalancedTensorProduct k A Ω E →ₗ[k] E)
    (hgamma : ∀ (a : A) (x : BalancedTensorProduct k A Ω E),
      let _ := leftModule (k := k) (A := A) (M := Ω) (N := E) A
      gamma (a • x) = a • gamma x) :
    BalancedTensorProduct k A (BalancedTensorProduct k A Ω Ω) E →ₗ[k] E :=
  gamma ∘ₗ map LinearMap.id gamma (fun _ _ ↦ rfl) hgamma ∘ₗ assoc.toLinearMap

@[simp] theorem cliffordIter2_tmul (gamma : BalancedTensorProduct k A Ω E →ₗ[k] E)
    (hgamma : ∀ (a : A) (x : BalancedTensorProduct k A Ω E),
      let _ := leftModule (k := k) (A := A) (M := Ω) (N := E) A
      gamma (a • x) = a • gamma x) (ω₁ ω₂ : Ω) (s : E) :
    cliffordIter2 gamma hgamma (tmul k A (tmul k A ω₁ ω₂) s) =
      gamma (tmul k A ω₁ (gamma (tmul k A ω₂ s))) := by
  simp [cliffordIter2]

/-- Twice-iterated Clifford multiplication is left `A`-linear. -/
theorem cliffordIter2_smul_left (gamma : BalancedTensorProduct k A Ω E →ₗ[k] E)
    (hgamma : ∀ (a : A) (x : BalancedTensorProduct k A Ω E),
      let _ := leftModule (k := k) (A := A) (M := Ω) (N := E) A
      gamma (a • x) = a • gamma x) (a : A)
    (x : BalancedTensorProduct k A (BalancedTensorProduct k A Ω Ω) E) :
    cliffordIter2 gamma hgamma (a • x) = a • cliffordIter2 gamma hgamma x := by
  simp only [cliffordIter2, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [assoc_smul_left A, map_smul_left A LinearMap.id gamma (fun _ _ ↦ rfl) hgamma
    (fun _ _ ↦ rfl), hgamma]

/-- Threefold-iterated Clifford multiplication `((Ω ⊗_A Ω) ⊗_A Ω) ⊗_A E → E`, sending
`((ω₁ ⊗_A ω₂) ⊗_A ω₃) ⊗_A s ↦ gamma (ω₁ ⊗_A gamma (ω₂ ⊗_A gamma (ω₃ ⊗_A s)))`. -/
def cliffordIter3 (gamma : BalancedTensorProduct k A Ω E →ₗ[k] E)
    (hgamma : ∀ (a : A) (x : BalancedTensorProduct k A Ω E),
      let _ := leftModule (k := k) (A := A) (M := Ω) (N := E) A
      gamma (a • x) = a • gamma x) :
    BalancedTensorProduct k A
      (BalancedTensorProduct k A (BalancedTensorProduct k A Ω Ω) Ω) E →ₗ[k] E :=
  cliffordIter2 gamma hgamma ∘ₗ
    map LinearMap.id gamma (fun _ _ ↦ rfl) hgamma ∘ₗ
    assoc.toLinearMap

@[simp] theorem cliffordIter3_tmul (gamma : BalancedTensorProduct k A Ω E →ₗ[k] E)
    (hgamma : ∀ (a : A) (x : BalancedTensorProduct k A Ω E),
      let _ := leftModule (k := k) (A := A) (M := Ω) (N := E) A
      gamma (a • x) = a • gamma x) (ω₁ ω₂ ω₃ : Ω) (s : E) :
    cliffordIter3 gamma hgamma (tmul k A (tmul k A (tmul k A ω₁ ω₂) ω₃) s) =
      gamma (tmul k A ω₁ (gamma (tmul k A ω₂ (gamma (tmul k A ω₃ s))))) := by
  simp [cliffordIter3]

/-- Threefold-iterated Clifford multiplication is left `A`-linear. -/
theorem cliffordIter3_smul_left (gamma : BalancedTensorProduct k A Ω E →ₗ[k] E)
    (hgamma : ∀ (a : A) (x : BalancedTensorProduct k A Ω E),
      let _ := leftModule (k := k) (A := A) (M := Ω) (N := E) A
      gamma (a • x) = a • gamma x) (a : A)
    (x : BalancedTensorProduct k A
      (BalancedTensorProduct k A (BalancedTensorProduct k A Ω Ω) Ω) E) :
    cliffordIter3 gamma hgamma (a • x) = a • cliffordIter3 gamma hgamma x := by
  simp only [cliffordIter3, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [assoc_smul_left A, map_smul_left A LinearMap.id gamma (fun _ _ ↦ rfl) hgamma
    (fun _ _ ↦ rfl), cliffordIter2_smul_left]

/-- Compatibility between a bimodule connection `nabla` on `Ω`, a spin connection `nablaSp` on
`E`, and Clifford multiplication `gamma`: `(id ⊗_A gamma) ∘ (nabla ⊗ nablaSp) = nablaSp ∘ gamma`. -/
def IsCliffordCompatible [Algebra k A] {d : BimoduleDerivation k A Ω}
    (nabla : BimoduleConnection d Ω) (nablaSp : LeftConnection d E)
    (gamma : BalancedTensorProduct k A Ω E →ₗ[k] E)
    (hgamma : ∀ (a : A) (x : BalancedTensorProduct k A Ω E),
      let _ := leftModule (k := k) (A := A) (M := Ω) (N := E) A
      gamma (a • x) = a • gamma x) : Prop :=
  ∀ x : BalancedTensorProduct k A Ω E,
    map LinearMap.id gamma (fun _ _ ↦ rfl) hgamma
      ((LeftConnection.tensor nabla nablaSp) x) = nablaSp (gamma x)

theorem isCliffordCompatible_iff_tmul [Algebra k A] {d : BimoduleDerivation k A Ω}
    (nabla : BimoduleConnection d Ω) (nablaSp : LeftConnection d E)
    (gamma : BalancedTensorProduct k A Ω E →ₗ[k] E)
    (hgamma : ∀ (a : A) (x : BalancedTensorProduct k A Ω E),
      let _ := leftModule (k := k) (A := A) (M := Ω) (N := E) A
      gamma (a • x) = a • gamma x) :
    IsCliffordCompatible nabla nablaSp gamma hgamma ↔
      ∀ (ω : Ω) (s : E),
        map LinearMap.id gamma (fun _ _ ↦ rfl) hgamma
          ((LeftConnection.tensor nabla nablaSp) (tmul k A ω s)) =
        nablaSp (gamma (tmul k A ω s)) := by
  refine ⟨fun h ω s ↦ h (tmul k A ω s), fun h x ↦ ?_⟩
  induction x using induction_on with
  | ht ω s => exact h ω s
  | ha x y hx hy => simp only [map_add, hx, hy]

end CliffordIter

section CliffordRel

attribute [local instance 100]
  leftModule rightModule leftSMulCommClass rightSMulCommClass outerSMulCommClass

variable {k : Type u} {A : Type v} {Ω : Type w}
  [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup Ω] [Module k Ω] [Module A Ω] [Module Aᵐᵒᵖ Ω]
  [IsScalarTower k A Ω] [IsScalarTower k Aᵐᵒᵖ Ω]
  [SMulCommClass A k Ω] [SMulCommClass Aᵐᵒᵖ k Ω] [SMulCommClass A Aᵐᵒᵖ Ω]

/-- Clifford relations for `gamma : Ω ⊗_A E → E` with respect to a bimodule metric `g` and
braiding `sigma`: `γ_{[2]}(x ⊗_A s) + γ_{[2]}(sigma x ⊗_A s) = -2 (g⁻¹ x • s)`. -/
def SatisfiesCliffordRelations {E : Type w'} [AddCommGroup E] [Module k E] [Module A E]
    (g : BimoduleMetric k A Ω)
    (sigma : BalancedTensorProduct k A Ω Ω →ₗ[k] BalancedTensorProduct k A Ω Ω)
    (gamma : BalancedTensorProduct k A Ω E →ₗ[k] E)
    (hgamma : ∀ (a : A) (x : BalancedTensorProduct k A Ω E),
      let _ := leftModule (k := k) (A := A) (M := Ω) (N := E) A
      gamma (a • x) = a • gamma x) : Prop :=
  ∀ (x : BalancedTensorProduct k A Ω Ω) (s : E),
    cliffordIter2 gamma hgamma (tmul k A x s) +
      cliffordIter2 gamma hgamma (tmul k A (sigma x) s) =
    -((2 : k) • (g.inv x • s))

theorem satisfiesCliffordRelations_iff_tmul {E : Type w'} [AddCommGroup E] [Module k E]
    [Module A E] (g : BimoduleMetric k A Ω)
    (sigma : BalancedTensorProduct k A Ω Ω →ₗ[k] BalancedTensorProduct k A Ω Ω)
    (gamma : BalancedTensorProduct k A Ω E →ₗ[k] E)
    (hgamma : ∀ (a : A) (x : BalancedTensorProduct k A Ω E),
      let _ := leftModule (k := k) (A := A) (M := Ω) (N := E) A
      gamma (a • x) = a • gamma x) :
    SatisfiesCliffordRelations g sigma gamma hgamma ↔
      ∀ (ω₁ ω₂ : Ω) (s : E),
        gamma (tmul k A ω₁ (gamma (tmul k A ω₂ s))) +
          cliffordIter2 gamma hgamma (tmul k A (sigma (tmul k A ω₁ ω₂)) s) =
        -((2 : k) • (g.inv (tmul k A ω₁ ω₂) • s)) := by
  refine ⟨fun h ω₁ ω₂ s ↦ by simpa [cliffordIter2_tmul] using h (tmul k A ω₁ ω₂) s,
    fun h x s ↦ ?_⟩
  induction x using induction_on with
  | ht ω₁ ω₂ => simpa [cliffordIter2_tmul] using h ω₁ ω₂ s
  | ha x y hx hy =>
    simp only [add_tmul, map_add, add_smul, smul_add, neg_add]
    rw [← hx, ← hy]
    abel

/-- A spinorial structure on a left `A`-module `E` over a noncommutative Riemannian structure `R`:
a spin connection `spinConn` and left `A`-linear Clifford multiplication `clifford` satisfying the
Clifford relations and Clifford compatibility. -/
structure SpinorialStructure {d : BimoduleDerivation k A Ω}
    (R : RiemannianStructure d) (E : Type w')
    [AddCommGroup E] [Module k E] [Module A E] where
  /-- The spin connection `∇^{sp} : E → Ω ⊗_A E`. -/
  spinConn : LeftConnection d E
  /-- Clifford multiplication `γ : Ω ⊗_A E → E`. -/
  clifford : BalancedTensorProduct k A Ω E →ₗ[k] E
  /-- Left `A`-linearity of Clifford multiplication. -/
  clifford_smul_left (a : A) (x : BalancedTensorProduct k A Ω E) :
    let _ := leftModule (k := k) (A := A) (M := Ω) (N := E) A
    clifford (a • x) = a • clifford x
  /-- Clifford relations with respect to `R.metric` and `R.connection.braiding`. -/
  clifford_rels : SatisfiesCliffordRelations R.metric R.connection.braiding
    clifford clifford_smul_left
  /-- Compatibility of `clifford` with `R.connection` and `spinConn`. -/
  clifford_comp : IsCliffordCompatible R.connection spinConn clifford clifford_smul_left

end CliffordRel

section Dirac

variable {k : Type u} {A : Type v} {Ω : Type w} {E : Type w'}
  [CommRing k] [Semiring A] [Algebra k A]
  [AddCommGroup Ω] [Module k Ω] [Module A Ω] [Module Aᵐᵒᵖ Ω]
  [SMulCommClass A k Ω] [SMulCommClass A Aᵐᵒᵖ Ω]
  [AddCommGroup E] [Module k E] [Module A E]

/-- The Dirac operator `D = gamma ∘ nablaSp : E → E` associated with a spin connection `nablaSp`
and Clifford multiplication `gamma`. -/
def diracOperator {d : BimoduleDerivation k A Ω}
    (nablaSp : LeftConnection d E) (gamma : BalancedTensorProduct k A Ω E →ₗ[k] E) :
    E →ₗ[k] E :=
  gamma ∘ₗ nablaSp.toLinearMap

@[simp] theorem diracOperator_apply {d : BimoduleDerivation k A Ω}
    (nablaSp : LeftConnection d E) (gamma : BalancedTensorProduct k A Ω E →ₗ[k] E) (s : E) :
    diracOperator nablaSp gamma s = gamma (nablaSp s) := by rfl

/-- Leibniz rule for the Dirac operator: `D (a • s) = gamma (d a ⊗_A s) + a • D s`. -/
theorem diracOperator_smul {d : BimoduleDerivation k A Ω}
    (nablaSp : LeftConnection d E) (gamma : BalancedTensorProduct k A Ω E →ₗ[k] E)
    (hgamma : ∀ (a : A) (x : BalancedTensorProduct k A Ω E),
      let _ := leftModule (k := k) (A := A) (M := Ω) (N := E) A
      gamma (a • x) = a • gamma x) (a : A) (s : E) :
    diracOperator nablaSp gamma (a • s) =
      gamma (tmul k A (d a) s) + a • diracOperator nablaSp gamma s := by
  rw [diracOperator_apply, diracOperator_apply, nablaSp.leibniz_left a s, map_add, hgamma]

end Dirac

section SpinorDirac

variable {k : Type u} {A : Type v} {Ω : Type w} {E : Type w'}
  [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup Ω] [Module k Ω] [Module A Ω] [Module Aᵐᵒᵖ Ω]
  [IsScalarTower k A Ω] [IsScalarTower k Aᵐᵒᵖ Ω]
  [SMulCommClass A k Ω] [SMulCommClass Aᵐᵒᵖ k Ω] [SMulCommClass A Aᵐᵒᵖ Ω]
  [AddCommGroup E] [Module k E] [Module A E]

/-- The Dirac operator associated with a bundled `SpinorialStructure`. -/
def SpinorialStructure.diracOperator {d : BimoduleDerivation k A Ω}
    {R : RiemannianStructure d} (S : SpinorialStructure R E) : E →ₗ[k] E :=
  TauCeti.diracOperator S.spinConn S.clifford

@[simp] theorem SpinorialStructure.diracOperator_apply {d : BimoduleDerivation k A Ω}
    {R : RiemannianStructure d} (S : SpinorialStructure R E) (s : E) :
    S.diracOperator s = S.clifford (S.spinConn s) := by rfl

/-- Leibniz rule for the Dirac operator of a `SpinorialStructure`. -/
theorem SpinorialStructure.diracOperator_smul {d : BimoduleDerivation k A Ω}
    {R : RiemannianStructure d} (S : SpinorialStructure R E) (a : A) (s : E) :
    S.diracOperator (a • s) = S.clifford (tmul k A (d a) s) + a • S.diracOperator s :=
  TauCeti.diracOperator_smul S.spinConn S.clifford S.clifford_smul_left a s

end SpinorDirac

/-! ### 1D flat polynomial Riemannian and spinorial structures and witnesses -/

section PolynomialWitnesses

variable (k : Type u) [CommRing k]

/-- The flat Euclidean bimodule metric `g = 1 ⊗ 1` with inverse `lid` on `Polynomial k`. -/
noncomputable def polynomialMetric : BimoduleMetric k (Polynomial k) (Polynomial k) where
  metric := tmul k (Polynomial k) 1 1
  metric_central a := by
    let _ := leftModule (k := k) (A := Polynomial k) (M := Polynomial k)
      (N := Polynomial k) (Polynomial k)
    let _ := rightModule (k := k) (A := Polynomial k) (M := Polynomial k)
      (N := Polynomial k) (Polynomial k)ᵐᵒᵖ
    dsimp only
    rw [smul_tmul_left, smul_tmul_right, smul_eq_mul, MulOpposite.smul_eq_mul_unop, unop_op,
      mul_one, one_mul]
    simpa [smul_eq_mul, MulOpposite.smul_eq_mul_unop] using
      balance k (Polynomial k) a (1 : Polynomial k) (1 : Polynomial k)
  inv := (lid k (Polynomial k) (Polynomial k)).toLinearMap
  inv_smul_left a x := by
    simpa only [LinearEquiv.coe_toLinearMap, smul_eq_mul] using
      lid_smul_left k (Polynomial k) (Polynomial k) a x
  inv_smul_right a x := by
    simpa only [LinearEquiv.coe_toLinearMap, MulOpposite.smul_eq_mul_unop, unop_op] using
      lid_smul_right k (Polynomial k) (Polynomial k) (Polynomial k)ᵐᵒᵖ (op a) x
  left_contract ω := by
    rw [leftMetricContract_tmul]
    simp [MulOpposite.smul_eq_mul_unop]
  right_contract ω := by
    rw [rightMetricContract_tmul]
    simp

@[simp] theorem polynomialMetric_metric :
    (polynomialMetric k).metric = tmul k (Polynomial k) 1 1 := by rfl

@[simp] theorem polynomialMetric_inv_tmul (p q : Polynomial k) :
    (polynomialMetric k).inv (tmul k (Polynomial k) p q) = p * q := by
  change lid k (Polynomial k) (Polynomial k) (tmul k (Polynomial k) p q) = p * q
  simp

/-- The flat 1D Riemannian structure on `Polynomial k` with metric `polynomialMetric k` and
canonical regular connection `BimoduleConnection.regular`. -/
noncomputable def polynomialRiemannianStructure :
    RiemannianStructure (polynomialDerivativeBimoduleDerivation k) where
  metric := polynomialMetric k
  connection := BimoduleConnection.regular (polynomialDerivativeBimoduleDerivation k)
  symmetric := by
    rw [isMetricSymmetric_iff_tmul]
    intro p q
    simp [BimoduleConnection.regular_braiding_tmul]
  compatible := by
    rw [isMetricCompatible_iff_tmul]
    intro p q
    rw [BimoduleConnection.tensor_tmul, BimoduleConnection.regular_apply,
      BimoduleConnection.regular_apply, assoc_tmul, BimoduleConnection.braidingRight_tmul,
      BimoduleConnection.regular_braiding_tmul, assoc_tmul, map_add, metricCompatMap_tmul,
      metricCompatMap_tmul, polynomialMetric_inv_tmul, polynomialMetric_inv_tmul,
      polynomialMetric_inv_tmul]
    simp [MulOpposite.smul_eq_mul_unop, add_comm]

/-- A 1D flat spinorial structure on `Polynomial k` for any scalar `c : k` with `c * c = -1`,
given by the regular spin connection and Clifford multiplication `γ(ω ⊗ s) = c • (ω * s)`. -/
noncomputable def polynomialSpinorialStructure (c : k) (hc : c * c = -1) :
    SpinorialStructure (polynomialRiemannianStructure k) (Polynomial k) where
  spinConn :=
    (BimoduleConnection.regular (polynomialDerivativeBimoduleDerivation k)).toLeftConnection
  clifford := c • (lid k (Polynomial k) (Polynomial k)).toLinearMap
  clifford_smul_left a x := by
    let _ := leftModule (k := k) (A := Polynomial k) (M := Polynomial k)
      (N := Polynomial k) (Polynomial k)
    dsimp only
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
      lid_smul_left k (Polynomial k) (Polynomial k) a x, smul_comm]
  clifford_rels := by
    rw [satisfiesCliffordRelations_iff_tmul]
    intro ω₁ ω₂ s
    let _ := rightModule (k := k) (A := Polynomial k) (M := Polynomial k)
      (N := Polynomial k) (Polynomial k)ᵐᵒᵖ
    change c • (lid k (Polynomial k) (Polynomial k)
        (tmul k (Polynomial k) ω₁ (c • lid k (Polynomial k) (Polynomial k)
          (tmul k (Polynomial k) ω₂ s)))) +
      cliffordIter2 (c • (lid k (Polynomial k) (Polynomial k)).toLinearMap) _
        (tmul k (Polynomial k)
          ((BimoduleConnection.regular (polynomialDerivativeBimoduleDerivation k)).braiding
            (tmul k (Polynomial k) ω₁ ω₂)) s) =
      -((2 : k) • ((polynomialMetric k).inv (tmul k (Polynomial k) ω₁ ω₂) • s))
    rw [BimoduleConnection.regular_braiding_tmul, cliffordIter2_tmul, polynomialMetric_inv_tmul]
    simp only [LinearMap.smul_apply, LinearEquiv.coe_toLinearMap, tmul_smul, map_smul, lid_tmul,
      smul_eq_mul, one_mul, ← mul_smul, hc, neg_one_smul, two_smul, neg_add, mul_assoc]
  clifford_comp := by
    rw [isCliffordCompatible_iff_tmul]
    intro ω s
    let _ := leftModule (k := k) (A := Polynomial k) (M := Polynomial k)
      (N := Polynomial k) (Polynomial k)
    let _ := rightModule (k := k) (A := Polynomial k) (M := Polynomial k)
      (N := Polynomial k) (Polynomial k)ᵐᵒᵖ
    change map LinearMap.id (c • (lid k (Polynomial k) (Polynomial k)).toLinearMap) _ _
        ((LeftConnection.tensor
            (BimoduleConnection.regular (polynomialDerivativeBimoduleDerivation k))
            (BimoduleConnection.regular
              (polynomialDerivativeBimoduleDerivation k)).toLeftConnection)
          (tmul k (Polynomial k) ω s)) =
      BimoduleConnection.regular (polynomialDerivativeBimoduleDerivation k)
        (c • lid k (Polynomial k) (Polynomial k) (tmul k (Polynomial k) ω s))
    rw [LeftConnection.tensor_tmul, BimoduleConnection.coe_toLeftConnection,
      BimoduleConnection.regular_apply, BimoduleConnection.regular_apply, assoc_tmul,
      BimoduleConnection.braidingRight_tmul, BimoduleConnection.regular_braiding_tmul, assoc_tmul,
      map_add, map_tmul, map_tmul, lid_tmul, BimoduleConnection.map_smul,
      BimoduleConnection.regular_apply]
    simp only [LinearMap.id_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap, lid_tmul,
      smul_eq_mul, one_mul, tmul_smul, ← smul_add,
      polynomialDerivativeBimoduleDerivation_apply, Polynomial.derivative_mul]
    have hbal : tmul k (Polynomial k) (Polynomial.derivative ω) s =
        tmul k (Polynomial k) (Polynomial.derivative ω * s) 1 := by
      simpa [smul_eq_mul, MulOpposite.smul_eq_mul_unop] using
        (balance k (Polynomial k) s (Polynomial.derivative ω) (1 : Polynomial k)).symm
    rw [hbal, ← add_tmul]

/-- Positive `[Nontrivial]` witness: the 1D flat spinorial structure on `Polynomial ℂ` with
Clifford multiplication `ω ⊗ s ↦ I • (ω * s)` and Dirac operator `D(p) = I • p'`. -/
noncomputable def complexPolynomialSpinorialStructure :
    SpinorialStructure (polynomialRiemannianStructure ℂ) (Polynomial ℂ) :=
  polynomialSpinorialStructure ℂ Complex.I Complex.I_mul_I

/-- The Dirac operator of `complexPolynomialSpinorialStructure` sends `X` to `C I ≠ 0`. -/
theorem complexPolynomialSpinorialStructure_dirac_X :
    complexPolynomialSpinorialStructure.diracOperator Polynomial.X = Polynomial.C Complex.I := by
  rw [SpinorialStructure.diracOperator_apply]
  change Complex.I • lid ℂ (Polynomial ℂ) (Polynomial ℂ)
      (BimoduleConnection.regular (polynomialDerivativeBimoduleDerivation ℂ) Polynomial.X) =
    Polynomial.C Complex.I
  rw [BimoduleConnection.regular_apply, lid_tmul]
  simp [Polynomial.smul_eq_C_mul]

/-- Non-vanishing witness for the Dirac operator on `Polynomial ℂ`. -/
theorem complexPolynomialSpinorialStructure_dirac_X_ne_zero :
    complexPolynomialSpinorialStructure.diracOperator Polynomial.X ≠ 0 := by
  rw [complexPolynomialSpinorialStructure_dirac_X]
  exact Polynomial.C_ne_zero.mpr Complex.I_ne_zero

/-- Negative `[Nontrivial]` witness: when `(2 : k) ≠ 0`, the zero map fails the Clifford relations
for `polynomialRiemannianStructure k`. -/
theorem not_satisfiesCliffordRelations_zero_polynomial (h2 : (2 : k) ≠ 0) :
    ¬ SatisfiesCliffordRelations (polynomialMetric k)
      (polynomialRiemannianStructure k).connection.braiding
      (0 : BalancedTensorProduct k (Polynomial k) (Polynomial k) (Polynomial k) →ₗ[k] Polynomial k)
      (fun _ _ ↦ by simp) := by
  intro h
  have h1 := h (tmul k (Polynomial k) 1 1) 1
  simp only [cliffordIter2, LinearMap.comp_apply, LinearMap.zero_apply, add_zero,
    polynomialMetric_inv_tmul, mul_one, one_smul, zero_eq_neg] at h1
  have hc := congrArg (fun p : Polynomial k ↦ p.coeff 0) h1
  exact h2 (by simpa using hc)

end PolynomialWitnesses

end TauCeti
