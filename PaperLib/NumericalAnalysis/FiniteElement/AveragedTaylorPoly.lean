module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Ciarlet Finite Elements and Sobolev Averaged Taylor Polynomials

Constructs the Ciarlet finite element triple `(K, P, N)` on `EuclideanSpace ℝ (Fin n)` with a
concrete non-degenerate one-dimensional `P_1` interval witness, defines the Sobolev averaged Taylor
polynomial `averagedTaylorPoly` on balls inside open domains, proves that it is realized by a
multivariate polynomial of total degree at most `m - 1` (hence at most `m`), and establishes its
smoothness and higher-order derivative commutation identity
`D^i (Q^m_{B(x₀, ρ)} f) = Q^{m - i}_{B(x₀, ρ)} (D^i f)`.

## Main declarations

* **Ciarlet finite elements**: `FiniteElement.CiarletElement`,
  `FiniteElement.CiarletElement.nodalEvalMap`, `FiniteElement.CiarletElement.nodalEvalMap_apply`,
  `FiniteElement.CiarletElement.finrank_shapeSpace`,
  `FiniteElement.CiarletElement.isUnisolvent`,
  `FiniteElement.exists_ciarletElement_interval_p1`.
* **Averaged Taylor polynomials**: `FiniteElement.averagedTaylorPoly`,
  `FiniteElement.averagedTaylorPoly_def`, `FiniteElement.averagedTaylorPoly_zero`,
  `FiniteElement.exists_mvPolynomial_averagedTaylorPoly`,
  `FiniteElement.exists_mvPolynomial_averagedTaylorPoly_of_contDiffOn`,
  `FiniteElement.contDiff_averagedTaylorPoly_of_contDiffOn`,
  `FiniteElement.iteratedFDeriv_averagedTaylorPoly_eq`,
  `FiniteElement.iteratedFDeriv_averagedTaylorPoly_eq_zero`.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Nat Topology

namespace FiniteElement

/-! ### 1. Ciarlet Finite Element Triple and 1D `P_1` Witness -/

section Ciarlet

/-- A Ciarlet finite element triple `(K, P, N)` on `EuclideanSpace ℝ (Fin n)`, consisting of a
compact element domain `K` with nonempty interior, a finite-dimensional shape function space
`P ⊂ (ℝ^n → ℝ)`, and a basis of nodal linear functionals `N_0, …, N_{d-1}` of `P^*`. -/
structure CiarletElement (n : ℕ) where
  /-- Geometric element domain `K ⊂ ℝ^n`. -/
  domain : Set (EuclideanSpace ℝ (Fin n))
  /-- Compactness of the element domain `K`. -/
  isCompact_domain : IsCompact domain
  /-- Nonemptiness of the interior of `K`. -/
  nonempty_interior_domain : (interior domain).Nonempty
  /-- Finite-dimensional shape function space `P ⊂ (ℝ^n → ℝ)`. -/
  shapeSpace : Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ)
  /-- Finite-dimensionality of the shape function space `P`. -/
  finiteDimensional_shapeSpace : FiniteDimensional ℝ shapeSpace
  /-- Number of nodal degrees of freedom `dim P`. -/
  nodalCount : ℕ
  /-- Nodal linear functionals `N_i : P →ₗ[ℝ] ℝ`. -/
  nodalVars : Fin nodalCount → (shapeSpace →ₗ[ℝ] ℝ)
  /-- Unisolvency: the nodal functionals form a basis of the dual space `P^*`. -/
  isBasis_nodalVars :
    ∃ b : Module.Basis (Fin nodalCount) ℝ (Module.Dual ℝ shapeSpace), ∀ i, b i = nodalVars i

attribute [instance] CiarletElement.finiteDimensional_shapeSpace

/-- The nodal evaluation map `P →ₗ[ℝ] (Fin nodalCount → ℝ)` sending `p` to `i ↦ N_i(p)`. -/
def CiarletElement.nodalEvalMap {n : ℕ} (E : CiarletElement n) :
    E.shapeSpace →ₗ[ℝ] (Fin E.nodalCount → ℝ) where
  toFun p i := E.nodalVars i p
  map_add' p q := by ext i; exact map_add (E.nodalVars i) p q
  map_smul' c p := by ext i; exact map_smul (E.nodalVars i) c p

/-- Coordinate evaluation of `CiarletElement.nodalEvalMap`. -/
@[simp, grind =]
theorem CiarletElement.nodalEvalMap_apply {n : ℕ} (E : CiarletElement n)
    (p : E.shapeSpace) (i : Fin E.nodalCount) :
    E.nodalEvalMap p i = E.nodalVars i p := by
  dsimp [CiarletElement.nodalEvalMap]

/-- The dimension of the shape function space equals `E.nodalCount`. -/
theorem CiarletElement.finrank_shapeSpace {n : ℕ} (E : CiarletElement n) :
    Module.finrank ℝ E.shapeSpace = E.nodalCount := by
  obtain ⟨b, -⟩ := E.isBasis_nodalVars
  have hdual : Module.finrank ℝ (Module.Dual ℝ E.shapeSpace) = E.nodalCount := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  rwa [Subspace.dual_finrank_eq] at hdual

/-- Every Ciarlet finite element has a bijective nodal evaluation map. -/
theorem CiarletElement.isUnisolvent {n : ℕ} (E : CiarletElement n) :
    Function.Bijective E.nodalEvalMap := by
  have hinj : Function.Injective E.nodalEvalMap := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    obtain ⟨b, hb⟩ := E.isBasis_nodalVars
    apply (Module.evalEquiv ℝ E.shapeSpace).injective
    ext f
    rw [Module.evalEquiv_apply, Module.Dual.eval_apply, map_zero, ← b.sum_repr f,
      LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [LinearMap.smul_apply, hb i, smul_eq_mul, ← E.nodalEvalMap_apply p i, hp, Pi.zero_apply,
      mul_zero]
  have hcard : Module.finrank ℝ E.shapeSpace = Module.finrank ℝ (Fin E.nodalCount → ℝ) := by
    rw [E.finrank_shapeSpace, Module.finrank_pi, Fintype.card_fin]
  refine ⟨hinj, LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker E.nodalEvalMap
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero] at hrk
  exact hrk.trans hcard

/-- Concrete non-degenerate one-dimensional `P_1` Ciarlet finite element on `[0, 1]` with shape
space `span {1, x ↦ x 0}` and endpoint evaluations at `0` and `1`. -/
theorem exists_ciarletElement_interval_p1 :
    ∃ (E : CiarletElement 1) (hcount : E.nodalCount = 2),
      E.domain = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} ∧
      E.shapeSpace = Submodule.span ℝ {(fun _ ↦ (1 : ℝ)), (fun x ↦ x 0)} ∧
      ∀ p : E.shapeSpace,
        E.nodalVars (hcount ▸ (0 : Fin 2)) p = p.1 (WithLp.toLp 2 fun _ ↦ 0) ∧
        E.nodalVars (hcount ▸ (1 : Fin 2)) p = p.1 (WithLp.toLp 2 fun _ ↦ 1) := by
  let K : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (0 : ℝ) 1}
  let f₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
  let f₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  let P : Submodule ℝ (EuclideanSpace ℝ (Fin 1) → ℝ) := Submodule.span ℝ {f₀, f₁}
  have hP_fd : FiniteDimensional ℝ P := FiniteDimensional.span_of_finite ℝ (by simp)
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 0
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  let ev₀ : P →ₗ[ℝ] ℝ := (LinearMap.proj x₀).domRestrict P
  let ev₁ : P →ₗ[ℝ] ℝ := (LinearMap.proj x₁).domRestrict P
  let N : Fin 2 → (P →ₗ[ℝ] ℝ) := fun i ↦ if i = 0 then ev₀ else ev₁
  have hf₀ : f₀ ∈ P := Submodule.subset_span (by simp)
  have hf₁ : f₁ ∈ P := Submodule.subset_span (by simp)
  have hli : LinearIndependent ℝ N := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := LinearMap.congr_fun hc ⟨f₀, hf₀⟩
    have h1 := LinearMap.congr_fun hc ⟨f₁, hf₁⟩
    simp only [Fin.sum_univ_two, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, smul_eq_mul, N, ev₀, ev₁, f₀, f₁, x₀, x₁] at h0 h1
    intro i; fin_cases i <;> simp at h0 h1 ⊢ <;> linarith
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range N) := by
    intro f _
    have hdecomp : f = (f ⟨f₀, hf₀⟩ - f ⟨f₁, hf₁⟩) • ev₀ + (f ⟨f₁, hf₁⟩) • ev₁ := by
      ext p
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp p.2
      have hp : p = a • ⟨f₀, hf₀⟩ + b • ⟨f₁, hf₁⟩ := Subtype.ext hab.symm
      rw [hp]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        ev₀, ev₁, f₀, f₁, x₀, x₁]
      dsimp; ring
    rw [hdecomp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp [N]⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp [N]⟩))
  have hcoord : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 :=
    (continuous_apply 0).comp
      (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearEquiv.continuous
  have hK_eq : K = (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) '' Icc (0 : ℝ) 1 := by
    ext x; simp only [K, mem_ofPred_eq, mem_image]
    refine ⟨fun hx ↦ ⟨x 0, hx, by ext i; fin_cases i; rfl⟩, ?_⟩
    rintro ⟨t, ht, rfl⟩; exact ht
  have hK_comp : IsCompact K := by
    rw [hK_eq]
    exact isCompact_Icc.image
      ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
        (continuous_pi fun _ ↦ continuous_id))
  have hK_int : (interior K).Nonempty := by
    refine ⟨WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ), mem_interior.mpr ?_⟩
    exact ⟨{x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioo (0 : ℝ) 1},
      fun _ hx ↦ Ioo_subset_Icc_self hx, isOpen_Ioo.preimage hcoord, by simp; norm_num⟩
  refine ⟨{
    domain := K, isCompact_domain := hK_comp, nonempty_interior_domain := hK_int,
    shapeSpace := P, finiteDimensional_shapeSpace := hP_fd, nodalCount := 2, nodalVars := N,
    isBasis_nodalVars := ⟨Module.Basis.mk hli hsp, fun i ↦ by rw [Module.Basis.coe_mk]⟩
  }, rfl, rfl, rfl, fun p ↦ ⟨by simp [N, ev₀, x₀], by simp [N, ev₁, x₁]⟩⟩

end Ciarlet

/-! ### 2. Averaged Taylor Polynomial and Multivariate Polynomial Realization -/

section AveragedTaylor

/-- The order-`m` Sobolev averaged Taylor polynomial `Q^m_{B(x₀, ρ)} u` of `u : ℝ^n → ℝ` over the
open ball `Metric.ball x₀ ρ`. For `m = 0` this is identically `0`; for `m ≥ 1` it is a polynomial
of total degree at most `m - 1`. -/
def averagedTaylorPoly {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (m : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (volume.real (Metric.ball x₀ ρ))⁻¹ *
    ∫ y in Metric.ball x₀ ρ, ∑ j ∈ Finset.range m,
      ((j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j u y (fun _ ↦ x - y))

/-- Definitional expansion of `averagedTaylorPoly`. -/
theorem averagedTaylorPoly_def {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (m : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    averagedTaylorPoly x₀ ρ m u x =
      (volume.real (Metric.ball x₀ ρ))⁻¹ *
        ∫ y in Metric.ball x₀ ρ, ∑ j ∈ Finset.range m,
          ((j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j u y (fun _ ↦ x - y)) := by
  dsimp [averagedTaylorPoly]

/-- At order `m = 0`, `averagedTaylorPoly` vanishes identically. -/
@[simp, grind =]
theorem averagedTaylorPoly_zero {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    averagedTaylorPoly x₀ ρ 0 u x = 0 := by
  simp [averagedTaylorPoly_def]

private def taylorPointPoly {n : ℕ} (m : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : MvPolynomial (Fin n) ℝ :=
  ∑ j ∈ Finset.range m, ∑ σ : Fin j → Fin n,
    MvPolynomial.C ((j.factorial : ℝ)⁻¹ *
      iteratedFDeriv ℝ j u y (fun r ↦ EuclideanSpace.single (σ r) (1 : ℝ))) *
      ∏ r : Fin j, (MvPolynomial.X (σ r) - MvPolynomial.C (y (σ r)))

private lemma totalDegree_finsetProd_le {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private lemma taylorPointPoly_mem_restrictTotalDegree {n : ℕ} (m : ℕ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    taylorPointPoly m u y ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ (m - 1) := by
  refine Submodule.sum_mem _ fun j hj ↦ Submodule.sum_mem _ fun σ _ ↦ ?_
  have hj_le : j ≤ m - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hj)
  rw [MvPolynomial.mem_restrictTotalDegree]
  calc (MvPolynomial.C ((j.factorial : ℝ)⁻¹ *
          iteratedFDeriv ℝ j u y (fun r ↦ EuclideanSpace.single (σ r) (1 : ℝ))) *
          ∏ r : Fin j, (MvPolynomial.X (σ r) - MvPolynomial.C (y (σ r)))).totalDegree
      ≤ (MvPolynomial.C _).totalDegree +
          (∏ r : Fin j, (MvPolynomial.X (σ r) - MvPolynomial.C (y (σ r)))).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + ∑ r : Fin j, (MvPolynomial.X (σ r) - MvPolynomial.C (y (σ r))).totalDegree := by
        simp only [MvPolynomial.totalDegree_C, zero_add]
        exact totalDegree_finsetProd_le _ _
    _ ≤ ∑ _r : Fin j, (1 : ℕ) := by
        rw [zero_add]
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have hCneg : -(MvPolynomial.C (y.ofLp (σ r)) : MvPolynomial (Fin n) ℝ) =
            MvPolynomial.C (-y.ofLp (σ r)) := by
          ext; simp
        rw [sub_eq_add_neg, hCneg]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · have hX := MvPolynomial.totalDegree_X (R := ℝ) (σ r)
          omega
        · have hC := MvPolynomial.totalDegree_C (σ := Fin n) (-y.ofLp (σ r))
          omega
    _ = j := by simp
    _ ≤ m - 1 := hj_le

private lemma eval_taylorPointPoly {n : ℕ} (m : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (y x : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval (WithLp.ofLp x) (taylorPointPoly m u y) =
      ∑ j ∈ Finset.range m, ((j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j u y (fun _ ↦ x - y)) := by
  simp only [taylorPointPoly, map_sum, map_mul, map_prod, map_sub, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hxy : x - y = ∑ i : Fin n, (x i - y i) • EuclideanSpace.single i (1 : ℝ) := by
    ext a
    simp [PiLp.sub_apply, Finset.sum_apply, Pi.single_apply]
  have hml : iteratedFDeriv ℝ j u y (fun _ : Fin j ↦ x - y) =
      ∑ σ : Fin j → Fin n, (∏ r : Fin j, (x.ofLp (σ r) - y.ofLp (σ r))) *
        iteratedFDeriv ℝ j u y (fun r ↦ EuclideanSpace.single (σ r) (1 : ℝ)) := by
    conv_lhs => rw [hxy]
    change (iteratedFDeriv ℝ j u y).toMultilinearMap
      (fun _ : Fin j ↦ ∑ i : Fin n, (x i - y i) • EuclideanSpace.single i (1 : ℝ)) = _
    rw [(iteratedFDeriv ℝ j u y).toMultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    exact (iteratedFDeriv ℝ j u y).map_smul_univ
      (fun r ↦ x.ofLp (σ r) - y.ofLp (σ r)) (fun r ↦ EuclideanSpace.single (σ r) (1 : ℝ))
  rw [hml, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ by ring

private lemma continuous_prod_linear_coeff {n j : ℕ} (σ : Fin j → Fin n)
    (t : Finset (Fin j)) (s : Fin n →₀ ℕ) :
    Continuous fun y : EuclideanSpace ℝ (Fin n) ↦
      (∏ r ∈ t, (MvPolynomial.X (σ r) - MvPolynomial.C (y (σ r)))).coeff s := by
  classical
  induction t using Finset.induction_on generalizing s with
  | empty =>
    simp only [Finset.prod_empty]
    exact continuous_const
  | insert a t' ha ih =>
    have hcoord : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ y (σ a) :=
      (continuous_apply (σ a)).comp
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv.continuous
    have hstep : ∀ y : EuclideanSpace ℝ (Fin n),
        (∏ r ∈ insert a t', (MvPolynomial.X (σ r) - MvPolynomial.C (y (σ r)))).coeff s =
          (if Finsupp.single (σ a) 1 ≤ s then
            (∏ r ∈ t', (MvPolynomial.X (σ r) - MvPolynomial.C (y (σ r)))).coeff
              (s - Finsupp.single (σ a) 1)
          else 0) -
          y (σ a) * (∏ r ∈ t', (MvPolynomial.X (σ r) - MvPolynomial.C (y (σ r)))).coeff s :=
      fun y ↦ by
        rw [Finset.prod_insert ha, sub_mul]
        have hsub : ∀ p q : MvPolynomial (Fin n) ℝ, (p - q).coeff s = p.coeff s - q.coeff s :=
          fun p q ↦ by simp [AddMonoidAlgebra.coeff_sub]
        rw [hsub]
        let p := ∏ r ∈ t', (MvPolynomial.X (σ r) - MvPolynomial.C (y (σ r)))
        have hX : (MvPolynomial.X (σ a) * p).coeff s =
            if Finsupp.single (σ a) 1 ≤ s then
              p.coeff (s - Finsupp.single (σ a) 1)
            else 0 := by
          by_cases hs : Finsupp.single (σ a) 1 ≤ s
          · rw [ite_eq_left_iff.mpr (fun h ↦ (h hs).elim), ← add_tsub_cancel_of_le hs,
              add_tsub_cancel_left]
            have hcm := MvPolynomial.coeff_monomial_mul (s - Finsupp.single (σ a) 1)
              (Finsupp.single (σ a) 1) (1 : ℝ) p
            rw [one_mul] at hcm
            exact hcm
          · rw [ite_eq_right_iff.mpr (fun h ↦ (hs h).elim), MvPolynomial.coeff_mul]
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            rw [MvPolynomial.coeff_X]
            split_ifs with h1
            · exfalso
              have hsum := Finset.mem_antidiagonal.mp hx
              rw [← h1] at hsum
              exact hs (hsum ▸ le_self_add)
            · exact zero_mul _
        rw [hX, MvPolynomial.coeff_C_mul]
    simp_rw [hstep]
    refine Continuous.sub ?_ (hcoord.mul (ih s))
    by_cases hs : Finsupp.single (σ a) 1 ≤ s
    · simp only [hs, ↓reduceIte]; exact ih _
    · simp only [hs, ↓reduceIte]; exact continuous_const

private lemma integrableOn_taylorPointPoly_coeff {n : ℕ} (m : ℕ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {ρ : ℝ}
    (hint : ∀ j < m, IntegrableOn (fun y ↦ iteratedFDeriv ℝ j u y) (Metric.ball x₀ ρ) volume)
    (s : Fin n →₀ ℕ) :
    IntegrableOn (fun y ↦ (taylorPointPoly m u y).coeff s) (Metric.ball x₀ ρ) volume := by
  have hcoeff : ∀ y, (taylorPointPoly m u y).coeff s =
      ∑ j ∈ Finset.range m, ∑ σ : Fin j → Fin n,
        (∏ r : Fin j, (MvPolynomial.X (σ r) - MvPolynomial.C (y (σ r)))).coeff s *
          ((j.factorial : ℝ)⁻¹ *
            iteratedFDeriv ℝ j u y (fun r ↦ EuclideanSpace.single (σ r) (1 : ℝ))) := fun y ↦ by
    simp only [taylorPointPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun σ _ ↦ mul_comm _ _
  simp_rw [hcoeff]
  refine integrable_finsetSum _ fun j hj ↦ integrable_finsetSum _ fun σ _ ↦ ?_
  have hj_lt : j < m := Finset.mem_range.mp hj
  let e : Fin j → EuclideanSpace ℝ (Fin n) := fun r ↦ EuclideanSpace.single (σ r) (1 : ℝ)
  have h1 : IntegrableOn (fun y ↦ (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j u y e)
      (Metric.ball x₀ ρ) volume :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin n)) ℝ
      e).integrable_comp (hint j hj_lt)).const_mul _
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ ρ).exists_bound_of_continuousOn
    (continuous_prod_linear_coeff σ Finset.univ s).continuousOn
  refine h1.bdd_mul (c := M)
    (continuous_prod_linear_coeff σ Finset.univ s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  exact hM y (Metric.ball_subset_closedBall hy)

@[instance_reducible]
private def fintypeRestrictDeg (n d : ℕ) : Fintype {s : Fin n →₀ ℕ // s.degree ≤ d} := by
  have hfin : Finite {s : Fin n →₀ ℕ // s.degree ≤ d} := by
    refine Finite.of_injective
      (fun s : {s : Fin n →₀ ℕ // s.degree ≤ d} ↦ fun i : Fin n ↦ (⟨s.1 i, by
        have hle : s.1 i ≤ s.1.degree := by
          by_cases hi : i ∈ s.1.support
          · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
          · simp [Finsupp.notMem_support_iff.mp hi]
        have hdeg : s.1.degree ≤ d := s.2
        omega⟩ : Fin (d + 1)))
      fun s₁ s₂ h ↦ Subtype.ext (Finsupp.ext fun i ↦ congrArg Fin.val (congrFun h i))
  exact Fintype.ofFinite _

private lemma taylorPointPoly_expand {n : ℕ} (m : ℕ)
    [Fintype {s : Fin n →₀ ℕ // s.degree ≤ m - 1}] (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    taylorPointPoly m u y =
      ∑ s : {s : Fin n →₀ ℕ // s.degree ≤ m - 1},
        (taylorPointPoly m u y).coeff s.1 •
          (MvPolynomial.basisRestrictTotalDegree (Fin n) ℝ (m - 1) s : MvPolynomial (Fin n) ℝ) := by
  let b := MvPolynomial.basisRestrictTotalDegree (Fin n) ℝ (m - 1)
  have hsum := congrArg Subtype.val
    (b.sum_repr ⟨taylorPointPoly m u y, taylorPointPoly_mem_restrictTotalDegree m u y⟩)
  rw [Submodule.coe_sum] at hsum
  refine hsum.symm.trans (Finset.sum_congr rfl fun s _ ↦ ?_)
  rw [SetLike.val_smul, MvPolynomial.basisRestrictTotalDegree_repr_apply]

private lemma contDiffOn_continuousOn_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U)
    {m j : ℕ} {f : E → F} (hf : ContDiffOn ℝ (m : WithTop ℕ∞) f U) (hjm : j ≤ m) :
    ContinuousOn (iteratedFDeriv ℝ j f) U :=
  (hf.continuousOn_iteratedFDerivWithin
    (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hjm)) hU.uniqueDiffOn).congr
    fun _ hy ↦ (iteratedFDerivWithin_of_isOpen j hU hy).symm

private lemma averagedTaylorPoly_eq_sum_basis {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (m : ℕ) [Fintype {s : Fin n →₀ ℕ // s.degree ≤ m - 1}]
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hint : ∀ j < m, IntegrableOn (fun y ↦ iteratedFDeriv ℝ j u y) (Metric.ball x₀ ρ) volume)
    (x : EuclideanSpace ℝ (Fin n)) :
    averagedTaylorPoly x₀ ρ m u x =
      ∑ s : {s : Fin n →₀ ℕ // s.degree ≤ m - 1},
        ((volume.real (Metric.ball x₀ ρ))⁻¹ *
          ∫ y in Metric.ball x₀ ρ, (taylorPointPoly m u y).coeff s.1) *
          MvPolynomial.eval (WithLp.ofLp x)
            (MvPolynomial.basisRestrictTotalDegree (Fin n) ℝ (m - 1) s :
              MvPolynomial (Fin n) ℝ) := by
  let b := MvPolynomial.basisRestrictTotalDegree (Fin n) ℝ (m - 1)
  have hint_s : ∀ s ∈ (Finset.univ : Finset {s : Fin n →₀ ℕ // s.degree ≤ m - 1}),
      IntegrableOn (fun y ↦ (taylorPointPoly m u y).coeff s.1 *
        MvPolynomial.eval (WithLp.ofLp x) (b s : MvPolynomial (Fin n) ℝ))
        (Metric.ball x₀ ρ) volume := fun s _ ↦
    (integrableOn_taylorPointPoly_coeff m hint s.1).mul_const _
  have hsum : ∑ s : {s : Fin n →₀ ℕ // s.degree ≤ m - 1},
      ((volume.real (Metric.ball x₀ ρ))⁻¹ *
        ∫ y in Metric.ball x₀ ρ, (taylorPointPoly m u y).coeff s.1) *
        MvPolynomial.eval (WithLp.ofLp x) (b s : MvPolynomial (Fin n) ℝ) =
      (volume.real (Metric.ball x₀ ρ))⁻¹ *
        ∑ s : {s : Fin n →₀ ℕ // s.degree ≤ m - 1},
          ∫ y in Metric.ball x₀ ρ, (taylorPointPoly m u y).coeff s.1 *
            MvPolynomial.eval (WithLp.ofLp x) (b s : MvPolynomial (Fin n) ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [mul_assoc, ← integral_mul_const]
  rw [hsum, ← integral_finsetSum Finset.univ hint_s, averagedTaylorPoly_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
  conv_lhs => rw [← eval_taylorPointPoly, taylorPointPoly_expand m u y]
  simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  rfl

/-- The averaged Taylor polynomial `averagedTaylorPoly x₀ ρ m u` is realized everywhere by a
multivariate polynomial `P : MvPolynomial (Fin n) ℝ` of total degree at most `m - 1` (hence at most
`m`), whenever the derivatives `iteratedFDeriv ℝ j u` for `j < m` are integrable on `ball x₀ ρ`. -/
theorem exists_mvPolynomial_averagedTaylorPoly {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (m : ℕ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hint : ∀ j < m, IntegrableOn (fun y ↦ iteratedFDeriv ℝ j u y) (Metric.ball x₀ ρ) volume) :
    ∃ P : MvPolynomial (Fin n) ℝ,
      P.totalDegree ≤ m - 1 ∧
      P.totalDegree ≤ m ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        MvPolynomial.eval (WithLp.ofLp x) P = averagedTaylorPoly x₀ ρ m u x := by
  let _ : Fintype {s : Fin n →₀ ℕ // s.degree ≤ m - 1} := fintypeRestrictDeg n (m - 1)
  let b := MvPolynomial.basisRestrictTotalDegree (Fin n) ℝ (m - 1)
  let P : MvPolynomial (Fin n) ℝ :=
    ∑ s : {s : Fin n →₀ ℕ // s.degree ≤ m - 1},
      MvPolynomial.C ((volume.real (Metric.ball x₀ ρ))⁻¹ *
        ∫ y in Metric.ball x₀ ρ, (taylorPointPoly m u y).coeff s.1) *
        (b s : MvPolynomial (Fin n) ℝ)
  have hP_mem : P ∈ MvPolynomial.restrictTotalDegree (Fin n) ℝ (m - 1) := by
    refine Submodule.sum_mem _ fun s _ ↦ ?_
    rw [MvPolynomial.C_mul']
    exact Submodule.smul_mem _ _ (b s).2
  have hP_deg : P.totalDegree ≤ m - 1 := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hP_mem
  refine ⟨P, hP_deg, hP_deg.trans (Nat.sub_le m 1), fun x ↦ ?_⟩
  rw [averagedTaylorPoly_eq_sum_basis x₀ ρ m hint x]
  simp only [P, map_sum, map_mul, MvPolynomial.eval_C]
  rfl

/-- Corollary of `exists_mvPolynomial_averagedTaylorPoly` when `u` is `C^m` on an open set `U`
containing `Metric.closedBall x₀ ρ`. -/
theorem exists_mvPolynomial_averagedTaylorPoly_of_contDiffOn {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (m : ℕ) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ m u U)
    (hcl : Metric.closedBall x₀ ρ ⊆ U) :
    ∃ P : MvPolynomial (Fin n) ℝ,
      P.totalDegree ≤ m - 1 ∧
      P.totalDegree ≤ m ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        MvPolynomial.eval (WithLp.ofLp x) P = averagedTaylorPoly x₀ ρ m u x := by
  refine exists_mvPolynomial_averagedTaylorPoly x₀ ρ m fun j hj ↦ ?_
  exact (((contDiffOn_continuousOn_iteratedFDeriv hU hu hj.le).mono hcl).integrableOn_compact
    (isCompact_closedBall x₀ ρ)).mono_set Metric.ball_subset_closedBall

/-! ### 3. Smoothness and Higher Derivatives of `averagedTaylorPoly` -/

private lemma contDiff_mvPolynomial_eval {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) fun z : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (WithLp.ofLp z) Q := by
  have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (WithLp.ofLp z) Q) =
      fun z ↦ ∑ s ∈ Q.support, Q.coeff s * ∏ k : Fin n, (z.ofLp k) ^ (s k) := by
    ext z; rw [MvPolynomial.eval_eq']
  rw [heq]
  refine ContDiff.sum fun s _ ↦ contDiff_const.mul ?_
  have hcoord : ∀ k : Fin n, ContDiff ℝ (⊤ : ℕ∞) fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp k :=
    fun k ↦ ((ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ).comp
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap).contDiff
  have hprod : ContDiff ℝ (⊤ : ℕ∞)
      (∏ k : Fin n, fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp k ^ s k) :=
    Finset.prod_induction _ (fun g ↦ ContDiff ℝ (⊤ : ℕ∞) g)
      (fun _ _ ha hb ↦ ha.mul hb) contDiff_const fun k _ ↦ (hcoord k).pow (s k)
  have hprod_eq : (fun z : EuclideanSpace ℝ (Fin n) ↦ ∏ k : Fin n, z.ofLp k ^ s k) =
      ∏ k : Fin n, fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp k ^ s k := by
    ext z; simp only [Finset.prod_apply]
  rwa [hprod_eq]

/-- When `u` is `C^m` on an open set `U` containing `Metric.closedBall x₀ ρ`, the averaged Taylor
polynomial `averagedTaylorPoly x₀ ρ m u` is smooth (`ContDiff ℝ ⊤`) on `EuclideanSpace ℝ (Fin n)`.
-/
theorem contDiff_averagedTaylorPoly_of_contDiffOn {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (m : ℕ) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ m u U)
    (hcl : Metric.closedBall x₀ ρ ⊆ U) :
    ContDiff ℝ (⊤ : ℕ∞) (averagedTaylorPoly x₀ ρ m u) := by
  obtain ⟨P, _, _, hP⟩ := exists_mvPolynomial_averagedTaylorPoly_of_contDiffOn x₀ ρ m hU hu hcl
  have heq : averagedTaylorPoly x₀ ρ m u = fun z ↦ MvPolynomial.eval (WithLp.ofLp z) P := by
    ext z; exact (hP z).symm
  rw [heq]; exact contDiff_mvPolynomial_eval P

private lemma iteratedFDeriv_update_const_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℝ} {y u w : E} :
    ∀ (j : ℕ) (r : Fin (j + 1)), ContDiffAt ℝ (j + 1) G y →
      iteratedFDeriv ℝ (j + 1) G y (Function.update (fun _ ↦ u) r w) =
        iteratedFDeriv ℝ j (fun z ↦ fderiv ℝ G z w) y (fun _ ↦ u)
  | 0, r, _ => by
    have hr : r = (0 : Fin 1) := by fin_cases r; rfl
    subst hr
    have hfun : Function.update (fun _ : Fin 1 ↦ u) 0 w = fun _ ↦ w := by
      ext i; fin_cases i; rfl
    rw [hfun, iteratedFDeriv_one_apply, iteratedFDeriv_zero_apply]
  | j + 1, r, hG => by
    have hdiff1 : DifferentiableAt ℝ (iteratedFDeriv ℝ (j + 1) G) y :=
      (hG.iteratedFDeriv_right (m := 1)
        (by exact_mod_cast (by omega : 1 + (j + 1) ≤ j + 1 + 1))).differentiableAt one_ne_zero
    have step_succ : ∀ r' : Fin (j + 1),
        iteratedFDeriv ℝ (j + 2) G y (Function.update (fun _ ↦ u) r'.succ w) =
          iteratedFDeriv ℝ (j + 1) (fun z ↦ fderiv ℝ G z w) y (fun _ ↦ u) := by
      intro r'
      have htail : Fin.tail (Function.update (fun _ : Fin (j + 2) ↦ u) r'.succ w) =
          Function.update (fun _ : Fin (j + 1) ↦ u) r' w := by
        ext i; simp only [Fin.tail, Function.update_apply, Fin.succ_inj]
      have hhead : Function.update (fun _ : Fin (j + 2) ↦ u) r'.succ w 0 = u :=
        Function.update_of_ne (Fin.succ_ne_zero r').symm ..
      rw [iteratedFDeriv_succ_apply_left, hhead, htail]
      have hev : (fun z ↦ iteratedFDeriv ℝ (j + 1) G z
            (Function.update (fun _ : Fin (j + 1) ↦ u) r' w)) =ᶠ[𝓝 y]
          (fun z ↦ iteratedFDeriv ℝ j (fun z' ↦ fderiv ℝ G z' w) z (fun _ ↦ u)) := by
        have hcd_le : ContDiffAt ℝ (j + 1) G y := hG.of_le (by exact_mod_cast Nat.le_succ _)
        obtain ⟨U, hU_open, hyU, hGU⟩ := hcd_le.contDiffOn' le_rfl (by simp)
        rw [Set.insert_eq_of_mem (Set.mem_univ y), Set.univ_inter] at hGU
        filter_upwards [hU_open.mem_nhds hyU] with z hz
        exact iteratedFDeriv_update_const_eq j r' ((hGU z hz).contDiffAt (hU_open.mem_nhds hz))
      have hdiff2 : DifferentiableAt ℝ (iteratedFDeriv ℝ j (fun z' ↦ fderiv ℝ G z' w)) y :=
        (((hG.fderiv_right (m := j + 1) (by norm_cast)).clm_apply
          contDiffAt_const).iteratedFDeriv_right (m := 1)
          (by exact_mod_cast (by omega : 1 + j ≤ j + 1))).differentiableAt one_ne_zero
      have hf1 : fderiv ℝ (fun z ↦ iteratedFDeriv ℝ (j + 1) G z
            (Function.update (fun _ : Fin (j + 1) ↦ u) r' w)) y u =
          fderiv ℝ (iteratedFDeriv ℝ (j + 1) G) y u
            (Function.update (fun _ : Fin (j + 1) ↦ u) r' w) := by
        have hd := DifferentiableAt.iteratedFDeriv_succ_apply_left'
          (m := Fin.cons u (Function.update (fun _ ↦ u) r' w)) hdiff1
        simp only [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons] at hd
        exact hd.symm
      have hf2 : fderiv ℝ (fun z ↦ iteratedFDeriv ℝ j (fun z' ↦ fderiv ℝ G z' w) z
            (fun _ ↦ u)) y u =
          iteratedFDeriv ℝ (j + 1) (fun z' ↦ fderiv ℝ G z' w) y (fun _ ↦ u) :=
        (DifferentiableAt.iteratedFDeriv_succ_apply_left'
          (m := fun _ : Fin (j + 1) ↦ u) hdiff2).symm
      rw [← hf1, hev.fderiv_eq, hf2]
    refine Fin.cases ?_ step_succ r
    have h0 : Function.update (fun _ : Fin (j + 2) ↦ u) 0 w =
        Fin.cons w (Fin.cons u (fun _ : Fin j ↦ u)) := by
      ext i; refine Fin.cases ?_ (fun k ↦ Fin.cases ?_ ?_ k) i <;> simp
    have h1 : Function.update (fun _ : Fin (j + 2) ↦ u) (Fin.succ 0) w =
        Fin.cons u (Fin.cons w (fun _ : Fin j ↦ u)) := by
      ext i; refine Fin.cases ?_ (fun k ↦ Fin.cases ?_ ?_ k) i
      · simp
      · simp
      · intro m; rw [Function.update_of_ne (by simp [Fin.ext_iff]), Fin.cons_succ, Fin.cons_succ]
    have hsymm : iteratedFDeriv ℝ (j + 2) G y (Fin.cons w (Fin.cons u (fun _ : Fin j ↦ u))) =
        iteratedFDeriv ℝ (j + 2) G y (Fin.cons u (Fin.cons w (fun _ : Fin j ↦ u))) := by
      let H := iteratedFDeriv ℝ j G
      have hH2 : ContDiffAt ℝ 2 H y := hG.iteratedFDeriv_right (by norm_cast; omega)
      have hdiffH : DifferentiableAt ℝ (fderiv ℝ H) y :=
        (hH2.fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero
      have hstep : ∀ a b : E,
          iteratedFDeriv ℝ (j + 2) G y (Fin.cons a (Fin.cons b (fun _ : Fin j ↦ u))) =
            fderiv ℝ (fderiv ℝ H) y a b (fun _ : Fin j ↦ u) := by
        intro a b
        have hd := DifferentiableAt.iteratedFDeriv_succ_apply_left'
          (m := Fin.cons a (Fin.cons b (fun _ : Fin j ↦ u))) hdiff1
        simp only [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons] at hd ⊢
        rw [hd]
        let happ := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ E) ℝ (fun _ : Fin j ↦ u)
        have hcongr := DFunLike.congr_fun (happ.hasFDerivAt.comp y
          (hdiffH.clm_apply (differentiableAt_const b)).hasFDerivAt).fderiv a
        rw [ContinuousLinearMap.comp_apply, fderiv_clm_apply hdiffH (differentiableAt_const b),
          fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
          ContinuousLinearMap.flip_apply] at hcongr
        exact hcongr
      rw [hstep w u, hstep u w]
      have hs := _root_.ContDiffAt.isSymmSndFDerivAt hH2 (by simp)
      have happly : fderiv ℝ (fderiv ℝ H) y w u = fderiv ℝ (fderiv ℝ H) y u w := by
        simpa [iteratedFDeriv_two_apply] using hs.eq w u
      exact DFunLike.congr_fun happly (fun _ : Fin j ↦ u)
    rw [h0, hsymm, ← h1]; exact step_succ 0

private lemma iteratedFDeriv_averagedTaylorPoly_integral {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (m i : ℕ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hint : ∀ j < m, IntegrableOn (fun y ↦ iteratedFDeriv ℝ j f y) (Metric.ball x₀ ρ) volume)
    (x : EuclideanSpace ℝ (Fin n)) (v : Fin i → EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ i (averagedTaylorPoly x₀ ρ m f) x v =
      (volume.real (Metric.ball x₀ ρ))⁻¹ *
        ∫ y in Metric.ball x₀ ρ,
          iteratedFDeriv ℝ i
            (fun z ↦ ∑ j ∈ Finset.range m,
              ((j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j f y (fun _ ↦ z - y))) x v := by
  let _ : Fintype {s : Fin n →₀ ℕ // s.degree ≤ m - 1} := fintypeRestrictDeg n (m - 1)
  let b := MvPolynomial.basisRestrictTotalDegree (Fin n) ℝ (m - 1)
  let basisFn : {s : Fin n →₀ ℕ // s.degree ≤ m - 1} → EuclideanSpace ℝ (Fin n) → ℝ := fun s z ↦
    MvPolynomial.eval (WithLp.ofLp z) (b s : MvPolynomial (Fin n) ℝ)
  let c : {s : Fin n →₀ ℕ // s.degree ≤ m - 1} → ℝ := fun s ↦
    (volume.real (Metric.ball x₀ ρ))⁻¹ *
      ∫ y in Metric.ball x₀ ρ, (taylorPointPoly m f y).coeff s.1
  have havg : averagedTaylorPoly x₀ ρ m f =
      fun z ↦ ∑ s : {s : Fin n →₀ ℕ // s.degree ≤ m - 1}, c s • basisFn s z := by
    ext z; simp only [smul_eq_mul, c, basisFn]; exact averagedTaylorPoly_eq_sum_basis x₀ ρ m hint z
  have hφ_cd : ∀ s, ContDiff ℝ i (basisFn s) :=
    fun s ↦ (contDiff_mvPolynomial_eval (b s).1).of_le (WithTop.coe_le_coe.mpr le_top)
  rw [havg, iteratedFDeriv_sum (u := Finset.univ) (fun s _ ↦ (hφ_cd s).const_smul (c s)),
    Finset.sum_apply, sum_apply]
  have hint_d : ∀ s ∈ (Finset.univ : Finset {s : Fin n →₀ ℕ // s.degree ≤ m - 1}),
      IntegrableOn (fun y ↦ (taylorPointPoly m f y).coeff s.1 *
        iteratedFDeriv ℝ i (basisFn s) x v) (Metric.ball x₀ ρ) volume := fun s _ ↦
    (integrableOn_taylorPointPoly_coeff m hint s.1).mul_const _
  have hrearrange : ∑ s : {s : Fin n →₀ ℕ // s.degree ≤ m - 1},
      (iteratedFDeriv ℝ i (fun z ↦ c s • basisFn s z) x) v =
      (volume.real (Metric.ball x₀ ρ))⁻¹ *
        ∑ s : {s : Fin n →₀ ℕ // s.degree ≤ m - 1},
          ∫ y in Metric.ball x₀ ρ,
            (taylorPointPoly m f y).coeff s.1 * iteratedFDeriv ℝ i (basisFn s) x v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hsmul_fn : (fun z ↦ c s • basisFn s z) = c s • basisFn s := rfl
    rw [hsmul_fn, iteratedFDeriv_const_smul_apply (hφ_cd s).contDiffAt,
      smul_apply, smul_eq_mul, mul_assoc, ← integral_mul_const]
  rw [hrearrange, ← integral_finsetSum Finset.univ hint_d]
  congr 1
  refine setIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
  have heval_eq : (fun z ↦ ∑ j ∈ Finset.range m,
      ((j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j f y (fun _ ↦ z - y))) =
      fun z ↦ ∑ s : {s : Fin n →₀ ℕ // s.degree ≤ m - 1},
        (taylorPointPoly m f y).coeff s.1 • basisFn s z := by
    ext z; conv_lhs => rw [← eval_taylorPointPoly, taylorPointPoly_expand m f y]
    simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, smul_eq_mul]
    rfl
  rw [heval_eq, iteratedFDeriv_sum (u := Finset.univ) (fun s _ ↦ (hφ_cd s).const_smul _),
    Finset.sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  change _ = (iteratedFDeriv ℝ i ((taylorPointPoly m f y).coeff s.1 • basisFn s) x) v
  rw [iteratedFDeriv_const_smul_apply (hφ_cd s).contDiffAt, smul_apply, smul_eq_mul]

private lemma iteratedFDeriv_taylorPoint_term {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℝ} {y : E} :
    ∀ (i r : ℕ), i ≤ r → ContDiffAt ℝ r G y →
      ∀ (x : E) (v : Fin i → E),
        iteratedFDeriv ℝ i
          (fun z ↦ ∑ j ∈ Finset.range r,
            (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j G y (fun _ ↦ z - y)) x v =
        ∑ j ∈ Finset.range (r - i),
          (j.factorial : ℝ)⁻¹ *
            iteratedFDeriv ℝ j (fun z' ↦ iteratedFDeriv ℝ i G z' v) y (fun _ ↦ x - y)
  | 0, r, _, _, x, v => by simp [iteratedFDeriv_zero_apply]
  | i + 1, r, hir, hG, x, v => by
    have hi : i ≤ r := Nat.le_of_succ_le hir
    have hsum_cd : ContDiff ℝ (⊤ : ℕ∞)
        fun z : E ↦ ∑ j ∈ Finset.range r,
          (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j G y (fun _ ↦ z - y) :=
      ContDiff.sum fun j _ ↦ contDiff_const.mul ((_root_.ContinuousMultilinearMap.contDiff
        (iteratedFDeriv ℝ j G y)).comp
        (contDiff_pi.mpr fun _ ↦ contDiff_id.sub contDiff_const))
    have hpoly_diff : DifferentiableAt ℝ
        (iteratedFDeriv ℝ i fun z ↦ ∑ j ∈ Finset.range r,
          (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j G y (fun _ ↦ z - y)) x :=
      ((hsum_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.iteratedFDeriv_right
        (m := 1) (by norm_cast)).differentiableAt one_ne_zero
    rw [DifferentiableAt.iteratedFDeriv_succ_apply_left' (m := v) hpoly_diff]
    have hcongr_x : (fun z ↦ iteratedFDeriv ℝ i
          (fun z' ↦ ∑ j ∈ Finset.range r,
            (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j G y (fun _ ↦ z' - y)) z (Fin.tail v)) =
        fun z ↦ ∑ j ∈ Finset.range (r - i),
          (j.factorial : ℝ)⁻¹ *
            iteratedFDeriv ℝ j
              (fun z' ↦ iteratedFDeriv ℝ i G z' (Fin.tail v)) y (fun _ ↦ z - y) := by
      ext z; exact iteratedFDeriv_taylorPoint_term i r hi hG z (Fin.tail v)
    rw [hcongr_x]
    let H : E → ℝ := fun z' ↦ iteratedFDeriv ℝ i G z' (Fin.tail v)
    have hH_cd : ContDiffAt ℝ (r - i : ℕ) H y :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin i ↦ E) ℝ
        (Fin.tail v)).contDiff.contDiffAt).comp y
        (hG.iteratedFDeriv_right (m := (r - i : ℕ))
          (by exact_mod_cast (by omega : (r - i) + i ≤ r)))
    have htermH_diff : ∀ j ∈ Finset.range (r - i), DifferentiableAt ℝ
        (fun z : E ↦ (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j H y (fun _ ↦ z - y)) x := fun j _ ↦
      ((contDiff_const.mul ((_root_.ContinuousMultilinearMap.contDiff
        (iteratedFDeriv ℝ j H y)).comp
        (contDiff_pi.mpr fun _ ↦ contDiff_id.sub contDiff_const))).differentiable
        one_ne_zero) x
    have hsumH_fn : (fun z : E ↦ ∑ j ∈ Finset.range (r - i),
          (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j H y (fun _ ↦ z - y)) =
        ∑ j ∈ Finset.range (r - i),
          fun z : E ↦ (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j H y (fun _ ↦ z - y) := by
      ext z; simp only [Finset.sum_apply]
    rw [hsumH_fn, fderiv_sum htermH_diff, sum_apply]
    rcases hr_sub : r - i with _ | k
    · omega
    · rw [Finset.sum_range_succ']
      have h0 : fderiv ℝ (fun z : E ↦ ((0 : ℕ).factorial : ℝ)⁻¹ *
          iteratedFDeriv ℝ 0 H y (fun _ ↦ z - y)) x (v 0) = 0 := by
        simp [iteratedFDeriv_zero_apply]
      rw [h0, add_zero, (by omega : r - (i + 1) = k)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) H y :=
        hH_cd.of_le (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr
          (by have := Finset.mem_range.mp hj; omega)))
      have hpi : HasFDerivAt (fun z : E ↦ fun _ : Fin (j + 1) ↦ z - y)
          (ContinuousLinearMap.pi fun _ : Fin (j + 1) ↦ ContinuousLinearMap.id ℝ _) x :=
        hasFDerivAt_pi.mpr fun _ ↦ (hasFDerivAt_id x).sub_const y
      have hfd := (((ContinuousMultilinearMap.hasFDerivAt (iteratedFDeriv ℝ (j + 1) H y)
        (fun _ ↦ x - y)).comp x hpi).const_smul ((j + 1).factorial : ℝ)⁻¹).fderiv
      have happly := DFunLike.congr_fun hfd (v 0)
      change (fderiv ℝ (fun z ↦ ((j + 1).factorial : ℝ)⁻¹ *
        iteratedFDeriv ℝ (j + 1) H y (fun _ ↦ z - y)) x) (v 0) = _ at happly
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.pi_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        ContinuousMultilinearMap.linearDeriv_apply] at happly
      rw [happly]
      have heq_idx : ∀ idx : Fin (j + 1),
          iteratedFDeriv ℝ (j + 1) H y (Function.update (fun _ ↦ x - y) idx (v 0)) =
            iteratedFDeriv ℝ j (fun z' ↦ fderiv ℝ H z' (v 0)) y (fun _ ↦ x - y) :=
        fun idx ↦ iteratedFDeriv_update_const_eq j idx hj1
      simp_rw [heq_idx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hfac : (((j + 1).factorial : ℝ))⁻¹ * ((j + 1 : ℕ) : ℝ) = (j.factorial : ℝ)⁻¹ := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm ((j + 1 : ℕ) : ℝ)⁻¹,
          mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      have hev_H : (fun z' ↦ fderiv ℝ H z' (v 0)) =ᶠ[𝓝 y]
          (fun z' ↦ iteratedFDeriv ℝ (i + 1) G z' v) := by
        have hG_nbhd : ContDiffAt ℝ ((i + 1 : ℕ) : WithTop ℕ∞) G y :=
          hG.of_le (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hir))
        obtain ⟨U, hU, hyU, hGU⟩ := hG_nbhd.contDiffOn' le_rfl (by simp)
        rw [Set.insert_eq_of_mem (Set.mem_univ y), Set.univ_inter] at hGU
        filter_upwards [hU.mem_nhds hyU] with z' hz'
        have hdiff_i : DifferentiableAt ℝ (iteratedFDeriv ℝ i G) z' :=
          (((hGU z' hz').contDiffAt (hU.mem_nhds hz')).iteratedFDeriv_right
            (m := 1) (by exact_mod_cast (by omega : 1 + i ≤ i + 1))).differentiableAt one_ne_zero
        exact (DifferentiableAt.iteratedFDeriv_succ_apply_left' (m := v) hdiff_i).symm
      rw [← mul_assoc, hfac, (hev_H.iteratedFDeriv ℝ j).self_of_nhds]

/-- Differentiation commutes with the averaged Taylor polynomial operator:
`D^i (Q^m_{B(x₀, ρ)} f)(x)(v) = Q^{m - i}_{B(x₀, ρ)} (D^i f(·)(v))(x)` for all `i ≤ m`. -/
theorem iteratedFDeriv_averagedTaylorPoly_eq {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (m i : ℕ) (him : i ≤ m) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ m f Ω)
    (hcl : Metric.closedBall x₀ ρ ⊆ Ω) (x : EuclideanSpace ℝ (Fin n))
    (v : Fin i → EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ i (averagedTaylorPoly x₀ ρ m f) x v =
      averagedTaylorPoly x₀ ρ (m - i) (fun z ↦ iteratedFDeriv ℝ i f z v) x := by
  have hint : ∀ j < m, IntegrableOn (fun y ↦ iteratedFDeriv ℝ j f y) (Metric.ball x₀ ρ) volume :=
    fun j hj ↦ (((contDiffOn_continuousOn_iteratedFDeriv hΩ hf hj.le).mono hcl).integrableOn_compact
      (isCompact_closedBall x₀ ρ)).mono_set Metric.ball_subset_closedBall
  rw [iteratedFDeriv_averagedTaylorPoly_integral x₀ ρ m i hint x v, averagedTaylorPoly_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
  exact iteratedFDeriv_taylorPoint_term i m him
    (hf.contDiffAt (hΩ.mem_nhds (hcl (Metric.ball_subset_closedBall hy)))) x v

/-- The `m`-th Fréchet derivative of the order-`m` averaged Taylor polynomial vanishes
identically. -/
theorem iteratedFDeriv_averagedTaylorPoly_eq_zero {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (m : ℕ) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ m f Ω)
    (hcl : Metric.closedBall x₀ ρ ⊆ Ω) (x : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ m (averagedTaylorPoly x₀ ρ m f) x = 0 := by
  ext v
  rw [iteratedFDeriv_averagedTaylorPoly_eq x₀ ρ m m le_rfl hΩ hf hcl x v, Nat.sub_self,
    averagedTaylorPoly_zero, zero_apply]

end AveragedTaylor

end FiniteElement
