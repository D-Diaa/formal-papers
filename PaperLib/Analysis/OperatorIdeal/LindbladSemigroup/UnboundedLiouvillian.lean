/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.BipartiteTrace
public import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.JumpSeries
public import TauCeti.Analysis.Semigroups.Group.Stone.Unbounded

/-!
# Unbounded Hamiltonian Liouvillians, GKSL Generators, and Unitary Conjugation Semigroups

This module constructs the unbounded Hamiltonian Liouvillian `ρ ↦ -i (H₀ ρ - ρ H₀)` and the
unbounded Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) generator
`ρ ↦ -i (H₀ ρ - ρ H₀) + D_W(ρ)` on `PaperLib.OperatorIdeal.TraceClassEnd H` over an arbitrary
complete complex Hilbert space `H`, together with finite-rank trace-norm approximation and the
unitary conjugation contraction semigroup `T₀(t) ρ := U(-t) ρ U(t)`.

## Main declarations

- `PaperLib.QuantumDynamics.unboundedHamiltonianLiouvillianDomain`,
  `PaperLib.QuantumDynamics.mem_unboundedHamiltonianLiouvillianDomain_iff`: commutator domain of
  `H₀` on `TraceClassEnd H`.
- `PaperLib.QuantumDynamics.unboundedHamiltonianLiouvillian`,
  `PaperLib.QuantumDynamics.unboundedHamiltonianLiouvillian_apply_eq`,
  `PaperLib.QuantumDynamics.unboundedHamiltonianLiouvillian_eq_iff`: unbounded Hamiltonian
  Liouvillian `ρ ↦ -i (H₀ ρ - ρ H₀)`.
- `PaperLib.QuantumDynamics.unboundedLindbladian`,
  `PaperLib.QuantumDynamics.unboundedLindbladian_domain`,
  `PaperLib.QuantumDynamics.unboundedLindbladian_apply`: unbounded GKSL generator `L = D_W + L₀`.
- `PaperLib.QuantumDynamics.exists_finset_sum_rankOne_near`: finite-rank trace-norm approximation on
  `TraceClassEnd H`.
- `PaperLib.QuantumDynamics.continuous_unitaryConjCLM_orbit`,
  `PaperLib.QuantumDynamics.unitaryConjSemigroup`,
  `PaperLib.QuantumDynamics.isComplexLinear_unitaryConjSemigroup`: unitary conjugation contraction
  semigroup associated with the Stone unitary group of `H₀`.
-/

public section
noncomputable section

open ContinuousLinearMap (adjoint)
open Filter Finset InnerProductSpace MeasureTheory PaperLib.OperatorIdeal Set TauCeti
open scoped ComplexOrder ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.QuantumDynamics

universe u

private lemma linearPMap_eq_apply {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] {f g : E →ₗ.[ℂ] F} (h : f = g) {x : E}
    (hf : x ∈ f.domain) (hg : x ∈ g.domain) : f ⟨x, hf⟩ = g ⟨x, hg⟩ := by
  subst h
  rfl

section UnboundedLiouvillianDef

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Domain submodule of the unbounded Hamiltonian Liouvillian `ρ ↦ -i (H₀ ρ - ρ H₀)`. -/
def unboundedHamiltonianLiouvillianDomain (H₀ : H →ₗ.[ℂ] H) :
    Submodule ℂ (TraceClassEnd H) where
  carrier := {ρ : TraceClassEnd H |
    ∃ hdom : ∀ x ∈ H₀.domain, ρ.toContinuousLinearMap x ∈ H₀.domain,
      ∃ τ : TraceClassEnd H, ∀ (x : H) (hx : x ∈ H₀.domain),
        τ.toContinuousLinearMap x =
          H₀ ⟨ρ.toContinuousLinearMap x, hdom x hx⟩ - ρ.toContinuousLinearMap (H₀ ⟨x, hx⟩)}
  zero_mem' := by
    have h0 : ∀ x ∈ H₀.domain, (0 : TraceClassEnd H).toContinuousLinearMap x ∈ H₀.domain :=
      fun x _ ↦ by simp
    refine ⟨h0, 0, fun x hx ↦ ?_⟩
    have hz : (⟨(0 : TraceClassEnd H).toContinuousLinearMap x, h0 x hx⟩ : H₀.domain) = 0 :=
      Subtype.ext (by simp)
    rw [hz, H₀.map_zero]
    simp
  add_mem' {ρ₁ ρ₂} h₁ h₂ := by
    rcases h₁ with ⟨hdom₁, τ₁, hτ₁⟩
    rcases h₂ with ⟨hdom₂, τ₂, hτ₂⟩
    have hdom : ∀ x ∈ H₀.domain, (ρ₁ + ρ₂).toContinuousLinearMap x ∈ H₀.domain := fun x hx ↦ by
      rw [OperatorGauge.Carrier.toContinuousLinearMap_add, add_apply]
      exact H₀.domain.add_mem (hdom₁ x hx) (hdom₂ x hx)
    refine ⟨hdom, τ₁ + τ₂, fun x hx ↦ ?_⟩
    have hs : (⟨(ρ₁ + ρ₂).toContinuousLinearMap x, hdom x hx⟩ : H₀.domain) =
        ⟨ρ₁.toContinuousLinearMap x, hdom₁ x hx⟩ +
          ⟨ρ₂.toContinuousLinearMap x, hdom₂ x hx⟩ := Subtype.ext (by simp)
    rw [OperatorGauge.Carrier.toContinuousLinearMap_add, add_apply, hτ₁ x hx, hτ₂ x hx, hs,
      H₀.map_add, OperatorGauge.Carrier.toContinuousLinearMap_add, add_apply]
    abel
  smul_mem' c {ρ} h := by
    rcases h with ⟨hdom₀, τ, hτ⟩
    have hdom : ∀ x ∈ H₀.domain, (c • ρ).toContinuousLinearMap x ∈ H₀.domain := fun x hx ↦ by
      rw [OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply]
      exact H₀.domain.smul_mem c (hdom₀ x hx)
    refine ⟨hdom, c • τ, fun x hx ↦ ?_⟩
    have hs : (⟨(c • ρ).toContinuousLinearMap x, hdom x hx⟩ : H₀.domain) =
        c • ⟨ρ.toContinuousLinearMap x, hdom₀ x hx⟩ := Subtype.ext (by simp)
    rw [OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply, hτ x hx, hs, H₀.map_smul,
      OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply, smul_sub]

/-- Membership characterization for
`PaperLib.QuantumDynamics.unboundedHamiltonianLiouvillianDomain`. -/
theorem mem_unboundedHamiltonianLiouvillianDomain_iff (H₀ : H →ₗ.[ℂ] H)
    (ρ : TraceClassEnd H) :
    ρ ∈ unboundedHamiltonianLiouvillianDomain H₀ ↔
      ∃ hdom : ∀ x ∈ H₀.domain, ρ.toContinuousLinearMap x ∈ H₀.domain,
        ∃ τ : TraceClassEnd H, ∀ (x : H) (hx : x ∈ H₀.domain),
          τ.toContinuousLinearMap x =
            H₀ ⟨ρ.toContinuousLinearMap x, hdom x hx⟩ -
              ρ.toContinuousLinearMap (H₀ ⟨x, hx⟩) := Iff.rfl

private lemma traceClassEnd_eq_of_eqOn_dense {S : Submodule ℂ H} (hdense : Dense (S : Set H))
    {τ₁ τ₂ : TraceClassEnd H}
    (h : ∀ x ∈ S, τ₁.toContinuousLinearMap x = τ₂.toContinuousLinearMap x) : τ₁ = τ₂ :=
  OperatorGauge.Carrier.ext <| ContinuousLinearMap.ext fun x ↦
    congrFun (Continuous.ext_on hdense τ₁.toContinuousLinearMap.continuous
      τ₂.toContinuousLinearMap.continuous h) x

/-- Unbounded Hamiltonian Liouvillian `ρ ↦ -i (H₀ ρ - ρ H₀)` on `TraceClassEnd H`. -/
def unboundedHamiltonianLiouvillian (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) :
    TraceClassEnd H →ₗ.[ℂ] TraceClassEnd H where
  domain := unboundedHamiltonianLiouvillianDomain H₀
  toFun :=
    { toFun := fun ρ ↦ (-Complex.I) •
        ((mem_unboundedHamiltonianLiouvillianDomain_iff H₀ ρ.1).1 ρ.2).choose_spec.choose
      map_add' := fun ρ₁ ρ₂ ↦ by
        rw [← smul_add]
        congr 1
        refine traceClassEnd_eq_of_eqOn_dense hH₀.dense_domain fun x hx ↦ ?_
        have h1 :=
          ((mem_unboundedHamiltonianLiouvillianDomain_iff H₀ ρ₁.1).1 ρ₁.2).choose_spec.choose_spec
        have h2 :=
          ((mem_unboundedHamiltonianLiouvillianDomain_iff H₀ ρ₂.1).1 ρ₂.2).choose_spec.choose_spec
        have h12 := ((mem_unboundedHamiltonianLiouvillianDomain_iff H₀
          (ρ₁ + ρ₂).1).1 (ρ₁ + ρ₂).2).choose_spec.choose_spec
        have hs : (⟨(ρ₁ + ρ₂).1.toContinuousLinearMap x,
            ((mem_unboundedHamiltonianLiouvillianDomain_iff H₀ (ρ₁ + ρ₂).1).1
              (ρ₁ + ρ₂).2).choose x hx⟩ : H₀.domain) =
            ⟨ρ₁.1.toContinuousLinearMap x,
              ((mem_unboundedHamiltonianLiouvillianDomain_iff H₀ ρ₁.1).1 ρ₁.2).choose x hx⟩ +
            ⟨ρ₂.1.toContinuousLinearMap x,
              ((mem_unboundedHamiltonianLiouvillianDomain_iff H₀ ρ₂.1).1 ρ₂.2).choose x hx⟩ :=
          Subtype.ext (by simp)
        simp only [Submodule.coe_add, OperatorGauge.Carrier.toContinuousLinearMap_add, add_apply]
        rw [h12 x hx, h1 x hx, h2 x hx, hs, H₀.map_add, Submodule.coe_add,
          OperatorGauge.Carrier.toContinuousLinearMap_add, add_apply]
        abel
      map_smul' := fun c ρ ↦ by
        rw [RingHom.id_apply, smul_comm]
        congr 1
        refine traceClassEnd_eq_of_eqOn_dense hH₀.dense_domain fun x hx ↦ ?_
        have h1 :=
          ((mem_unboundedHamiltonianLiouvillianDomain_iff H₀ ρ.1).1 ρ.2).choose_spec.choose_spec
        have hc := ((mem_unboundedHamiltonianLiouvillianDomain_iff H₀
          (c • ρ).1).1 (c • ρ).2).choose_spec.choose_spec
        have hs : (⟨(c • ρ).1.toContinuousLinearMap x,
            ((mem_unboundedHamiltonianLiouvillianDomain_iff H₀ (c • ρ).1).1
              (c • ρ).2).choose x hx⟩ : H₀.domain) =
            c • ⟨ρ.1.toContinuousLinearMap x,
              ((mem_unboundedHamiltonianLiouvillianDomain_iff H₀ ρ.1).1 ρ.2).choose x hx⟩ :=
          Subtype.ext (by simp)
        simp only [SetLike.val_smul, OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply]
        rw [hc x hx, h1 x hx, hs, H₀.map_smul, SetLike.val_smul,
          OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply, smul_sub] }

/-- Explicit domain of `PaperLib.QuantumDynamics.unboundedHamiltonianLiouvillian`. -/
theorem unboundedHamiltonianLiouvillian_domain (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) :
    (unboundedHamiltonianLiouvillian H₀ hH₀).domain = unboundedHamiltonianLiouvillianDomain H₀ :=
  (rfl)

/-- Membership characterization for `(unboundedHamiltonianLiouvillian H₀ hH₀).domain`. -/
@[simp]
theorem mem_unboundedHamiltonianLiouvillian_domain (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (ρ : TraceClassEnd H) :
    ρ ∈ (unboundedHamiltonianLiouvillian H₀ hH₀).domain ↔
      ρ ∈ unboundedHamiltonianLiouvillianDomain H₀ := Iff.rfl

/-- Evaluation of `PaperLib.QuantumDynamics.unboundedHamiltonianLiouvillian` from a commutator
witness `τ`. -/
theorem unboundedHamiltonianLiouvillian_apply_eq (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (ρ : (unboundedHamiltonianLiouvillian H₀ hH₀).domain) (τ : TraceClassEnd H)
    {hdom : ∀ x ∈ H₀.domain, ρ.1.toContinuousLinearMap x ∈ H₀.domain}
    (hτ : ∀ (x : H) (hx : x ∈ H₀.domain),
      τ.toContinuousLinearMap x =
        H₀ ⟨ρ.1.toContinuousLinearMap x, hdom x hx⟩ - ρ.1.toContinuousLinearMap (H₀ ⟨x, hx⟩)) :
    unboundedHamiltonianLiouvillian H₀ hH₀ ρ = (-Complex.I) • τ := by
  have hspec :=
    ((mem_unboundedHamiltonianLiouvillianDomain_iff H₀ ρ.1).1 ρ.2).choose_spec.choose_spec
  change (-Complex.I) •
    ((mem_unboundedHamiltonianLiouvillianDomain_iff H₀ ρ.1).1 ρ.2).choose_spec.choose =
      (-Complex.I) • τ
  congr 1
  exact traceClassEnd_eq_of_eqOn_dense hH₀.dense_domain fun x hx ↦
    (hspec x hx).trans (hτ x hx).symm

/-- Pointwise characterization of `unboundedHamiltonianLiouvillian H₀ hH₀ ρ = σ`. -/
theorem unboundedHamiltonianLiouvillian_eq_iff (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (ρ : (unboundedHamiltonianLiouvillian H₀ hH₀).domain) (σ : TraceClassEnd H) :
    unboundedHamiltonianLiouvillian H₀ hH₀ ρ = σ ↔
      ∃ hdom : ∀ x ∈ H₀.domain, ρ.1.toContinuousLinearMap x ∈ H₀.domain,
        ∀ (x : H) (hx : x ∈ H₀.domain),
          σ.toContinuousLinearMap x =
            (-Complex.I) • (H₀ ⟨ρ.1.toContinuousLinearMap x, hdom x hx⟩ -
              ρ.1.toContinuousLinearMap (H₀ ⟨x, hx⟩)) := by
  constructor
  · rintro rfl
    refine ⟨((mem_unboundedHamiltonianLiouvillianDomain_iff H₀ ρ.1).1 ρ.2).choose, fun x hx ↦ ?_⟩
    have hspec :=
      ((mem_unboundedHamiltonianLiouvillianDomain_iff H₀ ρ.1).1 ρ.2).choose_spec.choose_spec
    set τ₀ := ((mem_unboundedHamiltonianLiouvillianDomain_iff H₀ ρ.1).1 ρ.2).choose_spec.choose
    change ((-Complex.I) • τ₀).toContinuousLinearMap x = _
    rw [OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply, hspec x hx]
  · rintro ⟨hdom, hσ⟩
    have h := unboundedHamiltonianLiouvillian_apply_eq H₀ hH₀ ρ (Complex.I • σ)
      (hdom := hdom) fun x hx ↦ by
        rw [OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply, hσ x hx, smul_smul,
          mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    rw [h, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

/-- Unbounded GKSL Lindbladian generator on `TraceClassEnd H`. -/
def unboundedLindbladian (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S : H →L[ℂ] H,
      Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S)) :
    TraceClassEnd H →ₗ.[ℂ] TraceClassEnd H :=
  (jumpDissipatorSeriesCLM W hW : TraceClassEnd H →ₗ[ℂ] TraceClassEnd H) +ᵥ
    unboundedHamiltonianLiouvillian H₀ hH₀

/-- Definitional characterization of `PaperLib.QuantumDynamics.unboundedLindbladian`. -/
theorem unboundedLindbladian_def (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S : H →L[ℂ] H,
      Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S)) :
    unboundedLindbladian H₀ hH₀ W hW =
      (jumpDissipatorSeriesCLM W hW : TraceClassEnd H →ₗ[ℂ] TraceClassEnd H) +ᵥ
        unboundedHamiltonianLiouvillian H₀ hH₀ := (rfl)

/-- The domain of `unboundedLindbladian H₀ hH₀ W hW` equals
`unboundedHamiltonianLiouvillianDomain H₀`. -/
@[simp]
theorem unboundedLindbladian_domain (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S : H →L[ℂ] H,
      Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S)) :
    (unboundedLindbladian H₀ hH₀ W hW).domain = unboundedHamiltonianLiouvillianDomain H₀ :=
  LinearPMap.vadd_domain _ _

/-- Membership characterization for `(unboundedLindbladian H₀ hH₀ W hW).domain`. -/
theorem mem_unboundedLindbladian_domain (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S : H →L[ℂ] H,
      Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S))
    (ρ : TraceClassEnd H) :
    ρ ∈ (unboundedLindbladian H₀ hH₀ W hW).domain ↔
      ρ ∈ unboundedHamiltonianLiouvillianDomain H₀ := Iff.rfl

/-- Evaluation of `PaperLib.QuantumDynamics.unboundedLindbladian`. -/
theorem unboundedLindbladian_apply (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S : H →L[ℂ] H,
      Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S))
    (ρ : (unboundedLindbladian H₀ hH₀ W hW).domain) :
    unboundedLindbladian H₀ hH₀ W hW ρ =
      jumpDissipatorSeriesCLM W hW ρ.1 +
        unboundedHamiltonianLiouvillian H₀ hH₀
          ⟨ρ.1, Eq.mpr (congrArg (ρ.1 ∈ ·) (unboundedHamiltonianLiouvillian_domain H₀ hH₀))
            (Eq.mp (congrArg (ρ.1 ∈ ·) (unboundedLindbladian_domain H₀ hH₀ W hW)) ρ.2)⟩ :=
  LinearPMap.vadd_apply _ (unboundedHamiltonianLiouvillian H₀ hH₀) ⟨ρ.1, _⟩

end UnboundedLiouvillianDef

section UnitaryGroupComplete

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Finite-rank trace-norm approximation.** Every trace-class operator `ρ` can be approximated
in trace norm within any `ε > 0` by a finite nonnegative-coefficient sum of rank-one operators. -/
theorem exists_finset_sum_rankOne_near (ρ : TraceClassEnd H) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type u) (F : Finset ι) (e f : ι → H) (σ : ι → ℝ),
      (∀ i, 0 ≤ σ i) ∧ ‖(∑ i ∈ F, σ i • traceClassRankOne (f i) (e i)) - ρ‖ < ε := by
  classical
  obtain ⟨S₁, S₂, hS₁, hS₂, hfac, -⟩ :=
    ContinuousLinearMap.exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass ρ.mem_finiteSubmodule
  let ι := (exists_hilbertBasis ℂ H).choose
  let b : HilbertBasis ι ℂ H := (exists_hilbertBasis ℂ H).choose_spec.choose
  have hS2_nonneg : 0 ≤ S₂.hilbertSchmidtNorm := ContinuousLinearMap.hilbertSchmidtNorm_nonneg _
  let δ : ℝ := ε / (S₂.hilbertSchmidtNorm + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hsumm_sq : Summable (fun i : ι ↦ ‖S₁ (b i)‖ ^ 2) := hS₁.summable_norm_sq_apply b
  have hhas : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, ‖S₁ (b i)‖ ^ 2)
      atTop (𝓝 (∑' i : ι, ‖S₁ (b i)‖ ^ 2)) := hsumm_sq.hasSum
  obtain ⟨F, hF⟩ := Metric.tendsto_atTop.1 hhas (δ ^ 2) (sq_pos_of_pos hδ)
  let P_F : H →L[ℂ] H := ∑ i ∈ F, rankOne ℂ (b i) (b i)
  let R_F : H →L[ℂ] H := S₁ ∘L (1 - P_F)
  have hRF_hs : R_F.IsHilbertSchmidt := hS₁.comp_right (1 - P_F)
  have hRF_bi (i : ι) : R_F (b i) = if i ∈ F then 0 else S₁ (b i) := by
    have hPF_bi : P_F (b i) = ∑ j ∈ F, ⟪b j, b i⟫_ℂ • b j := by simp [P_F, rankOne_apply]
    have hinner (j : ι) : ⟪b j, b i⟫_ℂ = if j = i then 1 else 0 := by
      by_cases hji : j = i
      · subst hji
        simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1 j]
      · simp [hji, b.orthonormal.2 hji]
    simp_rw [hinner, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq'] at hPF_bi
    change S₁ ((1 - P_F) (b i)) = _
    rw [sub_apply, one_apply_eq_self, hPF_bi]
    by_cases hi : i ∈ F <;> simp [hi]
  have hdiff_b (i : ι) :
      ‖R_F (b i)‖ ^ 2 + (if i ∈ F then ‖S₁ (b i)‖ ^ 2 else 0) = ‖S₁ (b i)‖ ^ 2 := by
    rw [hRF_bi]
    by_cases hi : i ∈ F <;> simp [hi]
  have hsumm_ite : Summable (fun i : ι ↦ if i ∈ F then ‖S₁ (b i)‖ ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> simp) hsumm_sq
  have htsum_ite : (∑' i : ι, if i ∈ F then ‖S₁ (b i)‖ ^ 2 else 0) = ∑ i ∈ F, ‖S₁ (b i)‖ ^ 2 := by
    rw [tsum_eq_sum (s := F) fun i hi ↦ ite_eq_right hi]
    exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi
  have htsum_eq :
      R_F.hilbertSchmidtNorm ^ 2 + ∑ i ∈ F, ‖S₁ (b i)‖ ^ 2 = ∑' i : ι, ‖S₁ (b i)‖ ^ 2 := by
    rw [← hRF_hs.tsum_norm_sq_apply b, ← htsum_ite,
      ← (hRF_hs.summable_norm_sq_apply b).tsum_add hsumm_ite]
    exact tsum_congr hdiff_b
  have hdiff_lt : R_F.hilbertSchmidtNorm < δ := by
    have hdist := hF F le_rfl
    rw [Real.dist_eq, abs_sub_comm] at hdist
    have hsub : R_F.hilbertSchmidtNorm ^ 2 =
        (∑' i : ι, ‖S₁ (b i)‖ ^ 2) - ∑ i ∈ F, ‖S₁ (b i)‖ ^ 2 := eq_sub_of_add_eq htsum_eq
    exact (sq_lt_sq₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hδ.le).1
      (hsub ▸ (le_abs_self _).trans_lt hdist)
  refine ⟨ι, F, fun i ↦ b i, fun i ↦ adjoint S₂ (S₁ (b i)), fun _ ↦ 1, fun _ ↦ zero_le_one, ?_⟩
  let toCLM := OperatorGauge.Carrier.toContinuousLinearMapL
    ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H)
  have hsum_rk :
      (∑ i ∈ F, (1 : ℝ) • traceClassRankOne (adjoint S₂ (S₁ (b i))) (b i)).toContinuousLinearMap =
        adjoint S₂ ∘L (S₁ ∘L P_F) := by
    have h1 :
        (∑ i ∈ F, (1 : ℝ) •
            traceClassRankOne (adjoint S₂ (S₁ (b i))) (b i)).toContinuousLinearMap =
          ∑ i ∈ F, ((1 : ℝ) •
            traceClassRankOne (adjoint S₂ (S₁ (b i))) (b i)).toContinuousLinearMap := by
      simpa only [toCLM, OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
        map_sum toCLM (fun i ↦ (1 : ℝ) • traceClassRankOne (adjoint S₂ (S₁ (b i))) (b i)) F
    rw [h1]
    ext x
    simp only [one_smul, toContinuousLinearMap_traceClassRankOne, P_F, FunLike.coe_sum,
      ContinuousLinearMap.comp_apply, Finset.sum_apply, rankOne_apply, map_sum,
      ContinuousLinearMap.map_smul]
  have hdiff_clm :
      ((∑ i ∈ F, (1 : ℝ) • traceClassRankOne (adjoint S₂ (S₁ (b i))) (b i)) -
          ρ).toContinuousLinearMap = adjoint (-S₂) ∘L R_F := by
    rw [OperatorGauge.Carrier.toContinuousLinearMap_sub, hsum_rk, hfac, map_neg,
      ContinuousLinearMap.neg_comp]
    ext x
    simp [R_F]
  rw [OperatorGauge.Carrier.norm_def, OperatorIdealFamily.operatorGauge_apply,
    OperatorIdealFamily.gauge_traceClass, hdiff_clm]
  have hneg_norm : (-S₂).hilbertSchmidtNorm = S₂.hilbertSchmidtNorm := by
    rw [← sq_eq_sq₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hS2_nonneg,
      ← hS₂.neg.tsum_norm_sq_apply b, ← hS₂.tsum_norm_sq_apply b]
    simp
  have hnorm_le : (adjoint (-S₂) ∘L R_F).nuclearENorm.toReal ≤
      S₂.hilbertSchmidtNorm * R_F.hilbertSchmidtNorm := by
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hS₂.neg.nuclearENorm_adjoint_comp_le_ofReal hRF_hs)).trans_eq ?_
    rw [hneg_norm, ENNReal.toReal_ofReal
      (mul_nonneg hS2_nonneg (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))]
  calc (adjoint (-S₂) ∘L R_F).nuclearENorm.toReal
      ≤ S₂.hilbertSchmidtNorm * R_F.hilbertSchmidtNorm := hnorm_le
    _ ≤ (S₂.hilbertSchmidtNorm + 1) * R_F.hilbertSchmidtNorm :=
        mul_le_mul_of_nonneg_right (by linarith) (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
    _ < (S₂.hilbertSchmidtNorm + 1) * δ := mul_lt_mul_of_pos_left hdiff_lt (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma unitaryConjCLM_traceClassRankOne (V : H →L[ℂ] H) (v u : H) :
    unitaryConjCLM V (traceClassRankOne v u) = traceClassRankOne (V v) (V u) := by
  apply OperatorGauge.Carrier.ext
  ext x
  simp [rankOne_apply, ContinuousLinearMap.adjoint_inner_right]

private lemma norm_unitaryConjCLM_le_of_norm_le_one (W' : H →L[ℂ] H) (hW' : ‖W'‖ ≤ 1) :
    ‖unitaryConjCLM W'‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun σ' ↦ ?_
  rw [one_mul]
  calc ‖unitaryConjCLM W' σ'‖
      ≤ (‖W'‖ * ‖adjoint W'‖) * ‖σ'‖ := (unitaryConjCLM W').le_opNorm σ' |>.trans
        (mul_le_mul_of_nonneg_right
          (unitaryConjCLM_def W' ▸ norm_sandwichCLM_le _ _) (norm_nonneg σ'))
    _ ≤ (1 * 1) * ‖σ'‖ := by
        gcongr
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact hW'
    _ = ‖σ'‖ := by ring

private lemma norm_add_three_le {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)

private lemma continuous_sum_finset {ι M : Type*} [TopologicalSpace M] [AddCommMonoid M]
    [ContinuousAdd M] (s : Finset ι) {f : ι → ℝ → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun t ↦ ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Trace-norm difference estimate for two contractive conjugation superoperators via a
finite-rank approximation of `ρ`. -/
theorem norm_unitaryConjCLM_sub_le_of_finset
    {V₁ V₂ : H →L[ℂ] H} (hV₁ : ‖V₁‖ ≤ 1) (hV₂ : ‖V₂‖ ≤ 1) (ρ : TraceClassEnd H)
    {ι : Type*} (F : Finset ι) (e f : ι → H) (σ : ι → ℝ) (hσ₀ : ∀ i, 0 ≤ σ i) :
    ‖unitaryConjCLM V₁ ρ - unitaryConjCLM V₂ ρ‖ ≤
      2 * ‖(∑ i ∈ F, σ i • traceClassRankOne (f i) (e i)) - ρ‖ +
        ∑ i ∈ F, σ i * (‖V₁ (f i) - V₂ (f i)‖ * ‖e i‖ + ‖f i‖ * ‖V₁ (e i) - V₂ (e i)‖) := by
  set ρ_F : TraceClassEnd H := ∑ i ∈ F, σ i • traceClassRankOne (f i) (e i)
  have hmap_F (W' : H →L[ℂ] H) : unitaryConjCLM W' ρ_F =
      ∑ i ∈ F, σ i • unitaryConjCLM W' (traceClassRankOne (f i) (e i)) := by
    simp only [ρ_F, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← algebraMap_smul ℂ (σ i), ← algebraMap_smul ℂ (σ i), map_smul]
  have h1 : ‖unitaryConjCLM V₁ ρ - unitaryConjCLM V₁ ρ_F‖ ≤ ‖ρ_F - ρ‖ := by
    rw [← map_sub]
    exact ((unitaryConjCLM V₁).le_opNorm _).trans ((mul_le_mul_of_nonneg_right
      (norm_unitaryConjCLM_le_of_norm_le_one V₁ hV₁) (norm_nonneg _)).trans_eq
      (by rw [one_mul, norm_sub_rev]))
  have h3 : ‖unitaryConjCLM V₂ ρ_F - unitaryConjCLM V₂ ρ‖ ≤ ‖ρ_F - ρ‖ := by
    rw [← map_sub]
    exact ((unitaryConjCLM V₂).le_opNorm _).trans ((mul_le_mul_of_nonneg_right
      (norm_unitaryConjCLM_le_of_norm_le_one V₂ hV₂) (norm_nonneg _)).trans_eq (one_mul _))
  have h2 : ‖unitaryConjCLM V₁ ρ_F - unitaryConjCLM V₂ ρ_F‖ ≤
      ∑ i ∈ F, σ i * (‖V₁ (f i) - V₂ (f i)‖ * ‖e i‖ + ‖f i‖ * ‖V₁ (e i) - V₂ (e i)‖) := by
    rw [hmap_F V₁, hmap_F V₂, ← Finset.sum_sub_distrib]
    refine (norm_sum_le F _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hσ₀ i)]
    refine mul_le_mul_of_nonneg_left ?_ (hσ₀ i)
    rw [unitaryConjCLM_traceClassRankOne, unitaryConjCLM_traceClassRankOne]
    have hsub : traceClassRankOne (V₁ (f i)) (V₁ (e i)) - traceClassRankOne (V₂ (f i)) (V₂ (e i)) =
        traceClassRankOne (V₁ (f i) - V₂ (f i)) (V₁ (e i)) +
          traceClassRankOne (V₂ (f i)) (V₁ (e i) - V₂ (e i)) := by
      apply OperatorGauge.Carrier.ext
      ext x
      simp only [OperatorGauge.Carrier.toContinuousLinearMap_sub,
        OperatorGauge.Carrier.toContinuousLinearMap_add, toContinuousLinearMap_traceClassRankOne,
        sub_apply, add_apply, rankOne_apply, inner_sub_left, sub_smul, smul_sub]
      abel
    rw [hsub]
    calc ‖traceClassRankOne (V₁ (f i) - V₂ (f i)) (V₁ (e i)) +
            traceClassRankOne (V₂ (f i)) (V₁ (e i) - V₂ (e i))‖
        ≤ ‖V₁ (f i) - V₂ (f i)‖ * ‖V₁ (e i)‖ + ‖V₂ (f i)‖ * ‖V₁ (e i) - V₂ (e i)‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_traceClassRankOne, norm_traceClassRankOne])
      _ ≤ ‖V₁ (f i) - V₂ (f i)‖ * ‖e i‖ + ‖f i‖ * ‖V₁ (e i) - V₂ (e i)‖ := by
          gcongr
          · exact V₁.le_opNorm _ |>.trans (mul_le_of_le_one_left (norm_nonneg _) hV₁)
          · exact V₂.le_opNorm _ |>.trans (mul_le_of_le_one_left (norm_nonneg _) hV₂)
  have hsplit : unitaryConjCLM V₁ ρ - unitaryConjCLM V₂ ρ =
      (unitaryConjCLM V₁ ρ - unitaryConjCLM V₁ ρ_F) +
        (unitaryConjCLM V₁ ρ_F - unitaryConjCLM V₂ ρ_F) +
        (unitaryConjCLM V₂ ρ_F - unitaryConjCLM V₂ ρ) := by abel
  rw [hsplit]
  exact (norm_add_three_le _ _ _).trans (by linarith)

/-- Strong continuity in trace norm of conjugation by any strongly continuous contractive
operator family `t ↦ V t`. -/
theorem continuous_unitaryConjCLM_orbit
    (V : ℝ → H →L[ℂ] H) (hV_norm : ∀ t : ℝ, ‖V t‖ ≤ 1)
    (hV_cont : ∀ x : H, Continuous fun t : ℝ ↦ V t x) (ρ : TraceClassEnd H) :
    Continuous fun t : ℝ ↦ unitaryConjCLM (V t) ρ := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨ι, F, e, f, σ, hσ₀, hF_norm⟩ :=
    exists_finset_sum_rankOne_near ρ (by positivity : 0 < ε / 4)
  let Φ : ℝ → ℝ := fun t ↦
    ∑ i ∈ F, σ i * (‖V t (f i) - V t₀ (f i)‖ * ‖e i‖ + ‖f i‖ * ‖V t (e i) - V t₀ (e i)‖)
  have hΦ_cont : Continuous Φ := continuous_sum_finset F fun i _ ↦
    Continuous.const_smul (((((hV_cont (f i)).sub continuous_const).norm).mul continuous_const).add
      (continuous_const.mul (((hV_cont (e i)).sub continuous_const).norm))) (σ i)
  obtain ⟨δ, hδ, htδ⟩ := (Metric.continuousAt_iff.1 (hΦ_cont.continuousAt (x := t₀)))
    (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  rw [dist_eq_norm]
  have hΦt : Φ t < ε / 2 := by
    have h := htδ ht
    simp only [Φ, sub_self, norm_zero, zero_mul, mul_zero, add_zero,
      Finset.sum_const_zero, Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  exact (norm_unitaryConjCLM_sub_le_of_finset (hV_norm t) (hV_norm t₀) ρ F e f σ hσ₀).trans_lt
    (by linarith)

/-- The unitary conjugation contraction semigroup `T₀(t) ρ := U(-t) ρ U(t)` on `TraceClassEnd H`
associated with the Stone unitary group `U` of `H₀`. -/
def unitaryConjSemigroup (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) :
    TauCeti.Semigroups.ContractionSemigroup (TraceClassEnd H) :=
  let U := (hH₀.existsUnique_isUnitary_complexGenerator_eq_I_smul).choose
  let hU := (hH₀.existsUnique_isUnitary_complexGenerator_eq_I_smul).choose_spec.1.1
  { toFun := fun t ↦
      (unitaryConjCLM (PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU (-t.1))).restrictScalars ℝ
    map_zero' := by
      ext ρ x
      simp [PaperLib.ContinuousLinearMap.unitaryGroupCLM_zero, unitaryConjCLM_def,
        sandwichCLM_def, ContinuousLinearMap.adjoint_id]
    map_add' := fun s t ↦ by
      ext ρ x
      simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply,
        toContinuousLinearMap_unitaryConjCLM,
        PaperLib.ContinuousLinearMap.unitaryGroupCLM_apply,
        PaperLib.ContinuousLinearMap.adjoint_unitaryGroupCLM, neg_neg]
      change U (-(↑(s + t) : ℝ)) (ρ.toContinuousLinearMap (U (↑(s + t) : ℝ) x)) =
        U (-↑s) (U (-↑t) (ρ.toContinuousLinearMap (U ↑t (U ↑s x))))
      rw [show -(↑(s + t) : ℝ) = -↑s + -↑t by rw [NNReal.coe_add, neg_add],
        show (↑(s + t) : ℝ) = ↑t + ↑s by rw [NNReal.coe_add, add_comm],
        U.map_add_apply (-↑s) (-↑t), U.map_add_apply ↑t ↑s]
    continuousAt_zero' := fun ρ ↦
      ((PaperLib.ContinuousLinearMap.continuous_unitaryConjCLM_stronglyContinuousGroup_neg U hU
        ρ).comp NNReal.continuous_coe).continuousAt
    contracting := fun t ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ρ ↦ by
      rw [one_mul]
      exact (norm_unitaryConjCLM_apply_of_mem_unitary
        (PaperLib.ContinuousLinearMap.unitaryGroupCLM_mem_unitary U hU (-t.1)) ρ).le }

/-- Pointwise action of `PaperLib.QuantumDynamics.unitaryConjSemigroup` via the Stone unitary
group `U`. -/
theorem unitaryConjSemigroup_apply (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀)
    (t : ℝ≥0) (ρ : TraceClassEnd H) :
    let U := (hH₀.existsUnique_isUnitary_complexGenerator_eq_I_smul).choose
    let hU := (hH₀.existsUnique_isUnitary_complexGenerator_eq_I_smul).choose_spec.1.1
    unitaryConjSemigroup H₀ hH₀ t ρ =
      unitaryConjCLM (PaperLib.ContinuousLinearMap.unitaryGroupCLM U hU (-t.1)) ρ := (rfl)

/-- The unitary conjugation semigroup `unitaryConjSemigroup H₀ hH₀` is complex linear. -/
theorem isComplexLinear_unitaryConjSemigroup (H₀ : H →ₗ.[ℂ] H) (hH₀ : IsSelfAdjoint H₀) :
    (unitaryConjSemigroup H₀ hH₀).toStronglyContinuousSemigroup.IsComplexLinear := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t c ρ
  simp only [TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    unitaryConjSemigroup_apply, map_smul]

end UnitaryGroupComplete

end PaperLib.QuantumDynamics
