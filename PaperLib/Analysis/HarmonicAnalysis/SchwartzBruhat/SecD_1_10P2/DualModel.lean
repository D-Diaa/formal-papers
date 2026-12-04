/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_10P2.DualGroup
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_10P2.ElementaryLpSeminorms

import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Model Invariant Differential-Symbol Operators and Seminorm Equivalences

This module constructs the invariant differential-symbol operator action
`elemInvariantOp D' D : ElemSchwartz m n r F →ₗ[ℂ] ElemSchwartz m n r F` (`f ↦ p(D') · D(f)`),
proves its uniform boundedness and `L^q(ν)` integrability for every additive Haar measure `ν`,
proves the general basis-reduction lemma `withSeminorms_of_subadditive_basis`, and establishes
Proposition D.1.10.6 (1)–(4) on `ElemSchwartz m n r F` (for arbitrary Lie algebra bases and
arbitrary additive Haar measures).

## Main declarations

* Smooth embedding and invariant operator action: `SchwartzBruhat.ElemSchwartz.toSmoothLM`,
  `SchwartzBruhat.ElemSchwartz.toSmoothLM_injective`, `SchwartzBruhat.elemInvariantOp`,
  `SchwartzBruhat.elemInvariantOp_basisDiffOp`, `SchwartzBruhat.bddAbove_elemInvariantOp`,
  `SchwartzBruhat.memLp_elemInvariantOp`.
* Model seminorm families and equivalences: `SchwartzBruhat.modelSupSeminorm`,
  `SchwartzBruhat.modelHaarLpSeminorm`, `SchwartzBruhat.withSeminorms_of_subadditive_basis`,
  `SchwartzBruhat.withSeminorms_modelSupSeminorm`,
  `SchwartzBruhat.withSeminorms_basis_modelSupSeminorm`,
  `SchwartzBruhat.withSeminorms_modelHaarLpSeminorm`,
  `SchwartzBruhat.withSeminorms_basis_modelHaarLpSeminorm`.

## Source correspondence

* Coordinate invariant differential-symbol action $p(D') \cdot D(f)$ on
  $\mathcal{S}(\mathbb{R}^m \times \mathbb{T}^n \times \mathbb{Z}^r \times F)$ and equivalence
  of the four seminorm families (1)–(4) in Proposition D.1.10.6 on the model space.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace SchwartzBruhat

section ModelOperators

/-- Canonical injective `ℂ`-linear embedding
`ElemSchwartz m n r F →ₗ[ℂ] smoothSubalgebra (ModelGroup m n r F)`. -/
def ElemSchwartz.toSmoothLM (m n r : ℕ) (F : Type*)
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] :
    ElemSchwartz m n r F →ₗ[ℂ] smoothSubalgebra (ModelGroup m n r F) where
  toFun f := ⟨f, by exact groupSmooth_iff_elemSmooth.mpr f.smooth⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem ElemSchwartz.coe_toSmoothLM {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] (f : ElemSchwartz m n r F) :
    (ElemSchwartz.toSmoothLM m n r F f : ModelGroup m n r F → ℂ) = f := rfl

/-- Injectivity of `ElemSchwartz.toSmoothLM`. -/
theorem ElemSchwartz.toSmoothLM_injective {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] :
    Function.Injective (ElemSchwartz.toSmoothLM m n r F) := fun _ _ h ↦
  ElemSchwartz.ext fun p ↦ congrArg (fun u : smoothSubalgebra (ModelGroup m n r F) ↦
    (u : ModelGroup m n r F → ℂ) p) h

private lemma exists_finset_sum_basisDiffOp_sum {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b : Module.Basis (ι₁ ⊕ ι₂) ℝ (ElemLieAlgebra G)) (D : InvariantDiffOp G) :
    ∃ (S : Finset ((ι₁ → ℕ) × (ι₂ → ℕ))) (c : (ι₁ → ℕ) × (ι₂ → ℕ) → ℂ),
      D = ∑ p ∈ S, c p • basisDiffOp b (Sum.elim p.1 p.2) := by
  classical
  have hmem : D ∈ Submodule.span ℂ (Set.range (basisDiffOp b)) := by
    rw [span_range_basisDiffOp_eq_top b]; trivial
  obtain ⟨c₀, hc₀⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  let e : (ι₁ → ℕ) × (ι₂ → ℕ) ≃ (ι₁ ⊕ ι₂ → ℕ) :=
    { toFun := fun p ↦ Sum.elim p.1 p.2
      invFun := fun α ↦ (fun i ↦ α (Sum.inl i), fun j ↦ α (Sum.inr j))
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun α ↦ funext fun x ↦ by cases x <;> rfl }
  refine ⟨c₀.support.preimage e e.injective.injOn, fun p ↦ c₀ (e p), ?_⟩
  rw [← hc₀, Finsupp.sum]
  have heq : ∑ p ∈ c₀.support.preimage e e.injective.injOn,
      c₀ (e p) • basisDiffOp b (Sum.elim p.1 p.2) =
      ∑ α ∈ c₀.support, c₀ α • basisDiffOp b α := by
    refine Finset.sum_bij (fun p _ ↦ e p)
      (fun p hp ↦ by simpa using hp) (fun p₁ _ p₂ _ h ↦ e.injective h)
      (fun α hα ↦ ⟨e.symm α, by simpa using hα, e.apply_symm_apply α⟩)
      (fun _ _ ↦ rfl)
  exact heq.symm

private lemma exists_finset_sum_basisDiffOp {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (ElemLieAlgebra G)) (D : InvariantDiffOp G) :
    ∃ (S : Finset (ι → ℕ)) (c : (ι → ℕ) → ℂ),
      D = ∑ α ∈ S, c α • basisDiffOp b α := by
  classical
  have hmem : D ∈ Submodule.span ℂ (Set.range (basisDiffOp b)) := by
    rw [span_range_basisDiffOp_eq_top b]; trivial
  obtain ⟨c₀, hc₀⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  exact ⟨c₀.support, c₀, by rw [← hc₀, Finsupp.sum]⟩

private lemma elemInvariantOp_formula_exists {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    (D' : InvariantDiffOp (DualAddGroup (ModelGroup m n r F)))
    (D : InvariantDiffOp (ModelGroup m n r F)) (f : ElemSchwartz m n r F) :
    ∃ g : ElemSchwartz m n r F, ∀ p : ModelGroup m n r F,
      g p = dualSymbol D' p *
        (D.1 (ElemSchwartz.toSmoothLM m n r F f) : ModelGroup m n r F → ℂ) p := by
  obtain ⟨S', c', hD'⟩ := exists_finset_sum_basisDiffOp_sum (modelDualLieBasis m n r F) D'
  obtain ⟨S, c, hD⟩ := exists_finset_sum_basisDiffOp_sum (modelLieBasis m n r F) D
  refine ⟨∑ q ∈ S', ∑ p ∈ S,
    (c' q * c p * modelDualCoeff q.1 q.2) • elemMonomialOp q.1 q.2 p.1 p.2 f, fun x ↦ ?_⟩
  rcases x with ⟨x₀, z₀, a₀, b₀⟩
  have hsum_elem :
      ∀ {κ : Type} (s : Finset κ) (F₀ : κ → ElemSchwartz m n r F),
        (∑ u ∈ s, F₀ u) (x₀, z₀, a₀, b₀) = ∑ u ∈ s, F₀ u (x₀, z₀, a₀, b₀) := by
    intro κ s F₀
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert u s hu ih => simp [Finset.sum_insert hu, ih]
  have hD'_val :
      dualSymbol D' (x₀, z₀, a₀, b₀) =
        ∑ q ∈ S', c' q * (modelDualCoeff q.1 q.2 * realMonomial q.1 x₀ * intMonomial q.2 a₀) := by
    change (dualSymbolAlgHom D' : ModelGroup m n r F → ℂ) (x₀, z₀, a₀, b₀) = _
    rw [hD', map_sum]
    have hs : ∀ {κ : Type} (s : Finset κ) (H : κ → smoothSubalgebra (ModelGroup m n r F)),
        ((∑ u ∈ s, H u : smoothSubalgebra (ModelGroup m n r F)) : ModelGroup m n r F → ℂ)
          (x₀, z₀, a₀, b₀) =
          ∑ u ∈ s, (H u : ModelGroup m n r F → ℂ) (x₀, z₀, a₀, b₀) := by
      intro κ s H
      classical
      induction s using Finset.induction_on with
      | empty => rfl
      | insert u s hu ih =>
        rw [Finset.sum_insert hu, Subalgebra.coe_add, Pi.add_apply, ih, Finset.sum_insert hu]
    rw [hs S' _]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [dualSymbolAlgHom_apply, dualSymbol_smul, dualSymbol_basisDiffOp_modelDualLieBasis]
  have hD_val :
      (D.1 (ElemSchwartz.toSmoothLM m n r F f) : ModelGroup m n r F → ℂ) (x₀, z₀, a₀, b₀) =
        ∑ p ∈ S, c p * elemPartialDeriv p.1 p.2 f (x₀, z₀, a₀, b₀) := by
    rw [hD]
    have hs : ∀ {κ : Type} (s : Finset κ) (H : κ → InvariantDiffOp (ModelGroup m n r F)),
        (((∑ u ∈ s, H u).1 (ElemSchwartz.toSmoothLM m n r F f) : ModelGroup m n r F → ℂ)
          (x₀, z₀, a₀, b₀)) =
          ∑ u ∈ s, ((H u).1 (ElemSchwartz.toSmoothLM m n r F f) : ModelGroup m n r F → ℂ)
            (x₀, z₀, a₀, b₀) := by
      intro κ s H
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert u s hu ih =>
        rw [Finset.sum_insert hu]
        have hadd :
            ((H u + ∑ v ∈ s, H v).1 (ElemSchwartz.toSmoothLM m n r F f) :
              ModelGroup m n r F → ℂ) (x₀, z₀, a₀, b₀) =
              ((H u).1 (ElemSchwartz.toSmoothLM m n r F f) : ModelGroup m n r F → ℂ)
                (x₀, z₀, a₀, b₀) +
                (((∑ v ∈ s, H v).1 (ElemSchwartz.toSmoothLM m n r F f) :
                  ModelGroup m n r F → ℂ) (x₀, z₀, a₀, b₀)) := by
          change (((H u).1 + (∑ v ∈ s, H v).1) (ElemSchwartz.toSmoothLM m n r F f) :
            ModelGroup m n r F → ℂ) (x₀, z₀, a₀, b₀) = _
          rw [LinearMap.add_apply, Subalgebra.coe_add, Pi.add_apply]
        rw [hadd, ih, Finset.sum_insert hu]
    rw [hs S _]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change ((c p • (basisDiffOp (modelLieBasis m n r F) (Sum.elim p.1 p.2)).1)
      (ElemSchwartz.toSmoothLM m n r F f) : ModelGroup m n r F → ℂ) (x₀, z₀, a₀, b₀) = _
    rw [LinearMap.smul_apply, Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul,
      basisDiffOp_modelLieBasis_apply]
    rfl
  rw [hsum_elem S' _, hD'_val, hD_val, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hsum_elem S _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [ElemSchwartz.coe_smul, elemMonomialOp_apply, smul_eq_mul]
  ring

/-- Action `f ↦ p(D') · D(f)` on `ElemSchwartz m n r F` for any `D' ∈ Diff(Ĝ)` and
`D ∈ Diff(G)`. -/
noncomputable def elemInvariantOp {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    (D' : InvariantDiffOp (DualAddGroup (ModelGroup m n r F)))
    (D : InvariantDiffOp (ModelGroup m n r F)) :
    ElemSchwartz m n r F →ₗ[ℂ] ElemSchwartz m n r F where
  toFun f :=
    { toFun := fun p ↦ dualSymbol D' p *
        (D.1 (ElemSchwartz.toSmoothLM m n r F f) : ModelGroup m n r F → ℂ) p
      smooth' := fun a b ↦ by
        obtain ⟨g, hg⟩ := elemInvariantOp_formula_exists D' D f
        simpa only [← hg] using g.smooth a b
      decay' := fun γ β δ μ ↦ by
        obtain ⟨g, hg⟩ := elemInvariantOp_formula_exists D' D f
        have heq : (fun p ↦ dualSymbol D' p *
            (D.1 (ElemSchwartz.toSmoothLM m n r F f) : ModelGroup m n r F → ℂ) p) = g.toFun :=
          funext fun p ↦ (hg p).symm
        rw [heq]
        exact g.decay' γ β δ μ }
  map_add' f₁ f₂ := ElemSchwartz.ext fun p ↦ by
    change dualSymbol D' p *
        ((D.1 (ElemSchwartz.toSmoothLM m n r F f₁ +
          ElemSchwartz.toSmoothLM m n r F f₂) : ModelGroup m n r F → ℂ) p) =
      dualSymbol D' p *
          (D.1 (ElemSchwartz.toSmoothLM m n r F f₁) : ModelGroup m n r F → ℂ) p +
        dualSymbol D' p *
          (D.1 (ElemSchwartz.toSmoothLM m n r F f₂) : ModelGroup m n r F → ℂ) p
    rw [map_add, Subalgebra.coe_add, Pi.add_apply, mul_add]
  map_smul' c f := ElemSchwartz.ext fun p ↦ by
    change dualSymbol D' p *
        ((D.1 (c • ElemSchwartz.toSmoothLM m n r F f) : ModelGroup m n r F → ℂ) p) =
      c • (dualSymbol D' p *
        (D.1 (ElemSchwartz.toSmoothLM m n r F f) : ModelGroup m n r F → ℂ) p)
    rw [map_smul, Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

@[simp, grind =]
theorem elemInvariantOp_apply {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    (D' : InvariantDiffOp (DualAddGroup (ModelGroup m n r F)))
    (D : InvariantDiffOp (ModelGroup m n r F))
    (f : ElemSchwartz m n r F) (p : ModelGroup m n r F) :
    elemInvariantOp D' D f p =
      dualSymbol D' p * (D.1 (ElemSchwartz.toSmoothLM m n r F f) : ModelGroup m n r F → ℂ) p := rfl

@[simp, grind =]
theorem elemInvariantOp_basisDiffOp {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    (γ : Fin m → ℕ) (δ : Fin r → ℕ) (β : Fin m → ℕ) (μ : Fin n → ℕ)
    (f : ElemSchwartz m n r F) :
    elemInvariantOp
        (basisDiffOp (modelDualLieBasis m n r F) (Sum.elim γ δ))
        (basisDiffOp (modelLieBasis m n r F) (Sum.elim β μ)) f =
      modelDualCoeff γ δ • elemMonomialOp γ δ β μ f := by
  ext ⟨x, z, a, b⟩
  simp only [elemInvariantOp_apply, dualSymbol_basisDiffOp_modelDualLieBasis,
    basisDiffOp_modelLieBasis_apply, ElemSchwartz.coe_toSmoothLM, ElemSchwartz.coe_smul,
    elemMonomialOp_apply, smul_eq_mul]
  ring

/-- Uniform boundedness of `‖elemInvariantOp D' D f‖` on `ModelGroup m n r F`. -/
theorem bddAbove_elemInvariantOp {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    (D' : InvariantDiffOp (DualAddGroup (ModelGroup m n r F)))
    (D : InvariantDiffOp (ModelGroup m n r F))
    (f : ElemSchwartz m n r F) :
    BddAbove (Set.range fun p : ModelGroup m n r F ↦ ‖elemInvariantOp D' D f p‖) := by
  obtain ⟨C, hC⟩ := (elemInvariantOp D' D f).decay' 0 0 0 0
  refine ⟨C, ?_⟩
  rintro _ ⟨p, rfl⟩
  have hp := hC p
  simp only [realMonomialNorm_zero, intMonomialNorm_zero, one_mul, elemPartialDeriv_zero] at hp
  exact hp

/-- `L^q` integrability (`MemLp`) of `elemInvariantOp D' D f` for every additive Haar measure `ν`
on `ModelGroup m n r F` and every `1 ≤ q`. -/
theorem memLp_elemInvariantOp {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    [MeasurableSpace F] [BorelSpace F]
    (ν : Measure (ModelGroup m n r F)) [Measure.IsAddHaarMeasure ν]
    {q : ℝ} (hq : 1 ≤ q)
    (D' : InvariantDiffOp (DualAddGroup (ModelGroup m n r F)))
    (D : InvariantDiffOp (ModelGroup m n r F))
    (f : ElemSchwartz m n r F) :
    MemLp (elemInvariantOp D' D f) (ENNReal.ofReal q) ν := by
  let _ : Fintype F := Fintype.ofFinite F
  have _ : MeasurableSingletonClass F := inferInstance
  have _ : BorelSpace (ModelGroup m n r F) := borelSpace_modelGroup m n r F
  have _ : Measure.IsAddHaarMeasure (modelHaarMeasure m n r F) :=
    isAddHaarMeasure_modelHaarMeasure m n r F
  have h0 : MemLp (elemMonomialOp 0 0 0 0 (elemInvariantOp D' D f))
      (ENNReal.ofReal q) (modelHaarMeasure m n r F) :=
    (elemInvariantOp D' D f).memLp_elemMonomialOp 0 0 0 0 hq
  have heq : (elemMonomialOp 0 0 0 0 (elemInvariantOp D' D f) : ModelGroup m n r F → ℂ) =
      elemInvariantOp D' D f := funext fun p ↦ by
    rw [elemMonomialOp_apply, realMonomial_zero, intMonomial_zero, one_mul, one_mul,
      elemPartialDeriv_zero]
  have hmem0 : MemLp (elemInvariantOp D' D f) (ENNReal.ofReal q) (modelHaarMeasure m n r F) := by
    simpa only [heq] using h0
  rw [Measure.isAddLeftInvariant_eq_smul ν (modelHaarMeasure m n r F)]
  exact hmem0.smul_measure ENNReal.coe_ne_top

/-- Supremum seminorm `‖p(D') · D(f)‖_{sup}` on `ElemSchwartz m n r F`. -/
noncomputable def modelSupSeminorm {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    (D' : InvariantDiffOp (DualAddGroup (ModelGroup m n r F)))
    (D : InvariantDiffOp (ModelGroup m n r F)) :
    Seminorm ℂ (ElemSchwartz m n r F) :=
  Seminorm.ofSMulLE
    (fun f ↦ ⨆ p : ModelGroup m n r F, ‖elemInvariantOp D' D f p‖)
    (by
      have hz : ∀ p : ModelGroup m n r F, ‖elemInvariantOp D' D 0 p‖ = 0 := fun p ↦ by
        rw [map_zero]; simp
      simp only [hz, ciSup_const])
    (fun f g ↦ Real.iSup_le (fun p ↦ by
      have hadd : elemInvariantOp D' D (f + g) p =
          elemInvariantOp D' D f p + elemInvariantOp D' D g p := by
        rw [map_add]; rfl
      rw [hadd]
      exact (norm_add_le _ _).trans (add_le_add
        (le_ciSup (bddAbove_elemInvariantOp D' D f) p)
        (le_ciSup (bddAbove_elemInvariantOp D' D g) p)))
      (add_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
        (Real.iSup_nonneg fun _ ↦ norm_nonneg _)))
    (fun c f ↦ Real.iSup_le (fun p ↦ by
      have hsmul : elemInvariantOp D' D (c • f) p = c • elemInvariantOp D' D f p := by
        rw [map_smul]; rfl
      rw [hsmul, norm_smul]
      exact mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_elemInvariantOp D' D f) p)
        (norm_nonneg c))
      (mul_nonneg (norm_nonneg c) (Real.iSup_nonneg fun _ ↦ norm_nonneg _)))

@[simp, grind =]
theorem modelSupSeminorm_apply {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    (D' : InvariantDiffOp (DualAddGroup (ModelGroup m n r F)))
    (D : InvariantDiffOp (ModelGroup m n r F))
    (f : ElemSchwartz m n r F) :
    modelSupSeminorm D' D f = ⨆ p : ModelGroup m n r F, ‖elemInvariantOp D' D f p‖ := rfl

/-- Pointwise bound of `‖elemInvariantOp D' D f p‖` by `modelSupSeminorm D' D f`. -/
theorem le_modelSupSeminorm {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    (D' : InvariantDiffOp (DualAddGroup (ModelGroup m n r F)))
    (D : InvariantDiffOp (ModelGroup m n r F))
    (f : ElemSchwartz m n r F) (p : ModelGroup m n r F) :
    ‖elemInvariantOp D' D f p‖ ≤ modelSupSeminorm D' D f :=
  le_ciSup (bddAbove_elemInvariantOp D' D f) p

/-- `L^q` seminorm `‖p(D') · D(f)‖_{L^q(ν)}` (`1 ≤ q`) on `ElemSchwartz m n r F` with respect
to any additive Haar measure `ν` on `ModelGroup m n r F`. -/
noncomputable def modelHaarLpSeminorm {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    [MeasurableSpace F] [BorelSpace F]
    (ν : Measure (ModelGroup m n r F)) [Measure.IsAddHaarMeasure ν]
    {q : ℝ} (hq : 1 ≤ q)
    (D' : InvariantDiffOp (DualAddGroup (ModelGroup m n r F)))
    (D : InvariantDiffOp (ModelGroup m n r F)) :
    Seminorm ℂ (ElemSchwartz m n r F) :=
  Seminorm.ofSMulLE
    (fun f ↦ ENNReal.toReal (eLpNorm (elemInvariantOp D' D f) (ENNReal.ofReal q) ν))
    (by
      have h0 : (elemInvariantOp D' D (0 : ElemSchwartz m n r F) : ModelGroup m n r F → ℂ) = 0 :=
        funext fun _ ↦ by rw [map_zero]; rfl
      rw [h0, eLpNorm_zero, ENNReal.toReal_zero])
    (fun f g ↦ by
      have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
      have hadd : (elemInvariantOp D' D (f + g) : ModelGroup m n r F → ℂ) =
          (elemInvariantOp D' D f : ModelGroup m n r F → ℂ) +
            (elemInvariantOp D' D g : ModelGroup m n r F → ℂ) :=
        funext fun _ ↦ by simp [map_add]
      rw [hadd]
      have hf_ne := (memLp_elemInvariantOp ν hq D' D f).eLpNorm_ne_top
      have hg_ne := (memLp_elemInvariantOp ν hq D' D g).eLpNorm_ne_top
      exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf_ne, hg_ne⟩)
        (eLpNorm_add_le hq1)).trans_eq (ENNReal.toReal_add hf_ne hg_ne))
    (fun c f ↦ by
      have hsmul : (elemInvariantOp D' D (c • f) : ModelGroup m n r F → ℂ) =
          c • (elemInvariantOp D' D f : ModelGroup m n r F → ℂ) :=
        funext fun _ ↦ by simp [map_smul]
      rw [hsmul, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm])

@[simp, grind =]
theorem modelHaarLpSeminorm_apply {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    [MeasurableSpace F] [BorelSpace F]
    (ν : Measure (ModelGroup m n r F)) [Measure.IsAddHaarMeasure ν]
    {q : ℝ} (hq : 1 ≤ q)
    (D' : InvariantDiffOp (DualAddGroup (ModelGroup m n r F)))
    (D : InvariantDiffOp (ModelGroup m n r F))
    (f : ElemSchwartz m n r F) :
    modelHaarLpSeminorm ν hq D' D f =
      ENNReal.toReal (eLpNorm (elemInvariantOp D' D f) (ENNReal.ofReal q) ν) := rfl

/-- General basis-reduction lemma for seminorm families indexed by
`InvariantDiffOp (DualAddGroup G) × InvariantDiffOp G`: any seminorm constructor `P` that is
subadditive and complex-homogeneous in each operator argument generates the same topology as its
restriction to `(basisDiffOp b' β, basisDiffOp b α)` for any finite `ℝ`-bases `b` of `L(G)` and
`b'` of `L(Ĝ)`. -/
theorem withSeminorms_of_subadditive_basis {G E : Type*}
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (P : InvariantDiffOp (DualAddGroup G) → InvariantDiffOp G → Seminorm ℂ E)
    (hadd₁ : ∀ D₁' D₂' D, P (D₁' + D₂') D ≤ P D₁' D + P D₂' D)
    (hsmul₁ : ∀ (c : ℂ) D' D, P (c • D') D ≤ ‖c‖₊ • P D' D)
    (hadd₂ : ∀ D' D₁ D₂, P D' (D₁ + D₂) ≤ P D' D₁ + P D' D₂)
    (hsmul₂ : ∀ (c : ℂ) D' D, P D' (c • D) ≤ ‖c‖₊ • P D' D)
    {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (b : Module.Basis ι ℝ (ElemLieAlgebra G))
    (b' : Module.Basis ι' ℝ (ElemLieAlgebra (DualAddGroup G)))
    (hP : WithSeminorms (fun p : InvariantDiffOp (DualAddGroup G) × InvariantDiffOp G ↦
      P p.1 p.2)) :
    WithSeminorms (fun βα : (ι' → ℕ) × (ι → ℕ) ↦
      P (basisDiffOp b' βα.1) (basisDiffOp b βα.2)) := by
  have hzero₁ : ∀ D, P 0 D = 0 := fun D ↦ by
    ext f
    have h0 := hsmul₁ (0 : ℂ) 0 D f
    simp only [zero_smul, nnNorm_zero, zero_apply] at h0
    exact le_antisymm h0 (apply_nonneg _ _)
  have hzero₂ : ∀ D', P D' 0 = 0 := fun D' ↦ by
    ext f
    have h0 := hsmul₂ (0 : ℂ) D' 0 f
    simp only [zero_smul, nnNorm_zero, zero_apply] at h0
    exact le_antisymm h0 (apply_nonneg _ _)
  have hsum₁ : ∀ (s : Finset (ι' → ℕ)) (F' : (ι' → ℕ) → InvariantDiffOp (DualAddGroup G))
      (D : InvariantDiffOp G) (g : E), P (∑ u ∈ s, F' u) D g ≤ ∑ u ∈ s, P (F' u) D g := by
    intro s F' D g
    classical
    induction s using Finset.induction_on with
    | empty => simp [hzero₁ D]
    | insert u s hu ih =>
      rw [Finset.sum_insert hu, Finset.sum_insert hu]
      have htri := hadd₁ (F' u) (∑ v ∈ s, F' v) D g
      simp only [add_apply] at htri
      exact htri.trans (add_le_add le_rfl ih)
  have hsum₂ : ∀ (s : Finset (ι → ℕ)) (D' : InvariantDiffOp (DualAddGroup G))
      (F₀ : (ι → ℕ) → InvariantDiffOp G) (g : E),
      P D' (∑ u ∈ s, F₀ u) g ≤ ∑ u ∈ s, P D' (F₀ u) g := by
    intro s D' F₀ g
    classical
    induction s using Finset.induction_on with
    | empty => simp [hzero₂ D']
    | insert u s hu ih =>
      rw [Finset.sum_insert hu, Finset.sum_insert hu]
      have htri := hadd₂ D' (F₀ u) (∑ v ∈ s, F₀ v) g
      simp only [add_apply] at htri
      exact htri.trans (add_le_add le_rfl ih)
  refine hP.congr (fun βα ↦ ⟨{(basisDiffOp b' βα.1, basisDiffOp b βα.2)}, 1, by simp⟩)
    fun p ↦ ?_
  classical
  obtain ⟨S', c', hD'⟩ := exists_finset_sum_basisDiffOp b' p.1
  obtain ⟨S, c, hD⟩ := exists_finset_sum_basisDiffOp b p.2
  let C : ℝ≥0 := ∑ β ∈ S', ∑ α ∈ S, ‖c' β‖₊ * ‖c α‖₊
  refine ⟨S' ×ˢ S, C, fun f ↦ ?_⟩
  have hle1 : P p.1 p.2 f ≤ ∑ β ∈ S', ‖c' β‖ * P (basisDiffOp b' β) p.2 f := by
    rw [hD']
    refine (hsum₁ S' (fun β ↦ c' β • basisDiffOp b' β) p.2 f).trans
      (Finset.sum_le_sum fun β _ ↦ ?_)
    have hsm := hsmul₁ (c' β) (basisDiffOp b' β) p.2 f
    simp only [smul_apply, NNReal.smul_def, smul_eq_mul, coe_nnNorm] at hsm
    exact hsm
  have hle2 (β : ι' → ℕ) : P (basisDiffOp b' β) p.2 f ≤
      ∑ α ∈ S, ‖c α‖ * P (basisDiffOp b' β) (basisDiffOp b α) f := by
    rw [hD]
    refine (hsum₂ S (basisDiffOp b' β) (fun α ↦ c α • basisDiffOp b α) f).trans
      (Finset.sum_le_sum fun α _ ↦ ?_)
    have hsm := hsmul₂ (c α) (basisDiffOp b' β) (basisDiffOp b α) f
    simp only [smul_apply, NNReal.smul_def, smul_eq_mul, coe_nnNorm] at hsm
    exact hsm
  have hsup (β : ι' → ℕ) (hβ : β ∈ S') (α : ι → ℕ) (hα : α ∈ S) :
      P (basisDiffOp b' β) (basisDiffOp b α) f ≤
        ((S' ×ˢ S).sup fun βα ↦ P (basisDiffOp b' βα.1) (basisDiffOp b βα.2)) f := by
    let g : (ι' → ℕ) × (ι → ℕ) → Seminorm ℂ E :=
      fun βα ↦ P (basisDiffOp b' βα.1) (basisDiffOp b βα.2)
    have hle : g (β, α) ≤ (S' ×ˢ S).sup g :=
      Finset.le_sup (f := g) (Finset.mem_product.mpr ⟨hβ, hα⟩)
    exact hle f
  calc P p.1 p.2 f
      ≤ ∑ β ∈ S', ‖c' β‖ * P (basisDiffOp b' β) p.2 f := hle1
    _ ≤ ∑ β ∈ S', ‖c' β‖ * ∑ α ∈ S, ‖c α‖ * P (basisDiffOp b' β) (basisDiffOp b α) f := by
        gcongr with β _
        exact hle2 β
    _ = ∑ β ∈ S', ∑ α ∈ S, (‖c' β‖ * ‖c α‖) * P (basisDiffOp b' β) (basisDiffOp b α) f := by
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ by ring
    _ ≤ ∑ β ∈ S', ∑ α ∈ S, (‖c' β‖ * ‖c α‖) *
          ((S' ×ˢ S).sup fun βα ↦ P (basisDiffOp b' βα.1) (basisDiffOp b βα.2)) f := by
        gcongr with β hβ α hα
        exact hsup β hβ α hα
    _ = (C • (S' ×ˢ S).sup fun βα ↦ P (basisDiffOp b' βα.1) (basisDiffOp b βα.2)) f := by
        simp only [smul_apply, NNReal.smul_def, smul_eq_mul, C, NNReal.coe_sum,
          NNReal.coe_mul, coe_nnNorm]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [Finset.sum_mul]

private lemma modelSupSeminorm_subadditive_left {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    (D₁' D₂' : InvariantDiffOp (DualAddGroup (ModelGroup m n r F)))
    (D : InvariantDiffOp (ModelGroup m n r F)) :
    modelSupSeminorm (D₁' + D₂') D ≤ modelSupSeminorm D₁' D + modelSupSeminorm D₂' D := by
  intro f
  refine Real.iSup_le (fun p ↦ ?_)
    (add_nonneg (apply_nonneg (modelSupSeminorm D₁' D) f)
      (apply_nonneg (modelSupSeminorm D₂' D) f))
  have hadd : elemInvariantOp (D₁' + D₂') D f p =
      elemInvariantOp D₁' D f p + elemInvariantOp D₂' D f p := by
    simp only [elemInvariantOp_apply, dualSymbol_add, add_mul]
  rw [hadd]
  exact (norm_add_le _ _).trans (add_le_add (le_modelSupSeminorm D₁' D f p)
    (le_modelSupSeminorm D₂' D f p))

private lemma modelSupSeminorm_smul_left {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    (c : ℂ) (D' : InvariantDiffOp (DualAddGroup (ModelGroup m n r F)))
    (D : InvariantDiffOp (ModelGroup m n r F)) :
    modelSupSeminorm (c • D') D ≤ ‖c‖₊ • modelSupSeminorm D' D := by
  intro f
  refine Real.iSup_le (fun p ↦ ?_)
    (mul_nonneg (norm_nonneg c) (apply_nonneg (modelSupSeminorm D' D) f))
  have hsmul : elemInvariantOp (c • D') D f p = c * elemInvariantOp D' D f p := by
    simp only [elemInvariantOp_apply, dualSymbol_smul, mul_assoc]
  rw [hsmul, norm_mul]
  exact mul_le_mul_of_nonneg_left (le_modelSupSeminorm D' D f p) (norm_nonneg c)

private lemma modelSupSeminorm_subadditive_right {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    (D' : InvariantDiffOp (DualAddGroup (ModelGroup m n r F)))
    (D₁ D₂ : InvariantDiffOp (ModelGroup m n r F)) :
    modelSupSeminorm D' (D₁ + D₂) ≤ modelSupSeminorm D' D₁ + modelSupSeminorm D' D₂ := by
  intro f
  refine Real.iSup_le (fun p ↦ ?_)
    (add_nonneg (apply_nonneg (modelSupSeminorm D' D₁) f)
      (apply_nonneg (modelSupSeminorm D' D₂) f))
  have hadd : elemInvariantOp D' (D₁ + D₂) f p =
      elemInvariantOp D' D₁ f p + elemInvariantOp D' D₂ f p := by
    simp [elemInvariantOp_apply, mul_add]
  rw [hadd]
  exact (norm_add_le _ _).trans (add_le_add (le_modelSupSeminorm D' D₁ f p)
    (le_modelSupSeminorm D' D₂ f p))

private lemma modelSupSeminorm_smul_right {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    (c : ℂ) (D' : InvariantDiffOp (DualAddGroup (ModelGroup m n r F)))
    (D : InvariantDiffOp (ModelGroup m n r F)) :
    modelSupSeminorm D' (c • D) ≤ ‖c‖₊ • modelSupSeminorm D' D := by
  intro f
  refine Real.iSup_le (fun p ↦ ?_)
    (mul_nonneg (norm_nonneg c) (apply_nonneg (modelSupSeminorm D' D) f))
  have hsmul : elemInvariantOp D' (c • D) f p = c * elemInvariantOp D' D f p := by
    simp only [elemInvariantOp_apply, SetLike.val_smul, LinearMap.smul_apply,
      Pi.smul_apply, smul_eq_mul, mul_left_comm]
  rw [hsmul, norm_mul]
  exact mul_le_mul_of_nonneg_left (le_modelSupSeminorm D' D f p) (norm_nonneg c)

/-- The invariant-operator supremum seminorm family `modelSupSeminorm D' D` for varying
`D' ∈ Diff(Ĝ)` and `D ∈ Diff(G)` generates the canonical locally convex topology on
`ElemSchwartz m n r F`. -/
theorem withSeminorms_modelSupSeminorm (m n r : ℕ) (F : Type*)
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F] :
    WithSeminorms
      (fun p : InvariantDiffOp (DualAddGroup (ModelGroup m n r F)) ×
          InvariantDiffOp (ModelGroup m n r F) ↦ modelSupSeminorm p.1 p.2) := by
  classical
  refine (withSeminorms_elemSupSeminorm m n r F).congr (fun p ↦ ?_) (fun idx ↦ ?_)
  · obtain ⟨S', c', hD'⟩ := exists_finset_sum_basisDiffOp_sum (modelDualLieBasis m n r F) p.1
    obtain ⟨S, c, hD⟩ := exists_finset_sum_basisDiffOp_sum (modelLieBasis m n r F) p.2
    let idxSet : Finset ((Fin m → ℕ) × (Fin m → ℕ) × (Fin r → ℕ) × (Fin n → ℕ)) :=
      (S' ×ˢ S).image fun qp ↦ (qp.1.1, qp.2.1, qp.1.2, qp.2.2)
    let C : ℝ≥0 := ∑ q ∈ S', ∑ p₀ ∈ S, ‖c' q‖₊ * ‖c p₀‖₊ * ‖modelDualCoeff q.1 q.2‖₊
    let supFam : SeminormFamily ℂ (ElemSchwartz m n r F)
        ((Fin m → ℕ) × (Fin m → ℕ) × (Fin r → ℕ) × (Fin n → ℕ)) :=
      fun idx ↦ elemSupSeminorm m n r F idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
    refine ⟨idxSet, C, fun f ↦ ?_⟩
    have h1 : ∀ g : ElemSchwartz m n r F, modelSupSeminorm p.1 p.2 g ≤ ∑ q ∈ S', ‖c' q‖ *
        modelSupSeminorm (basisDiffOp (modelDualLieBasis m n r F) (Sum.elim q.1 q.2)) p.2 g := by
      rw [hD']
      clear hD'
      induction S' using Finset.induction_on with
      | empty =>
        intro g
        have h0 : modelSupSeminorm 0 p.2 g = 0 := by
          simp only [modelSupSeminorm_apply]
          have hz : ∀ pt : ModelGroup m n r F, ‖elemInvariantOp 0 p.2 g pt‖ = 0 := fun pt ↦ by
            simp [elemInvariantOp_apply, dualSymbol_zero]
          simp only [hz, ciSup_const]
        simp [h0]
      | insert q s hq ih =>
        intro g
        rw [Finset.sum_insert hq, Finset.sum_insert hq]
        have htri := modelSupSeminorm_subadditive_left
          (c' q • basisDiffOp (modelDualLieBasis m n r F) (Sum.elim q.1 q.2))
          (∑ x ∈ s, c' x • basisDiffOp (modelDualLieBasis m n r F) (Sum.elim x.1 x.2)) p.2 g
        have hsm := modelSupSeminorm_smul_left (c' q)
          (basisDiffOp (modelDualLieBasis m n r F) (Sum.elim q.1 q.2)) p.2 g
        simp only [add_apply] at htri
        simp only [smul_apply, NNReal.smul_def, smul_eq_mul, coe_nnNorm] at hsm
        exact htri.trans (add_le_add hsm (ih g))
    have h2 (q : (Fin m → ℕ) × (Fin r → ℕ)) :
        ∀ g : ElemSchwartz m n r F,
        modelSupSeminorm (basisDiffOp (modelDualLieBasis m n r F) (Sum.elim q.1 q.2)) p.2 g ≤
          ∑ p₀ ∈ S, ‖c p₀‖ *
            modelSupSeminorm (basisDiffOp (modelDualLieBasis m n r F) (Sum.elim q.1 q.2))
              (basisDiffOp (modelLieBasis m n r F) (Sum.elim p₀.1 p₀.2)) g := by
      rw [hD]
      clear hD
      induction S using Finset.induction_on with
      | empty =>
        intro g
        have h0 : modelSupSeminorm
            (basisDiffOp (modelDualLieBasis m n r F) (Sum.elim q.1 q.2)) 0 g = 0 := by
          simp only [modelSupSeminorm_apply]
          have hz : ∀ pt : ModelGroup m n r F,
              ‖elemInvariantOp (basisDiffOp (modelDualLieBasis m n r F) (Sum.elim q.1 q.2))
                0 g pt‖ = 0 := fun pt ↦ by
            simp only [elemInvariantOp_apply, ZeroMemClass.coe_zero, LinearMap.zero_apply,
              Pi.zero_apply, mul_zero, norm_zero]
          simp only [hz, ciSup_const]
        simp [h0]
      | insert p₀ s hp₀ ih =>
        intro g
        rw [Finset.sum_insert hp₀, Finset.sum_insert hp₀]
        have htri := modelSupSeminorm_subadditive_right
          (basisDiffOp (modelDualLieBasis m n r F) (Sum.elim q.1 q.2))
          (c p₀ • basisDiffOp (modelLieBasis m n r F) (Sum.elim p₀.1 p₀.2))
          (∑ x ∈ s, c x • basisDiffOp (modelLieBasis m n r F) (Sum.elim x.1 x.2)) g
        have hsm := modelSupSeminorm_smul_right (c p₀)
          (basisDiffOp (modelDualLieBasis m n r F) (Sum.elim q.1 q.2))
          (basisDiffOp (modelLieBasis m n r F) (Sum.elim p₀.1 p₀.2)) g
        simp only [add_apply] at htri
        simp only [smul_apply, NNReal.smul_def, smul_eq_mul, coe_nnNorm] at hsm
        exact htri.trans (add_le_add hsm (ih g))
    have h3 (q : (Fin m → ℕ) × (Fin r → ℕ)) (p₀ : (Fin m → ℕ) × (Fin n → ℕ)) :
        modelSupSeminorm (basisDiffOp (modelDualLieBasis m n r F) (Sum.elim q.1 q.2))
            (basisDiffOp (modelLieBasis m n r F) (Sum.elim p₀.1 p₀.2)) f =
          ‖modelDualCoeff q.1 q.2‖ * supFam (q.1, p₀.1, q.2, p₀.2) f := by
      simp only [modelSupSeminorm_apply, supFam, elemInvariantOp_basisDiffOp, ElemSchwartz.coe_smul,
        elemMonomialOp_apply, smul_eq_mul, elemSupSeminorm_apply]
      have heq : (fun pt : ModelGroup m n r F ↦
          ‖modelDualCoeff q.1 q.2 * (realMonomial q.1 pt.1 * intMonomial q.2 pt.2.2.1 *
            elemPartialDeriv p₀.1 p₀.2 f pt)‖) =
          fun pt ↦ ‖modelDualCoeff q.1 q.2‖ *
            (realMonomialNorm q.1 pt.1 * intMonomialNorm q.2 pt.2.2.1 *
              ‖elemPartialDeriv p₀.1 p₀.2 f pt‖) := by
        funext pt; simp [mul_assoc]
      rw [heq, Real.mul_iSup_of_nonneg (norm_nonneg _)]
    calc modelSupSeminorm p.1 p.2 f
        ≤ ∑ q ∈ S', ‖c' q‖ * modelSupSeminorm
            (basisDiffOp (modelDualLieBasis m n r F) (Sum.elim q.1 q.2)) p.2 f := h1 f
      _ ≤ ∑ q ∈ S', ‖c' q‖ * ∑ p₀ ∈ S, ‖c p₀‖ *
            modelSupSeminorm (basisDiffOp (modelDualLieBasis m n r F) (Sum.elim q.1 q.2))
              (basisDiffOp (modelLieBasis m n r F) (Sum.elim p₀.1 p₀.2)) f := by
          gcongr with q _; exact h2 q f
      _ = ∑ q ∈ S', ∑ p₀ ∈ S,
            (‖c' q‖ * ‖c p₀‖ * ‖modelDualCoeff q.1 q.2‖) *
              supFam (q.1, p₀.1, q.2, p₀.2) f := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₀ _ ↦ ?_
          rw [h3 q p₀]; ring
      _ ≤ ∑ q ∈ S', ∑ p₀ ∈ S,
            (‖c' q‖ * ‖c p₀‖ * ‖modelDualCoeff q.1 q.2‖) * (idxSet.sup supFam f) := by
          gcongr with q hq p₀ hp₀
          have hmem : (q.1, p₀.1, q.2, p₀.2) ∈ idxSet :=
            Finset.mem_image.mpr ⟨(q, p₀), Finset.mem_product.mpr ⟨hq, hp₀⟩, rfl⟩
          exact (Finset.le_sup hmem : supFam (q.1, p₀.1, q.2, p₀.2) ≤ idxSet.sup supFam) f
      _ = (C • idxSet.sup supFam) f := by
          simp only [smul_apply, NNReal.smul_def, smul_eq_mul, C, NNReal.coe_sum, NNReal.coe_mul,
            coe_nnNorm]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_mul]
  · let γ := idx.1
    let β := idx.2.1
    let δ := idx.2.2.1
    let μ := idx.2.2.2
    let D' := basisDiffOp (modelDualLieBasis m n r F) (Sum.elim γ δ)
    let D := basisDiffOp (modelLieBasis m n r F) (Sum.elim β μ)
    have hcoeff : 0 < ‖modelDualCoeff γ δ‖ := norm_pos_iff.mpr (modelDualCoeff_ne_zero γ δ)
    refine ⟨{(D', D)}, ‖(modelDualCoeff γ δ)⁻¹‖₊, fun f ↦ ?_⟩
    simp only [Seminorm.comp_apply, LinearMap.id_apply, Finset.sup_singleton, smul_apply,
      NNReal.smul_def, smul_eq_mul, coe_nnNorm, norm_inv]
    refine elemSupSeminorm_le_bound m n r F γ β δ μ f
      (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (apply_nonneg _ _)) fun pt ↦ ?_
    have hpt := le_modelSupSeminorm D' D f pt
    rw [elemInvariantOp_basisDiffOp, ElemSchwartz.coe_smul, elemMonomialOp_apply, smul_eq_mul,
      norm_mul, norm_mul, norm_mul, norm_realMonomial, norm_intMonomial] at hpt
    calc realMonomialNorm γ pt.1 * intMonomialNorm δ pt.2.2.1 * ‖elemPartialDeriv β μ f pt‖
        = ‖modelDualCoeff γ δ‖⁻¹ *
            (‖modelDualCoeff γ δ‖ *
              (realMonomialNorm γ pt.1 * intMonomialNorm δ pt.2.2.1 *
                ‖elemPartialDeriv β μ f pt‖)) := by
          field_simp [hcoeff.ne']
      _ ≤ ‖modelDualCoeff γ δ‖⁻¹ * modelSupSeminorm D' D f := by
          gcongr

/-- For arbitrary finite `ℝ`-bases `b` of `L(ModelGroup m n r F)` and `b'` of
`L((ModelGroup m n r F)̂)`, the basis monomial supremum seminorms generate the canonical locally
convex topology on `ElemSchwartz m n r F`. -/
theorem withSeminorms_basis_modelSupSeminorm (m n r : ℕ) (F : Type*)
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (b : Module.Basis ι ℝ (ElemLieAlgebra (ModelGroup m n r F)))
    (b' : Module.Basis ι' ℝ (ElemLieAlgebra (DualAddGroup (ModelGroup m n r F)))) :
    WithSeminorms (fun βα : (ι' → ℕ) × (ι → ℕ) ↦
      modelSupSeminorm (basisDiffOp b' βα.1) (basisDiffOp b βα.2)) :=
  withSeminorms_of_subadditive_basis modelSupSeminorm
    modelSupSeminorm_subadditive_left modelSupSeminorm_smul_left
    modelSupSeminorm_subadditive_right modelSupSeminorm_smul_right
    b b' (withSeminorms_modelSupSeminorm m n r F)

private lemma modelHaarLpSeminorm_subadditive_left {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    [MeasurableSpace F] [BorelSpace F]
    (ν : Measure (ModelGroup m n r F)) [Measure.IsAddHaarMeasure ν]
    {q : ℝ} (hq : 1 ≤ q)
    (D₁' D₂' : InvariantDiffOp (DualAddGroup (ModelGroup m n r F)))
    (D : InvariantDiffOp (ModelGroup m n r F)) :
    modelHaarLpSeminorm ν hq (D₁' + D₂') D ≤
      modelHaarLpSeminorm ν hq D₁' D + modelHaarLpSeminorm ν hq D₂' D := by
  intro f
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have hadd : (elemInvariantOp (D₁' + D₂') D f : ModelGroup m n r F → ℂ) =
      (elemInvariantOp D₁' D f : ModelGroup m n r F → ℂ) +
        (elemInvariantOp D₂' D f : ModelGroup m n r F → ℂ) := funext fun p ↦ by
    simp [elemInvariantOp_apply, dualSymbol_add, add_mul]
  simp only [add_apply, modelHaarLpSeminorm_apply]
  rw [hadd]
  have h1 := (memLp_elemInvariantOp ν hq D₁' D f).eLpNorm_ne_top
  have h2 := (memLp_elemInvariantOp ν hq D₂' D f).eLpNorm_ne_top
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
    (eLpNorm_add_le hq1)).trans_eq (ENNReal.toReal_add h1 h2)

private lemma modelHaarLpSeminorm_smul_left {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    [MeasurableSpace F] [BorelSpace F]
    (ν : Measure (ModelGroup m n r F)) [Measure.IsAddHaarMeasure ν]
    {q : ℝ} (hq : 1 ≤ q) (c : ℂ)
    (D' : InvariantDiffOp (DualAddGroup (ModelGroup m n r F)))
    (D : InvariantDiffOp (ModelGroup m n r F)) :
    modelHaarLpSeminorm ν hq (c • D') D ≤ ‖c‖₊ • modelHaarLpSeminorm ν hq D' D := by
  intro f
  have hsmul : (elemInvariantOp (c • D') D f : ModelGroup m n r F → ℂ) =
      c • (elemInvariantOp D' D f : ModelGroup m n r F → ℂ) := funext fun p ↦ by
    simp [elemInvariantOp_apply, dualSymbol_smul, mul_assoc]
  simp only [smul_apply, NNReal.smul_def, smul_eq_mul, coe_nnNorm,
    modelHaarLpSeminorm_apply]
  rw [hsmul, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm]

private lemma modelHaarLpSeminorm_subadditive_right {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    [MeasurableSpace F] [BorelSpace F]
    (ν : Measure (ModelGroup m n r F)) [Measure.IsAddHaarMeasure ν]
    {q : ℝ} (hq : 1 ≤ q)
    (D' : InvariantDiffOp (DualAddGroup (ModelGroup m n r F)))
    (D₁ D₂ : InvariantDiffOp (ModelGroup m n r F)) :
    modelHaarLpSeminorm ν hq D' (D₁ + D₂) ≤
      modelHaarLpSeminorm ν hq D' D₁ + modelHaarLpSeminorm ν hq D' D₂ := by
  intro f
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have hadd : (elemInvariantOp D' (D₁ + D₂) f : ModelGroup m n r F → ℂ) =
      (elemInvariantOp D' D₁ f : ModelGroup m n r F → ℂ) +
        (elemInvariantOp D' D₂ f : ModelGroup m n r F → ℂ) :=
    funext fun p ↦ by simp [elemInvariantOp_apply, mul_add]
  simp only [add_apply, modelHaarLpSeminorm_apply]
  rw [hadd]
  have h1 := (memLp_elemInvariantOp ν hq D' D₁ f).eLpNorm_ne_top
  have h2 := (memLp_elemInvariantOp ν hq D' D₂ f).eLpNorm_ne_top
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
    (eLpNorm_add_le hq1)).trans_eq (ENNReal.toReal_add h1 h2)

private lemma modelHaarLpSeminorm_smul_right {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    [MeasurableSpace F] [BorelSpace F]
    (ν : Measure (ModelGroup m n r F)) [Measure.IsAddHaarMeasure ν]
    {q : ℝ} (hq : 1 ≤ q) (c : ℂ)
    (D' : InvariantDiffOp (DualAddGroup (ModelGroup m n r F)))
    (D : InvariantDiffOp (ModelGroup m n r F)) :
    modelHaarLpSeminorm ν hq D' (c • D) ≤ ‖c‖₊ • modelHaarLpSeminorm ν hq D' D := by
  intro f
  have hsmul : (elemInvariantOp D' (c • D) f : ModelGroup m n r F → ℂ) =
      c • (elemInvariantOp D' D f : ModelGroup m n r F → ℂ) := funext fun p ↦ by
    simp only [elemInvariantOp_apply, SetLike.val_smul, LinearMap.smul_apply,
      Pi.smul_apply, smul_eq_mul, mul_left_comm]
  simp only [smul_apply, NNReal.smul_def, smul_eq_mul, coe_nnNorm,
    modelHaarLpSeminorm_apply]
  rw [hsmul, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm]

/-- For every additive Haar measure `ν` and every `1 ≤ q`, the invariant-operator `L^q` seminorm
family `modelHaarLpSeminorm ν hq D' D` for varying `D' ∈ Diff(Ĝ)` and `D ∈ Diff(G)` generates the
canonical locally convex topology on `ElemSchwartz m n r F`. -/
theorem withSeminorms_modelHaarLpSeminorm (m n r : ℕ) (F : Type*)
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    [MeasurableSpace F] [BorelSpace F]
    (ν : Measure (ModelGroup m n r F)) [Measure.IsAddHaarMeasure ν]
    {q : ℝ} (hq : 1 ≤ q) :
    WithSeminorms
      (fun p : InvariantDiffOp (DualAddGroup (ModelGroup m n r F)) ×
          InvariantDiffOp (ModelGroup m n r F) ↦ modelHaarLpSeminorm ν hq p.1 p.2) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have _ : MeasurableSingletonClass F := inferInstance
  refine (withSeminorms_elemHaarLpSeminorm m n r F ν hq).congr (fun p ↦ ?_) (fun idx ↦ ?_)
  · obtain ⟨S', c', hD'⟩ := exists_finset_sum_basisDiffOp_sum (modelDualLieBasis m n r F) p.1
    obtain ⟨S, c, hD⟩ := exists_finset_sum_basisDiffOp_sum (modelLieBasis m n r F) p.2
    let idxSet : Finset ((Fin m → ℕ) × (Fin m → ℕ) × (Fin r → ℕ) × (Fin n → ℕ)) :=
      (S' ×ˢ S).image fun qp ↦ (qp.1.1, qp.2.1, qp.1.2, qp.2.2)
    let C : ℝ≥0 := ∑ q₀ ∈ S', ∑ p₀ ∈ S, ‖c' q₀‖₊ * ‖c p₀‖₊ * ‖modelDualCoeff q₀.1 q₀.2‖₊
    let lpFam : SeminormFamily ℂ (ElemSchwartz m n r F)
        ((Fin m → ℕ) × (Fin m → ℕ) × (Fin r → ℕ) × (Fin n → ℕ)) :=
      fun idx ↦ elemHaarLpSeminorm m n r F ν hq idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
    refine ⟨idxSet, C, fun f ↦ ?_⟩
    have h1 : ∀ g : ElemSchwartz m n r F, modelHaarLpSeminorm ν hq p.1 p.2 g ≤ ∑ q₀ ∈ S',
        ‖c' q₀‖ * modelHaarLpSeminorm ν hq
          (basisDiffOp (modelDualLieBasis m n r F) (Sum.elim q₀.1 q₀.2)) p.2 g := by
      rw [hD']
      clear hD'
      induction S' using Finset.induction_on with
      | empty =>
        intro g
        have h0 : modelHaarLpSeminorm ν hq 0 p.2 g = 0 := by
          have hz : (elemInvariantOp 0 p.2 g : ModelGroup m n r F → ℂ) = 0 := funext fun pt ↦ by
            simp [elemInvariantOp_apply, dualSymbol_zero]
          simp [modelHaarLpSeminorm_apply, hz]
        simp [h0]
      | insert q₀ s hq₀ ih =>
        intro g
        rw [Finset.sum_insert hq₀, Finset.sum_insert hq₀]
        have htri := modelHaarLpSeminorm_subadditive_left ν hq
          (c' q₀ • basisDiffOp (modelDualLieBasis m n r F) (Sum.elim q₀.1 q₀.2))
          (∑ x ∈ s, c' x • basisDiffOp (modelDualLieBasis m n r F) (Sum.elim x.1 x.2)) p.2 g
        have hsm := modelHaarLpSeminorm_smul_left ν hq (c' q₀)
          (basisDiffOp (modelDualLieBasis m n r F) (Sum.elim q₀.1 q₀.2)) p.2 g
        simp only [add_apply] at htri
        simp only [smul_apply, NNReal.smul_def, smul_eq_mul, coe_nnNorm] at hsm
        exact htri.trans (add_le_add hsm (ih g))
    have h2 (q₀ : (Fin m → ℕ) × (Fin r → ℕ)) :
        ∀ g : ElemSchwartz m n r F,
        modelHaarLpSeminorm ν hq
            (basisDiffOp (modelDualLieBasis m n r F) (Sum.elim q₀.1 q₀.2)) p.2 g ≤
          ∑ p₀ ∈ S, ‖c p₀‖ *
            modelHaarLpSeminorm ν hq
              (basisDiffOp (modelDualLieBasis m n r F) (Sum.elim q₀.1 q₀.2))
              (basisDiffOp (modelLieBasis m n r F) (Sum.elim p₀.1 p₀.2)) g := by
      rw [hD]
      clear hD
      induction S using Finset.induction_on with
      | empty =>
        intro g
        have h0 : modelHaarLpSeminorm ν hq
            (basisDiffOp (modelDualLieBasis m n r F) (Sum.elim q₀.1 q₀.2)) 0 g = 0 := by
          have hz : (elemInvariantOp
              (basisDiffOp (modelDualLieBasis m n r F) (Sum.elim q₀.1 q₀.2)) 0 g :
              ModelGroup m n r F → ℂ) = 0 := funext fun pt ↦ by
            simp only [elemInvariantOp_apply, ZeroMemClass.coe_zero, LinearMap.zero_apply,
              Pi.zero_apply, mul_zero]
          simp [modelHaarLpSeminorm_apply, hz]
        simp [h0]
      | insert p₀ s hp₀ ih =>
        intro g
        rw [Finset.sum_insert hp₀, Finset.sum_insert hp₀]
        have htri := modelHaarLpSeminorm_subadditive_right ν hq
          (basisDiffOp (modelDualLieBasis m n r F) (Sum.elim q₀.1 q₀.2))
          (c p₀ • basisDiffOp (modelLieBasis m n r F) (Sum.elim p₀.1 p₀.2))
          (∑ x ∈ s, c x • basisDiffOp (modelLieBasis m n r F) (Sum.elim x.1 x.2)) g
        have hsm := modelHaarLpSeminorm_smul_right ν hq (c p₀)
          (basisDiffOp (modelDualLieBasis m n r F) (Sum.elim q₀.1 q₀.2))
          (basisDiffOp (modelLieBasis m n r F) (Sum.elim p₀.1 p₀.2)) g
        simp only [add_apply] at htri
        simp only [smul_apply, NNReal.smul_def, smul_eq_mul, coe_nnNorm] at hsm
        exact htri.trans (add_le_add hsm (ih g))
    have h3 (q₀ : (Fin m → ℕ) × (Fin r → ℕ)) (p₀ : (Fin m → ℕ) × (Fin n → ℕ)) :
        modelHaarLpSeminorm ν hq
            (basisDiffOp (modelDualLieBasis m n r F) (Sum.elim q₀.1 q₀.2))
            (basisDiffOp (modelLieBasis m n r F) (Sum.elim p₀.1 p₀.2)) f =
          ‖modelDualCoeff q₀.1 q₀.2‖ * lpFam (q₀.1, p₀.1, q₀.2, p₀.2) f := by
      simp only [modelHaarLpSeminorm_apply, lpFam, elemHaarLpSeminorm_apply,
        elemInvariantOp_basisDiffOp]
      have hcoe : (⇑(modelDualCoeff q₀.1 q₀.2 • elemMonomialOp q₀.1 q₀.2 p₀.1 p₀.2 f) :
          ModelGroup m n r F → ℂ) =
          modelDualCoeff q₀.1 q₀.2 • (elemMonomialOp q₀.1 q₀.2 p₀.1 p₀.2 f :
            ModelGroup m n r F → ℂ) := funext fun _ ↦ rfl
      rw [hcoe, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm]
    calc modelHaarLpSeminorm ν hq p.1 p.2 f
        ≤ ∑ q₀ ∈ S', ‖c' q₀‖ *
            modelHaarLpSeminorm ν hq
              (basisDiffOp (modelDualLieBasis m n r F) (Sum.elim q₀.1 q₀.2)) p.2 f := h1 f
      _ ≤ ∑ q₀ ∈ S', ‖c' q₀‖ * ∑ p₀ ∈ S, ‖c p₀‖ *
            modelHaarLpSeminorm ν hq
              (basisDiffOp (modelDualLieBasis m n r F) (Sum.elim q₀.1 q₀.2))
              (basisDiffOp (modelLieBasis m n r F) (Sum.elim p₀.1 p₀.2)) f := by
          gcongr with q₀ _; exact h2 q₀ f
      _ = ∑ q₀ ∈ S', ∑ p₀ ∈ S,
            (‖c' q₀‖ * ‖c p₀‖ * ‖modelDualCoeff q₀.1 q₀.2‖) *
              lpFam (q₀.1, p₀.1, q₀.2, p₀.2) f := by
          refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₀ _ ↦ ?_
          rw [h3 q₀ p₀]; ring
      _ ≤ ∑ q₀ ∈ S', ∑ p₀ ∈ S,
            (‖c' q₀‖ * ‖c p₀‖ * ‖modelDualCoeff q₀.1 q₀.2‖) * (idxSet.sup lpFam f) := by
          gcongr with q₀ hq₀ p₀ hp₀
          have hmem : (q₀.1, p₀.1, q₀.2, p₀.2) ∈ idxSet :=
            Finset.mem_image.mpr ⟨(q₀, p₀), Finset.mem_product.mpr ⟨hq₀, hp₀⟩, rfl⟩
          exact (Finset.le_sup hmem : lpFam (q₀.1, p₀.1, q₀.2, p₀.2) ≤ idxSet.sup lpFam) f
      _ = (C • idxSet.sup lpFam) f := by
          simp only [smul_apply, NNReal.smul_def, smul_eq_mul, C, NNReal.coe_sum, NNReal.coe_mul,
            coe_nnNorm]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
          rw [Finset.sum_mul]
  · let γ := idx.1
    let β := idx.2.1
    let δ := idx.2.2.1
    let μ := idx.2.2.2
    let D' := basisDiffOp (modelDualLieBasis m n r F) (Sum.elim γ δ)
    let D := basisDiffOp (modelLieBasis m n r F) (Sum.elim β μ)
    have hcoeff : 0 < ‖modelDualCoeff γ δ‖ := norm_pos_iff.mpr (modelDualCoeff_ne_zero γ δ)
    refine ⟨{(D', D)}, ‖(modelDualCoeff γ δ)⁻¹‖₊, fun f ↦ ?_⟩
    simp only [Seminorm.comp_apply, LinearMap.id_apply, Finset.sup_singleton, smul_apply,
      NNReal.smul_def, smul_eq_mul, coe_nnNorm, norm_inv, modelHaarLpSeminorm_apply,
      elemHaarLpSeminorm_apply]
    have hev : elemInvariantOp D' D f =
        modelDualCoeff γ δ • elemMonomialOp γ δ β μ f :=
      elemInvariantOp_basisDiffOp γ δ β μ f
    have hcoe : (⇑(elemInvariantOp D' D f) : ModelGroup m n r F → ℂ) =
        modelDualCoeff γ δ • (elemMonomialOp γ δ β μ f : ModelGroup m n r F → ℂ) := by
      rw [hev]; rfl
    rw [hcoe, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm]
    rw [← mul_assoc, inv_mul_cancel₀ hcoeff.ne', one_mul]

/-- For any additive Haar measure `ν`, any `1 ≤ q`, and arbitrary finite `ℝ`-bases `b` of
`L(ModelGroup m n r F)` and `b'` of `L((ModelGroup m n r F)̂)`, the basis monomial `L^q(ν)`
seminorms generate the canonical locally convex topology on `ElemSchwartz m n r F`. -/
theorem withSeminorms_basis_modelHaarLpSeminorm (m n r : ℕ) (F : Type*)
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    [MeasurableSpace F] [BorelSpace F]
    (ν : Measure (ModelGroup m n r F)) [Measure.IsAddHaarMeasure ν]
    {q : ℝ} (hq : 1 ≤ q)
    {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (b : Module.Basis ι ℝ (ElemLieAlgebra (ModelGroup m n r F)))
    (b' : Module.Basis ι' ℝ (ElemLieAlgebra (DualAddGroup (ModelGroup m n r F)))) :
    WithSeminorms (fun βα : (ι' → ℕ) × (ι → ℕ) ↦
      modelHaarLpSeminorm ν hq (basisDiffOp b' βα.1) (basisDiffOp b βα.2)) :=
  withSeminorms_of_subadditive_basis (modelHaarLpSeminorm ν hq)
    (modelHaarLpSeminorm_subadditive_left ν hq) (modelHaarLpSeminorm_smul_left ν hq)
    (modelHaarLpSeminorm_subadditive_right ν hq) (modelHaarLpSeminorm_smul_right ν hq)
    b b' (withSeminorms_modelHaarLpSeminorm m n r F ν hq)

end ModelOperators

end SchwartzBruhat
