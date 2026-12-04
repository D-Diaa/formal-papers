/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Probability.Concentration.SubgaussianQuadraticForm.SubgaussianTail
import Mathlib.Probability.Kernel.Disintegration.Integral

/-!
# Conditional Product Subgaussian Quadratic-Form Tail Inequalities

Product Markov kernels on finite index types `Fin n`, disintegration of finite-horizon i.i.d.
product measures `Measure.pi (fun _ : Fin n ↦ P)` into their base-coordinate marginal product and
conditional product kernel, extraction of almost-everywhere conditional subgaussian MGFs from
bounded-test-function exponential moment assumptions, and sharp dimension-free quadratic-form tail
bounds for random positive-semidefinite matrices $K(X_1, \dots, X_n)$ under standard Lean axioms:

1. **Finite product Markov kernels (`Kernel.piFin`)**: recursive definition on `Fin n`,
   `PaperLib.ProbabilityTheory.isMarkovKernel_piFin`,
   `PaperLib.ProbabilityTheory.Kernel.piFin_apply`, and
   `PaperLib.ProbabilityTheory.piFin_map_arrowProdEquivProdArrow`, identifying
   `(P : Measure (α × β))^{\otimes n}` pushed forward under
   `MeasurableEquiv.arrowProdEquivProdArrow` with
   `(P.fst)^{\otimes n} \otimes_m \kappa^{\otimes n}`.
2. **Conditional subgaussian MGF extraction**:
   `PaperLib.ProbabilityTheory.hasSubgaussianMGF_condKernel_of_testFun`, lifting bounded test
   function exponential moment bounds on $P$ via countable grids on $\mathbb{Z}$ and
   $\mathbb{Q}$ and MGF continuity to almost-everywhere `HasSubgaussianMGF` for `P.condKernel`
   for all $\sigma \in \mathbb{R}$ (including $\sigma = 0$).
3. **Conditional product quadratic-form tail inequality**:
   `PaperLib.ProbabilityTheory.measureReal_pi_dotProduct_mulVec_gt_le_of_testFun` and its
   $\sigma = 0$ boundary specializations
   `PaperLib.ProbabilityTheory.measureReal_pi_dotProduct_mulVec_gt_le_of_testFun_zero` and
   `PaperLib.ProbabilityTheory.measureReal_pi_dotProduct_mulVec_gt_zero_eq_zero_of_testFun`.

## Main definitions

- `PaperLib.ProbabilityTheory.Kernel.piFin`

## Main results

- `PaperLib.ProbabilityTheory.isMarkovKernel_piFin`,
  `PaperLib.ProbabilityTheory.Kernel.piFin_apply`,
  `PaperLib.ProbabilityTheory.piFin_map_arrowProdEquivProdArrow`.
- `PaperLib.ProbabilityTheory.hasSubgaussianMGF_condKernel_of_testFun`.
- `PaperLib.ProbabilityTheory.measureReal_pi_dotProduct_mulVec_gt_le_of_testFun`,
  `PaperLib.ProbabilityTheory.measureReal_pi_dotProduct_mulVec_gt_le_of_testFun_zero`,
  `PaperLib.ProbabilityTheory.measureReal_pi_dotProduct_mulVec_gt_zero_eq_zero_of_testFun`.

## References

- D. Hsu, S. M. Kakade, and T. Zhang (2012), *Random design analysis of ridge regression*,
  Proceedings of the 25th Annual Conference on Learning Theory (COLT 2012), JMLR Workshop and
  Conference Proceedings, vol. 23, pp. 9.1–9.24.
- [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed., Probability
  Theory and Stochastic Modelling 99, Springer, ISBN 978-3-030-61871-1, Chapters 6 and 8.

## Tags

conditional probability, Markov kernel, product measure, disintegration, subgaussian quadratic form
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.L2Operator

namespace PaperLib.ProbabilityTheory

/-! ### 1. Finite product kernels and product-measure disintegration -/

section ProductKernels

private lemma isProbabilityMeasure_eq_of_subsingleton {γ : Type*} [MeasurableSpace γ]
    [Subsingleton γ] (μ ν : Measure γ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    μ = ν := by
  refine Measure.ext fun s _ ↦ ?_
  by_cases hs : s.Nonempty
  · obtain ⟨a, ha⟩ := hs
    have huniv : s = Set.univ := Set.eq_univ_iff_forall.mpr fun b ↦ Subsingleton.elim b a ▸ ha
    simp [huniv]
  · rw [Set.not_nonempty_iff_eq_empty.mp hs]
    simp

private lemma isProbabilityMeasure_map_of {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ]
    (μ : Measure γ) [IsProbabilityMeasure μ] {f : γ → δ} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma isProbabilityMeasure_compProd_of {γ δ : Type*} [MeasurableSpace γ]
    [MeasurableSpace δ] (μ : Measure γ) [IsProbabilityMeasure μ]
    (κ : Kernel γ δ) [IsMarkovKernel κ] :
    IsProbabilityMeasure (μ ⊗ₘ κ) :=
  ⟨by rw [Measure.compProd_apply MeasurableSet.univ]; simp⟩

private lemma measurable_elim0 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    Measurable (fun (_ : Fin 0 → α) (i : Fin 0) ↦ (Fin.elim0 i : β)) :=
  measurable_pi_iff.mpr fun i ↦ Fin.elim0 i

/-- Finite $n$-fold product Markov kernel on `Fin n`, mapping `x : Fin n → α` to the product
measure `Measure.pi (fun i ↦ κ (x i))`. -/
def Kernel.piFin {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (n : ℕ) (κ : Kernel α β) : Kernel (Fin n → α) (Fin n → β) :=
  match n with
  | 0 => Kernel.deterministic (fun _ i ↦ Fin.elim0 i) measurable_elim0
  | n + 1 =>
    let eA := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
    let eB := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ β) 0
    ((κ ∥ₖ Kernel.piFin n κ).comap eA eA.measurable).map eB.symm

private lemma isMarkovKernel_piFin_zero {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) : IsMarkovKernel (Kernel.piFin 0 κ) := by
  refine ⟨fun x ↦ ?_⟩
  have h : Kernel.piFin 0 κ x = Measure.dirac (fun i ↦ Fin.elim0 i) := by
    dsimp only [Kernel.piFin]
    exact Kernel.deterministic_apply measurable_elim0 x
  rw [h]
  infer_instance

private lemma isMarkovKernel_piFin_succ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (n : ℕ) (κ : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel (Kernel.piFin n κ)] :
    IsMarkovKernel (Kernel.piFin (n + 1) κ) := by
  let eA := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
  let eB := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ β) 0
  have hpar : IsMarkovKernel (κ ∥ₖ Kernel.piFin n κ) := ⟨fun p ↦ by
    rw [Kernel.parallelComp_apply]
    infer_instance⟩
  refine ⟨fun x ↦ ?_⟩
  have h : Kernel.piFin (n + 1) κ x =
      Measure.map eB.symm ((κ ∥ₖ Kernel.piFin n κ) (eA x)) := by
    dsimp only [Kernel.piFin]
    rw [Kernel.map_apply _ eB.symm.measurable, Kernel.comap_apply]
  rw [h]
  exact isProbabilityMeasure_map_of _ eB.symm.measurable

/-- `Kernel.piFin n κ` is a Markov kernel whenever `κ` is a Markov kernel. -/
instance isMarkovKernel_piFin {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (n : ℕ) (κ : Kernel α β) [IsMarkovKernel κ] : IsMarkovKernel (Kernel.piFin n κ) := by
  induction n with
  | zero => exact isMarkovKernel_piFin_zero κ
  | succ n _ih => exact isMarkovKernel_piFin_succ n κ

/-- Evaluation of the finite product kernel `Kernel.piFin n κ` at `x : Fin n → α` equals
the product measure `Measure.pi (fun i ↦ κ (x i))`. -/
@[simp]
theorem Kernel.piFin_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (n : ℕ) (κ : Kernel α β) [IsMarkovKernel κ] (x : Fin n → α) :
    Kernel.piFin n κ x = Measure.pi (fun i : Fin n ↦ κ (x i)) := by
  induction n with
  | zero =>
    change (Kernel.deterministic (fun _ i ↦ Fin.elim0 i) measurable_elim0) x =
      Measure.pi (fun i : Fin 0 ↦ κ (x i))
    exact isProbabilityMeasure_eq_of_subsingleton _ _
  | succ n ih =>
    let eA := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
    let eB := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ β) 0
    have : IsMarkovKernel (κ ∥ₖ Kernel.piFin n κ) := ⟨fun p ↦ by
      rw [Kernel.parallelComp_apply]
      infer_instance⟩
    have hstep : Kernel.piFin (n + 1) κ x =
        Measure.map eB.symm ((κ (eA x).1).prod (Kernel.piFin n κ (eA x).2)) := by
      dsimp only [Kernel.piFin]
      rw [Kernel.map_apply _ eB.symm.measurable, Kernel.comap_apply, Kernel.parallelComp_apply]
    have hfst : (eA x).1 = x 0 := rfl
    have hsnd : Kernel.piFin n κ (eA x).2 =
        Measure.pi (fun j : Fin n ↦ κ (x ((0 : Fin (n + 1)).succAbove j))) := by
      rw [ih]
      rfl
    rw [hstep, hfst, hsnd]
    exact (measurePreserving_piFinSuccAbove (fun i ↦ κ (x i)) 0).symm.map_eq

private lemma ext_prod_prod {A₁ A₂ B₁ B₂ : Type*}
    [MeasurableSpace A₁] [MeasurableSpace A₂] [MeasurableSpace B₁] [MeasurableSpace B₂]
    {μ ν : Measure ((A₁ × A₂) × (B₁ × B₂))} [IsFiniteMeasure μ]
    (h : ∀ {s₁ : Set A₁} {s₂ : Set A₂} {t₁ : Set B₁} {t₂ : Set B₂},
      MeasurableSet s₁ → MeasurableSet s₂ → MeasurableSet t₁ → MeasurableSet t₂ →
      μ ((s₁ ×ˢ s₂) ×ˢ (t₁ ×ˢ t₂)) = ν ((s₁ ×ˢ s₂) ×ˢ (t₁ ×ˢ t₂))) :
    μ = ν := by
  have hT_rect : ∀ {s : Set (A₁ × A₂)} {t₁ : Set B₁} {t₂ : Set B₂},
      MeasurableSet s → MeasurableSet t₁ → MeasurableSet t₂ →
      μ (s ×ˢ (t₁ ×ˢ t₂)) = ν (s ×ˢ (t₁ ×ˢ t₂)) := by
    intro s t₁ t₂ hs ht₁ ht₂
    let T : Set (B₁ × B₂) := t₁ ×ˢ t₂
    have heval : ∀ (ρ : Measure ((A₁ × A₂) × (B₁ × B₂))) {u : Set (A₁ × A₂)},
        MeasurableSet u → (ρ.restrict (univ ×ˢ T)).fst u = ρ (u ×ˢ T) := fun ρ {u} hu ↦ by
      rw [Measure.fst_apply hu, Measure.restrict_apply (measurable_fst hu)]
      congr 1
      ext ⟨a, b⟩
      simp [Set.mem_preimage, Set.mem_prod]
    have hfst : (μ.restrict (univ ×ˢ T)).fst = (ν.restrict (univ ×ˢ T)).fst := by
      refine Measure.ext_prod fun {s₁} {s₂} hs₁ hs₂ ↦ ?_
      rw [heval μ (hs₁.prod hs₂), heval ν (hs₁.prod hs₂)]
      exact h hs₁ hs₂ ht₁ ht₂
    calc μ (s ×ˢ T)
        = (μ.restrict (univ ×ˢ T)).fst s := (heval μ hs).symm
      _ = (ν.restrict (univ ×ˢ T)).fst s := congrFun (congrArg DFunLike.coe hfst) s
      _ = ν (s ×ˢ T) := heval ν hs
  refine Measure.ext_prod fun {s} {t} hs ht ↦ ?_
  have heval : ∀ (ρ : Measure ((A₁ × A₂) × (B₁ × B₂))) {v : Set (B₁ × B₂)},
      MeasurableSet v → (ρ.restrict (s ×ˢ univ)).snd v = ρ (s ×ˢ v) := fun ρ {v} hv ↦ by
    rw [Measure.snd_apply hv, Measure.restrict_apply (measurable_snd hv)]
    congr 1
    ext ⟨a, b⟩
    simp [Set.mem_preimage, Set.mem_prod, and_comm]
  have hsnd : (μ.restrict (s ×ˢ univ)).snd = (ν.restrict (s ×ˢ univ)).snd := by
    refine Measure.ext_prod fun {t₁} {t₂} ht₁ ht₂ ↦ ?_
    rw [heval μ (ht₁.prod ht₂), heval ν (ht₁.prod ht₂)]
    exact hT_rect hs ht₁ ht₂
  calc μ (s ×ˢ t)
      = (μ.restrict (s ×ˢ univ)).snd t := (heval μ ht).symm
    _ = (ν.restrict (s ×ˢ univ)).snd t := congrFun (congrArg DFunLike.coe hsnd) t
    _ = ν (s ×ˢ t) := heval ν ht

/-- Disintegration of the finite-horizon product measure `Measure.pi (fun _ : Fin n ↦ P)` pushed
forward along `MeasurableEquiv.arrowProdEquivProdArrow`: it equals the composition product of the
first-coordinate product measure with `Kernel.piFin n P.condKernel`. -/
theorem piFin_map_arrowProdEquivProdArrow {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {P : Measure (α × β)} [IsProbabilityMeasure P] (n : ℕ) :
    (Measure.pi (fun _ : Fin n ↦ P)).map
        (MeasurableEquiv.arrowProdEquivProdArrow α β (Fin n)) =
      (Measure.pi (fun _ : Fin n ↦ P.fst)) ⊗ₘ Kernel.piFin n P.condKernel := by
  induction n with
  | zero =>
    have hprobL := isProbabilityMeasure_map_of (Measure.pi fun _ : Fin 0 ↦ P)
      (MeasurableEquiv.arrowProdEquivProdArrow α β (Fin 0)).measurable
    have hprobR := isProbabilityMeasure_compProd_of (Measure.pi fun _ : Fin 0 ↦ P.fst)
      (Kernel.piFin 0 P.condKernel)
    exact isProbabilityMeasure_eq_of_subsingleton _ _
  | succ n ih =>
    let eA := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
    let eB := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ β) 0
    let eP := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α × β) 0
    let eArr := MeasurableEquiv.arrowProdEquivProdArrow α β (Fin n)
    let eArrSucc := MeasurableEquiv.arrowProdEquivProdArrow α β (Fin (n + 1))
    let eProd : (α × (Fin n → α)) × (β × (Fin n → β)) ≃ᵐ
        (α × β) × ((Fin n → α) × (Fin n → β)) :=
      { toFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
        invFun := fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        measurable_toFun :=
          ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
            ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
        measurable_invFun :=
          ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
            ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)) }
    let eSwapProd : ((Fin (n + 1) → α) × (Fin (n + 1) → β)) ≃ᵐ
        (α × β) × ((Fin n → α) × (Fin n → β)) :=
      (eA.prodCongr eB).trans eProd
    let μL := ((Measure.pi (fun _ : Fin (n + 1) ↦ P)).map eArrSucc).map eSwapProd
    let μR := ((Measure.pi (fun _ : Fin (n + 1) ↦ P.fst)) ⊗ₘ
      Kernel.piFin (n + 1) P.condKernel).map eSwapProd
    have hμL_eq : μL = P.prod ((Measure.pi fun _ : Fin n ↦ P).map eArr) := by
      have hcomp : (⇑eSwapProd ∘ ⇑eArrSucc) = Prod.map id (⇑eArr) ∘ ⇑eP := rfl
      dsimp only [μL]
      rw [Measure.map_map eSwapProd.measurable eArrSucc.measurable, hcomp,
        ← Measure.map_map (measurable_id.prodMap eArr.measurable) eP.measurable,
        (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P) 0).map_eq,
        ← Measure.map_prod_map _ _ measurable_id eArr.measurable, Measure.map_id]
    have hμLR : μL = μR := by
      have : _ := isProbabilityMeasure_map_of (Measure.pi fun _ : Fin (n + 1) ↦ P)
        eArrSucc.measurable
      have : _ := isProbabilityMeasure_map_of
        ((Measure.pi fun _ : Fin (n + 1) ↦ P).map eArrSucc) eSwapProd.measurable
      refine ext_prod_prod fun {s₁} {s₂} {t₁} {t₂} hs₁ hs₂ ht₁ ht₂ ↦ ?_
      have hU : MeasurableSet (eA ⁻¹' (s₁ ×ˢ t₁)) := eA.measurable (hs₁.prod ht₁)
      have hV : MeasurableSet (eB ⁻¹' (s₂ ×ˢ t₂)) := eB.measurable (hs₂.prod ht₂)
      have hpre : eSwapProd ⁻¹' ((s₁ ×ˢ s₂) ×ˢ (t₁ ×ˢ t₂)) =
          (eA ⁻¹' (s₁ ×ˢ t₁)) ×ˢ (eB ⁻¹' (s₂ ×ˢ t₂)) := by
        ext ⟨x, y⟩
        simp [eSwapProd, eProd, Set.mem_preimage, Set.mem_prod]
        tauto
      have hL_val : μL ((s₁ ×ˢ s₂) ×ˢ (t₁ ×ˢ t₂)) =
          P (s₁ ×ˢ s₂) * ((Measure.pi fun _ : Fin n ↦ P).map eArr) (t₁ ×ˢ t₂) := by
        rw [hμL_eq, Measure.prod_prod]
      have hR_val : μR ((s₁ ×ˢ s₂) ×ˢ (t₁ ×ˢ t₂)) =
          ((Measure.pi fun _ : Fin (n + 1) ↦ P.fst) ⊗ₘ Kernel.piFin (n + 1) P.condKernel)
            ((eA ⁻¹' (s₁ ×ˢ t₁)) ×ˢ (eB ⁻¹' (s₂ ×ˢ t₂))) := by
        dsimp only [μR]
        rw [Measure.map_apply eSwapProd.measurable ((hs₁.prod hs₂).prod (ht₁.prod ht₂)), hpre]
      rw [hL_val, hR_val, Measure.compProd_apply_prod hU hV]
      have hker_eval : ∀ x : Fin (n + 1) → α,
          Kernel.piFin (n + 1) P.condKernel x (eB ⁻¹' (s₂ ×ˢ t₂)) =
            P.condKernel (x 0) s₂ * Kernel.piFin n P.condKernel (eA x).2 t₂ := fun x ↦ by
        rw [Kernel.piFin_apply]
        have hmp := measurePreserving_piFinSuccAbove (fun i ↦ P.condKernel (x i)) 0
        have hpre_eq : (Measure.pi fun i ↦ P.condKernel (x i)) (eB ⁻¹' (s₂ ×ˢ t₂)) =
            ((P.condKernel (x 0)).prod
              (Measure.pi fun j ↦ P.condKernel (x ((0 : Fin (n + 1)).succAbove j))))
              (s₂ ×ˢ t₂) :=
          hmp.measure_preimage (hs₂.prod ht₂).nullMeasurableSet
        rw [hpre_eq, Measure.prod_prod, Kernel.piFin_apply]
        rfl
      simp_rw [hker_eval]
      have hmpA := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P.fst) 0
      have hlint : ∫⁻ x in eA ⁻¹' (s₁ ×ˢ t₁),
            P.condKernel (x 0) s₂ * Kernel.piFin n P.condKernel (eA x).2 t₂
            ∂(Measure.pi fun _ : Fin (n + 1) ↦ P.fst) =
          ∫⁻ p in s₁ ×ˢ t₁,
            P.condKernel p.1 s₂ * Kernel.piFin n P.condKernel p.2 t₂
            ∂(P.fst.prod (Measure.pi fun _ : Fin n ↦ P.fst)) := by
        rw [← hmpA.setLIntegral_comp_preimage_emb eA.measurableEmbedding _ (s₁ ×ˢ t₁)]
        rfl
      rw [hlint]
      have hprod_ind : ∫⁻ p in s₁ ×ˢ t₁,
            P.condKernel p.1 s₂ * Kernel.piFin n P.condKernel p.2 t₂
            ∂(P.fst.prod (Measure.pi fun _ : Fin n ↦ P.fst)) =
          ∫⁻ p, (s₁.indicator (fun a ↦ P.condKernel a s₂) p.1) *
            (t₁.indicator (fun x' ↦ Kernel.piFin n P.condKernel x' t₂) p.2)
            ∂(P.fst.prod (Measure.pi fun _ : Fin n ↦ P.fst)) := by
        rw [← lintegral_indicator (hs₁.prod ht₁)]
        refine lintegral_congr fun ⟨a, x'⟩ ↦ ?_
        by_cases ha : a ∈ s₁ <;> by_cases hx' : x' ∈ t₁ <;> simp [ha, hx']
      rw [hprod_ind, lintegral_prod_mul]
      · simp_rw [lintegral_indicator hs₁, lintegral_indicator ht₁]
        have h1 : ∫⁻ a in s₁, P.condKernel a s₂ ∂P.fst = P (s₁ ×ˢ s₂) := by
          rw [← Measure.compProd_apply_prod hs₁ hs₂, P.disintegrate P.condKernel]
        have h2 : ∫⁻ x' in t₁, Kernel.piFin n P.condKernel x' t₂
              ∂(Measure.pi fun _ : Fin n ↦ P.fst) =
            ((Measure.pi fun _ : Fin n ↦ P).map eArr) (t₁ ×ˢ t₂) := by
          rw [← Measure.compProd_apply_prod ht₁ ht₂, ← ih]
        rw [h1, h2]
      · exact ((Kernel.measurable_coe _ hs₂).indicator hs₁).aemeasurable
      · exact ((Kernel.measurable_coe _ ht₂).indicator ht₁).aemeasurable
    have hinj : ∀ (μ ν : Measure ((Fin (n + 1) → α) × (Fin (n + 1) → β))),
        μ.map eSwapProd = ν.map eSwapProd → μ = ν := fun μ ν hmap ↦ by
      have h1 := congrArg (Measure.map eSwapProd.symm) hmap
      simpa only [Measure.map_map eSwapProd.symm.measurable eSwapProd.measurable,
        MeasurableEquiv.symm_comp_self, Measure.map_id] using h1
    exact hinj _ _ hμLR

end ProductKernels

/-! ### 2. Conditional subgaussian MGF from bounded test functions -/

section ConditionalSubgaussianMGF

/-- **Conditional Subgaussian MGF Extraction**: if $\eta : \alpha \times \mathbb{R} \to \mathbb{R}$
has finite exponential moments $\mathbb{E}_P[\exp(u \eta)] < \infty$ for all $u \in \mathbb{R}$
and satisfies the test-function inequality
$$\int f(z_1) \exp(u \eta(z))\,dP(z) \le \exp\!\left(\frac{\sigma^2 u^2}{2}\right) \int
f(z_1)\,dP(z)$$
for all $u \in \mathbb{R}$ and all measurable $f : \alpha \to [0, 1]$, then for $P_1$-almost every
$x \in \alpha$, the conditional law $P(\cdot \mid x)$ satisfies
`HasSubgaussianMGF (fun y ↦ η (x, y)) ⟨σ ^ 2, sq_nonneg σ⟩ (P.condKernel x)`.
Valid for all $\sigma \in \mathbb{R}$, including $\sigma = 0$. -/
theorem hasSubgaussianMGF_condKernel_of_testFun {α : Type*} [MeasurableSpace α]
    {P : Measure (α × ℝ)} [IsProbabilityMeasure P] {η : α × ℝ → ℝ} {σ : ℝ}
    (hη_int : ∀ u : ℝ, Integrable (fun z ↦ Real.exp (u * η z)) P)
    (hη_mgf : ∀ (u : ℝ) (f : α → ℝ), Measurable f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      ∫ z, f z.1 * Real.exp (u * η z) ∂P ≤ Real.exp (σ ^ 2 * u ^ 2 / 2) * ∫ z, f z.1 ∂P) :
    ∀ᵐ x ∂P.fst,
      HasSubgaussianMGF (fun y ↦ η (x, y)) ⟨σ ^ 2, sq_nonneg σ⟩ (P.condKernel x) := by
  have hae_int_int : ∀ᵐ x ∂P.fst,
      ∀ k : ℤ, Integrable (fun y ↦ Real.exp ((k : ℝ) * η (x, y))) (P.condKernel x) :=
    ae_all_iff.mpr fun k ↦ (hη_int (k : ℝ)).condKernel_ae
  have hae_int : ∀ᵐ x ∂P.fst,
      ∀ t : ℝ, Integrable (fun y ↦ Real.exp (t * η (x, y))) (P.condKernel x) := by
    filter_upwards [hae_int_int] with x hx t
    exact integrable_exp_mul_of_le_of_le (hx ⌊t⌋) (hx ⌈t⌉) (Int.floor_le t) (Int.le_ceil t)
  have hae_rat_mgf : ∀ᵐ x ∂P.fst,
      ∀ q : ℚ, mgf (fun y ↦ η (x, y)) (P.condKernel x) (q : ℝ) ≤
        Real.exp (σ ^ 2 * (q : ℝ) ^ 2 / 2) := by
    refine ae_all_iff.mpr fun q ↦ ?_
    let u : ℝ := q
    have h_lhs_int : Integrable (fun x ↦ ∫ y, Real.exp (u * η (x, y)) ∂P.condKernel x) P.fst :=
      (hη_int u).integral_condKernel
    have h_rhs_int : Integrable (fun _ : α ↦ Real.exp (σ ^ 2 * u ^ 2 / 2)) P.fst :=
      integrable_const _
    refine ae_le_of_forall_setIntegral_le h_lhs_int h_rhs_int fun s hs _ ↦ ?_
    have hm_ind : Measurable (s.indicator (1 : α → ℝ)) := measurable_const.indicator hs
    have hb_ind : ∀ x, 0 ≤ s.indicator (1 : α → ℝ) x ∧ s.indicator (1 : α → ℝ) x ≤ 1 := fun x ↦ by
      by_cases hx : x ∈ s <;> simp [hx]
    have htest := hη_mgf u (s.indicator 1) hm_ind hb_ind
    have hind_prod : (fun z : α × ℝ ↦ s.indicator (1 : α → ℝ) z.1 * Real.exp (u * η z)) =
        (s ×ˢ univ).indicator (fun z ↦ Real.exp (u * η z)) := by
      ext z
      by_cases hz : z.1 ∈ s <;> simp [hz]
    have hind_one : (fun z : α × ℝ ↦ s.indicator (1 : α → ℝ) z.1) =
        (Prod.fst ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) := by
      ext z
      by_cases hz : z.1 ∈ s <;> simp [hz]
    have hlhs_eq : ∫ x in s, ∫ y, Real.exp (u * η (x, y)) ∂P.condKernel x ∂P.fst =
        ∫ z, s.indicator (1 : α → ℝ) z.1 * Real.exp (u * η z) ∂P := by
      rw [Measure.setIntegral_condKernel_univ_right hs (hη_int u).integrableOn,
        ← integral_indicator (hs.prod MeasurableSet.univ), ← hind_prod]
    have hrhs_eq : Real.exp (σ ^ 2 * u ^ 2 / 2) * ∫ z, s.indicator (1 : α → ℝ) z.1 ∂P =
        ∫ x in s, Real.exp (σ ^ 2 * u ^ 2 / 2) ∂P.fst := by
      rw [hind_one, integral_indicator (measurable_fst hs), setIntegral_const, smul_eq_mul,
        mul_one]
      simp only [measureReal_def, ← Measure.fst_apply hs, setIntegral_const, smul_eq_mul]
      ring
    simp only [mgf]
    rw [show (q : ℝ) = u from rfl, hlhs_eq]
    exact htest.trans_eq hrhs_eq
  filter_upwards [hae_int, hae_rat_mgf] with x hx_int hx_rat
  refine ⟨hx_int, fun t ↦ ?_⟩
  have hcont_mgf : Continuous (mgf (fun y ↦ η (x, y)) (P.condKernel x)) :=
    continuous_mgf hx_int
  have hcont_rhs : Continuous fun r : ℝ ↦ Real.exp (σ ^ 2 * r ^ 2 / 2) := by fun_prop
  have hclosed : IsClosed {r : ℝ |
      mgf (fun y ↦ η (x, y)) (P.condKernel x) r ≤ Real.exp (σ ^ 2 * r ^ 2 / 2)} :=
    isClosed_le hcont_mgf hcont_rhs
  have hsub : Set.range (Rat.cast : ℚ → ℝ) ⊆ {r : ℝ |
      mgf (fun y ↦ η (x, y)) (P.condKernel x) r ≤ Real.exp (σ ^ 2 * r ^ 2 / 2)} := by
    rintro _ ⟨q, rfl⟩
    exact hx_rat q
  have hall := (IsClosed.closure_subset_iff hclosed).mpr hsub
  rw [Rat.denseRange_cast.closure_range] at hall
  exact hall (Set.mem_univ t)

end ConditionalSubgaussianMGF

/-! ### 3. Conditional product quadratic-form tail inequality and examples -/

section ConditionalProductTail

private lemma hasSubgaussianMGF_comp_measurePreserving {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    {f : Ω → Ω'} (hf : MeasurePreserving f μ ν) {X : Ω' → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c ν) :
    HasSubgaussianMGF (fun ω ↦ X (f ω)) c μ := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hm : AEStronglyMeasurable (fun y ↦ Real.exp (t * X y)) ν :=
      (hX.integrable_exp_mul t).aestronglyMeasurable
    exact (integrable_map_measure (hm.mono_ac (by rw [hf.map_eq])) hf.aemeasurable).mp
      (by simpa only [hf.map_eq] using hX.integrable_exp_mul t)
  · have hm : AEStronglyMeasurable (fun y ↦ Real.exp (t * X y)) ν :=
      (hX.integrable_exp_mul t).aestronglyMeasurable
    have hmap := integral_map hf.aemeasurable (hm.mono_ac (by rw [hf.map_eq]))
    rw [hf.map_eq] at hmap
    change ∫ ω, Real.exp (t * X (f ω)) ∂μ ≤ Real.exp (↑c * t ^ 2 / 2)
    rw [← hmap]
    exact hX.mgf_le t

open scoped MatrixOrder in
private def sqrtTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) : Matrix n n ℝ :=
  (CFC.sqrt K)ᵀ

open scoped MatrixOrder in
private lemma sqrtTranspose_transpose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℝ} (hK : K.PosSemidef) :
    (sqrtTranspose K)ᵀ * sqrtTranspose K = K := by
  have hsqrt_psd : (CFC.sqrt K).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)
  have hsqrt_t : (CFC.sqrt K)ᵀ = CFC.sqrt K := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hsqrt_psd.isHermitian.eq
  dsimp only [sqrtTranspose]
  rw [Matrix.transpose_transpose, hsqrt_t]
  exact CFC.sqrt_mul_sqrt_self K (ha := Matrix.nonneg_iff_posSemidef.mpr hK)

private lemma norm_sq_toLp_mulVec_eq_dotProduct_mulVec {n : Type*} [Fintype n]
    (A K : Matrix n n ℝ) (hAK : Aᵀ * A = K) (v : n → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 = v ⬝ᵥ (K *ᵥ v) := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  calc (A *ᵥ v) ⬝ᵥ (A *ᵥ v)
      = (v ᵥ* Aᵀ) ⬝ᵥ (A *ᵥ v) := by rw [Matrix.vecMul_transpose]
    _ = v ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ v)) := (Matrix.dotProduct_mulVec v Aᵀ (A *ᵥ v)).symm
    _ = v ⬝ᵥ ((Aᵀ * A) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    _ = v ⬝ᵥ (K *ᵥ v) := by rw [hAK]

/-- **Conditional Product Quadratic-Form Tail Inequality**: let $P$ be a probability measure on
$\alpha \times \mathbb{R}$ and let $\eta : \alpha \times \mathbb{R} \to \mathbb{R}$ satisfy the
conditional subgaussian MGF test-function inequality with parameter $\sigma \ge 0$. For any $n \in
\mathbb{N}$, any measurable event $G \subseteq \alpha^n$, and any measurable map $K : \alpha^n \to
\mathbb{R}^{n \times n}$ that is positive semidefinite on $G$, every $t \ge 0$ satisfies
$$\mathbb{P}_{\otimes n}\!\left[X \in G \;\wedge\; \eta(X, Y)^{\mathsf{T}} K(X) \eta(X, Y) >
  \sigma^2 \Bigl(\mathrm{tr}(K(X)) + 2\sqrt{\mathrm{tr}(K(X)^2)\,t} + 2\|K(X)\|\,t\Bigr)\right]
  \le e^{-t}.$$ -/
theorem measureReal_pi_dotProduct_mulVec_gt_le_of_testFun {α : Type*} [MeasurableSpace α]
    {P : Measure (α × ℝ)} [IsProbabilityMeasure P] {η : α × ℝ → ℝ} (hη_meas : Measurable η)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hη_int : ∀ u : ℝ, Integrable (fun z ↦ Real.exp (u * η z)) P)
    (hη_mgf : ∀ (u : ℝ) (f : α → ℝ), Measurable f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      ∫ z, f z.1 * Real.exp (u * η z) ∂P ≤ Real.exp (σ ^ 2 * u ^ 2 / 2) * ∫ z, f z.1 ∂P)
    (n : ℕ) {G : Set (Fin n → α)} (hG : MeasurableSet G)
    (K : (Fin n → α) → Matrix (Fin n) (Fin n) ℝ) (hK_meas : Measurable K)
    (hK_psd : ∀ x ∈ G, (K x).PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {ω : Fin n → α × ℝ | (fun i ↦ (ω i).1) ∈ G ∧
          σ ^ 2 * ((K (fun i ↦ (ω i).1)).trace +
            2 * √(((K (fun i ↦ (ω i).1) ^ 2).trace) * t) +
            2 * ‖K (fun i ↦ (ω i).1)‖ * t) <
          (fun i ↦ η (ω i)) ⬝ᵥ (K (fun i ↦ (ω i).1) *ᵥ (fun i ↦ η (ω i)))} ≤
      Real.exp (-t) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow α ℝ (Fin n)
  let μX : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P.fst
  let κ : Kernel (Fin n → α) (Fin n → ℝ) := Kernel.piFin n P.condKernel
  let E : Set ((Fin n → α) × (Fin n → ℝ)) :=
    {p | p.1 ∈ G ∧
      σ ^ 2 * ((K p.1).trace + 2 * √(((K p.1 ^ 2).trace) * t) + 2 * ‖K p.1‖ * t) <
        (fun i ↦ η (p.1 i, p.2 i)) ⬝ᵥ (K p.1 *ᵥ (fun i ↦ η (p.1 i, p.2 i)))}
  have hE_meas : MeasurableSet E := by
    have h1 : MeasurableSet {p : (Fin n → α) × (Fin n → ℝ) | p.1 ∈ G} := measurable_fst hG
    have hK1 : Measurable fun p : (Fin n → α) × (Fin n → ℝ) ↦ K p.1 :=
      hK_meas.comp measurable_fst
    have h_bnd : Measurable fun p : (Fin n → α) × (Fin n → ℝ) ↦
        σ ^ 2 * ((K p.1).trace + 2 * √(((K p.1 ^ 2).trace) * t) + 2 * ‖K p.1‖ * t) := by
      fun_prop
    have hη_vec : ∀ i : Fin n, Measurable fun p : (Fin n → α) × (Fin n → ℝ) ↦ η (p.1 i, p.2 i) :=
      fun i ↦ hη_meas.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
    have h_quad : Measurable fun p : (Fin n → α) × (Fin n → ℝ) ↦
        (fun i ↦ η (p.1 i, p.2 i)) ⬝ᵥ (K p.1 *ᵥ (fun i ↦ η (p.1 i, p.2 i))) := by
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.measurable_sum Finset.univ fun i _ ↦ (hη_vec i).mul ?_
      refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
      have hKij : Measurable fun p : (Fin n → α) × (Fin n → ℝ) ↦ K p.1 i j :=
        (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hK1)
      exact hKij.mul (hη_vec j)
    exact h1.inter (measurableSet_lt h_bnd h_quad)
  have hpre : {ω : Fin n → α × ℝ | (fun i ↦ (ω i).1) ∈ G ∧
      σ ^ 2 * ((K (fun i ↦ (ω i).1)).trace +
        2 * √(((K (fun i ↦ (ω i).1) ^ 2).trace) * t) +
        2 * ‖K (fun i ↦ (ω i).1)‖ * t) <
      (fun i ↦ η (ω i)) ⬝ᵥ (K (fun i ↦ (ω i).1) *ᵥ (fun i ↦ η (ω i)))} = e ⁻¹' E := rfl
  have hmap_eq : (Measure.pi fun _ : Fin n ↦ P).real (e ⁻¹' E) = (μX ⊗ₘ κ).real E := by
    simp only [measureReal_def]
    rw [← Measure.map_apply e.measurable hE_meas, piFin_map_arrowProdEquivProdArrow n]
  rw [hpre, hmap_eq, measureReal_def, Measure.compProd_apply hE_meas]
  have hae_single : ∀ᵐ a ∂P.fst,
      HasSubgaussianMGF (fun y ↦ η (a, y)) ⟨σ ^ 2, sq_nonneg σ⟩ (P.condKernel a) :=
    hasSubgaussianMGF_condKernel_of_testFun hη_int hη_mgf
  have hae_all : ∀ᵐ x ∂μX, ∀ i : Fin n,
      HasSubgaussianMGF (fun y ↦ η (x i, y)) ⟨σ ^ 2, sq_nonneg σ⟩ (P.condKernel (x i)) :=
    ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ P.fst) i).quasiMeasurePreserving.ae hae_single
  have hae_slice : ∀ᵐ x ∂μX, (κ x) (Prod.mk x ⁻¹' E) ≤ ENNReal.ofReal (Real.exp (-t)) := by
    filter_upwards [hae_all] with x hx
    by_cases hxG : x ∈ G
    · let ν : Measure (Fin n → ℝ) := Measure.pi fun i ↦ P.condKernel (x i)
      let Y : Fin n → (Fin n → ℝ) → ℝ := fun i y ↦ η (x i, y i)
      have hindep : iIndepFun Y ν := iIndepFun_pi fun i ↦
        (hη_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
      have hY_sg : ∀ i : Fin n,
          HasSubgaussianMGF (fun y ↦ Y i y - 0) ⟨σ ^ 2, sq_nonneg σ⟩ ν := fun i ↦ by
        simpa only [sub_zero] using hasSubgaussianMGF_comp_measurePreserving
          (measurePreserving_eval (fun j ↦ P.condKernel (x j)) i) (hx i)
      have hvec :=
        HasSubgaussianVectorMGF.of_iIndepFun_hasSubgaussianMGF
          hσ hindep hY_sg
      have hzero : (WithLp.toLp 2 fun _ : Fin n ↦ (0 : ℝ)) = 0 := by ext; simp
      rw [hzero] at hvec
      let A : Matrix (Fin n) (Fin n) ℝ := sqrtTranspose (K x)
      have hAK : Aᵀ * A = K x := sqrtTranspose_transpose_mul_self (hK_psd x hxG)
      have htail := hvec.measureReal_quadForm_gt_le A ht
      have hA0 : ‖WithLp.toLp 2 (A *ᵥ (0 : EuclideanSpace ℝ (Fin n)).ofLp)‖ ^ 2 = 0 := by
        simp [Matrix.mulVec_zero]
      rw [hA0, zero_mul, add_zero, hAK] at htail
      have hslice_eq : Prod.mk x ⁻¹' E =
          {y : Fin n → ℝ | ‖WithLp.toLp 2 (A *ᵥ (WithLp.toLp 2 fun i ↦ Y i y).ofLp)‖ ^ 2 >
            σ ^ 2 * ((K x).trace + 2 * √(((K x) ^ 2).trace * t) + 2 * ‖K x‖ * t)} := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, hxG, true_and,
          norm_sq_toLp_mulVec_eq_dotProduct_mulVec A (K x) hAK, Y]
      have hκ_eq : κ x = ν := Kernel.piFin_apply n P.condKernel x
      rw [hκ_eq, hslice_eq, ← ENNReal.ofReal_toReal (measure_ne_top ν _)]
      exact ENNReal.ofReal_le_ofReal htail
    · have h_empty : Prod.mk x ⁻¹' E = ∅ := by
        ext y
        simp [E, hxG]
      rw [h_empty, measure_empty]
      simp
  have hlint_le : ∫⁻ x, (κ x) (Prod.mk x ⁻¹' E) ∂μX ≤ ENNReal.ofReal (Real.exp (-t)) := by
    calc ∫⁻ x, (κ x) (Prod.mk x ⁻¹' E) ∂μX
        ≤ ∫⁻ _ : Fin n → α, ENNReal.ofReal (Real.exp (-t)) ∂μX := lintegral_mono_ae hae_slice
      _ = ENNReal.ofReal (Real.exp (-t)) * μX univ := lintegral_const _
      _ = ENNReal.ofReal (Real.exp (-t)) := by rw [measure_univ, mul_one]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_pos (-t)).le)

/-- **Zero-Variance Boundary Specialization (`σ = 0`)**: when $\sigma = 0$ in
`measureReal_pi_dotProduct_mulVec_gt_le_of_testFun`, the quadratic form tail probability is bounded
by $e^{-t}$ for every $t \ge 0$. -/
theorem measureReal_pi_dotProduct_mulVec_gt_le_of_testFun_zero {α : Type*} [MeasurableSpace α]
    {P : Measure (α × ℝ)} [IsProbabilityMeasure P] {η : α × ℝ → ℝ} (hη_meas : Measurable η)
    (hη_int : ∀ u : ℝ, Integrable (fun z ↦ Real.exp (u * η z)) P)
    (hη_mgf : ∀ (u : ℝ) (f : α → ℝ), Measurable f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      ∫ z, f z.1 * Real.exp (u * η z) ∂P ≤ ∫ z, f z.1 ∂P)
    (n : ℕ) {G : Set (Fin n → α)} (hG : MeasurableSet G)
    (K : (Fin n → α) → Matrix (Fin n) (Fin n) ℝ) (hK_meas : Measurable K)
    (hK_psd : ∀ x ∈ G, (K x).PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {ω : Fin n → α × ℝ | (fun i ↦ (ω i).1) ∈ G ∧
          0 < (fun i ↦ η (ω i)) ⬝ᵥ (K (fun i ↦ (ω i).1) *ᵥ (fun i ↦ η (ω i)))} ≤
      Real.exp (-t) := by
  have hmgf : ∀ (u : ℝ) (f : α → ℝ), Measurable f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      ∫ z, f z.1 * Real.exp (u * η z) ∂P ≤
        Real.exp ((0 : ℝ) ^ 2 * u ^ 2 / 2) * ∫ z, f z.1 ∂P := by
    intro u f hf hb
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
      Real.exp_zero, one_mul] using hη_mgf u f hf hb
  simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] using
    measureReal_pi_dotProduct_mulVec_gt_le_of_testFun hη_meas le_rfl hη_int hmgf n hG K
      hK_meas hK_psd ht

/-- **Exact Zero-Probability Corollary (`σ = 0`)**: under the $\sigma = 0$ hypotheses of
`measureReal_pi_dotProduct_mulVec_gt_le_of_testFun_zero`, the positive-quadratic-form event on $G$
has probability zero. -/
theorem measureReal_pi_dotProduct_mulVec_gt_zero_eq_zero_of_testFun {α : Type*}
    [MeasurableSpace α] {P : Measure (α × ℝ)} [IsProbabilityMeasure P] {η : α × ℝ → ℝ}
    (hη_meas : Measurable η) (hη_int : ∀ u : ℝ, Integrable (fun z ↦ Real.exp (u * η z)) P)
    (hη_mgf : ∀ (u : ℝ) (f : α → ℝ), Measurable f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      ∫ z, f z.1 * Real.exp (u * η z) ∂P ≤ ∫ z, f z.1 ∂P)
    (n : ℕ) {G : Set (Fin n → α)} (hG : MeasurableSet G)
    (K : (Fin n → α) → Matrix (Fin n) (Fin n) ℝ) (hK_meas : Measurable K)
    (hK_psd : ∀ x ∈ G, (K x).PosSemidef) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {ω : Fin n → α × ℝ | (fun i ↦ (ω i).1) ∈ G ∧
          0 < (fun i ↦ η (ω i)) ⬝ᵥ (K (fun i ↦ (ω i).1) *ᵥ (fun i ↦ η (ω i)))} = 0 := by
  let p : ℝ := (Measure.pi fun _ : Fin n ↦ P).real
    {ω : Fin n → α × ℝ | (fun i ↦ (ω i).1) ∈ G ∧
      0 < (fun i ↦ η (ω i)) ⬝ᵥ (K (fun i ↦ (ω i).1) *ᵥ (fun i ↦ η (ω i)))}
  have hp_nonneg : 0 ≤ p := measureReal_nonneg
  have hp_le : ∀ t : ℝ, 0 ≤ t → p ≤ Real.exp (-t) := fun _ ht ↦
    measureReal_pi_dotProduct_mulVec_gt_le_of_testFun_zero hη_meas hη_int hη_mgf n hG K hK_meas
      hK_psd ht
  have htend : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have hp_le_zero : p ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ hp_le t ht⟩)
  exact le_antisymm hp_le_zero hp_nonneg

private lemma exp_add_exp_neg_div_two_le (u : ℝ) :
    (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) := by
  let h : ℝ≥0∞ := ((1 / 2 : ℝ≥0) : ℝ≥0∞)
  let ν : Measure ℝ := h • Measure.dirac (1 : ℝ) + h • Measure.dirac (-1 : ℝ)
  have hh_ne_top : h ≠ ⊤ := ENNReal.coe_ne_top
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    dsimp only [h]
    rw [← ENNReal.coe_add, ← ENNReal.coe_one]
    congr 1
    norm_num
  have hint_id : ∫ y : ℝ, y ∂ν = 0 := by
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure hh_ne_top)
        ((integrable_dirac (by simp)).smul_measure hh_ne_top)]
    simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
    have hh_real : h.toReal = 1 / 2 := by simp [h]
    rw [hh_real]
    norm_num
  have hbdd : ∀ᵐ y ∂ν, y ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]
    simp [ν, add_apply, smul_apply, Measure.dirac_apply]
  have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero aemeasurable_id hbdd hint_id
  have hmgf := hsg.mgf_le u
  have hnorm : ((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by
    ext
    change (‖(1 : ℝ) - (-1)‖ / 2) ^ 2 = 1
    norm_num
  rw [hnorm] at hmgf
  have hmgf_eq : mgf id ν u = (Real.exp u + Real.exp (-u)) / 2 := by
    rw [mgf, integral_add_measure ((integrable_dirac (by simp)).smul_measure hh_ne_top)
        ((integrable_dirac (by simp)).smul_measure hh_ne_top)]
    simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
    have hh_real : h.toReal = 1 / 2 := by simp [h]
    rw [hh_real]
    dsimp only [id_eq]
    ring_nf
  rw [hmgf_eq] at hmgf
  simpa only [NNReal.coe_one, one_mul] using hmgf

-- Non-vacuous state-dependent witness on `Bool × ℝ` in dimension `n = 2`, `σ = 1`, `t = 1`.
example :
    ∃ (P : Measure (Bool × ℝ)) (_ : IsProbabilityMeasure P) (η : Bool × ℝ → ℝ)
      (G : Set (Fin 2 → Bool)) (K : (Fin 2 → Bool) → Matrix (Fin 2) (Fin 2) ℝ),
      Measurable η ∧ (∀ u : ℝ, Integrable (fun z ↦ Real.exp (u * η z)) P) ∧
        (∀ (u : ℝ) (f : Bool → ℝ), Measurable f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
          ∫ z, f z.1 * Real.exp (u * η z) ∂P ≤ Real.exp (1 ^ 2 * u ^ 2 / 2) * ∫ z, f z.1 ∂P) ∧
        MeasurableSet G ∧ G.Nonempty ∧ G ≠ Set.univ ∧ Measurable K ∧
        (∀ x ∈ G, (K x).PosSemidef) ∧ (∀ x, K x ≠ 0) ∧
        K (fun _ ↦ false) ≠ K (fun _ ↦ true) ∧
        (Measure.pi fun _ : Fin 2 ↦ P).real
            {ω : Fin 2 → Bool × ℝ | (fun i ↦ (ω i).1) ∈ G ∧
              1 ^ 2 * ((K (fun i ↦ (ω i).1)).trace +
                2 * √(((K (fun i ↦ (ω i).1) ^ 2).trace) * 1) +
                2 * ‖K (fun i ↦ (ω i).1)‖ * 1) <
              (fun i ↦ η (ω i)) ⬝ᵥ (K (fun i ↦ (ω i).1) *ᵥ (fun i ↦ η (ω i)))} ≤
          Real.exp (-1) := by
  let q : ℝ≥0∞ := ((1 / 4 : ℝ≥0) : ℝ≥0∞)
  have hq_ne_top : q ≠ ⊤ := ENNReal.coe_ne_top
  have hq_real : q.toReal = 1 / 4 := by simp [q]
  let P : Measure (Bool × ℝ) :=
    q • Measure.dirac (false, 1) + q • Measure.dirac (false, -1) +
      q • Measure.dirac (true, 1 / 2) + q • Measure.dirac (true, -(1 / 2))
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    dsimp only [q]
    rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_one]
    congr 1
    norm_num
  let η : Bool × ℝ → ℝ := Prod.snd
  let G : Set (Fin 2 → Bool) := {x | x 0 = true}
  let K : (Fin 2 → Bool) → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦
    Matrix.diagonal fun i ↦ if x i then 2 else 1
  have hη_meas : Measurable η := measurable_snd
  have hdirac_int : ∀ (g : Bool × ℝ → ℝ) (z₀ : Bool × ℝ),
      Integrable g (q • Measure.dirac z₀) := fun g z₀ ↦
    (integrable_dirac (by simp)).smul_measure hq_ne_top
  have hη_int : ∀ u : ℝ, Integrable (fun z ↦ Real.exp (u * η z)) P := fun u ↦
    (((hdirac_int _ _).add_measure (hdirac_int _ _)).add_measure
      (hdirac_int _ _)).add_measure (hdirac_int _ _)
  have h_int_formula : ∀ (g : Bool × ℝ → ℝ),
      ∫ z, g z ∂P =
        (1 / 4 : ℝ) * (g (false, 1) + g (false, -1) + g (true, 1 / 2) + g (true, -(1 / 2))) := by
    intro g
    dsimp only [P]
    rw [integral_add_measure
        (((hdirac_int g _).add_measure (hdirac_int g _)).add_measure (hdirac_int g _))
        (hdirac_int g _),
      integral_add_measure ((hdirac_int g _).add_measure (hdirac_int g _))
        (hdirac_int g _),
      integral_add_measure (hdirac_int g _) (hdirac_int g _)]
    simp only [integral_smul_measure, integral_dirac, smul_eq_mul, hq_real]
    ring
  have hη_mgf : ∀ (u : ℝ) (f : Bool → ℝ), Measurable f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      ∫ z, f z.1 * Real.exp (u * η z) ∂P ≤
        Real.exp (1 ^ 2 * u ^ 2 / 2) * ∫ z, f z.1 ∂P := by
    intro u f _ hb
    rw [h_int_formula, h_int_formula]
    have h1 : (Real.exp (u * 1) + Real.exp (u * (-1))) / 2 ≤ Real.exp (u ^ 2 / 2) := by
      simpa only [mul_one, mul_neg] using exp_add_exp_neg_div_two_le u
    have h2 : (Real.exp (u * (1 / 2)) + Real.exp (u * (-(1 / 2)))) / 2 ≤
        Real.exp (u ^ 2 / 2) := by
      have h2a := exp_add_exp_neg_div_two_le (u / 2)
      have hexp : Real.exp ((u / 2) ^ 2 / 2) ≤ Real.exp (u ^ 2 / 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg u]
      have heq : (Real.exp (u * (1 / 2)) + Real.exp (u * (-(1 / 2)))) / 2 =
          (Real.exp (u / 2) + Real.exp (-(u / 2))) / 2 := by
        congr 1; ring_nf
      rw [heq]
      exact h2a.trans hexp
    have hf0 : 0 ≤ f false := (hb false).1
    have hf1 : 0 ≤ f true := (hb true).1
    have hsum : (1 / 4 : ℝ) * (f false * Real.exp (u * 1) + f false * Real.exp (u * (-1)) +
          f true * Real.exp (u * (1 / 2)) + f true * Real.exp (u * (-(1 / 2)))) =
        (1 / 2 : ℝ) * f false * ((Real.exp (u * 1) + Real.exp (u * (-1))) / 2) +
          (1 / 2 : ℝ) * f true * ((Real.exp (u * (1 / 2)) + Real.exp (u * (-(1 / 2)))) / 2) := by
      ring
    have hrhs : Real.exp (1 ^ 2 * u ^ 2 / 2) *
          ((1 / 4 : ℝ) * (f false + f false + f true + f true)) =
        (1 / 2 : ℝ) * f false * Real.exp (u ^ 2 / 2) +
          (1 / 2 : ℝ) * f true * Real.exp (u ^ 2 / 2) := by
      ring_nf
    rw [hsum, hrhs]
    gcongr
  have hG_meas : MeasurableSet G := MeasurableSet.of_discrete
  have hG_ne : G.Nonempty := ⟨fun _ ↦ true, rfl⟩
  have hG_nu : G ≠ Set.univ := fun h ↦ by
    have hf : (fun _ : Fin 2 ↦ false) ∈ G := h ▸ Set.mem_univ _
    simp [G] at hf
  have hK_meas : Measurable K := Measurable.of_discrete
  have hK_psd : ∀ x ∈ G, (K x).PosSemidef := fun x _ ↦ Matrix.PosSemidef.diagonal fun i ↦ by
    by_cases hx : x i <;> simp [hx]
  have hK_nz : ∀ x, K x ≠ 0 := fun x h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0
    by_cases hx : x 0 <;> simp [K, hx] at h00
  have hK_var : K (fun _ ↦ false) ≠ K (fun _ ↦ true) := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [K] at h00
  have htail := measureReal_pi_dotProduct_mulVec_gt_le_of_testFun hη_meas zero_le_one hη_int
    hη_mgf 2 hG_meas K hK_meas hK_psd zero_le_one
  exact ⟨P, hP_prob, η, G, K, hη_meas, hη_int, hη_mgf, hG_meas, hG_ne, hG_nu, hK_meas, hK_psd,
    hK_nz, hK_var, htail⟩

end ConditionalProductTail

end PaperLib.ProbabilityTheory
