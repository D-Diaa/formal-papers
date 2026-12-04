module

public import PaperLib.Probability.SpinGlassConformalKPZ.RuelleEval

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Vector-Valued Product Ruelle Cascade and Log-Ratio Iterated Limit

Defines the `N`-spin coupled finite-`B` Ruelle partition function `ruelleTreeZProd` over
`RuelleProdState N k B = RuelleWeightState k B × (Fin N → RuelleGaussState k B)`, proves its
leaf expansion, log-integrability, uniform small-`t` and large-`t` Laplace bounds, Laplace
transform limit to `cascadeExpVec`, factorization `cascadeExpVec = ∏ cascadeExp`, and the
Frullani log-ratio limit `ruelleProd_log_ratio_iteratedLim` along `IteratedLim k`.
-/

@[expose] public section

open MeasureTheory Filter Finset Set
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### Product Ruelle state space, measure, and partition function -/

section RuelleProdDef

/-- Coupled finite-`B` Ruelle state space for `N` spins sharing Pareto weights `ωW`. -/
abbrev RuelleProdState (N k : ℕ) (B : Fin k → ℕ) : Type :=
  RuelleWeightState k B × (Fin N → RuelleGaussState k B)

/-- Product probability measure on `RuelleProdState N k B`: shared Pareto weights `ωW` and `N`
independent Gaussian Ruelle trees `ωG`. -/
noncomputable def ruelleProdMeasure (N k : ℕ) (B : Fin k → ℕ) :
    Measure (RuelleProdState N k B) :=
  (ruelleWeightMeasure k B).prod (Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure k B)

instance instIsProbabilityMeasureRuelleProdMeasure (N k : ℕ) (B : Fin k → ℕ) :
    IsProbabilityMeasure (ruelleProdMeasure N k B) := by
  dsimp only [ruelleProdMeasure]
  infer_instance

/-- Good event on `RuelleProdState N k B`: all Pareto draws lie strictly in `(0, 1)`. -/
def RuelleProdGood {N k : ℕ} {B : Fin k → ℕ} (ω : RuelleProdState N k B) : Prop :=
  RuelleWeightGood ω.1

lemma ae_ruelleProdGood (N : ℕ) {k : ℕ} (B : Fin k → ℕ) :
    ∀ᵐ ω ∂(ruelleProdMeasure N k B), RuelleProdGood ω :=
  Measure.quasiMeasurePreserving_fst.ae (ae_ruelleWeightGood B)

/-- Recursive `N`-spin product Ruelle partition function sharing Pareto weights `ωW`. -/
noncomputable def ruelleTreeZProd (N : ℕ) :
    {k : ℕ} → (m a : Fin k → ℝ) → (B : Fin k → ℕ) → (G : ℝ → ℝ) →
      (Fin N → ℝ) → RuelleWeightState k B → (Fin N → RuelleGaussState k B) → ℝ
  | 0, _, _, _, G, x, _, _ => ∏ i : Fin N, G (x i)
  | _ + 1, m, a, B, G, x, ωW, ωG =>
    ∑ j : Fin (B 0), paretoWeight (m 0) (B 0) (ωW j).1 *
      ruelleTreeZProd N (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
        (fun i ↦ x i + a 0 * (ωG i j).1) (ωW j).2 (fun i ↦ (ωG i j).2)

@[simp]
lemma ruelleTreeZProd_zero (N : ℕ) (m a : Fin 0 → ℝ) (B : Fin 0 → ℕ) (G : ℝ → ℝ)
    (x : Fin N → ℝ) (ωW : RuelleWeightState 0 B) (ωG : Fin N → RuelleGaussState 0 B) :
    ruelleTreeZProd N m a B G x ωW ωG = ∏ i : Fin N, G (x i) := rfl

lemma ruelleTreeZProd_eq_sum_leafWeight (N : ℕ) :
    ∀ {k : ℕ} (m a : Fin k → ℝ) (B : Fin k → ℕ) (G : ℝ → ℝ) (x : Fin N → ℝ)
      (ωW : RuelleWeightState k B) (ωG : Fin N → RuelleGaussState k B),
      ruelleTreeZProd N m a B G x ωW ωG =
        ∑ α : RuelleLeaf k B,
          leafWeight m B ωW α * ∏ i : Fin N, G (x i + leafField a (ωG i) α)
  | 0, m, a, B, G, x, ωW, ωG => by
    rw [ruelleTreeZProd_zero]
    have h1 : ∀ α : RuelleLeaf 0 B,
        leafWeight m B ωW α * ∏ i : Fin N, G (x i + leafField a (ωG i) α) =
          ∏ i : Fin N, G (x i) := fun α ↦ by
      rw [leafWeight_zero, one_mul]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [leafField_zero, add_zero]
    have hsum : (∑ α : RuelleLeaf 0 B,
        leafWeight m B ωW α * ∏ i : Fin N, G (x i + leafField a (ωG i) α)) =
        ∑ _ : Unit, ∏ i : Fin N, G (x i) :=
      Finset.sum_congr rfl fun α _ ↦ h1 α
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
  | k + 1, m, a, B, G, x, ωW, ωG => by
    change ∑ j : Fin (B 0), paretoWeight (m 0) (B 0) (ωW j).1 *
        ruelleTreeZProd N (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
          (fun i ↦ x i + a 0 * (ωG i j).1) (ωW j).2 (fun i ↦ (ωG i j).2) = _
    have hsub (j : Fin (B 0)) :=
      ruelleTreeZProd_eq_sum_leafWeight N (fun r ↦ m r.succ) (fun r ↦ a r.succ)
        (B ∘ Fin.succ) G (fun i ↦ x i + a 0 * (ωG i j).1) (ωW j).2 (fun i ↦ (ωG i j).2)
    simp_rw [hsub, Finset.mul_sum]
    rw [show (∑ α : RuelleLeaf (k + 1) B,
          leafWeight m B ωW α * ∏ i : Fin N, G (x i + leafField a (ωG i) α)) =
        ∑ j : Fin (B 0), ∑ β : RuelleLeaf k (B ∘ Fin.succ),
          leafWeight m B ωW (j, β) * ∏ i : Fin N, G (x i + leafField a (ωG i) (j, β)) from
        Fintype.sum_prod_type _]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    let α : RuelleLeaf (k + 1) B := (j, β)
    change paretoWeight (m 0) (B 0) (ωW j).1 *
        (leafWeight (fun r ↦ m r.succ) (B ∘ Fin.succ) (ωW j).2 β *
          ∏ i : Fin N, G (x i + a 0 * (ωG i j).1 +
            leafField (fun r ↦ a r.succ) (ωG i j).2 β)) =
      leafWeight m B ωW α * ∏ i : Fin N, G (x i + leafField a (ωG i) α)
    rw [leafWeight_succ, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [leafField_succ, add_assoc]

lemma ruelleTreeZProd_const_one (N : ℕ) {k : ℕ} (m a : Fin k → ℝ) (B : Fin k → ℕ)
    (x : Fin N → ℝ) (ωW : RuelleWeightState k B) (ωG : Fin N → RuelleGaussState k B) :
    ruelleTreeZProd N m a B (fun _ ↦ 1) x ωW ωG = ruelleTotalZ m B ωW := by
  simp [ruelleTreeZProd_eq_sum_leafWeight, ruelleTotalZ_def]

lemma measurable_ruelleTreeZProd_pair (N : ℕ) :
    ∀ {k : ℕ} (m a : Fin k → ℝ) (B : Fin k → ℕ) {G : ℝ → ℝ}, Continuous G →
      Measurable (fun q : (Fin N → ℝ) × RuelleProdState N k B ↦
        ruelleTreeZProd N m a B G q.1 q.2.1 q.2.2)
  | 0, _, _, _, _, hG => by
    dsimp only [ruelleTreeZProd]
    exact Finset.measurable_prod Finset.univ fun i _ ↦
      hG.measurable.comp ((measurable_pi_apply i).comp measurable_fst)
  | _ + 1, m, a, B, _, hG => by
    dsimp only [ruelleTreeZProd]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    have hw : Measurable (fun q : (Fin N → ℝ) × RuelleProdState N (_ + 1) B ↦
        paretoWeight (m 0) (B 0) (q.2.1 j).1) :=
      (measurable_const.mul
        (measurable_fst.comp ((measurable_pi_apply j).comp (measurable_fst.comp
          measurable_snd)))).pow_const (-1 / m 0)
    have ih := measurable_ruelleTreeZProd_pair N
      (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) hG
    have hx' : Measurable (fun q : (Fin N → ℝ) × RuelleProdState N (_ + 1) B ↦
        fun i : Fin N ↦ q.1 i + a 0 * (q.2.2 i j).1) :=
      measurable_pi_iff.mpr fun i ↦
        ((measurable_pi_apply i).comp measurable_fst).add
          (measurable_const.mul (measurable_fst.comp
            ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
              (measurable_snd.comp measurable_snd)))))
    have hW' : Measurable (fun q : (Fin N → ℝ) × RuelleProdState N (_ + 1) B ↦
        (q.2.1 j).2) :=
      measurable_snd.comp ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))
    have hG' : Measurable (fun q : (Fin N → ℝ) × RuelleProdState N (_ + 1) B ↦
        fun i : Fin N ↦ (q.2.2 i j).2) :=
      measurable_pi_iff.mpr fun i ↦
        measurable_snd.comp ((measurable_pi_apply j).comp
          ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
    exact hw.mul (ih.comp (hx'.prodMk (hW'.prodMk hG')))

@[fun_prop]
lemma measurable_ruelleTreeZProd (N : ℕ) {k : ℕ} (m a : Fin k → ℝ) (B : Fin k → ℕ)
    {G : ℝ → ℝ} (hG : Continuous G) (x : Fin N → ℝ) :
    Measurable (fun ω : RuelleProdState N k B ↦ ruelleTreeZProd N m a B G x ω.1 ω.2) :=
  (measurable_ruelleTreeZProd_pair N m a B hG).comp (measurable_const.prodMk measurable_id)

lemma ruelleTreeZProd_pos_of_good (N : ℕ) :
    ∀ {k : ℕ} (m a : Fin k → ℝ) (B : Fin k → ℕ) {G : ℝ → ℝ}, (∀ y, 0 < G y) →
      PosBranching B → ∀ (x : Fin N → ℝ) {ωW : RuelleWeightState k B},
      RuelleWeightGood ωW →
      ∀ (ωG : Fin N → RuelleGaussState k B), 0 < ruelleTreeZProd N m a B G x ωW ωG
  | 0, _, _, _, _, hG, _, x, _, _, _ => Finset.prod_pos fun i _ ↦ hG (x i)
  | _ + 1, m, a, B, G, hG, hB, x, ωW, hgood, ωG => by
    dsimp only [ruelleTreeZProd]
    have hne : (Finset.univ : Finset (Fin (B 0))).Nonempty := by
      have := hB 0
      exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    refine Finset.sum_pos (fun j _ ↦ ?_) hne
    have hw : 0 < paretoWeight (m 0) (B 0) (ωW j).1 :=
      paretoWeight_pos (hB 0) (hgood j).1.1
    have hsub := ruelleTreeZProd_pos_of_good N (fun r ↦ m r.succ) (fun r ↦ a r.succ)
      (B ∘ Fin.succ) hG (posBranching_succ hB) (fun i ↦ x i + a 0 * (ωG i j).1) (hgood j).2
      (fun i ↦ (ωG i j).2)
    exact mul_pos hw hsub

lemma ae_ruelleTreeZProd_pos (N : ℕ) {k : ℕ} (m a : Fin k → ℝ) (B : Fin k → ℕ)
    {G : ℝ → ℝ} (hG : ∀ y, 0 < G y) (hB : PosBranching B) (x : Fin N → ℝ) :
    ∀ᵐ ω ∂(ruelleProdMeasure N k B), 0 < ruelleTreeZProd N m a B G x ω.1 ω.2 :=
  (ae_ruelleProdGood N B).mono fun ω hω ↦
    ruelleTreeZProd_pos_of_good N m a B hG hB x hω ω.2

end RuelleProdDef

/-! ### Measure-preserving slice decomposition of `RuelleProdState` -/

section RuelleProdMeasureSplit

private def piSwapEquiv (N b₀ : ℕ) (X : Type*) [MeasurableSpace X] :
    (Fin N → Fin b₀ → X) ≃ᵐ (Fin b₀ → Fin N → X) where
  toFun f j i := f i j
  invFun g i j := g j i
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr fun j ↦
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply j).comp (measurable_pi_apply i)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦
    measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply i).comp (measurable_pi_apply j)

private lemma measurePreserving_piSwapEquiv (b₀ : ℕ) {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] :
    ∀ N : ℕ, MeasurePreserving (piSwapEquiv N b₀ X)
      (Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin b₀ ↦ ν)
      (Measure.pi fun _ : Fin b₀ ↦ Measure.pi fun _ : Fin N ↦ ν)
  | 0 => by
    refine ⟨(piSwapEquiv 0 b₀ X).measurable, ?_⟩
    refine Measure.ext fun s _ ↦ ?_
    rw [MeasurableEquiv.map_apply]
    let d1 : Fin 0 → Fin b₀ → X := fun i ↦ Fin.elim0 i
    let d2 : Fin b₀ → Fin 0 → X := fun _ i ↦ Fin.elim0 i
    have huniq1 : ∀ x : Fin 0 → Fin b₀ → X, x = d1 :=
      fun x ↦ funext fun i ↦ Fin.elim0 i
    have huniq2 : ∀ y : Fin b₀ → Fin 0 → X, y = d2 :=
      fun y ↦ funext fun _ ↦ funext fun i ↦ Fin.elim0 i
    by_cases ht : d2 ∈ s
    · have hs1 : (piSwapEquiv 0 b₀ X) ⁻¹' s = Set.univ :=
        Set.eq_univ_of_forall fun x ↦ by
          rw [Set.mem_preimage, huniq2 ((piSwapEquiv 0 b₀ X) x)]
          exact ht
      have hs2 : s = Set.univ := Set.eq_univ_of_forall fun y ↦ huniq2 y ▸ ht
      rw [hs1, hs2, measure_univ, measure_univ]
    · have hs1 : (piSwapEquiv 0 b₀ X) ⁻¹' s = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx ↦ ht (by
          rwa [Set.mem_preimage, huniq2 ((piSwapEquiv 0 b₀ X) x)] at hx)
      have hs2 : s = ∅ := Set.eq_empty_of_forall_notMem fun y hy ↦ ht (huniq2 y ▸ hy)
      rw [hs1, hs2, measure_empty, measure_empty]
  | N + 1 => by
    have ih := measurePreserving_piSwapEquiv b₀ ν N
    have h1 := measurePreserving_piFinSuccAbove
      (fun _ : Fin (N + 1) ↦ Measure.pi fun _ : Fin b₀ ↦ ν) 0
    have h2 := (MeasurePreserving.id (Measure.pi fun _ : Fin b₀ ↦ ν)).prod ih
    have h3 := (measurePreserving_arrowProdEquivProdArrow X (Fin N → X) (Fin b₀)
      (fun _ ↦ ν) (fun _ ↦ Measure.pi fun _ : Fin N ↦ ν)).symm
    have h4 := measurePreserving_pi
      (fun _ : Fin b₀ ↦ ν.prod (Measure.pi fun _ : Fin N ↦ ν))
      (fun _ : Fin b₀ ↦ Measure.pi fun _ : Fin (N + 1) ↦ ν)
      (fun _ ↦ (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ ν) 0).symm)
    have hcomp := ((h4.comp h3).comp h2).comp h1
    refine hcomp.congr (piSwapEquiv (N + 1) b₀ X).measurable (ae_of_all _ fun f ↦ ?_)
    ext j i
    change ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ X) 0).symm
      (f 0 j, fun r : Fin N ↦ f r.succ j)) i = f i j
    cases i using Fin.cases with
    | zero => simp [MeasurableEquiv.piFinSuccAbove]
    | succ r => simp [MeasurableEquiv.piFinSuccAbove]

private def shuffle4Equiv (A B C D : Type*)
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D] :
    ((A × B) × (C × D)) ≃ᵐ ((A × C) × (B × D)) where
  toFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv q := by rcases q with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl
  right_inv q := by rcases q with ⟨⟨a, c⟩, ⟨b, d⟩⟩; rfl
  measurable_toFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  measurable_invFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

private lemma measurePreserving_shuffle4Equiv {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μA : Measure A) (μB : Measure B) (μC : Measure C) (μD : Measure D)
    [SigmaFinite μA] [SigmaFinite μB] [SigmaFinite μC] [SigmaFinite μD] :
    MeasurePreserving (shuffle4Equiv A B C D)
      ((μA.prod μB).prod (μC.prod μD)) ((μA.prod μC).prod (μB.prod μD)) := by
  have h1 := measurePreserving_prodAssoc μA μB (μC.prod μD)
  have h2 := (MeasurePreserving.id μA).prod (measurePreserving_prodAssoc μB μC μD).symm
  have h3 := (MeasurePreserving.id μA).prod
    ((Measure.measurePreserving_swap (μ := μB) (ν := μC)).prod (MeasurePreserving.id μD))
  have h4 := (MeasurePreserving.id μA).prod (measurePreserving_prodAssoc μC μB μD)
  have h5 := (measurePreserving_prodAssoc μA μC (μB.prod μD)).symm
  refine ((((h5.comp h4).comp h3).comp h2).comp h1).congr
    (shuffle4Equiv A B C D).measurable (ae_of_all _ fun q ↦ ?_)
  rcases q with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  rfl

private def ruelleProdSliceEquiv (N k : ℕ) (B : Fin (k + 1) → ℕ) :
    RuelleProdState N (k + 1) B ≃ᵐ
      (Fin (B 0) →
        (ℝ × (Fin N → ℝ)) × RuelleProdState N k (B ∘ Fin.succ)) where
  toFun ω j := (((ω.1 j).1, fun i ↦ (ω.2 i j).1), ((ω.1 j).2, fun i ↦ (ω.2 i j).2))
  invFun ψ := (fun j ↦ ((ψ j).1.1, (ψ j).2.1), fun i j ↦ ((ψ j).1.2 i, (ψ j).2.2 i))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    refine ((measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst)).prodMk
      (measurable_pi_iff.mpr fun i ↦
        measurable_fst.comp ((measurable_pi_apply j).comp
          ((measurable_pi_apply i).comp measurable_snd)))).prodMk ?_
    exact (measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst)).prodMk
      (measurable_pi_iff.mpr fun i ↦
        measurable_snd.comp ((measurable_pi_apply j).comp
          ((measurable_pi_apply i).comp measurable_snd)))
  measurable_invFun := by
    refine (measurable_pi_iff.mpr fun j ↦
      (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply j))).prodMk
        (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply j)))).prodMk ?_
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    exact ((measurable_pi_apply i).comp
        (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply j)))).prodMk
      ((measurable_pi_apply i).comp
        (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply j))))

private lemma ruelleProdSliceEquiv_apply (N k : ℕ) (B : Fin (k + 1) → ℕ)
    (ω : RuelleProdState N (k + 1) B) (j : Fin (B 0)) :
    ruelleProdSliceEquiv N k B ω j =
      (((ω.1 j).1, fun i ↦ (ω.2 i j).1),
        ((ω.1 j).2, fun i ↦ (ω.2 i j).2)) := rfl

private lemma sfinite_of_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : SFinite μ := inferInstance

private lemma prob_prod_of_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (μ.prod ν) := inferInstance

private lemma prob_pi_of_prob {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (Measure.pi μ) := inferInstance

private lemma measurePreserving_id_prod_aux {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure α} {ν₁ : Measure β} {ν₂ : Measure γ} {f : β → γ}
    [SFinite μ] [SFinite ν₁]
    (hf : MeasurePreserving f ν₁ ν₂) :
    MeasurePreserving (Prod.map id f) (μ.prod ν₁) (μ.prod ν₂) :=
  (MeasurePreserving.id μ).prod hf

private lemma measurePreserving_ruelleProdSliceEquiv (N k : ℕ) (B : Fin (k + 1) → ℕ) :
    MeasurePreserving (ruelleProdSliceEquiv N k B) (ruelleProdMeasure N (k + 1) B)
      (Measure.pi fun _ : Fin (B 0) ↦
        (unitIntervalMeasure.prod (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1)).prod
          (ruelleProdMeasure N k (B ∘ Fin.succ))) := by
  let B' := B ∘ Fin.succ
  let νX : Measure (ℝ × RuelleGaussState k B') :=
    (gaussianReal 0 1).prod (ruelleGaussMeasure k B')
  let μW' := ruelleWeightMeasure k B'
  let μG' := ruelleGaussMeasure k B'
  let μGvec := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
  let μG'vec := Measure.pi fun _ : Fin N ↦ μG'
  have hpW : IsProbabilityMeasure (ruelleWeightMeasure (k + 1) B) :=
    instIsProbabilityMeasureRuelleWeightMeasure (k + 1) B
  have hpG' : IsProbabilityMeasure μG' := instIsProbabilityMeasureRuelleGaussMeasure k B'
  have hpG : IsProbabilityMeasure (Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure (k + 1) B) :=
    @prob_pi_of_prob (Fin N) _ _ _ _
      (fun _ ↦ instIsProbabilityMeasureRuelleGaussMeasure (k + 1) B)
  have hpνX : IsProbabilityMeasure νX :=
    @prob_prod_of_prob _ _ _ _ (gaussianReal 0 1) μG' inferInstance hpG'
  have hp1 : IsProbabilityMeasure
      (Measure.pi fun _ : Fin (B 0) ↦ Measure.pi fun _ : Fin N ↦ νX) :=
    @prob_pi_of_prob (Fin (B 0)) _ _ _ _ fun _ ↦ @prob_pi_of_prob (Fin N) _ _ _ _ fun _ ↦ hpνX
  have hsfW : SFinite (ruelleWeightMeasure (k + 1) B) := @sfinite_of_prob _ _ _ hpW
  have hsfG : SFinite (Measure.pi fun _ : Fin N ↦ ruelleGaussMeasure (k + 1) B) :=
    @sfinite_of_prob _ _ _ hpG
  have hsf1 : SFinite (Measure.pi fun _ : Fin (B 0) ↦ Measure.pi fun _ : Fin N ↦ νX) :=
    @sfinite_of_prob _ _ _ hp1
  have h1 : MeasurePreserving
      ((MeasurableEquiv.refl (RuelleWeightState (k + 1) B)).prodCongr
        (piSwapEquiv N (B 0) (ℝ × RuelleGaussState k B')))
      (ruelleProdMeasure N (k + 1) B)
      ((ruelleWeightMeasure (k + 1) B).prod
        (Measure.pi fun _ : Fin (B 0) ↦ Measure.pi fun _ : Fin N ↦ νX)) :=
    @measurePreserving_id_prod_aux _ _ _ _ _ _ _ _ _ _ hsfW hsfG
      (measurePreserving_piSwapEquiv (B 0) νX N)
  have h2 : MeasurePreserving
      ((MeasurableEquiv.refl (RuelleWeightState (k + 1) B)).prodCongr
        (MeasurableEquiv.piCongrRight fun _ : Fin (B 0) ↦
          MeasurableEquiv.arrowProdEquivProdArrow ℝ (RuelleGaussState k B') (Fin N)))
      ((ruelleWeightMeasure (k + 1) B).prod
        (Measure.pi fun _ : Fin (B 0) ↦ Measure.pi fun _ : Fin N ↦ νX))
      ((ruelleWeightMeasure (k + 1) B).prod
        (Measure.pi fun _ : Fin (B 0) ↦ μGvec.prod μG'vec)) :=
    @measurePreserving_id_prod_aux _ _ _ _ _ _ _ _ _ _ hsfW hsf1
      (measurePreserving_pi _ _ fun _ ↦
        measurePreserving_arrowProdEquivProdArrow ℝ (RuelleGaussState k B') (Fin N)
          (fun _ ↦ gaussianReal 0 1) (fun _ ↦ μG'))
  have h3 := (measurePreserving_arrowProdEquivProdArrow
      (ℝ × RuelleWeightState k B')
      ((Fin N → ℝ) × (Fin N → RuelleGaussState k B')) (Fin (B 0))
      (fun _ ↦ unitIntervalMeasure.prod μW') (fun _ ↦ μGvec.prod μG'vec)).symm
  have h4 := measurePreserving_pi
      (fun _ : Fin (B 0) ↦ (unitIntervalMeasure.prod μW').prod (μGvec.prod μG'vec))
      (fun _ : Fin (B 0) ↦ (unitIntervalMeasure.prod μGvec).prod (μW'.prod μG'vec))
      (fun _ ↦ measurePreserving_shuffle4Equiv unitIntervalMeasure μW' μGvec μG'vec)
  refine (((h4.comp h3).comp h2).comp h1).congr
    (ruelleProdSliceEquiv N k B).measurable (ae_of_all _ fun ω ↦ ?_)
  rfl

end RuelleProdMeasureSplit

/-! ### `cascadeExpVec` and its exact factorization -/

section CascadeExpVec

/-- Recursive limiting cascade value in `N` dimensions for leaf function `G`. -/
noncomputable def cascadeExpVec (N : ℕ) :
    {k : ℕ} → (m a : Fin k → ℝ) → (G : ℝ → ℝ) → (Fin N → ℝ) → ℝ
  | 0, _, _, G, x => ∏ i : Fin N, G (x i)
  | _ + 1, m, a, G, x =>
    (∫ z : Fin N → ℝ,
      (cascadeExpVec N (fun r ↦ m r.succ) (fun r ↦ a r.succ) G
        (fun i ↦ x i + a 0 * z i)) ^ (m 0)
      ∂(Measure.pi fun _ : Fin N ↦ gaussianReal 0 1)) ^ (1 / m 0)

@[simp]
lemma cascadeExpVec_zero (N : ℕ) (m a : Fin 0 → ℝ) (G : ℝ → ℝ) (x : Fin N → ℝ) :
    cascadeExpVec N m a G x = ∏ i : Fin N, G (x i) := rfl

@[simp]
lemma cascadeExpVec_succ (N : ℕ) {k : ℕ} (m a : Fin (k + 1) → ℝ) (G : ℝ → ℝ)
    (x : Fin N → ℝ) :
    cascadeExpVec N m a G x =
      (∫ z : Fin N → ℝ,
        (cascadeExpVec N (fun r ↦ m r.succ) (fun r ↦ a r.succ) G
          (fun i ↦ x i + a 0 * z i)) ^ (m 0)
        ∂(Measure.pi fun _ : Fin N ↦ gaussianReal 0 1)) ^ (1 / m 0) := rfl

private lemma integrable_exp_abs_mul_gaussianReal'' (c : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (c * |z|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal |c|).add
    (integrable_exp_mul_gaussianReal (-|c|))).mono'
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 : c * |z| ≤ |c| * |z| := mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg z)
  have h2 : Real.exp (|c| * |z|) ≤ Real.exp (|c| * z) + Real.exp (-|c| * z) := by
    rcases le_or_gt 0 z with hz | hz
    · rw [abs_of_nonneg hz]; linarith [Real.exp_pos (-|c| * z)]
    · rw [abs_of_neg hz, mul_neg, ← neg_mul]; linarith [Real.exp_pos (|c| * z)]
  exact (Real.exp_le_exp.mpr h1).trans h2

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (p : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow ha0 (Finset.prod_nonneg hs0), ih hs0]

lemma cascadeExpVec_eq_prod :
    ∀ {k : ℕ} (N : ℕ) (m a : Fin k → ℝ) {G : ℝ → ℝ} {A C : ℝ},
      (∀ r : Fin k, 0 < m r ∧ m r ≤ 1) → AdmissibleLeaf G A C → ∀ x : Fin N → ℝ,
      cascadeExpVec N m a G x = ∏ i : Fin N, cascadeExp m a G (x i)
  | 0, N, _, _, _, _, _, _, _, x => rfl
  | k + 1, N, m, a, G, A, C, hm, hG, x => by
    let m' : Fin k → ℝ := fun r ↦ m r.succ
    let a' : Fin k → ℝ := fun r ↦ a r.succ
    have hm0 : 0 < m 0 := (hm 0).1
    have hm' : ∀ r : Fin k, 0 < m' r ∧ m' r ≤ 1 := fun r ↦ hm r.succ
    obtain ⟨A', hφ⟩ := admissibleLeaf_cascadeExp m' a' G hm' hG
    set φ := cascadeExp m' a' G
    have hsub (z : Fin N → ℝ) :
        cascadeExpVec N m' a' G (fun i ↦ x i + a 0 * z i) =
          ∏ i : Fin N, φ (x i + a 0 * z i) :=
      cascadeExpVec_eq_prod N m' a' hm' hG (fun i ↦ x i + a 0 * z i)
    have hrpow_prod (z : Fin N → ℝ) :
        (∏ i : Fin N, φ (x i + a 0 * z i)) ^ (m 0) =
          ∏ i : Fin N, φ (x i + a 0 * z i) ^ (m 0) :=
      finset_prod_rpow Finset.univ _ (m 0) (fun i _ ↦ (admissibleLeaf_pos hφ _).le)
    rw [cascadeExpVec_succ]
    have hsub' (z : Fin N → ℝ) :
        cascadeExpVec N (fun r ↦ m r.succ) (fun r ↦ a r.succ) G (fun i ↦ x i + a 0 * z i) =
          ∏ i : Fin N, φ (x i + a 0 * z i) := hsub z
    simp_rw [hsub', hrpow_prod]
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun i (zi : ℝ) ↦ φ (x i + a 0 * zi) ^ (m 0))]
    rw [finset_prod_rpow Finset.univ _ (1 / m 0) fun i _ ↦
      integral_nonneg fun zi ↦ Real.rpow_nonneg (admissibleLeaf_pos hφ _).le _]
    rfl

end CascadeExpVec

/-! ### Uniform small-`t` and large-`t` Laplace bounds for `ruelleTreeZProd` -/

section ProdLaplaceBounds

lemma integrable_ruelleTreeZProd_exp_neg {N k : ℕ} (m a : Fin k → ℝ)
    (B : Fin k → ℕ) {G : ℝ → ℝ} (hG_cont : Continuous G) (hG_pos : ∀ y, 0 < G y)
    (hB : PosBranching B) (x : Fin N → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω : RuelleProdState N k B ↦
        Real.exp (-t * ruelleTreeZProd N m a B G x ω.1 ω.2))
      (ruelleProdMeasure N k B) := by
  refine Integrable.of_bound
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
      (measurable_ruelleTreeZProd N m a B hG_cont x)).aestronglyMeasurable 1 ?_
  filter_upwards [ae_ruelleTreeZProd_pos N m a B hG_pos hB x] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  nlinarith

lemma integrable_ruelleTreeZProd_exp_neg_child {N k : ℕ} (m a : Fin (k + 1) → ℝ)
    (B : Fin (k + 1) → ℕ) {G : ℝ → ℝ} (hG_cont : Continuous G) (hG_pos : ∀ y, 0 < G y)
    (hB : PosBranching B) (x : Fin N → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun p : (ℝ × (Fin N → ℝ)) × RuelleProdState N k (B ∘ Fin.succ) ↦
        Real.exp (-t * paretoWeight (m 0) (B 0) p.1.1 *
          ruelleTreeZProd N (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
            (fun i ↦ x i + a 0 * p.1.2 i) p.2.1 p.2.2))
      ((unitIntervalMeasure.prod (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1)).prod
        (ruelleProdMeasure N k (B ∘ Fin.succ))) := by
  let μG := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
  let μ₀ := (unitIntervalMeasure.prod μG).prod (ruelleProdMeasure N k (B ∘ Fin.succ))
  have hsub := measurable_ruelleTreeZProd_pair N
    (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) hG_cont
  have hw : Measurable (fun p : (ℝ × (Fin N → ℝ)) × RuelleProdState N k (B ∘ Fin.succ) ↦
      paretoWeight (m 0) (B 0) p.1.1) :=
    (measurable_const.mul (measurable_fst.comp measurable_fst)).pow_const (-1 / m 0)
  have harg : Measurable
      (fun p : (ℝ × (Fin N → ℝ)) × RuelleProdState N k (B ∘ Fin.succ) ↦
        ((fun i : Fin N ↦ x i + a 0 * p.1.2 i), p.2)) := by
    refine (measurable_pi_iff.mpr fun i ↦ ?_).prodMk measurable_snd
    exact measurable_const.add
      (measurable_const.mul ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)))
  have hmeas : Measurable
      (fun p : (ℝ × (Fin N → ℝ)) × RuelleProdState N k (B ∘ Fin.succ) ↦
        Real.exp (-t * paretoWeight (m 0) (B 0) p.1.1 *
          ruelleTreeZProd N (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
            (fun i ↦ x i + a 0 * p.1.2 i) p.2.1 p.2.2)) :=
    Real.measurable_exp.comp ((measurable_const.mul hw).mul (hsub.comp harg))
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
  have h1 : ∀ᵐ p ∂μ₀, p.1.1 ∈ Set.Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo))
  have h2 : ∀ᵐ p ∂μ₀, RuelleProdGood p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_ruelleProdGood N (B ∘ Fin.succ))
  filter_upwards [h1, h2] with p hp1 hp2
  have hw_pos : 0 < paretoWeight (m 0) (B 0) p.1.1 := paretoWeight_pos (hB 0) hp1.1
  have hz_pos := ruelleTreeZProd_pos_of_good N (fun r ↦ m r.succ) (fun r ↦ a r.succ)
    (B ∘ Fin.succ) hG_pos (posBranching_succ hB) (fun i ↦ x i + a 0 * p.1.2 i) hp2 p.2.2
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  nlinarith [mul_pos hw_pos hz_pos]

private lemma ruelleProd_exp_neg_succ_prod_eq {N k : ℕ} (m a : Fin (k + 1) → ℝ)
    (B : Fin (k + 1) → ℕ) (G : ℝ → ℝ) (x : Fin N → ℝ) (t : ℝ) :
    (∫ ω : RuelleProdState N (k + 1) B,
        Real.exp (-t * ruelleTreeZProd N m a B G x ω.1 ω.2) ∂ruelleProdMeasure N (k + 1) B) =
      (∫ p : (ℝ × (Fin N → ℝ)) × RuelleProdState N k (B ∘ Fin.succ),
          Real.exp (-t * paretoWeight (m 0) (B 0) p.1.1 *
            ruelleTreeZProd N (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
              (fun i ↦ x i + a 0 * p.1.2 i) p.2.1 p.2.2)
          ∂((unitIntervalMeasure.prod (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1)).prod
            (ruelleProdMeasure N k (B ∘ Fin.succ)))) ^ (B 0) := by
  let μ₀ := (unitIntervalMeasure.prod (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1)).prod
    (ruelleProdMeasure N k (B ∘ Fin.succ))
  let f : ((ℝ × (Fin N → ℝ)) × RuelleProdState N k (B ∘ Fin.succ)) → ℝ := fun p ↦
    Real.exp (-t * paretoWeight (m 0) (B 0) p.1.1 *
      ruelleTreeZProd N (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
        (fun i ↦ x i + a 0 * p.1.2 i) p.2.1 p.2.2)
  have hmp := measurePreserving_ruelleProdSliceEquiv N k B
  have hrew : (fun ω : RuelleProdState N (k + 1) B ↦
        Real.exp (-t * ruelleTreeZProd N m a B G x ω.1 ω.2)) =
      fun ω ↦ ∏ j : Fin (B 0), f (ruelleProdSliceEquiv N k B ω j) := by
    ext ω
    dsimp only [ruelleTreeZProd, f]
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [ruelleProdSliceEquiv_apply]
    congr 1; ring
  rw [hrew]
  change ∫ ω : RuelleProdState N (k + 1) B,
      (fun ψ : Fin (B 0) → _ ↦ ∏ j : Fin (B 0), f (ψ j)) (ruelleProdSliceEquiv N k B ω)
      ∂ruelleProdMeasure N (k + 1) B = _
  rw [hmp.integral_comp' (g := fun ψ : Fin (B 0) → _ ↦ ∏ j : Fin (B 0), f (ψ j))]
  rw [MeasureTheory.integral_fin_nat_prod_eq_prod (fun (_ : Fin (B 0)) ↦ f)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

lemma ruelleProd_exp_neg_succ_eq {N k : ℕ} (m a : Fin (k + 1) → ℝ) (B : Fin (k + 1) → ℕ)
    {G : ℝ → ℝ} (hG_cont : Continuous G) (hG_pos : ∀ y, 0 < G y) (hB : PosBranching B)
    (x : Fin N → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω : RuelleProdState N (k + 1) B,
        Real.exp (-t * ruelleTreeZProd N m a B G x ω.1 ω.2) ∂ruelleProdMeasure N (k + 1) B) =
      (∫ u : ℝ, ∫ z : Fin N → ℝ, ∫ ω' : RuelleProdState N k (B ∘ Fin.succ),
          Real.exp (-t * paretoWeight (m 0) (B 0) u *
            ruelleTreeZProd N (fun r ↦ m r.succ) (fun r ↦ a r.succ) (B ∘ Fin.succ) G
              (fun i ↦ x i + a 0 * z i) ω'.1 ω'.2)
          ∂ruelleProdMeasure N k (B ∘ Fin.succ)
          ∂(Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) ∂unitIntervalMeasure) ^ (B 0) := by
  rw [ruelleProd_exp_neg_succ_prod_eq]
  congr 1
  let μG := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
  let B' := B ∘ Fin.succ
  let m' : Fin k → ℝ := fun r ↦ m r.succ
  let a' : Fin k → ℝ := fun r ↦ a r.succ
  let F : ℝ × (Fin N → ℝ) × RuelleProdState N k B' → ℝ := fun q ↦
    Real.exp (-t * paretoWeight (m 0) (B 0) q.1 *
      ruelleTreeZProd N m' a' B' G (fun i ↦ x i + a 0 * q.2.1 i) q.2.2.1 q.2.2.2)
  have hf_int := integrable_ruelleTreeZProd_exp_neg_child m a B hG_cont hG_pos hB x ht
  let e := MeasurableEquiv.prodAssoc
    (α := ℝ) (β := Fin N → ℝ) (γ := RuelleProdState N k B')
  have hmp := measurePreserving_prodAssoc unitIntervalMeasure μG (ruelleProdMeasure N k B')
  have hF_int : Integrable F (unitIntervalMeasure.prod (μG.prod (ruelleProdMeasure N k B'))) := by
    refine (hmp.integrable_comp_emb e.measurableEmbedding).mp ?_
    exact hf_int.congr (ae_of_all _ fun q ↦ by rcases q with ⟨⟨_, _⟩, _⟩; rfl)
  have hlhs :
      (∫ p : (ℝ × (Fin N → ℝ)) × RuelleProdState N k B',
        Real.exp (-t * paretoWeight (m 0) (B 0) p.1.1 *
          ruelleTreeZProd N m' a' B' G (fun i ↦ x i + a 0 * p.1.2 i) p.2.1 p.2.2)
        ∂((unitIntervalMeasure.prod μG).prod (ruelleProdMeasure N k B'))) =
      ∫ q : ℝ × (Fin N → ℝ) × RuelleProdState N k B',
        F q ∂(unitIntervalMeasure.prod (μG.prod (ruelleProdMeasure N k B'))) := by
    rw [← hmp.integral_comp' (g := F)]
    rfl
  rw [hlhs, integral_prod _ hF_int]
  refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
  have hw_pos : 0 < paretoWeight (m 0) (B 0) u := paretoWeight_pos (hB 0) hu.1
  have hsub := measurable_ruelleTreeZProd_pair N m' a' B' hG_cont
  have harg : Measurable (fun p : (Fin N → ℝ) × RuelleProdState N k B' ↦
      ((fun i : Fin N ↦ x i + a 0 * p.1 i), p.2)) := by
    refine (measurable_pi_iff.mpr fun i ↦ ?_).prodMk measurable_snd
    exact measurable_const.add
      (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst))
  have hu_meas : Measurable (fun p : (Fin N → ℝ) × RuelleProdState N k B' ↦
      Real.exp (-t * paretoWeight (m 0) (B 0) u *
        ruelleTreeZProd N m' a' B' G (fun i ↦ x i + a 0 * p.1 i) p.2.1 p.2.2)) :=
    Real.measurable_exp.comp (measurable_const.mul (hsub.comp harg))
  have hu_int : Integrable (fun p : (Fin N → ℝ) × RuelleProdState N k B' ↦
      Real.exp (-t * paretoWeight (m 0) (B 0) u *
        ruelleTreeZProd N m' a' B' G (fun i ↦ x i + a 0 * p.1 i) p.2.1 p.2.2))
      (μG.prod (ruelleProdMeasure N k B')) := by
    refine Integrable.of_bound hu_meas.aestronglyMeasurable 1
      ((Measure.quasiMeasurePreserving_snd.ae (ae_ruelleProdGood N B')).mono fun p hp ↦ ?_)
    have hz := ruelleTreeZProd_pos_of_good N m' a' B' hG_pos (posBranching_succ hB)
      (fun i ↦ x i + a 0 * p.1 i) hp p.2.2
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [mul_pos hw_pos hz]
  exact integral_prod _ hu_int

lemma integral_const_ruelleProd (N : ℕ) {k : ℕ} (B : Fin k → ℕ) (c : ℝ) :
    ∫ _ : RuelleProdState N k B, c ∂ruelleProdMeasure N k B = c := by
  rw [integral_const, probReal_univ, one_smul]

lemma integrable_const_ruelleProd (N : ℕ) {k : ℕ} (B : Fin k → ℕ) (c : ℝ) :
    Integrable (fun _ : RuelleProdState N k B ↦ c) (ruelleProdMeasure N k B) :=
  integrable_const c

lemma prod_exp_abs_integrable (N : ℕ) (c : ℝ) :
    Integrable (fun z : Fin N → ℝ ↦ Real.exp (c * ∑ i : Fin N, |z i|))
      (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) := by
  have heq : (fun z : Fin N → ℝ ↦ Real.exp (c * ∑ i : Fin N, |z i|)) =
      fun z ↦ ∏ i : Fin N, Real.exp (c * |z i|) := by
    ext z; rw [Finset.mul_sum, Real.exp_sum]
  rw [heq]
  exact Integrable.fintype_prod (μ := fun _ : Fin N ↦ gaussianReal 0 1)
    fun _ ↦ integrable_exp_abs_mul_gaussianReal'' c

theorem ruelleProd_one_sub_exp_le (N : ℕ) :
    ∀ {k : ℕ} (m a : Fin k → ℝ) {G : ℝ → ℝ} {A C : ℝ},
      StrictRuelleWeights m → AdmissibleLeaf G A C →
      ∃ D₀ ≥ 0, ∀ (B : Fin k → ℕ), PosBranching B →
        ∀ (x : Fin N → ℝ) {t : ℝ}, 0 ≤ t →
        ∫ ω : RuelleProdState N k B,
            (1 - Real.exp (-t * ruelleTreeZProd N m a B G x ω.1 ω.2))
          ∂ruelleProdMeasure N k B ≤
          D₀ * Real.exp (C * ∑ i : Fin N, |x i|) * t ^ topWeight k m
  | 0, m, a, G, A, C, _, hG =>
    ⟨Real.exp ((N : ℝ) * A), (Real.exp_pos _).le, fun B _ x t ht ↦ by
      have hGpos (i : Fin N) : 0 < G (x i) := admissibleLeaf_pos hG (x i)
      have hprod_le :
          (∏ i : Fin N, G (x i)) ≤ Real.exp ((N : ℝ) * A + C * ∑ i : Fin N, |x i|) := by
        calc ∏ i : Fin N, G (x i)
            ≤ ∏ i : Fin N, Real.exp (A + C * |x i|) :=
              Finset.prod_le_prod₀ (fun i _ ↦ (hGpos i).le) fun i _ ↦ (hG.2.2 (x i)).2
          _ = Real.exp (∑ i : Fin N, (A + C * |x i|)) := (Real.exp_sum _ _).symm
          _ = Real.exp ((N : ℝ) * A + C * ∑ i : Fin N, |x i|) := by
              congr 1; rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
      have h1 : (∫ ω : RuelleProdState N 0 B,
            (1 - Real.exp (-t * ruelleTreeZProd N m a B G x ω.1 ω.2))
            ∂ruelleProdMeasure N 0 B) =
          1 - Real.exp (-t * ∏ i : Fin N, G (x i)) := by
        simp_rw [ruelleTreeZProd_zero]
        rw [integral_const_ruelleProd]
      rw [h1, topWeight_zero m, Real.rpow_one]
      have h2 : 1 - Real.exp (-t * ∏ i : Fin N, G (x i)) ≤ t * ∏ i : Fin N, G (x i) := by
        linarith [Real.add_one_le_exp (-t * ∏ i : Fin N, G (x i))]
      have h3 : t * (∏ i : Fin N, G (x i)) ≤
          Real.exp ((N : ℝ) * A) * Real.exp (C * ∑ i : Fin N, |x i|) * t := by
        rw [Real.exp_add] at hprod_le
        nlinarith [Real.exp_pos ((N : ℝ) * A), Real.exp_pos (C * ∑ i : Fin N, |x i|)]
      exact h2.trans h3⟩
  | k + 1, m, a, G, A, C, hm, hG => by
    let m' : Fin k → ℝ := fun r ↦ m r.succ
    let a' : Fin k → ℝ := fun r ↦ a r.succ
    have hm' : StrictRuelleWeights m' := strictRuelleWeights_succ hm
    obtain ⟨D_sub, hD_sub_nn, hsub⟩ := ruelleProd_one_sub_exp_le N m' a' hm' hG
    have hm0 : 0 < m 0 := (hm.1 0).1
    have hm0_lt_one : m 0 < 1 := (hm.1 0).2
    have hm0_lt_top : m 0 < topWeight k m' := by
      cases k with
      | zero => simpa using hm0_lt_one
      | succ _ => exact hm.2 (Fin.succ_pos 0)
    set C_pow := (paretoPowConst (m 0))⁻¹ * (D_sub / (topWeight k m' - m 0) + 1 / m 0)
    have hC_pow_nn : 0 ≤ C_pow := by
      have hp := paretoPowConst_pos hm0 hm0_lt_one
      have hd : 0 < topWeight k m' - m 0 := sub_pos.mpr hm0_lt_top
      positivity
    let μG := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
    set I_z := ∫ z : Fin N → ℝ, Real.exp (C * |a 0| * ∑ i : Fin N, |z i|) ∂μG
    have hIz_nn : 0 ≤ I_z := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    refine ⟨Real.Gamma (1 - m 0) * C_pow * I_z,
      mul_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (sub_pos.mpr hm0_lt_one)).le hC_pow_nn)
        hIz_nn, fun B hB x t ht ↦ ?_⟩
    let B' := B ∘ Fin.succ
    have hB' : PosBranching B' := posBranching_succ hB
    have hrpow_bound (y : Fin N → ℝ) :
        Integrable (fun ω' : RuelleProdState N k B' ↦
          ruelleTreeZProd N m' a' B' G y ω'.1 ω'.2 ^ m 0) (ruelleProdMeasure N k B') ∧
          ∫ ω' : RuelleProdState N k B', ruelleTreeZProd N m' a' B' G y ω'.1 ω'.2 ^ m 0
            ∂ruelleProdMeasure N k B' ≤ C_pow * Real.exp (C * ∑ i : Fin N, |y i|) := by
      let μ₁ := ruelleProdMeasure N k B'
      let μ₂ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
      let F : RuelleProdState N k B' × ℝ → ℝ := fun q ↦
        q.2 ^ (-m 0 - 1) * (1 - Real.exp (-q.2 * ruelleTreeZProd N m' a' B' G y q.1.1 q.1.2))
      have hF_meas : Measurable F :=
        (measurable_snd.pow_const (-m 0 - 1)).mul
          (measurable_const.sub (Real.measurable_exp.comp
            ((measurable_snd.neg).mul ((measurable_ruelleTreeZProd N m' a' B' hG.1 y).comp
              measurable_fst))))
      have h1_ioc : IntegrableOn (fun s : ℝ ↦ (D_sub * Real.exp (C * ∑ i : Fin N, |y i|)) *
          s ^ (topWeight k m' - m 0 - 1)) (Set.Ioc 0 1) volume :=
        (intervalIntegral.intervalIntegrable_rpow'
          (by linarith : -1 < topWeight k m' - m 0 - 1)).1.const_mul _
      have h2_ioi : IntegrableOn (fun s : ℝ ↦ s ^ (-m 0 - 1)) (Set.Ioi 1) volume :=
        integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
      have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
        ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
        · intro hs; exact (le_or_gt s 1).imp (fun h ↦ ⟨hs, h⟩) fun h ↦ h
        · rintro (⟨hs, _⟩ | hs)
          · exact hs
          · linarith
      have hint_ioc : IntegrableOn (fun s : ℝ ↦
          if s ≤ 1 then (D_sub * Real.exp (C * ∑ i : Fin N, |y i|)) *
            s ^ (topWeight k m' - m 0 - 1)
          else s ^ (-m 0 - 1)) (Set.Ioc 0 1) volume :=
        h1_ioc.congr_fun (fun s hs ↦ by dsimp only; simp [hs.2]) measurableSet_Ioc
      have hint_ioi : IntegrableOn (fun s : ℝ ↦
          if s ≤ 1 then (D_sub * Real.exp (C * ∑ i : Fin N, |y i|)) *
            s ^ (topWeight k m' - m 0 - 1)
          else s ^ (-m 0 - 1)) (Set.Ioi 1) volume :=
        h2_ioi.congr_fun (fun s hs ↦ by dsimp only; simp [not_le.mpr hs]) measurableSet_Ioi
      have hbound_int : IntegrableOn (fun s : ℝ ↦
          if s ≤ 1 then (D_sub * Real.exp (C * ∑ i : Fin N, |y i|)) *
            s ^ (topWeight k m' - m 0 - 1)
          else s ^ (-m 0 - 1)) (Set.Ioi (0 : ℝ)) volume := by
        rw [hsplit]; exact hint_ioc.union hint_ioi
      have hbound_val : ∫ s in Set.Ioi (0 : ℝ),
          (if s ≤ 1 then (D_sub * Real.exp (C * ∑ i : Fin N, |y i|)) *
            s ^ (topWeight k m' - m 0 - 1)
           else s ^ (-m 0 - 1)) =
          D_sub * Real.exp (C * ∑ i : Fin N, |y i|) / (topWeight k m' - m 0) + 1 / m 0 := by
        have hI1 : ∫ s in Set.Ioc (0 : ℝ) 1,
            (D_sub * Real.exp (C * ∑ i : Fin N, |y i|)) * s ^ (topWeight k m' - m 0 - 1) =
            D_sub * Real.exp (C * ∑ i : Fin N, |y i|) / (topWeight k m' - m 0) := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
            _root_.integral_rpow (Or.inl (by linarith))]
          have hne : topWeight k m' - m 0 ≠ 0 := (sub_pos.mpr hm0_lt_top).ne'
          have hex : topWeight k m' - m 0 - 1 + 1 = topWeight k m' - m 0 := by ring
          rw [hex, Real.one_rpow, Real.zero_rpow hne]; ring
        have hI2 : ∫ s in Set.Ioi (1 : ℝ), s ^ (-m 0 - 1) = 1 / m 0 := by
          have := integral_Ioi_rpow_of_lt (a := -m 0 - 1) (c := 1) (by linarith) zero_lt_one
          rw [this, Real.one_rpow]; have hne : m 0 ≠ 0 := hm0.ne'; field_simp [hne]; ring
        have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
          Set.disjoint_left.mpr fun s hs1 hs2 ↦ by linarith [hs1.2, Set.mem_Ioi.mp hs2]
        have hc1 : ∫ s in Set.Ioc (0 : ℝ) 1,
            (if s ≤ 1 then (D_sub * Real.exp (C * ∑ i : Fin N, |y i|)) *
              s ^ (topWeight k m' - m 0 - 1)
             else s ^ (-m 0 - 1)) =
            ∫ s in Set.Ioc (0 : ℝ) 1,
              (D_sub * Real.exp (C * ∑ i : Fin N, |y i|)) * s ^ (topWeight k m' - m 0 - 1) :=
          setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp [hs.2]
        have hc2 : ∫ s in Set.Ioi (1 : ℝ),
            (if s ≤ 1 then (D_sub * Real.exp (C * ∑ i : Fin N, |y i|)) *
              s ^ (topWeight k m' - m 0 - 1)
             else s ^ (-m 0 - 1)) =
            ∫ s in Set.Ioi (1 : ℝ), s ^ (-m 0 - 1) :=
          setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by simp [not_le.mpr hs]
        rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint_ioc hint_ioi,
          hc1, hc2, hI1, hI2]
      have hF_lint : ∫⁻ q, ‖F q‖ₑ ∂(μ₁.prod μ₂) < ⊤ := by
        rw [lintegral_prod_symm (fun q ↦ ‖F q‖ₑ) hF_meas.eNorm.aemeasurable]
        have hinner_le : ∀ s ∈ Set.Ioi (0 : ℝ),
            ∫⁻ ω', ‖F (ω', s)‖ₑ ∂μ₁ ≤ ENNReal.ofReal (if s ≤ 1 then
              (D_sub * Real.exp (C * ∑ i : Fin N, |y i|)) * s ^ (topWeight k m' - m 0 - 1)
              else s ^ (-m 0 - 1)) := by
          intro s hs
          have hs0 : 0 < s := hs
          have hnn : ∀ᵐ ω' ∂μ₁, 0 ≤ F (ω', s) := by
            filter_upwards [ae_ruelleTreeZProd_pos N m' a' B' (admissibleLeaf_pos hG) hB' y] with
              ω' hω'
            have hexp : Real.exp (-s * ruelleTreeZProd N m' a' B' G y ω'.1 ω'.2) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith)
            exact mul_nonneg (Real.rpow_nonneg hs0.le _) (sub_nonneg.mpr hexp)
          have hint_s : Integrable (fun ω' ↦ F (ω', s)) μ₁ := by
            have h1 := integrable_ruelleTreeZProd_exp_neg m' a' B' hG.1
              (admissibleLeaf_pos hG) hB' y hs0.le
            have heq : (fun ω' ↦ F (ω', s)) = fun ω' ↦ s ^ (-m 0 - 1) *
                (1 - Real.exp (-s * ruelleTreeZProd N m' a' B' G y ω'.1 ω'.2)) := rfl
            rw [heq]
            exact ((integrable_const_ruelleProd N B' 1).sub h1).const_mul _
          have hnorm : ∫⁻ ω', ‖F (ω', s)‖ₑ ∂μ₁ =
              ENNReal.ofReal (∫ ω', F (ω', s) ∂μ₁) := by
            have hcongr : (fun ω' ↦ ‖F (ω', s)‖ₑ) =ᵐ[μ₁]
                fun ω' ↦ ENNReal.ofReal (F (ω', s)) :=
              hnn.mono fun ω' hω' ↦ by
                dsimp only
                rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hω']
            rw [lintegral_congr_ae hcongr, ofReal_integral_eq_lintegral_ofReal hint_s hnn]
          rw [hnorm]
          refine ENNReal.ofReal_le_ofReal ?_
          have hFs : ∫ ω', F (ω', s) ∂μ₁ =
              s ^ (-m 0 - 1) * ∫ ω',
                (1 - Real.exp (-s * ruelleTreeZProd N m' a' B' G y ω'.1 ω'.2)) ∂μ₁ := by
            dsimp only [F]; rw [← integral_const_mul]
          rw [hFs]
          by_cases hs1 : s ≤ 1
          · simp only [hs1, ↓reduceIte]
            have hsub_s := hsub B' hB' y hs0.le
            have hrp : s ^ (-m 0 - 1) * s ^ topWeight k m' = s ^ (topWeight k m' - m 0 - 1) := by
              rw [← Real.rpow_add hs0]; congr 1; ring
            calc s ^ (-m 0 - 1) *
                  ∫ ω', (1 - Real.exp (-s * ruelleTreeZProd N m' a' B' G y ω'.1 ω'.2)) ∂μ₁
                ≤ s ^ (-m 0 - 1) *
                    (D_sub * Real.exp (C * ∑ i : Fin N, |y i|) * s ^ topWeight k m') :=
                  mul_le_mul_of_nonneg_left hsub_s (Real.rpow_nonneg hs0.le _)
              _ = (D_sub * Real.exp (C * ∑ i : Fin N, |y i|)) *
                    (s ^ (-m 0 - 1) * s ^ topWeight k m') := by ring
              _ = (D_sub * Real.exp (C * ∑ i : Fin N, |y i|)) *
                    s ^ (topWeight k m' - m 0 - 1) := by rw [hrp]
          · simp only [hs1, ↓reduceIte]
            have hint1 : Integrable (fun ω' ↦
                1 - Real.exp (-s * ruelleTreeZProd N m' a' B' G y ω'.1 ω'.2)) μ₁ :=
              (integrable_const_ruelleProd N B' 1).sub
                (integrable_ruelleTreeZProd_exp_neg m' a' B' hG.1
                  (admissibleLeaf_pos hG) hB' y hs0.le)
            have hle1 : ∫ ω', (1 - Real.exp
                (-s * ruelleTreeZProd N m' a' B' G y ω'.1 ω'.2)) ∂μ₁ ≤ 1 := by
              refine (integral_mono_ae hint1
                (integrable_const_ruelleProd N B' 1) ?_).trans_eq ?_
              · filter_upwards with ω'
                linarith [Real.exp_pos (-s * ruelleTreeZProd N m' a' B' G y ω'.1 ω'.2)]
              · exact integral_const_ruelleProd N B' 1
            exact (mul_le_mul_of_nonneg_left hle1 (Real.rpow_nonneg hs0.le _)).trans_eq
              (mul_one _)
        have hmono : ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ ω', ‖F (ω', s)‖ₑ ∂μ₁ ≤
            ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (if s ≤ 1 then
              (D_sub * Real.exp (C * ∑ i : Fin N, |y i|)) * s ^ (topWeight k m' - m 0 - 1)
              else s ^ (-m 0 - 1)) :=
          lintegral_mono_ae (μ := volume.restrict (Set.Ioi 0))
            (ae_restrict_of_forall_mem measurableSet_Ioi hinner_le)
        have hfin : ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (if s ≤ 1 then
              (D_sub * Real.exp (C * ∑ i : Fin N, |y i|)) * s ^ (topWeight k m' - m 0 - 1)
              else s ^ (-m 0 - 1)) < ⊤ := by
          have hnn_b : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤
              if s ≤ 1 then (D_sub * Real.exp (C * ∑ i : Fin N, |y i|)) *
                s ^ (topWeight k m' - m 0 - 1)
              else s ^ (-m 0 - 1) := fun s hs ↦ by
            have hs0 : 0 < s := hs
            split_ifs
            · exact mul_nonneg (mul_nonneg hD_sub_nn (Real.exp_pos _).le)
                (Real.rpow_nonneg hs0.le _)
            · exact Real.rpow_nonneg hs0.le _
          rw [← ofReal_integral_eq_lintegral_ofReal hbound_int
            (ae_restrict_of_forall_mem measurableSet_Ioi hnn_b)]
          exact ENNReal.ofReal_lt_top
        exact hmono.trans_lt hfin
      have hF_int : Integrable F (μ₁.prod μ₂) := ⟨hF_meas.aestronglyMeasurable, hF_lint⟩
      have hleft :
          (fun ω' ↦ paretoPowConst (m 0) *
            ruelleTreeZProd N m' a' B' G y ω'.1 ω'.2 ^ m 0) =ᵐ[μ₁]
          fun ω' ↦ ∫ s, F (ω', s) ∂μ₂ := by
        filter_upwards [ae_ruelleTreeZProd_pos N m' a' B' (admissibleLeaf_pos hG) hB' y]
          with ω' hω'
        exact (integral_rpow_one_sub_exp hm0 hm0_lt_one hω'.le).symm
      have hint_pow :
          Integrable (fun ω' ↦ ruelleTreeZProd N m' a' B' G y ω'.1 ω'.2 ^ m 0) μ₁ := by
        have h1 := (hF_int.integral_prod_left).congr hleft.symm
          |>.const_mul (paretoPowConst (m 0))⁻¹
        refine h1.congr (ae_of_all _ fun ω' ↦ ?_)
        have hp := (paretoPowConst_pos hm0 hm0_lt_one).ne'
        field_simp [hp]
      refine ⟨hint_pow, ?_⟩
      have heq_pow : ∫ ω', ruelleTreeZProd N m' a' B' G y ω'.1 ω'.2 ^ m 0 ∂μ₁ =
          (paretoPowConst (m 0))⁻¹ * ∫ s in Set.Ioi (0 : ℝ),
            s ^ (-m 0 - 1) * ∫ ω',
              (1 - Real.exp (-s * ruelleTreeZProd N m' a' B' G y ω'.1 ω'.2)) ∂μ₁ := by
        calc ∫ ω', ruelleTreeZProd N m' a' B' G y ω'.1 ω'.2 ^ m 0 ∂μ₁
            = (paretoPowConst (m 0))⁻¹ * ∫ ω',
                paretoPowConst (m 0) *
                  ruelleTreeZProd N m' a' B' G y ω'.1 ω'.2 ^ m 0 ∂μ₁ := by
                rw [integral_const_mul]
                field_simp [(paretoPowConst_pos hm0 hm0_lt_one).ne']
          _ = (paretoPowConst (m 0))⁻¹ * ∫ ω', ∫ s, F (ω', s) ∂μ₂ ∂μ₁ := by
                rw [integral_congr_ae hleft]
          _ = (paretoPowConst (m 0))⁻¹ * ∫ s, ∫ ω', F (ω', s) ∂μ₁ ∂μ₂ := by
                rw [← integral_prod _ hF_int, integral_prod_symm _ hF_int]
          _ = _ := by
                congr 1
                refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
                dsimp only [F]
                exact integral_const_mul _ _
      rw [heq_pow]
      have hint_s : IntegrableOn (fun s : ℝ ↦ s ^ (-m 0 - 1) *
          ∫ ω', (1 - Real.exp (-s * ruelleTreeZProd N m' a' B' G y ω'.1 ω'.2)) ∂μ₁)
          (Set.Ioi 0) volume :=
        hF_int.integral_prod_right.congr
          (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ ↦ by
            dsimp only [F]; exact integral_const_mul _ _)
      have hmono_s : ∫ s in Set.Ioi (0 : ℝ), s ^ (-m 0 - 1) *
            ∫ ω', (1 - Real.exp (-s * ruelleTreeZProd N m' a' B' G y ω'.1 ω'.2)) ∂μ₁ ≤
          ∫ s in Set.Ioi (0 : ℝ), (if s ≤ 1 then
            (D_sub * Real.exp (C * ∑ i : Fin N, |y i|)) * s ^ (topWeight k m' - m 0 - 1)
            else s ^ (-m 0 - 1)) := by
        refine setIntegral_mono_on hint_s hbound_int measurableSet_Ioi fun s hs ↦ ?_
        have hs0 : 0 < s := hs
        split_ifs with hs1
        · have hle := mul_le_mul_of_nonneg_left (hsub B' hB' y hs0.le)
            (Real.rpow_nonneg hs0.le (-m 0 - 1))
          refine hle.trans_eq ?_
          have hpow : s ^ (-m 0 - 1) * s ^ topWeight k m' =
              s ^ (topWeight k m' - m 0 - 1) := by
            rw [← Real.rpow_add hs0]; ring_nf
          calc s ^ (-m 0 - 1) *
                (D_sub * Real.exp (C * ∑ i : Fin N, |y i|) * s ^ topWeight k m')
              = (D_sub * Real.exp (C * ∑ i : Fin N, |y i|)) *
                  (s ^ (-m 0 - 1) * s ^ topWeight k m') := by ring
            _ = (D_sub * Real.exp (C * ∑ i : Fin N, |y i|)) *
                  s ^ (topWeight k m' - m 0 - 1) := by rw [hpow]
        · have hint1 : Integrable
              (fun ω' ↦ 1 - Real.exp (-s * ruelleTreeZProd N m' a' B' G y ω'.1 ω'.2)) μ₁ :=
            (integrable_const_ruelleProd N B' 1).sub
              (integrable_ruelleTreeZProd_exp_neg m' a' B' hG.1 (admissibleLeaf_pos hG) hB' y
                hs0.le)
          have hle1 : ∫ ω',
              (1 - Real.exp (-s * ruelleTreeZProd N m' a' B' G y ω'.1 ω'.2)) ∂μ₁ ≤ 1 := by
            refine (integral_mono_ae hint1 (integrable_const_ruelleProd N B' 1) ?_).trans_eq ?_
            · filter_upwards with ω'
              linarith [Real.exp_pos (-s * ruelleTreeZProd N m' a' B' G y ω'.1 ω'.2)]
            · exact integral_const_ruelleProd N B' 1
          nlinarith [Real.rpow_nonneg hs0.le (-m 0 - 1)]
      have hexp_ge : 1 ≤ Real.exp (C * ∑ i : Fin N, |y i|) :=
        Real.one_le_exp (mul_nonneg hG.2.1 (Finset.sum_nonneg fun i _ ↦ abs_nonneg (y i)))
      calc (paretoPowConst (m 0))⁻¹ * ∫ s in Set.Ioi (0 : ℝ), s ^ (-m 0 - 1) *
            ∫ ω', (1 - Real.exp (-s * ruelleTreeZProd N m' a' B' G y ω'.1 ω'.2)) ∂μ₁
          ≤ (paretoPowConst (m 0))⁻¹ *
              (D_sub * Real.exp (C * ∑ i : Fin N, |y i|) / (topWeight k m' - m 0) + 1 / m 0) := by
            rw [← hbound_val]
            exact mul_le_mul_of_nonneg_left hmono_s
              (inv_nonneg.mpr (paretoPowConst_pos hm0 hm0_lt_one).le)
        _ ≤ C_pow * Real.exp (C * ∑ i : Fin N, |y i|) := by
            dsimp only [C_pow]
            have hle_e : 1 / m 0 ≤ (1 / m 0) * Real.exp (C * ∑ i : Fin N, |y i|) :=
              le_mul_of_one_le_right (by positivity) hexp_ge
            have hstep1 : (paretoPowConst (m 0))⁻¹ *
                (D_sub * Real.exp (C * ∑ i : Fin N, |y i|) / (topWeight k m' - m 0) + 1 / m 0) ≤
                (paretoPowConst (m 0))⁻¹ *
                  (D_sub * Real.exp (C * ∑ i : Fin N, |y i|) / (topWeight k m' - m 0) +
                    (1 / m 0) * Real.exp (C * ∑ i : Fin N, |y i|)) :=
              mul_le_mul_of_nonneg_left (by linarith)
                (inv_nonneg.mpr (paretoPowConst_pos hm0 hm0_lt_one).le)
            have hstep2 : (paretoPowConst (m 0))⁻¹ *
                (D_sub * Real.exp (C * ∑ i : Fin N, |y i|) / (topWeight k m' - m 0) +
                  (1 / m 0) * Real.exp (C * ∑ i : Fin N, |y i|)) =
                (paretoPowConst (m 0))⁻¹ * (D_sub / (topWeight k m' - m 0) + 1 / m 0) *
                  Real.exp (C * ∑ i : Fin N, |y i|) := by ring
            linarith
    let μ₂ : Measure ((Fin N → ℝ) × RuelleProdState N k B') :=
      μG.prod (ruelleProdMeasure N k B')
    let μ₀ : Measure (ℝ × (Fin N → ℝ) × RuelleProdState N k B') :=
      unitIntervalMeasure.prod μ₂
    let f : ℝ × (Fin N → ℝ) × RuelleProdState N k B' → ℝ := fun q ↦
      Real.exp (-t * paretoWeight (m 0) (B 0) q.1 *
        ruelleTreeZProd N m' a' B' G (fun i ↦ x i + a 0 * q.2.1 i) q.2.2.1 q.2.2.2)
    have hf_int : Integrable f μ₀ := by
      have hf_c := integrable_ruelleTreeZProd_exp_neg_child m a B
        hG.1 (admissibleLeaf_pos hG) hB x ht
      let e := MeasurableEquiv.prodAssoc
        (α := ℝ) (β := Fin N → ℝ) (γ := RuelleProdState N k B')
      have hmp := measurePreserving_prodAssoc unitIntervalMeasure μG (ruelleProdMeasure N k B')
      refine (hmp.integrable_comp_emb e.measurableEmbedding).mp ?_
      exact hf_c.congr (ae_of_all _ fun q ↦ by rcases q with ⟨⟨_, _⟩, _⟩; rfl)
    let p : ℝ := 1 - ∫ q, f q ∂μ₀
    have hp_eq_int : p = ∫ q, (1 - f q) ∂μ₀ := by
      dsimp only [p]
      rw [integral_sub (integrable_const (1 : ℝ)) hf_int, integral_const, probReal_univ, one_smul]
    have hf_le_one : ∀ᵐ q ∂μ₀, f q ≤ 1 := by
      have h1 : ∀ᵐ q ∂μ₀, q.1 ∈ Set.Ioo (0 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
      have h2 : ∀ᵐ q ∂μ₀, RuelleProdGood q.2.2 :=
        Measure.quasiMeasurePreserving_snd.ae
          (Measure.quasiMeasurePreserving_snd.ae (ae_ruelleProdGood N B'))
      filter_upwards [h1, h2] with q hq1 hq2
      have hw := paretoWeight_pos (α := m 0) (hB 0) hq1.1
      have hz := ruelleTreeZProd_pos_of_good N m' a' B' (admissibleLeaf_pos hG) hB'
        (fun i ↦ x i + a 0 * q.2.1 i) hq2 q.2.2.2
      rw [Real.exp_le_one_iff]
      nlinarith [mul_pos hw hz]
    have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨sub_nonneg.mpr ?_, sub_le_self 1 (integral_nonneg fun _ ↦ (Real.exp_pos _).le)⟩
      exact (integral_mono_ae hf_int (integrable_const (1 : ℝ)) hf_le_one).trans_eq (by
        rw [integral_const, probReal_univ, one_smul])
    have hLHS_le :
        ∫ ω : RuelleProdState N (k + 1) B,
            (1 - Real.exp (-t * ruelleTreeZProd N m a B G x ω.1 ω.2))
            ∂ruelleProdMeasure N (k + 1) B ≤ (B 0 : ℝ) * p := by
      have hsub_int :
          ∫ ω : RuelleProdState N (k + 1) B,
              (1 - Real.exp (-t * ruelleTreeZProd N m a B G x ω.1 ω.2))
              ∂ruelleProdMeasure N (k + 1) B =
            1 - ∫ ω : RuelleProdState N (k + 1) B,
              Real.exp (-t * ruelleTreeZProd N m a B G x ω.1 ω.2)
              ∂ruelleProdMeasure N (k + 1) B := by
        rw [integral_sub (integrable_const_ruelleProd N B 1)
          (integrable_ruelleTreeZProd_exp_neg m a B hG.1 (admissibleLeaf_pos hG) hB x ht),
          integral_const_ruelleProd]
      have hprod_eq : (∫ q, f q ∂μ₀) =
          ∫ u : ℝ, ∫ z : Fin N → ℝ, ∫ ω' : RuelleProdState N k B',
            f (u, z, ω') ∂ruelleProdMeasure N k B' ∂μG ∂unitIntervalMeasure := by
        rw [integral_prod _ hf_int]
        refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
        have hw_pos : 0 < paretoWeight (m 0) (B 0) u := paretoWeight_pos (hB 0) hu.1
        have hsub_m := measurable_ruelleTreeZProd_pair N m' a' B' hG.1
        have harg : Measurable (fun q : (Fin N → ℝ) × RuelleProdState N k B' ↦
            ((fun i : Fin N ↦ x i + a 0 * q.1 i), q.2)) := by
          refine (measurable_pi_iff.mpr fun i ↦ ?_).prodMk measurable_snd
          exact measurable_const.add
            (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst))
        have hu_meas :
            Measurable (fun q : (Fin N → ℝ) × RuelleProdState N k B' ↦ f (u, q)) := by
          dsimp only [f]
          exact Real.measurable_exp.comp (measurable_const.mul (hsub_m.comp harg))
        have hu_int : Integrable (fun q ↦ f (u, q)) μ₂ := by
          refine Integrable.of_bound hu_meas.aestronglyMeasurable 1
            ((Measure.quasiMeasurePreserving_snd.ae (ae_ruelleProdGood N B')).mono
              fun q hq ↦ ?_)
          have hz := ruelleTreeZProd_pos_of_good N m' a' B' (admissibleLeaf_pos hG) hB'
            (fun i ↦ x i + a 0 * q.1 i) hq q.2.2
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
          nlinarith [mul_pos hw_pos hz]
        exact integral_prod _ hu_int
      rw [hsub_int, ruelleProd_exp_neg_succ_eq m a B hG.1 (admissibleLeaf_pos hG) hB x ht,
        ← hprod_eq]
      have heq : 1 - (∫ q, f q ∂μ₀) ^ (B 0) = 1 - (1 - p) ^ (B 0) := by
        simp only [p, sub_sub_cancel]
      rw [heq]
      exact one_sub_pow_le_mul_of_mem_Icc (B 0) hp_mem
    let Gpow : (Fin N → ℝ) × RuelleProdState N k B' → ℝ := fun q2 ↦
      ruelleTreeZProd N m' a' B' G (fun i ↦ x i + a 0 * q2.1 i) q2.2.1 q2.2.2 ^ m 0
    have hGpow_meas : Measurable Gpow := by
      have harg : Measurable (fun q2 : (Fin N → ℝ) × RuelleProdState N k B' ↦
          ((fun i : Fin N ↦ x i + a 0 * q2.1 i), q2.2)) := by
        refine (measurable_pi_iff.mpr fun i ↦ ?_).prodMk measurable_snd
        exact measurable_const.add
          (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst))
      exact ((measurable_ruelleTreeZProd_pair N m' a' B' hG.1).comp harg).pow_const (m 0)
    have hsum_tri (z : Fin N → ℝ) :
        ∑ i : Fin N, |x i + a 0 * z i| ≤
          ∑ i : Fin N, |x i| + |a 0| * ∑ i : Fin N, |z i| := by
      calc ∑ i : Fin N, |x i + a 0 * z i|
          ≤ ∑ i : Fin N, (|x i| + |a 0| * |z i|) :=
            Finset.sum_le_sum fun i _ ↦ (abs_add_le _ _).trans (by rw [abs_mul])
        _ = ∑ i : Fin N, |x i| + |a 0| * ∑ i : Fin N, |z i| := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
    have hGpow_int : Integrable Gpow μ₂ := by
      refine ⟨hGpow_meas.aestronglyMeasurable, ?_⟩
      dsimp only [HasFiniteIntegral]
      rw [lintegral_prod _ hGpow_meas.eNorm.aemeasurable]
      have hinner : ∀ z : Fin N → ℝ,
          ∫⁻ ω', ‖Gpow (z, ω')‖ₑ ∂ruelleProdMeasure N k B' ≤
            ENNReal.ofReal (C_pow * Real.exp (C * ∑ i : Fin N, |x i|) *
              Real.exp (C * |a 0| * ∑ i : Fin N, |z i|)) := by
        intro z
        have hae_nn : ∀ᵐ ω' ∂ruelleProdMeasure N k B', 0 ≤ Gpow (z, ω') :=
          (ae_ruelleTreeZProd_pos N m' a' B' (admissibleLeaf_pos hG) hB' _).mono fun ω' hω' ↦
            by dsimp only [Gpow]; exact Real.rpow_nonneg hω'.le (m 0)
        rw [show (∫⁻ ω', ‖Gpow (z, ω')‖ₑ ∂ruelleProdMeasure N k B') =
              ENNReal.ofReal (∫ ω', Gpow (z, ω') ∂ruelleProdMeasure N k B') from by
            calc ∫⁻ ω', ‖Gpow (z, ω')‖ₑ ∂ruelleProdMeasure N k B'
                = ∫⁻ ω', ENNReal.ofReal (Gpow (z, ω')) ∂ruelleProdMeasure N k B' := by
                  refine lintegral_congr_ae (hae_nn.mono fun ω' hω' ↦ ?_)
                  dsimp only
                  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hω']
              _ = ENNReal.ofReal (∫ ω', Gpow (z, ω') ∂ruelleProdMeasure N k B') :=
                  (ofReal_integral_eq_lintegral_ofReal
                    (hrpow_bound (fun i ↦ x i + a 0 * z i)).1 hae_nn).symm]
        apply ENNReal.ofReal_le_ofReal
        refine (hrpow_bound (fun i ↦ x i + a 0 * z i)).2.trans ?_
        calc C_pow * Real.exp (C * ∑ i : Fin N, |x i + a 0 * z i|)
            ≤ C_pow * Real.exp (C * (∑ i : Fin N, |x i| + |a 0| * ∑ i : Fin N, |z i|)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left (hsum_tri z) hG.2.1)) hC_pow_nn
          _ = C_pow * Real.exp (C * ∑ i : Fin N, |x i|) *
                Real.exp (C * |a 0| * ∑ i : Fin N, |z i|) := by
              rw [mul_add, Real.exp_add]; ring_nf
      have hdom_g : Integrable (fun z : Fin N → ℝ ↦
          C_pow * Real.exp (C * ∑ i : Fin N, |x i|) *
            Real.exp (C * |a 0| * ∑ i : Fin N, |z i|)) μG :=
        (prod_exp_abs_integrable N (C * |a 0|)).const_mul _
      calc ∫⁻ z, ∫⁻ ω', ‖Gpow (z, ω')‖ₑ ∂ruelleProdMeasure N k B' ∂μG
          ≤ ∫⁻ z, ENNReal.ofReal (C_pow * Real.exp (C * ∑ i : Fin N, |x i|) *
              Real.exp (C * |a 0| * ∑ i : Fin N, |z i|)) ∂μG :=
            lintegral_mono hinner
        _ < ⊤ := by
            rw [← ofReal_integral_eq_lintegral_ofReal hdom_g
              (ae_of_all _ fun z ↦ by positivity)]
            exact ENNReal.ofReal_lt_top
    have hGpow_le : ∫ q2, Gpow q2 ∂μ₂ ≤
        C_pow * Real.exp (C * ∑ i : Fin N, |x i|) * I_z := by
      rw [integral_prod _ hGpow_int]
      have h1 : ∀ z : Fin N → ℝ,
          ∫ ω', Gpow (z, ω') ∂ruelleProdMeasure N k B' ≤
            C_pow * Real.exp (C * ∑ i : Fin N, |x i|) *
              Real.exp (C * |a 0| * ∑ i : Fin N, |z i|) := by
        intro z
        refine (hrpow_bound (fun i ↦ x i + a 0 * z i)).2.trans ?_
        calc C_pow * Real.exp (C * ∑ i : Fin N, |x i + a 0 * z i|)
            ≤ C_pow * Real.exp (C * (∑ i : Fin N, |x i| + |a 0| * ∑ i : Fin N, |z i|)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left (hsum_tri z) hG.2.1)) hC_pow_nn
          _ = C_pow * Real.exp (C * ∑ i : Fin N, |x i|) *
                Real.exp (C * |a 0| * ∑ i : Fin N, |z i|) := by
              rw [mul_add, Real.exp_add]; ring_nf
      have hint1 : Integrable
          (fun z : Fin N → ℝ ↦ ∫ ω', Gpow (z, ω') ∂ruelleProdMeasure N k B') μG :=
        hGpow_int.integral_prod_left
      have hdom_g : Integrable (fun z : Fin N → ℝ ↦
          C_pow * Real.exp (C * ∑ i : Fin N, |x i|) *
            Real.exp (C * |a 0| * ∑ i : Fin N, |z i|)) μG :=
        (prod_exp_abs_integrable N (C * |a 0|)).const_mul _
      refine (integral_mono hint1 hdom_g h1).trans_eq ?_
      rw [integral_const_mul]
    have hp_fubini : p =
        ∫ q2 : (Fin N → ℝ) × RuelleProdState N k B',
          (∫ u : ℝ, (1 - f (u, q2)) ∂unitIntervalMeasure) ∂μ₂ := by
      rw [hp_eq_int]
      exact integral_prod_symm _ ((integrable_const (1 : ℝ)).sub hf_int)
    have hp_int_u : Integrable (fun q2 : (Fin N → ℝ) × RuelleProdState N k B' ↦
        ∫ u : ℝ, (1 - f (u, q2)) ∂unitIntervalMeasure) μ₂ :=
      ((integrable_const (1 : ℝ)).sub hf_int).integral_prod_right
    have hp_bound_ae : ∀ᵐ q2 ∂μ₂,
        (B 0 : ℝ) * (∫ u : ℝ, (1 - f (u, q2)) ∂unitIntervalMeasure) ≤
          (Real.Gamma (1 - m 0) * t ^ m 0) * Gpow q2 := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_ruelleProdGood N B')]
        with q2 hq2
      have hz : 0 < ruelleTreeZProd N m' a' B' G (fun i ↦ x i + a 0 * q2.1 i) q2.2.1 q2.2.2 :=
        ruelleTreeZProd_pos_of_good N m' a' B' (admissibleLeaf_pos hG) hB' _ hq2 _
      have hpar := pareto_zero_moment_le hm0 hm0_lt_one (hB 0) (mul_nonneg ht hz.le)
      have heq_f : ∀ u : ℝ,
          1 - Real.exp (-(t * ruelleTreeZProd N m' a' B' G
            (fun i ↦ x i + a 0 * q2.1 i) q2.2.1 q2.2.2) *
            paretoWeight (m 0) (B 0) u) = 1 - f (u, q2) := by
        intro u; dsimp only [f]; congr 2; ring
      simp only [unitIntervalMeasure_def]
      have hpar' : (B 0 : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1, (1 - f (u, q2)) ≤
          Real.Gamma (1 - m 0) * (t * ruelleTreeZProd N m' a' B' G
            (fun i ↦ x i + a 0 * q2.1 i) q2.2.1 q2.2.2) ^ m 0 := by
        simpa only [heq_f] using hpar
      refine hpar'.trans_eq ?_
      rw [Real.mul_rpow ht hz.le]
      dsimp only [Gpow]
      ring
    have hBp_le : (B 0 : ℝ) * p ≤ Real.Gamma (1 - m 0) * C_pow * I_z *
        Real.exp (C * ∑ i : Fin N, |x i|) * t ^ topWeight (k + 1) m := by
      rw [hp_fubini]
      have hmono := integral_mono_ae (hp_int_u.const_mul (B 0 : ℝ))
        (hGpow_int.const_mul (Real.Gamma (1 - m 0) * t ^ m 0)) hp_bound_ae
      simp_rw [integral_const_mul] at hmono
      have hmul := mul_le_mul_of_nonneg_left hGpow_le
        (mul_nonneg (Real.Gamma_pos_of_pos (sub_pos.mpr hm0_lt_one)).le
          (Real.rpow_nonneg ht (m 0)))
      refine hmono.trans (hmul.trans_eq ?_)
      change (Real.Gamma (1 - m 0) * t ^ m 0) *
          (C_pow * Real.exp (C * ∑ i : Fin N, |x i|) * I_z) =
        Real.Gamma (1 - m 0) * C_pow * I_z * Real.exp (C * ∑ i : Fin N, |x i|) * t ^ m 0
      ring
    exact hLHS_le.trans hBp_le

end ProdLaplaceBounds

end ProbabilityTheory
