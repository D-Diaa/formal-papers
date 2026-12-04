module

public import PaperLib.Probability.Exchangeability.BaireWeakTopology
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.MeasureTheory.Constructions.Baire.Basic
public import TauCeti.Probability.Exchangeability.Basic

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Algebra.GroupAction.FiniteSupportPerm
import TauCeti.MeasureTheory.Measure.Mixture.Injective
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Process.PathLaw.Basic
import TauCeti.Probability.Process.PathLaw.FiniteMarginals

/-!
# Hewitt–Savage Representation Theorem on Compact Hausdorff Baire Spaces

This module proves the Hewitt–Savage (1955) representation theorem for exchangeable sequences
valued in arbitrary compact Hausdorff spaces under standard Lean axioms, building on the weak
Baire topology (`PaperLib.ProbabilityTheory.baireWeakTopology`), its Baire $\sigma$-algebra
(`PaperLib.ProbabilityTheory.baireWeakMeasurableSpace`), and finite-prefix Baire weak mixtures
(`PaperLib.ProbabilityTheory.baireWeakMixture`) from
`PaperLib.Probability.Exchangeability.BaireWeakTopology`.

## Main declarations

* `PaperLib.ProbabilityTheory.existsUnique_baireWeak_mixingMeasure_of_exchangeable`: existence and
  uniqueness of the mixing probability measure on
  `(@ProbabilityMeasure S (TauCeti.baire S), baireWeakMeasurableSpace S)` for any exchangeable
  Baire-measurable sequence in a compact Hausdorff space $S$.
* `PaperLib.ProbabilityTheory.baireWeak_mixingMeasure_infinitePi`: the i.i.d. coordinate process
  on $Q^{\otimes \mathbb{N}}$ is exchangeable with unique Baire weak mixing measure $\delta_Q$.

## Source correspondence

* Literature: E. Hewitt and L. J. Savage (1955), "Symmetric measures on Cartesian products",
  Trans. Amer. Math. Soc. 80, 470–501.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter Set TopologicalSpace
open scoped ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Hewitt–Savage representation via Krein–Milman and ultrafilter shifts -/

section HewittSavageTheorem

private theorem integrable_continuousMap_of_baire {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] (hm : TauCeti.baire X = ‹_›) (μ : Measure X)
    [IsFiniteMeasure μ] (f : C(X, ℝ)) : Integrable f μ := by
  subst hm
  exact Integrable.of_bound f.measurable_baire.aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm f x)

private theorem abs_integral_continuousMap_le_norm {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] (hm : TauCeti.baire X = ‹_›) (μ : Measure X)
    [IsProbabilityMeasure μ] (f : C(X, ℝ)) : |∫ x, f x ∂μ| ≤ ‖f‖ := by
  calc |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : X, ‖f‖ ∂μ := integral_mono (integrable_continuousMap_of_baire hm μ f).abs
        (integrable_const ‖f‖) fun x ↦ by
          simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f x
    _ = ‖f‖ := by simp

private def positiveUnitDual (X : Type*) [TopologicalSpace X] : Set (WeakDual ℝ C(X, ℝ)) :=
  {Λ : WeakDual ℝ C(X, ℝ) | Λ 1 = 1 ∧ ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ Λ f}

private theorem opNorm_le_one_of_mem_positiveUnitDual {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {Λ : WeakDual ℝ C(X, ℝ)} (hΛ : Λ ∈ positiveUnitDual X) (f : C(X, ℝ)) :
    |Λ f| ≤ ‖f‖ := by
  rcases hΛ with ⟨h1, hpos⟩
  have hconst : ContinuousMap.const X ‖f‖ = ‖f‖ • (1 : C(X, ℝ)) := by ext x; simp
  have hup := hpos (ContinuousMap.const X ‖f‖ - f) fun x ↦ sub_nonneg.mpr <| by
    simpa [Real.norm_eq_abs] using le_trans (le_abs_self _) (ContinuousMap.norm_coe_le_norm f x)
  have hlo := hpos (f + ContinuousMap.const X ‖f‖) fun x ↦ by
    have := (neg_le_neg (ContinuousMap.norm_coe_le_norm f x)).trans (neg_abs_le (f x))
    change 0 ≤ f x + ‖f‖; linarith
  rw [map_sub, hconst, map_smul, h1, smul_eq_mul, mul_one] at hup
  rw [map_add, hconst, map_smul, h1, smul_eq_mul, mul_one] at hlo
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem isCompact_positiveUnitDual (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    IsCompact (positiveUnitDual X) := by
  have heq : positiveUnitDual X = {Λ : WeakDual ℝ C(X, ℝ) | Λ 1 = 1} ∩
      ⋂ (f : C(X, ℝ)) (_ : 0 ≤ f), {Λ : WeakDual ℝ C(X, ℝ) | 0 ≤ Λ f} := by
    ext Λ; simp [positiveUnitDual]
  have hclosed : IsClosed (positiveUnitDual X) := heq ▸ IsClosed.inter
    (isClosed_singleton.preimage (WeakDual.eval_continuous 1))
    (isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
      isClosed_Ici.preimage (WeakDual.eval_continuous f))
  refine (WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(X, ℝ)) 1).of_isClosed_subset hclosed
    fun Λ hΛ ↦ ?_
  rw [mem_preimage, Metric.mem_closedBall, dist_zero_right]
  refine ContinuousLinearMap.opNorm_le_bound (WeakDual.toStrongDual Λ) zero_le_one fun f ↦ ?_
  rw [one_mul, WeakDual.toStrongDual_apply, Real.norm_eq_abs]
  exact opNorm_le_one_of_mem_positiveUnitDual hΛ f

private def cylProducts (ι S : Type*) [TopologicalSpace S] : Set C(ι → S, ℝ) :=
  {F : C(ι → S, ℝ) | ∃ (s : Finset ι) (f : ι → C(S, ℝ)), ∀ x, F x = ∏ i ∈ s, f i (x i)}

private theorem mul_mem_cylProducts {ι S : Type*} [TopologicalSpace S]
    {F₁ F₂ : C(ι → S, ℝ)} (h₁ : F₁ ∈ cylProducts ι S) (h₂ : F₂ ∈ cylProducts ι S) :
    F₁ * F₂ ∈ cylProducts ι S := by
  classical
  obtain ⟨s₁, f₁, hf₁⟩ := h₁; obtain ⟨s₂, f₂, hf₂⟩ := h₂
  let g₁ : ι → C(S, ℝ) := fun i ↦ if i ∈ s₁ then f₁ i else 1
  let g₂ : ι → C(S, ℝ) := fun i ↦ if i ∈ s₂ then f₂ i else 1
  refine ⟨s₁ ∪ s₂, fun i ↦ g₁ i * g₂ i, fun x ↦ ?_⟩
  have hp1 : ∏ i ∈ s₁ ∪ s₂, g₁ i (x i) = ∏ i ∈ s₁, f₁ i (x i) :=
    (Finset.prod_subset Finset.subset_union_left fun i _ hi ↦ by simp [g₁, hi]).symm.trans
      (Finset.prod_congr rfl fun i hi ↦ by simp [g₁, hi])
  have hp2 : ∏ i ∈ s₁ ∪ s₂, g₂ i (x i) = ∏ i ∈ s₂, f₂ i (x i) :=
    (Finset.prod_subset Finset.subset_union_right fun i _ hi ↦ by simp [g₂, hi]).symm.trans
      (Finset.prod_congr rfl fun i hi ↦ by simp [g₂, hi])
  simp only [ContinuousMap.mul_apply, hf₁ x, hf₂ x, ← hp1, ← hp2, Finset.prod_mul_distrib]

private def cylSubalgebra (ι S : Type*) [TopologicalSpace S] : Subalgebra ℝ C(ι → S, ℝ) where
  carrier := (Submodule.span ℝ (cylProducts ι S) : Set C(ι → S, ℝ))
  mul_mem' {F₁ F₂} h₁ h₂ := by
    induction h₁ using Submodule.span_induction with
    | mem u hu =>
      induction h₂ using Submodule.span_induction with
      | mem v hv => exact Submodule.subset_span (mul_mem_cylProducts hu hv)
      | zero => simp
      | add v₁ v₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul r v _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih
    | zero => simp
    | add u₁ u₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
    | smul r u _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih
  one_mem' := Submodule.subset_span ⟨∅, fun _ ↦ 1, fun x ↦ by simp⟩
  add_mem' h₁ h₂ := Submodule.add_mem _ h₁ h₂
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' r := (Algebra.algebraMap_eq_smul_one (A := C(ι → S, ℝ)) r) ▸
    Submodule.smul_mem _ r (Submodule.subset_span ⟨∅, fun _ ↦ 1, fun x ↦ by simp⟩)

private theorem separatesPoints_cylSubalgebra (ι S : Type*) [TopologicalSpace S]
    [CompactSpace S] [T2Space S] : (cylSubalgebra ι S).SeparatesPoints := by
  intro x y hxy; obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  obtain ⟨g, hg1, hg2, _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton : IsClosed ({x i} : Set S))
    (isClosed_singleton : IsClosed ({y i} : Set S)) (disjoint_singleton.mpr hi)
  refine ⟨fun z ↦ g (z i), ⟨⟨fun z ↦ g (z i), by fun_prop⟩,
    Submodule.subset_span ⟨{i}, fun _ ↦ g, fun z ↦ by simp⟩, rfl⟩, ?_⟩
  simp [hg1 (mem_singleton (x i)), hg2 (mem_singleton (y i))]

private theorem integral_infinitePi_cylProduct {ι S : Type*} [TopologicalSpace S]
    (Q : @ProbabilityMeasure S (TauCeti.baire S)) (s : Finset ι) (f : ι → C(S, ℝ)) :
    (let : MeasurableSpace S := TauCeti.baire S
      ∫ x : ι → S, (∏ i ∈ s, f i (x i)) ∂(Measure.infinitePi fun _ : ι ↦ (Q : Measure S))) =
      ∏ i ∈ s, @MeasureTheory.integral S ℝ _ _ (TauCeti.baire S) Q.1 (f i) := by
  let : MeasurableSpace S := TauCeti.baire S
  have hmeas_g : Measurable (fun z : s → S ↦ ∏ i : s, f i.1 (z i)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (f i.1).measurable_baire.comp (measurable_pi_apply i)
  rw [show (fun x : ι → S ↦ ∏ i ∈ s, f i (x i)) =
      (fun z : s → S ↦ ∏ i : s, f i.1 (z i)) ∘ s.restrict by
    ext x; exact (Finset.prod_coe_sort s (fun i ↦ f i (x i))).symm]
  refine (integral_map (μ := Measure.infinitePi fun _ : ι ↦ (Q : Measure S))
    s.measurable_restrict.aemeasurable hmeas_g.aestronglyMeasurable).symm.trans ?_
  rw [Measure.infinitePi_map_restrict, integral_fintype_prod_eq_prod (fun (i : s) y ↦ f i.1 y),
    Finset.prod_coe_sort s (fun i ↦ ∫ y, f i y ∂(Q : Measure S))]; rfl

private theorem continuous_finset_prod_aux {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (g : ι → X → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x ↦ ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private def finitaryPrecomp (S : Type*) [TopologicalSpace S] (p : TauCeti.FinitaryPerm)
    (f : C(ℕ → S, ℝ)) : C(ℕ → S, ℝ) :=
  ⟨fun x ↦ f (fun k ↦ x (TauCeti.FinitaryPerm.toPerm p k)),
    f.continuous.comp (continuous_pi fun k ↦ continuous_apply (TauCeti.FinitaryPerm.toPerm p k))⟩

@[simp]
private lemma finitaryPrecomp_apply {S : Type*} [TopologicalSpace S]
    (p : TauCeti.FinitaryPerm) (f : C(ℕ → S, ℝ)) (x : ℕ → S) :
    finitaryPrecomp S p f x = f (fun k ↦ x (TauCeti.FinitaryPerm.toPerm p k)) := rfl

private def shiftCont (S : Type*) [TopologicalSpace S] : C(ℕ → S, ℕ → S) :=
  ⟨fun x k ↦ x (k + 1), by fun_prop⟩

private def evalZeroCont {S : Type*} [TopologicalSpace S] (g : C(S, ℝ)) : C(ℕ → S, ℝ) :=
  ⟨fun x ↦ g (x 0), by fun_prop⟩

private def mulHeadShift {S : Type*} [TopologicalSpace S] (g : C(S, ℝ)) (H : C(ℕ → S, ℝ)) :
    C(ℕ → S, ℝ) := ⟨fun x ↦ g (x 0) * H (shiftCont S x), by fun_prop⟩

private theorem eq_of_eq_on_cylProducts {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [T2Space S] (L₁ L₂ : WeakDual ℝ C(ℕ → S, ℝ))
    (hL₁ : ∀ f : C(ℕ → S, ℝ), |L₁ f| ≤ ‖f‖) (hL₂ : ∀ f : C(ℕ → S, ℝ), |L₂ f| ≤ ‖f‖)
    (hcyl : ∀ F ∈ cylProducts ℕ S, L₁ F = L₂ F) : L₁ = L₂ := by
  have hspan : ∀ G ∈ Submodule.span ℝ (cylProducts ℕ S), L₁ G = L₂ G := fun G hG ↦ by
    induction hG using Submodule.span_induction with
    | mem F hF => exact hcyl F hF
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | smul _ _ _ ih => simp [map_smul, ih]
  refine DFunLike.ext L₁ L₂ fun F ↦ ?_
  have hdiff : ∀ ε : ℝ, 0 < ε → |L₁ F - L₂ F| < ε := fun ε hε ↦ by
    obtain ⟨G, hG⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      (cylSubalgebra ℕ S) (separatesPoints_cylSubalgebra ℕ S) F (ε / 2) (by positivity)
    have h1 : |L₁ F - L₁ G| ≤ ‖(G : C(ℕ → S, ℝ)) - F‖ := by
      rw [abs_sub_comm, ← map_sub]; exact hL₁ _
    have h2 : |L₂ G - L₂ F| ≤ ‖(G : C(ℕ → S, ℝ)) - F‖ := by rw [← map_sub]; exact hL₂ _
    rw [hspan G.1 G.2] at h1; linarith [abs_sub_le (L₁ F) (L₂ G) (L₂ F)]
  by_contra hne; exact absurd (hdiff _ (abs_pos.mpr (sub_ne_zero.mpr hne))) (lt_irrefl _)

private def exchWeakDual (S : Type*) [TopologicalSpace S] : Set (WeakDual ℝ C(ℕ → S, ℝ)) :=
  {Λ : WeakDual ℝ C(ℕ → S, ℝ) |
    Λ 1 = 1 ∧ (∀ f : C(ℕ → S, ℝ), 0 ≤ f → 0 ≤ Λ f) ∧
      (∀ (p : TauCeti.FinitaryPerm) (f : C(ℕ → S, ℝ)), Λ (finitaryPrecomp S p f) = Λ f)}

private theorem exchWeakDual_subset_positiveUnitDual (S : Type*) [TopologicalSpace S] :
    exchWeakDual S ⊆ positiveUnitDual (ℕ → S) := fun _ hΛ ↦ ⟨hΛ.1, hΛ.2.1⟩

private theorem isCompact_exchWeakDual (S : Type*) [TopologicalSpace S] [CompactSpace S] :
    IsCompact (exchWeakDual S) := by
  have heq : exchWeakDual S = positiveUnitDual (ℕ → S) ∩
      ⋂ (p : TauCeti.FinitaryPerm) (f : C(ℕ → S, ℝ)),
        {Λ : WeakDual ℝ C(ℕ → S, ℝ) | Λ (finitaryPrecomp S p f) - Λ f = 0} := by
    ext Λ; simp [exchWeakDual, positiveUnitDual, sub_eq_zero, and_assoc]
  have hclosed : IsClosed (exchWeakDual S) := heq ▸ IsClosed.inter
    (isCompact_positiveUnitDual (ℕ → S)).isClosed
    (isClosed_iInter fun p ↦ isClosed_iInter fun f ↦ isClosed_singleton.preimage
      ((WeakDual.eval_continuous (finitaryPrecomp S p f)).sub (WeakDual.eval_continuous f)))
  exact (isCompact_positiveUnitDual (ℕ → S)).of_isClosed_subset hclosed
    (exchWeakDual_subset_positiveUnitDual S)

private theorem convex_exchWeakDual (S : Type*) [TopologicalSpace S] :
    Convex ℝ (exchWeakDual S) := by
  rintro Λ₁ ⟨h1₁, hpos₁, hexch₁⟩ Λ₂ ⟨h1₂, hpos₂, hexch₂⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · change a * Λ₁ 1 + b * Λ₂ 1 = 1; rw [h1₁, h1₂]; linarith
  · intro f hf; exact add_nonneg (mul_nonneg ha (hpos₁ f hf)) (mul_nonneg hb (hpos₂ f hf))
  · intro p f; change a * Λ₁ _ + b * Λ₂ _ = a * Λ₁ f + b * Λ₂ f; rw [hexch₁ p f, hexch₂ p f]

private def iidWeakDual (S : Type*) [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (Q : @ProbabilityMeasure S (TauCeti.baire S)) : WeakDual ℝ C(ℕ → S, ℝ) :=
  StrongDual.toWeakDual (LinearMap.mkContinuous
    { toFun := fun f ↦ let : MeasurableSpace S := TauCeti.baire S
        ∫ x : ℕ → S, f x ∂(Measure.infinitePi fun _ : ℕ ↦ (Q : Measure S))
      map_add' := fun f g ↦ by
        let : MeasurableSpace S := TauCeti.baire S; have hm := baire_pi_eq_pi_baire S
        exact integral_add
          (integrable_continuousMap_of_baire hm _ f) (integrable_continuousMap_of_baire hm _ g)
      map_smul' := fun c f ↦ by
        let : MeasurableSpace S := TauCeti.baire S
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact integral_const_mul c f }
    1 fun f ↦ by
      let : MeasurableSpace S := TauCeti.baire S; rw [one_mul, Real.norm_eq_abs]
      exact abs_integral_continuousMap_le_norm (baire_pi_eq_pi_baire S) _ f)

@[simp]
private lemma iidWeakDual_apply {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [T2Space S] (Q : @ProbabilityMeasure S (TauCeti.baire S)) (f : C(ℕ → S, ℝ)) :
    iidWeakDual S Q f =
      (let : MeasurableSpace S := TauCeti.baire S
        ∫ x : ℕ → S, f x ∂(Measure.infinitePi fun _ : ℕ ↦ (Q : Measure S))) := rfl

private theorem continuous_iidWeakDual (S : Type*) [TopologicalSpace S]
    [CompactSpace S] [T2Space S] :
    @Continuous (@ProbabilityMeasure S (TauCeti.baire S)) (WeakDual ℝ C(ℕ → S, ℝ))
      (baireWeakTopology S) _ (iidWeakDual S) := by
  let : TopologicalSpace (@ProbabilityMeasure S (TauCeti.baire S)) := baireWeakTopology S
  refine WeakDual.continuous_of_continuous_eval fun f ↦ ?_
  simpa only [iidWeakDual_apply] using continuous_integral_infinitePi_baire f

private theorem abs_iidWeakDual_le_norm {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [T2Space S] (Q : @ProbabilityMeasure S (TauCeti.baire S)) (f : C(ℕ → S, ℝ)) :
    |iidWeakDual S Q f| ≤ ‖f‖ := by
  let : MeasurableSpace S := TauCeti.baire S
  exact abs_integral_continuousMap_le_norm (baire_pi_eq_pi_baire S) _ f

private theorem integrable_iidWeakDual_eval {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [T2Space S]
    (μ : @Measure (@ProbabilityMeasure S (TauCeti.baire S)) (baireWeakMeasurableSpace S))
    [IsFiniteMeasure μ] (f : C(ℕ → S, ℝ)) :
    Integrable[baireWeakMeasurableSpace S] (fun Q ↦ iidWeakDual S Q f) μ := by
  let : TopologicalSpace (@ProbabilityMeasure S (TauCeti.baire S)) := baireWeakTopology S
  have hm : Measurable[baireWeakMeasurableSpace S]
      (fun Q : @ProbabilityMeasure S (TauCeti.baire S) ↦ iidWeakDual S Q f) :=
    @continuous_measurable_baire_real (@ProbabilityMeasure S (TauCeti.baire S))
      (baireWeakTopology S) _ ((WeakDual.eval_continuous f).comp (continuous_iidWeakDual S))
  exact Integrable.of_bound hm.aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun Q ↦ abs_iidWeakDual_le_norm Q f)

private def barycenterWeakDual (S : Type*) [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (μ : @ProbabilityMeasure (@ProbabilityMeasure S (TauCeti.baire S))
      (baireWeakMeasurableSpace S)) : WeakDual ℝ C(ℕ → S, ℝ) :=
  StrongDual.toWeakDual (LinearMap.mkContinuous
    { toFun := fun f ↦ @MeasureTheory.integral (@ProbabilityMeasure S (TauCeti.baire S)) ℝ _ _
        (baireWeakMeasurableSpace S) μ.1 (fun Q ↦ iidWeakDual S Q f)
      map_add' := fun f g ↦ by
        let : MeasurableSpace S := TauCeti.baire S
        let : MeasurableSpace (ProbabilityMeasure S) := baireWeakMeasurableSpace S
        have : IsProbabilityMeasure μ.1 := μ.2; simp only [map_add]
        exact integral_add (integrable_iidWeakDual_eval μ.1 f) (integrable_iidWeakDual_eval μ.1 g)
      map_smul' := fun c f ↦ by
        let : MeasurableSpace S := TauCeti.baire S
        let : MeasurableSpace (ProbabilityMeasure S) := baireWeakMeasurableSpace S
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]; exact integral_const_mul c _ }
    1 fun f ↦ by
      let : MeasurableSpace S := TauCeti.baire S
      let : MeasurableSpace (ProbabilityMeasure S) := baireWeakMeasurableSpace S
      have : IsProbabilityMeasure μ.1 := μ.2; rw [one_mul, Real.norm_eq_abs]
      calc |∫ Q, iidWeakDual S Q f ∂μ.1|
          ≤ ∫ Q, |iidWeakDual S Q f| ∂μ.1 := abs_integral_le_integral_abs
        _ ≤ ∫ _, ‖f‖ ∂μ.1 := integral_mono (integrable_iidWeakDual_eval μ.1 f).abs
            (integrable_const ‖f‖) (fun Q ↦ abs_iidWeakDual_le_norm Q f)
        _ = ‖f‖ := by simp)

private theorem isClosed_range_barycenterWeakDual (S : Type*) [TopologicalSpace S]
    [CompactSpace S] [T2Space S] : IsClosed (Set.range (barycenterWeakDual S)) := by
  let : MeasurableSpace S := TauCeti.baire S
  let : TopologicalSpace (ProbabilityMeasure S) := baireWeakTopology S
  have : T2Space (ProbabilityMeasure S) := t2Space_baireWeakTopology S
  have : CompactSpace (ProbabilityMeasure S) := compactSpace_baireWeakTopology S
  let P2 := @ProbabilityMeasure (ProbabilityMeasure S) (baireWeakMeasurableSpace S)
  let : TopologicalSpace P2 := baireWeakTopology (ProbabilityMeasure S)
  have : CompactSpace P2 := compactSpace_baireWeakTopology (ProbabilityMeasure S)
  have hcont : Continuous (barycenterWeakDual S) :=
    WeakDual.continuous_of_continuous_eval fun f ↦ continuous_integral_baireWeakTopology
      ⟨fun Q ↦ iidWeakDual S Q f, (WeakDual.eval_continuous f).comp (continuous_iidWeakDual S)⟩
  rw [← image_univ]; exact (isCompact_univ.image hcont).isClosed

private theorem convex_range_barycenterWeakDual (S : Type*) [TopologicalSpace S]
    [CompactSpace S] [T2Space S] : Convex ℝ (Set.range (barycenterWeakDual S)) := by
  let : MeasurableSpace S := TauCeti.baire S
  let : MeasurableSpace (ProbabilityMeasure S) := baireWeakMeasurableSpace S
  rintro _ ⟨μ₁, rfl⟩ _ ⟨μ₂, rfl⟩ a b ha hb hab
  have : IsProbabilityMeasure μ₁.1 := μ₁.2; have : IsProbabilityMeasure μ₂.1 := μ₂.2
  let m : Measure (ProbabilityMeasure S) := ENNReal.ofReal a • μ₁.1 + ENNReal.ofReal b • μ₂.1
  have hm_prob : IsProbabilityMeasure m := ⟨by
    simp only [m, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩
  refine ⟨⟨m, hm_prob⟩, DFunLike.ext _ _ fun f ↦ ?_⟩
  have hint1 : Integrable (fun Q : ProbabilityMeasure S ↦ iidWeakDual S Q f)
      (ENNReal.ofReal a • μ₁.1) :=
    (integrable_iidWeakDual_eval μ₁.1 f).smul_measure ENNReal.ofReal_ne_top
  have hint2 : Integrable (fun Q : ProbabilityMeasure S ↦ iidWeakDual S Q f)
      (ENNReal.ofReal b • μ₂.1) :=
    (integrable_iidWeakDual_eval μ₂.1 f).smul_measure ENNReal.ofReal_ne_top
  change ∫ Q, iidWeakDual S Q f ∂(ENNReal.ofReal a • μ₁.1 + ENNReal.ofReal b • μ₂.1) =
    a * ∫ Q, iidWeakDual S Q f ∂μ₁.1 + b * ∫ Q, iidWeakDual S Q f ∂μ₂.1
  rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]

private theorem iidWeakDual_mem_range_barycenterWeakDual (S : Type*) [TopologicalSpace S]
    [CompactSpace S] [T2Space S] (Q : @ProbabilityMeasure S (TauCeti.baire S)) :
    iidWeakDual S Q ∈ Set.range (barycenterWeakDual S) := by
  let : MeasurableSpace S := TauCeti.baire S
  let : TopologicalSpace (ProbabilityMeasure S) := baireWeakTopology S
  let : MeasurableSpace (ProbabilityMeasure S) := baireWeakMeasurableSpace S
  refine ⟨⟨Measure.dirac Q, inferInstance⟩, DFunLike.ext _ _ fun f ↦ ?_⟩
  have hmeas_f : Measurable (fun Q' : ProbabilityMeasure S ↦ iidWeakDual S Q' f) :=
    continuous_measurable_baire_real
      ((WeakDual.eval_continuous f).comp (continuous_iidWeakDual S))
  change ∫ Q', iidWeakDual S Q' f ∂(Measure.dirac Q) = iidWeakDual S Q f
  exact integral_dirac' (fun Q' ↦ iidWeakDual S Q' f) Q hmeas_f.stronglyMeasurable

private theorem shift_invariance_of_mem_exchWeakDual {S : Type*} [TopologicalSpace S]
    [CompactSpace S] [T2Space S] {Λ : WeakDual ℝ C(ℕ → S, ℝ)} (hΛ : Λ ∈ exchWeakDual S)
    (H : C(ℕ → S, ℝ)) : Λ (H.comp (shiftCont S)) = Λ H := by
  have hunit := exchWeakDual_subset_positiveUnitDual S hΛ
  have hbound : ∀ F : C(ℕ → S, ℝ), |Λ (F.comp (shiftCont S))| ≤ ‖F‖ := fun F ↦
    (opNorm_le_one_of_mem_positiveUnitDual hunit _).trans
      ((ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x ↦
        ContinuousMap.norm_coe_le_norm F (shiftCont S x))
  let L₁ : WeakDual ℝ C(ℕ → S, ℝ) := StrongDual.toWeakDual
    (LinearMap.mkContinuous
      { toFun := fun F ↦ Λ (F.comp (shiftCont S))
        map_add' := fun F₁ F₂ ↦ map_add Λ (F₁.comp (shiftCont S)) (F₂.comp (shiftCont S))
        map_smul' := fun r F ↦ by
          have : (r • F).comp (shiftCont S) = r • F.comp (shiftCont S) := rfl
          rw [this, map_smul]; rfl }
      1 fun F ↦ by rw [one_mul, Real.norm_eq_abs]; exact hbound F)
  have heq : L₁ = Λ := eq_of_eq_on_cylProducts L₁ Λ hbound
    (opNorm_le_one_of_mem_positiveUnitDual hunit) fun F hF ↦ by
      obtain ⟨s, f, hf⟩ := hF; let N : ℕ := s.sup id + 1
      let emb : Fin (N + 1) ↪ ℕ := ⟨fun i ↦ if i.val < N then i.val + 1 else 0,
        fun i j hij ↦ by
          ext; by_cases hi : i.val < N <;> by_cases hj : j.val < N <;> simp [hi, hj] at hij <;>
            omega⟩
      obtain ⟨σ, hσfin, hσ⟩ := Equiv.Perm.exists_finite_compl_fixedBy_apply_eq
        (⟨Fin.val, Fin.val_injective⟩ : Fin (N + 1) ↪ ℕ) emb
      let p : TauCeti.FinitaryPerm := TauCeti.FinitaryPerm.ofPerm σ hσfin
      have heqF : F.comp (shiftCont S) = finitaryPrecomp S p F := by
        ext x; simp only [ContinuousMap.comp_apply, finitaryPrecomp_apply, hf]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hiN : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
        have hσi : TauCeti.FinitaryPerm.toPerm p i = i + 1 := by
          have h := hσ ⟨i, Nat.lt_succ_of_lt hiN⟩
          change TauCeti.FinitaryPerm.toPerm p i = if i < N then i + 1 else 0 at h
          simpa [hiN] using h
        change f i (x (i + 1)) = f i (x (TauCeti.FinitaryPerm.toPerm p i)); rw [hσi]
      change Λ (F.comp (shiftCont S)) = Λ F; rw [heqF]; exact hΛ.2.2 p F
  exact DFunLike.congr_fun heq H

private def weightedCoordDual (S : Type*) [TopologicalSpace S] [CompactSpace S]
    (Λ : WeakDual ℝ C(ℕ → S, ℝ)) (hΛunit : Λ ∈ positiveUnitDual (ℕ → S))
    (u : C(S, ℝ)) (hu0 : ∀ s, 0 ≤ u s) (hu1 : ∀ s, u s ≤ 1)
    (c : ℝ) (hc_pos : 0 < c) (n : ℕ) : WeakDual ℝ C(ℕ → S, ℝ) :=
  StrongDual.toWeakDual (LinearMap.mkContinuous
    { toFun := fun f ↦ c⁻¹ * Λ ⟨fun x ↦ u (x n) * f x, by fun_prop⟩
      map_add' := fun f₁ f₂ ↦ by
        have : (⟨fun x : ℕ → S ↦ u (x n) * (f₁ + f₂) x, by fun_prop⟩ : C(ℕ → S, ℝ)) =
            ⟨fun x ↦ u (x n) * f₁ x, by fun_prop⟩ +
            ⟨fun x ↦ u (x n) * f₂ x, by fun_prop⟩ := by ext x; simp [mul_add]
        rw [this, map_add, mul_add]
      map_smul' := fun r f ↦ by
        have : (⟨fun x : ℕ → S ↦ u (x n) * (r • f) x, by fun_prop⟩ : C(ℕ → S, ℝ)) =
            r • ⟨fun x ↦ u (x n) * f x, by fun_prop⟩ := by ext x; simp [mul_left_comm]
        rw [this, map_smul, smul_eq_mul]; simp only [RingHom.id_apply]; ring }
    c⁻¹ fun f ↦ by
      change |c⁻¹ * Λ _| ≤ c⁻¹ * ‖f‖; rw [abs_mul, abs_of_pos (inv_pos.mpr hc_pos)]
      refine mul_le_mul_of_nonneg_left ((opNorm_le_one_of_mem_positiveUnitDual hΛunit _).trans
        ((ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x ↦ ?_)) (inv_nonneg.mpr hc_pos.le)
      simp only [ContinuousMap.coe_mk, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu0 (x n))]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hu1 (x n))).trans
        (ContinuousMap.norm_coe_le_norm f x))

private theorem weightedCoordDual_mem_positiveUnitDual {S : Type*} [TopologicalSpace S]
    [CompactSpace S] {Λ : WeakDual ℝ C(ℕ → S, ℝ)} (hΛexch : Λ ∈ exchWeakDual S)
    {u : C(S, ℝ)} (hu0 : ∀ s, 0 ≤ u s) (hu1 : ∀ s, u s ≤ 1)
    {c : ℝ} (hc_pos : 0 < c) (hc_eq : Λ (evalZeroCont u) = c) (n : ℕ) :
    weightedCoordDual S Λ (exchWeakDual_subset_positiveUnitDual S hΛexch)
        u hu0 hu1 c hc_pos n ∈ positiveUnitDual (ℕ → S) := by
  refine ⟨?_, fun f hf ↦ ?_⟩
  · change c⁻¹ * Λ _ = 1
    let p : TauCeti.FinitaryPerm := TauCeti.FinitaryPerm.ofPerm (Equiv.swap 0 n)
      (TauCeti.finite_compl_fixedBy_of_eventually_eq_self ⟨n + 1, fun m hm ↦ by
        rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]⟩)
    have : (⟨fun x : ℕ → S ↦ u (x n) * (1 : C(ℕ → S, ℝ)) x, by fun_prop⟩ : C(ℕ → S, ℝ)) =
        finitaryPrecomp S p (evalZeroCont u) := by ext x; simp [p, evalZeroCont]
    rw [this, hΛexch.2.2 p, hc_eq, inv_mul_cancel₀ hc_pos.ne']
  · change 0 ≤ c⁻¹ * Λ _
    exact mul_nonneg (inv_nonneg.mpr hc_pos.le)
      (hΛexch.2.1 _ (fun x ↦ mul_nonneg (hu0 (x n)) (hf x)))

private theorem ultrafilter_limit_mem_exchWeakDual {S : Type*} [TopologicalSpace S]
    [CompactSpace S] {Λ : WeakDual ℝ C(ℕ → S, ℝ)} (hΛexch : Λ ∈ exchWeakDual S)
    {u : C(S, ℝ)} (hu0 : ∀ s, 0 ≤ u s) (hu1 : ∀ s, u s ≤ 1)
    {c : ℝ} (hc_pos : 0 < c) (hc_eq : Λ (evalZeroCont u) = c)
    (U : Ultrafilter ℕ) (hU_le : (U : Filter ℕ) ≤ Filter.atTop) :
    ∃ Λ' ∈ exchWeakDual S,
      Tendsto (weightedCoordDual S Λ (exchWeakDual_subset_positiveUnitDual S hΛexch)
        u hu0 hu1 c hc_pos) (U : Filter ℕ) (𝓝 Λ') := by
  let M := weightedCoordDual S Λ
    (exchWeakDual_subset_positiveUnitDual S hΛexch) u hu0 hu1 c hc_pos
  obtain ⟨Λ', hΛ'_mem, hΛ'_tend⟩ := (isCompact_positiveUnitDual (ℕ → S)).ultrafilter_le_nhds'
    (U.map M) (by
      rw [Ultrafilter.mem_map]; exact Filter.mem_of_superset Filter.univ_mem fun n _ ↦
        weightedCoordDual_mem_positiveUnitDual hΛexch hu0 hu1 hc_pos hc_eq n)
  refine ⟨Λ', ⟨hΛ'_mem.1, hΛ'_mem.2, fun p f ↦ ?_⟩, hΛ'_tend⟩
  obtain ⟨N, hN⟩ := TauCeti.eventually_eq_self_of_finite_compl_fixedBy
    (TauCeti.FinitaryPerm.finite_compl_fixedBy_toPerm p)
  have hev : ∀ᶠ n in (U : Filter ℕ), M n (finitaryPrecomp S p f) = M n f := by
    refine hU_le (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩); change c⁻¹ * Λ _ = c⁻¹ * Λ _
    have : (⟨fun x : ℕ → S ↦ u (x n) * (finitaryPrecomp S p f) x, by fun_prop⟩ : C(ℕ → S, ℝ)) =
        finitaryPrecomp S p ⟨fun x ↦ u (x n) * f x, by fun_prop⟩ := by ext x; simp [hN n hn]
    rw [this, hΛexch.2.2 p]
  exact tendsto_nhds_unique (((WeakDual.eval_continuous
    (finitaryPrecomp S p f)).continuousAt.tendsto.comp hΛ'_tend).congr' hev)
    ((WeakDual.eval_continuous f).continuousAt.tendsto.comp hΛ'_tend)

private theorem extreme_mul_shift_eq_of_unit {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [T2Space S] {Λ : WeakDual ℝ C(ℕ → S, ℝ)} (hΛ : Λ ∈ extremePoints ℝ (exchWeakDual S))
    (g : C(S, ℝ)) (hg0 : ∀ s, 0 ≤ g s) (hg1 : ∀ s, g s ≤ 1) (H : C(ℕ → S, ℝ)) :
    Λ (mulHeadShift g H) = Λ (evalZeroCont g) * Λ H := by
  have hΛexch := extremePoints_subset hΛ
  have hΛunit := exchWeakDual_subset_positiveUnitDual S hΛexch
  let c : ℝ := Λ (evalZeroCont g)
  have hc0 : 0 ≤ c := hΛexch.2.1 (evalZeroCont g) (fun x ↦ hg0 (x 0))
  have hc1 : c ≤ 1 := by
    have hp := hΛexch.2.1 ((1 : C(ℕ → S, ℝ)) - evalZeroCont g) fun x ↦ sub_nonneg.mpr (hg1 (x 0))
    rw [map_sub, hΛexch.1] at hp; linarith
  have hzero : ∀ (u : C(S, ℝ)), (∀ s, 0 ≤ u s) → Λ (evalZeroCont u) = 0 →
      ∀ F : C(ℕ → S, ℝ), Λ (mulHeadShift u F) = 0 := fun u hu0 huΛ F ↦ by
    have h1 := hΛexch.2.1 (‖F‖ • evalZeroCont u - mulHeadShift u F) fun x ↦ sub_nonneg.mpr <| by
      have hFx := le_trans (le_abs_self _) (ContinuousMap.norm_coe_le_norm F (shiftCont S x))
      simpa [mulHeadShift, evalZeroCont, smul_eq_mul, mul_comm] using
        mul_le_mul_of_nonneg_left hFx (hu0 (x 0))
    have h2 := hΛexch.2.1 (mulHeadShift u F - (-‖F‖) • evalZeroCont u) fun x ↦
      sub_nonneg.mpr <| by
        have hFx := (neg_le_neg (ContinuousMap.norm_coe_le_norm F (shiftCont S x))).trans
          (neg_abs_le _)
        simpa [mulHeadShift, evalZeroCont, smul_eq_mul, mul_comm] using
          mul_le_mul_of_nonneg_left hFx (hu0 (x 0))
    rw [map_sub, map_smul, huΛ, smul_zero, zero_sub] at h1
    rw [map_sub, map_smul, huΛ, smul_zero, sub_zero] at h2; linarith
  rcases eq_or_lt_of_le hc0 with hc0_eq | hc0_lt
  · change Λ (mulHeadShift g H) = c * Λ H
    rw [← hc0_eq, zero_mul]; exact hzero g hg0 hc0_eq.symm H
  rcases eq_or_lt_of_le hc1 with hc1_eq | hc1_lt
  · have huΛ : Λ (evalZeroCont (1 - g)) = 0 := by
      rw [show evalZeroCont (1 - g) = 1 - evalZeroCont g from rfl, map_sub, hΛexch.1]
      exact sub_eq_zero.mpr hc1_eq.symm
    have h0 := hzero (1 - g) (fun s ↦ sub_nonneg.mpr (hg1 s)) huΛ H
    have heq : mulHeadShift (1 - g) H = H.comp (shiftCont S) - mulHeadShift g H := by
      ext x; simp [mulHeadShift, sub_mul]
    rw [heq, map_sub, shift_invariance_of_mem_exchWeakDual hΛexch H] at h0
    change Λ (mulHeadShift g H) = c * Λ H; rw [hc1_eq, one_mul]; linarith
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1_lt
  have h1g_eq : Λ (evalZeroCont (1 - g)) = 1 - c := by
    rw [show evalZeroCont (1 - g) = 1 - evalZeroCont g from rfl, map_sub, hΛexch.1]
  let M₁ := weightedCoordDual S Λ hΛunit g hg0 hg1 c hc0_lt
  let M₂ := weightedCoordDual S Λ hΛunit (1 - g) (fun s ↦ sub_nonneg.mpr (hg1 s))
    (fun s ↦ by simp [hg0 s]) (1 - c) h1c_pos
  have hcomb : ∀ n, c • M₁ n + (1 - c) • M₂ n = Λ := fun n ↦ DFunLike.ext _ _ fun f ↦ by
    change c * (c⁻¹ * Λ _) + (1 - c) * ((1 - c)⁻¹ * Λ _) = Λ f
    rw [← mul_assoc, mul_inv_cancel₀ hc0_lt.ne', one_mul,
      ← mul_assoc, mul_inv_cancel₀ h1c_pos.ne', one_mul, ← map_add]
    congr 1; ext x; simp [sub_mul]
  let U : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  have hU_le : (U : Filter ℕ) ≤ Filter.atTop := Ultrafilter.of_le Filter.atTop
  obtain ⟨Λ₁, hΛ₁_exch, hΛ₁_tend⟩ :=
    ultrafilter_limit_mem_exchWeakDual hΛexch hg0 hg1 hc0_lt rfl U hU_le
  obtain ⟨Λ₂, hΛ₂_exch, hΛ₂_tend⟩ := ultrafilter_limit_mem_exchWeakDual hΛexch
    (fun s ↦ sub_nonneg.mpr (hg1 s)) (fun s ↦ by simp [hg0 s]) h1c_pos h1g_eq U hU_le
  have hΛ_comb : c • Λ₁ + (1 - c) • Λ₂ = Λ := DFunLike.ext _ _ fun f ↦ by
    have t1 := ((WeakDual.eval_continuous f).continuousAt.tendsto.comp hΛ₁_tend).const_mul c
    have t2 := ((WeakDual.eval_continuous f).continuousAt.tendsto.comp hΛ₂_tend).const_mul (1 - c)
    have heq_f : (fun x ↦ c * ((fun x ↦ x f) ∘ M₁) x + (1 - c) * ((fun x ↦ x f) ∘ M₂) x) =
        fun _ ↦ Λ f := funext fun n ↦ DFunLike.congr_fun (hcomb n) f
    have t12 := t1.add t2; rw [heq_f] at t12; exact tendsto_nhds_unique t12 tendsto_const_nhds
  have hΛ₁_eq : Λ₁ = Λ := (mem_extremePoints_iff_left.mp hΛ).2 Λ₁ hΛ₁_exch Λ₂ hΛ₂_exch
    ⟨c, 1 - c, hc0_lt, h1c_pos, add_sub_cancel c 1, hΛ_comb⟩
  have hL₁_norm : ∀ F : C(ℕ → S, ℝ), |Λ (mulHeadShift g F)| ≤ ‖F‖ := fun F ↦ by
    refine (opNorm_le_one_of_mem_positiveUnitDual hΛunit _).trans
      ((ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x ↦ ?_)
    simp only [mulHeadShift, ContinuousMap.coe_mk, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (hg0 (x 0))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg1 (x 0))).trans
      (ContinuousMap.norm_coe_le_norm F (shiftCont S x))
  let L₁ : WeakDual ℝ C(ℕ → S, ℝ) := StrongDual.toWeakDual (LinearMap.mkContinuous
    { toFun := fun F ↦ Λ (mulHeadShift g F)
      map_add' := fun F₁ F₂ ↦ by
        have : mulHeadShift g (F₁ + F₂) = mulHeadShift g F₁ + mulHeadShift g F₂ := by
          ext x; simp [mulHeadShift, mul_add]
        rw [this, map_add]
      map_smul' := fun r F ↦ by
        have : mulHeadShift g (r • F) = r • mulHeadShift g F := by
          ext x; simp [mulHeadShift, mul_left_comm]
        rw [this, map_smul]; rfl }
    1 fun F ↦ by rw [one_mul, Real.norm_eq_abs]; exact hL₁_norm F)
  have hL₂_norm : ∀ F : C(ℕ → S, ℝ), |(c • Λ) F| ≤ ‖F‖ := fun F ↦ by
    change |c * Λ F| ≤ ‖F‖; rw [abs_mul, abs_of_nonneg hc0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans
      (opNorm_le_one_of_mem_positiveUnitDual hΛunit F)
  have heq : L₁ = c • Λ := eq_of_eq_on_cylProducts L₁ (c • Λ) hL₁_norm hL₂_norm fun F hF ↦ by
    obtain ⟨s, f, hf⟩ := hF; let N : ℕ := s.sup id + 1
    have hev : ∀ᶠ n in (U : Filter ℕ), Λ (mulHeadShift g F) = c * M₁ n F := by
      refine hU_le (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
      let emb : Fin (N + 1) ↪ ℕ := ⟨fun i ↦ if i.val = 0 then n else i.val - 1,
        fun i j hij ↦ by
          ext; by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp [hi, hj] at hij <;>
            omega⟩
      obtain ⟨σ, hσfin, hσ⟩ := Equiv.Perm.exists_finite_compl_fixedBy_apply_eq
        (⟨Fin.val, Fin.val_injective⟩ : Fin (N + 1) ↪ ℕ) emb
      let p : TauCeti.FinitaryPerm := TauCeti.FinitaryPerm.ofPerm σ hσfin
      have heq_F :
          finitaryPrecomp S p (mulHeadShift g F) = ⟨fun x ↦ g (x n) * F x, by fun_prop⟩ := by
        ext x
        have hσ0 : TauCeti.FinitaryPerm.toPerm p 0 = n := by
          have h := hσ ⟨0, Nat.zero_lt_succ N⟩
          change TauCeti.FinitaryPerm.toPerm p 0 = if (0 : ℕ) = 0 then n else 0 - 1 at h
          simpa using h
        have hσi : ∀ i ∈ s, TauCeti.FinitaryPerm.toPerm p (i + 1) = i := fun i hi ↦ by
          have hiN : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
          have h := hσ ⟨i + 1, Nat.add_lt_add_right hiN 1⟩
          change TauCeti.FinitaryPerm.toPerm p (i + 1) =
            if i + 1 = 0 then n else i + 1 - 1 at h
          simpa using h
        change g (x (TauCeti.FinitaryPerm.toPerm p 0)) *
          F (fun k ↦ x (TauCeti.FinitaryPerm.toPerm p (k + 1))) = g (x n) * F x
        rw [hσ0, hf, hf x]; congr 1
        exact Finset.prod_congr rfl fun i hi ↦ congrArg (f i) (congrArg x (hσi i hi))
      have hΛ_eq := hΛexch.2.2 p (mulHeadShift g F); rw [heq_F] at hΛ_eq
      change Λ (mulHeadShift g F) = c * (c⁻¹ * Λ _)
      rw [← mul_assoc, mul_inv_cancel₀ hc0_lt.ne', one_mul, hΛ_eq]
    have htend_rhs : Tendsto (fun n ↦ c * M₁ n F) (U : Filter ℕ) (𝓝 (c * Λ F)) := by
      rw [← hΛ₁_eq]
      exact ((WeakDual.eval_continuous F).continuousAt.tendsto.comp hΛ₁_tend).const_mul c
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev) htend_rhs
  exact DFunLike.congr_fun heq H

private theorem extreme_mul_shift_eq {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    {Λ : WeakDual ℝ C(ℕ → S, ℝ)} (hΛ : Λ ∈ extremePoints ℝ (exchWeakDual S))
    (g : C(S, ℝ)) (H : C(ℕ → S, ℝ)) : Λ (mulHeadShift g H) = Λ (evalZeroCont g) * Λ H := by
  have hΛexch := extremePoints_subset hΛ
  let M : ℝ := ‖g‖ + 1; have hM_pos : 0 < M := by positivity
  let g' : C(S, ℝ) := (1 / (2 * M)) • (g + ContinuousMap.const S M)
  have hg'0 : ∀ s, 0 ≤ g' s := fun s ↦ by
    have h1 : -‖g‖ ≤ -|g s| := neg_le_neg (ContinuousMap.norm_coe_le_norm g s)
    have h2 : -|g s| ≤ g s := neg_abs_le (g s)
    simp only [g', ContinuousMap.coe_smul, ContinuousMap.add_apply, ContinuousMap.const_apply,
      Pi.smul_apply, smul_eq_mul]; exact mul_nonneg (by positivity) (by linarith)
  have hg'1 : ∀ s, g' s ≤ 1 := fun s ↦ by
    have h1 := le_trans (le_abs_self _) (ContinuousMap.norm_coe_le_norm g s)
    simp only [g', ContinuousMap.coe_smul, ContinuousMap.add_apply, ContinuousMap.const_apply,
      Pi.smul_apply, smul_eq_mul, one_div]; rw [inv_mul_le_iff₀ (by positivity)]; linarith
  have hunit := extreme_mul_shift_eq_of_unit hΛ g' hg'0 hg'1 H
  have hlhs_eq : mulHeadShift g' H =
      (1 / (2 * M)) • mulHeadShift g H + (1 / 2 : ℝ) • H.comp (shiftCont S) := by
    ext x; simp [g', mulHeadShift]; field_simp
  have hrhs_eq : evalZeroCont g' =
      (1 / (2 * M)) • evalZeroCont g + (1 / 2 : ℝ) • (1 : C(ℕ → S, ℝ)) := by
    ext x; simp [g', evalZeroCont]; field_simp
  rw [hlhs_eq, hrhs_eq, map_add, map_smul, map_smul,
    shift_invariance_of_mem_exchWeakDual hΛexch H,
    map_add, map_smul, map_smul, hΛexch.1] at hunit
  simp only [smul_eq_mul, mul_one] at hunit
  exact mul_left_cancel₀ (one_div_ne_zero (by positivity)) (by linarith :
    (1 / (2 * M)) * Λ (mulHeadShift g H) = (1 / (2 * M)) * (Λ (evalZeroCont g) * Λ H))

private theorem extreme_mem_range_iidWeakDual {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [T2Space S] {Λ : WeakDual ℝ C(ℕ → S, ℝ)} (hΛ : Λ ∈ extremePoints ℝ (exchWeakDual S)) :
    Λ ∈ Set.range (iidWeakDual S) := by
  have hΛexch := extremePoints_subset hΛ
  have hΛunit := exchWeakDual_subset_positiveUnitDual S hΛexch
  let L₀ : C(S, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ Λ (evalZeroCont g)
      map_add' := fun g₁ g₂ ↦ map_add Λ (evalZeroCont g₁) (evalZeroCont g₂)
      map_smul' := fun r g ↦ by
        rw [show evalZeroCont (r • g) = r • evalZeroCont g from rfl, map_smul]; rfl }
  obtain ⟨Q, hQ⟩ := exists_baireProbabilityMeasure_of_positiveLinearFunctional
    L₀ hΛexch.1 (fun g hg ↦ hΛexch.2.1 _ (fun x ↦ hg (x 0)))
  have hfin_prod : ∀ (n : ℕ) (h : Fin n → C(S, ℝ)),
      Λ ⟨fun x ↦ ∏ i : Fin n, h i (x i),
          continuous_finset_prod_aux Finset.univ (fun (i : Fin n) (x : ℕ → S) ↦ h i (x i))
            fun i _ ↦ (h i).continuous.comp (continuous_apply (i : ℕ))⟩ =
        ∏ i : Fin n, @MeasureTheory.integral S ℝ _ _ (TauCeti.baire S) Q.1 (h i) := by
    intro n; induction n with
    | zero => intro _; simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact hΛexch.1
    | succ n ih =>
      intro h
      let H' : C(ℕ → S, ℝ) := ⟨fun x ↦ ∏ j : Fin n, h j.succ (x j),
        continuous_finset_prod_aux Finset.univ (fun (j : Fin n) (x : ℕ → S) ↦ h j.succ (x j))
          fun j _ ↦ (h j.succ).continuous.comp (continuous_apply (j : ℕ))⟩
      have heq : (⟨fun x : ℕ → S ↦ ∏ i : Fin (n + 1), h i (x i),
          continuous_finset_prod_aux Finset.univ (fun (i : Fin (n + 1)) (x : ℕ → S) ↦ h i (x i))
            fun i _ ↦ (h i).continuous.comp (continuous_apply (i : ℕ))⟩ : C(ℕ → S, ℝ)) =
          mulHeadShift (h 0) H' := by
        ext x
        simp only [H', mulHeadShift, shiftCont, ContinuousMap.coe_mk, Fin.prod_univ_succ,
          Fin.val_zero, Fin.val_succ]
      have h0 : Λ (evalZeroCont (h 0)) =
          @MeasureTheory.integral S ℝ _ _ (TauCeti.baire S) Q.1 (h 0) := (hQ (h 0)).symm
      rw [heq, extreme_mul_shift_eq hΛ (h 0) H', h0, ih (fun j ↦ h j.succ), Fin.prod_univ_succ]
  refine ⟨Q, (eq_of_eq_on_cylProducts Λ (iidWeakDual S Q)
    (opNorm_le_one_of_mem_positiveUnitDual hΛunit) (abs_iidWeakDual_le_norm Q)
    fun H hH ↦ ?_).symm⟩
  obtain ⟨s, f, hf⟩ := hH; let N : ℕ := s.sup id + 1
  let h : Fin N → C(S, ℝ) := fun i ↦ if i.val ∈ s then f i.val else 1
  let H' : C(ℕ → S, ℝ) := ⟨fun x ↦ ∏ i : Fin N, h i (x i),
    continuous_finset_prod_aux Finset.univ (fun (i : Fin N) (x : ℕ → S) ↦ h i (x i))
      fun i _ ↦ (h i).continuous.comp (continuous_apply (i : ℕ))⟩
  have hsubN : s ⊆ Finset.range N := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have hprod_id : ∀ (a : ℕ → ℝ) (g' : Fin N → ℝ),
      (∀ i : Fin N, g' i = if i.val ∈ s then a i.val else 1) →
      (∏ i : Fin N, g' i) = ∏ i ∈ s, a i := fun a g' hg' ↦ by
    have h1 : (∏ i : Fin N, g' i) = ∏ i ∈ Finset.range N, (if i ∈ s then a i else 1) := by
      rw [← Fin.prod_univ_eq_prod_range (fun i ↦ if i ∈ s then a i else 1) N]
      exact Finset.prod_congr rfl fun i _ ↦ hg' i
    rw [h1, ← Finset.prod_subset hsubN fun i _ hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    exact Finset.prod_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h
  have heq_H : H = H' := by
    ext x; rw [hf x]; symm
    exact hprod_id (fun i ↦ f i (x i)) (fun i ↦ h i (x i)) fun i ↦ by
      by_cases hi : i.val ∈ s <;> simp [h, hi]
  have heq_int : (∏ i : Fin N, @MeasureTheory.integral S ℝ _ _ (TauCeti.baire S) Q.1 (h i)) =
      ∏ i ∈ s, @MeasureTheory.integral S ℝ _ _ (TauCeti.baire S) Q.1 (f i) := by
    let : MeasurableSpace S := TauCeti.baire S
    exact hprod_id (fun i ↦ ∫ y, f i y ∂(Q : Measure S)) (fun i ↦ ∫ y, h i y ∂(Q : Measure S))
      fun i ↦ by by_cases hi : i.val ∈ s <;> simp [h, hi]
  calc Λ H = Λ H' := congrArg Λ heq_H
    _ = ∏ i : Fin N, @MeasureTheory.integral S ℝ _ _ (TauCeti.baire S) Q.1 (h i) := hfin_prod N h
    _ = ∏ i ∈ s, @MeasureTheory.integral S ℝ _ _ (TauCeti.baire S) Q.1 (f i) := heq_int
    _ = iidWeakDual S Q H := by
        simp_rw [iidWeakDual_apply, hf]; exact (integral_infinitePi_cylProduct Q s f).symm

private theorem prefixLaw_eq_baireWeakMixture_of_barycenter_eq
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → S) (hX_meas : ∀ n, @Measurable Ω S _ (TauCeti.baire S) (X n))
    (μ : @ProbabilityMeasure (@ProbabilityMeasure S (TauCeti.baire S))
      (baireWeakMeasurableSpace S))
    (hΛ : ∀ f : C(ℕ → S, ℝ), ∫ ω, f (fun n ↦ X n ω) ∂P = barycenterWeakDual S μ f) (k : ℕ) :
    @TauCeti.Probability.prefixLaw Ω S _ (TauCeti.baire S) P X k = baireWeakMixture μ.1 k := by
  let : MeasurableSpace S := TauCeti.baire S
  have hmFin : @TauCeti.baire (Fin k → S) Pi.topologicalSpace = MeasurableSpace.pi :=
    baire_pi_eq_pi_baire_of_type (Fin k) S
  have hX_fin : Measurable (fun ω (i : Fin k) ↦ X i.val ω) :=
    Measurable.of_eval fun i ↦ hX_meas i.val
  have : IsProbabilityMeasure (prefixLaw P X k) := by
    rw [prefixLaw_def, blockLaw_def]
    exact (Measure.isProbabilityMeasure_map_iff hX_fin.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (baireWeakMixture μ.1 k) :=
    @isProbabilityMeasure_baireWeakMixture S _ _ _ μ.1 μ.2 k
  refine eq_of_forall_integral_baire_eq hmFin
    (prefixLaw P X k) (baireWeakMixture μ.1 k) fun φ ↦ ?_
  let fφ : C(ℕ → S, ℝ) := ⟨fun x ↦ φ (fun i : Fin k ↦ x i), by fun_prop⟩
  have hlhs : ∫ y : Fin k → S, φ y ∂(prefixLaw P X k) = ∫ ω, fφ (fun n ↦ X n ω) ∂P := by
    rw [prefixLaw_def, blockLaw_def,
      integral_map hX_fin.aemeasurable (hmFin ▸ φ.measurable_baire).aestronglyMeasurable]; rfl
  have hrhs : ∫ y : Fin k → S, φ y ∂(baireWeakMixture μ.1 k) = barycenterWeakDual S μ fφ := by
    rw [@integral_baireWeakMixture S _ _ _ μ.1 μ.2 k φ]; change _ = ∫ Q, iidWeakDual S Q fφ ∂μ.1
    congr 1; ext Q; simp only [iidWeakDual_apply, fφ, ContinuousMap.coe_mk]
    have hproj : Measurable (fun x : ℕ → S ↦ fun i : Fin k ↦ x i) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply i.val
    rw [← TauCeti.MeasureTheory.map_prefixProj_infinitePi_const Q k,
      integral_map hproj.aemeasurable (hmFin ▸ φ.measurable_baire).aestronglyMeasurable]
  rw [hlhs, hrhs, hΛ fφ]

private theorem map_prefixProj_bind_infinitePi_eq_baireWeakMixture
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (μ : @Measure (@ProbabilityMeasure S (TauCeti.baire S)) (baireWeakMeasurableSpace S))
    [hμ : @IsProbabilityMeasure _ (baireWeakMeasurableSpace S) μ] (k : ℕ) :
    (let : MeasurableSpace S := TauCeti.baire S
      let ν : Measure (ProbabilityMeasure S) :=
        @Measure.map _ _ (baireWeakMeasurableSpace S) ProbabilityMeasure.instMeasurableSpace id μ
      (ν.bind fun Q ↦ Measure.infinitePi fun _ : ℕ ↦ (Q : Measure S)).map (prefixProj S k)) =
      baireWeakMixture μ k := by
  let : MeasurableSpace S := TauCeti.baire S
  have hid : @Measurable (ProbabilityMeasure S) (ProbabilityMeasure S)
      (baireWeakMeasurableSpace S) ProbabilityMeasure.instMeasurableSpace id := by
    rw [baire_baireWeakTopology_eq_giry S]; exact measurable_id
  let ν : Measure (ProbabilityMeasure S) :=
    @Measure.map _ _ (baireWeakMeasurableSpace S) ProbabilityMeasure.instMeasurableSpace id μ
  have : IsProbabilityMeasure ν := (@Measure.isProbabilityMeasure_map_iff _ _
    (baireWeakMeasurableSpace S) ProbabilityMeasure.instMeasurableSpace
    μ id hid.aemeasurable).2 hμ
  have : IsProbabilityMeasure (ν.bind fun Q ↦ Measure.infinitePi fun _ : ℕ ↦ (Q : Measure S)) :=
    MeasureTheory.isProbabilityMeasure_bind
      TauCeti.MeasureTheory.measurable_infinitePi_const.aemeasurable
      (Eventually.of_forall fun _ ↦ inferInstance)
  have : IsProbabilityMeasure
      ((ν.bind fun Q ↦ Measure.infinitePi fun _ : ℕ ↦ (Q : Measure S)).map (prefixProj S k)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_prefixProj k).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (baireWeakMixture μ k) := isProbabilityMeasure_baireWeakMixture μ k
  refine MeasureTheory.ext_of_generate_finite
    (Set.univ.pi '' Set.pi Set.univ fun _ : Fin k ↦ {s : Set S | MeasurableSet s})
    generateFrom_pi.symm isPiSystem_pi ?_ (by simp)
  rintro _ ⟨B, hB, rfl⟩; have hBm : ∀ i, MeasurableSet (B i) := fun i ↦ hB i (mem_univ i)
  have h1 := TauCeti.MeasureTheory.map_prefixProj_bind_infinitePi_pi ν B hBm
  have hmeas_prod : Measurable (fun Q : ProbabilityMeasure S ↦ ∏ i, (Q : Measure S) (B i)) :=
    Finset.measurable_prod Finset.univ
      fun i _ ↦ (Measure.measurable_coe (hBm i)).comp measurable_subtype_coe
  have h2 : (∫⁻ Q, ∏ i, (Q : Measure S) (B i) ∂ν) =
      ∫⁻ Q : ProbabilityMeasure S, ∏ i, (Q : Measure S) (B i) ∂μ :=
    @MeasureTheory.lintegral_map _ _ (baireWeakMeasurableSpace S)
      ProbabilityMeasure.instMeasurableSpace μ _ id hmeas_prod hid
  have h3 : (baireWeakMixture μ k) (Set.univ.pi B) =
      ∫⁻ Q : ProbabilityMeasure S, ∏ i, (Q : Measure S) (B i) ∂μ := by
    rw [baireWeakMixture_apply μ k (MeasurableSet.univ_pi hBm)]
    exact lintegral_congr_ae
      (Eventually.of_forall fun Q ↦ Measure.pi_pi (fun _ : Fin k ↦ (Q : Measure S)) B)
  exact h1.trans (h2.trans h3.symm)

private theorem pathLaw_map_permReindex_eq {S : Type*}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → S) [MeasurableSpace S] (hX_meas : ∀ n, Measurable (X n))
    (hX_exch : Exchangeable P X) (p : TauCeti.FinitaryPerm) :
    (pathLaw P X).map (permReindex (TauCeti.FinitaryPerm.toPerm p)) = pathLaw P X := by
  have hX_path : Measurable (fun ω n ↦ X n ω) := Measurable.of_eval hX_meas
  have hpath_prob : IsProbabilityMeasure (pathLaw P X) := by
    rw [pathLaw_def]
    exact (Measure.isProbabilityMeasure_map_iff hX_path.aemeasurable).2 inferInstance
  obtain ⟨N, hN⟩ := TauCeti.eventually_eq_self_of_finite_compl_fixedBy
    (TauCeti.FinitaryPerm.finite_compl_fixedBy_toPerm p)
  have hperm_meas : Measurable (permReindex (α := S) (TauCeti.FinitaryPerm.toPerm p)) :=
    measurable_reindex _
  have : IsProbabilityMeasure ((pathLaw P X).map (permReindex (TauCeti.FinitaryPerm.toPerm p))) :=
    (Measure.isProbabilityMeasure_map_iff hperm_meas.aemeasurable).2 hpath_prob
  refine measure_eq_of_prefixProj_map_eq fun m ↦ ?_; let K : ℕ := max m N
  have hlt_K : ∀ i : Fin K, TauCeti.FinitaryPerm.toPerm p i.val < K := fun i ↦ by
    by_contra hge; rw [not_lt] at hge
    have hinj := (TauCeti.FinitaryPerm.toPerm p).injective
      (hN _ (le_trans (le_max_right m N) hge))
    omega
  have hinv_lt_K : ∀ i : Fin K, (TauCeti.FinitaryPerm.toPerm p)⁻¹ i.val < K := fun i ↦ by
    by_contra hge; rw [not_lt] at hge
    have hfix := hN _ (le_trans (le_max_right m N) hge)
    have happ : TauCeti.FinitaryPerm.toPerm p ((TauCeti.FinitaryPerm.toPerm p)⁻¹ i.val) = i.val :=
      (TauCeti.FinitaryPerm.toPerm p).apply_symm_apply i.val; omega
  let τ : Equiv.Perm (Fin K) :=
    { toFun := fun i ↦ ⟨TauCeti.FinitaryPerm.toPerm p i.val, hlt_K i⟩
      invFun := fun i ↦ ⟨(TauCeti.FinitaryPerm.toPerm p)⁻¹ i.val, hinv_lt_K i⟩
      left_inv := fun i ↦ Fin.ext (Equiv.symm_apply_apply _ i.val)
      right_inv := fun i ↦ Fin.ext (Equiv.apply_symm_apply _ i.val) }
  let cut : (Fin K → S) → (Fin m → S) := fun y i ↦ y (i.castLE (le_max_left m N))
  have hcut_meas : Measurable cut :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (i.castLE (le_max_left m N))
  have hcut_map := congrArg (Measure.map cut) (hX_exch K τ)
  have hlhs_cut : (blockLaw P X fun i : Fin K ↦ (τ i).val).map cut =
      ((pathLaw P X).map (permReindex (TauCeti.FinitaryPerm.toPerm p))).map (prefixProj S m) := by
    rw [blockLaw_def, pathLaw_def,
      Measure.map_map hcut_meas (Measurable.of_eval fun i ↦ hX_meas (τ i).val),
      Measure.map_map (measurable_prefixProj m) hperm_meas,
      Measure.map_map ((measurable_prefixProj m).comp hperm_meas) hX_path]; rfl
  have hrhs_cut : (prefixLaw P X K).map cut = (pathLaw P X).map (prefixProj S m) := by
    rw [prefixLaw_def, blockLaw_def, pathLaw_def,
      Measure.map_map hcut_meas (Measurable.of_eval fun i ↦ hX_meas i.val),
      Measure.map_map (measurable_prefixProj m) hX_path]; rfl
  rw [hlhs_cut, hrhs_cut] at hcut_map; exact hcut_map

/-- **Hewitt–Savage Representation Theorem (1955) on Compact Hausdorff Baire Spaces.**
Let $S$ be a compact Hausdorff space, $(\Omega, \mathcal{F}, P)$ a probability space, and
$X = (X_n)_{n \in \mathbb{N}}$ an exchangeable sequence of Baire-measurable maps
$X_n : \Omega \to S$. Then there exists a unique Baire probability measure $\mu$ on
`(@ProbabilityMeasure S (TauCeti.baire S), baireWeakMeasurableSpace S)` such that for every
$k \in \mathbb{N}$, the $k$-prefix law of $X$ equals `baireWeakMixture μ k`. -/
theorem existsUnique_baireWeak_mixingMeasure_of_exchangeable
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → S) (hX_meas : ∀ n, @Measurable Ω S _ (TauCeti.baire S) (X n))
    (hX_exch : @TauCeti.Probability.Exchangeable Ω S _ (TauCeti.baire S) P X) :
    ∃! μ : @Measure (@ProbabilityMeasure S (TauCeti.baire S)) (baireWeakMeasurableSpace S),
      @IsProbabilityMeasure _ (baireWeakMeasurableSpace S) μ ∧
        ∀ k : ℕ, @TauCeti.Probability.prefixLaw Ω S _ (TauCeti.baire S) P X k =
          baireWeakMixture μ k := by
  let : MeasurableSpace S := TauCeti.baire S
  have hmPi : @TauCeti.baire (ℕ → S) Pi.topologicalSpace = MeasurableSpace.pi :=
    baire_pi_eq_pi_baire S
  have hX_path : Measurable (fun ω n ↦ X n ω) := Measurable.of_eval hX_meas
  have hint_path : ∀ f : C(ℕ → S, ℝ), Integrable (fun ω ↦ f (fun n ↦ X n ω)) P := fun f ↦
    Integrable.of_bound ((hmPi ▸ f.measurable_baire).comp hX_path).aestronglyMeasurable
      ‖f‖ (Eventually.of_forall fun ω ↦ ContinuousMap.norm_coe_le_norm f _)
  let ΛX : WeakDual ℝ C(ℕ → S, ℝ) := StrongDual.toWeakDual (LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ ω, f (fun n ↦ X n ω) ∂P
      map_add' := fun f g ↦ integral_add (hint_path f) (hint_path g)
      map_smul' := fun c f ↦ by
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact integral_const_mul c _ }
    1 fun f ↦ by
      rw [one_mul, Real.norm_eq_abs]
      calc |∫ ω, f (fun n ↦ X n ω) ∂P|
          ≤ ∫ ω, |f (fun n ↦ X n ω)| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Ω, ‖f‖ ∂P := integral_mono (hint_path f).abs (integrable_const ‖f‖)
            fun ω ↦ by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f _
        _ = ‖f‖ := by simp)
  have hΛX_mem : ΛX ∈ exchWeakDual S := by
    refine ⟨by change ∫ ω, (1 : C(ℕ → S, ℝ)) _ ∂P = 1; simp,
      fun f hf ↦ integral_nonneg fun ω ↦ hf _, fun p f ↦ ?_⟩
    change (∫ ω, (finitaryPrecomp S p f) (fun k ↦ X k ω) ∂P) = ∫ ω, f (fun k ↦ X k ω) ∂P
    simp only [finitaryPrecomp_apply]
    have hfm : Measurable f := hmPi ▸ f.measurable_baire
    have h1 : (∫ ω, f (fun k ↦ X (TauCeti.FinitaryPerm.toPerm p k) ω) ∂P) =
        ∫ x, f (permReindex (TauCeti.FinitaryPerm.toPerm p) x) ∂(pathLaw P X) :=
      (integral_map hX_path.aemeasurable
        (hfm.comp (measurable_reindex _)).aestronglyMeasurable).symm
    have h2 : (∫ x, f (permReindex (TauCeti.FinitaryPerm.toPerm p) x) ∂(pathLaw P X)) =
        ∫ x, f x ∂((pathLaw P X).map (permReindex (TauCeti.FinitaryPerm.toPerm p))) :=
      (integral_map (measurable_reindex _).aemeasurable hfm.aestronglyMeasurable).symm
    have h3 : (∫ x, f x ∂(pathLaw P X)) = ∫ ω, f (fun k ↦ X k ω) ∂P :=
      integral_map hX_path.aemeasurable hfm.aestronglyMeasurable
    rw [h1, h2, pathLaw_map_permReindex_eq P X hX_meas hX_exch p, h3]
  have hKM : ΛX ∈ closure (convexHull ℝ (extremePoints ℝ (exchWeakDual S))) := by
    let : LocallyConvexSpace ℝ (WeakDual ℝ C(ℕ → S, ℝ)) := WeakBilin.locallyConvexSpace
    rw [closure_convexHull_extremePoints (isCompact_exchWeakDual S) (convex_exchWeakDual S)]
    exact hΛX_mem
  have hsub_range : closure (convexHull ℝ (extremePoints ℝ (exchWeakDual S))) ⊆
      Set.range (barycenterWeakDual S) := by
    refine (isClosed_range_barycenterWeakDual S).closure_subset_iff.mpr
      (convexHull_min (fun Λ hΛ ↦ ?_) (convex_range_barycenterWeakDual S))
    obtain ⟨Q, rfl⟩ := extreme_mem_range_iidWeakDual hΛ
    exact iidWeakDual_mem_range_barycenterWeakDual S Q
  obtain ⟨μ, hμ⟩ := hsub_range hKM
  refine ⟨μ.1, ⟨μ.2, fun k ↦ prefixLaw_eq_baireWeakMixture_of_barycenter_eq P X hX_meas μ
    (fun f ↦ DFunLike.congr_fun hμ.symm f) k⟩, ?_⟩
  rintro μ' ⟨hμ'_prob, hμ'_eq⟩
  let ν₁ := @Measure.map _ _ (baireWeakMeasurableSpace S)
    ProbabilityMeasure.instMeasurableSpace id μ'
  let ν₂ := @Measure.map _ _ (baireWeakMeasurableSpace S)
    ProbabilityMeasure.instMeasurableSpace id μ.1
  have hid : @Measurable (ProbabilityMeasure S) (ProbabilityMeasure S)
      (baireWeakMeasurableSpace S) ProbabilityMeasure.instMeasurableSpace id := by
    rw [baire_baireWeakTopology_eq_giry S]; exact measurable_id
  have : IsProbabilityMeasure ν₁ := (@Measure.isProbabilityMeasure_map_iff _ _
    (baireWeakMeasurableSpace S) ProbabilityMeasure.instMeasurableSpace
    μ' id hid.aemeasurable).2 hμ'_prob
  have : IsProbabilityMeasure ν₂ := (@Measure.isProbabilityMeasure_map_iff _ _
    (baireWeakMeasurableSpace S) ProbabilityMeasure.instMeasurableSpace
    μ.1 id hid.aemeasurable).2 μ.2
  have hM₁_prob : IsProbabilityMeasure
      (ν₁.bind fun Q ↦ Measure.infinitePi fun _ : ℕ ↦ (Q : Measure S)) :=
    MeasureTheory.isProbabilityMeasure_bind
      TauCeti.MeasureTheory.measurable_infinitePi_const.aemeasurable
      (Eventually.of_forall fun _ ↦ inferInstance)
  have hM_eq : (ν₁.bind fun Q ↦ Measure.infinitePi fun _ : ℕ ↦ (Q : Measure S)) =
      (ν₂.bind fun Q ↦ Measure.infinitePi fun _ : ℕ ↦ (Q : Measure S)) := by
    refine measure_eq_of_prefixProj_map_eq fun k ↦ ?_
    rw [@map_prefixProj_bind_infinitePi_eq_baireWeakMixture S _ _ _ μ' hμ'_prob k,
      @map_prefixProj_bind_infinitePi_eq_baireWeakMixture S _ _ _ μ.1 μ.2 k, ← hμ'_eq k]
    exact prefixLaw_eq_baireWeakMixture_of_barycenter_eq P X hX_meas μ
      (fun f ↦ DFunLike.congr_fun hμ.symm f) k
  have hν_eq : ν₁ = ν₂ := TauCeti.MeasureTheory.Measure.ext_of_bind_infinitePi_eq hM_eq
  refine @Measure.ext _ (baireWeakMeasurableSpace S) _ _ fun s hs ↦ ?_
  have hs_giry : MeasurableSet[ProbabilityMeasure.instMeasurableSpace] s := by
    rwa [← baire_baireWeakTopology_eq_giry S]
  have h1 : ν₁ s = μ' s := by
    rw [@Measure.map_apply _ _ (baireWeakMeasurableSpace S)
      ProbabilityMeasure.instMeasurableSpace μ' id hid s hs_giry, preimage_id]
  have h2 : ν₂ s = μ.1 s := by
    rw [@Measure.map_apply _ _ (baireWeakMeasurableSpace S)
      ProbabilityMeasure.instMeasurableSpace μ.1 id hid s hs_giry, preimage_id]
  rw [← h1, ← h2, hν_eq]

/-- For any compact Hausdorff space $S$ and any Baire probability measure $Q$ on $S$, the
coordinate process on $(S^{\mathbb{N}}, Q^{\otimes \mathbb{N}})$ is Baire-measurable and
exchangeable, and its unique Baire weak mixing measure is the Dirac point mass $\delta_Q$. -/
theorem baireWeak_mixingMeasure_infinitePi {S : Type*} [TopologicalSpace S]
    [CompactSpace S] [T2Space S] (Q : @ProbabilityMeasure S (TauCeti.baire S)) :
    let : MeasurableSpace S := TauCeti.baire S
    let P : Measure (ℕ → S) := Measure.infinitePi fun _ : ℕ ↦ (Q : Measure S)
    let X : ℕ → (ℕ → S) → S := fun n x ↦ x n
    (∀ n, Measurable (X n)) ∧
      TauCeti.Probability.Exchangeable P X ∧
      (∀ k : ℕ, TauCeti.Probability.prefixLaw P X k =
        baireWeakMixture (@Measure.dirac _ (baireWeakMeasurableSpace S) Q) k) := by
  let : MeasurableSpace S := TauCeti.baire S
  refine ⟨fun n ↦ measurable_pi_apply n, fun n σ ↦ ?_, fun k ↦ ?_⟩
  · rw [prefixLaw_def, blockLaw_def, blockLaw_def]
    rw [Measure.map_infinitePi_infinitePi_of_inj (fun i j h ↦ σ.injective (Fin.ext h)),
      Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective]
  · rw [baireWeakMixture_dirac Q k, prefixLaw_def, blockLaw_def]
    exact TauCeti.MeasureTheory.map_prefixProj_infinitePi_const Q k

end HewittSavageTheorem

end PaperLib.ProbabilityTheory
