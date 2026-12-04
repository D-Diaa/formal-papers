/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.RandomDynamicalSystem.Letac
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.InfinitePi

/-!
# Finite Products and Concrete Witnesses for Uniformly Contracting Random Dynamical Systems

This module establishes finite-product closure for uniformly contracting i.i.d. random dynamical
systems and constructs concrete non-vacuity and sharpness witnesses on the compact unit interval
$[0, 1] \subset \mathbb{R}$, all proved unconditionally under standard Lean axioms.

## Main definitions

* `Dynamics.rdsPi`: coordinatewise finite-product random dynamical system on `ι → M`.
* `Dynamics.boolCoinShift`: the one-sided shift on `ℕ → Bool`.
* `Dynamics.fairBoolCoinMeasure`: the fair Bernoulli product probability measure on `ℕ → Bool`.
* `Dynamics.dyadicAffineStep`, `Dynamics.dyadicAffineRDS`: the dyadic affine contraction maps and
  corresponding random dynamical system on `[0, 1]`.
* `Dynamics.identityRDS`: the deterministic identity random dynamical system on `[0, 1]`.

## Main results

* `Dynamics.isUniformContractionRDS_pi`, `Dynamics.map_rdsCodingMap_pi_eq_pi`: preservation of
  uniform contraction under finite products and identification of the unique stationary
  distribution as the product measure `Measure.pi`.
* `Dynamics.measurePreserving_boolCoinShift`: measure-preservation of `Dynamics.boolCoinShift`
  under `Dynamics.fairBoolCoinMeasure`.
* `Dynamics.isUniformContractionRDS_dyadicAffineRDS`, `Dynamics.exists_isUniformContractionRDS`:
  positive `[Nontrivial]` non-vacuity witness on `[0, 1]` with contraction rate `1 / 2`.
* `Dynamics.isIIDContinuousRDS_identityRDS`, `Dynamics.not_isUniformContractionRDS_identityRDS`,
  `Dynamics.exists_not_isUniformContractionRDS`: negative `[Nontrivial]` sharpness witness on
  `[0, 1]`.

## References

* L. Arnold, *Random Dynamical Systems*, Springer-Verlag, Berlin, 1998,
  DOI `10.1007/978-3-662-12878-7`.
* P. Diaconis and D. Freedman, *Iterated random functions*, SIAM Review 41 (1999), 45–76,
  DOI `10.1137/s0036144598338446`.
* Y. Kifer, *Ergodic Theory of Random Transformations*, Birkhäuser, Boston, 1986,
  DOI `10.1007/978-1-4684-9175-3`.
* G. Letac, *A contraction principle for certain Markov chains and its applications*,
  Contemporary Mathematics, Vol. 50, AMS, 1986, DOI `10.1090/conm/050/841098`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Dynamics

/-! ### 1. Finite-Product Preservation of Uniform Contraction RDS -/

section ProductRDS

variable {ι Ω M : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
  [MetricSpace M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M]

/-- Coordinatewise finite-product random dynamical system on `ι → M` induced by a family
`φ : ι → ℕ → Ω → M → M`. -/
@[expose]
def rdsPi (φ : ι → ℕ → Ω → M → M) (t : ℕ) (ω : Ω) (x : ι → M) (i : ι) : M :=
  φ i t ω (x i)

omit [Fintype ι] [Nonempty ι] [MeasurableSpace Ω] [MetricSpace M] [CompactSpace M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] in
/-- Explicit equational unfolding of `Dynamics.rdsPi`. -/
lemma rdsPi_def (φ : ι → ℕ → Ω → M → M) (t : ℕ) (ω : Ω) (x : ι → M) (i : ι) :
    rdsPi φ t ω x i = φ i t ω (x i) :=
  rfl

omit [Fintype ι] [Nonempty ι] [MeasurableSpace Ω] [MetricSpace M] [CompactSpace M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] in
/-- Evaluation of `Dynamics.rdsPi` at coordinate `i : ι`. -/
@[simp, grind =]
lemma rdsPi_apply (φ : ι → ℕ → Ω → M → M) (t : ℕ) (ω : Ω) (x : ι → M) (i : ι) :
    rdsPi φ t ω x i = φ i t ω (x i) :=
  rfl

omit [Fintype ι] [Nonempty ι] [CompactSpace M] [Nonempty M] [BorelSpace M] in
private lemma iIndepFun_rdsStepMap_slices [Finite ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : Ω → Ω} {φ : ι → ℕ → Ω → M → M} {r : ℝ}
    (h : ∀ i : ι, IsUniformContractionRDS P θ (φ i) r)
    (hind : iIndepFun (fun p : ι × ℕ ↦
      rdsStepMap θ (φ p.1) (h p.1).isIIDContinuousRDS.continuous_one p.2) P)
    (hm_coord : ∀ p : ι × ℕ,
      Measurable (rdsStepMap θ (φ p.1) (h p.1).isIIDContinuousRDS.continuous_one p.2)) :
    iIndepFun (fun t : ℕ ↦ fun ω (i : ι) ↦
      rdsStepMap θ (φ i) (h i).isIIDContinuousRDS.continuous_one t ω) P := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [iIndepFun_iff_finset]
  intro s
  have hm_s : ∀ t : s, AEMeasurable (fun ω (i : ι) ↦
      rdsStepMap θ (φ i) (h i).isIIDContinuousRDS.continuous_one t.1 ω) P :=
    fun t ↦ (Measurable.of_eval fun i ↦ hm_coord (i, t.1)).aemeasurable
  change iIndepFun (fun (t : s) ω (i : ι) ↦
    rdsStepMap θ (φ i) (h i).isIIDContinuousRDS.continuous_one t.1 ω) P
  rw [iIndepFun_iff_map_fun_eq_pi_map hm_s]
  -- Step 1: Restrict joint independence to `S = Finset.univ ×ˢ s`.
  let S : Finset (ι × ℕ) := Finset.univ ×ˢ s
  have hind_S := hind.restrict S
  have hmap_S := hind_S.map_fun_eq_pi_map (fun (p : S) ↦ (hm_coord p.1).aemeasurable)
  -- Step 2: Compare both sides on measurable rectangles via `Measure.pi_eq`.
  symm
  refine Measure.pi_eq fun E hE ↦ ?_
  rw [Measure.map_apply (Measurable.of_eval fun t ↦ Measurable.of_eval fun i ↦
    hm_coord (i, t.1)) (MeasurableSet.univ_pi hE)]
  have hslice_eq : ∀ t : s,
      P.map (fun ω (i : ι) ↦
        rdsStepMap θ (φ i) (h i).isIIDContinuousRDS.continuous_one t.1 ω) =
      Measure.pi (fun i : ι ↦
        P.map (rdsStepMap θ (φ i) (h i).isIIDContinuousRDS.continuous_one t.1)) := by
    intro t
    have hind_it : iIndepFun (fun i : ι ↦
        rdsStepMap θ (φ i) (h i).isIIDContinuousRDS.continuous_one t.1) P :=
      hind.precomp (g := fun i : ι ↦ (i, t.1)) fun _ _ h' ↦ (Prod.mk.inj h').1
    exact hind_it.map_fun_eq_pi_map (fun i ↦ (hm_coord (i, t.1)).aemeasurable)
  -- Step 3: Reindex between `(t : s) → (ι → C(M, M))` and `(p : S) → C(M, M)` via `e`.
  let e : ((t : s) → (ι → C(M, M))) ≃ᵐ ((p : S) → C(M, M)) :=
    { toFun := fun f p ↦ f ⟨p.1.2, (Finset.mem_product.mp p.2).2⟩ p.1.1
      invFun := fun g t i ↦ g ⟨(i, t.1), Finset.mem_product.mpr ⟨Finset.mem_univ i, t.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := Measurable.of_eval fun p ↦
        (measurable_pi_apply p.1.1).comp (measurable_pi_apply _)
      measurable_invFun := Measurable.of_eval fun t ↦ Measurable.of_eval fun i ↦
        measurable_pi_apply _ }
  have he_push : P.map (fun ω (t : s) (i : ι) ↦
      rdsStepMap θ (φ i) (h i).isIIDContinuousRDS.continuous_one t.1 ω) =
      (Measure.pi fun p : S ↦
        P.map (rdsStepMap θ (φ p.1.1) (h p.1.1).isIIDContinuousRDS.continuous_one p.1.2)).map
        e.symm := by
    rw [← hmap_S, Measure.map_map e.symm.measurable (Measurable.of_eval fun p ↦ hm_coord p.1)]
    rfl
  have hpi_eq : Measure.pi (fun t : s ↦
        P.map (fun ω (i : ι) ↦
          rdsStepMap θ (φ i) (h i).isIIDContinuousRDS.continuous_one t.1 ω)) =
      (Measure.pi fun p : S ↦
        P.map (rdsStepMap θ (φ p.1.1) (h p.1.1).isIIDContinuousRDS.continuous_one p.1.2)).map
        e.symm := by
    have hcomp_pi : (Measure.pi fun t : s ↦
        Measure.pi fun i : ι ↦
          P.map (rdsStepMap θ (φ i) (h i).isIIDContinuousRDS.continuous_one t.1)).map e =
        Measure.pi fun p : S ↦
          P.map (rdsStepMap θ (φ p.1.1) (h p.1.1).isIIDContinuousRDS.continuous_one p.1.2) := by
      symm
      refine Measure.pi_eq fun B hB ↦ ?_
      rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hB)]
      have hpre : e ⁻¹' (Set.univ.pi B) =
          Set.univ.pi fun t : s ↦ Set.univ.pi fun i : ι ↦
            B ⟨(i, t.1), Finset.mem_product.mpr ⟨Finset.mem_univ i, t.2⟩⟩ := by
        ext f
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, e,
          MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Subtype.forall, Prod.forall]
        exact ⟨fun hB' t ht i ↦ hB' i t (Finset.mem_product.mpr ⟨Finset.mem_univ i, ht⟩),
          fun hB' i t hit ↦ hB' t (Finset.mem_product.mp hit).2 i⟩
      rw [hpre, Measure.pi_pi]
      simp_rw [Measure.pi_pi]
      let eIdx : (s × ι) ≃ S :=
        { toFun := fun q ↦ ⟨(q.2, q.1.1), Finset.mem_product.mpr ⟨Finset.mem_univ q.2, q.1.2⟩⟩
          invFun := fun p ↦ (⟨p.1.2, (Finset.mem_product.mp p.2).2⟩, p.1.1)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Fintype.prod_prod_type']
      exact Fintype.prod_equiv eIdx _ _ (fun _ ↦ rfl)
    simp_rw [hslice_eq]
    rw [← hcomp_pi, Measure.map_map e.symm.measurable e.measurable]
    simp
  rw [← Measure.map_apply (Measurable.of_eval fun t ↦ Measurable.of_eval fun i ↦
    hm_coord (i, t.1)) (MeasurableSet.univ_pi hE), he_push.trans hpi_eq.symm, Measure.pi_pi]

omit [Nonempty M] in
/-- **Finite-product preservation of uniform contraction RDS**: if `φ i` are uniformly contracting
RDSs over `(Ω, P, θ)` with common contraction rate `r < 1` whose coordinate one-step maps
`(i, t) ↦ rdsStepMap θ (φ i) _ t` are mutually independent across `ι × ℕ`, then `rdsPi φ` is a
uniform contraction RDS on `ι → M` with rate `r`. -/
theorem isUniformContractionRDS_pi {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : Ω → Ω} {φ : ι → ℕ → Ω → M → M} {r : ℝ}
    (h : ∀ i : ι, IsUniformContractionRDS P θ (φ i) r)
    (hind : iIndepFun (fun p : ι × ℕ ↦
      rdsStepMap θ (φ p.1) (h p.1).isIIDContinuousRDS.continuous_one p.2) P) :
    IsUniformContractionRDS P θ (rdsPi φ) r := by
  -- Step 1: Inherit measure preservation, cocycle laws, and one-step continuity coordinatewise.
  have i₀ : ι := Classical.arbitrary ι
  have hmp : MeasurePreserving θ P P := (h i₀).isIIDContinuousRDS.measurePreserving
  have hcoc : IsRandomCocycle θ (rdsPi φ) := by
    refine ⟨fun t ↦ ?_, fun ω x ↦ ?_, fun t s ω x ↦ ?_⟩
    · refine Measurable.of_eval fun i ↦ ?_
      have hmi := (h i).isIIDContinuousRDS.isRandomCocycle.measurable t
      exact hmi.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    · ext i
      exact (h i).isIIDContinuousRDS.isRandomCocycle.apply_zero ω (x i)
    · ext i
      exact (h i).isIIDContinuousRDS.isRandomCocycle.apply_add t s ω (x i)
  have hcont : ∀ ω, Continuous (rdsPi φ 1 ω) := fun ω ↦
    continuous_pi fun i ↦ ((h i).isIIDContinuousRDS.continuous_one ω).comp (continuous_apply i)
  -- Step 2: Assemble measurable product-map constructor `mkPiMap` and prove time independence.
  let mkPiMap : (ι → C(M, M)) → C(ι → M, ι → M) := fun f ↦
    ⟨fun x i ↦ f i (x i), continuous_pi fun i ↦ (f i).continuous.comp (continuous_apply i)⟩
  have hm_mkPiMap : Measurable mkPiMap := by
    rw [ContinuousMap.measurable_iff_eval]
    intro x
    refine Measurable.of_eval fun i ↦ ?_
    exact (ContinuousMap.measurable_eval (x i)).comp (measurable_pi_apply i)
  have hm_coord : ∀ p : ι × ℕ,
      Measurable (rdsStepMap θ (φ p.1) (h p.1).isIIDContinuousRDS.continuous_one p.2) :=
    fun p ↦ measurable_rdsStepMap hmp.measurable
      ((h p.1).isIIDContinuousRDS.isRandomCocycle.measurable 1)
      (h p.1).isIIDContinuousRDS.continuous_one p.2
  have hind_t : iIndepFun (rdsStepMap θ (rdsPi φ) hcont) P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun t ↦
      measurable_rdsStepMap hmp.measurable (hcoc.measurable 1) hcont t)]
    have hind_slices := iIndepFun_rdsStepMap_slices h hind hm_coord
    have hcomp_eq : rdsStepMap θ (rdsPi φ) hcont =
        fun t ↦ mkPiMap ∘ (fun ω (i : ι) ↦
          rdsStepMap θ (φ i) (h i).isIIDContinuousRDS.continuous_one t ω) := by
      ext t ω x i
      rfl
    have hcomp_indep : iIndepFun (rdsStepMap θ (rdsPi φ) hcont) P := by
      rw [hcomp_eq]
      exact hind_slices.comp (fun _ ↦ mkPiMap) (fun _ ↦ hm_mkPiMap)
    exact hcomp_indep.map_fun_eq_infinitePi_map (fun t ↦
      measurable_rdsStepMap hmp.measurable (hcoc.measurable 1) hcont t)
  -- Step 3: Verify the uniform contraction inequality in the supremum metric on `ι → M`.
  refine ⟨⟨hmp, hcoc, hcont, hind_t⟩, (h i₀).rate_nonneg, (h i₀).rate_lt_one, fun ω x y ↦ ?_⟩
  rw [dist_pi_le_iff (mul_nonneg (h i₀).rate_nonneg dist_nonneg)]
  intro i
  calc dist (rdsPi φ 1 ω x i) (rdsPi φ 1 ω y i)
      = dist (φ i 1 ω (x i)) (φ i 1 ω (y i)) := rfl
    _ ≤ r * dist (x i) (y i) := (h i).dist_one_le ω (x i) (y i)
    _ ≤ r * dist x y := mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) (h i₀).rate_nonneg

omit [Nonempty ι] [CompactSpace M] [Nonempty M] in
private lemma rdsPi_one_preimage_pi_measure {P : Measure Ω}
    {θ : Ω → Ω} {φ : ι → ℕ → Ω → M → M} {r : ℝ}
    (h : ∀ i : ι, IsUniformContractionRDS P θ (φ i) r)
    (hind : iIndepFun (fun p : ι × ℕ ↦
      rdsStepMap θ (φ p.1) (h p.1).isIIDContinuousRDS.continuous_one p.2) P)
    {E : ι → Set M} (hE : ∀ i, MeasurableSet (E i)) (x : ι → M) :
    P ((fun ω ↦ (ω, x)) ⁻¹'
        ((fun q : Ω × (ι → M) ↦ rdsPi φ 1 q.1 q.2) ⁻¹' Set.univ.pi E)) =
      ∏ i : ι, P ((fun ω ↦ φ i 1 ω (x i)) ⁻¹' E i) := by
  have hpre : (fun ω ↦ (ω, x)) ⁻¹'
        ((fun q : Ω × (ι → M) ↦ rdsPi φ 1 q.1 q.2) ⁻¹' Set.univ.pi E) =
      ⋂ i : ι, (fun ω ↦ φ i 1 ω (x i)) ⁻¹' E i := by
    ext ω
    simp [rdsPi_apply]
  rw [hpre]
  have hind0 : iIndepFun (fun i : ι ↦
      rdsStepMap θ (φ i) (h i).isIIDContinuousRDS.continuous_one 0) P :=
    hind.precomp (g := fun i : ι ↦ (i, 0)) fun _ _ h' ↦ (Prod.mk.inj h').1
  have hind_x : iIndepFun (fun i : ι ↦ fun ω ↦ φ i 1 ω (x i)) P := by
    have hcomp : (fun i : ι ↦ fun ω ↦ φ i 1 ω (x i)) =
        fun i ↦ (fun f : C(M, M) ↦ f (x i)) ∘
          rdsStepMap θ (φ i) (h i).isIIDContinuousRDS.continuous_one 0 := by
      ext i ω
      simp [rdsStepMap_apply]
    rw [hcomp]
    exact hind0.comp (fun i f ↦ f (x i)) (fun i ↦ ContinuousMap.measurable_eval (x i))
  have hms : ∀ i : ι, i ∈ (Finset.univ : Finset ι) →
      MeasurableSet[(inferInstance : MeasurableSpace M).comap (fun ω ↦ φ i 1 ω (x i))]
        ((fun ω ↦ φ i 1 ω (x i)) ⁻¹' E i) :=
    fun i _ ↦ ⟨E i, hE i, rfl⟩
  exact hind_x.meas_iInter (fun i ↦ hms i (Finset.mem_univ i))

/-- Identification of the unique stationary probability measure of `rdsPi φ` with the finite
product measure `Measure.pi (fun i ↦ P.map (rdsCodingMap θ (φ i) p))`. -/
theorem map_rdsCodingMap_pi_eq_pi {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : Ω → Ω} {φ : ι → ℕ → Ω → M → M} {r : ℝ}
    (h : ∀ i : ι, IsUniformContractionRDS P θ (φ i) r)
    (hind : iIndepFun (fun p : ι × ℕ ↦
      rdsStepMap θ (φ p.1) (h p.1).isIIDContinuousRDS.continuous_one p.2) P)
    (p : M) :
    P.map (rdsCodingMap θ (rdsPi φ) (fun _ ↦ p)) =
      Measure.pi (fun i : ι ↦ P.map (rdsCodingMap θ (φ i) p)) := by
  -- Step 1: Reduce to kernel invariance of the product of marginal coding laws via Letac's theorem.
  have hpi := isUniformContractionRDS_pi h hind
  symm
  refine stationary_eq_map_rdsCodingMap hpi (fun _ ↦ p) ?_
  let m : ι → Measure M := fun i ↦ P.map (rdsCodingMap θ (φ i) p)
  have hm_inv : ∀ i : ι,
      (rdsTransitionKernel P (φ i)
        ((h i).isIIDContinuousRDS.isRandomCocycle.measurable 1)).Invariant (m i) :=
    fun i ↦ invariant_map_rdsCodingMap (h i) p
  change (rdsTransitionKernel P (rdsPi φ)
    (hpi.isIIDContinuousRDS.isRandomCocycle.measurable 1)) ∘ₘ (Measure.pi m) = Measure.pi m
  rw [comp_rdsTransitionKernel_eq_map_prod]
  -- Step 2: Check equality on measurable rectangles using Tonelli and time-0 independence.
  symm
  refine Measure.pi_eq fun E hE ↦ ?_
  have hmeas_pi : Measurable fun q : Ω × (ι → M) ↦ rdsPi φ 1 q.1 q.2 :=
    hpi.isIIDContinuousRDS.isRandomCocycle.measurable 1
  rw [Measure.map_apply hmeas_pi (MeasurableSet.univ_pi hE),
    Measure.prod_apply_symm (hmeas_pi (MeasurableSet.univ_pi hE))]
  simp_rw [rdsPi_one_preimage_pi_measure h hind hE]
  -- Step 3: Convert to Bochner integrals and factor via `integral_fintype_prod_eq_prod`.
  have hmeas_f : ∀ i : ι, Measurable fun y : M ↦ P ((fun ω ↦ φ i 1 ω y) ⁻¹' E i) := by
    intro i
    have hK : Measurable fun y : M ↦
        (rdsTransitionKernel P (φ i)
          ((h i).isIIDContinuousRDS.isRandomCocycle.measurable 1) y) (E i) :=
      (rdsTransitionKernel P (φ i)
        ((h i).isIIDContinuousRDS.isRandomCocycle.measurable 1)).measurable_coe (hE i)
    have heq : (fun y : M ↦ P ((fun ω ↦ φ i 1 ω y) ⁻¹' E i)) =
        fun y : M ↦ (rdsTransitionKernel P (φ i)
          ((h i).isIIDContinuousRDS.isRandomCocycle.measurable 1) y) (E i) := by
      ext y
      rw [rdsTransitionKernel_apply,
        Measure.map_apply ((h i).isIIDContinuousRDS.isRandomCocycle.measurable_eval 1 y) (hE i)]
    rwa [heq]
  have hreal_prod : ∀ x : ι → M,
      (∏ i : ι, P ((fun ω ↦ φ i 1 ω (x i)) ⁻¹' E i)) =
        ENNReal.ofReal (∏ i : ι, (P ((fun ω ↦ φ i 1 ω (x i)) ⁻¹' E i)).toReal) := by
    intro x
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ ENNReal.toReal_nonneg)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
  simp_rw [hreal_prod]
  have hint_prod : Integrable (fun x : ι → M ↦
      ∏ i : ι, (P ((fun ω ↦ φ i 1 ω (x i)) ⁻¹' E i)).toReal) (Measure.pi m) := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun x ↦ ?_)
    · refine (Finset.measurable_prod Finset.univ fun i _ ↦ ?_).aestronglyMeasurable
      exact (ENNReal.measurable_toReal.comp (hmeas_f i)).comp (measurable_pi_apply i)
    · rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ ENNReal.toReal_nonneg)]
      refine Finset.prod_induction (p := fun y : ℝ ↦ 0 ≤ y ∧ y ≤ 1) _
        (fun a b ha hb ↦ ⟨mul_nonneg ha.1 hb.1, by nlinarith⟩) ⟨zero_le_one, le_rfl⟩
        (fun i _ ↦ ⟨ENNReal.toReal_nonneg,
          ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)⟩) |>.2
  have hfubini : ∫ x : ι → M, ∏ i : ι, (P ((fun ω ↦ φ i 1 ω (x i)) ⁻¹' E i)).toReal
      ∂(Measure.pi m) =
      ∏ i : ι, ∫ y : M, (P ((fun ω ↦ φ i 1 ω y) ⁻¹' E i)).toReal ∂(m i) :=
    integral_fintype_prod_eq_prod (fun i y ↦ (P ((fun ω ↦ φ i 1 ω y) ⁻¹' E i)).toReal)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_prod
      (Filter.Eventually.of_forall fun x ↦ Finset.prod_nonneg fun i _ ↦ ENNReal.toReal_nonneg),
    hfubini,
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)]
  -- Step 4: Match each coordinate factor to `m i (E i)` using stationarity of `m i`.
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hint_i : Integrable (fun y : M ↦ (P ((fun ω ↦ φ i 1 ω y) ⁻¹' E i)).toReal) (m i) := by
    refine Integrable.of_bound (ENNReal.measurable_toReal.comp (hmeas_f i)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  rw [ofReal_integral_eq_lintegral_ofReal hint_i
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
  have hinv_i := congr_arg (fun ν : Measure M ↦ ν (E i)) (hm_inv i).def
  rw [Measure.bind_apply (hE i) (Kernel.aemeasurable _)] at hinv_i
  rw [← hinv_i]
  refine lintegral_congr fun y ↦ ?_
  rw [ENNReal.ofReal_toReal (measure_ne_top P _), rdsTransitionKernel_apply,
    Measure.map_apply ((h i).isIIDContinuousRDS.isRandomCocycle.measurable_eval 1 y) (hE i)]

end ProductRDS

/-! ### 2. Non-Vacuity and Sharpness Witnesses on $[0, 1]$ -/

section Witnesses

/-- The one-sided shift map $(\sigma \omega)_k = \omega_{k + 1}$ on
$\mathbb{N} \to \mathrm{Bool}$. -/
@[expose]
def boolCoinShift (ω : ℕ → Bool) (k : ℕ) : Bool :=
  ω (k + 1)

/-- Explicit equational unfolding of `Dynamics.boolCoinShift`. -/
lemma boolCoinShift_def (ω : ℕ → Bool) (k : ℕ) :
    boolCoinShift ω k = ω (k + 1) :=
  rfl

/-- Evaluation of `Dynamics.boolCoinShift`. -/
@[simp, grind =]
lemma boolCoinShift_apply (ω : ℕ → Bool) (k : ℕ) :
    boolCoinShift ω k = ω (k + 1) :=
  rfl

/-- Iterates of `Dynamics.boolCoinShift`: $(\sigma^t \omega)_k = \omega_{k + t}$. -/
@[simp, grind =]
lemma boolCoinShift_iterate_apply (t : ℕ) (ω : ℕ → Bool) (k : ℕ) :
    boolCoinShift^[t] ω k = ω (k + t) := by
  induction t generalizing ω with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih]
    simp [boolCoinShift_apply, Nat.add_assoc]

/-- The fair Bernoulli product probability measure on $\mathbb{N} \to \mathrm{Bool}$. -/
@[expose]
noncomputable def fairBoolCoinMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦
    ProbabilityTheory.bernoulliMeasure true false ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩

/-- `Dynamics.fairBoolCoinMeasure` is a probability measure. -/
instance instIsProbabilityMeasureFairBoolCoinMeasure :
    IsProbabilityMeasure fairBoolCoinMeasure := by
  dsimp only [fairBoolCoinMeasure]
  infer_instance

/-- The one-sided shift `Dynamics.boolCoinShift` preserves `Dynamics.fairBoolCoinMeasure`. -/
theorem measurePreserving_boolCoinShift :
    MeasurePreserving boolCoinShift fairBoolCoinMeasure fairBoolCoinMeasure where
  measurable := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1)
  map_eq := Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective

/-- One-step dyadic affine contraction on the compact unit interval $[0, 1]$:
$x \mapsto x / 2$ if $b = \mathrm{false}$, and $x \mapsto x / 2 + 1 / 2$ if $b = \mathrm{true}$. -/
@[expose]
noncomputable def dyadicAffineStep (b : Bool) (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨x.1 / 2 + if b then (1 / 2 : ℝ) else 0, by
    have hx0 : 0 ≤ x.1 := x.2.1
    have hx1 : x.1 ≤ 1 := x.2.2
    cases b <;> simp <;> constructor <;> linarith⟩

/-- Evaluation of `Dynamics.dyadicAffineStep`. -/
@[simp, grind =]
lemma dyadicAffineStep_coe (b : Bool) (x : Set.Icc (0 : ℝ) 1) :
    (dyadicAffineStep b x : ℝ) = x.1 / 2 + if b then (1 / 2 : ℝ) else 0 :=
  rfl

/-- The dyadic affine random dynamical system on $[0, 1]$ driven by `Dynamics.boolCoinShift`. -/
@[expose]
noncomputable def dyadicAffineRDS : ℕ → (ℕ → Bool) → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1
  | 0, _, x => x
  | t + 1, ω, x => dyadicAffineStep (ω t) (dyadicAffineRDS t ω x)

/-- Base case of `Dynamics.dyadicAffineRDS`. -/
@[simp, grind =]
lemma dyadicAffineRDS_zero (ω : ℕ → Bool) (x : Set.Icc (0 : ℝ) 1) :
    dyadicAffineRDS 0 ω x = x :=
  rfl

/-- Recursive step of `Dynamics.dyadicAffineRDS`. -/
@[simp, grind =]
lemma dyadicAffineRDS_succ (t : ℕ) (ω : ℕ → Bool) (x : Set.Icc (0 : ℝ) 1) :
    dyadicAffineRDS (t + 1) ω x = dyadicAffineStep (ω t) (dyadicAffineRDS t ω x) :=
  rfl

/-- The dyadic affine RDS on $[0, 1]$ over `(ℕ → Bool, fairBoolCoinMeasure, boolCoinShift)` is a
uniform contraction RDS with contraction rate $1 / 2$. -/
theorem isUniformContractionRDS_dyadicAffineRDS :
    IsUniformContractionRDS fairBoolCoinMeasure boolCoinShift dyadicAffineRDS (1 / 2) := by
  -- Step 1: Establish continuity and joint measurability of the one-step maps and the cocycle.
  have hcont_step : ∀ b : Bool, Continuous (dyadicAffineStep b) := fun b ↦
    Continuous.subtype_mk
      ((continuous_subtype_val.div_const 2).add continuous_const) _
  have hmeas_step : Measurable fun p : Bool × Set.Icc (0 : ℝ) 1 ↦ dyadicAffineStep p.1 p.2 := by
    refine Measurable.subtype_mk ?_
    have h1 : Measurable fun p : Bool × Set.Icc (0 : ℝ) 1 ↦ p.2.1 / 2 :=
      (measurable_subtype_coe.comp measurable_snd).div_const 2
    have h2 : Measurable fun p : Bool × Set.Icc (0 : ℝ) 1 ↦
        if p.1 then (1 / 2 : ℝ) else 0 :=
      (measurable_of_countable fun b : Bool ↦ if b then (1 / 2 : ℝ) else 0).comp measurable_fst
    exact h1.add h2
  have hcoc : IsRandomCocycle boolCoinShift dyadicAffineRDS := by
    refine ⟨fun t ↦ ?_, fun _ _ ↦ rfl, fun t s ω x ↦ ?_⟩
    · induction t with
      | zero => exact measurable_snd
      | succ t ih =>
        exact hmeas_step.comp (((measurable_pi_apply t).comp measurable_fst).prodMk ih)
    · induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.succ_add, dyadicAffineRDS_succ, dyadicAffineRDS_succ, ih,
          boolCoinShift_iterate_apply, Nat.add_comm]
  -- Step 2: Deduce mutual independence of the one-step maps from the product coin measure.
  have hcont1 : ∀ ω : ℕ → Bool, Continuous (dyadicAffineRDS 1 ω) := fun ω ↦ hcont_step (ω 0)
  have hind_eval : iIndepFun (fun t : ℕ ↦ fun ω : ℕ → Bool ↦ ω t) fairBoolCoinMeasure := by
    have h_eq : fairBoolCoinMeasure.map (fun (ω : ℕ → Bool) (t : ℕ) ↦ ω t) =
        Measure.infinitePi (fun t : ℕ ↦ fairBoolCoinMeasure.map (fun ω : ℕ → Bool ↦ ω t)) := by
      have h_id : (fun (ω : ℕ → Bool) (t : ℕ) ↦ ω t) = id := rfl
      rw [h_id, Measure.map_id]
      have hmarg : ∀ t : ℕ, fairBoolCoinMeasure.map (fun ω : ℕ → Bool ↦ ω t) =
          ProbabilityTheory.bernoulliMeasure true false
            ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩ := fun t ↦
        Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦
          ProbabilityTheory.bernoulliMeasure true false
            ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩) t
      simp_rw [hmarg]
      rfl
    exact (iIndepFun_iff_map_fun_eq_infinitePi_map (fun t ↦ measurable_pi_apply t)).mpr h_eq
  let stepOfBool : Bool → C(Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) 1) :=
    fun b ↦ ⟨dyadicAffineStep b, hcont_step b⟩
  have hind_step : iIndepFun (rdsStepMap boolCoinShift dyadicAffineRDS hcont1)
      fairBoolCoinMeasure := by
    have hcomp : rdsStepMap boolCoinShift dyadicAffineRDS hcont1 =
        fun t ↦ stepOfBool ∘ (fun ω : ℕ → Bool ↦ ω t) := by
      ext t ω x
      simp [rdsStepMap_apply, stepOfBool, dyadicAffineRDS_succ]
    rw [hcomp]
    exact hind_eval.comp (fun _ ↦ stepOfBool) (fun _ ↦ measurable_of_countable _)
  -- Step 3: Verify the Lipschitz contraction bound with rate `1 / 2`.
  refine ⟨⟨measurePreserving_boolCoinShift, hcoc, hcont1, hind_step⟩,
    by norm_num, by norm_num, fun ω x y ↦ ?_⟩
  simp only [dyadicAffineRDS_succ, dyadicAffineRDS_zero, Subtype.dist_eq, Real.dist_eq,
    dyadicAffineStep_coe]
  have hsub : (x.1 / 2 + if ω 0 then (1 / 2 : ℝ) else 0) -
      (y.1 / 2 + if ω 0 then (1 / 2 : ℝ) else 0) = (1 / 2 : ℝ) * (x.1 - y.1) := by ring
  rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private lemma nontrivial_unitInterval : Nontrivial (Set.Icc (0 : ℝ) 1) :=
  ⟨⟨⟨0, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩, fun h ↦ by
    have h01 : (0 : ℝ) = 1 := congr_arg Subtype.val h
    norm_num at h01⟩⟩

/-- Positive non-vacuity witness: there exists a nontrivial compact metric Borel space $M$
(namely $[0, 1]$) and a uniform contraction RDS on $M$ with rate $1 / 2$. -/
theorem exists_isUniformContractionRDS :
    ∃ (Ω M : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (_ : MetricSpace M) (_ : CompactSpace M) (_ : Nonempty M) (_ : Nontrivial M)
      (_ : MeasurableSpace M) (_ : BorelSpace M)
      (θ : Ω → Ω) (φ : ℕ → Ω → M → M) (r : ℝ),
      IsUniformContractionRDS P θ φ r :=
  ⟨ℕ → Bool, Set.Icc (0 : ℝ) 1, inferInstance, fairBoolCoinMeasure, inferInstance,
    inferInstance, inferInstance, ⟨⟨0, by norm_num, by norm_num⟩⟩, nontrivial_unitInterval,
    inferInstance, inferInstance, boolCoinShift, dyadicAffineRDS, 1 / 2,
    isUniformContractionRDS_dyadicAffineRDS⟩

/-- The deterministic identity RDS $\varphi_{\mathrm{id}}(t, \omega, x) = x$ on $[0, 1]$. -/
@[expose]
def identityRDS (_t : ℕ) (_ω : ℕ → Bool) (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  x

/-- Evaluation of `Dynamics.identityRDS`. -/
@[simp, grind =]
lemma identityRDS_apply (t : ℕ) (ω : ℕ → Bool) (x : Set.Icc (0 : ℝ) 1) :
    identityRDS t ω x = x :=
  rfl

/-- The deterministic identity RDS on $[0, 1]$ is an i.i.d. continuous RDS. -/
theorem isIIDContinuousRDS_identityRDS :
    IsIIDContinuousRDS fairBoolCoinMeasure boolCoinShift identityRDS := by
  have hcoc : IsRandomCocycle boolCoinShift identityRDS :=
    ⟨fun _ ↦ measurable_snd, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  have hcont : ∀ ω, Continuous (identityRDS 1 ω) := fun _ ↦ continuous_id
  have hind : iIndepFun (rdsStepMap boolCoinShift identityRDS hcont) fairBoolCoinMeasure := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun t ↦
      measurable_rdsStepMap measurePreserving_boolCoinShift.measurable
        (hcoc.measurable 1) hcont t)]
    have hconst : ∀ t, rdsStepMap boolCoinShift identityRDS hcont t =
        fun _ ↦ ContinuousMap.id (Set.Icc (0 : ℝ) 1) := fun _ ↦ by
      ext ω x
      rfl
    simp_rw [hconst]
    have h1 : fairBoolCoinMeasure.map
        (fun _ : ℕ → Bool ↦ fun _ : ℕ ↦ ContinuousMap.id (Set.Icc (0 : ℝ) 1)) =
        Measure.dirac (fun _ : ℕ ↦ ContinuousMap.id (Set.Icc (0 : ℝ) 1)) := by
      rw [Measure.map_const, measure_univ, one_smul]
    have h2 : (fun _ : ℕ ↦ fairBoolCoinMeasure.map
        (fun _ : ℕ → Bool ↦ ContinuousMap.id (Set.Icc (0 : ℝ) 1))) =
        fun _ : ℕ ↦ Measure.dirac (ContinuousMap.id (Set.Icc (0 : ℝ) 1)) := by
      ext _ s
      rw [Measure.map_const, measure_univ, one_smul]
    rw [h1, h2]
    refine Measure.eq_infinitePi
      (fun _ : ℕ ↦ Measure.dirac (ContinuousMap.id (Set.Icc (0 : ℝ) 1))) fun s E hE ↦ ?_
    rw [Measure.dirac_apply' _ (MeasurableSet.pi s.countable_toSet fun i _ ↦ hE i)]
    by_cases hmem : (fun _ : ℕ ↦ ContinuousMap.id (Set.Icc (0 : ℝ) 1)) ∈ (s : Set ℕ).pi E
    · rw [Set.indicator_of_mem hmem, Pi.one_apply]
      symm
      refine Finset.prod_eq_one fun i hi ↦ ?_
      rw [Measure.dirac_apply' _ (hE i), Set.indicator_of_mem (hmem i hi), Pi.one_apply]
    · rw [Set.indicator_of_notMem hmem]
      simp only [Set.mem_pi, Finset.mem_coe] at hmem
      push Not at hmem
      obtain ⟨i, hi, hni⟩ := hmem
      symm
      refine Finset.prod_eq_zero hi ?_
      rw [Measure.dirac_apply' _ (hE i), Set.indicator_of_notMem hni]
  exact ⟨measurePreserving_boolCoinShift, hcoc, hcont, hind⟩

/-- Sharpness counterexample: the identity RDS on the nontrivial compact interval $[0, 1]$ fails
`IsUniformContractionRDS` for every contraction rate $r \in \mathbb{R}$. -/
theorem not_isUniformContractionRDS_identityRDS (r : ℝ) :
    ¬ IsUniformContractionRDS fairBoolCoinMeasure boolCoinShift identityRDS r := by
  intro h
  have hle := h.dist_one_le (fun _ ↦ false)
    ⟨0, by norm_num, by norm_num⟩ ⟨1, by norm_num, by norm_num⟩
  simp only [identityRDS_apply, Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_one,
    mul_one] at hle
  linarith [h.rate_lt_one]

/-- Negative non-vacuity witness: there exists an i.i.d. continuous RDS on a nontrivial compact
metric Borel space ($[0, 1]$) that is not uniformly contracting for any rate $r \in \mathbb{R}$. -/
theorem exists_not_isUniformContractionRDS :
    ∃ (Ω M : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (_ : MetricSpace M) (_ : CompactSpace M) (_ : Nonempty M) (_ : Nontrivial M)
      (_ : MeasurableSpace M) (_ : BorelSpace M)
      (θ : Ω → Ω) (φ : ℕ → Ω → M → M),
      IsIIDContinuousRDS P θ φ ∧ ∀ r : ℝ, ¬ IsUniformContractionRDS P θ φ r :=
  ⟨ℕ → Bool, Set.Icc (0 : ℝ) 1, inferInstance, fairBoolCoinMeasure, inferInstance,
    inferInstance, inferInstance, ⟨⟨0, by norm_num, by norm_num⟩⟩, nontrivial_unitInterval,
    inferInstance, inferInstance, boolCoinShift, identityRDS,
    isIIDContinuousRDS_identityRDS, not_isUniformContractionRDS_identityRDS⟩

end Witnesses

end Dynamics
