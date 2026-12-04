module

public import PaperLib.Probability.RandomMatrix.MetricTriple.Defs

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.ExtendFrom

/-!
# Gromov–Vershik Reconstruction Theorem for Metric Triples

This module proves the Gromov–Vershik classification theorem: two metric triples `τ₁` and `τ₂`
are isomorphic (`Nonempty (τ₁ ≃ₘₜ τ₂)`) if and only if their matrix distributions coincide
(`τ₁.matrixDistribution = τ₂.matrixDistribution`).

## Main declarations

* `PaperLib.MeasureTheory.MetricTriple.nonempty_iso_iff_matrixDistribution_eq`: **Gromov–Vershik
  reconstruction theorem** characterizing metric-triple isomorphism by equality of matrix
  distributions.
* `PaperLib.MeasureTheory.MetricTriple.nonempty_iso_of_matrixDistribution_eq`: constructive
  extraction of an isomorphism from equal matrix distributions.

## References

* M. Gromov, *Metric Structures for Riemannian and Non-Riemannian Spaces*, Birkhäuser, 2007,
  doi:10.1007/978-0-8176-4583-0.
* A. M. Vershik, *The universal Urysohn space, Gromov metric triples and random metrics on the
  natural numbers*, Russian Math. Surveys **53** (1998), no. 5, 921–928,
  doi:10.1070/rm1998v053n05abeh000069.
* A. M. Vershik, *Random metric spaces and universality*, Russian Math. Surveys **59** (2004),
  no. 2, 259–295, doi:10.1070/rm2004v059n02abeh000718.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory.MetricTriple

universe u v

/-! ### Splitting product measures and strong-law empirical ball frequencies -/

private def splitNatEquiv (X : Type*) [MeasurableSpace X] (M : ℕ) :
    (ℕ → X) ≃ᵐ (Fin M → X) × (ℕ → X) where
  toFun ω := (fun i ↦ ω i.1, fun j ↦ ω (M + j))
  invFun p n := if h : n < M then p.1 ⟨n, h⟩ else p.2 (n - M)
  left_inv ω := funext fun n ↦ by
    by_cases h : n < M
    · simp [h]
    · simp [h, Nat.add_sub_of_le (not_lt.mp h)]
  right_inv p := Prod.ext
    (funext fun i ↦ by
      have hi : (i : ℕ) < M := i.2
      simp [hi])
    (funext fun j ↦ by simp)
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (M + j))
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun n ↦ ?_
    by_cases h : n < M
    · change Measurable fun p : (Fin M → X) × (ℕ → X) ↦
        if h' : n < M then p.1 ⟨n, h'⟩ else p.2 (n - M)
      rw [show (fun p : (Fin M → X) × (ℕ → X) ↦
          if h' : n < M then p.1 ⟨n, h'⟩ else p.2 (n - M)) = fun p ↦ p.1 ⟨n, h⟩ from
        funext fun p ↦ by simp [h]]
      exact (measurable_pi_apply _).comp measurable_fst
    · change Measurable fun p : (Fin M → X) × (ℕ → X) ↦
        if h' : n < M then p.1 ⟨n, h'⟩ else p.2 (n - M)
      rw [show (fun p : (Fin M → X) × (ℕ → X) ↦
          if h' : n < M then p.1 ⟨n, h'⟩ else p.2 (n - M)) = fun p ↦ p.2 (n - M) from
        funext fun p ↦ by simp [h]]
      exact (measurable_pi_apply _).comp measurable_snd

private theorem map_splitNatEquiv_sampleMeasure (τ : MetricTriple.{u}) (M : ℕ) :
    τ.sampleMeasure.map (splitNatEquiv τ M) =
      (Measure.pi fun _ : Fin M ↦ τ.measure).prod τ.sampleMeasure := by
  classical
  let e := splitNatEquiv τ M
  let μ₁ : Measure (Fin M → τ) := Measure.pi fun _ ↦ τ.measure
  let μ₂ : Measure (ℕ → τ) := τ.sampleMeasure
  let P : Set (Set ((Fin M → τ) × (ℕ → τ))) :=
    { S | ∃ (A : Fin M → Set τ) (I : Finset ℕ) (B : ℕ → Set τ),
      (∀ i, MeasurableSet (A i)) ∧ (∀ j, MeasurableSet (B j)) ∧
      S = (Set.univ.pi A) ×ˢ ((I : Set ℕ).pi B) }
  have hpi : IsPiSystem P := by
    rintro _ ⟨A₁, I₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, I₂, B₂, hA₂, hB₂, rfl⟩ _
    refine ⟨fun i ↦ A₁ i ∩ A₂ i, I₁ ∪ I₂,
      fun j ↦ (if j ∈ I₁ then B₁ j else Set.univ) ∩ (if j ∈ I₂ then B₂ j else Set.univ),
      fun i ↦ (hA₁ i).inter (hA₂ i), fun j ↦ ?_, ?_⟩
    · dsimp only
      split_ifs <;> simp_all [MeasurableSet.inter]
    · ext ⟨x, y⟩
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_const,
        Finset.mem_coe, Finset.mem_union]
      constructor
      · rintro ⟨⟨hx₁, hy₁⟩, ⟨hx₂, hy₂⟩⟩
        refine ⟨fun i ↦ ⟨hx₁ i, hx₂ i⟩, fun j _ ↦ ⟨?_, ?_⟩⟩
        · split_ifs with h1 <;> [exact hy₁ j h1; exact Set.mem_univ _]
        · split_ifs with h2 <;> [exact hy₂ j h2; exact Set.mem_univ _]
      · rintro ⟨hx, hy⟩
        refine ⟨⟨fun i ↦ (hx i).1, fun j hj ↦ ?_⟩, ⟨fun i ↦ (hx i).2, fun j hj ↦ ?_⟩⟩
        · simpa [hj] using (hy j (Or.inl hj)).1
        · simpa [hj] using (hy j (Or.inr hj)).2
  have hgen : (inferInstance : MeasurableSpace ((Fin M → τ) × (ℕ → τ))) =
      MeasurableSpace.generateFrom P := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · change (inferInstance : MeasurableSpace (Fin M → τ)).comap Prod.fst ⊔
        (inferInstance : MeasurableSpace (ℕ → τ)).comap Prod.snd ≤
        MeasurableSpace.generateFrom P
      rw [sup_le_iff]
      constructor
      · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, iSup_le_iff]
        intro i s hs
        rw [MeasurableSpace.comap_comp] at hs
        rcases hs with ⟨t, ht, rfl⟩
        refine MeasurableSpace.measurableSet_generateFrom
          ⟨Function.update (fun _ ↦ Set.univ) i t, ∅, fun _ ↦ Set.univ, fun k ↦ ?_,
            fun _ ↦ MeasurableSet.univ, ?_⟩
        · by_cases hik : k = i
          · subst hik; simpa using ht
          · simp [hik]
        · ext ⟨x, y⟩
          simp [Function.update]
      · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, iSup_le_iff]
        intro j s hs
        rw [MeasurableSpace.comap_comp] at hs
        rcases hs with ⟨t, ht, rfl⟩
        refine MeasurableSpace.measurableSet_generateFrom
          ⟨fun _ ↦ Set.univ, {j}, fun _ ↦ t, fun _ ↦ MeasurableSet.univ, fun _ ↦ ht, ?_⟩
        ext ⟨x, y⟩
        simp
    · rintro _ ⟨A, I, B, hA, hB, rfl⟩
      exact (MeasurableSet.univ_pi hA).prod (MeasurableSet.pi I.countable_toSet fun j _ ↦ hB j)
  refine ext_of_generate_finite P hgen hpi (fun S hS ↦ ?_) (by simp)
  rcases hS with ⟨A, I, B, hA, hB, rfl⟩
  rw [Measure.map_apply e.measurable ((MeasurableSet.univ_pi hA).prod
    (MeasurableSet.pi I.countable_toSet fun j _ ↦ hB j)), Measure.prod_prod]
  let S₁ : Finset ℕ := Finset.range M
  let S₂ : Finset ℕ := I.image (M + ·)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    rw [Finset.mem_range] at hn₁
    rw [Finset.mem_image] at hn₂
    rcases hn₂ with ⟨j, _, rfl⟩
    omega
  let C : ℕ → Set τ := fun n ↦ if h : n < M then A ⟨n, h⟩ else B (n - M)
  have hC_meas : ∀ n ∈ S₁ ∪ S₂, MeasurableSet (C n) := by
    intro n _
    by_cases h : n < M
    · simp only [C, dite_eq_left h]
      exact hA _
    · simp only [C, dite_eq_right h]
      exact hB _
  have hpre : e ⁻¹' ((Set.univ.pi A) ×ˢ ((I : Set ℕ).pi B)) =
      ((S₁ ∪ S₂ : Finset ℕ) : Set ℕ).pi C := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_const,
      Finset.mem_coe, Finset.mem_union, e, splitNatEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨h1, h2⟩ n hn
      rw [Finset.mem_range, Finset.mem_image] at hn
      rcases hn with hn | ⟨j, hj, rfl⟩
      · simp only [C, dite_eq_left hn]
        exact h1 ⟨n, hn⟩
      · have hnot : ¬ (M + j < M) := by omega
        simp only [C, dite_eq_right hnot, Nat.add_sub_cancel_left]
        exact h2 j hj
    · intro h
      refine ⟨fun i ↦ ?_, fun j hj ↦ ?_⟩
      · have hi : (i : ℕ) ∈ (S₁ : Set ℕ) ∪ (S₂ : Set ℕ) :=
          Or.inl (Finset.mem_range.mpr i.2)
        simpa [C, i.2] using h i.1 hi
      · have hj' : M + j ∈ (S₁ : Set ℕ) ∪ (S₂ : Set ℕ) :=
          Or.inr (Finset.mem_image_of_mem _ hj)
        have hnot : ¬ (M + j < M) := by omega
        simpa [C, hnot] using h (M + j) hj'
  rw [hpre, sampleMeasure_def, Measure.infinitePi_pi _ hC_meas, Finset.prod_union hdisj]
  congr 1
  · rw [Measure.pi_pi]
    dsimp only [S₁]
    rw [← Fin.prod_univ_eq_prod_range (fun n ↦ τ.measure (C n)) M]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [C, i.2]
  · rw [Measure.infinitePi_pi _ fun j _ ↦ hB j,
      Finset.prod_image (fun j₁ _ j₂ _ h ↦ Nat.add_left_cancel h)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hnot : ¬ (M + j < M) := by omega
    simp [C, hnot]

private theorem tendsto_shifted_cesaro {f : ℕ → ℝ} {L : ℝ} (M : ℕ)
    (h : Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range N, f (M + j)) / (N : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, f j) / (n : ℝ)) atTop (𝓝 L) := by
  let c : ℝ := ∑ j ∈ Finset.range M, f j
  have h1 : Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have h2 : Tendsto (fun n : ℕ ↦ ((n - M : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hsub : ∀ᶠ n : ℕ in atTop, ((n - M : ℕ) : ℝ) / (n : ℝ) = 1 - (M : ℝ) / (n : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop (max M 1)] with n hn
      have hnM : M ≤ n := (le_max_left M 1).trans hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub hnM, sub_div, div_self hn0]
    refine Tendsto.congr' (hsub.mono fun _ eq ↦ eq.symm) ?_
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h3 : Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range (n - M), f (M + j)) / ((n - M : ℕ) : ℝ))
      atTop (𝓝 L) :=
    h.comp (tendsto_sub_atTop_nat M)
  have hsum : Tendsto (fun n : ℕ ↦ c / (n : ℝ) +
      (((n - M : ℕ) : ℝ) / (n : ℝ)) *
        ((∑ j ∈ Finset.range (n - M), f (M + j)) / ((n - M : ℕ) : ℝ))) atTop (𝓝 (0 + 1 * L)) :=
    h1.add (h2.mul h3)
  rw [zero_add, one_mul] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (M + 1)] with n hn
  have hnM : M ≤ n := by omega
  have hnm0 : ((n - M : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsplit : ∑ j ∈ Finset.range n, f j = c + ∑ j ∈ Finset.range (n - M), f (M + j) := by
    have ha := Finset.sum_range_add f M (n - M)
    rwa [Nat.add_sub_of_le hnM] at ha
  rw [hsplit, add_div]
  congr 1
  rw [mul_comm, div_mul_div_cancel₀ hnm0]

private theorem measurableSet_tendsto_real {Ω : Type*} [MeasurableSpace Ω]
    {u : ℕ → Ω → ℝ} {L : Ω → ℝ} (hu : ∀ n, Measurable (u n)) (hL : Measurable L) :
    MeasurableSet {ω | Tendsto (fun n ↦ u n ω) atTop (𝓝 (L ω))} := by
  have heq : {ω | Tendsto (fun n ↦ u n ω) atTop (𝓝 (L ω))} =
      ⋂ m : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ _ : N ≤ n,
        {ω | |u n ω - L ω| < 1 / ((m : ℝ) + 1)} := by
    ext ω
    simp only [Metric.tendsto_atTop, Real.dist_eq, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_ofPred_eq]
    constructor
    · intro h m
      obtain ⟨N, hN⟩ := h (1 / ((m : ℝ) + 1)) (by positivity)
      exact ⟨N, fun n hn ↦ hN n hn⟩
    · intro h ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h m
      exact ⟨N, fun n hn ↦ (hN n hn).trans hm⟩
  rw [heq]
  refine MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact (continuous_abs.measurable.comp ((hu n).sub hL)) measurableSet_Iio

private theorem ae_tendsto_ball_inter_freq (τ : MetricTriple.{u}) (k : ℕ) (s : Fin k → ℕ)
    (r : Fin k → {q : ℚ // 0 < q}) :
    ∀ᵐ ω ∂τ.sampleMeasure, Tendsto (fun N : ℕ ↦
      (∑ j ∈ Finset.range N,
        if ∀ a : Fin k, dist (ω j) (ω (s a)) < ((r a).1 : ℝ) then (1 : ℝ) else 0) / (N : ℝ))
      atTop (𝓝 (τ.measure.real (⋂ a : Fin k, Metric.ball (ω (s a)) ((r a).1 : ℝ)))) := by
  classical
  let M : ℕ := (Finset.univ.image s).sup id + 1
  have hsM : ∀ a : Fin k, s a < M := fun a ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image_of_mem s (Finset.mem_univ a)))
  let ind : (Fin M → τ) → τ → ℝ := fun z x ↦
    if ∀ a : Fin k, dist x (z ⟨s a, hsM a⟩) < ((r a).1 : ℝ) then 1 else 0
  have hind_joint : Measurable (Function.uncurry ind) := by
    have hopen : IsOpen {p : (Fin M → τ) × τ |
        ∀ a : Fin k, dist p.2 (p.1 ⟨s a, hsM a⟩) < ((r a).1 : ℝ)} := by
      have heq : {p : (Fin M → τ) × τ |
          ∀ a : Fin k, dist p.2 (p.1 ⟨s a, hsM a⟩) < ((r a).1 : ℝ)} =
          ⋂ a : Fin k, {q : (Fin M → τ) × τ |
            dist q.2 (q.1 ⟨s a, hsM a⟩) < ((r a).1 : ℝ)} := by
        ext p; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun a ↦ isOpen_lt (continuous_dist.comp
        (continuous_snd.prodMk
          ((continuous_apply (A := fun _ : Fin M ↦ τ) ⟨s a, hsM a⟩).comp continuous_fst)))
        continuous_const
    exact Measurable.ite hopen.measurableSet measurable_const measurable_const
  have hint_meas : Measurable fun z : Fin M → τ ↦ ∫ x, ind z x ∂τ.measure :=
    hind_joint.stronglyMeasurable.integral_prod_right.measurable
  let u : ℕ → (Fin M → τ) × (ℕ → τ) → ℝ := fun N p ↦
    (∑ j ∈ Finset.range N, ind p.1 (p.2 j)) / (N : ℝ)
  have hu_meas : ∀ N, Measurable (u N) := fun N ↦
    (Finset.measurable_sum _ fun j _ ↦ hind_joint.comp
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))).div_const _
  let Bad : Set ((Fin M → τ) × (ℕ → τ)) :=
    {p | ¬ Tendsto (fun N ↦ u N p) atTop (𝓝 (∫ x, ind p.1 x ∂τ.measure))}
  have hBad_meas : MeasurableSet Bad :=
    (measurableSet_tendsto_real hu_meas (hint_meas.comp measurable_fst)).compl
  let μ₁ : Measure (Fin M → τ) := Measure.pi fun _ ↦ τ.measure
  have hBad_prod : (μ₁.prod τ.sampleMeasure) Bad = 0 := by
    rw [Measure.prod_apply hBad_meas,
      lintegral_eq_zero_iff (measurable_measure_prodMk_left hBad_meas)]
    refine ae_of_all μ₁ fun z ↦ ?_
    have hz_meas : Measurable (ind z) := hind_joint.comp (measurable_const.prodMk measurable_id)
    have hz_int : Integrable (ind z) τ.measure := by
      refine Integrable.of_bound hz_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
      simp only [ind, Real.norm_eq_abs]
      split_ifs <;> norm_num
    have hindep : iIndepFun (fun j (ω' : ℕ → τ) ↦ ind z (ω' j)) τ.sampleMeasure := by
      rw [sampleMeasure_def]
      exact iIndepFun_infinitePi (X := fun _ (x : τ) ↦ ind z x) fun _ ↦ hz_meas
    have hident : ∀ j : ℕ,
        IdentDistrib (fun ω' : ℕ → τ ↦ ind z (ω' j)) (fun ω' : ℕ → τ ↦ ind z (ω' 0))
          τ.sampleMeasure τ.sampleMeasure := by
      intro j
      refine ⟨(hz_meas.comp (measurable_pi_apply j)).aemeasurable,
        (hz_meas.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
      have hj : (fun ω' : ℕ → τ ↦ ind z (ω' j)) = ind z ∘ (fun ω' : ℕ → τ ↦ ω' j) := rfl
      have h0 : (fun ω' : ℕ → τ ↦ ind z (ω' 0)) = ind z ∘ (fun ω' : ℕ → τ ↦ ω' 0) := rfl
      rw [sampleMeasure_def, hj, h0, ← Measure.map_map hz_meas (measurable_pi_apply j),
        ← Measure.map_map hz_meas (measurable_pi_apply 0),
        Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
    have hmap0 : (Measure.infinitePi fun _ : ℕ ↦ τ.measure).map
        (fun ω' : ℕ → τ ↦ ω' 0) = τ.measure :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ τ.measure) 0
    have h0_int : Integrable (fun ω' : ℕ → τ ↦ ind z (ω' 0)) τ.sampleMeasure := by
      have hz0 : Integrable (ind z)
          ((Measure.infinitePi fun _ : ℕ ↦ τ.measure).map
            (fun ω' : ℕ → τ ↦ ω' 0)) := by
        rwa [hmap0]
      rw [sampleMeasure_def]
      exact hz0.comp_measurable (measurable_pi_apply 0)
    have hslln := ProbabilityTheory.strong_law_ae (fun j (ω' : ℕ → τ) ↦ ind z (ω' j))
      h0_int (fun _ _ hij ↦ hindep.indepFun hij) hident
    have hexp : ∫ ω', ind z (ω' 0) ∂τ.sampleMeasure = ∫ x, ind z x ∂τ.measure := by
      rw [sampleMeasure_def]
      conv_rhs => rw [← hmap0]
      exact (integral_map (measurable_pi_apply 0).aemeasurable hz_meas.aestronglyMeasurable).symm
    rw [hexp] at hslln
    have hslln' : ∀ᵐ ω' ∂τ.sampleMeasure, Tendsto (fun n : ℕ ↦ u n (z, ω')) atTop
        (𝓝 (∫ x, ind z x ∂τ.measure)) := by
      filter_upwards [hslln] with ω' hω'
      simpa [u, smul_eq_mul, div_eq_inv_mul] using hω'
    simpa [Bad, ae_iff] using hslln'
  have hBad_pre : τ.sampleMeasure ((splitNatEquiv τ M) ⁻¹' Bad) = 0 := by
    rw [← Measure.map_apply (splitNatEquiv τ M).measurable hBad_meas,
      map_splitNatEquiv_sampleMeasure]
    exact hBad_prod
  rw [ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) hBad_pre
  simp only [Set.mem_preimage, Bad, Set.mem_ofPred_eq, u, splitNatEquiv,
    MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  intro htend
  apply hω
  have hint_eq : ∫ x, ind (fun i : Fin M ↦ ω i.1) x ∂τ.measure =
      τ.measure.real (⋂ a : Fin k, Metric.ball (ω (s a)) ((r a).1 : ℝ)) := by
    have hset : MeasurableSet (⋂ a : Fin k, Metric.ball (ω (s a)) ((r a).1 : ℝ)) :=
      MeasurableSet.iInter fun a ↦ Metric.isOpen_ball.measurableSet
    have hind_eq : ind (fun i : Fin M ↦ ω i.1) =
        (⋂ a : Fin k, Metric.ball (ω (s a)) ((r a).1 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x
      by_cases hx : ∀ a : Fin k, dist x (ω (s a)) < ((r a).1 : ℝ)
      · simp [ind, hx]
      · simp [ind, hx]
    rw [hind_eq, integral_indicator hset, setIntegral_const, smul_eq_mul, mul_one]
  rw [hint_eq] at htend
  exact tendsto_shifted_cesaro M htend

private theorem ae_denseRange (τ : MetricTriple.{u}) :
    ∀ᵐ ω ∂τ.sampleMeasure, DenseRange ω := by
  have hne_τ : Nonempty τ := τ.nonempty
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense τ
  have hD_ne : D.Nonempty := hD_dense.nonempty
  have : Nonempty D := hD_ne.to_subtype
  have : Countable D := hD_count.to_subtype
  obtain ⟨f, hf⟩ := exists_surjective_nat D
  let c : ℕ → τ := fun n ↦ (f n).1
  have hc : DenseRange c := hD_dense.mono fun x hx ↦
    ⟨(hf ⟨x, hx⟩).choose, congrArg Subtype.val (hf ⟨x, hx⟩).choose_spec⟩
  have hev : ∀ (m : ℕ) (q : {q : ℚ // 0 < q}), ∀ᵐ ω ∂τ.sampleMeasure,
      ∃ j : ℕ, dist (ω j) (c m) < (q.1 : ℝ) := by
    intro m q
    let g : τ → ℝ := fun x ↦ if dist x (c m) < (q.1 : ℝ) then 1 else 0
    have hg_meas : Measurable g :=
      Measurable.ite (Metric.isOpen_ball (x := c m) (ε := (q.1 : ℝ))).measurableSet
        measurable_const measurable_const
    have hg_int : Integrable g τ.measure := by
      refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
      simp only [g, Real.norm_eq_abs]
      split_ifs <;> norm_num
    have hindep : iIndepFun (fun j (ω : ℕ → τ) ↦ g (ω j)) τ.sampleMeasure := by
      rw [sampleMeasure_def]
      exact iIndepFun_infinitePi (X := fun _ (x : τ) ↦ g x) fun _ ↦ hg_meas
    have hident : ∀ j : ℕ,
        IdentDistrib (fun ω : ℕ → τ ↦ g (ω j)) (fun ω : ℕ → τ ↦ g (ω 0))
          τ.sampleMeasure τ.sampleMeasure := by
      intro j
      refine ⟨(hg_meas.comp (measurable_pi_apply j)).aemeasurable,
        (hg_meas.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
      have hj : (fun ω : ℕ → τ ↦ g (ω j)) = g ∘ (fun ω : ℕ → τ ↦ ω j) := rfl
      have h0 : (fun ω : ℕ → τ ↦ g (ω 0)) = g ∘ (fun ω : ℕ → τ ↦ ω 0) := rfl
      rw [sampleMeasure_def, hj, h0, ← Measure.map_map hg_meas (measurable_pi_apply j),
        ← Measure.map_map hg_meas (measurable_pi_apply 0),
        Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
    have hmap0 : (Measure.infinitePi fun _ : ℕ ↦ τ.measure).map
        (fun ω : ℕ → τ ↦ ω 0) = τ.measure :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ τ.measure) 0
    have h0_int : Integrable (fun ω : ℕ → τ ↦ g (ω 0)) τ.sampleMeasure := by
      have hg0 : Integrable g
          ((Measure.infinitePi fun _ : ℕ ↦ τ.measure).map
            (fun ω : ℕ → τ ↦ ω 0)) := by
        rwa [hmap0]
      rw [sampleMeasure_def]
      exact hg0.comp_measurable (measurable_pi_apply 0)
    have hslln := ProbabilityTheory.strong_law_ae (fun j (ω : ℕ → τ) ↦ g (ω j))
      h0_int (fun _ _ hij ↦ hindep.indepFun hij) hident
    have hexp : ∫ ω, g (ω 0) ∂τ.sampleMeasure =
        τ.measure.real (Metric.ball (c m) (q.1 : ℝ)) := by
      have h1 : ∫ ω, g (ω 0) ∂τ.sampleMeasure = ∫ x, g x ∂τ.measure := by
        rw [sampleMeasure_def]
        conv_rhs => rw [← hmap0]
        exact (integral_map (measurable_pi_apply 0).aemeasurable hg_meas.aestronglyMeasurable).symm
      rw [h1]
      have hg_ind : g = (Metric.ball (c m) (q.1 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext x
        by_cases hx : dist x (c m) < (q.1 : ℝ)
        · simp [g, hx]
        · simp [g, hx]
      rw [hg_ind, integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const,
        smul_eq_mul, mul_one]
    rw [hexp] at hslln
    have hpos : 0 < τ.measure.real (Metric.ball (c m) (q.1 : ℝ)) := by
      have hne : (Metric.ball (c m) (q.1 : ℝ)).Nonempty :=
        ⟨c m, Metric.mem_ball_self (by exact_mod_cast q.2)⟩
      exact ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos τ.measure hne).ne'
        (measure_ne_top _ _)
    filter_upwards [hslln] with ω hω
    have hω' : Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, g (ω j)) / (n : ℝ)) atTop
        (𝓝 (τ.measure.real (Metric.ball (c m) (q.1 : ℝ)))) := by
      simpa [smul_eq_mul, div_eq_inv_mul] using hω
    obtain ⟨N, hN⟩ := (hω'.eventually (eventually_gt_nhds hpos)).exists
    have hsum_pos : 0 < ∑ j ∈ Finset.range N, g (ω j) := by
      by_contra hle
      push Not at hle
      have hdiv : (∑ j ∈ Finset.range N, g (ω j)) / (N : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hle (Nat.cast_nonneg N)
      linarith
    obtain ⟨j, _, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
    refine ⟨j, ?_⟩
    by_contra hnot
    simp [g, hnot] at hj_ne
  have hall : ∀ᵐ ω ∂τ.sampleMeasure,
      ∀ (m : ℕ) (q : {q : ℚ // 0 < q}), ∃ j : ℕ, dist (ω j) (c m) < (q.1 : ℝ) :=
    ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun q ↦ hev m q
  filter_upwards [hall] with ω hω
  rw [Metric.denseRange_iff]
  intro x ε hε
  obtain ⟨q, hqpos, hqlt⟩ := exists_pos_rat_lt (half_pos hε)
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp hc x (q : ℝ) hqposR
  obtain ⟨j, hj⟩ := hω m ⟨q, hqpos⟩
  have hj' : dist (c m) (ω j) < (q : ℝ) := by simpa only [dist_comm] using hj
  have htri : dist x (ω j) ≤ dist x (c m) + dist (c m) (ω j) := dist_triangle x (c m) (ω j)
  exact ⟨j, htri.trans_lt (by linarith)⟩

/-! ### Isometric extension from a dense sequence and measure identification -/

private theorem exists_isometry_of_denseRange {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] [CompleteSpace Y] (u : ℕ → X) (v : ℕ → Y)
    (hu : DenseRange u) (hdist : ∀ i j, dist (v i) (v j) = dist (u i) (u j)) :
    ∃ T : X → Y, Isometry T ∧ ∀ n, T (u n) = v n := by
  classical
  let f₀ : X → Y := fun x ↦ if h : x ∈ Set.range u then v h.choose else v 0
  have hf₀_apply : ∀ n, f₀ (u n) = v n := fun n ↦ by
    have hn : u n ∈ Set.range u := ⟨n, rfl⟩
    simp only [f₀, hn, ↓reduceDIte]
    rw [← dist_eq_zero, hdist, hn.choose_spec, dist_self]
  have hf₀_dist : ∀ x ∈ Set.range u, ∀ y ∈ Set.range u, dist (f₀ x) (f₀ y) = dist x y := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [hf₀_apply i, hf₀_apply j, hdist i j]
  have huc : UniformContinuousOn f₀ (Set.range u) := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    refine ⟨ε, hε, fun x hx y hy hxy ↦ ?_⟩
    rwa [hf₀_dist x hx y hy]
  have hlim : ∀ x : X, ∃ y : Y, Tendsto f₀ (𝓝[Set.range u] x) (𝓝 y) := by
    intro x
    have : (𝓝[Set.range u] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hu x)
    refine CompleteSpace.complete (Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩)
    obtain ⟨δ, hδ, hucδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    have hmem : Metric.ball x (δ / 2) ∩ Set.range u ∈ 𝓝[Set.range u] x := by
      rw [Set.inter_comm]
      exact inter_mem_nhdsWithin (Set.range u) (Metric.ball_mem_nhds x (half_pos hδ))
    refine ⟨f₀ '' (Metric.ball x (δ / 2) ∩ Set.range u), Filter.image_mem_map hmem, ?_⟩
    rintro _ ⟨x₁, ⟨hx₁_ball, hx₁_u⟩, rfl⟩ _ ⟨x₂, ⟨hx₂_ball, hx₂_u⟩, rfl⟩
    rw [Metric.mem_ball] at hx₁_ball hx₂_ball
    exact hucδ x₁ hx₁_u x₂ hx₂_u ((dist_triangle_right x₁ x₂ x).trans_lt (by linarith))
  let T : X → Y := extendFrom (Set.range u) f₀
  have hT_cont : Continuous T := continuous_extendFrom hu hlim
  have hT_apply : ∀ n, T (u n) = v n := fun n ↦ by
    dsimp only [T]
    rw [extendFrom_extends huc.continuousOn (u n) ⟨n, rfl⟩, hf₀_apply n]
  have hT_isom : Isometry T := by
    rw [isometry_iff_dist_eq]
    intro x y
    have hcont1 : Continuous (fun p : X × X ↦ dist (T p.1) (T p.2)) :=
      continuous_dist.comp ((hT_cont.comp continuous_fst).prodMk (hT_cont.comp continuous_snd))
    have hcont2 : Continuous (fun p : X × X ↦ dist p.1 p.2) :=
      continuous_dist.comp (continuous_fst.prodMk continuous_snd)
    have huv : DenseRange (fun p : ℕ × ℕ ↦ (u p.1, u p.2)) := fun ⟨a, b⟩ ↦ by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hu a ε hε
      obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp hu b ε hε
      exact ⟨(u i, u j), ⟨(i, j), rfl⟩, max_lt hi hj⟩
    refine congrFun (Continuous.ext_on huv hcont1 hcont2 ?_) ⟨x, y⟩
    rintro _ ⟨⟨i, j⟩, rfl⟩
    simp [hT_apply i, hT_apply j, hdist i j]
  exact ⟨T, hT_isom, hT_apply⟩

private theorem map_measure_eq_of_ball_inter_freq {τ₁ : MetricTriple.{u}} {τ₂ : MetricTriple.{v}}
    (e : τ₁ ≃ᵢ τ₂) (ω₁ : ℕ → τ₁) (ω₂ : ℕ → τ₂) (hω₂_dense : DenseRange ω₂)
    (he_apply : ∀ n, e (ω₁ n) = ω₂ n)
    (hfreq₁ : ∀ (k : ℕ) (s : Fin k → ℕ) (r : Fin k → {q : ℚ // 0 < q}),
      Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range N,
        if ∀ a : Fin k, dist (ω₁ j) (ω₁ (s a)) < ((r a).1 : ℝ) then (1 : ℝ) else 0) / (N : ℝ))
        atTop (𝓝 (τ₁.measure.real (⋂ a : Fin k, Metric.ball (ω₁ (s a)) ((r a).1 : ℝ)))))
    (hfreq₂ : ∀ (k : ℕ) (s : Fin k → ℕ) (r : Fin k → {q : ℚ // 0 < q}),
      Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range N,
        if ∀ a : Fin k, dist (ω₂ j) (ω₂ (s a)) < ((r a).1 : ℝ) then (1 : ℝ) else 0) / (N : ℝ))
        atTop (𝓝 (τ₂.measure.real (⋂ a : Fin k, Metric.ball (ω₂ (s a)) ((r a).1 : ℝ))))) :
    Measure.map e τ₁.measure = τ₂.measure := by
  let C : Set (Set τ₂) :=
    { S | ∃ (k : ℕ) (s : Fin k → ℕ) (r : Fin k → {q : ℚ // 0 < q}),
      S = ⋂ a : Fin k, Metric.ball (ω₂ (s a)) ((r a).1 : ℝ) }
  have hpi : IsPiSystem C := by
    rintro _ ⟨k₁, s₁, r₁, rfl⟩ _ ⟨k₂, s₂, r₂, rfl⟩ _
    refine ⟨k₁ + k₂, Fin.append s₁ s₂, Fin.append r₁ r₂, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, Set.mem_iInter, Fin.forall_fin_add, Fin.append_left,
      Fin.append_right]
  have hgen : (inferInstance : MeasurableSpace τ₂) = MeasurableSpace.generateFrom C := by
    rw [BorelSpace.measurable_eq (α := τ₂)]
    refine le_antisymm (MeasurableSpace.generateFrom_le fun U hU ↦ ?_)
      (MeasurableSpace.generateFrom_le ?_)
    · let I := { p : ℕ × {q : ℚ // 0 < q} // Metric.ball (ω₂ p.1) (p.2.1 : ℝ) ⊆ U }
      have hU_eq : U = ⋃ p : I, Metric.ball (ω₂ p.1.1) (p.1.2.1 : ℝ) := by
        ext y
        simp only [Set.mem_iUnion]
        constructor
        · intro hy
          obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hU y hy
          obtain ⟨q, hqpos, hqlt⟩ := exists_pos_rat_lt (half_pos hεpos)
          obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hω₂_dense y (q : ℝ) (by exact_mod_cast hqpos)
          have hsub : Metric.ball (ω₂ n) (q : ℝ) ⊆ U := by
            intro z hz
            refine hball ?_
            rw [Metric.mem_ball]
            have htri : dist z y ≤ dist z (ω₂ n) + dist (ω₂ n) y := dist_triangle z (ω₂ n) y
            have hz' : dist z (ω₂ n) < (q : ℝ) := Metric.mem_ball.mp hz
            have hn' : dist (ω₂ n) y < (q : ℝ) := by simpa only [dist_comm] using hn
            exact htri.trans_lt (by linarith)
          exact ⟨⟨⟨n, ⟨q, hqpos⟩⟩, hsub⟩, Metric.mem_ball.mpr hn⟩
        · rintro ⟨p, hp⟩
          exact p.2 hp
      rw [hU_eq]
      refine MeasurableSet.iUnion fun p ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨1, fun _ ↦ p.1.1, fun _ ↦ p.1.2, by ext z; simp⟩
    · rintro _ ⟨k, s, r, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        (isOpen_iInter_of_finite fun a ↦ Metric.isOpen_ball)
  have : IsProbabilityMeasure (Measure.map e τ₁.measure) :=
    (Measure.isProbabilityMeasure_map_iff e.continuous.measurable.aemeasurable).mpr inferInstance
  refine ext_of_generate_finite C hgen hpi (fun S hS ↦ ?_) (by simp)
  rcases hS with ⟨k, s, r, rfl⟩
  have hpre : e ⁻¹' (⋂ a : Fin k, Metric.ball (ω₂ (s a)) ((r a).1 : ℝ)) =
      ⋂ a : Fin k, Metric.ball (ω₁ (s a)) ((r a).1 : ℝ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iInter, Metric.mem_ball, ← he_apply, e.dist_eq]
  have hreal : (Measure.map e τ₁.measure).real
      (⋂ a : Fin k, Metric.ball (ω₂ (s a)) ((r a).1 : ℝ)) =
      τ₂.measure.real (⋂ a : Fin k, Metric.ball (ω₂ (s a)) ((r a).1 : ℝ)) := by
    rw [measureReal_def, Measure.map_apply e.continuous.measurable
      (MeasurableSet.iInter fun a ↦ Metric.isOpen_ball.measurableSet), hpre, ← measureReal_def]
    have hseq : (fun N : ℕ ↦ (∑ j ∈ Finset.range N,
        if ∀ a : Fin k, dist (ω₁ j) (ω₁ (s a)) < ((r a).1 : ℝ) then (1 : ℝ) else 0) / (N : ℝ)) =
        (fun N : ℕ ↦ (∑ j ∈ Finset.range N,
        if ∀ a : Fin k, dist (ω₂ j) (ω₂ (s a)) < ((r a).1 : ℝ) then (1 : ℝ) else 0) /
          (N : ℝ)) := by
      ext N
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [← he_apply, e.dist_eq]
    have hf1 := hfreq₁ k s r
    rw [hseq] at hf1
    exact tendsto_nhds_unique hf1 (hfreq₂ k s r)
  have hfin1 : (Measure.map e τ₁.measure)
      (⋂ a : Fin k, Metric.ball (ω₂ (s a)) ((r a).1 : ℝ)) ≠ ⊤ := measure_ne_top _ _
  have hfin2 : τ₂.measure (⋂ a : Fin k, Metric.ball (ω₂ (s a)) ((r a).1 : ℝ)) ≠ ⊤ :=
    measure_ne_top _ _
  exact (ENNReal.toReal_eq_toReal_iff' hfin1 hfin2).mp hreal

private theorem exists_good_sample_event (τ : MetricTriple.{u}) :
    ∃ E : Set (ℕ → τ), MeasurableSet E ∧ τ.sampleMeasure E = 1 ∧
      ∀ ω ∈ E, DenseRange ω ∧
        ∀ (k : ℕ) (s : Fin k → ℕ) (r : Fin k → {q : ℚ // 0 < q}),
          Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range N,
            if ∀ a : Fin k, dist (ω j) (ω (s a)) < ((r a).1 : ℝ) then (1 : ℝ) else 0) /
              (N : ℝ))
            atTop (𝓝 (τ.measure.real (⋂ a : Fin k, Metric.ball (ω (s a)) ((r a).1 : ℝ)))) := by
  let P : (ℕ → τ) → Prop := fun ω ↦ DenseRange ω ∧
    ∀ (k : ℕ) (s : Fin k → ℕ) (r : Fin k → {q : ℚ // 0 < q}),
      Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range N,
        if ∀ a : Fin k, dist (ω j) (ω (s a)) < ((r a).1 : ℝ) then (1 : ℝ) else 0) / (N : ℝ))
        atTop (𝓝 (τ.measure.real (⋂ a : Fin k, Metric.ball (ω (s a)) ((r a).1 : ℝ))))
  have hae : ∀ᵐ ω ∂τ.sampleMeasure, P ω := by
    refine (ae_denseRange τ).and ?_
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    intro s
    rw [ae_all_iff]
    intro r
    exact ae_tendsto_ball_inter_freq τ k s r
  obtain ⟨E, hE_sub, hE_meas, hE_ae⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
  refine ⟨Eᶜ, hE_meas.compl, ?_, fun ω hω ↦ ?_⟩
  · simp [measure_compl hE_meas (measure_ne_top _ _), hE_ae]
  · by_contra hnot
    exact hω (hE_sub hnot)

/-! ### Main Gromov–Vershik reconstruction theorem -/

/-- **Gromov–Vershik reconstruction theorem**: if two metric triples `τ₁` and `τ₂` have equal
matrix distributions (`τ₁.matrixDistribution = τ₂.matrixDistribution`), then there exists an
isomorphism `τ₁ ≃ₘₜ τ₂`. -/
theorem nonempty_iso_of_matrixDistribution_eq {τ₁ : MetricTriple.{u}} {τ₂ : MetricTriple.{v}}
    (h : τ₁.matrixDistribution = τ₂.matrixDistribution) : Nonempty (τ₁ ≃ₘₜ τ₂) := by
  obtain ⟨E₁, hE₁_meas, hE₁_one, hE₁_prop⟩ := exists_good_sample_event τ₁
  obtain ⟨E₂, hE₂_meas, hE₂_one, hE₂_prop⟩ := exists_good_sample_event τ₂
  let eMat : Matrix ℕ ℕ ℝ ≃ₜ (ℕ × ℕ → ℝ) :=
    { toFun := fun M p ↦ M p.1 p.2
      invFun := fun f i j ↦ f (i, j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_pi fun p ↦ continuous_apply_apply p.1 p.2
      continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j) }
  let _ : SecondCountableTopology (Matrix ℕ ℕ ℝ) := eMat.isEmbedding.secondCountableTopology
  have han₁ : AnalyticSet (τ₁.distanceMatrixMap '' E₁) :=
    hE₁_meas.analyticSet_image τ₁.measurable_distanceMatrixMap
  have han₂ : AnalyticSet (τ₂.distanceMatrixMap '' E₂) :=
    hE₂_meas.analyticSet_image τ₂.measurable_distanceMatrixMap
  have hnot_disj : ¬ Disjoint (τ₁.distanceMatrixMap '' E₁) (τ₂.distanceMatrixMap '' E₂) := by
    intro hdisj
    obtain ⟨B, hB₁, hB₂, hB_meas⟩ := han₁.measurablySeparable han₂ hdisj
    have hM₁ : τ₁.matrixDistribution B = 1 := by
      rw [matrixDistribution_def, Measure.map_apply τ₁.measurable_distanceMatrixMap hB_meas]
      exact le_antisymm (prob_le_one) (hE₁_one ▸ measure_mono (Set.image_subset_iff.mp hB₁))
    have hM₂ : τ₂.matrixDistribution B = 0 := by
      rw [matrixDistribution_def, Measure.map_apply τ₂.measurable_distanceMatrixMap hB_meas]
      have hsub : τ₂.distanceMatrixMap ⁻¹' B ⊆ E₂ᶜ := by
        intro ω hω hmem
        exact Set.disjoint_left.mp hB₂ ⟨ω, hmem, rfl⟩ hω
      refine measure_mono_null hsub ?_
      simp [measure_compl hE₂_meas (measure_ne_top _ _), hE₂_one]
    rw [h, hM₂] at hM₁
    exact zero_ne_one hM₁
  rw [Set.not_disjoint_iff] at hnot_disj
  obtain ⟨_, ⟨ω₁, hω₁, rfl⟩, ⟨ω₂, hω₂, hmat⟩⟩ := hnot_disj
  have hdist : ∀ i j, dist (ω₂ i) (ω₂ j) = dist (ω₁ i) (ω₁ j) := fun i j ↦ by
    simpa [distanceMatrixMap_apply] using congrArg (fun M : Matrix ℕ ℕ ℝ ↦ M i j) hmat
  obtain ⟨hω₁_dense, hω₁_freq⟩ := hE₁_prop ω₁ hω₁
  obtain ⟨hω₂_dense, hω₂_freq⟩ := hE₂_prop ω₂ hω₂
  obtain ⟨T, hT_isom, hT_apply⟩ := exists_isometry_of_denseRange ω₁ ω₂ hω₁_dense hdist
  obtain ⟨S, hS_isom, hS_apply⟩ :=
    exists_isometry_of_denseRange ω₂ ω₁ hω₂_dense fun i j ↦ (hdist i j).symm
  have hST : LeftInverse S T := by
    have heq : Set.EqOn (S ∘ T) id (Set.range ω₁) := by
      rintro _ ⟨n, rfl⟩
      simp [hT_apply n, hS_apply n]
    exact fun x ↦ congrFun (Continuous.ext_on hω₁_dense
      (hS_isom.continuous.comp hT_isom.continuous) continuous_id heq) x
  have hTS : RightInverse S T := by
    have heq : Set.EqOn (T ∘ S) id (Set.range ω₂) := by
      rintro _ ⟨n, rfl⟩
      simp [hS_apply n, hT_apply n]
    exact fun y ↦ congrFun (Continuous.ext_on hω₂_dense
      (hT_isom.continuous.comp hS_isom.continuous) continuous_id heq) y
  let e : τ₁ ≃ᵢ τ₂ :=
    { toFun := T
      invFun := S
      left_inv := hST
      right_inv := hTS
      isometry_toFun := hT_isom }
  exact ⟨⟨e, map_measure_eq_of_ball_inter_freq e ω₁ ω₂ hω₂_dense hT_apply hω₁_freq hω₂_freq⟩⟩

/-- **Gromov–Vershik reconstruction theorem**: two metric triples `τ₁` and `τ₂` are isomorphic
if and only if their matrix distributions coincide
(`τ₁.matrixDistribution = τ₂.matrixDistribution`). -/
theorem nonempty_iso_iff_matrixDistribution_eq {τ₁ : MetricTriple.{u}} {τ₂ : MetricTriple.{v}} :
    Nonempty (τ₁ ≃ₘₜ τ₂) ↔ τ₁.matrixDistribution = τ₂.matrixDistribution :=
  ⟨fun ⟨e⟩ ↦ e.matrixDistribution_eq, nonempty_iso_of_matrixDistribution_eq⟩

end PaperLib.MeasureTheory.MetricTriple
