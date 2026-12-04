module

public import PaperLib.Combinatorics.Grid.StarBoundary
public import PaperLib.Probability.RandomWalk.LatticeWalk.HarmonicMeasure.Capacity

import PaperLib.Probability.RandomWalk.PolyaDimension

/-!
# Discrete Harmonic Measure from Infinity on `ℤᵈ` (`2 ≤ d`)

Building on `PaperLib.Probability.RandomWalk.LatticeWalk.HarmonicMeasure.Capacity`, this module
establishes:

1. **Planar (`d = 2`) killed Green formula and limit at infinity**:
   - Exact singleton killed Green formula
     `(latticeWalk 2).killedGreen {0} x y = a(x) + a(y) - a(x - y)`.
   - Convergence of `(latticeWalk 2).killedGreen A y x` and `latticeHitAtProb 2 A x y` along
     `Filter.cofinite` for finite nonempty `A ⊆ ℤ²`.
2. **Unified discrete harmonic measure from infinity (`2 ≤ d`)**:
   - `latticeHarmonicMeasure d A y :=`
     `Filter.limUnder Filter.cofinite (fun x ↦ latticeHitAtProb d A x y / latticeHitProb d A x)`.
   - Unified convergence `tendsto_latticeHitAtProb_div_latticeHitProb_cofinite` (`2 ≤ d`),
     planar convergence `tendsto_latticeHitAtProb_two_cofinite`, and transient identification
     `latticeHarmonicMeasure d A y = latticeEscapeProb d A y / latticeCapacity d A`.
   - Probability normalization, translation and reflection invariance, domain antitonicity,
     and singleton evaluation.
3. **Exterior-boundary support characterization, erasure invariance, and concrete witnesses**:
   - `latticeEscapeProb_pos_iff` (`3 ≤ d`) and `latticeHarmonicMeasure_pos_iff` (`2 ≤ d`):
     positivity holds if and only if `y` belongs to
     `Combinatorics.Grid.innerVertexBoundary A (Combinatorics.Grid.infiniteComplComponent A)`.
   - `latticeHarmonicMeasure_erase_of_eq_zero`: erasing a zero-measure point preserves harmonic
     measure on the remaining points.
   - Concrete `[Nontrivial]` witnesses in dimensions `2` and `3`.

## Main declarations

- `ProbabilityTheory.latticeWalk_two_killedGreen_singleton_zero`,
  `ProbabilityTheory.tendsto_latticeWalk_two_killedGreen_cofinite`,
  `ProbabilityTheory.exists_tendsto_latticeHitAtProb_two_cofinite`.
- `ProbabilityTheory.latticeHarmonicMeasure`,
  `ProbabilityTheory.tendsto_latticeHitAtProb_div_latticeHitProb_cofinite`,
  `ProbabilityTheory.tendsto_latticeHitAtProb_two_cofinite`,
  `ProbabilityTheory.latticeHarmonicMeasure_eq_escapeProb_div_capacity`,
  `ProbabilityTheory.sum_latticeHarmonicMeasure_eq_one`,
  `ProbabilityTheory.latticeHarmonicMeasure_image_add`,
  `ProbabilityTheory.latticeHarmonicMeasure_anti`,
  `ProbabilityTheory.latticeHarmonicMeasure_singleton`.
- `ProbabilityTheory.latticeEscapeProb_pos_iff`,
  `ProbabilityTheory.latticeHarmonicMeasure_pos_iff`,
  `ProbabilityTheory.latticeHarmonicMeasure_erase_of_eq_zero`.
- `ProbabilityTheory.latticeHarmonicMeasure_two_pair`,
  `ProbabilityTheory.latticeHarmonicMeasure_three_pair`,
  `ProbabilityTheory.latticeHarmonicMeasure_two_interior_zero`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal Finset Topology

namespace ProbabilityTheory

/-! ### Section 1: Planar (`d = 2`) Exact Killed Green Formula and Limit at Infinity -/

section PlanarKilledGreen

private lemma tendsto_finset_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {c : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma latticeWalk_two_prob_hit_zero_lt_return {y : Fin 2 → ℤ} (hy : y ≠ 0) :
    (markovChainLaw (Measure.dirac y) (latticeWalk 2)).real
        {ω | hittingAfter (fun k z ↦ z k) {0} 0 ω <
          hittingAfter (fun k z ↦ z k) {y} 1 ω} =
      (2 * latticePotentialKernel y)⁻¹ := by
  let E : Set (ℕ → Fin 2 → ℤ) := hitBeforeEvent {0} {y}
  have hEm : MeasurableSet E :=
    measurableSet_hitBeforeEvent (measurableSet_singleton 0) (measurableSet_singleton y)
  have hae : ({ω : ℕ → Fin 2 → ℤ | hittingAfter (fun k z ↦ z k) {0} 0 ω <
      hittingAfter (fun k z ↦ z k) {y} 1 ω} : Set (ℕ → Fin 2 → ℤ)) =ᵐ[
      markovChainLaw (Measure.dirac y) (latticeWalk 2)]
      ((shift (Fin 2 → ℤ))^[1] ⁻¹' E) := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero (latticeWalk 2) y] with ω h0
    have h1 : ∀ (S : Set (Fin 2 → ℤ)),
        hittingAfter (fun k z ↦ z k) S 1 ω =
          ((1 : ℕ) : WithTop ℕ) + hittingAfter (fun k z ↦ z k) S 0
            ((shift (Fin 2 → ℤ))^[1] ω) := by
      intro S
      apply WithTop.eq_of_forall_le_coe_iff; intro m
      by_cases hm1 : 1 ≤ m
      · obtain ⟨r, rfl⟩ : ∃ r, m = 1 + r := ⟨m - 1, by omega⟩
        have hrhs : ((1 : ℕ) : WithTop ℕ) +
            hittingAfter (fun k z ↦ z k) S 0 ((shift (Fin 2 → ℤ))^[1] ω) ≤
            WithTop.some (1 + r) ↔
            hittingAfter (fun k z ↦ z k) S 0 ((shift (Fin 2 → ℤ))^[1] ω) ≤ WithTop.some r := by
          induction hittingAfter (fun k z ↦ z k) S 0 ((shift (Fin 2 → ℤ))^[1] ω)
              using WithTop.recTopCoe with
          | top => simp
          | coe s =>
            change ((1 + s : ℕ) : WithTop ℕ) ≤ ((1 + r : ℕ) : WithTop ℕ) ↔
              ((s : ℕ) : WithTop ℕ) ≤ ((r : ℕ) : WithTop ℕ)
            rw [Nat.cast_le, Nat.cast_le]; omega
        rw [hrhs, hittingAfter_le_iff, hittingAfter_le_iff]
        simp only [Set.mem_Icc, Nat.zero_le, true_and, shift_iterate_apply]
        exact ⟨fun ⟨j, ⟨hj1, hj2⟩, hjS⟩ ↦
            ⟨j - 1, by omega, by rwa [Nat.sub_add_cancel hj1]⟩,
          fun ⟨j, hj2, hjS⟩ ↦ ⟨1 + j, ⟨by omega, by omega⟩, by rwa [Nat.add_comm]⟩⟩
      · refine iff_of_false (fun hle ↦ ?_) ?_
        · rw [← Nat.cast_withTop] at hle
          exact hm1 (Nat.cast_le.mp ((le_hittingAfter ω).trans hle))
        · induction hittingAfter (fun k z ↦ z k) S 0 ((shift (Fin 2 → ℤ))^[1] ω)
              using WithTop.recTopCoe with
          | top => simp
          | coe s =>
            intro hle
            change ((1 + s : ℕ) : WithTop ℕ) ≤ ((m : ℕ) : WithTop ℕ) at hle
            have := Nat.cast_le.mp hle; omega
    have h0_eq : hittingAfter (fun k z ↦ z k) {0} 0 ω =
        hittingAfter (fun k z ↦ z k) {0} 1 ω := by
      apply WithTop.eq_of_forall_le_coe_iff; intro m
      rw [hittingAfter_le_iff, hittingAfter_le_iff]
      simp only [Set.mem_Icc, Nat.zero_le, true_and, mem_singleton_iff]
      exact ⟨fun ⟨j, hjm, hj0⟩ ↦
          ⟨j, ⟨Nat.pos_of_ne_zero fun h ↦ hy (h0 ▸ h ▸ hj0), hjm⟩, hj0⟩,
        fun ⟨j, ⟨_, hjm⟩, hj0⟩ ↦ ⟨j, hjm, hj0⟩⟩
    have hlt_add (a b : WithTop ℕ) :
        ((1 : ℕ) : WithTop ℕ) + a < ((1 : ℕ) : WithTop ℕ) + b ↔ a < b := by
      induction a using WithTop.recTopCoe with
      | top => simp
      | coe r =>
        induction b using WithTop.recTopCoe with
        | top => change ((1 + r : ℕ) : WithTop ℕ) < ⊤ ↔ ((r : ℕ) : WithTop ℕ) < ⊤; simp
        | coe s =>
          change ((1 + r : ℕ) : WithTop ℕ) < ((1 + s : ℕ) : WithTop ℕ) ↔
            ((r : ℕ) : WithTop ℕ) < ((s : ℕ) : WithTop ℕ)
          simp only [Nat.cast_lt]; omega
    simp only [E, mem_hitBeforeEvent_iff, mem_preimage, h0_eq, h1, hlt_add]
  rw [measureReal_congr hae, latticeWalk_markovChainLaw_real_shift_one 2 hEm y]
  have hterm (z : Fin 2 → ℤ) :
      (markovChainLaw (Measure.dirac z) (latticeWalk 2)).real E =
        1 - (latticeWalk 2).hitBeforeProb {y} {0} z := by
    have hhit : markovChainLaw (Measure.dirac z) (latticeWalk 2)
        {ω | hittingAfter (fun k ω ↦ ω k) ({y} ∪ {0}) 0 ω ≠ ⊤} = 1 := by
      rw [← prob_compl_eq_zero_iff (measurableSet_hittingAfter_coord_ne_top
        ((measurableSet_singleton y).union (measurableSet_singleton 0)) 0)]
      exact ae_iff.mp ((latticeWalk_ae_forall_infinite_visits (d := 2) le_rfl
        (Measure.dirac z)).mono fun ω hinf ↦ by
        obtain ⟨m, hm⟩ := (hinf 0).nonempty
        exact ne_top_of_le_ne_top WithTop.coe_ne_top
          (hittingAfter_le_of_mem (Nat.zero_le m) (Or.inr hm)))
    have hadd := (latticeWalk 2).hitBeforeProb_add_symm_eq_one
      (measurableSet_singleton y) (measurableSet_singleton 0) (Set.disjoint_singleton.mpr hy) hhit
    have hE_eq : (latticeWalk 2).hitBeforeProb {0} {y} z =
        (markovChainLaw (Measure.dirac z) (latticeWalk 2)).real E :=
      (latticeWalk 2).hitBeforeProb_def {0} {y} z
    linarith
  simp_rw [hterm, latticeWalk_two_hitBeforeProb_singleton_origin hy]
  have hay_pos : 0 < latticePotentialKernel y := latticePotentialKernel_pos hy
  have hcard : (((SimpleGraph.latticeGraph 2).neighborFinset y).card : ℝ) = 4 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.degree_latticeGraph]; norm_num
  have hp_y := sum_neighborFinset_latticePotentialKernel_sub y
  rw [ite_eq_right hy] at hp_y
  have hp_0 := sum_neighborFinset_latticePotentialKernel_sub 0
  rw [ite_eq_left rfl, latticePotentialKernel_zero, sub_zero] at hp_0
  have hshift : ∑ z ∈ (SimpleGraph.latticeGraph 2).neighborFinset y,
      latticePotentialKernel (z - y) =
      ∑ v ∈ (SimpleGraph.latticeGraph 2).neighborFinset 0, latticePotentialKernel v := by
    refine Finset.sum_bij (fun z _ ↦ z - y) (fun z hz ↦ ?_) (fun z₁ _ z₂ _ h ↦ sub_left_inj.mp h)
      (fun v hv ↦ ⟨v + y, ?_, add_sub_cancel_right v y⟩) (fun _ _ ↦ rfl)
    · rw [SimpleGraph.mem_neighborFinset, SimpleGraph.latticeGraph_adj] at hz ⊢
      obtain ⟨p, rfl⟩ := hz; exact ⟨p, by abel⟩
    · rw [SimpleGraph.mem_neighborFinset, SimpleGraph.latticeGraph_adj] at hv ⊢
      obtain ⟨p, rfl⟩ := hv; exact ⟨p, by abel⟩
  have hsum_y : ∑ z ∈ (SimpleGraph.latticeGraph 2).neighborFinset y,
      latticePotentialKernel z = 4 * latticePotentialKernel y := by linarith
  have hsum_zy : ∑ z ∈ (SimpleGraph.latticeGraph 2).neighborFinset y,
      latticePotentialKernel (z - y) = 4 := by rw [hshift]; linarith
  have hsimp : ∑ z ∈ (SimpleGraph.latticeGraph 2).neighborFinset y,
      (1 - (latticePotentialKernel z + latticePotentialKernel y -
        latticePotentialKernel (z - y)) / (2 * latticePotentialKernel y)) =
      4 - (∑ z ∈ (SimpleGraph.latticeGraph 2).neighborFinset y, latticePotentialKernel z +
        4 * latticePotentialKernel y -
        ∑ z ∈ (SimpleGraph.latticeGraph 2).neighborFinset y, latticePotentialKernel (z - y)) /
        (2 * latticePotentialKernel y) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_one, hcard, ← Finset.sum_div,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [hsimp, hsum_y, hsum_zy, Nat.cast_ofNat]
  field_simp [hay_pos.ne']; ring

/-- **Exact planar singleton killed Green formula**: for all `x y : Fin 2 → ℤ`,
`(latticeWalk 2).killedGreen {0} x y = a(x) + a(y) - a(x - y)`. -/
theorem latticeWalk_two_killedGreen_singleton_zero (x y : Fin 2 → ℤ) :
    (latticeWalk 2).killedGreen {0} x y =
      latticePotentialKernel x + latticePotentialKernel y - latticePotentialKernel (x - y) := by
  by_cases hy : y = 0
  · subst hy
    rw [(latticeWalk 2).killedGreen_of_mem_right x (Set.mem_singleton 0),
      latticePotentialKernel_zero, add_zero, sub_zero, sub_self]
  · have hdiag : (latticeWalk 2).killedGreen {0} y y = 2 * latticePotentialKernel y := by
      rw [latticeWalk_killedGreen_self_of_le_two le_rfl {0}
        (by simpa [Set.mem_singleton_iff] using hy),
        latticeWalk_two_prob_hit_zero_lt_return hy, inv_inv]
    rw [(latticeWalk 2).killedGreen_eq_hitBeforeProb_mul_self (measurableSet_singleton 0) x y,
      hdiag, latticeWalk_two_hitBeforeProb_singleton_origin hy x,
      div_mul_cancel₀ _ (mul_pos zero_lt_two (latticePotentialKernel_pos hy)).ne']

/-- **Planar killed Green limit at infinity**: for any finite nonempty `A : Finset (Fin 2 → ℤ)`,
any basepoint `a₀ ∈ A`, and any `y : Fin 2 → ℤ`, `(latticeWalk 2).killedGreen A y x` converges
along `Filter.cofinite` to `a(y - a₀) - ∑ w ∈ A, latticeHitAtProb 2 A y w * a(w - a₀)`. -/
theorem tendsto_latticeWalk_two_killedGreen_cofinite {A : Finset (Fin 2 → ℤ)}
    {a₀ : Fin 2 → ℤ} (ha₀ : a₀ ∈ A) (y : Fin 2 → ℤ) :
    Tendsto (fun x : Fin 2 → ℤ ↦ (latticeWalk 2).killedGreen (A : Set (Fin 2 → ℤ)) y x)
      Filter.cofinite
      (𝓝 (latticePotentialKernel (y - a₀) -
        ∑ w ∈ A, latticeHitAtProb 2 (A : Set (Fin 2 → ℤ)) y w *
          latticePotentialKernel (w - a₀))) := by
  have hsingle (u x : Fin 2 → ℤ) : (latticeWalk 2).killedGreen {a₀} u x =
      latticePotentialKernel (u - a₀) + latticePotentialKernel (x - a₀) -
        latticePotentialKernel (u - x) := by
    have htr := latticeWalk_killedGreen_image_add 2 {a₀} u x (-a₀)
    have himg : (· + -a₀) '' ({a₀} : Set (Fin 2 → ℤ)) = {0} := by
      ext z; simp [add_neg_cancel]
    rw [himg, latticeWalk_two_killedGreen_singleton_zero] at htr
    rw [← htr, ← sub_eq_add_neg, ← sub_eq_add_neg, show (u - a₀) - (x - a₀) = u - x by abel]
  have hdiff (u : Fin 2 → ℤ) :
      Tendsto (fun x : Fin 2 → ℤ ↦ latticePotentialKernel (x - a₀) - latticePotentialKernel (x - u))
        Filter.cofinite (𝓝 0) := by
    have h1 := tendsto_latticePotentialKernel_sub_cofinite a₀
    have h2 := tendsto_latticePotentialKernel_sub_cofinite u
    simpa only [sub_self] using (h1.sub h2).congr fun x ↦ by ring
  have hlim : Tendsto (fun x : Fin 2 → ℤ ↦
        (latticePotentialKernel (y - a₀) +
          (latticePotentialKernel (x - a₀) - latticePotentialKernel (x - y))) -
        ∑ w ∈ A, latticeHitAtProb 2 (A : Set (Fin 2 → ℤ)) y w *
          (latticePotentialKernel (w - a₀) +
            (latticePotentialKernel (x - a₀) - latticePotentialKernel (x - w))))
      Filter.cofinite
      (𝓝 (latticePotentialKernel (y - a₀) -
        ∑ w ∈ A, latticeHitAtProb 2 (A : Set (Fin 2 → ℤ)) y w *
          latticePotentialKernel (w - a₀))) := by
    have hL : Tendsto (fun x : Fin 2 → ℤ ↦
          latticePotentialKernel (y - a₀) +
            (latticePotentialKernel (x - a₀) - latticePotentialKernel (x - y)))
        Filter.cofinite (𝓝 (latticePotentialKernel (y - a₀))) := by
      simpa only [add_zero] using tendsto_const_nhds.add (hdiff y)
    have hR : Tendsto (fun x : Fin 2 → ℤ ↦
          ∑ w ∈ A, latticeHitAtProb 2 (A : Set (Fin 2 → ℤ)) y w *
            (latticePotentialKernel (w - a₀) +
              (latticePotentialKernel (x - a₀) - latticePotentialKernel (x - w))))
        Filter.cofinite
        (𝓝 (∑ w ∈ A, latticeHitAtProb 2 (A : Set (Fin 2 → ℤ)) y w *
          latticePotentialKernel (w - a₀))) :=
      tendsto_finset_sum_real A fun w _ ↦ by
        simpa only [add_zero] using
          (tendsto_const_nhds.add (hdiff w)).const_mul
            (latticeHitAtProb 2 (A : Set (Fin 2 → ℤ)) y w)
    exact hL.sub hR
  refine hlim.congr fun x ↦ ?_
  have hexp := (latticeWalk 2).killedGreen_eq_add_tsum_of_subset
    (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr ha₀))
    (latticeWalk_killedGreenENNReal_ne_top_of_nonempty 2 ⟨a₀, Set.mem_singleton a₀⟩ y x)
  have htsum : (∑' w : Fin 2 → ℤ, ((A : Set (Fin 2 → ℤ)) \ {a₀}).indicator (fun w ↦
      (markovChainLaw (Measure.dirac y) (latticeWalk 2)).real
        {ω | hittingAfter (fun k z ↦ z k) (A : Set (Fin 2 → ℤ)) 0 ω ≠ ⊤ ∧
          stoppedValue (fun k z ↦ z k)
            (hittingAfter (fun k z ↦ z k) (A : Set (Fin 2 → ℤ)) 0) ω = w} *
        (latticeWalk 2).killedGreen {a₀} w x) w) =
      ∑ w ∈ A, latticeHitAtProb 2 (A : Set (Fin 2 → ℤ)) y w *
        (latticeWalk 2).killedGreen {a₀} w x := by
    rw [tsum_eq_sum (s := A) fun w hw ↦
      Set.indicator_of_notMem (fun h : w ∈ (A : Set (Fin 2 → ℤ)) \ {a₀} ↦
        hw (Finset.mem_coe.mp h.1)) _]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    by_cases hwa : w = a₀
    · subst hwa
      rw [Set.indicator_of_notMem (by simp),
        (latticeWalk 2).killedGreen_of_mem_left (measurableSet_singleton w) (Set.mem_singleton w) x,
        mul_zero]
    · rw [Set.indicator_of_mem (show w ∈ (A : Set (Fin 2 → ℤ)) \ {a₀} from
        ⟨Finset.mem_coe.mpr hw, hwa⟩), ← latticeHitAtProb_def]
  rw [htsum] at hexp
  have hGA : (latticeWalk 2).killedGreen (A : Set (Fin 2 → ℤ)) y x =
      (latticeWalk 2).killedGreen {a₀} y x -
        ∑ w ∈ A, latticeHitAtProb 2 (A : Set (Fin 2 → ℤ)) y w *
          (latticeWalk 2).killedGreen {a₀} w x := by linarith
  rw [hGA, hsingle y x]
  have hneg (u : Fin 2 → ℤ) : latticePotentialKernel (u - x) = latticePotentialKernel (x - u) := by
    rw [← latticePotentialKernel_neg (x - u), neg_sub]
  rw [hneg y]
  have hsum_rw : ∑ w ∈ A, latticeHitAtProb 2 (A : Set (Fin 2 → ℤ)) y w *
      (latticeWalk 2).killedGreen {a₀} w x =
      ∑ w ∈ A, latticeHitAtProb 2 (A : Set (Fin 2 → ℤ)) y w *
        (latticePotentialKernel (w - a₀) +
          (latticePotentialKernel (x - a₀) - latticePotentialKernel (x - w))) :=
    Finset.sum_congr rfl fun w _ ↦ by rw [hsingle w x, hneg w]; ring
  rw [hsum_rw]; ring

/-- Planar limit of `latticeHitAtProb 2 A x y` along `Filter.cofinite` exists for every
`y : Fin 2 → ℤ` and finite nonempty `A : Finset (Fin 2 → ℤ)`. -/
theorem exists_tendsto_latticeHitAtProb_two_cofinite {A : Finset (Fin 2 → ℤ)} (hA : A.Nonempty)
    (y : Fin 2 → ℤ) :
    ∃ L : ℝ, Tendsto (fun x : Fin 2 → ℤ ↦ latticeHitAtProb 2 (A : Set (Fin 2 → ℤ)) x y)
      Filter.cofinite (𝓝 L) := by
  classical
  by_cases hy : y ∈ A
  · obtain ⟨a₀, ha₀⟩ := hA
    refine ⟨(1 / 4 : ℝ) * ∑ z ∈ (SimpleGraph.latticeGraph 2).neighborFinset y,
      if z ∈ (A : Set (Fin 2 → ℤ)) then 0 else
        (latticePotentialKernel (z - a₀) -
          ∑ w ∈ A, latticeHitAtProb 2 (A : Set (Fin 2 → ℤ)) z w *
            latticePotentialKernel (w - a₀)), ?_⟩
    have hlim : Tendsto (fun x : Fin 2 → ℤ ↦
          (1 / 4 : ℝ) * ∑ z ∈ (SimpleGraph.latticeGraph 2).neighborFinset y,
            if z ∈ (A : Set (Fin 2 → ℤ)) then 0 else
              (latticeWalk 2).killedGreen (A : Set (Fin 2 → ℤ)) z x)
        Filter.cofinite
        (𝓝 ((1 / 4 : ℝ) * ∑ z ∈ (SimpleGraph.latticeGraph 2).neighborFinset y,
          if z ∈ (A : Set (Fin 2 → ℤ)) then 0 else
            (latticePotentialKernel (z - a₀) -
              ∑ w ∈ A, latticeHitAtProb 2 (A : Set (Fin 2 → ℤ)) z w *
                latticePotentialKernel (w - a₀)))) := by
      refine (tendsto_finset_sum_real _ fun z _ ↦ ?_).const_mul _
      split_ifs
      · exact tendsto_const_nhds
      · exact tendsto_latticeWalk_two_killedGreen_cofinite ha₀ z
    refine hlim.congr' ?_
    have hev : ∀ᶠ x : Fin 2 → ℤ in Filter.cofinite, x ∉ (A : Set (Fin 2 → ℤ)) := by
      rw [Filter.eventually_cofinite]; simp
    filter_upwards [hev] with x hx
    rw [latticeHitAtProb_eq_inv_mul_sum_killedGreen 2 hx (Finset.mem_coe.mpr hy), Nat.cast_ofNat]
    norm_num
  · refine ⟨0, tendsto_const_nhds.congr fun x ↦ ?_⟩
    exact (latticeHitAtProb_eq_zero_of_notMem 2 x (by simpa using hy)).symm

end PlanarKilledGreen

/-! ### Section 2: Unified Discrete Harmonic Measure from Infinity (`2 ≤ d`) -/

section HarmonicMeasure

/-- The discrete harmonic measure from infinity of a finite set `A : Finset (Fin d → ℤ)` at
`y : Fin d → ℤ`, defined as the cofinite limit of `latticeHitAtProb / latticeHitProb`. -/
def latticeHarmonicMeasure (d : ℕ) [NeZero d] (A : Finset (Fin d → ℤ)) (y : Fin d → ℤ) : ℝ :=
  Filter.limUnder Filter.cofinite
    (fun x ↦ latticeHitAtProb d (A : Set (Fin d → ℤ)) x y /
      latticeHitProb d (A : Set (Fin d → ℤ)) x)

/-- Definitional expansion of `ProbabilityTheory.latticeHarmonicMeasure`. -/
theorem latticeHarmonicMeasure_def (d : ℕ) [NeZero d] (A : Finset (Fin d → ℤ)) (y : Fin d → ℤ) :
    latticeHarmonicMeasure d A y =
      Filter.limUnder Filter.cofinite
        (fun x ↦ latticeHitAtProb d (A : Set (Fin d → ℤ)) x y /
          latticeHitProb d (A : Set (Fin d → ℤ)) x) := (rfl)

private lemma exists_tendsto_hitAt_div_hit_cofinite {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {A : Finset (Fin d → ℤ)} (hA : A.Nonempty) (y : Fin d → ℤ) :
    ∃ L : ℝ, Tendsto (fun x : Fin d → ℤ ↦
        latticeHitAtProb d (A : Set (Fin d → ℤ)) x y /
          latticeHitProb d (A : Set (Fin d → ℤ)) x)
      Filter.cofinite (𝓝 L) := by
  by_cases hd2 : d = 2
  · subst hd2
    obtain ⟨L, hL⟩ := exists_tendsto_latticeHitAtProb_two_cofinite hA y
    refine ⟨L, hL.congr fun x ↦ ?_⟩
    rw [latticeHitProb_eq_one_of_le_two le_rfl (Finset.coe_nonempty.mpr hA) x, div_one]
  · have hd3 : 3 ≤ d := by omega
    have hcap_pos : 0 < latticeCapacity d A := latticeCapacity_pos_of_nonempty hd3 hA
    by_cases hy : y ∈ A
    · refine ⟨latticeEscapeProb d (A : Set (Fin d → ℤ)) y / latticeCapacity d A, ?_⟩
      have hq := (tendsto_latticeHitAtProb_div_green_cofinite hd3 A hy).div
        (tendsto_latticeHitProb_div_green_cofinite hd3 A) hcap_pos.ne'
      refine hq.congr fun x ↦ ?_
      exact div_div_div_cancel_right₀ (latticeWalk_killedGreen_empty_pos hd3 0 x).ne' _ _
    · refine ⟨0, tendsto_const_nhds.congr fun x ↦ ?_⟩
      rw [latticeHitAtProb_eq_zero_of_notMem d x (by simpa using hy), zero_div]

/-- **Unified harmonic measure convergence (`2 ≤ d`)**: for every nonempty finite `A ⊆ ℤᵈ` and
every `y : Fin d → ℤ`, `latticeHitAtProb d A x y / latticeHitProb d A x` converges to
`latticeHarmonicMeasure d A y` along `Filter.cofinite`. -/
theorem tendsto_latticeHitAtProb_div_latticeHitProb_cofinite {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {A : Finset (Fin d → ℤ)} (hA : A.Nonempty) (y : Fin d → ℤ) :
    Tendsto (fun x : Fin d → ℤ ↦
        latticeHitAtProb d (A : Set (Fin d → ℤ)) x y /
          latticeHitProb d (A : Set (Fin d → ℤ)) x)
      Filter.cofinite (𝓝 (latticeHarmonicMeasure d A y)) := by
  rw [latticeHarmonicMeasure_def]
  exact tendsto_nhds_limUnder (exists_tendsto_hitAt_div_hit_cofinite hd hA y)

/-- **Planar convergence (`d = 2`)**: for every nonempty finite `A ⊆ ℤ²`,
`latticeHitAtProb 2 A x y → latticeHarmonicMeasure 2 A y` along `Filter.cofinite`. -/
theorem tendsto_latticeHitAtProb_two_cofinite {A : Finset (Fin 2 → ℤ)} (hA : A.Nonempty)
    (y : Fin 2 → ℤ) :
    Tendsto (fun x : Fin 2 → ℤ ↦ latticeHitAtProb 2 (A : Set (Fin 2 → ℤ)) x y)
      Filter.cofinite (𝓝 (latticeHarmonicMeasure 2 A y)) := by
  refine (tendsto_latticeHitAtProb_div_latticeHitProb_cofinite le_rfl hA y).congr fun x ↦ ?_
  rw [latticeHitProb_eq_one_of_le_two le_rfl (Finset.coe_nonempty.mpr hA) x, div_one]

/-- **Transient representation (`3 ≤ d`)**: for every nonempty finite `A ⊆ ℤᵈ` and `y ∈ A`,
`latticeHarmonicMeasure d A y = latticeEscapeProb d A y / latticeCapacity d A`. -/
theorem latticeHarmonicMeasure_eq_escapeProb_div_capacity {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    {A : Finset (Fin d → ℤ)} (hA : A.Nonempty) {y : Fin d → ℤ} (hy : y ∈ A) :
    latticeHarmonicMeasure d A y =
      latticeEscapeProb d (A : Set (Fin d → ℤ)) y / latticeCapacity d A := by
  have hcap_pos : 0 < latticeCapacity d A := latticeCapacity_pos_of_nonempty hd hA
  have hq : Tendsto (fun x : Fin d → ℤ ↦
        latticeHitAtProb d (A : Set (Fin d → ℤ)) x y /
          latticeHitProb d (A : Set (Fin d → ℤ)) x)
      Filter.cofinite (𝓝 (latticeEscapeProb d (A : Set (Fin d → ℤ)) y / latticeCapacity d A)) := by
    refine ((tendsto_latticeHitAtProb_div_green_cofinite hd A hy).div
      (tendsto_latticeHitProb_div_green_cofinite hd A) hcap_pos.ne').congr fun x ↦ ?_
    exact div_div_div_cancel_right₀ (latticeWalk_killedGreen_empty_pos hd 0 x).ne' _ _
  have : NeBot (Filter.cofinite : Filter (Fin d → ℤ)) := Filter.cofinite_neBot
  exact tendsto_nhds_unique
    (tendsto_latticeHitAtProb_div_latticeHitProb_cofinite (by omega) hA y) hq

/-- Nonnegativity of `latticeHarmonicMeasure` for `2 ≤ d` and nonempty `A`. -/
theorem latticeHarmonicMeasure_nonneg {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {A : Finset (Fin d → ℤ)} (hA : A.Nonempty) (y : Fin d → ℤ) :
    0 ≤ latticeHarmonicMeasure d A y := by
  have : NeBot (Filter.cofinite : Filter (Fin d → ℤ)) := Filter.cofinite_neBot
  exact ge_of_tendsto (tendsto_latticeHitAtProb_div_latticeHitProb_cofinite hd hA y)
    (Eventually.of_forall fun x ↦ div_nonneg (latticeHitAtProb_nonneg d _ x y)
      (latticeHitProb_nonneg d _ x))

/-- Upper bound `latticeHarmonicMeasure d A y ≤ 1` for `2 ≤ d` and nonempty `A`. -/
theorem latticeHarmonicMeasure_le_one {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {A : Finset (Fin d → ℤ)} (hA : A.Nonempty) (y : Fin d → ℤ) :
    latticeHarmonicMeasure d A y ≤ 1 := by
  have : NeBot (Filter.cofinite : Filter (Fin d → ℤ)) := Filter.cofinite_neBot
  refine le_of_tendsto (tendsto_latticeHitAtProb_div_latticeHitProb_cofinite hd hA y)
    (Eventually.of_forall fun x ↦ ?_)
  by_cases hp : latticeHitProb d (A : Set (Fin d → ℤ)) x = 0
  · rw [hp, div_zero]; exact zero_le_one
  · exact (div_le_one (lt_of_le_of_ne (latticeHitProb_nonneg d _ x) (Ne.symm hp))).mpr
      (latticeHitAtProb_le_latticeHitProb d _ x y)

/-- `latticeHarmonicMeasure d A y = 0` whenever `y ∉ A` (`2 ≤ d`, `A.Nonempty`). -/
@[simp, grind =]
theorem latticeHarmonicMeasure_eq_zero_of_notMem {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {A : Finset (Fin d → ℤ)} (hA : A.Nonempty) {y : Fin d → ℤ} (hy : y ∉ A) :
    latticeHarmonicMeasure d A y = 0 := by
  have : NeBot (Filter.cofinite : Filter (Fin d → ℤ)) := Filter.cofinite_neBot
  refine tendsto_nhds_unique (tendsto_latticeHitAtProb_div_latticeHitProb_cofinite hd hA y) ?_
  refine tendsto_const_nhds.congr fun x ↦ ?_
  rw [latticeHitAtProb_eq_zero_of_notMem d x (by simpa using hy), zero_div]

private lemma latticeHitProb_pos_of_nonempty {d : ℕ} [NeZero d] {A : Set (Fin d → ℤ)}
    (hA : A.Nonempty) (x : Fin d → ℤ) : 0 < latticeHitProb d A x := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨m, hm⟩ := (Kernel.reaches_def x a).mp
    ((Kernel.isIrreducible_count_iff_forall_reaches.mp
      (instIsIrreducibleCountLatticeWalk d)) x a)
  rw [latticeHitProb_def, measureReal_def]
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  refine (lt_of_lt_of_le ?_ (measure_mono (s := {ω : ℕ → Fin d → ℤ | ω m = a}) fun ω hω ↦
    ne_top_of_le_ne_top WithTop.coe_ne_top
      (hittingAfter_le_of_mem (Nat.zero_le m) (hω ▸ ha)))).ne'
  rwa [Measure.markovChainLaw_setOf_apply_eq_comp, Measure.dirac_bind (Kernel.measurable _)]

/-- Probability normalization: `∑ y ∈ A, latticeHarmonicMeasure d A y = 1` for `2 ≤ d` and
nonempty finite `A`. -/
theorem sum_latticeHarmonicMeasure_eq_one {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {A : Finset (Fin d → ℤ)} (hA : A.Nonempty) :
    ∑ y ∈ A, latticeHarmonicMeasure d A y = 1 := by
  have : NeBot (Filter.cofinite : Filter (Fin d → ℤ)) := Filter.cofinite_neBot
  have hsum := tendsto_finset_sum_real A fun y _ ↦
    tendsto_latticeHitAtProb_div_latticeHitProb_cofinite hd hA y
  have h1 : Tendsto (fun x : Fin d → ℤ ↦
      ∑ y ∈ A, latticeHitAtProb d (A : Set (Fin d → ℤ)) x y /
        latticeHitProb d (A : Set (Fin d → ℤ)) x) Filter.cofinite (𝓝 1) := by
    refine tendsto_const_nhds.congr fun x ↦ ?_
    rw [← Finset.sum_div, sum_latticeHitAtProb_eq_latticeHitProb,
      div_self (latticeHitProb_pos_of_nonempty (Finset.coe_nonempty.mpr hA) x).ne']
  exact tendsto_nhds_unique hsum h1

/-- Translation invariance of `latticeHarmonicMeasure`. -/
theorem latticeHarmonicMeasure_image_add {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {A : Finset (Fin d → ℤ)} (hA : A.Nonempty) (y v : Fin d → ℤ) :
    latticeHarmonicMeasure d (A.image (· + v)) (y + v) = latticeHarmonicMeasure d A y := by
  have : NeBot (Filter.cofinite : Filter (Fin d → ℤ)) := Filter.cofinite_neBot
  have hshift : Tendsto (fun x : Fin d → ℤ ↦ x + v) Filter.cofinite Filter.cofinite :=
    (add_left_injective v).tendsto_cofinite
  have h1 := (tendsto_latticeHitAtProb_div_latticeHitProb_cofinite hd
    (hA.image (· + v)) (y + v)).comp hshift
  have h2 := tendsto_latticeHitAtProb_div_latticeHitProb_cofinite hd hA y
  have hcongr : (fun x : Fin d → ℤ ↦
      latticeHitAtProb d ((A.image (· + v) : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))
        (x + v) (y + v) /
      latticeHitProb d ((A.image (· + v) : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) (x + v)) =
      fun x ↦ latticeHitAtProb d (A : Set (Fin d → ℤ)) x y /
        latticeHitProb d (A : Set (Fin d → ℤ)) x := funext fun x ↦ by
    rw [Finset.coe_image, latticeHitAtProb_image_add, latticeHitProb_image_add]
  exact tendsto_nhds_unique (hcongr ▸ h1) h2

/-- Reflection invariance of `latticeHarmonicMeasure`. -/
theorem latticeHarmonicMeasure_image_neg {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {A : Finset (Fin d → ℤ)} (hA : A.Nonempty) (y : Fin d → ℤ) :
    latticeHarmonicMeasure d (A.image Neg.neg) (-y) = latticeHarmonicMeasure d A y := by
  have : NeBot (Filter.cofinite : Filter (Fin d → ℤ)) := Filter.cofinite_neBot
  have hneg : Tendsto (fun x : Fin d → ℤ ↦ -x) Filter.cofinite Filter.cofinite :=
    neg_injective.tendsto_cofinite
  have h1 := (tendsto_latticeHitAtProb_div_latticeHitProb_cofinite hd
    (hA.image Neg.neg) (-y)).comp hneg
  have h2 := tendsto_latticeHitAtProb_div_latticeHitProb_cofinite hd hA y
  have hcongr : (fun x : Fin d → ℤ ↦
      latticeHitAtProb d ((A.image Neg.neg : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) (-x) (-y) /
        latticeHitProb d ((A.image Neg.neg : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) (-x)) =
      fun x ↦ latticeHitAtProb d (A : Set (Fin d → ℤ)) x y /
        latticeHitProb d (A : Set (Fin d → ℤ)) x := funext fun x ↦ by
    rw [Finset.coe_image, latticeHitAtProb_image_neg, latticeHitProb_image_neg]
  exact tendsto_nhds_unique (hcongr ▸ h1) h2

/-- **Domain antitonicity of `latticeHarmonicMeasure` (`2 ≤ d`)**: if `A' ⊆ A` with `A'.Nonempty`
and `y ∈ A'`, then `latticeHarmonicMeasure d A y ≤ latticeHarmonicMeasure d A' y`. -/
theorem latticeHarmonicMeasure_anti {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {A' A : Finset (Fin d → ℤ)} (hsub : A' ⊆ A) (hA' : A'.Nonempty) {y : Fin d → ℤ}
    (hy : y ∈ A') :
    latticeHarmonicMeasure d A y ≤ latticeHarmonicMeasure d A' y := by
  have : NeBot (Filter.cofinite : Filter (Fin d → ℤ)) := Filter.cofinite_neBot
  have hA : A.Nonempty := hA'.mono hsub
  refine le_of_tendsto_of_tendsto
    (tendsto_latticeHitAtProb_div_latticeHitProb_cofinite hd hA y)
    (tendsto_latticeHitAtProb_div_latticeHitProb_cofinite hd hA' y)
    (Eventually.of_forall fun x ↦ ?_)
  exact div_le_div₀ (latticeHitAtProb_nonneg d _ x y)
    (latticeHitAtProb_anti d (Finset.coe_subset.mpr hsub) x (Finset.mem_coe.mpr hy))
    (latticeHitProb_pos_of_nonempty (Finset.coe_nonempty.mpr hA') x)
    (latticeHitProb_mono d (Finset.coe_subset.mpr hsub) x)

/-- Harmonic measure of a singleton `{a}` at `a` equals `1`. -/
@[simp, grind =]
theorem latticeHarmonicMeasure_singleton {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (a : Fin d → ℤ) {y : Fin d → ℤ} (hy : y ∈ ({a} : Finset (Fin d → ℤ))) :
    latticeHarmonicMeasure d {a} y = 1 := by
  rw [Finset.mem_singleton] at hy; subst hy
  simpa using sum_latticeHarmonicMeasure_eq_one hd (Finset.singleton_nonempty y)

end HarmonicMeasure

/-! ### Section 3: Exterior-Boundary Support Characterization, Erasure, and Witnesses -/

section SupportAndWitnesses

private lemma latticeWalk_ae_all_adj (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (latticeWalk d),
      ∀ k : ℕ, (SimpleGraph.intLatticeGraph d).Adj (ω k) (ω (k + 1)) := by
  classical
  rw [ae_all_iff]; intro k
  have hpair := markovChainLaw_map_pair_succ (Measure.dirac x) (latticeWalk d) k
  let D : Set ((Fin d → ℤ) × (Fin d → ℤ)) := {p | ¬ (SimpleGraph.intLatticeGraph d).Adj p.1 p.2}
  have hDm : MeasurableSet D := D.to_countable.measurableSet
  have h0 : markovChainLaw (Measure.dirac x) (latticeWalk d)
      {ω | ¬ (SimpleGraph.intLatticeGraph d).Adj (ω k) (ω (k + 1))} = 0 := by
    change markovChainLaw (Measure.dirac x) (latticeWalk d)
      ((fun ω : ℕ → Fin d → ℤ ↦ (ω k, ω (k + 1))) ⁻¹' D) = 0
    rw [← Measure.map_apply (by fun_prop) hDm, hpair, Measure.compProd_apply hDm]
    refine lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hDm) |>.mpr
      (ae_of_all _ fun u ↦ ?_)
    dsimp only [Pi.zero_apply]
    have hpre : Prod.mk u ⁻¹' D = {v | ¬ (SimpleGraph.latticeGraph d).Adj u v} := by
      ext v; simp [D, SimpleGraph.latticeGraph_eq_intLatticeGraph]
    rw [hpre]
    have htsum : latticeWalk d u {v | ¬ (SimpleGraph.latticeGraph d).Adj u v} =
        ∑' v : Fin d → ℤ, ({v | ¬ (SimpleGraph.latticeGraph d).Adj u v} : Set _).indicator
          (fun v ↦ latticeWalk d u {v}) v := by
      rw [← lintegral_indicator_one (Set.to_countable _).measurableSet, lintegral_countable']
      refine tsum_congr fun v ↦ ?_
      by_cases hv : ¬ (SimpleGraph.latticeGraph d).Adj u v
      · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, Pi.one_apply, one_mul]
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, zero_mul]
    rw [htsum]
    have hzero : ∀ v : Fin d → ℤ,
        ({v | ¬ (SimpleGraph.latticeGraph d).Adj u v} : Set _).indicator
          (fun v ↦ latticeWalk d u {v}) v = 0 := fun v ↦ by
      by_cases hv : ¬ (SimpleGraph.latticeGraph d).Adj u v
      · rw [Set.indicator_of_mem hv, latticeWalk_apply_singleton_eq_ite, ite_eq_right hv]
      · rw [Set.indicator_of_notMem hv]
    simp_rw [hzero]; exact tsum_zero
  exact ae_iff.mpr (by simpa only [not_not] using h0)

private lemma ae_mem_infiniteComplComponent_before_hit {d : ℕ} [NeZero d] {A : Set (Fin d → ℤ)}
    {x : Fin d → ℤ} (hx : x ∈ Combinatorics.Grid.infiniteComplComponent A) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (latticeWalk d),
      ∀ j : ℕ, (j : WithTop ℕ) < hittingAfter (fun k z ↦ z k) A 0 ω →
        ω j ∈ Combinatorics.Grid.infiniteComplComponent A := by
  filter_upwards [markovChainLaw_dirac_ae_apply_zero (latticeWalk d) x,
    latticeWalk_ae_all_adj d x] with ω h0 hadj j hj
  induction j with
  | zero => rwa [h0]
  | succ j ih =>
    have hlt_j : (j : WithTop ℕ) < hittingAfter (fun k z ↦ z k) A 0 ω :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self j)) hj.le
    have hj_notA : ω (j + 1) ∉ A := fun hmem ↦
      not_le_of_gt hj (hittingAfter_le_of_mem (Nat.zero_le (j + 1)) hmem)
    exact Combinatorics.Grid.mem_infiniteComplComponent_of_adj (ih hlt_j) hj_notA (hadj j)

private lemma latticeHitAtProb_eq_zero_of_notMem_innerBoundary {d : ℕ} [NeZero d]
    {A : Set (Fin d → ℤ)} {x y : Fin d → ℤ}
    (hx : x ∈ Combinatorics.Grid.infiniteComplComponent A)
    (hy : y ∉ Combinatorics.Grid.innerVertexBoundary A
      (Combinatorics.Grid.infiniteComplComponent A)) :
    latticeHitAtProb d A x y = 0 := by
  rw [latticeHitAtProb_def, measureReal_def]
  suffices h0 : markovChainLaw (Measure.dirac x) (latticeWalk d)
      {ω | hittingAfter (fun k z ↦ z k) A 0 ω ≠ ⊤ ∧
        stoppedValue (fun k z ↦ z k) (hittingAfter (fun k z ↦ z k) A 0) ω = y} = 0 by
    rw [h0, ENNReal.toReal_zero]
  have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (latticeWalk d),
      ω ∉ {ω : ℕ → Fin d → ℤ | hittingAfter (fun k z ↦ z k) A 0 ω ≠ ⊤ ∧
        stoppedValue (fun k z ↦ z k) (hittingAfter (fun k z ↦ z k) A 0) ω = y} := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero (latticeWalk d) x,
      latticeWalk_ae_all_adj d x, ae_mem_infiniteComplComponent_before_hit hx] with
      ω h0 hadj hinf ⟨hne, hval⟩
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
    have hmy : ω m = y := by
      have : stoppedValue (fun k z ↦ z k) (hittingAfter (fun k z ↦ z k) A 0) ω = ω m := by
        simp only [stoppedValue, ← hm]; rfl
      exact this.symm.trans hval
    have hmA : y ∈ A := hmy ▸ (Kernel.hittingAfter_zero_eq_coe_iff.mp hm.symm).2
    have hxAc : x ∉ A := Combinatorics.Grid.infiniteComplComponent_subset_compl A hx
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ hxAc (h0 ▸ hm0 ▸ hmy ▸ hmA)
    have hprev_inf : ω (m - 1) ∈ Combinatorics.Grid.infiniteComplComponent A :=
      hinf (m - 1) (hm ▸ Nat.cast_lt.mpr (by omega))
    have hadj_m : (SimpleGraph.intLatticeGraph d).Adj (ω (m - 1)) y := by
      have := hadj (m - 1); rwa [Nat.sub_add_cancel hm_pos, hmy] at this
    exact hy (Combinatorics.Grid.mem_innerVertexBoundary_iff.mpr
      ⟨hmA, ω (m - 1), hprev_inf, hadj_m⟩)
  have h0_eq := ae_iff.mp hae
  simpa only [Set.mem_ofPred_eq, not_not] using h0_eq

private lemma ae_mem_reachable_compl_of_notMem_hit {d : ℕ} [NeZero d] {A : Set (Fin d → ℤ)}
    {x : Fin d → ℤ} (hx : x ∈ Aᶜ) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (latticeWalk d),
      hittingAfter (fun k z ↦ z k) A 0 ω = ⊤ →
        ∀ j : ℕ, ∃ hj : ω j ∈ Aᶜ,
          ((SimpleGraph.intLatticeGraph d).induce Aᶜ).Reachable ⟨x, hx⟩ ⟨ω j, hj⟩ := by
  filter_upwards [markovChainLaw_dirac_ae_apply_zero (latticeWalk d) x,
    latticeWalk_ae_all_adj d x] with ω h0 hadj htop j
  have hall_notA : ∀ k : ℕ, ω k ∈ Aᶜ := fun k hkA ↦ by
    have := hittingAfter_le_of_mem (u := fun k (z : ℕ → Fin d → ℤ) ↦ z k) (Nat.zero_le k) hkA
    rw [htop] at this; exact absurd this (not_le_of_gt (WithTop.coe_lt_top k))
  refine ⟨hall_notA j, ?_⟩
  induction j with
  | zero =>
    have : (⟨ω 0, hall_notA 0⟩ : (Aᶜ : Set (Fin d → ℤ))) = ⟨x, hx⟩ := Subtype.ext h0
    rw [this]
  | succ j ih =>
    exact ih.trans (SimpleGraph.Adj.reachable
      (show ((SimpleGraph.intLatticeGraph d).induce Aᶜ).Adj ⟨ω j, hall_notA j⟩
        ⟨ω (j + 1), hall_notA (j + 1)⟩ from hadj j))

private lemma markovChainLaw_hit_eq_top_zero_of_notMem_inf {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    {A : Set (Fin d → ℤ)} {z : Fin d → ℤ} (hzA : z ∈ Aᶜ)
    (hz : z ∉ Combinatorics.Grid.infiniteComplComponent A) :
    markovChainLaw (Measure.dirac z) (latticeWalk d)
      {ω | hittingAfter (fun k w ↦ w k) A 0 ω = ⊤} = 0 := by
  have hfin : {y : (Aᶜ : Set (Fin d → ℤ)) |
      ((SimpleGraph.intLatticeGraph d).induce Aᶜ).Reachable ⟨z, hzA⟩ y}.Finite :=
    Combinatorics.Grid.finite_reachable_compl_of_notMem_infiniteComplComponent hzA hz
  let S : Set (Fin d → ℤ) := Subtype.val '' {y : (Aᶜ : Set (Fin d → ℤ)) |
    ((SimpleGraph.intLatticeGraph d).induce Aᶜ).Reachable ⟨z, hzA⟩ y}
  have hS_fin : S.Finite := hfin.image Subtype.val
  have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac z) (latticeWalk d),
      hittingAfter (fun k w ↦ w k) A 0 ω ≠ ⊤ := by
    filter_upwards [ae_mem_reachable_compl_of_notMem_hit hzA,
      latticeWalk_ae_forall_finite_visits hd (Measure.dirac z)] with ω hreach hfin_vis htop
    have hmem : ∀ j : ℕ, ω j ∈ S := fun j ↦ by
      obtain ⟨hj, hr⟩ := hreach htop j
      exact ⟨⟨ω j, hj⟩, hr, rfl⟩
    have huniv : (Set.univ : Set ℕ) = ⋃ y ∈ S, {j : ℕ | ω j = y} := by
      ext j; simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]; exact ⟨ω j, hmem j, rfl⟩
    have hfinN : (Set.univ : Set ℕ).Finite := by
      rw [huniv]; exact hS_fin.biUnion fun y _ ↦ hfin_vis y
    exact Set.infinite_univ hfinN
  have h0_eq := ae_iff.mp hae
  simpa only [ne_eq, not_not] using h0_eq

private lemma latticeHitProb_lt_one_of_mem_infiniteComplComponent {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    {A : Set (Fin d → ℤ)} (hA : A.Finite) {z : Fin d → ℤ}
    (hz : z ∈ Combinatorics.Grid.infiniteComplComponent A) :
    latticeHitProb d A z < 1 := by
  classical
  let F : Finset (Fin d → ℤ) := hA.toFinset
  have hF_coe : (F : Set (Fin d → ℤ)) = A := hA.coe_toFinset
  have hlim : Tendsto (fun x : Fin d → ℤ ↦ latticeHitProb d A x) Filter.cofinite (𝓝 0) := by
    have h1 := tendsto_latticeHitProb_div_green_cofinite hd F
    have h2 : Tendsto (fun x : Fin d → ℤ ↦ (latticeWalk d).killedGreen ∅ 0 x)
        Filter.cofinite (𝓝 0) := by
      refine (tendsto_latticeGreen_cofinite_zero hd).congr fun x ↦ ?_
      have := latticeWalk_killedGreen_empty_eq_latticeGreen hd 0 x
      simpa only [sub_zero] using this.symm
    have hprod := h1.mul h2
    rw [mul_zero] at hprod
    refine hprod.congr fun x ↦ ?_
    rw [hF_coe, div_mul_cancel₀ _ (latticeWalk_killedGreen_empty_pos hd 0 x).ne']
  have hev1 : ∀ᶠ x : Fin d → ℤ in Filter.cofinite, latticeHitProb d A x < 1 / 2 :=
    hlim.eventually (Iio_mem_nhds (by norm_num))
  have hev2 : ∀ᶠ x : Fin d → ℤ in Filter.cofinite,
      x ∈ Combinatorics.Grid.infiniteComplComponent A := by
    rw [Filter.eventually_cofinite]
    exact (Combinatorics.Grid.finite_compl_infiniteComplComponent (by omega) hA).subset fun _ h ↦ h
  have : NeBot (Filter.cofinite : Filter (Fin d → ℤ)) := Filter.cofinite_neBot
  obtain ⟨x, hx_lt, hx_inf⟩ := (hev1.and hev2).exists
  have hpre := Combinatorics.Grid.isPreconnected_intLatticeGraph_infiniteComplComponent
    (by omega : 2 ≤ d) hA
  obtain ⟨p⟩ := hpre ⟨z, hz⟩ ⟨x, hx_inf⟩
  set k := p.length
  let u : Fin (k + 1) → Fin d → ℤ := fun i ↦ (p.getVert i.1).1
  have hu0 : u 0 = z := by simp [u]
  have hulast : u (Fin.last k) = x := by simp [u, k]
  have hu_notA : ∀ i : Fin (k + 1), u i ∉ A := fun i ↦
    Combinatorics.Grid.infiniteComplComponent_subset_compl A (p.getVert i.1).2
  have hu_adj : ∀ i : Fin k,
      (SimpleGraph.latticeGraph d).Adj (u i.castSucc) (u i.succ) := fun i ↦ by
    rw [SimpleGraph.latticeGraph_eq_intLatticeGraph]; exact p.adj_getVert_succ i.isLt
  let D : Set (ℕ → Fin d → ℤ) := {η | hittingAfter (fun j w ↦ w j) A 0 η = ⊤}
  have hDm : MeasurableSet D := by
    rw [show D = {η | hittingAfter (fun j w ↦ w j) A 0 η ≠ ⊤}ᶜ by ext η; simp [D]]
    exact (measurableSet_hittingAfter_coord_ne_top A.to_countable.measurableSet 0).compl
  have hsub : (((fun ω (i : Fin (k + 1)) ↦ ω i.1) ⁻¹' ({u} : Set (Fin (k + 1) → Fin d → ℤ))) ∩
      ((shift (Fin d → ℤ))^[k] ⁻¹' D)) ⊆ D := by
    rintro ω ⟨hpre_u, hshift_D⟩
    have hω_eq : ∀ i : Fin (k + 1), ω i.1 = u i := congrFun hpre_u
    by_contra hne
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
    have hmA : ω m ∈ A := (Kernel.hittingAfter_zero_eq_coe_iff.mp hm.symm).2
    by_cases hmk : m ≤ k
    · exact hu_notA ⟨m, Nat.lt_succ_of_le hmk⟩ ((hω_eq ⟨m, Nat.lt_succ_of_le hmk⟩).symm ▸ hmA)
    · have hle := hittingAfter_le_of_mem (u := fun j (w : ℕ → Fin d → ℤ) ↦ w j)
        (Nat.zero_le (m - k)) (show ((shift (Fin d → ℤ))^[k] ω) (m - k) ∈ A by
          simp only [shift_iterate_apply]; rwa [Nat.sub_add_cancel (by omega)])
      rw [show hittingAfter (fun j w ↦ w j) A 0 ((shift (Fin d → ℤ))^[k] ω) = ⊤ from hshift_D]
        at hle
      exact absurd hle (not_le_of_gt (WithTop.coe_lt_top _))
  have hpref_pos : 0 < markovChainLaw (Measure.dirac z) (latticeWalk d)
      ((fun ω (i : Fin (k + 1)) ↦ ω i.1) ⁻¹' ({u} : Set (Fin (k + 1) → Fin d → ℤ))) := by
    rw [← Measure.map_apply (by fun_prop) (measurableSet_singleton u),
      markovChainLaw_map_prefix_apply_singleton, Measure.dirac_apply_of_mem hu0.symm, one_mul,
      pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    rw [latticeWalk_apply_singleton_eq_ite, ite_eq_left (hu_adj i)]
    exact (ENNReal.inv_pos.mpr
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top d))).ne'
  have hDx_pos : 0 < markovChainLaw (Measure.dirac x) (latticeWalk d) D := by
    have h1 : (markovChainLaw (Measure.dirac x) (latticeWalk d)).real D =
        1 - latticeHitProb d A x := by
      rw [show D = {η | hittingAfter (fun j w ↦ w j) A 0 η ≠ ⊤}ᶜ by ext η; simp [D],
        probReal_compl_eq_one_sub
          (measurableSet_hittingAfter_coord_ne_top A.to_countable.measurableSet 0),
        ← latticeHitProb_def]
    have hpos_real : 0 < (markovChainLaw (Measure.dirac x) (latticeWalk d)).real D := by linarith
    exact (ENNReal.toReal_pos_iff.mp hpos_real).1
  have hDz_pos : 0 < markovChainLaw (Measure.dirac z) (latticeWalk d) D := by
    have hfac := Kernel.markovChainLaw_inter_shift_iterate_of_prefix (latticeWalk d) z x k
      (S := {u}) (fun _ hv ↦ (Set.mem_singleton_iff.mp hv).symm ▸ hulast) hDm
    refine lt_of_lt_of_le (ENNReal.mul_pos hpref_pos.ne' hDx_pos.ne') ?_
    rw [← hfac]; exact measure_mono hsub
  have hcompl : 1 - latticeHitProb d A z =
      (markovChainLaw (Measure.dirac z) (latticeWalk d)).real D := by
    rw [show D = {η | hittingAfter (fun j w ↦ w j) A 0 η ≠ ⊤}ᶜ by ext η; simp [D],
      probReal_compl_eq_one_sub
        (measurableSet_hittingAfter_coord_ne_top A.to_countable.measurableSet 0),
      ← latticeHitProb_def]
  have hreal_pos : 0 < (markovChainLaw (Measure.dirac z) (latticeWalk d)).real D :=
    ENNReal.toReal_pos hDz_pos.ne' (measure_ne_top _ _)
  linarith

/-- **Transient escape probability support characterization (`3 ≤ d`)**: for finite `A ⊆ ℤᵈ` and
`y ∈ A`, `0 < latticeEscapeProb d A y` iff `y` lies on the inner vertex boundary of `A` relative to
`Combinatorics.Grid.infiniteComplComponent A`. -/
theorem latticeEscapeProb_pos_iff {d : ℕ} [NeZero d] (hd : 3 ≤ d) {A : Set (Fin d → ℤ)}
    (hA : A.Finite) {y : Fin d → ℤ} (hy : y ∈ A) :
    0 < latticeEscapeProb d A y ↔
      y ∈ Combinatorics.Grid.innerVertexBoundary A
        (Combinatorics.Grid.infiniteComplComponent A) := by
  rw [latticeEscapeProb_eq_inv_mul_sum_one_sub_hitProb,
    Combinatorics.Grid.mem_innerVertexBoundary_iff]
  have hd_pos : (0 : ℝ) < (2 * (d : ℝ))⁻¹ := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega); positivity
  rw [mul_pos_iff_of_pos_left hd_pos,
    Finset.sum_pos_iff_of_nonneg (fun z _ ↦ sub_nonneg.mpr (latticeHitProb_le_one d A z))]
  constructor
  · rintro ⟨z, hz_nb, hz_pos⟩
    refine ⟨hy, z, ?_, ?_⟩
    · by_contra hz_not
      by_cases hzA : z ∈ A
      · rw [latticeHitProb_of_mem d hzA, sub_self] at hz_pos; exact lt_irrefl 0 hz_pos
      · have h0 := markovChainLaw_hit_eq_top_zero_of_notMem_inf hd hzA hz_not
        have h1 : latticeHitProb d A z = 1 := by
          rw [latticeHitProb_def,
            show {ω : ℕ → Fin d → ℤ | hittingAfter (fun k w ↦ w k) A 0 ω ≠ ⊤} =
              {ω | hittingAfter (fun k w ↦ w k) A 0 ω = ⊤}ᶜ by ext ω; simp,
            probReal_compl_eq_one_sub (by
              rw [show {ω : ℕ → Fin d → ℤ | hittingAfter (fun k w ↦ w k) A 0 ω = ⊤} =
                {ω | hittingAfter (fun k w ↦ w k) A 0 ω ≠ ⊤}ᶜ by ext ω; simp]
              exact (measurableSet_hittingAfter_coord_ne_top A.to_countable.measurableSet 0).compl),
            measureReal_def, h0, ENNReal.toReal_zero, sub_zero]
        linarith
    · rw [← SimpleGraph.latticeGraph_eq_intLatticeGraph]
      exact ((SimpleGraph.mem_neighborFinset _ _ _).mp hz_nb).symm
  · rintro ⟨_, z, hz_inf, hadj⟩
    refine ⟨z, (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_,
      sub_pos.mpr (latticeHitProb_lt_one_of_mem_infiniteComplComponent hd hA hz_inf)⟩
    rw [SimpleGraph.latticeGraph_eq_intLatticeGraph]; exact hadj.symm

private lemma latticeHitAtProb_pos_of_mem_infiniteComplComponent {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {A : Finset (Fin d → ℤ)} {x y : Fin d → ℤ}
    (hx : x ∈ Combinatorics.Grid.infiniteComplComponent (A : Set (Fin d → ℤ)))
    (hy : y ∈ Combinatorics.Grid.innerVertexBoundary (A : Set (Fin d → ℤ))
      (Combinatorics.Grid.infiniteComplComponent (A : Set (Fin d → ℤ)))) :
    0 < latticeHitAtProb d (A : Set (Fin d → ℤ)) x y := by
  obtain ⟨hyA, z, hz_inf, hadj_zy⟩ := Combinatorics.Grid.mem_innerVertexBoundary_iff.mp hy
  classical
  have hpre := Combinatorics.Grid.isPreconnected_intLatticeGraph_infiniteComplComponent hd
    A.finite_toSet
  obtain ⟨p⟩ := hpre ⟨x, hx⟩ ⟨z, hz_inf⟩
  set k := p.length
  let u : Fin (k + 2) → Fin d → ℤ :=
    fun i ↦ if h : i.1 ≤ k then (p.getVert i.1).1 else y
  have hu0 : u 0 = x := by simp [u]
  have hulast : u (Fin.last (k + 1)) = y := by simp [u]
  have hu_notA : ∀ i : Fin (k + 1), u i.castSucc ∉ (A : Set (Fin d → ℤ)) := fun i ↦ by
    have hi : i.1 ≤ k := Nat.le_of_lt_succ i.isLt
    simp only [u, Fin.val_castSucc, hi, ↓reduceDIte]
    exact Combinatorics.Grid.infiniteComplComponent_subset_compl _ (p.getVert i.1).2
  have hu_adj : ∀ i : Fin (k + 1),
      (SimpleGraph.latticeGraph d).Adj (u i.castSucc) (u i.succ) := fun i ↦ by
    rw [SimpleGraph.latticeGraph_eq_intLatticeGraph]
    by_cases hi : i.1 < k
    · have hi1 : i.1 ≤ k := hi.le
      have hi2 : i.1 + 1 ≤ k := hi
      simp only [u, Fin.val_castSucc, Fin.val_succ, hi1, hi2, ↓reduceDIte]
      exact p.adj_getVert_succ hi
    · have hik : i.1 = k := by omega
      have hi1 : i.1 ≤ k := by omega
      have hi2 : ¬ (i.1 + 1 ≤ k) := by omega
      dsimp only [u]
      rw [Fin.val_castSucc, Fin.val_succ, dite_eq_left hi1, dite_eq_right hi2, hik]
      simpa [k] using hadj_zy
  have hsub : ((fun (ω : ℕ → Fin d → ℤ) (i : Fin (k + 2)) ↦ ω i.1) ⁻¹'
        ({u} : Set (Fin (k + 2) → Fin d → ℤ))) ⊆
      {ω : ℕ → Fin d → ℤ | hittingAfter (fun j w ↦ w j) (A : Set (Fin d → ℤ)) 0 ω ≠ ⊤ ∧
        stoppedValue (fun j w ↦ w j)
          (hittingAfter (fun j w ↦ w j) (A : Set (Fin d → ℤ)) 0) ω = y} := fun ω hω ↦ by
    have hω_eq : ∀ i : Fin (k + 2), ω i.1 = u i := congrFun hω
    have hτ : hittingAfter (fun j w ↦ w j) (A : Set (Fin d → ℤ)) 0 ω =
        ((k + 1 : ℕ) : WithTop ℕ) := by
      refine Kernel.hittingAfter_zero_eq_coe_iff.mpr ⟨fun i hi ↦ ?_, ?_⟩
      · have h1 := hω_eq ⟨i, by omega⟩
        change ω i = u ⟨i, by omega⟩ at h1
        rw [h1]; exact hu_notA ⟨i, hi⟩
      · have h1 := hω_eq (Fin.last (k + 1))
        rw [hulast] at h1
        exact h1.symm ▸ hyA
    refine ⟨by simp [hτ], ?_⟩
    simp only [stoppedValue, hτ]
    have h1 := hω_eq (Fin.last (k + 1))
    rw [hulast] at h1
    exact h1
  rw [latticeHitAtProb_def, measureReal_def]
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  refine (lt_of_lt_of_le ?_ (measure_mono hsub)).ne'
  rw [← Measure.map_apply (by fun_prop) (measurableSet_singleton u),
    markovChainLaw_map_prefix_apply_singleton, Measure.dirac_apply_of_mem hu0.symm, one_mul,
    pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  rw [latticeWalk_apply_singleton_eq_ite, ite_eq_left (hu_adj i)]
  exact (ENNReal.inv_pos.mpr
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top d))).ne'

private lemma latticeHarmonicMeasure_two_pos_of_mem_innerBoundary {A : Finset (Fin 2 → ℤ)}
    (hA : A.Nonempty) {y : Fin 2 → ℤ}
    (hy : y ∈ Combinatorics.Grid.innerVertexBoundary (A : Set (Fin 2 → ℤ))
      (Combinatorics.Grid.infiniteComplComponent (A : Set (Fin 2 → ℤ)))) :
    0 < latticeHarmonicMeasure 2 A y := by
  classical
  let R : ℕ := A.sup Combinatorics.Grid.intLInfNorm
  have hA_ball : (A : Set (Fin 2 → ℤ)) ⊆
      (Combinatorics.Grid.intLInfBall (0 : Fin 2 → ℤ) R : Set (Fin 2 → ℤ)) := fun w hw ↦ by
    rw [Finset.mem_coe, Combinatorics.Grid.mem_intLInfBall,
      Combinatorics.Grid.intLInfDist_zero_left]
    exact Finset.le_sup (Finset.mem_coe.mp hw)
  let S : Finset (Fin 2 → ℤ) := Combinatorics.Grid.intLInfSphere (0 : Fin 2 → ℤ) (R + 1)
  have hS_ne : S.Nonempty := ⟨Combinatorics.Grid.intAxisPoint 2 0 ((R + 1 : ℕ) : ℤ), by
    simpa [S, zero_add] using
      Combinatorics.Grid.add_intAxisPoint_mem_intLInfSphere (0 : Fin 2 → ℤ) 0 (R + 1)⟩
  have hS_inf : ∀ u ∈ S, u ∈ Combinatorics.Grid.infiniteComplComponent (A : Set (Fin 2 → ℤ)) :=
    fun u hu ↦ Combinatorics.Grid.compl_intLInfBall_subset_infiniteComplComponent le_rfl hA_ball
      (by
        rw [Set.mem_compl_iff, Finset.mem_coe, Combinatorics.Grid.mem_intLInfBall]
        have := Combinatorics.Grid.mem_intLInfSphere.mp hu; omega)
  let pmin : ℝ := S.inf' hS_ne (fun u ↦ latticeHitAtProb 2 (A : Set (Fin 2 → ℤ)) u y)
  have hpmin_pos : 0 < pmin :=
    (Finset.lt_inf'_iff hS_ne).mpr fun u hu ↦
      latticeHitAtProb_pos_of_mem_infiniteComplComponent le_rfl (hS_inf u hu) hy
  have hpmin_le : ∀ u ∈ S, pmin ≤ latticeHitAtProb 2 (A : Set (Fin 2 → ℤ)) u y :=
    fun u hu ↦ Finset.inf'_le _ hu
  have hlb : ∀ x : Fin 2 → ℤ, R + 1 < Combinatorics.Grid.intLInfNorm x →
      pmin ≤ latticeHitAtProb 2 (A : Set (Fin 2 → ℤ)) x y := fun x hxR ↦ by
    let E (u : Fin 2 → ℤ) (m : ℕ) : Set (ℕ → Fin 2 → ℤ) :=
      (fun ω (i : Fin (m + 1)) ↦ ω i.1) ⁻¹'
        {v | (∀ i : Fin m, v i.castSucc ∉ (S : Set (Fin 2 → ℤ))) ∧ v (Fin.last m) = u}
    let D : Set (ℕ → Fin 2 → ℤ) :=
      {η | hittingAfter (fun k w ↦ w k) (A : Set (Fin 2 → ℤ)) 0 η ≠ ⊤ ∧
        stoppedValue (fun k w ↦ w k)
          (hittingAfter (fun k w ↦ w k) (A : Set (Fin 2 → ℤ)) 0) η = y}
    have hEm (u : Fin 2 → ℤ) (m : ℕ) : MeasurableSet (E u m) :=
      (Set.to_countable _).measurableSet.preimage (by fun_prop)
    have hDm : MeasurableSet D := measurableSet_hitAt_lattice (A : Set (Fin 2 → ℤ)) y
    let cell (p : ↥(S : Set (Fin 2 → ℤ)) × ℕ) : Set (ℕ → Fin 2 → ℤ) :=
      E p.1.1 p.2 ∩ ((shift (Fin 2 → ℤ))^[p.2] ⁻¹' D)
    have hcell_m (p : ↥(S : Set (Fin 2 → ℤ)) × ℕ) : MeasurableSet (cell p) :=
      (hEm _ _).inter (hDm.preimage (measurable_shift_iterate _))
    have hdisj_cells : Pairwise (Function.onFun Disjoint cell) := by
      rintro ⟨u₁, m₁⟩ ⟨u₂, m₂⟩ hne
      rw [Function.onFun, Set.disjoint_left]; rintro ω ⟨h1, _⟩ ⟨h2, _⟩
      simp only [E, mem_preimage, mem_ofPred_eq, Fin.val_last] at h1 h2
      rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
      · exact h2.1 ⟨m₁, hlt⟩ (h1.2.symm ▸ Finset.mem_coe.mpr u₁.2)
      · subst heq; exact hne (Prod.ext (Subtype.ext (h1.2.symm.trans h2.2)) rfl)
      · exact h1.1 ⟨m₂, hgt⟩ (h2.2.symm ▸ Finset.mem_coe.mpr u₂.2)
    have hae_sub : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (latticeWalk 2),
        ω ∈ ⋃ p : ↥(S : Set (Fin 2 → ℤ)) × ℕ, cell p → ω ∈ D := by
      filter_upwards [markovChainLaw_dirac_ae_apply_zero (latticeWalk 2) x,
        latticeWalk_ae_all_adj 2 x] with ω h0 hadj hmem
      obtain ⟨⟨u, m⟩, hE, hD⟩ := mem_iUnion.mp hmem
      simp only [E, mem_preimage, mem_ofPred_eq, Fin.val_last] at hE
      have hgt : ∀ j ≤ m, R + 1 ≤ Combinatorics.Grid.intLInfNorm (ω j) := by
        intro j hj
        induction j with
        | zero => rw [h0]; omega
        | succ j ih =>
          have hprev := ih (Nat.le_of_succ_le hj)
          have hnotS : ω j ∉ S := hE.1 ⟨j, hj⟩
          have hne_eq : Combinatorics.Grid.intLInfNorm (ω j) ≠ R + 1 := fun heq ↦
            hnotS (by rwa [Combinatorics.Grid.mem_intLInfSphere,
              Combinatorics.Grid.intLInfDist_zero_left])
          have hstep : Combinatorics.Grid.intLInfDist (ω j) (ω (j + 1)) = 1 :=
            Combinatorics.Grid.intStarGraph_adj_iff.mp
              (Combinatorics.Grid.intLatticeGraph_le_intStarGraph 2 (hadj j))
          have htri := Combinatorics.Grid.intLInfDist_triangle (0 : Fin 2 → ℤ) (ω (j + 1)) (ω j)
          rw [Combinatorics.Grid.intLInfDist_zero_left, Combinatorics.Grid.intLInfDist_zero_left,
            Combinatorics.Grid.intLInfDist_comm (ω (j + 1)) (ω j), hstep] at htri
          omega
      have hnotA_before : ∀ j < m, ω j ∉ (A : Set (Fin 2 → ℤ)) := fun j hj hA_mem ↦ by
        have h1 := hgt j hj.le
        have h2 := Combinatorics.Grid.mem_intLInfBall.mp (hA_ball hA_mem)
        rw [Combinatorics.Grid.intLInfDist_zero_left] at h2; omega
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hD.1
      have hshift_spec := Kernel.hittingAfter_zero_eq_coe_iff.mp hr.symm
      have hry : ω (r + m) = y := by
        have h1 : stoppedValue (fun k w ↦ w k)
            (hittingAfter (fun k w ↦ w k) (A : Set (Fin 2 → ℤ)) 0) ((shift (Fin 2 → ℤ))^[m] ω) =
            ((shift (Fin 2 → ℤ))^[m] ω) r := by simp only [stoppedValue, ← hr]; rfl
        have h2 := h1.symm.trans hD.2
        simpa [shift_iterate_apply] using h2
      have hτ : hittingAfter (fun k w ↦ w k) (A : Set (Fin 2 → ℤ)) 0 ω =
          ((r + m : ℕ) : WithTop ℕ) := by
        refine Kernel.hittingAfter_zero_eq_coe_iff.mpr ⟨fun i hi ↦ ?_, ?_⟩
        · by_cases him : i < m
          · exact hnotA_before i him
          · have := hshift_spec.1 (i - m) (by omega)
            simp only [shift_iterate_apply] at this
            rwa [Nat.sub_add_cancel (by omega)] at this
        · have := hshift_spec.2
          simpa [shift_iterate_apply] using this
      refine ⟨by simp [hτ], ?_⟩
      simp only [stoppedValue, hτ]; exact hry
    have hD_ge : markovChainLaw (Measure.dirac x) (latticeWalk 2)
          (⋃ p : ↥(S : Set (Fin 2 → ℤ)) × ℕ, cell p) ≤
        markovChainLaw (Measure.dirac x) (latticeWalk 2) D :=
      measure_mono_ae hae_sub
    have hsum_cells : markovChainLaw (Measure.dirac x) (latticeWalk 2)
          (⋃ p : ↥(S : Set (Fin 2 → ℤ)) × ℕ, cell p) =
        ∑ u ∈ S, markovChainLaw (Measure.dirac x) (latticeWalk 2)
          {ω | hittingAfter (fun k w ↦ w k) (S : Set (Fin 2 → ℤ)) 0 ω ≠ ⊤ ∧
            stoppedValue (fun k w ↦ w k)
              (hittingAfter (fun k w ↦ w k) (S : Set (Fin 2 → ℤ)) 0) ω = u} *
          markovChainLaw (Measure.dirac u) (latticeWalk 2) D := by
      rw [measure_iUnion hdisj_cells hcell_m, tsum_prod']
      have hsub_sum : (∑' u : ↥(S : Set (Fin 2 → ℤ)), ∑' m : ℕ,
            markovChainLaw (Measure.dirac x) (latticeWalk 2) (cell (u, m))) =
          ∑ u ∈ S, ∑' m : ℕ,
            markovChainLaw (Measure.dirac x) (latticeWalk 2) (E u m ∩ ((shift _)^[m] ⁻¹' D)) := by
        rw [tsum_fintype]
        exact Finset.sum_coe_sort S fun u ↦ ∑' m : ℕ,
          markovChainLaw (Measure.dirac x) (latticeWalk 2) (E u m ∩ ((shift _)^[m] ⁻¹' D))
      rw [hsub_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hfac (m : ℕ) :
          markovChainLaw (Measure.dirac x) (latticeWalk 2) (E u m ∩ ((shift _)^[m] ⁻¹' D)) =
            markovChainLaw (Measure.dirac x) (latticeWalk 2) (E u m) *
              markovChainLaw (Measure.dirac u) (latticeWalk 2) D :=
        Kernel.markovChainLaw_inter_shift_iterate_of_prefix (latticeWalk 2) x u m
          (S := {v | (∀ i : Fin m, v i.castSucc ∉ (S : Set (Fin 2 → ℤ))) ∧ v (Fin.last m) = u})
          (fun _ hv ↦ hv.2) hDm
      simp_rw [hfac]
      rw [ENNReal.tsum_mul_right]
      congr 1
      have hE_union : {ω : ℕ → Fin 2 → ℤ |
          hittingAfter (fun k w ↦ w k) (S : Set (Fin 2 → ℤ)) 0 ω ≠ ⊤ ∧
          stoppedValue (fun k w ↦ w k)
            (hittingAfter (fun k w ↦ w k) (S : Set (Fin 2 → ℤ)) 0) ω = u} =
          ⋃ m : ℕ, E u m := by
        ext ω; simp only [E, mem_ofPred_eq, mem_iUnion, mem_preimage, Fin.val_last]
        refine ⟨fun ⟨hne, hval⟩ ↦ ?_, fun ⟨m, hnot, hmu⟩ ↦ ?_⟩
        · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
          refine ⟨m, fun i ↦ (Kernel.hittingAfter_zero_eq_coe_iff.mp hm.symm).1 i.1 i.2, ?_⟩
          have h1 : stoppedValue (fun k w ↦ w k)
              (hittingAfter (fun k w ↦ w k) (S : Set (Fin 2 → ℤ)) 0) ω = ω m := by
            simp only [stoppedValue, ← hm]; rfl
          exact h1.symm.trans hval
        · have hτ : hittingAfter (fun k w ↦ w k) (S : Set (Fin 2 → ℤ)) 0 ω =
              (m : WithTop ℕ) :=
            Kernel.hittingAfter_zero_eq_coe_iff.mpr
              ⟨fun i hi ↦ hnot ⟨i, hi⟩, hmu.symm ▸ Finset.mem_coe.mpr hu⟩
          refine ⟨by simp [hτ], ?_⟩
          simp only [stoppedValue, hτ]; exact hmu
      have hE_disj : Pairwise (Function.onFun Disjoint (E u)) := fun m₁ m₂ hne ↦ by
        rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
        simp only [E, mem_preimage, mem_ofPred_eq, Fin.val_last] at h1 h2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact h2.1 ⟨m₁, hlt⟩ (h1.2.symm ▸ Finset.mem_coe.mpr hu)
        · exact h1.1 ⟨m₂, hgt⟩ (h2.2.symm ▸ Finset.mem_coe.mpr hu)
      rw [hE_union, measure_iUnion hE_disj (hEm u)]
    have hreal_ge : ∑ u ∈ S, latticeHitAtProb 2 (S : Set (Fin 2 → ℤ)) x u *
          latticeHitAtProb 2 (A : Set (Fin 2 → ℤ)) u y ≤
        latticeHitAtProb 2 (A : Set (Fin 2 → ℤ)) x y := by
      have htoReal := ENNReal.toReal_mono (measure_ne_top _ _) (hsum_cells ▸ hD_ge)
      rw [ENNReal.toReal_sum fun u _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _)
        (measure_ne_top _ _)] at htoReal
      rw [latticeHitAtProb_def, measureReal_def]
      refine le_trans (le_of_eq ?_) htoReal
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [ENNReal.toReal_mul, latticeHitAtProb_def, latticeHitAtProb_def,
        measureReal_def, measureReal_def]
    have hsumS : ∑ u ∈ S, latticeHitAtProb 2 (S : Set (Fin 2 → ℤ)) x u = 1 := by
      rw [sum_latticeHitAtProb_eq_latticeHitProb,
        latticeHitProb_eq_one_of_le_two le_rfl (Finset.coe_nonempty.mpr hS_ne)]
    calc pmin = ∑ u ∈ S, latticeHitAtProb 2 (S : Set (Fin 2 → ℤ)) x u * pmin := by
          rw [← Finset.sum_mul, hsumS, one_mul]
      _ ≤ ∑ u ∈ S, latticeHitAtProb 2 (S : Set (Fin 2 → ℤ)) x u *
            latticeHitAtProb 2 (A : Set (Fin 2 → ℤ)) u y :=
          Finset.sum_le_sum fun u hu ↦
            mul_le_mul_of_nonneg_left (hpmin_le u hu) (latticeHitAtProb_nonneg 2 _ x u)
      _ ≤ latticeHitAtProb 2 (A : Set (Fin 2 → ℤ)) x y := hreal_ge
  have : NeBot (Filter.cofinite : Filter (Fin 2 → ℤ)) := Filter.cofinite_neBot
  have hev : ∀ᶠ x : Fin 2 → ℤ in Filter.cofinite,
      pmin ≤ latticeHitAtProb 2 (A : Set (Fin 2 → ℤ)) x y := by
    have hball : ∀ᶠ x : Fin 2 → ℤ in Filter.cofinite,
        x ∉ (Combinatorics.Grid.intLInfBall (0 : Fin 2 → ℤ) (R + 1) : Set (Fin 2 → ℤ)) := by
      rw [Filter.eventually_cofinite]
      exact (Combinatorics.Grid.intLInfBall (0 : Fin 2 → ℤ) (R + 1)).finite_toSet.subset
        fun x hx ↦ by simpa using hx
    refine hball.mono fun x hx ↦ hlb x ?_
    rw [Finset.mem_coe, Combinatorics.Grid.mem_intLInfBall,
      Combinatorics.Grid.intLInfDist_zero_left] at hx
    omega
  exact lt_of_lt_of_le hpmin_pos (ge_of_tendsto (tendsto_latticeHitAtProb_two_cofinite hA y) hev)

/-- **Exact support characterization of discrete harmonic measure from infinity (`2 ≤ d`)**:
for any nonempty finite `A ⊆ ℤᵈ` (`2 ≤ d`) and any `y : Fin d → ℤ`,
`0 < latticeHarmonicMeasure d A y` iff `y` lies on
`Combinatorics.Grid.innerVertexBoundary A (Combinatorics.Grid.infiniteComplComponent A)`. -/
theorem latticeHarmonicMeasure_pos_iff {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {A : Finset (Fin d → ℤ)} (hA : A.Nonempty) (y : Fin d → ℤ) :
    0 < latticeHarmonicMeasure d A y ↔
      y ∈ Combinatorics.Grid.innerVertexBoundary (A : Set (Fin d → ℤ))
        (Combinatorics.Grid.infiniteComplComponent (A : Set (Fin d → ℤ))) := by
  constructor
  · intro hpos
    by_contra hnot
    have : NeBot (Filter.cofinite : Filter (Fin d → ℤ)) := Filter.cofinite_neBot
    have hev : ∀ᶠ x : Fin d → ℤ in Filter.cofinite,
        latticeHitAtProb d (A : Set (Fin d → ℤ)) x y /
          latticeHitProb d (A : Set (Fin d → ℤ)) x = 0 := by
      have hinf : ∀ᶠ x : Fin d → ℤ in Filter.cofinite,
          x ∈ Combinatorics.Grid.infiniteComplComponent (A : Set (Fin d → ℤ)) := by
        rw [Filter.eventually_cofinite]
        exact (Combinatorics.Grid.finite_compl_infiniteComplComponent hd A.finite_toSet).subset
          fun _ h ↦ h
      refine hinf.mono fun x hx ↦ ?_
      rw [latticeHitAtProb_eq_zero_of_notMem_innerBoundary hx hnot, zero_div]
    have h0 : latticeHarmonicMeasure d A y = 0 :=
      tendsto_nhds_unique (tendsto_latticeHitAtProb_div_latticeHitProb_cofinite hd hA y)
        (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    exact hpos.ne' h0
  · intro hy
    by_cases hd2 : d = 2
    · subst hd2; exact latticeHarmonicMeasure_two_pos_of_mem_innerBoundary hA hy
    · have hd3 : 3 ≤ d := by omega
      have hyA : y ∈ A :=
        Finset.mem_coe.mp (Combinatorics.Grid.innerVertexBoundary_subset_left _ _ hy)
      rw [latticeHarmonicMeasure_eq_escapeProb_div_capacity hd3 hA hyA]
      exact div_pos ((latticeEscapeProb_pos_iff hd3 A.finite_toSet (Finset.mem_coe.mpr hyA)).mpr hy)
        (latticeCapacity_pos_of_nonempty hd3 hA)

/-- **Zero-measure erasure invariance (`2 ≤ d`)**: erasing a point `z ∈ A` with
`latticeHarmonicMeasure d A z = 0` leaves `latticeHarmonicMeasure` unchanged at every
`y ∈ A.erase z`. -/
theorem latticeHarmonicMeasure_erase_of_eq_zero {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {A : Finset (Fin d → ℤ)} {z : Fin d → ℤ} (hz : z ∈ A)
    (hzero : latticeHarmonicMeasure d A z = 0) {y : Fin d → ℤ} (hy : y ∈ A.erase z) :
    latticeHarmonicMeasure d (A.erase z) y = latticeHarmonicMeasure d A y := by
  have hA'ne : (A.erase z).Nonempty := ⟨y, hy⟩
  have hAne : A.Nonempty := ⟨z, hz⟩
  have hle : ∀ w ∈ A.erase z,
      latticeHarmonicMeasure d A w ≤ latticeHarmonicMeasure d (A.erase z) w :=
    fun w hw ↦ latticeHarmonicMeasure_anti hd (Finset.erase_subset z A) hA'ne hw
  have hsum_eq : ∑ w ∈ A.erase z, latticeHarmonicMeasure d A w =
      ∑ w ∈ A.erase z, latticeHarmonicMeasure d (A.erase z) w := by
    have h1 := sum_latticeHarmonicMeasure_eq_one hd hAne
    rw [← Finset.add_sum_erase _ _ hz, hzero, zero_add] at h1
    rw [h1, sum_latticeHarmonicMeasure_eq_one hd hA'ne]
  have hdiff_sum : ∑ w ∈ A.erase z,
      (latticeHarmonicMeasure d (A.erase z) w - latticeHarmonicMeasure d A w) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
  have hdiff_zero := (Finset.sum_eq_zero_iff_of_nonneg fun w hw ↦
    sub_nonneg.mpr (hle w hw)).mp hdiff_sum y hy
  linarith

/-! ### Concrete `[Nontrivial]` Witnesses -/

private lemma latticeHarmonicMeasure_pair_eq_half (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    latticeHarmonicMeasure d ({0, Pi.single 0 1} : Finset (Fin d → ℤ)) 0 = 1 / 2 := by
  classical
  let e : Fin d → ℤ := Pi.single 0 1
  let A : Finset (Fin d → ℤ) := {0, e}
  have h0e : (0 : Fin d → ℤ) ≠ e := fun h ↦ by
    have := congrFun h 0; simp [e] at this
  have hAne : A.Nonempty := ⟨0, by simp [A]⟩
  have hinv : (A.image Neg.neg).image (· + e) = A := by
    ext z; simp only [A, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, ⟨w, rfl | rfl, rfl⟩, rfl⟩
      · exact Or.inr (by simp)
      · exact Or.inl (by simp)
    · rintro (rfl | rfl)
      · exact ⟨-e, ⟨e, Or.inr rfl, rfl⟩, by simp⟩
      · exact ⟨0, ⟨0, Or.inl rfl, rfl⟩, by simp⟩
  have heq : latticeHarmonicMeasure d A e = latticeHarmonicMeasure d A 0 := by
    have h1 := latticeHarmonicMeasure_image_add hd (hAne.image Neg.neg) (-0) e
    have h2 := latticeHarmonicMeasure_image_neg hd hAne 0
    rw [hinv, neg_zero, zero_add] at h1
    rw [neg_zero] at h2
    exact h1.trans h2
  have hsum := sum_latticeHarmonicMeasure_eq_one hd hAne
  rw [show A = {0, e} from rfl, Finset.sum_pair h0e] at hsum
  linarith

/-- **Concrete planar witness (`d = 2`)**: on `ℤ²` with `A = {0, Pi.single 0 1}`,
`latticeHarmonicMeasure 2 A 0 = 1 / 2`. -/
theorem latticeHarmonicMeasure_two_pair :
    latticeHarmonicMeasure 2 ({0, Pi.single 0 1} : Finset (Fin 2 → ℤ)) 0 = 1 / 2 :=
  latticeHarmonicMeasure_pair_eq_half 2 le_rfl

/-- **Concrete spatial witness (`d = 3`)**: on `ℤ³` with `A = {0, Pi.single 0 1}`,
`latticeHarmonicMeasure 3 A 0 = 1 / 2`. -/
theorem latticeHarmonicMeasure_three_pair :
    latticeHarmonicMeasure 3 ({0, Pi.single 0 1} : Finset (Fin 3 → ℤ)) 0 = 1 / 2 :=
  latticeHarmonicMeasure_pair_eq_half 3 (by decide)

/-- **Concrete planar interior-point witness (`d = 2`)**: on `ℤ²` with
`A = {0, e₀, -e₀, e₁, -e₁}`, the origin is shielded from infinity and has
`latticeHarmonicMeasure 2 A 0 = 0`. -/
theorem latticeHarmonicMeasure_two_interior_zero :
    latticeHarmonicMeasure 2
      ({0, Pi.single 0 1, -Pi.single 0 1, Pi.single 1 1, -Pi.single 1 1} :
        Finset (Fin 2 → ℤ)) 0 = 0 := by
  let A : Finset (Fin 2 → ℤ) :=
    {0, Pi.single 0 1, -Pi.single 0 1, Pi.single 1 1, -Pi.single 1 1}
  have hAne : A.Nonempty := ⟨0, by simp [A]⟩
  have hnot_bdry : (0 : Fin 2 → ℤ) ∉ Combinatorics.Grid.innerVertexBoundary (A : Set (Fin 2 → ℤ))
      (Combinatorics.Grid.infiniteComplComponent (A : Set (Fin 2 → ℤ))) := by
    intro hbdry
    obtain ⟨_, v, hv_inf, hadj⟩ := Combinatorics.Grid.mem_innerVertexBoundary_iff.mp hbdry
    have hadj' : (SimpleGraph.latticeGraph 2).Adj 0 v := by
      rw [SimpleGraph.latticeGraph_eq_intLatticeGraph]; exact hadj.symm
    obtain ⟨⟨i, b⟩, hv0⟩ := (SimpleGraph.latticeGraph_adj 2 0 v).mp hadj'
    have hv_mem : v ∈ (A : Set (Fin 2 → ℤ)) := by
      have hv_eq : v = latticeSignedBasis 2 (i, b) := by simpa using hv0
      rw [hv_eq]; fin_cases i <;> cases b <;> simp [A]
    exact Combinatorics.Grid.infiniteComplComponent_subset_compl _ hv_inf hv_mem
  have hnn := latticeHarmonicMeasure_nonneg le_rfl hAne 0
  have hnot_pos : ¬ 0 < latticeHarmonicMeasure 2 A 0 :=
    mt (latticeHarmonicMeasure_pos_iff le_rfl hAne 0).mp hnot_bdry
  linarith

end SupportAndWitnesses

end ProbabilityTheory
