module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.CodingFactor
public import PaperLib.Dynamics.HyperbolicMarkovCoding.SmaleSpace
public import PaperLib.Dynamics.LinearDynamics.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.GDelta.Basic

import PaperLib.Dynamics.HyperbolicMarkovCoding.MarkovSubdivisionDiscrete
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Bowen's Discrete Markov Partition Existence, Connectivity, and Smale-Space Coding

This module proves Bowen's existence theorem for arbitrarily fine finite Markov partitions on
compact topological Anosov spaces (`Dynamics.exists_isMarkovPartition_of_isTopologicalAnosov`),
establishes irreducibility and primitivity of the induced Markov transition matrix under
topological transitivity and mixing, and assembles finite-to-one, uniformly bounded-to-one,
almost-one-to-one symbolic coding factors for transitive and mixing compact Smale spaces.

## Main declarations

- `Dynamics.exists_isMarkovPartition_of_isSmaleBracketScale`,
  `Dynamics.exists_isMarkovPartition_of_isTopologicalAnosov`: Bowen's discrete Markov partition
  existence theorem via shadowing proto-covers and signature-cell subdivision.
- `Dynamics.isIrreducible_markovTransitionRel_of_isTopologicallyTransitive`,
  `Dynamics.isPrimitive_markovTransitionRel_of_isTopologicallyMixing`: transition-matrix
  irreducibility and primitivity from topological transitivity and mixing.
- `Dynamics.IsSmaleSpace.exists_markovCoding_of_isTopologicallyTransitive`,
  `Dynamics.IsSmaleSpace.exists_markovCoding_of_isTopologicallyMixing`: irreducible and primitive
  Bowen–Sinai symbolic coding factors for compact Smale spaces with uniform fiber bounds and
  dense `G_δ` uniqueness cores.
- `Dynamics.exists_markovCoding_goldenMeanRel`: active nontrivial witness on the golden-mean
  Smale space.
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric Set Topology

/-! ### 1. Shadowing proto-cover and Bowen's discrete Markov partition existence -/

section BowenExistence

variable {M : Type*} [MetricSpace M] [CompactSpace M]

private lemma exists_finite_net {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (m : ℕ) (P : Fin m → M), ∀ x : M, ∃ i : Fin m, dist x (P i) < ρ := by
  classical
  obtain ⟨F, hF⟩ := (isCompact_univ (X := M)).elim_finite_subcover (fun y : M ↦ Metric.ball y ρ)
    (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self hρ⟩)
  let e : Fin (Fintype.card ↥F) ≃ ↥F := (Fintype.equivFin ↥F).symm
  refine ⟨Fintype.card ↥F, fun i ↦ (e i).1, fun x ↦ ?_⟩
  obtain ⟨y, hyF, hxy⟩ := mem_iUnion₂.mp (hF (mem_univ x))
  refine ⟨e.symm ⟨y, hyF⟩, ?_⟩
  simpa only [Equiv.apply_symm_apply] using Metric.mem_ball.mp hxy

private lemma exists_proto_cover_of_isTopologicalAnosov {c ε δ η : ℝ} {f : M ≃ₜ M}
    (hf : IsTwoSidedExpansiveWith c f) (hshad : HasTwoSidedShadowing f)
    (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c) (hη : 0 < η) :
    ∃ (m : ℕ) (T : Fin m → Set M),
      (∀ i, IsClosed (T i)) ∧ (⋃ i, T i) = Set.univ ∧
      (∀ i, IsMarkovRectangle f ε (T i)) ∧
      (∀ i, ∀ ⦃x y : M⦄, x ∈ T i → y ∈ T i → dist x y < min η (min δ (ε / 3))) ∧
      (∀ i, ∀ ⦃x y : M⦄, x ∈ T i → y ∈ T i →
        dist (f x) (f y) ≤ ε ∧ dist (f.symm x) (f.symm y) ≤ ε) ∧
      (∀ i, ∀ x ∈ T i, ∃ j, f x ∈ T j ∧
        ⇑f '' rectStableSlice f ε x (T i) ⊆ rectStableSlice f ε (f x) (T j) ∧
        ⇑f.symm '' rectUnstableSlice f ε (f x) (T j) ⊆ rectUnstableSlice f ε x (T i)) ∧
      (∀ j, ∀ y ∈ T j, ∃ i, f.symm y ∈ T i ∧
        ⇑f.symm '' rectUnstableSlice f ε y (T j) ⊆ rectUnstableSlice f ε (f.symm y) (T i) ∧
        ⇑f '' rectStableSlice f ε (f.symm y) (T i) ⊆ rectStableSlice f ε y (T j)) := by
  classical
  have hε : 0 < ε := hscale.eps_pos
  have hδ : 0 < δ := hscale.delta_pos
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.symm.continuous) ε hε
  let rf : ℝ := min r₁ r₂
  have hrf_pos : 0 < rf := lt_min hr₁_pos hr₂_pos
  let β : ℝ := min (min (η / 3) (min (δ / 3) (ε / 7))) (rf / 3)
  have hβ_pos : 0 < β :=
    lt_min (lt_min (by positivity) (lt_min (by positivity) (by positivity))) (by positivity)
  have h2β_lt_η : 2 * β < η := by
    linarith [min_le_left (min (η / 3) (min (δ / 3) (ε / 7))) (rf / 3),
      min_le_left (η / 3) (min (δ / 3) (ε / 7))]
  have h2β_lt_δ : 2 * β < δ := by
    linarith [min_le_left (min (η / 3) (min (δ / 3) (ε / 7))) (rf / 3),
      min_le_right (η / 3) (min (δ / 3) (ε / 7)), min_le_left (δ / 3) (ε / 7)]
  have h2β_lt_ε3 : 2 * β < ε / 3 := by
    linarith [min_le_left (min (η / 3) (min (δ / 3) (ε / 7))) (rf / 3),
      min_le_right (η / 3) (min (δ / 3) (ε / 7)), min_le_right (δ / 3) (ε / 7)]
  have h2β_lt_rf : 2 * β < rf := by
    linarith [min_le_right (min (η / 3) (min (δ / 3) (ε / 7))) (rf / 3)]
  have h2β_le_ε : 2 * β ≤ ε := by linarith
  have h2β_le_c : 2 * β ≤ c := by linarith
  obtain ⟨α, hα_pos, hα_shad⟩ := hshad β hβ_pos
  obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (α / 2) (half_pos hα_pos)
  let ρ : ℝ := min (min (α / 2) β) ρ₀
  have hρ_pos : 0 < ρ := lt_min (lt_min (half_pos hα_pos) hβ_pos) hρ₀_pos
  obtain ⟨m, P, hP⟩ := exists_finite_net (M := M) hρ_pos
  let A : Fin m → Fin m → Prop := fun i j ↦ dist (f (P i)) (P j) < α
  have hshad_ex : ∀ ω : TwoSidedMarkovSpace A, ∃ z : M, ∀ k : ℤ, dist ((f ^ k) z) (P (ω.1 k)) < β :=
    fun ω ↦ by
      obtain ⟨z, -, hz⟩ := hα_shad (fun k ↦ P (ω.1 k)) ⟨hα_pos, fun k ↦ ω.2 k⟩
      exact ⟨z, hz⟩
  choose θ hθ_shad using hshad_ex
  have hθ_uniq : ∀ (ω : TwoSidedMarkovSpace A) {z : M},
      (∀ k : ℤ, dist ((f ^ k) z) (P (ω.1 k)) < β) → z = θ ω := fun ω z hz ↦
    hf.2 fun k ↦ by
      have htri := dist_triangle ((f ^ k) z) (P (ω.1 k)) ((f ^ k) (θ ω))
      have h1 := hz k
      have h2 := dist_comm ((f ^ k) (θ ω)) (P (ω.1 k)) ▸ hθ_shad ω k
      linarith
  have hθ_equiv : ∀ ω : TwoSidedMarkovSpace A, θ (twoSidedMarkovShift A ω) = f (θ ω) := fun ω ↦ by
    symm; refine hθ_uniq (twoSidedMarkovShift A ω) fun k ↦ ?_
    rw [twoSidedMarkovShift_coe_apply,
      show (f ^ k) (f (θ ω)) = (f ^ (k + 1)) (θ ω) by rw [homeomorph_zpow_add_apply, zpow_one]]
    exact hθ_shad ω (k + 1)
  have hθ_symm : ∀ ω : TwoSidedMarkovSpace A,
      θ ((twoSidedMarkovShift A).symm ω) = f.symm (θ ω) := fun ω ↦
    f.injective (by rw [f.apply_symm_apply, ← hθ_equiv, (twoSidedMarkovShift A).apply_symm_apply])
  have hθ_surj : Function.Surjective θ := fun x ↦ by
    choose seq hseq using fun k : ℤ ↦ hP ((f ^ k) x)
    have hadm : IsTwoSidedMarkovAdmissible A seq := fun k ↦ by
      change dist (f (P (seq k))) (P (seq (k + 1))) < α
      have h1 : dist (f (P (seq k))) (f ((f ^ k) x)) < α / 2 :=
        hρ₀ (dist_comm ((f ^ k) x) (P (seq k)) ▸ (hseq k).trans_le (min_le_right _ _))
      have h2 : dist ((f ^ (k + 1)) x) (P (seq (k + 1))) < α / 2 :=
        (hseq (k + 1)).trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hfx : f ((f ^ k) x) = (f ^ (k + 1)) x := by
        rw [add_comm k 1, homeomorph_zpow_add_apply, zpow_one]
      rw [← hfx] at h2
      linarith [dist_triangle (f (P (seq k))) (f ((f ^ k) x)) (P (seq (k + 1)))]
    refine ⟨⟨seq, hadm⟩, (hθ_uniq ⟨seq, hadm⟩ fun k ↦
      (hseq k).trans_le ((min_le_left _ _).trans (min_le_right _ _))).symm⟩
  have hθ_cont : Continuous θ := by
    rw [continuous_iff_continuousAt]; intro ω; rw [ContinuousAt, Metric.tendsto_nhds]; intro r hr
    obtain ⟨N, hN⟩ := hf.exists_dist_lt_of_forall_abs_le h2β_le_c hr
    let U : Set (TwoSidedMarkovSpace A) := markovWordCylinder A (-(N : ℤ))
      (fun j : Fin (2 * N + 1) ↦ ω.1 (-(N : ℤ) + (j.1 : ℤ)))
    exact Filter.eventually_of_mem ((isOpen_markovWordCylinder A _ _).mem_nhds
      (show ω ∈ U from fun _ ↦ rfl)) fun ω' hω' ↦ hN _ _ fun k hk ↦ by
      have habs := abs_le.mp hk
      let j : Fin (2 * N + 1) := ⟨(k + (N : ℤ)).toNat, by omega⟩
      have hcoord : ω'.1 k = ω.1 k := by
        simpa only [show -(N : ℤ) + (j.1 : ℤ) = k by dsimp [j]; omega] using hω' j
      have h1 := hθ_shad ω' k; rw [hcoord] at h1
      have h2 := hθ_shad ω k
      linarith [dist_triangle ((f ^ k) (θ ω')) (P (ω.1 k)) ((f ^ k) (θ ω)),
        dist_comm ((f ^ k) (θ ω)) (P (ω.1 k))]
  let splice : ∀ {ω ω' : TwoSidedMarkovSpace A}, ω.1 0 = ω'.1 0 → TwoSidedMarkovSpace A :=
    fun {ω ω'} h0 ↦ ⟨fun k ↦ if 0 ≤ k then ω.1 k else ω'.1 k, by
      rw [mem_twoSidedMarkovSet_iff, isTwoSidedMarkovAdmissible_iff]; intro k
      by_cases hk0 : 0 ≤ k
      · rw [ite_eq_left hk0, ite_eq_left (by omega : 0 ≤ k + 1)]; exact ω.2 k
      · by_cases hk1 : 0 ≤ k + 1
        · obtain rfl : k = -1 := by omega
          rw [ite_eq_right hk0, ite_eq_left hk1, show (-1 : ℤ) + 1 = 0 by omega, h0]
          exact ω'.2 (-1)
        · rw [ite_eq_right hk0, ite_eq_right hk1]; exact ω'.2 k⟩
  have hθ_splice : ∀ {ω ω' : TwoSidedMarkovSpace A} (h0 : ω.1 0 = ω'.1 0),
      θ (splice h0) = localBracket f ε (θ ω) (θ ω') := fun {ω ω'} h0 ↦ by
    have hdist0 : dist (θ ω) (θ ω') < δ := by
      have h1 := hθ_shad ω 0; have h2 := hθ_shad ω' 0
      simp only [zpow_zero, Homeomorph.one_apply] at h1 h2
      rw [← h0] at h2
      linarith [dist_triangle (θ ω) (P (ω.1 0)) (θ ω'), dist_comm (θ ω') (P (ω.1 0))]
    rw [hscale.eq_localBracket_iff hdist0]
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · have h1 := hθ_shad ω (n : ℤ); have h2 := hθ_shad (splice h0) (n : ℤ)
      have hsp : (splice h0).1 (n : ℤ) = ω.1 (n : ℤ) := by
        dsimp only [splice]; exact ite_eq_left (Nat.cast_nonneg n)
      rw [hsp] at h2
      linarith [dist_triangle ((f ^ (n : ℤ)) (θ ω)) (P (ω.1 (n : ℤ)))
        ((f ^ (n : ℤ)) (θ (splice h0))),
        dist_comm ((f ^ (n : ℤ)) (θ (splice h0))) (P (ω.1 (n : ℤ)))]
    · have h1 := hθ_shad ω' (-(n : ℤ)); have h2 := hθ_shad (splice h0) (-(n : ℤ))
      have hsp : (splice h0).1 (-(n : ℤ)) = ω'.1 (-(n : ℤ)) := by
        dsimp only [splice]
        cases n with
        | zero => simpa only [Nat.cast_zero, neg_zero] using (ite_eq_left le_rfl).trans h0
        | succ k => exact ite_eq_right (by omega : ¬ (0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ))
      rw [hsp] at h2
      linarith [dist_triangle ((f ^ (-(n : ℤ))) (θ ω')) (P (ω'.1 (-(n : ℤ))))
        ((f ^ (-(n : ℤ))) (θ (splice h0))),
        dist_comm ((f ^ (-(n : ℤ))) (θ (splice h0))) (P (ω'.1 (-(n : ℤ))))]
  let T : Fin m → Set M := fun i ↦ θ '' markovZeroCylinder A i
  have hT_diam2β : ∀ i, ∀ ⦃x y : M⦄, x ∈ T i → y ∈ T i → dist x y < 2 * β := by
    rintro i x y ⟨ω, hω, rfl⟩ ⟨ω', hω', rfl⟩
    have h1 := hθ_shad ω 0; have h2 := hθ_shad ω' 0
    simp only [zpow_zero, Homeomorph.one_apply, mem_markovZeroCylinder_iff.mp hω,
      mem_markovZeroCylinder_iff.mp hω'] at h1 h2
    linarith [dist_triangle (θ ω) (P i) (θ ω'), dist_comm (θ ω') (P i)]
  have hproto_pair : ∀ (ω : TwoSidedMarkovSpace A),
      ⇑f '' rectStableSlice f ε (θ ω) (T (ω.1 0)) ⊆
        rectStableSlice f ε (f (θ ω)) (T (ω.1 1)) ∧
      ⇑f.symm '' rectUnstableSlice f ε (f (θ ω)) (T (ω.1 1)) ⊆
        rectUnstableSlice f ε (θ ω) (T (ω.1 0)) := fun ω ↦ by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨y, ⟨hy_s, ⟨ω', hω', rfl⟩⟩, rfl⟩
      have h0 : ω.1 0 = ω'.1 0 := hω'.symm
      have hy_eq : θ ω' = θ (splice h0) := by
        rw [hθ_splice h0]
        exact (hscale.localBracket_eq_left_of_mem_localStableSet
          ((hT_diam2β (ω.1 0) ⟨ω', hω', rfl⟩ ⟨ω, rfl, rfl⟩).trans h2β_lt_δ) hy_s).symm
      refine ⟨fun n ↦ ?_, twoSidedMarkovShift A (splice h0), ?_, ?_⟩
      · have hstep : ∀ z : M, (f ^ (n : ℤ)) (f z) = (f ^ ((n + 1 : ℕ) : ℤ)) z := fun z ↦ by
          rw [Nat.cast_add, Nat.cast_one, homeomorph_zpow_add_apply, zpow_one]
        rw [hstep, hstep]; exact hy_s (n + 1)
      · rw [mem_markovZeroCylinder_iff, twoSidedMarkovShift_coe_apply, zero_add]
        dsimp only [splice]; exact ite_eq_left (by omega : (0 : ℤ) ≤ 1)
      · rw [hθ_equiv, ← hy_eq]
    · rintro _ ⟨z, ⟨hz_u, ⟨η, hη, rfl⟩⟩, rfl⟩
      have h0 : η.1 0 = (twoSidedMarkovShift A ω).1 0 := by
        rw [mem_markovZeroCylinder_iff.mp hη, twoSidedMarkovShift_coe_apply, zero_add]
      have hz_eq : θ η = θ (splice h0) := by
        rw [hθ_splice h0, hθ_equiv]
        exact (hscale.localBracket_eq_right_of_mem_localUnstableSet
          ((hT_diam2β (ω.1 1) ⟨η, hη, rfl⟩
            ⟨twoSidedMarkovShift A ω, by simp [twoSidedMarkovShift_coe_apply], hθ_equiv ω⟩).trans
            h2β_lt_δ) (mem_localUnstableSet_comm.mp hz_u)).symm
      refine ⟨fun n ↦ ?_, (twoSidedMarkovShift A).symm (splice h0), ?_, ?_⟩
      · have hstep : ∀ w : M, (f ^ (-(n : ℤ))) (f.symm w) = (f ^ (-((n + 1 : ℕ) : ℤ))) w :=
          fun w ↦ by
            rw [← homeomorph_symm_zpow_apply, ← homeomorph_symm_zpow_apply, Nat.cast_add,
              Nat.cast_one, homeomorph_zpow_add_apply, zpow_one]
        have h1 : (f ^ (-(n : ℤ))) (θ ω) = (f ^ (-((n + 1 : ℕ) : ℤ))) (f (θ ω)) := by
          rw [← hstep, f.symm_apply_apply]
        rw [h1, hstep]; exact hz_u (n + 1)
      · rw [mem_markovZeroCylinder_iff, twoSidedMarkovShift_symm_coe_apply, zero_sub]
        dsimp only [splice]
        rw [ite_eq_right (by omega : ¬ (0 : ℤ) ≤ -1), twoSidedMarkovShift_coe_apply, neg_add_cancel]
      · rw [hθ_symm, ← hz_eq]
  refine ⟨m, T,
    fun i ↦ ((isClopen_markovZeroCylinder A i).isClosed.isCompact.image hθ_cont).isClosed,
    ?_, fun i x y hx hy ↦ ?_, fun i x y hx hy ↦ ?_, fun i x y hx hy ↦ ?_, ?_, ?_⟩
  · ext x; refine ⟨fun _ ↦ mem_univ x, fun _ ↦ ?_⟩
    obtain ⟨ω, rfl⟩ := hθ_surj x
    exact mem_iUnion.mpr ⟨ω.1 0, ω, rfl, rfl⟩
  · obtain ⟨ω, hω, rfl⟩ := hx; obtain ⟨ω', hω', rfl⟩ := hy
    have h0 : ω.1 0 = ω'.1 0 := hω.trans hω'.symm
    refine ⟨(hscale.2.2.1 ((hT_diam2β i ⟨ω, hω, rfl⟩ ⟨ω', hω', rfl⟩).trans h2β_lt_δ)).exists,
      splice h0, ?_, hθ_splice h0⟩
    rw [mem_markovZeroCylinder_iff]; dsimp only [splice]; exact (ite_eq_left le_rfl).trans hω
  · exact (hT_diam2β i hx hy).trans (lt_min h2β_lt_η (lt_min h2β_lt_δ h2β_lt_ε3))
  · have hlt_rf : dist x y < rf := (hT_diam2β i hx hy).trans h2β_lt_rf
    exact ⟨(hr₁ (hlt_rf.trans_le (min_le_left _ _))).le,
      (hr₂ (hlt_rf.trans_le (min_le_right _ _))).le⟩
  · rintro i _ ⟨ω, hω, rfl⟩
    refine ⟨ω.1 1, ⟨twoSidedMarkovShift A ω, by simp [twoSidedMarkovShift_coe_apply], hθ_equiv ω⟩,
      ?_⟩
    simpa only [mem_markovZeroCylinder_iff.mp hω] using hproto_pair ω
  · rintro j _ ⟨ω, hω, rfl⟩
    have hpair := hproto_pair ((twoSidedMarkovShift A).symm ω)
    have h1 : ((twoSidedMarkovShift A).symm ω).1 1 = j := by
      rw [twoSidedMarkovShift_symm_coe_apply, sub_self]; exact hω
    have hθ1 : f (θ ((twoSidedMarkovShift A).symm ω)) = θ ω := by
      rw [hθ_symm, f.apply_symm_apply]
    rw [h1, hθ1, hθ_symm] at hpair
    exact ⟨((twoSidedMarkovShift A).symm ω).1 0,
      ⟨(twoSidedMarkovShift A).symm ω, rfl, hθ_symm ω⟩, hpair.2, hpair.1⟩

/-- **Bowen's discrete Markov partition existence at a fixed Smale bracket scale**: given a
compact metric space `M`, a two-sided `c`-expansive homeomorphism `f : M ≃ₜ M` with
two-sided shadowing, a Smale bracket scale pair `(ε, δ)` with `4 * ε ≤ c`, and any `η > 0`, there
exist `n : ℕ` and `R : Fin n → Set M` forming a Markov partition `IsMarkovPartition f ε R` whose
rectangles are nonempty and have strict diameter `< η` (and pairwise distances `< η`). -/
theorem exists_isMarkovPartition_of_isSmaleBracketScale {c ε δ : ℝ} {f : M ≃ₜ M}
    (hf : IsTwoSidedExpansiveWith c f) (hshad : HasTwoSidedShadowing f)
    (hscale : IsSmaleBracketScale f ε δ) (h4ε : 4 * ε ≤ c) {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (R : Fin n → Set M), IsMarkovPartition f ε R ∧
      (∀ i, Metric.diam (R i) < η) ∧ (∀ i, (R i).Nonempty) ∧
      (∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < η) := by
  obtain ⟨m, T, hT_closed, hT_cover, hT_rect, hT_diam_all, hT_fdist, hT_fwd, hT_bwd⟩ :=
    exists_proto_cover_of_isTopologicalAnosov hf hshad hscale h4ε (half_pos hη)
  obtain ⟨n, R, hpart, href⟩ := exists_isMarkovPartition_refining_cover hf hscale h4ε hT_closed
    hT_cover hT_rect (fun i _ _ hx hy ↦ (hT_diam_all i hx hy).trans_le
      ((min_le_right _ _).trans (min_le_left _ _))) hT_fdist hT_fwd hT_bwd
  refine ⟨n, R, hpart, fun a ↦ ?_, hpart.nonempty, fun a _ _ hx hy ↦ ?_⟩
  · obtain ⟨i, hi⟩ := href a
    have hle : Metric.diam (R a) ≤ η / 2 := Metric.diam_le_of_forall_dist_le (half_pos hη).le
      fun x hx y hy ↦ ((hT_diam_all i (hi hx) (hi hy)).trans_le (min_le_left _ _)).le
    linarith
  · obtain ⟨i, hi⟩ := href a
    exact (hT_diam_all i (hi hx) (hi hy)).trans_le ((min_le_left _ _).trans (half_lt_self hη).le)

/-- **Bowen's discrete Markov partition existence theorem**: every topological Anosov
homeomorphism `f : M ≃ₜ M` on a compact metric space admits, for every `η > 0`, a Smale
bracket scale pair `(ε, δ)` and a finite Markov partition `R : Fin n → Set M` with nonempty
rectangles of diameter `< η`. -/
theorem exists_isMarkovPartition_of_isTopologicalAnosov {f : M ≃ₜ M}
    (hf : IsTopologicalAnosov f) {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (ε δ : ℝ) (R : Fin n → Set M),
      IsSmaleBracketScale f ε δ ∧ IsMarkovPartition f ε R ∧
      (∀ i, Metric.diam (R i) < η) ∧ (∀ i, (R i).Nonempty) := by
  obtain ⟨c, hfc⟩ := hf.isTwoSidedExpansive
  let ε : ℝ := c / 4
  have hε : 0 < ε := by dsimp [ε]; linarith [hfc.1]
  have h2ε : 2 * ε ≤ c := by dsimp [ε]; linarith [hfc.1]
  have h4ε : 4 * ε ≤ c := by dsimp [ε]; linarith
  obtain ⟨δ, hscale⟩ := hf.exists_isSmaleBracketScale hfc hε h2ε
  obtain ⟨n, R, hpart, hdiam, hne, -⟩ :=
    exists_isMarkovPartition_of_isSmaleBracketScale hfc hf.hasTwoSidedShadowing hscale h4ε hη
  exact ⟨n, ε, δ, R, hscale, hpart, hdiam, hne⟩

end BowenExistence

/-! ### 2. Transition-relation connectivity from transitivity and mixing -/

section Connectivity

variable {M ι : Type*} [MetricSpace M] [BaireSpace M]

private lemma pow_transitionMatrix_pos_of_iterate_interior_inter_nonempty [Fintype ι]
    [DecidableEq ι] {ε : ℝ} {f : M ≃ₜ M} {R : ι → Set M} (hpart : IsMarkovPartition f ε R)
    {k : ℕ} {i j : ι} (hit : ((⇑f)^[k] '' interior (R i) ∩ interior (R j)).Nonempty) :
    0 < (Matrix.transitionMatrix ℝ (markovTransitionRel f R) ^ k) i j := by
  let U : Set M := interior (R i) ∩ (⇑f)^[k] ⁻¹' interior (R j)
  have hU_open : IsOpen U :=
    isOpen_interior.inter (isOpen_interior.preimage (f.continuous.iterate k))
  have hU_ne : U.Nonempty := Set.image_inter_nonempty_iff.mp hit
  obtain ⟨x, hxU, hxCore⟩ :=
    dense_iff_inter_open.mp (dense_markovResidualCore hpart) U hU_open hU_ne
  choose w hw using fun r : Fin (k + 1) ↦
    (existsUnique_mem_interior_of_mem_markovResidualCore hpart hxCore (r.1 : ℤ)).exists
  have hw0 : w 0 = i := by
    by_contra hne
    exact Set.disjoint_left.mp (hpart.pairwise_disjoint_interior hne)
      (by simpa only [Fin.val_zero, Nat.cast_zero, zpow_zero, Homeomorph.one_apply] using hw 0)
      hxU.1
  have hwk : w (Fin.last k) = j := by
    by_contra hne
    have hfk : (f ^ (k : ℤ)) x ∈ interior (R (w (Fin.last k))) := hw (Fin.last k)
    rw [homeomorph_zpow_natCast_eq_iterate] at hfk
    exact Set.disjoint_left.mp (hpart.pairwise_disjoint_interior hne) hfk hxU.2
  have hword : IsMarkovWord (markovTransitionRel f R) w := fun r ↦ by
    refine markovTransitionRel_iff.mpr ⟨(f ^ (r.1 : ℤ)) x, hw r.castSucc, ?_⟩
    rw [mem_preimage, show f ((f ^ (r.1 : ℤ)) x) = (f ^ ((r.1 + 1 : ℕ) : ℤ)) x by
      rw [Nat.cast_add, Nat.cast_one, add_comm (r.1 : ℤ) 1, homeomorph_zpow_add_apply, zpow_one]]
    exact hw r.succ
  have hnat_pos : 0 < (Matrix.transitionMatrix ℕ (markovTransitionRel f R) ^ k) i j := by
    rw [pow_transitionMatrix_nat_apply_eq_card]
    have _ : Nonempty {u : Fin (k + 1) → ι |
        IsMarkovWord (markovTransitionRel f R) u ∧ u 0 = i ∧ u (Fin.last k) = j} :=
      ⟨⟨w, hword, hw0, hwk⟩⟩
    exact Nat.card_pos
  have hcast : (((Matrix.transitionMatrix ℕ (markovTransitionRel f R) ^ k) i j : ℕ) : ℝ) =
      (Matrix.transitionMatrix ℝ (markovTransitionRel f R) ^ k) i j := by
    have hmap : (Nat.castRingHom ℝ).mapMatrix
        (Matrix.transitionMatrix ℕ (markovTransitionRel f R) ^ k) =
        Matrix.transitionMatrix ℝ (markovTransitionRel f R) ^ k := by
      rw [map_pow, RingHom.mapMatrix_apply, Matrix.transitionMatrix_map]
    simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Nat.coe_castRingHom] using
      congrFun (congrFun hmap i) j
  rw [← hcast]
  exact Nat.cast_pos.mpr hnat_pos

/-- For any finite Markov partition `R` of a topologically transitive homeomorphism on a Baire
metric space, the transition matrix of `markovTransitionRel f R` is irreducible. -/
theorem isIrreducible_markovTransitionRel_of_isTopologicallyTransitive [Finite ι]
    {ε : ℝ} {f : M ≃ₜ M} {R : ι → Set M} (hpart : IsMarkovPartition f ε R)
    (htrans : IsTopologicallyTransitive ⇑f) :
    (Matrix.transitionMatrix ℝ (markovTransitionRel f R)).IsIrreducible := by
  classical
  cases nonempty_fintype ι
  rw [Matrix.isIrreducible_iff_exists_pow_pos (Matrix.transitionMatrix_nonneg ℝ _)]
  intro i j
  have hi_ne : (interior (R i)).Nonempty :=
    (hpart.isProperMarkovRectangle i).interior_nonempty (hpart.nonempty i)
  have hj_ne : (interior (R j)).Nonempty :=
    (hpart.isProperMarkovRectangle j).interior_nonempty (hpart.nonempty j)
  obtain ⟨m, hm⟩ := htrans (⇑f '' interior (R i)) (interior (R j))
    (f.isOpenMap _ isOpen_interior) (hi_ne.image ⇑f) isOpen_interior hj_ne
  refine ⟨m + 1, Nat.succ_pos m,
    pow_transitionMatrix_pos_of_iterate_interior_inter_nonempty hpart ?_⟩
  have himg : (⇑f)^[m + 1] '' interior (R i) = (⇑f)^[m] '' (⇑f '' interior (R i)) := by
    rw [← Set.image_comp]; rfl
  rwa [himg]

/-- For any finite Markov partition `R` of a topologically mixing homeomorphism on a Baire metric
space, the transition matrix of `markovTransitionRel f R` is primitive. -/
theorem isPrimitive_markovTransitionRel_of_isTopologicallyMixing [Fintype ι] [DecidableEq ι]
    {ε : ℝ} {f : M ≃ₜ M} {R : ι → Set M} (hpart : IsMarkovPartition f ε R)
    (hmix : IsTopologicallyMixing ⇑f) :
    (Matrix.transitionMatrix ℝ (markovTransitionRel f R)).IsPrimitive := by
  rw [Matrix.isPrimitive_iff]
  refine ⟨Matrix.transitionMatrix_nonneg ℝ _, ?_⟩
  have hex : ∀ p : ι × ι, ∃ N : ℕ, ∀ n ≥ N,
      ((⇑f)^[n] '' interior (R p.1) ∩ interior (R p.2)).Nonempty := fun p ↦
    hmix (interior (R p.1)) (interior (R p.2)) isOpen_interior
      ((hpart.isProperMarkovRectangle p.1).interior_nonempty (hpart.nonempty p.1))
      isOpen_interior
      ((hpart.isProperMarkovRectangle p.2).interior_nonempty (hpart.nonempty p.2))
  choose N hN using hex
  let K : ℕ := max 1 ((Finset.univ : Finset (ι × ι)).sup N)
  refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun i j ↦ ?_⟩
  have hge : N (i, j) ≤ K :=
    (Finset.le_sup (f := N) (Finset.mem_univ (i, j))).trans (le_max_right 1 _)
  exact pow_transitionMatrix_pos_of_iterate_interior_inter_nonempty hpart (hN (i, j) K hge)

end Connectivity

/-! ### 3. Smale-space symbolic coding corollaries and witnesses -/

section SmaleCoding

variable {M : Type*} [MetricSpace M] [CompactSpace M]

private lemma exists_small_markovPartition_and_coding {f : M ≃ₜ M}
    (hf : IsTopologicalAnosov f) :
    ∃ (m : ℕ) (ε δ c : ℝ) (R : Fin m → Set M),
      IsTwoSidedExpansiveWith c f ∧ IsSmaleBracketScale f ε δ ∧ 4 * ε ≤ c ∧
      IsMarkovPartition f ε R ∧
      (∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < δ) ∧
      (∀ i, ∀ ⦃x y : M⦄, x ∈ R i → y ∈ R i → dist x y < ε / 3) := by
  obtain ⟨c, hfc⟩ := hf.isTwoSidedExpansive
  let ε : ℝ := c / 4
  have hε : 0 < ε := by dsimp [ε]; linarith [hfc.1]
  have h2ε : 2 * ε ≤ c := by dsimp [ε]; linarith [hfc.1]
  have h4ε : 4 * ε ≤ c := by dsimp [ε]; linarith
  obtain ⟨δ, hscale⟩ := hf.exists_isSmaleBracketScale hfc hε h2ε
  let η : ℝ := min δ (ε / 3)
  have hη : 0 < η := lt_min hscale.delta_pos (by positivity)
  obtain ⟨m, R, hpart, -, -, hdist⟩ :=
    exists_isMarkovPartition_of_isSmaleBracketScale hfc hf.hasTwoSidedShadowing hscale h4ε hη
  exact ⟨m, ε, δ, c, R, hfc, hscale, h4ε, hpart,
    fun i _ _ hx hy ↦ (hdist i hx hy).trans_le (min_le_left _ _),
    fun i _ _ hx hy ↦ (hdist i hx hy).trans_le (min_le_right _ _)⟩

omit [CompactSpace M] in
private lemma isGδ_markovResidualCore {ι : Type*} (f : M ≃ₜ M) (R : ι → Set M) :
    IsGδ (markovResidualCore f R) :=
  IsGδ.iInter_of_isOpen fun n : ℤ ↦
    (isOpen_iUnion fun _ ↦ isOpen_interior).preimage (f ^ n).continuous

/-- **Bowen–Sinai symbolic coding for transitive compact Smale spaces**: every topologically
transitive compact Smale space `(M, f)` admits a finite irreducible two-sided topological Markov
shift `(Σ_T, σ_T)` and a continuous surjective semiconjugacy `π : Σ_T → M` with uniformly bounded
finite fibers and a dense `G_δ` set `G ⊆ M` on which `π` is one-to-one. -/
theorem IsSmaleSpace.exists_markovCoding_of_isTopologicallyTransitive {f : M ≃ₜ M}
    (hf : IsSmaleSpace f) (htrans : IsTopologicallyTransitive ⇑f) :
    ∃ (m : ℕ) (T : Fin m → Fin m → Prop) (π : TwoSidedMarkovSpace T → M),
      (Matrix.transitionMatrix ℝ T).IsIrreducible ∧
      Continuous π ∧
      Function.Surjective π ∧
      Function.Semiconj π ⇑(twoSidedMarkovShift T) ⇑f ∧
      (∀ x : M, (π ⁻¹' {x}).Finite) ∧
      (∃ B : ℕ, ∀ x : M, (π ⁻¹' {x}).ncard ≤ B) ∧
      ∃ G : Set M, IsGδ G ∧ Dense G ∧ ∀ x ∈ G, ∃! ω : TwoSidedMarkovSpace T, π ω = x := by
  obtain ⟨m, ε, δ, c, R, hfc, hscale, h4ε, hpart, hdiam, hdiam3⟩ :=
    exists_small_markovPartition_and_coding hf.isTopologicalAnosov
  refine ⟨m, markovTransitionRel f R, markovCodingMap f R,
    isIrreducible_markovTransitionRel_of_isTopologicallyTransitive hpart htrans,
    continuous_markovCodingMap hfc hscale h4ε hpart hdiam,
    surjective_markovCodingMap hfc hscale h4ε hpart hdiam,
    semiconj_markovCodingMap hfc hscale h4ε hpart hdiam,
    finite_fiber_markovCodingMap hfc hscale h4ε hpart hdiam hdiam3,
    ⟨m ^ 2, fun x ↦ by
      rw [← Nat.card_coe_set_eq]
      simpa only [Fintype.card_fin] using
        card_fiber_markovCodingMap_le_sq hfc hscale h4ε hpart hdiam hdiam3 x⟩,
    markovResidualCore f R, isGδ_markovResidualCore f R, dense_markovResidualCore hpart,
    fun x hx ↦ existsUnique_markovCodingMap_eq_of_mem_markovResidualCore hfc hscale h4ε hpart
      hdiam hx⟩

/-- **Bowen–Sinai symbolic coding for mixing compact Smale spaces**: every topologically mixing
compact Smale space `(M, f)` admits a finite primitive two-sided topological Markov shift
`(Σ_T, σ_T)` and a continuous surjective semiconjugacy `π : Σ_T → M` with uniformly bounded finite
fibers and a dense `G_δ` set `G ⊆ M` on which `π` is one-to-one. -/
theorem IsSmaleSpace.exists_markovCoding_of_isTopologicallyMixing {f : M ≃ₜ M}
    (hf : IsSmaleSpace f) (hmix : IsTopologicallyMixing ⇑f) :
    ∃ (m : ℕ) (T : Fin m → Fin m → Prop) (π : TwoSidedMarkovSpace T → M),
      (Matrix.transitionMatrix ℝ T).IsPrimitive ∧
      Continuous π ∧
      Function.Surjective π ∧
      Function.Semiconj π ⇑(twoSidedMarkovShift T) ⇑f ∧
      (∀ x : M, (π ⁻¹' {x}).Finite) ∧
      (∃ B : ℕ, ∀ x : M, (π ⁻¹' {x}).ncard ≤ B) ∧
      ∃ G : Set M, IsGδ G ∧ Dense G ∧ ∀ x ∈ G, ∃! ω : TwoSidedMarkovSpace T, π ω = x := by
  obtain ⟨m, ε, δ, c, R, hfc, hscale, h4ε, hpart, hdiam, hdiam3⟩ :=
    exists_small_markovPartition_and_coding hf.isTopologicalAnosov
  refine ⟨m, markovTransitionRel f R, markovCodingMap f R,
    isPrimitive_markovTransitionRel_of_isTopologicallyMixing hpart hmix,
    continuous_markovCodingMap hfc hscale h4ε hpart hdiam,
    surjective_markovCodingMap hfc hscale h4ε hpart hdiam,
    semiconj_markovCodingMap hfc hscale h4ε hpart hdiam,
    finite_fiber_markovCodingMap hfc hscale h4ε hpart hdiam hdiam3,
    ⟨m ^ 2, fun x ↦ by
      rw [← Nat.card_coe_set_eq]
      simpa only [Fintype.card_fin] using
        card_fiber_markovCodingMap_le_sq hfc hscale h4ε hpart hdiam hdiam3 x⟩,
    markovResidualCore f R, isGδ_markovResidualCore f R, dense_markovResidualCore hpart,
    fun x hx ↦ existsUnique_markovCodingMap_eq_of_mem_markovResidualCore hfc hscale h4ε hpart
      hdiam hx⟩

end SmaleCoding

section Witnesses

attribute [local instance] twoSidedMarkovMetricSpace in
/-- Active nontrivial witness applying `IsSmaleSpace.exists_markovCoding_of_isTopologicallyMixing`
to the golden-mean topological Markov shift. -/
theorem exists_markovCoding_goldenMeanRel :
    ∃ (m : ℕ) (T : Fin m → Fin m → Prop)
      (π : TwoSidedMarkovSpace T → TwoSidedMarkovSpace GoldenMeanRel),
      (Matrix.transitionMatrix ℝ T).IsPrimitive ∧
      Continuous π ∧
      Function.Surjective π ∧
      Function.Semiconj π ⇑(twoSidedMarkovShift T) ⇑(twoSidedMarkovShift GoldenMeanRel) ∧
      (∀ x, (π ⁻¹' {x}).Finite) ∧
      (∃ B : ℕ, ∀ x, (π ⁻¹' {x}).ncard ≤ B) ∧
      ∃ G : Set (TwoSidedMarkovSpace GoldenMeanRel), IsGδ G ∧ Dense G ∧
        ∀ x ∈ G, ∃! ω : TwoSidedMarkovSpace T, π ω = x :=
  (isSmaleSpace_twoSidedMarkovShift GoldenMeanRel).exists_markovCoding_of_isTopologicallyMixing
    isTopologicallyMixing_twoSidedMarkovShift_goldenMeanRel

end Witnesses

end Dynamics
