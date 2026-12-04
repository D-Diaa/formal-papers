module

public import PaperLib.Probability.ContactProcessPhaseTransition.BoxDichotomy

/-!
# Space-Time Block Renormalization on `SimpleGraph.intLatticeGraph d`

Upgrades `BoxDichotomy.exists_box_top_side_dichotomy` into fixed-time space-time block
renormalization on `SimpleGraph.intLatticeGraph d` ($d \ge 1$): semigroup continuity/extinction
(`continuousOn_boxTopProb`, `tendsto_boxTopProb_atTop`), hyperoctahedral symmetry splitting and
multi-time FKG bounds (`boxTopOrthProb`, `boxSideHalfProb`), discrete-time Markov chaining
(`boxSteer_chain_step_mul`, `boxSteer_chain_step`), and `exists_fixedTime_blockRenormalization`.
-/

open Combinatorics.Grid Finset Filter MeasureTheory Measure SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory
@[expose] public section
noncomputable section

section TopProbSemigroup

private def boxTopObs (d n L : ℕ)
    (η : Finset ↥(intLInfBall (0 : Fin d → ℤ) (L + 2 * n + 1) : Set (Fin d → ℤ))) : ℝ := by
  classical
  exact if ∃ z, ∃ hz : z ∈ intLInfBall (0 : Fin d → ℤ) L, ∀ v (hv : v ∈ intLInfBall z n),
      ⟨v, Finset.mem_coe.mpr (intLInfBall_subset_bigBall_of_mem_ball hz hv)⟩ ∈ η
    then 1 else 0

private lemma boxTopProb_eq_contactSemigroup {d : ℕ} (n L : ℕ) {rate t : ℝ}
    (hr : 0 ≤ rate) (ht : 0 ≤ t) :
    boxTopProb d n L rate t =
      contactSemigroup
        ((intLatticeGraph d).induce (intLInfBall (0 : Fin d → ℤ) (L + 2 * n + 1) : Set _))
        rate t (boxTopObs d n L) (boxInducedInit (n := n) (R := L + 2 * n + 1) (by omega)) := by
  classical
  let R := L + 2 * n + 1
  let B := intLInfBall (0 : Fin d → ℤ) R
  let H := (intLatticeGraph d).induce (B : Set (Fin d → ℤ))
  have hnR : n ≤ R := by omega
  let P : (Fin ([t] : List ℝ).length → Finset ↥(B : Set (Fin d → ℤ))) → Prop :=
    fun x ↦ ∃ z, ∃ hz : z ∈ intLInfBall (0 : Fin d → ℤ) L, ∀ v (hv : v ∈ intLInfBall z n),
      ⟨v, Finset.mem_coe.mpr (intLInfBall_subset_bigBall_of_mem_ball hz hv)⟩ ∈ x 0
  have hme := boxMultiExpect_indicator_eq_measureReal hnR hr [t]
    (fun Δ hΔ ↦ by simp only [List.mem_singleton] at hΔ; exact hΔ ▸ ht) P
  have hlhs : contactMultiExpect H rate [t] (fun x ↦ if P x then (1 : ℝ) else 0)
      (boxInducedInit hnR) = contactSemigroup H rate t (boxTopObs d n L) (boxInducedInit hnR) := by
    rw [contactMultiExpect_cons]
    congr 1
  have hrhs : {ω | P (fun i ↦ boxInducedInfected n R rate (cumulativeTimes [t] i) ω)} =
      boxTopEvent d n L rate t := by
    ext ω
    have hct : cumulativeTimes [t] 0 = t := by simp [cumulativeTimes_cons]
    dsimp only [Set.mem_ofPred_eq, P]
    rw [mem_boxTopEvent]
    refine exists_congr fun z ↦
      ⟨fun ⟨hz, h⟩ ↦ ⟨hz, fun v hv ↦ ?_⟩, fun ⟨hz, h⟩ ↦ ⟨hz, fun v hv ↦ ?_⟩⟩
    · have hm := h v (Finset.mem_coe.mp hv)
      rwa [hct, mem_boxInducedInfected] at hm
    · rw [hct, mem_boxInducedInfected]
      exact h (Finset.mem_coe.mpr hv)
  rw [boxTopProb_def, ← hrhs, ← hme, hlhs]

/-- `t ↦ boxTopProb d n L rate t` is continuous on `[0, ∞)` whenever `0 ≤ rate`. -/
theorem continuousOn_boxTopProb (d n L : ℕ) {rate : ℝ} (hr : 0 ≤ rate) :
    ContinuousOn (fun t : ℝ ↦ boxTopProb d n L rate t) (Set.Ici 0) := by
  let H := (intLatticeGraph d).induce (intLInfBall (0 : Fin d → ℤ) (L + 2 * n + 1) : Set _)
  have hcont : Continuous (fun t : ℝ ↦
      contactSemigroup H rate t (boxTopObs d n L)
        (boxInducedInit (n := n) (R := L + 2 * n + 1) (by omega))) := by
    simpa only [contactSemigroup_def] using
      continuous_jumpSemigroup_eval (contactJumpRate H rate) (boxTopObs d n L)
        (boxInducedInit (n := n) (R := L + 2 * n + 1) (by omega))
  exact hcont.continuousOn.congr fun t ht ↦ boxTopProb_eq_contactSemigroup n L hr ht

/-- `boxTopProb d n L rate t → 0` as `t → ∞` whenever `0 ≤ rate`. -/
theorem tendsto_boxTopProb_atTop (d n L : ℕ) {rate : ℝ} (hr : 0 ≤ rate) :
    Tendsto (fun t : ℝ ↦ boxTopProb d n L rate t) atTop (𝓝 0) := by
  let B := intLInfBall (0 : Fin d → ℤ) (L + 2 * n + 1)
  let H := (intLatticeGraph d).induce (B : Set (Fin d → ℤ))
  have hle_surv (η : Finset ↥(B : Set (Fin d → ℤ))) : boxTopObs d n L η ≤ contactSurvObs η := by
    dsimp only [boxTopObs]
    split_ifs with h
    · obtain ⟨z, hz, hv⟩ := h
      have hne : η.Nonempty :=
        ⟨⟨z, Finset.mem_coe.mpr (intLInfBall_subset_bigBall_of_mem_ball hz
          (self_mem_intLInfBall z n))⟩, hv z (self_mem_intLInfBall z n)⟩
      rw [contactSurvObs_of_nonempty hne]
    · exact contactSurvObs_nonneg η
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_contactSemigroup_contactSurvObs_atTop H rate
      (boxInducedInit (n := n) (R := L + 2 * n + 1) (by omega)))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [boxTopProb_eq_contactSemigroup n L hr ht]
  exact contactSemigroup_mono_fun H rate ht hle_surv
    (boxInducedInit (n := n) (R := L + 2 * n + 1) (by omega))

end TopProbSemigroup

/-! ### Hyperoctahedral Symmetry Splitting and Multi-Time FKG Bounds -/

section SymmetrySplitting

/-- Simultaneous sign-flip automorphism `x i ↦ if σ i then -x i else x i` of `intLatticeGraph d`. -/
def intLatticeSignFlipIso {d : ℕ} (σ : Fin d → Bool) :
    intLatticeGraph d ≃g intLatticeGraph d where
  toFun x i := if σ i then -x i else x i
  invFun x i := if σ i then -x i else x i
  left_inv x := by ext i; dsimp only; cases σ i <;> simp
  right_inv x := by ext i; dsimp only; cases σ i <;> simp
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, intLatticeGraph_adj]
    refine (congrArg (· = 1) (Finset.sum_congr rfl fun i _ ↦ ?_)).to_iff
    cases σ i
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte, sub_neg_eq_add]
      rw [← abs_neg]; congr 1; ring

@[simp] theorem intLatticeSignFlipIso_apply {d : ℕ} (σ : Fin d → Bool) (x : Fin d → ℤ)
    (i : Fin d) : intLatticeSignFlipIso σ x i = if σ i then -x i else x i := rfl

private lemma intLInfDist_signFlipIso {d : ℕ} (σ : Fin d → Bool) (x y : Fin d → ℤ) :
    intLInfDist (intLatticeSignFlipIso σ x) (intLatticeSignFlipIso σ y) = intLInfDist x y := by
  refine le_antisymm ?_ ?_
  · rw [intLInfDist_le_iff]
    intro i
    have h := intLInfDist_le_iff.mp (le_refl (intLInfDist x y)) i
    cases hσ : σ i <;>
      simp only [intLatticeSignFlipIso_apply, hσ, Bool.false_eq_true, ↓reduceIte] <;> omega
  · rw [intLInfDist_le_iff]
    intro i
    have h := intLInfDist_le_iff.mp
      (le_refl (intLInfDist (intLatticeSignFlipIso σ x) (intLatticeSignFlipIso σ y))) i
    cases hσ : σ i <;>
      simp only [intLatticeSignFlipIso_apply, hσ, Bool.false_eq_true, ↓reduceIte] at h <;> omega

private lemma intLatticeSignFlipIso_zero {d : ℕ} (σ : Fin d → Bool) :
    intLatticeSignFlipIso σ 0 = 0 := by
  ext i; cases σ i <;> simp

private lemma intLInfDist_swapCoordIso {d : ℕ} (π : Equiv.Perm (Fin d)) (x y : Fin d → ℤ) :
    intLInfDist (intLatticeSwapCoordIso π x) (intLatticeSwapCoordIso π y) = intLInfDist x y := by
  refine le_antisymm ?_ ?_
  · rw [intLInfDist_le_iff]
    intro i
    simpa [intLatticeSwapCoordIso_apply] using
      intLInfDist_le_iff.mp (le_refl (intLInfDist x y)) (π.symm i)
  · rw [intLInfDist_le_iff]
    intro i
    have h := intLInfDist_le_iff.mp
      (le_refl (intLInfDist (intLatticeSwapCoordIso π x) (intLatticeSwapCoordIso π y))) (π i)
    simpa [intLatticeSwapCoordIso_apply] using h

private lemma intLatticeSwapCoordIso_zero {d : ℕ} (π : Equiv.Perm (Fin d)) :
    intLatticeSwapCoordIso π 0 = 0 := by
  ext i; simp

private lemma boxSubgraph_iso_infectedSet {d R n : ℕ}
    (e : intLatticeGraph d ≃g intLatticeGraph d)
    (h0 : e 0 = 0)
    (hdist : ∀ x y, intLInfDist (e x) (e y) = intLInfDist x y)
    (ω : ContactGraphicalSample (Fin d → ℤ)) (rate t : ℝ) (z : Fin d → ℤ) :
    ((intLInfBall z n : Set (Fin d → ℤ)) ⊆
      (canonicalHarrisEnv rate (comapGraphicalSample e ω)).infectedSet
        (boxSubgraph d R) rate (intLInfBall (0 : Fin d → ℤ) n : Set _) t) ↔
    ((intLInfBall (e z) n : Set (Fin d → ℤ)) ⊆
      (canonicalHarrisEnv rate ω).infectedSet
        (boxSubgraph d R) rate (intLInfBall (0 : Fin d → ℤ) n : Set _) t) := by
  let eBox : boxSubgraph d R ≃g boxSubgraph d R :=
    { toEquiv := e.toEquiv
      map_rel_iff' := by
        intro u v
        simp only [boxSubgraph_adj, mem_intLInfBall, RelIso.coe_fn_toEquiv]
        have hu : intLInfDist 0 (e u) = intLInfDist 0 u := by rw [← hdist 0 u, h0]
        have hv : intLInfDist 0 (e v) = intLInfDist 0 v := by rw [← hdist 0 v, h0]
        rw [hu, hv, e.map_rel_iff] }
  have hball (c : Fin d → ℤ) :
      e '' (intLInfBall c n : Set (Fin d → ℤ)) = (intLInfBall (e c) n : Set (Fin d → ℤ)) := by
    ext v
    simp only [Set.mem_image, Finset.mem_coe, mem_intLInfBall]
    constructor
    · rintro ⟨x, hx, rfl⟩; rwa [hdist]
    · intro hv
      refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      rw [← hdist c (e.symm v), e.apply_symm_apply]
      exact hv
  have himg := HarrisEnv.image_infectedSet_comap_iso eBox (canonicalHarrisEnv rate ω) rate
    (intLInfBall (0 : Fin d → ℤ) n : Set _) t
  have hcomap : (canonicalHarrisEnv rate ω).comap eBox =
      canonicalHarrisEnv rate (comapGraphicalSample e ω) :=
    (canonicalHarrisEnv_comapGraphicalSample e rate ω).symm
  rw [hcomap] at himg
  have h0ball : (eBox : (Fin d → ℤ) → Fin d → ℤ) '' (intLInfBall (0 : Fin d → ℤ) n : Set _) =
      (intLInfBall (0 : Fin d → ℤ) n : Set _) := by
    change e '' _ = _; rw [hball, h0]
  rw [h0ball] at himg
  rw [← himg, ← hball z]
  exact Set.image_subset_image_iff e.injective |>.symm

/-- Orthant subset of `intLInfBall 0 L` determined by sign pattern `σ : Fin d → Bool`. -/
def topOrthantFaces (d L : ℕ) (σ : Fin d → Bool) : Finset (Fin d → ℤ) :=
  (intLInfBall (0 : Fin d → ℤ) L).filter fun z ↦
    ∀ j : Fin d, if σ j then z j ≤ 0 else 0 ≤ z j

private lemma topOrthantFaces_subset {d L : ℕ} {σ : Fin d → Bool} {z : Fin d → ℤ}
    (hz : z ∈ topOrthantFaces d L σ) : z ∈ intLInfBall (0 : Fin d → ℤ) L :=
  (Finset.mem_filter.mp hz).1

/-- Top renormalization event restricted to orthant `σ`. -/
def boxTopOrthEvent (d n L : ℕ) (rate T : ℝ) (σ : Fin d → Bool) :
    Set (ContactGraphicalSample (Fin d → ℤ)) :=
  {ω | ∃ z ∈ topOrthantFaces d L σ,
    (intLInfBall z n : Set (Fin d → ℤ)) ⊆
      (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d (L + 2 * n + 1)) rate
        (intLInfBall (0 : Fin d → ℤ) n : Set _) T}

/-- Probability of `boxTopOrthEvent d n L rate T σ`. -/
def boxTopOrthProb (d n L : ℕ) (rate T : ℝ) (σ : Fin d → Bool) : ℝ :=
  (contactGraphicalMeasure (Fin d → ℤ)).real (boxTopOrthEvent d n L rate T σ)

/-- Half-face subset of `boxSideFaces d n L` on face `(i, s)` with remaining coordinates in
orthant `σ`. -/
def sideHalfFaces (d n L : ℕ) (i : Fin d) (s : Bool) (σ : Fin d → Bool) : Finset (Fin d → ℤ) :=
  (boxSideFaces d n L).filter fun z ↦
    z i = (if s then -((L + n + 1 : ℕ) : ℤ) else ((L + n + 1 : ℕ) : ℤ)) ∧
    ∀ j : Fin d, j ≠ i → if σ j then z j ≤ 0 else 0 ≤ z j

private lemma sideHalfFaces_subset {d n L : ℕ} {i : Fin d} {s : Bool} {σ : Fin d → Bool}
    {z : Fin d → ℤ} (hz : z ∈ sideHalfFaces d n L i s σ) : z ∈ boxSideFaces d n L :=
  (Finset.mem_filter.mp hz).1

/-- Side renormalization event restricted to half-face `(i, s, σ)`. -/
def boxSideHalfEvent (d n L : ℕ) (rate T : ℝ) (i : Fin d) (s : Bool) (σ : Fin d → Bool) :
    Set (ContactGraphicalSample (Fin d → ℤ)) :=
  {ω | ∃ k ∈ Finset.range ⌈T⌉₊, ∃ z ∈ sideHalfFaces d n L i s σ,
    (intLInfBall z n : Set (Fin d → ℤ)) ⊆
      (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d (L + 2 * n + 1)) rate
        (intLInfBall (0 : Fin d → ℤ) n : Set _) ((k : ℝ) + 2)}

/-- Probability of `boxSideHalfEvent d n L rate T i s σ`. -/
def boxSideHalfProb (d n L : ℕ) (rate T : ℝ) (i : Fin d) (s : Bool) (σ : Fin d → Bool) : ℝ :=
  (contactGraphicalMeasure (Fin d → ℤ)).real (boxSideHalfEvent d n L rate T i s σ)

private lemma measurableSet_boxTopOrthEvent (d n L : ℕ) (rate T : ℝ) (σ : Fin d → Bool) :
    MeasurableSet (boxTopOrthEvent d n L rate T σ) := by
  have heq : boxTopOrthEvent d n L rate T σ =
      ⋃ z ∈ (topOrthantFaces d L σ : Set (Fin d → ℤ)),
        ⋂ v ∈ (intLInfBall z n : Set (Fin d → ℤ)),
          {ω | v ∈ (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d (L + 2 * n + 1)) rate
            (intLInfBall (0 : Fin d → ℤ) n : Set _) T} := by
    ext ω; simp [boxTopOrthEvent, Set.subset_def]
  rw [heq]
  exact MeasurableSet.biUnion (Finset.countable_toSet (topOrthantFaces d L σ)) fun z _ ↦
    MeasurableSet.biInter (Finset.countable_toSet (intLInfBall z n)) fun v _ ↦
      measurableSet_mem_infectedSet (boxSubgraph d (L + 2 * n + 1)) rate _ v measurable_const

private lemma measurableSet_boxSideHalfEvent (d n L : ℕ) (rate T : ℝ) (i : Fin d) (s : Bool)
    (σ : Fin d → Bool) : MeasurableSet (boxSideHalfEvent d n L rate T i s σ) := by
  have heq : boxSideHalfEvent d n L rate T i s σ =
      ⋃ k ∈ (Finset.range ⌈T⌉₊ : Set ℕ),
        ⋃ z ∈ (sideHalfFaces d n L i s σ : Set (Fin d → ℤ)),
          ⋂ v ∈ (intLInfBall z n : Set (Fin d → ℤ)),
            {ω | v ∈ (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d (L + 2 * n + 1)) rate
              (intLInfBall (0 : Fin d → ℤ) n : Set _) ((k : ℝ) + 2)} := by
    ext ω; simp [boxSideHalfEvent, Set.subset_def]
  rw [heq]
  exact MeasurableSet.biUnion (Finset.countable_toSet (Finset.range ⌈T⌉₊)) fun k _ ↦
    MeasurableSet.biUnion (Finset.countable_toSet (sideHalfFaces d n L i s σ)) fun z _ ↦
      MeasurableSet.biInter (Finset.countable_toSet (intLInfBall z n)) fun v _ ↦
        measurableSet_mem_infectedSet (boxSubgraph d (L + 2 * n + 1)) rate _ v measurable_const

private lemma boxTopOrthProb_eq (d n L : ℕ) (rate T : ℝ) (σ : Fin d → Bool) :
    boxTopOrthProb d n L rate T σ = boxTopOrthProb d n L rate T (fun _ ↦ false) := by
  let e := intLatticeSignFlipIso σ
  have hmp := measurePreserving_comapGraphicalSample (f := (e : (Fin d → ℤ) → Fin d → ℤ))
    e.injective
  have hface (z : Fin d → ℤ) :
      z ∈ topOrthantFaces d L (fun _ ↦ false) ↔ e z ∈ topOrthantFaces d L σ := by
    simp only [topOrthantFaces, Finset.mem_filter, mem_intLInfBall, Bool.false_eq_true, ↓reduceIte]
    have hd0 : intLInfDist 0 (e z) = intLInfDist 0 z := by
      rw [← intLInfDist_signFlipIso σ 0 z, intLatticeSignFlipIso_zero σ]
    rw [hd0]
    refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
    cases hσ : σ j <;> simp [e, hσ]
  have hpre : comapGraphicalSample e ⁻¹' boxTopOrthEvent d n L rate T (fun _ ↦ false) =
      boxTopOrthEvent d n L rate T σ := by
    ext ω
    simp only [Set.mem_preimage, boxTopOrthEvent, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, hsub⟩
      exact ⟨e z, (hface z).mp hz, (boxSubgraph_iso_infectedSet e (intLatticeSignFlipIso_zero σ)
        (intLInfDist_signFlipIso σ) ω rate T z).mp hsub⟩
    · rintro ⟨w, hw, hsub⟩
      refine ⟨e.symm w, (hface (e.symm w)).mpr (by simpa using hw), ?_⟩
      exact (boxSubgraph_iso_infectedSet e (intLatticeSignFlipIso_zero σ)
        (intLInfDist_signFlipIso σ) ω rate T (e.symm w)).mpr (by simpa using hsub)
  rw [boxTopOrthProb, boxTopOrthProb, measureReal_def, measureReal_def,
    ← hmp.measure_preimage (measurableSet_boxTopOrthEvent d n L rate T (fun _ ↦ false)
      |>.nullMeasurableSet), hpre]

private lemma boxSideHalfProb_eq {d : ℕ} (hd : 1 ≤ d) (n L : ℕ) (rate T : ℝ)
    (i : Fin d) (s : Bool) (σ : Fin d → Bool) :
    boxSideHalfProb d n L rate T i s σ =
      boxSideHalfProb d n L rate T ⟨0, hd⟩ false (fun _ ↦ false) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let π : Equiv.Perm (Fin d) := Equiv.swap i₀ i
  let τ : Fin d → Bool := fun j ↦ if j = i then s else σ j
  let e : intLatticeGraph d ≃g intLatticeGraph d :=
    (intLatticeSwapCoordIso π).trans (intLatticeSignFlipIso τ)
  have he0 : e 0 = 0 := by simp [e, intLatticeSwapCoordIso_zero, intLatticeSignFlipIso_zero]
  have hedist (x y : Fin d → ℤ) : intLInfDist (e x) (e y) = intLInfDist x y := by
    simp [e, intLInfDist_signFlipIso, intLInfDist_swapCoordIso]
  have hmp := measurePreserving_comapGraphicalSample (f := (e : (Fin d → ℤ) → Fin d → ℤ))
    e.injective
  have hface (z : Fin d → ℤ) :
      z ∈ sideHalfFaces d n L i₀ false (fun _ ↦ false) ↔ e z ∈ sideHalfFaces d n L i s σ := by
    have hbox : z ∈ boxSideFaces d n L ↔ e z ∈ boxSideFaces d n L := by
      simp only [mem_boxSideFaces]
      constructor
      · rintro ⟨k, hk, hrest⟩
        refine ⟨π k, ?_, fun j hj ↦ ?_⟩
        · have hτ : (e z (π k)).natAbs = (z k).natAbs := by
            simp only [e, RelIso.trans_apply, intLatticeSignFlipIso_apply,
              intLatticeSwapCoordIso_apply, Equiv.symm_apply_apply]
            cases τ (π k) <;> simp
          rw [hτ, hk]
        · have hne : π.symm j ≠ k := fun h ↦ hj (by rw [← h, Equiv.apply_symm_apply])
          have hτ : (e z j).natAbs = (z (π.symm j)).natAbs := by
            simp only [e, RelIso.trans_apply, intLatticeSignFlipIso_apply,
              intLatticeSwapCoordIso_apply]
            cases τ j <;> simp
          rw [hτ]
          exact hrest (π.symm j) hne
      · rintro ⟨k, hk, hrest⟩
        refine ⟨π.symm k, ?_, fun j hj ↦ ?_⟩
        · have hτ : (e z k).natAbs = (z (π.symm k)).natAbs := by
            simp only [e, RelIso.trans_apply, intLatticeSignFlipIso_apply,
              intLatticeSwapCoordIso_apply]
            cases τ k <;> simp
          rw [← hτ, hk]
        · have hne : π j ≠ k := fun h ↦ hj (by rw [← h, Equiv.symm_apply_apply])
          have hτ : (e z (π j)).natAbs = (z j).natAbs := by
            simp only [e, RelIso.trans_apply, intLatticeSignFlipIso_apply,
              intLatticeSwapCoordIso_apply, Equiv.symm_apply_apply]
            cases τ (π j) <;> simp
          rw [← hτ]
          exact hrest (π j) hne
    simp only [sideHalfFaces, Finset.mem_filter, Bool.false_eq_true, ↓reduceIte]
    rw [hbox]
    refine and_congr_right fun _ ↦ and_congr ?_ ?_
    · have hi_eq : e z i = if s then -z i₀ else z i₀ := by
        simp [e, τ, π]
      rw [hi_eq]
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte, neg_inj]
    · constructor
      · intro h j hj
        have hne : π.symm j ≠ i₀ := fun h0 ↦ hj (by simpa [π] using congrArg π h0)
        have hj_eq : e z j = if σ j then -z (π.symm j) else z (π.symm j) := by
          simp [e, τ, hj]
        rw [hj_eq]
        have h0 := h (π.symm j) hne
        cases σ j <;> simp [h0]
      · intro h j hj
        have hne : π j ≠ i := fun h0 ↦ hj (by rw [← Equiv.symm_apply_apply π j, h0]; simp [π])
        have hj_eq : e z (π j) = if σ (π j) then -z j else z j := by
          simp [e, τ, hne]
        have h0 := h (π j) hne
        rw [hj_eq] at h0
        cases hσ : σ (π j) <;> simp [hσ] at h0 <;> linarith
  have hpre : comapGraphicalSample e ⁻¹'
        boxSideHalfEvent d n L rate T i₀ false (fun _ ↦ false) =
      boxSideHalfEvent d n L rate T i s σ := by
    ext ω
    simp only [Set.mem_preimage, boxSideHalfEvent, Set.mem_ofPred_eq]
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨z, hz, hsub⟩
      exact ⟨e z, (hface z).mp hz,
        (boxSubgraph_iso_infectedSet e he0 hedist ω rate ((k : ℝ) + 2) z).mp hsub⟩
    · rintro ⟨w, hw, hsub⟩
      refine ⟨e.symm w, (hface (e.symm w)).mpr (by simpa using hw), ?_⟩
      exact (boxSubgraph_iso_infectedSet e he0 hedist ω rate ((k : ℝ) + 2) (e.symm w)).mpr
        (by simpa using hsub)
  rw [boxSideHalfProb, boxSideHalfProb, measureReal_def, measureReal_def,
    ← hmp.measure_preimage
      (measurableSet_boxSideHalfEvent d n L rate T i₀ false (fun _ ↦ false) |>.nullMeasurableSet),
    hpre]

private lemma one_sub_boxTopOrthProb_pow_le (d n L : ℕ) {rate T : ℝ} (hr : 0 ≤ rate) (hT : 0 ≤ T)
    (σ₀ : Fin d → Bool) :
    (1 - boxTopOrthProb d n L rate T σ₀) ^ (2 ^ d) ≤ 1 - boxTopProb d n L rate T := by
  classical
  let R := L + 2 * n + 1
  have hnR : n ≤ R := by omega
  let B := intLInfBall (0 : Fin d → ℤ) R
  let H := (intLatticeGraph d).induce (B : Set (Fin d → ℤ))
  let P (σ : Fin d → Bool) (x : Fin ([T] : List ℝ).length → Finset ↥(B : Set (Fin d → ℤ))) :
      Prop :=
    ∃ z, ∃ hz : z ∈ topOrthantFaces d L σ, ∀ v (hv : v ∈ intLInfBall z n),
      ⟨v, Finset.mem_coe.mpr (intLInfBall_subset_bigBall_of_mem_ball
        (topOrthantFaces_subset hz) hv)⟩ ∈ x 0
  have hP_mono : ∀ σ ∈ (Finset.univ : Finset (Fin d → Bool)),
      ∀ ⦃x y⦄, x ≤ y → P σ x → P σ y := by
    rintro σ _ x y hxy ⟨z, hz, hv⟩
    exact ⟨z, hz, fun v hv' ↦ hxy 0 (hv v hv')⟩
  have hΔs : ∀ Δ ∈ ([T] : List ℝ), 0 ≤ Δ := fun Δ hΔ ↦ by
    simp only [List.mem_singleton] at hΔ; exact hΔ ▸ hT
  have hfkg := prod_one_sub_le_contactMultiExpect_prod_compl H rate [T] hΔs
    (Finset.univ : Finset (Fin d → Bool)) P hP_mono (boxInducedInit hnR)
  have hct : cumulativeTimes [T] 0 = T := by simp [cumulativeTimes_cons]
  have hiff (σ : Fin d → Bool) (ω : ContactGraphicalSample (Fin d → ℤ)) :
      P σ (fun i ↦ boxInducedInfected n R rate (cumulativeTimes [T] i) ω) ↔
        ω ∈ boxTopOrthEvent d n L rate T σ := by
    dsimp only [P, boxTopOrthEvent, Set.mem_ofPred_eq]
    refine exists_congr fun z ↦
      ⟨fun ⟨hz, h⟩ ↦ ⟨hz, fun v hv ↦ ?_⟩, fun ⟨hz, h⟩ ↦ ⟨hz, fun v hv ↦ ?_⟩⟩
    · have hm := h v (Finset.mem_coe.mp hv); rwa [hct, mem_boxInducedInfected] at hm
    · rw [hct, mem_boxInducedInfected]; exact h (Finset.mem_coe.mpr hv)
  have hE_each (σ : Fin d → Bool) :
      contactMultiExpect H rate [T] (fun x ↦ if P σ x then (0 : ℝ) else 1) (boxInducedInit hnR) =
        1 - boxTopOrthProb d n L rate T σ₀ := by
    have hfun : (fun x ↦ if P σ x then (0 : ℝ) else 1) =
        fun x ↦ if ¬ P σ x then (1 : ℝ) else 0 := by
      funext x; by_cases h : P σ x <;> simp [h]
    rw [hfun, boxMultiExpect_indicator_eq_measureReal hnR hr [T] hΔs (fun x ↦ ¬ P σ x)]
    have hset : {ω | ¬ P σ (fun i ↦ boxInducedInfected n R rate (cumulativeTimes [T] i) ω)} =
        (boxTopOrthEvent d n L rate T σ)ᶜ := by ext ω; exact not_congr (hiff σ ω)
    rw [hset, probReal_compl_eq_one_sub (measurableSet_boxTopOrthEvent d n L rate T σ)]
    change 1 - boxTopOrthProb d n L rate T σ = 1 - boxTopOrthProb d n L rate T σ₀
    rw [boxTopOrthProb_eq d n L rate T σ, boxTopOrthProb_eq d n L rate T σ₀]
  have hE_all :
      contactMultiExpect H rate [T]
        (fun x ↦ if ∀ σ ∈ (Finset.univ : Finset (Fin d → Bool)), ¬ P σ x then (1 : ℝ) else 0)
        (boxInducedInit hnR) = 1 - boxTopProb d n L rate T := by
    rw [boxMultiExpect_indicator_eq_measureReal hnR hr [T] hΔs]
    have hset : {ω | ∀ σ ∈ (Finset.univ : Finset (Fin d → Bool)),
        ¬ P σ (fun i ↦ boxInducedInfected n R rate (cumulativeTimes [T] i) ω)} =
        (boxTopEvent d n L rate T)ᶜ := by
      ext ω
      simp only [Finset.mem_univ, forall_true_left, hiff, Set.mem_compl_iff, mem_boxTopEvent,
        boxTopOrthEvent, Set.mem_ofPred_eq]
      constructor
      · rintro hall ⟨z, hz, hsub⟩
        let σ : Fin d → Bool := fun j ↦ decide (z j < 0)
        have hzσ : z ∈ topOrthantFaces d L σ := Finset.mem_filter.mpr ⟨hz, fun j ↦ by
          by_cases hlt : z j < 0 <;> simp [σ, hlt] <;> omega⟩
        exact hall σ ⟨z, hzσ, hsub⟩
      · rintro hnot σ ⟨z, hz, hsub⟩
        exact hnot ⟨z, topOrthantFaces_subset hz, hsub⟩
    rw [hset, probReal_compl_eq_one_sub (measurableSet_boxTopEvent d n L rate T), boxTopProb_def]
  calc (1 - boxTopOrthProb d n L rate T σ₀) ^ (2 ^ d)
      = ∏ σ ∈ (Finset.univ : Finset (Fin d → Bool)),
          contactMultiExpect H rate [T] (fun x ↦ if P σ x then (0 : ℝ) else 1)
            (boxInducedInit hnR) := by
        rw [Finset.prod_congr rfl fun σ _ ↦ hE_each σ, Finset.prod_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    _ ≤ contactMultiExpect H rate [T]
          (fun x ↦ if ∀ σ ∈ (Finset.univ : Finset (Fin d → Bool)), ¬ P σ x then (1 : ℝ) else 0)
          (boxInducedInit hnR) := by convert hfkg
    _ = 1 - boxTopProb d n L rate T := hE_all

private lemma one_sub_boxSideHalfProb_pow_le {d : ℕ} (hd : 1 ≤ d) (n L : ℕ) {rate T : ℝ}
    (hr : 0 ≤ rate) (i₀ : Fin d) (s₀ : Bool) (σ₀ : Fin d → Bool) :
    (1 - boxSideHalfProb d n L rate T i₀ s₀ σ₀) ^ (d * 2 * 2 ^ d) ≤
      1 - boxSideProb d n L rate T := by
  classical
  let R := L + 2 * n + 1
  have hnR : n ≤ R := by omega
  let B := intLInfBall (0 : Fin d → ℤ) R
  let H := (intLatticeGraph d).induce (B : Set (Fin d → ℤ))
  let ts : Finset ℝ := (Finset.range ⌈T⌉₊).image fun k : ℕ ↦ (k : ℝ) + 2
  let l : List ℝ := ts.sort (· ≤ ·)
  let Δs : List ℝ := diffsFrom 0 l
  have hΔs_nn : ∀ Δ ∈ Δs, 0 ≤ Δ := diffsFrom_nonneg (ts.pairwise_sort (· ≤ ·)) fun t ht ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort (· ≤ ·)).mp ht); positivity
  have hiSide_ex (k : ℕ) (hk : k ∈ Finset.range ⌈T⌉₊) :
      ∃ idx : Fin Δs.length, cumulativeTimes Δs idx = (k : ℝ) + 2 := by
    have hmem : (k : ℝ) + 2 ∈ ts := Finset.mem_image_of_mem (fun j : ℕ ↦ (j : ℝ) + 2) hk
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hmem)
    have hidx' : idx < Δs.length := by dsimp only [Δs]; rw [diffsFrom_length]; exact hidx
    refine ⟨⟨idx, hidx'⟩, ?_⟩
    simpa only [zero_add] using (add_cumulativeTimes_diffsFrom 0 l ⟨idx, hidx'⟩).trans heq
  choose iSide hiSide using hiSide_ex
  let ι := Fin d × Bool × (Fin d → Bool)
  let P (a : ι) (x : Fin Δs.length → Finset ↥(B : Set (Fin d → ℤ))) : Prop :=
    ∃ k, ∃ hk : k ∈ Finset.range ⌈T⌉₊, ∃ z, ∃ hz : z ∈ sideHalfFaces d n L a.1 a.2.1 a.2.2,
      ∀ v (hv : v ∈ intLInfBall z n),
        ⟨v, Finset.mem_coe.mpr (intLInfBall_subset_bigBall_of_mem_boxSideFaces
          (sideHalfFaces_subset hz) hv)⟩ ∈ x (iSide k hk)
  have hP_mono : ∀ a ∈ (Finset.univ : Finset ι), ∀ ⦃x y⦄, x ≤ y → P a x → P a y := by
    rintro a _ x y hxy ⟨k, hk, z, hz, hv⟩
    exact ⟨k, hk, z, hz, fun v hv' ↦ hxy (iSide k hk) (hv v hv')⟩
  have hfkg := prod_one_sub_le_contactMultiExpect_prod_compl H rate Δs hΔs_nn
    (Finset.univ : Finset ι) P hP_mono (boxInducedInit hnR)
  have hiff (a : ι) (ω : ContactGraphicalSample (Fin d → ℤ)) :
      P a (fun idx ↦ boxInducedInfected n R rate (cumulativeTimes Δs idx) ω) ↔
        ω ∈ boxSideHalfEvent d n L rate T a.1 a.2.1 a.2.2 := by
    dsimp only [P, boxSideHalfEvent, Set.mem_ofPred_eq]
    refine exists_congr fun k ↦
      ⟨fun ⟨hk, z, hz, h⟩ ↦ ⟨hk, z, hz, fun v hv ↦ ?_⟩,
       fun ⟨hk, z, hz, h⟩ ↦ ⟨hk, z, hz, fun v hv ↦ ?_⟩⟩
    · have hm := h v (Finset.mem_coe.mp hv); rwa [hiSide k hk, mem_boxInducedInfected] at hm
    · rw [hiSide k hk, mem_boxInducedInfected]; exact h (Finset.mem_coe.mpr hv)
  have hE_each (a : ι) :
      contactMultiExpect H rate Δs (fun x ↦ if P a x then (0 : ℝ) else 1) (boxInducedInit hnR) =
        1 - boxSideHalfProb d n L rate T i₀ s₀ σ₀ := by
    have hfun : (fun x ↦ if P a x then (0 : ℝ) else 1) =
        fun x ↦ if ¬ P a x then (1 : ℝ) else 0 := by
      funext x; by_cases h : P a x <;> simp [h]
    rw [hfun, boxMultiExpect_indicator_eq_measureReal hnR hr Δs hΔs_nn (fun x ↦ ¬ P a x)]
    have hset : {ω | ¬ P a (fun idx ↦ boxInducedInfected n R rate (cumulativeTimes Δs idx) ω)} =
        (boxSideHalfEvent d n L rate T a.1 a.2.1 a.2.2)ᶜ := by ext ω; exact not_congr (hiff a ω)
    rw [hset,
      probReal_compl_eq_one_sub (measurableSet_boxSideHalfEvent d n L rate T a.1 a.2.1 a.2.2)]
    change 1 - boxSideHalfProb d n L rate T a.1 a.2.1 a.2.2 =
      1 - boxSideHalfProb d n L rate T i₀ s₀ σ₀
    rw [boxSideHalfProb_eq hd n L rate T a.1 a.2.1 a.2.2,
      boxSideHalfProb_eq hd n L rate T i₀ s₀ σ₀]
  have hE_all :
      contactMultiExpect H rate Δs
        (fun x ↦ if ∀ a ∈ (Finset.univ : Finset ι), ¬ P a x then (1 : ℝ) else 0)
        (boxInducedInit hnR) = 1 - boxSideProb d n L rate T := by
    have hme := boxMultiExpect_indicator_eq_measureReal hnR hr Δs hΔs_nn
      (fun x ↦ ∀ a ∈ (Finset.univ : Finset ι), ¬ P a x)
    refine (congrArg (fun f ↦ contactMultiExpect H rate Δs f (boxInducedInit hnR))
      (funext fun x ↦ by
        by_cases h : ∀ a ∈ (Finset.univ : Finset ι), ¬ P a x <;> simp [h])).trans (hme.trans ?_)
    have hset : {ω | ∀ a ∈ (Finset.univ : Finset ι),
        ¬ P a (fun idx ↦ boxInducedInfected n R rate (cumulativeTimes Δs idx) ω)} =
        (boxSideEvent d n L rate T)ᶜ := by
      ext ω
      simp only [Finset.mem_univ, forall_true_left, hiff, Set.mem_compl_iff, mem_boxSideEvent,
        boxSideHalfEvent, Set.mem_ofPred_eq]
      constructor
      · rintro hall ⟨k, hk, z, hz, hsub⟩
        obtain ⟨i, hi, _⟩ := mem_boxSideFaces.mp hz
        let s : Bool := decide (z i < 0)
        let σ : Fin d → Bool := fun j ↦ decide (z j < 0)
        have hza : z ∈ sideHalfFaces d n L i s σ := by
          refine Finset.mem_filter.mpr ⟨hz, ?_, fun j _ ↦ ?_⟩
          · by_cases hlt : z i < 0 <;> simp [s, hlt] <;> omega
          · by_cases hlt : z j < 0 <;> simp [σ, hlt] <;> omega
        exact hall (i, s, σ) ⟨k, hk, z, hza, hsub⟩
      · rintro hnot ⟨i, s, σ⟩ ⟨k, hk, z, hz, hsub⟩
        exact hnot ⟨k, hk, z, sideHalfFaces_subset hz, hsub⟩
    rw [hset, probReal_compl_eq_one_sub (measurableSet_boxSideEvent d n L rate T), boxSideProb_def]
  calc (1 - boxSideHalfProb d n L rate T i₀ s₀ σ₀) ^ (d * 2 * 2 ^ d)
      = ∏ a ∈ (Finset.univ : Finset ι),
          contactMultiExpect H rate Δs (fun x ↦ if P a x then (0 : ℝ) else 1)
            (boxInducedInit hnR) := by
        rw [Finset.prod_congr rfl fun a _ ↦ hE_each a, Finset.prod_const, Finset.card_univ,
          Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← mul_assoc]
    _ ≤ contactMultiExpect H rate Δs
          (fun x ↦ if ∀ a ∈ (Finset.univ : Finset ι), ¬ P a x then (1 : ℝ) else 0)
          (boxInducedInit hnR) := by convert hfkg
    _ = 1 - boxSideProb d n L rate T := hE_all

private lemma continuous_boxTopOrthProb_on_Ici (d n L : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (σ : Fin d → Bool) :
    ContinuousOn (fun r : ℝ ↦ boxTopOrthProb d n L r T σ) (Set.Ici 0) := by
  classical
  let R := L + 2 * n + 1
  have hnR : n ≤ R := by omega
  let B := intLInfBall (0 : Fin d → ℤ) R
  let H := (intLatticeGraph d).induce (B : Set (Fin d → ℤ))
  let P (x : Fin ([T] : List ℝ).length → Finset ↥(B : Set (Fin d → ℤ))) : Prop :=
    ∃ z, ∃ hz : z ∈ topOrthantFaces d L σ, ∀ v (hv : v ∈ intLInfBall z n),
      ⟨v, Finset.mem_coe.mpr (intLInfBall_subset_bigBall_of_mem_ball
        (topOrthantFaces_subset hz) hv)⟩ ∈ x 0
  have hcont := continuous_contactMultiExpect_rate H [T]
    (fun x ↦ if P x then (1 : ℝ) else 0) (boxInducedInit hnR)
  refine hcont.continuousOn.congr fun r hr ↦ ?_
  have hΔs : ∀ Δ ∈ ([T] : List ℝ), 0 ≤ Δ := fun Δ hΔ ↦ by
    simp only [List.mem_singleton] at hΔ; exact hΔ ▸ hT
  change boxTopOrthProb d n L r T σ =
    contactMultiExpect H r [T] (fun x ↦ if P x then (1 : ℝ) else 0) (boxInducedInit hnR)
  rw [boxMultiExpect_indicator_eq_measureReal hnR hr [T] hΔs P, boxTopOrthProb]
  congr 1; ext ω
  have hct : cumulativeTimes [T] 0 = T := by simp [cumulativeTimes_cons]
  dsimp only [boxTopOrthEvent, Set.mem_ofPred_eq, P]
  refine exists_congr fun z ↦
    ⟨fun ⟨hz, h⟩ ↦ ⟨hz, fun v hv ↦ ?_⟩, fun ⟨hz, h⟩ ↦ ⟨hz, fun v hv ↦ ?_⟩⟩
  · rw [hct, mem_boxInducedInfected]; exact h (Finset.mem_coe.mpr hv)
  · have hm := h v (Finset.mem_coe.mp hv); rwa [hct, mem_boxInducedInfected] at hm

private lemma continuous_boxSideHalfProb_on_Ici (d n L : ℕ) (T : ℝ) (i : Fin d) (s : Bool)
    (σ : Fin d → Bool) :
    ContinuousOn (fun r : ℝ ↦ boxSideHalfProb d n L r T i s σ) (Set.Ici 0) := by
  classical
  let R := L + 2 * n + 1
  have hnR : n ≤ R := by omega
  let B := intLInfBall (0 : Fin d → ℤ) R
  let H := (intLatticeGraph d).induce (B : Set (Fin d → ℤ))
  let ts : Finset ℝ := (Finset.range ⌈T⌉₊).image fun k : ℕ ↦ (k : ℝ) + 2
  let l : List ℝ := ts.sort (· ≤ ·)
  let Δs : List ℝ := diffsFrom 0 l
  have hΔs_nn : ∀ Δ ∈ Δs, 0 ≤ Δ := diffsFrom_nonneg (ts.pairwise_sort (· ≤ ·)) fun t ht ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort (· ≤ ·)).mp ht); positivity
  have hiSide_ex (k : ℕ) (hk : k ∈ Finset.range ⌈T⌉₊) :
      ∃ idx : Fin Δs.length, cumulativeTimes Δs idx = (k : ℝ) + 2 := by
    have hmem : (k : ℝ) + 2 ∈ ts := Finset.mem_image_of_mem (fun j : ℕ ↦ (j : ℝ) + 2) hk
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hmem)
    have hidx' : idx < Δs.length := by dsimp only [Δs]; rw [diffsFrom_length]; exact hidx
    refine ⟨⟨idx, hidx'⟩, ?_⟩
    simpa only [zero_add] using (add_cumulativeTimes_diffsFrom 0 l ⟨idx, hidx'⟩).trans heq
  choose iSide hiSide using hiSide_ex
  let P (x : Fin Δs.length → Finset ↥(B : Set (Fin d → ℤ))) : Prop :=
    ∃ k, ∃ hk : k ∈ Finset.range ⌈T⌉₊, ∃ z, ∃ hz : z ∈ sideHalfFaces d n L i s σ,
      ∀ v (hv : v ∈ intLInfBall z n),
        ⟨v, Finset.mem_coe.mpr (intLInfBall_subset_bigBall_of_mem_boxSideFaces
          (sideHalfFaces_subset hz) hv)⟩ ∈ x (iSide k hk)
  have hcont := continuous_contactMultiExpect_rate H Δs
    (fun x ↦ if P x then (1 : ℝ) else 0) (boxInducedInit hnR)
  refine hcont.continuousOn.congr fun r hr ↦ ?_
  change boxSideHalfProb d n L r T i s σ =
    contactMultiExpect H r Δs (fun x ↦ if P x then (1 : ℝ) else 0) (boxInducedInit hnR)
  rw [boxMultiExpect_indicator_eq_measureReal hnR hr Δs hΔs_nn P, boxSideHalfProb]
  congr 1; ext ω
  dsimp only [boxSideHalfEvent, Set.mem_ofPred_eq, P]
  refine exists_congr fun k ↦
    ⟨fun ⟨hk, z, hz, h⟩ ↦ ⟨hk, z, hz, fun v hv ↦ ?_⟩,
     fun ⟨hk, z, hz, h⟩ ↦ ⟨hk, z, hz, fun v hv ↦ ?_⟩⟩
  · rw [hiSide k hk, mem_boxInducedInfected]; exact h (Finset.mem_coe.mpr hv)
  · have hm := h v (Finset.mem_coe.mp hv); rwa [hiSide k hk, mem_boxInducedInfected] at hm

end SymmetrySplitting

/-! ### Translation Embeddings and General Discrete-Time Markov Chaining -/

section MarkovChaining

/-- Translation by `w` embeds `boxSubgraph d R₁` into `boxSubgraph d R₂` whenever
`intLInfDist 0 w + R₁ ≤ R₂`. -/
def translateBoxHom {d R₁ R₂ : ℕ} (w : Fin d → ℤ) (hw : intLInfDist 0 w + R₁ ≤ R₂) :
    boxSubgraph d R₁ →g boxSubgraph d R₂ where
  toFun x := x + w
  map_rel' {u v} huv := by
    obtain ⟨hu, hv, hadj⟩ := huv
    have hu' : u + w ∈ intLInfBall (0 : Fin d → ℤ) R₂ := by
      rw [mem_intLInfBall] at hu ⊢
      have hsub : intLInfDist w (u + w) = intLInfDist 0 u := by
        simpa [zero_add] using intLInfDist_add_right (0 : Fin d → ℤ) u w
      exact (intLInfDist_triangle 0 w (u + w)).trans (by omega)
    have hv' : v + w ∈ intLInfBall (0 : Fin d → ℤ) R₂ := by
      rw [mem_intLInfBall] at hv ⊢
      have hsub : intLInfDist w (v + w) = intLInfDist 0 v := by
        simpa [zero_add] using intLInfDist_add_right (0 : Fin d → ℤ) v w
      exact (intLInfDist_triangle 0 w (v + w)).trans (by omega)
    exact ⟨hu', hv', (intLatticeTranslateIso w).map_rel_iff.mpr hadj⟩

/-- Pulling back a `boxSubgraph d R₁` infection event by `intLatticeTranslateIso w` transports
infected balls from `B(0, n) → B(z, n)` to `B(w, n) → B(w + z, n)` inside `boxSubgraph d R₂`. -/
theorem translateBoxHom_infectedSet_subset {d n R₁ R₂ : ℕ} {w z : Fin d → ℤ}
    (hw : intLInfDist 0 w + R₁ ≤ R₂) {rate t : ℝ} {ω : ContactGraphicalSample (Fin d → ℤ)}
    (h : (intLInfBall z n : Set (Fin d → ℤ)) ⊆
      (canonicalHarrisEnv rate (comapGraphicalSample (intLatticeTranslateIso w) ω)).infectedSet
        (boxSubgraph d R₁) rate (intLInfBall (0 : Fin d → ℤ) n : Set _) t) :
    (intLInfBall (w + z) n : Set (Fin d → ℤ)) ⊆
      (canonicalHarrisEnv rate ω).infectedSet
        (boxSubgraph d R₂) rate (intLInfBall w n : Set _) t := by
  intro v hv
  have hv_mem : v - w ∈ intLInfBall z n := by
    rw [mem_intLInfBall]
    have h1 : intLInfDist z (v - w) = intLInfDist (w + z) v := by
      simpa [add_comm, sub_add_cancel] using (intLInfDist_add_right z (v - w) w).symm
    rw [h1]
    exact mem_intLInfBall.mp (Finset.mem_coe.mp hv)
  obtain ⟨u, hu, hp⟩ := (HarrisEnv.mem_infectedSet ..).mp (h (Finset.mem_coe.mpr hv_mem))
  have hcomap : canonicalHarrisEnv rate (comapGraphicalSample (intLatticeTranslateIso w) ω) =
      (canonicalHarrisEnv rate ω).comap (translateBoxHom w hw) :=
    canonicalHarrisEnv_comapGraphicalSample (intLatticeTranslateIso w) rate ω
  rw [hcomap] at hp
  have hp' := hp.map_hom (translateBoxHom w hw)
  have hu_mem : u + w ∈ intLInfBall w n := by
    rw [mem_intLInfBall]
    have hu' := mem_intLInfBall.mp (Finset.mem_coe.mp hu)
    simpa [zero_add] using (intLInfDist_add_right (0 : Fin d → ℤ) u w).trans_le hu'
  refine (HarrisEnv.mem_infectedSet ..).mpr ⟨u + w, Finset.mem_coe.mpr hu_mem, ?_⟩
  simpa [translateBoxHom, sub_add_cancel] using hp'

/-- Almost surely, vertex `u` has no recovery mark at time `0`. -/
theorem ae_not_mem_recoveries_zero {d : ℕ} (rate : ℝ) (u : Fin d → ℤ) :
    ∀ᵐ ω ∂(contactGraphicalMeasure (Fin d → ℤ)),
      0 ∉ (canonicalHarrisEnv rate ω).recoveries u := by
  have hmp : MeasurePreserving (fun ω : ContactGraphicalSample (Fin d → ℤ) ↦ ω (.inl u))
      (contactGraphicalMeasure (Fin d → ℤ)) poissonStreamMeasure :=
    ⟨measurable_pi_apply _, by rw [contactGraphicalMeasure_def, Measure.infinitePi_map_eval]⟩
  have h0 : ∀ᵐ w ∂poissonStreamMeasure, ∀ m : ℕ, streamArrival 1 m w ≠ 0 :=
    ae_all_iff.mpr fun m ↦ by
      rw [ae_iff]; push Not
      exact poissonStreamMeasure_streamArrival_eq_zero one_pos m 0
  filter_upwards [hmp.quasiMeasurePreserving.ae h0] with ω hω ⟨m, hm⟩
  exact hω m hm

/-- Multiplicative discrete-time Markov chaining lemma: if `E₁` asserts that some `n`-ball
centered in `W` is infected at some integer time `t ∈ T_set`, and from every `(t, w)` a future
event `F t w` of probability at least `p` implies `E₂`, then `ℙ(E₁) * p ≤ ℙ(E₂)`. -/
theorem boxSteer_chain_step_mul {d n : ℕ} (G : SimpleGraph (Fin d → ℤ)) {rate p : ℝ}
    (A : Set (Fin d → ℤ)) (T_set : Finset ℕ) (W : Finset (Fin d → ℤ))
    (F : ℕ → (Fin d → ℤ) → Set (ContactGraphicalSample (Fin d → ℤ)))
    (hF_meas : ∀ t ∈ T_set, ∀ w ∈ W, MeasurableSet (F t w))
    (hF_prob : ∀ t ∈ T_set, ∀ w ∈ W,
      p ≤ (contactGraphicalMeasure (Fin d → ℤ)).real (F t w))
    (E₂ : Set (ContactGraphicalSample (Fin d → ℤ)))
    (hstep : ∀ t ∈ T_set, ∀ w ∈ W,
      ∀ᵐ ω ∂(contactGraphicalMeasure (Fin d → ℤ)),
        (intLInfBall w n : Set (Fin d → ℤ)) ⊆
          (canonicalHarrisEnv rate ω).infectedSet G rate A (t : ℝ) →
        bgmeShiftSample rate (t : ℝ) ω ∈ F t w → ω ∈ E₂) :
    (contactGraphicalMeasure (Fin d → ℤ)).real
        {ω | ∃ t ∈ T_set, ∃ w ∈ W, (intLInfBall w n : Set (Fin d → ℤ)) ⊆
          (canonicalHarrisEnv rate ω).infectedSet G rate A (t : ℝ)} * p ≤
      (contactGraphicalMeasure (Fin d → ℤ)).real E₂ := by
  classical
  let μ := contactGraphicalMeasure (Fin d → ℤ)
  let Good (t : ℕ) (w : Fin d → ℤ) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    {ω | (intLInfBall w n : Set (Fin d → ℤ)) ⊆
      (canonicalHarrisEnv rate ω).infectedSet G rate A (t : ℝ)}
  have hGood_meas (t : ℕ) (w : Fin d → ℤ) : MeasurableSet (Good t w) := by
    have heq : Good t w = ⋂ v ∈ (intLInfBall w n : Set (Fin d → ℤ)),
        {ω | v ∈ (canonicalHarrisEnv rate ω).infectedSet G rate A (t : ℝ)} := by
      ext ω; simp [Good, Set.subset_def]
    rw [heq]
    exact MeasurableSet.biInter (Finset.countable_toSet (intLInfBall w n)) fun v _ ↦
      measurableSet_mem_infectedSet G rate A v measurable_const
  let L_W : List (Fin d → ℤ) := W.toList
  have hLW_mem (j : Fin L_W.length) : L_W[j] ∈ W := Finset.mem_toList.mp (List.getElem_mem j.2)
  let RawSlice (t : ℕ) (j : Fin L_W.length) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    Good t L_W[j] ∩
      (⋂ s ∈ (T_set.filter (· < t) : Set ℕ), ⋂ w ∈ (W : Set (Fin d → ℤ)), (Good s w)ᶜ) ∩
      (⋂ j' ∈ ((Finset.univ.filter (· < j) : Finset (Fin L_W.length)) : Set (Fin L_W.length)),
        (Good t L_W[j'])ᶜ)
  have hRaw_meas (t : ℕ) (j : Fin L_W.length) : MeasurableSet (RawSlice t j) :=
    ((hGood_meas t _).inter
      (MeasurableSet.biInter (Finset.countable_toSet (T_set.filter (· < t))) fun s _ ↦
        MeasurableSet.biInter (Finset.countable_toSet W) fun w _ ↦ (hGood_meas s w).compl)).inter
      (MeasurableSet.biInter (Finset.countable_toSet (Finset.univ.filter (· < j))) fun j' _ ↦
        (hGood_meas t _).compl)
  let Slice (t : ℕ) (j : Fin L_W.length) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    pastTruncSample rate (t : ℝ) ⁻¹' RawSlice t j
  let P_idx : Finset (ℕ × Fin L_W.length) := T_set ×ˢ Finset.univ
  have hdisj_raw : (P_idx : Set (ℕ × Fin L_W.length)).PairwiseDisjoint
      (fun p ↦ RawSlice p.1 p.2) := by
    intro p₁ hp₁ p₂ hp₂ hne
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ ?_
    have ht₁ : p₁.1 ∈ T_set := (Finset.mem_product.mp (Finset.mem_coe.mp hp₁)).1
    have ht₂ : p₂.1 ∈ T_set := (Finset.mem_product.mp (Finset.mem_coe.mp hp₂)).1
    rcases lt_trichotomy p₁.1 p₂.1 with hlt | heq | hgt
    · exact (Set.mem_iInter₂.mp ((Set.mem_iInter₂.mp h2.1.2) p₁.1
        (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨ht₁, hlt⟩)))) L_W[p₁.2]
        (Finset.mem_coe.mpr (hLW_mem p₁.2)) h1.1.1
    · rcases lt_or_gt_of_ne (fun h ↦ hne (Prod.ext heq h)) with hlt | hgt
      · exact (Set.mem_iInter₂.mp h2.2) p₁.2
          (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)) (heq ▸ h1.1.1)
      · exact (Set.mem_iInter₂.mp h1.2) p₂.2
          (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩))
          (heq.symm ▸ h2.1.1)
    · exact (Set.mem_iInter₂.mp ((Set.mem_iInter₂.mp h1.1.2) p₂.1
        (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨ht₂, hgt⟩)))) L_W[p₂.2]
        (Finset.mem_coe.mpr (hLW_mem p₂.2)) h2.1.1
  let E₁ : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    {ω | ∃ t ∈ T_set, ∃ w ∈ W, (intLInfBall w n : Set (Fin d → ℤ)) ⊆
      (canonicalHarrisEnv rate ω).infectedSet G rate A (t : ℝ)}
  have hE₁_eq : E₁ = ⋃ p ∈ P_idx, RawSlice p.1 p.2 := by
    ext ω
    simp only [E₁, Set.mem_iUnion, Finset.mem_product, Finset.mem_univ, and_true, P_idx,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, w, hw, hsub⟩
      let S_t : Finset ℕ := T_set.filter fun s ↦ ∃ u ∈ W, ω ∈ Good s u
      have hSt_ne : S_t.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht, w, hw, hsub⟩⟩
      let t₀ : ℕ := S_t.min' hSt_ne
      have ht₀_mem := Finset.mem_filter.mp (Finset.min'_mem S_t hSt_ne)
      obtain ⟨w₀, hw₀, hsub₀⟩ := ht₀_mem.2
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hw₀)
      let S_j : Finset (Fin L_W.length) := Finset.univ.filter fun j ↦ ω ∈ Good t₀ L_W[j]
      have hSj_ne : S_j.Nonempty :=
        ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [L_W, hget] using hsub₀⟩⟩
      let j₀ : Fin L_W.length := S_j.min' hSj_ne
      have hj₀_mem := Finset.mem_filter.mp (Finset.min'_mem S_j hSj_ne)
      refine ⟨(t₀, j₀), ht₀_mem.1, ⟨hj₀_mem.2, ?_⟩, ?_⟩
      · simp only [Set.mem_iInter, Finset.mem_coe, Finset.mem_filter, Set.mem_compl_iff]
        intro s ⟨hsT, hslt⟩ u hu hgood
        have hle : t₀ ≤ s := Finset.min'_le S_t s (Finset.mem_filter.mpr ⟨hsT, u, hu, hgood⟩)
        omega
      · simp only [Set.mem_iInter, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_compl_iff]
        intro j' hj'lt hgood
        have hle : j₀ ≤ j' :=
          Finset.min'_le S_j j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩)
        exact not_lt_of_ge hle hj'lt
    · rintro ⟨⟨t, j⟩, ht, ⟨hg, _⟩, _⟩
      exact ⟨t, ht, L_W[j], hLW_mem j, hg⟩
  have hsum_raw : ∑ p ∈ P_idx, μ.real (RawSlice p.1 p.2) = μ.real E₁ := by
    rw [hE₁_eq, measureReal_biUnion_finset hdisj_raw (fun p _ ↦ hRaw_meas p.1 p.2)]
  have hae_slice (q : ℕ × Fin L_W.length) : Slice q.1 q.2 =ᵐ[μ] RawSlice q.1 q.2 := by
    filter_upwards [ae_pastTruncSample_hasOpenPath_iff G rate (Nat.cast_nonneg q.1)] with ω hpast
    have hgood_iff {s : ℕ} (hs : s ≤ q.1) (w : Fin d → ℤ) :
        pastTruncSample rate (q.1 : ℝ) ω ∈ Good s w ↔ ω ∈ Good s w := by
      have hs_real : (s : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hs
      simp only [Good, Set.subset_def, Finset.mem_coe, HarrisEnv.mem_infectedSet, Set.mem_ofPred_eq]
      exact forall₂_congr fun v _ ↦ exists_congr fun u ↦ and_congr_right fun _ ↦ hpast hs_real
    change pastTruncSample rate (q.1 : ℝ) ω ∈ RawSlice q.1 q.2 ↔ ω ∈ RawSlice q.1 q.2
    simp only [RawSlice, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_coe, Finset.mem_filter,
      Set.mem_compl_iff, Finset.mem_univ, true_and]
    refine and_congr (and_congr (hgood_iff le_rfl _) ?_) ?_
    · exact forall₂_congr fun s hs ↦ forall₂_congr fun w _ ↦ not_congr (hgood_iff hs.2.le w)
    · exact forall₂_congr fun j' _ ↦ not_congr (hgood_iff le_rfl _)
  let Hit (q : ℕ × Fin L_W.length) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    RawSlice q.1 q.2 ∩ bgmeShiftSample rate (q.1 : ℝ) ⁻¹' F q.1 L_W[q.2]
  have hHit_meas (q : ℕ × Fin L_W.length) (hq : q ∈ P_idx) : MeasurableSet (Hit q) :=
    (hRaw_meas q.1 q.2).inter
      ((bgasurable_timeShiftSample rate (q.1 : ℝ))
        (hF_meas q.1 (Finset.mem_product.mp hq).1 L_W[q.2] (hLW_mem q.2)))
  have hHit_disj : (P_idx : Set (ℕ × Fin L_W.length)).PairwiseDisjoint Hit :=
    fun p₁ hp₁ p₂ hp₂ hne ↦ (hdisj_raw hp₁ hp₂ hne).mono Set.inter_subset_left Set.inter_subset_left
  have hHit_prob (q : ℕ × Fin L_W.length) (hq : q ∈ P_idx) :
      μ.real (RawSlice q.1 q.2) * p ≤ μ.real (Hit q) := by
    have ht : q.1 ∈ T_set := (Finset.mem_product.mp hq).1
    have hw : L_W[q.2] ∈ W := hLW_mem q.2
    have hae_eq : Hit q =ᵐ[μ] Slice q.1 q.2 ∩ bgmeShiftSample rate (q.1 : ℝ) ⁻¹' F q.1 L_W[q.2] :=
      (hae_slice q).symm.inter EventuallyEqSet.rfl
    have hslice_eq : μ (pastTruncSample rate (q.1 : ℝ) ⁻¹' RawSlice q.1 q.2) =
        μ (RawSlice q.1 q.2) := measure_congr (hae_slice q)
    rw [measureReal_def μ (Hit q), measure_congr hae_eq,
      (indepFun_pastTruncSample_timeShiftSample rate (q.1 : ℝ)).measure_inter_preimage_eq_mul
        (RawSlice q.1 q.2) (F q.1 L_W[q.2]) (hRaw_meas q.1 q.2) (hF_meas q.1 ht L_W[q.2] hw),
      hslice_eq,
      (bgasurePreserving_timeShiftSample rate (q.1 : ℝ)).measure_preimage
        (hF_meas q.1 ht L_W[q.2] hw).nullMeasurableSet,
      ENNReal.toReal_mul, ← measureReal_def μ (RawSlice q.1 q.2), ← measureReal_def]
    exact mul_le_mul_of_nonneg_left (hF_prob q.1 ht L_W[q.2] hw) measureReal_nonneg
  have hUnion_sub_ae : (⋃ q ∈ P_idx, Hit q) ≤ᵐ[μ] E₂ := by
    have hall : ∀ᵐ ω ∂μ, ∀ q ∈ P_idx, ω ∈ Hit q → ω ∈ E₂ := by
      refine (ae_ball_iff (Finset.countable_toSet P_idx)).mpr fun q hq ↦ ?_
      have ht : q.1 ∈ T_set := (Finset.mem_product.mp (Finset.mem_coe.mp hq)).1
      filter_upwards [hstep q.1 ht L_W[q.2] (hLW_mem q.2)] with ω hst ⟨hraw, hfut⟩
      exact hst hraw.1.1 hfut
    filter_upwards [hall] with ω hω hmem
    obtain ⟨q, hq, hhit⟩ := Set.mem_iUnion₂.mp hmem
    exact hω q hq hhit
  have hE₂_ge : ∑ q ∈ P_idx, μ.real (Hit q) ≤ μ.real E₂ := by
    rw [← measureReal_biUnion_finset hHit_disj hHit_meas]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hUnion_sub_ae)
  calc μ.real E₁ * p
      = ∑ q ∈ P_idx, μ.real (RawSlice q.1 q.2) * p := by rw [← hsum_raw, Finset.sum_mul]
    _ ≤ ∑ q ∈ P_idx, μ.real (Hit q) := Finset.sum_le_sum hHit_prob
    _ ≤ μ.real E₂ := hE₂_ge

/-- Additive discrete-time Markov chaining lemma: if `E₁` asserts that some `n`-ball centered in
`W` is infected at some integer time `t ∈ T_set`, and from every `(t, w)` a future event `F t w`
of probability at least `1 - ε` implies `E₂`, then `ℙ(E₁) - ε ≤ ℙ(E₂)`. -/
theorem boxSteer_chain_step {d n : ℕ} (G : SimpleGraph (Fin d → ℤ)) {rate ε : ℝ}
    (hε : 0 ≤ ε) (A : Set (Fin d → ℤ)) (T_set : Finset ℕ) (W : Finset (Fin d → ℤ))
    (F : ℕ → (Fin d → ℤ) → Set (ContactGraphicalSample (Fin d → ℤ)))
    (hF_meas : ∀ t ∈ T_set, ∀ w ∈ W, MeasurableSet (F t w))
    (hF_prob : ∀ t ∈ T_set, ∀ w ∈ W,
      1 - ε ≤ (contactGraphicalMeasure (Fin d → ℤ)).real (F t w))
    (E₂ : Set (ContactGraphicalSample (Fin d → ℤ)))
    (hstep : ∀ t ∈ T_set, ∀ w ∈ W,
      ∀ᵐ ω ∂(contactGraphicalMeasure (Fin d → ℤ)),
        (intLInfBall w n : Set (Fin d → ℤ)) ⊆
          (canonicalHarrisEnv rate ω).infectedSet G rate A (t : ℝ) →
        bgmeShiftSample rate (t : ℝ) ω ∈ F t w → ω ∈ E₂) :
    (contactGraphicalMeasure (Fin d → ℤ)).real
        {ω | ∃ t ∈ T_set, ∃ w ∈ W, (intLInfBall w n : Set (Fin d → ℤ)) ⊆
          (canonicalHarrisEnv rate ω).infectedSet G rate A (t : ℝ)} - ε ≤
      (contactGraphicalMeasure (Fin d → ℤ)).real E₂ := by
  have hmul := boxSteer_chain_step_mul (n := n) G A T_set W F hF_meas hF_prob E₂ hstep
  have hle1 : (contactGraphicalMeasure (Fin d → ℤ)).real
      {ω | ∃ t ∈ T_set, ∃ w ∈ W, (intLInfBall w n : Set (Fin d → ℤ)) ⊆
        (canonicalHarrisEnv rate ω).infectedSet G rate A (t : ℝ)} ≤ 1 := measureReal_le_one
  nlinarith

end MarkovChaining

/-! ### Stage-1 / Stage-2 Steering Arithmetic and Fixed-Time Block Renormalization -/

section FixedTimeBgBlockRenorm

private def stage1Pot {d : ℕ} (v w : Fin d → ℤ) (L : ℕ) : ℕ :=
  ∑ j : Fin d, ((w j - v j).natAbs - 1) / L

private lemma stage1Pot_eq_zero_iff {d : ℕ} {v w : Fin d → ℤ} {L : ℕ} (hL : 1 ≤ L) :
    stage1Pot v w L = 0 ↔ w ∈ intLInfBall v L := by
  rw [stage1Pot, Finset.sum_eq_zero_iff, mem_intLInfBall, intLInfDist_le_iff]
  refine forall_congr' fun j ↦ ?_
  have h1 : (v j - w j).natAbs = (w j - v j).natAbs := by omega
  rw [h1]
  simp only [Finset.mem_univ, true_implies, Nat.div_eq_zero_iff]
  constructor
  · rintro (h0 | hlt) <;> omega
  · intro hle; right; omega

private lemma stage1Pot_init_le {d : ℕ} {v y : Fin d → ℤ} {L : ℕ} (hL : 1 ≤ L)
    (hy : y ∈ intLInfBall (0 : Fin d → ℤ) L) (hv : v ∈ intLInfBall (0 : Fin d → ℤ) (4 * L)) :
    stage1Pot v y L ≤ 5 * d := by
  have hterm (j : Fin d) : ((y j - v j).natAbs - 1) / L ≤ 5 := by
    have hyj := intLInfDist_le_iff.mp (mem_intLInfBall.mp hy) j
    have hvj := intLInfDist_le_iff.mp (mem_intLInfBall.mp hv) j
    simp only [Pi.zero_apply, zero_sub, Int.natAbs_neg] at hyj hvj
    exact (Nat.div_le_div_right (by omega : (y j - v j).natAbs - 1 ≤ 5 * L)).trans_eq
      (Nat.mul_div_left 5 (by omega : 0 < L))
  calc stage1Pot v y L ≤ ∑ _j : Fin d, 5 := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = 5 * d := by simp [mul_comm]

private lemma stage1Pot_ne_zero_exists {d : ℕ} {v w : Fin d → ℤ} {L : ℕ} (hL : 1 ≤ L)
    (h0 : stage1Pot v w L ≠ 0) : ∃ i : Fin d, L < (w i - v i).natAbs := by
  by_contra hall; push Not at hall
  exact h0 ((stage1Pot_eq_zero_iff hL).mpr
    (mem_intLInfBall.mpr (intLInfDist_le_iff.mpr fun j ↦ by have := hall j; omega)))

private lemma stage1_sideStep_geometry {d n L : ℕ} (hL : 1 ≤ L) (hnL : n + 1 ≤ L)
    {v w z : Fin d → ℤ} (hv : v ∈ intLInfBall (0 : Fin d → ℤ) (4 * L))
    (hw : w ∈ intLInfBall (0 : Fin d → ℤ) (5 * L))
    {i : Fin d} (hi : L < (w i - v i).natAbs)
    (hz : z ∈ sideHalfFaces d n L i (decide (v i < w i)) (fun j ↦ decide (v j < w j))) :
    w + z ∈ intLInfBall (0 : Fin d → ℤ) (5 * L) ∧
      stage1Pot v (w + z) L + 1 ≤ stage1Pot v w L := by
  obtain ⟨hz_side, hzi, hz_rest⟩ := Finset.mem_filter.mp hz
  have hzj_le (j : Fin d) (hj : j ≠ i) : (z j).natAbs ≤ L := by
    obtain ⟨k, _, hrest⟩ := mem_boxSideFaces.mp hz_side
    by_cases hki : k = i
    · subst hki; exact hrest j hj
    · exfalso
      have h1 := hrest i (Ne.symm hki)
      have h2 : (z i).natAbs = L + n + 1 := by
        rw [hzi]; cases decide (v i < w i) <;> simp <;> omega
      omega
  have hcoord (j : Fin d) :
      ((w + z) j).natAbs ≤ 5 * L ∧
      (((w + z) j - v j).natAbs - 1) / L ≤ ((w j - v j).natAbs - 1) / L ∧
      (j = i → (((w + z) j - v j).natAbs - 1) / L + 1 ≤ ((w j - v j).natAbs - 1) / L) := by
    have hvj := intLInfDist_le_iff.mp (mem_intLInfBall.mp hv) j
    have hwj := intLInfDist_le_iff.mp (mem_intLInfBall.mp hw) j
    simp only [Pi.zero_apply, zero_sub, Int.natAbs_neg] at hvj hwj
    by_cases hji : j = i
    · subst hji
      have h1 : ((w + z) j).natAbs ≤ 5 * L ∧
          (((w + z) j - v j).natAbs ≤ L ∨ ((w + z) j - v j).natAbs + L ≤ (w j - v j).natAbs) := by
        by_cases hlt : v j < w j
        · simp [hlt] at hzi; simp only [Pi.add_apply, hzi]; omega
        · simp [hlt] at hzi; simp only [Pi.add_apply, hzi]; omega
      have hstep : (((w + z) j - v j).natAbs - 1) / L + 1 ≤ ((w j - v j).natAbs - 1) / L := by
        rcases h1.2 with hsmall | hle
        · have h0 : (((w + z) j - v j).natAbs - 1) / L = 0 := Nat.div_eq_of_lt (by omega)
          have hge : 1 ≤ ((w j - v j).natAbs - 1) / L :=
            (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr (by omega)
          omega
        · have hdiv := Nat.div_le_div_right (c := L)
            (by omega : ((w + z) j - v j).natAbs - 1 + L ≤ (w j - v j).natAbs - 1)
          rwa [Nat.add_div_right _ (by omega : 0 < L)] at hdiv
      exact ⟨h1.1, by omega, fun _ ↦ hstep⟩
    · have hzj := hzj_le j hji
      have hsign := hz_rest j hji
      have h1 : ((w + z) j).natAbs ≤ 5 * L ∧
          (((w + z) j - v j).natAbs ≤ L ∨ ((w + z) j - v j).natAbs ≤ (w j - v j).natAbs) := by
        by_cases hlt : v j < w j
        · simp [hlt] at hsign; simp only [Pi.add_apply]; omega
        · simp [hlt] at hsign; simp only [Pi.add_apply]; omega
      have hpot : (((w + z) j - v j).natAbs - 1) / L ≤ ((w j - v j).natAbs - 1) / L := by
        rcases h1.2 with hsmall | hle
        · rw [Nat.div_eq_of_lt (by omega)]; exact Nat.zero_le _
        · exact Nat.div_le_div_right (by omega)
      exact ⟨h1.1, hpot, fun h ↦ absurd h hji⟩
  refine ⟨mem_intLInfBall.mpr (intLInfDist_le_iff.mpr fun j ↦ by
      simpa only [Pi.zero_apply, zero_sub, Int.natAbs_neg] using (hcoord j).1), ?_⟩
  unfold stage1Pot
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hi_step := (hcoord i).2.2 rfl
  have hrest_le := Finset.sum_le_sum (s := Finset.univ.erase i) fun j _ ↦ (hcoord j).2.1
  omega

private lemma stage2_topStep_geometry {d L : ℕ} {v w z : Fin d → ℤ}
    (hw : w ∈ intLInfBall v L)
    (hz : z ∈ topOrthantFaces d L (fun j ↦ decide (v j < w j))) :
    w + z ∈ intLInfBall v L := by
  obtain ⟨hz_ball, hz_sign⟩ := Finset.mem_filter.mp hz
  rw [mem_intLInfBall, intLInfDist_le_iff]
  intro j
  have hwj := intLInfDist_le_iff.mp (mem_intLInfBall.mp hw) j
  have hzj := intLInfDist_le_iff.mp (mem_intLInfBall.mp hz_ball) j
  simp only [Pi.zero_apply, zero_sub, Int.natAbs_neg] at hzj
  have hs := hz_sign j
  by_cases hlt : v j < w j <;> simp [hlt] at hs <;> simp only [Pi.add_apply] <;> omega

private def stage2Budget (T_top T_macro t : ℕ) : ℕ :=
  if T_macro ≤ t then 0 else ((T_macro - t) - 1) / T_top + 1

private def stage2Step (T_top T_macro t : ℕ) : ℕ :=
  let Δ := T_macro - t
  if 2 * T_top < Δ then T_top else if T_top < Δ then Δ / 2 else Δ

private lemma stage2Step_spec {T₀ T_top T_macro t : ℕ} (h2 : 2 * T₀ ≤ T_top) (hT₀ : 1 ≤ T₀)
    (hlt : t < T_macro) (hlow : T₀ ≤ T_macro - t) :
    let m := stage2Step T_top T_macro t
    T₀ ≤ m ∧ m ≤ T_top ∧ t + m ≤ T_macro ∧
      (t + m = T_macro ∨ T₀ ≤ T_macro - (t + m)) ∧
      stage2Budget T_top T_macro (t + m) + 1 ≤ stage2Budget T_top T_macro t := by
  intro m
  have hT_top_pos : 0 < T_top := by omega
  set Δ := T_macro - t
  have hbud_t : stage2Budget T_top T_macro t = (Δ - 1) / T_top + 1 := by
    simp only [stage2Budget, not_le.mpr hlt, ↓reduceIte, Δ]
  by_cases hgt2 : 2 * T_top < Δ
  · have hm : m = T_top := by simp only [m, stage2Step, Δ, hgt2, ↓reduceIte]
    have hlt' : t + m < T_macro := by omega
    have hsub : T_macro - (t + m) = Δ - T_top := by omega
    have hbud' : stage2Budget T_top T_macro (t + m) = (Δ - T_top - 1) / T_top + 1 := by
      simp only [stage2Budget, not_le.mpr hlt', ↓reduceIte, hsub]
    have hdiv : (Δ - T_top - 1) / T_top + 1 = (Δ - 1) / T_top := by
      rw [show Δ - 1 = (Δ - T_top - 1) + T_top by omega, Nat.add_div_right _ hT_top_pos]
    refine ⟨by omega, by omega, by omega, Or.inr (by omega), ?_⟩
    rw [hbud', hbud_t]; omega
  · by_cases hgt1 : T_top < Δ
    · have hm : m = Δ / 2 := by simp only [m, stage2Step, Δ, hgt2, hgt1, ↓reduceIte]
      have hlt' : t + m < T_macro := by omega
      have hbud' : stage2Budget T_top T_macro (t + m) = 1 := by
        simp only [stage2Budget, not_le.mpr hlt', ↓reduceIte]
        rw [Nat.div_eq_of_lt (by omega)]
      have hdiv_ge : 1 ≤ (Δ - 1) / T_top := (Nat.le_div_iff_mul_le hT_top_pos).mpr (by omega)
      refine ⟨by omega, by omega, by omega, Or.inr (by omega), ?_⟩
      rw [hbud', hbud_t]; omega
    · have hm : m = Δ := by simp only [m, stage2Step, Δ, hgt2, hgt1, ↓reduceIte]
      have heq : t + m = T_macro := by omega
      have hbud' : stage2Budget T_top T_macro (t + m) = 0 := by
        simp only [stage2Budget, heq, le_refl, ↓reduceIte]
      refine ⟨by rw [hm]; omega, by rw [hm]; omega, heq.le, Or.inl heq, ?_⟩
      rw [hbud', hbud_t]; exact Nat.le_add_left 1 _

/-- **Fixed-time space-time block renormalization** on `SimpleGraph.intLatticeGraph d` ($d \ge 1$):
for any `rate > 0` with `contactThetaVert (intLatticeGraph d) rate 0 > 0` and any error tolerance
`η > 0`, there exist scales `n, L, T_macro` and a strictly smaller rate `rate' ∈ (0, rate)` such
that at both `r = rate'` and `r = rate`, starting from any `n`-ball centered in `intLInfBall 0 L`,
the contact process confined to `boxSubgraph d (9 * L)` produces a fully infected `n`-ball centered
in `intLInfBall v L` at exact integer time `T_macro` with probability at least `1 - η`, uniformly
over all targets `v ∈ intLInfBall 0 (4 * L)`. -/
theorem exists_fixedTime_blockRenormalization {d : ℕ} (hd : 1 ≤ d) {rate : ℝ} (hr : 0 < rate)
    (hpos : 0 < contactThetaVert (intLatticeGraph d) rate 0) {η : ℝ} (hη : 0 < η) :
    ∃ n L T_macro : ℕ, ∃ rate' : ℝ,
      0 < rate' ∧ rate' < rate ∧ 1 ≤ L ∧ n + 1 ≤ L ∧ 1 ≤ T_macro ∧
      ∀ r ∈ ({rate', rate} : Set ℝ),
        ∀ y ∈ intLInfBall (0 : Fin d → ℤ) L,
        ∀ v ∈ intLInfBall (0 : Fin d → ℤ) (4 * L),
          1 - η ≤ (contactGraphicalMeasure (Fin d → ℤ)).real
            {ω | ∃ z ∈ intLInfBall v L,
              (intLInfBall z n : Set (Fin d → ℤ)) ⊆
                (canonicalHarrisEnv r ω).infectedSet (boxSubgraph d (9 * L)) r
                  (intLInfBall y n : Set (Fin d → ℤ)) (T_macro : ℝ)} := by
  classical
  let μ := contactGraphicalMeasure (Fin d → ℤ)
  let G := intLatticeGraph d
  -- Step 1: Error budgets for the (5d) Stage-1 steps and (5d + 3) Stage-2 steps.
  let ε_step : ℝ := min (1 / 4) (η / (10 * (d : ℝ) + 4))
  have hε_pos : 0 < ε_step := lt_min (by norm_num) (div_pos hη (by positivity))
  have hε_le_qtr : ε_step ≤ 1 / 4 := min_le_left _ _
  have hε_tot : (10 * (d : ℝ) + 3) * ε_step < η := by
    have h1 : ε_step ≤ η / (10 * (d : ℝ) + 4) := min_le_right _ _
    have hden : (0 : ℝ) < 10 * (d : ℝ) + 4 := by positivity
    calc (10 * (d : ℝ) + 3) * ε_step
        ≤ (10 * (d : ℝ) + 3) * (η / (10 * (d : ℝ) + 4)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ < (10 * (d : ℝ) + 4) * (η / (10 * (d : ℝ) + 4)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hη hden)
      _ = η := mul_div_cancel₀ η hden.ne'
  let K_top : ℕ := 2 ^ d
  let K_side : ℕ := d * 2 * 2 ^ d
  have hKtop_pos : 0 < K_top := pow_pos (by norm_num) d
  let γ_top : ℝ := (ε_step / 2) ^ K_top
  let γ_side : ℝ := ε_step ^ K_side
  have hγtop_pos : 0 < γ_top := pow_pos (half_pos hε_pos) K_top
  have hγtop_lt1 : γ_top < 1 := pow_lt_one₀ (half_pos hε_pos).le (by linarith) hKtop_pos.ne'
  have hγside_pos : 0 < γ_side := pow_pos hε_pos K_side
  let δ : ℝ := min (γ_top * γ_side / 4) (γ_top / 5)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  -- Step 2: Apply dichotomy and choose scales (n, T₀, L).
  obtain ⟨n, L₁, T₁, _, _, hsurv_n, hdich⟩ :=
    exists_box_top_side_dichotomy hd hr hpos hδ_pos
  obtain ⟨N₀, hN₀⟩ := tendsto_globalSurvivalEvent_diff_exists_intLInfBall
    (intLInfBall (0 : Fin d → ℤ) n) hr n (show 0 < γ_top / 4 by positivity)
  let T₀ : ℕ := max (N₀ + 1) (max (T₁ + 1) (5 * d + 2))
  have hT₀_ge1 : 1 ≤ T₀ := by omega
  have hT₀_ge_T₁ : T₁ + 1 ≤ T₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hT₀_ge_d : 5 * d + 2 ≤ T₀ := (le_max_right _ _).trans (le_max_right _ _)
  have htend_esc := tendsto_escape_intLInfBall_zero (d := d) hr
    (by positivity : (0 : ℝ) ≤ ((2 * T₀ + 2 : ℕ) : ℝ)) n
  obtain ⟨L₂, hL₂⟩ := Metric.tendsto_atTop.mp htend_esc (γ_top / 2) (half_pos hγtop_pos)
  let L : ℕ := max L₁ (max (2 * n + 2) L₂)
  have hL_ge_L₁ : L₁ ≤ L := le_max_left _ _
  have hnL_succ : n + 1 ≤ L := by omega
  have hnL : n ≤ L := by omega
  have hL_ge1 : 1 ≤ L := by omega
  have hEsc_lt : μ.real {ω | ∃ u ∈ intLInfBall (0 : Fin d → ℤ) n, ∃ w : Fin d → ℤ,
      L + 1 ≤ intLInfDist 0 w ∧ ∃ s ∈ Set.Icc (0 : ℝ) ((2 * T₀ + 2 : ℕ) : ℝ),
        (canonicalHarrisEnv rate ω).HasOpenPath G rate 0 u s w} < γ_top / 2 := by
    have h := hL₂ (L + 1) (by omega)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
  -- For every integer k ∈ [T₀, 2*T₀ + 2], boxTopProb(k) > 1 - γ_top.
  have htop_init (k : ℕ) (hk1 : T₀ ≤ k) (hk2 : k ≤ 2 * T₀ + 2) :
      1 - γ_top < boxTopProb d n L rate (k : ℝ) := by
    let Sglob := globalSurvivalEvent G rate (intLInfBall (0 : Fin d → ℤ) n : Set _)
    let Ball_k := {ω | ∃ z : Fin d → ℤ, (intLInfBall z n : Set _) ⊆
      (canonicalHarrisEnv rate ω).infectedSet G rate (intLInfBall (0 : Fin d → ℤ) n : Set _)
        (k : ℝ)}
    let Esc := {ω | ∃ u ∈ intLInfBall (0 : Fin d → ℤ) n, ∃ w : Fin d → ℤ,
      L + 1 ≤ intLInfDist 0 w ∧ ∃ s ∈ Set.Icc (0 : ℝ) ((2 * T₀ + 2 : ℕ) : ℝ),
        (canonicalHarrisEnv rate ω).HasOpenPath G rate 0 u s w}
    have hsub : (boxTopEvent d n L rate (k : ℝ))ᶜ ⊆ Sglobᶜ ∪ (Sglob \ Ball_k) ∪ Esc := by
      intro ω hnot
      by_cases hg : ω ∈ Sglob
      · by_cases hb : ω ∈ Ball_k
        · right
          by_contra hno_esc
          obtain ⟨z, hz_sub⟩ := hb
          have hk_mem : (k : ℝ) ∈ Set.Icc (0 : ℝ) ((2 * T₀ + 2 : ℕ) : ℝ) :=
            ⟨Nat.cast_nonneg k, by exact_mod_cast hk2⟩
          have hz_in : z ∈ (canonicalHarrisEnv rate ω).infectedSet G rate
              (intLInfBall (0 : Fin d → ℤ) n : Set _) (k : ℝ) :=
            hz_sub (Finset.mem_coe.mpr (self_mem_intLInfBall z n))
          obtain ⟨uz, huz, hpz⟩ := (HarrisEnv.mem_infectedSet ..).mp hz_in
          have hzL : z ∈ intLInfBall (0 : Fin d → ℤ) L := by
            rw [mem_intLInfBall]; by_contra hgt
            exact hno_esc ⟨uz, Finset.mem_coe.mp huz, z, by omega, (k : ℝ), hk_mem, hpz⟩
          apply hnot
          refine ⟨z, hzL, fun v hv ↦ ?_⟩
          obtain ⟨u, hu, hpu⟩ := (HarrisEnv.mem_infectedSet ..).mp (hz_sub hv)
          have hvL : v ∈ intLInfBall (0 : Fin d → ℤ) L := by
            rw [mem_intLInfBall]; by_contra hgt
            exact hno_esc ⟨u, Finset.mem_coe.mp hu, v, by omega, (k : ℝ), hk_mem, hpu⟩
          have hpu_ind := (hasOpenPath_induce_intLInfBall_iff_of_not_escape hnL hno_esc
            (Finset.mem_coe.mp hu) hvL hk_mem).mpr hpu
          have hpu_box := (hasOpenPath_boxSubgraph_iff_induce
            (mem_intLInfBall.mpr ((mem_intLInfBall.mp (Finset.mem_coe.mp hu)).trans hnL)) hvL).mpr
            hpu_ind
          exact (HarrisEnv.mem_infectedSet ..).mpr
            ⟨u, hu, hpu_box.mono (boxSubgraph_mono (by omega : L ≤ L + 2 * n + 1)) le_rfl⟩
        · exact Or.inl (Or.inr ⟨hg, hb⟩)
      · exact Or.inl (Or.inl hg)
    have h1 : μ.real Sglobᶜ < δ := by
      rw [probReal_compl_eq_one_sub (measurableSet_globalSurvivalEvent ..)]; linarith
    have h2 : μ.real (Sglob \ Ball_k) < γ_top / 4 := by
      have hk_eq : ((k - 1 + 1 : ℕ) : ℝ) = (k : ℝ) := by rw [show k - 1 + 1 = k by omega]
      simpa [hk_eq] using hN₀ (k - 1) (by omega)
    have hu : μ.real (boxTopEvent d n L rate (k : ℝ))ᶜ ≤
        μ.real Sglobᶜ + μ.real (Sglob \ Ball_k) + μ.real Esc :=
      (measureReal_mono hsub).trans
        ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
    rw [probReal_compl_eq_one_sub (measurableSet_boxTopEvent d n L rate (k : ℝ))] at hu
    have hδ_le : δ ≤ γ_top / 5 := min_le_right _ _
    rw [boxTopProb_def]; linarith
  -- Step 3: Define T_* = sInf {t ≥ 2*T₀ + 2 | boxTopProb(t) ≤ 1 - γ_top} and deduce side bound.
  let tStart : ℝ := ((2 * T₀ + 2 : ℕ) : ℝ)
  let S_drop : Set ℝ := {t : ℝ | tStart ≤ t ∧ boxTopProb d n L rate t ≤ 1 - γ_top}
  have hS_ne : S_drop.Nonempty := by
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (tendsto_boxTopProb_atTop d n L hr.le)
      (1 - γ_top) (by linarith)
    refine ⟨max tStart M, le_max_left _ _, ?_⟩
    have h := hM (max tStart M) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, boxTopProb_def, abs_of_nonneg measureReal_nonneg] at h
    exact h.le
  have hS_bdd : BddBelow S_drop := ⟨tStart, fun _ ht ↦ ht.1⟩
  have hS_closed : IsClosed S_drop := by
    have hcont_sub : ContinuousOn (fun t ↦ boxTopProb d n L rate t) (Set.Ici tStart) :=
      (continuousOn_boxTopProb d n L hr.le).mono fun t ht ↦ le_trans (by positivity) ht
    simpa only [S_drop, Set.inter_def, Set.mem_Ici, Set.mem_preimage, Set.mem_Iic] using
      hcont_sub.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
  let T_star : ℝ := sInf S_drop
  have hTstar_mem : T_star ∈ S_drop := hS_closed.csInf_mem hS_ne hS_bdd
  have hTstar_gt : tStart < T_star := by
    refine lt_of_le_of_ne hTstar_mem.1 fun heq ↦ ?_
    have hgt := htop_init (2 * T₀ + 2) (by omega) le_rfl
    have hle := hTstar_mem.2; rw [← heq] at hle; linarith
  have htop_before (t : ℝ) (ht1 : tStart ≤ t) (ht2 : t < T_star) :
      1 - γ_top < boxTopProb d n L rate t := by
    by_contra hle; exact not_lt_of_ge (csInf_le hS_bdd ⟨ht1, not_lt.mp hle⟩) ht2
  have htop_at_Tstar : boxTopProb d n L rate T_star = 1 - γ_top := by
    refine le_antisymm hTstar_mem.2 ?_
    let seq (m : ℕ) : ℝ := max tStart (T_star - 1 / ((m : ℝ) + 1))
    have hseq_tend : Tendsto seq atTop (𝓝 T_star) := by
      have hsub : Tendsto (fun m : ℕ ↦ T_star - 1 / ((m : ℝ) + 1)) atTop (𝓝 (T_star - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      rw [sub_zero] at hsub
      simpa only [max_eq_right hTstar_gt.le] using (tendsto_const_nhds (x := tStart)).max hsub
    have hval_tend : Tendsto (fun m : ℕ ↦ boxTopProb d n L rate (seq m)) atTop
        (𝓝 (boxTopProb d n L rate T_star)) :=
      ((continuousOn_boxTopProb d n L hr.le).continuousWithinAt
        (le_trans (by positivity) hTstar_mem.1)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
          (Eventually.of_forall fun m ↦ le_trans (by positivity) (le_max_left tStart _)))
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hval_tend (Eventually.of_forall fun m ↦ ?_)
    have hinv : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    exact (htop_before (seq m) (le_max_left _ _) (max_lt hTstar_gt (by linarith))).le
  let T_top : ℕ := ⌊T_star⌋₊
  have hT_top_ge : 2 * T₀ + 2 ≤ T_top := Nat.le_floor hTstar_mem.1
  have hT_top_le : (T_top : ℝ) ≤ T_star := Nat.floor_le (le_trans (by positivity) hTstar_mem.1)
  have htop_orth_gt (m : ℕ) (hm : m ∈ Finset.Icc T₀ T_top) :
      1 - ε_step < boxTopOrthProb d n L rate (m : ℝ) (fun _ ↦ false) := by
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    have h1 : 1 - boxTopProb d n L rate (m : ℝ) ≤ γ_top := by
      by_cases hsmall : m ≤ 2 * T₀ + 2
      · linarith [htop_init m hm1 hsmall]
      · have hm_ge : tStart ≤ (m : ℝ) := by
          dsimp only [tStart]; exact_mod_cast (show 2 * T₀ + 2 ≤ m by omega)
        have hm_le : (m : ℝ) ≤ T_star := le_trans (by exact_mod_cast hm2) hT_top_le
        rcases lt_or_eq_of_le hm_le with hlt | heq
        · linarith [htop_before (m : ℝ) hm_ge hlt]
        · rw [heq, htop_at_Tstar]; linarith
    have hpow := (one_sub_boxTopOrthProb_pow_le d n L hr.le (Nat.cast_nonneg m)
      (fun _ ↦ false)).trans h1
    have hle_half : 1 - boxTopOrthProb d n L rate (m : ℝ) (fun _ ↦ false) ≤ ε_step / 2 :=
      le_of_pow_le_pow_left₀ hKtop_pos.ne' (half_pos hε_pos).le hpow
    linarith
  have hside_half_gt :
      1 - ε_step < boxSideHalfProb d n L rate (T_star - 1) ⟨0, hd⟩ false (fun _ ↦ false) := by
    have hT1_le : (T₁ : ℝ) ≤ T_star - 1 := by
      have : ((T₁ + 1 : ℕ) : ℝ) ≤ tStart := by
        dsimp only [tStart]; exact_mod_cast (show T₁ + 1 ≤ 2 * T₀ + 2 by omega)
      push_cast at this; linarith
    have hdich_T := hdich L hL_ge_L₁ (T_star - 1) hT1_le
    rw [sub_add_cancel, htop_at_Tstar] at hdich_T
    have hδ_le : 4 * δ ≤ γ_top * γ_side := by
      have := min_le_left (γ_top * γ_side / 4) (γ_top / 5); linarith
    have hside_lt : 1 - boxSideProb d n L rate (T_star - 1) < γ_side :=
      lt_of_mul_lt_mul_left (by linarith : γ_top * (1 - boxSideProb d n L rate (T_star - 1)) <
        γ_top * γ_side) hγtop_pos.le
    have hpow := (one_sub_boxSideHalfProb_pow_le hd n L hr.le ⟨0, hd⟩ false
      (fun _ ↦ false)).trans_lt hside_lt
    have hlt_eps : 1 - boxSideHalfProb d n L rate (T_star - 1) ⟨0, hd⟩ false (fun _ ↦ false) <
        ε_step := lt_of_pow_lt_pow_left₀ K_side hε_pos.le hpow
    linarith
  -- Step 4: Rate continuity gives rate' ∈ (0, rate) preserving all primitive bounds.
  have hev_side : ∀ᶠ r in 𝓝 rate,
      1 - ε_step < boxSideHalfProb d n L r (T_star - 1) ⟨0, hd⟩ false (fun _ ↦ false) :=
    ((continuous_boxSideHalfProb_on_Ici d n L (T_star - 1) ⟨0, hd⟩ false
      (fun _ ↦ false)).continuousAt (Ici_mem_nhds hr)).tendsto.eventually
        (Ioi_mem_nhds hside_half_gt)
  have hev_top : ∀ᶠ r in 𝓝 rate, ∀ m ∈ Finset.Icc T₀ T_top,
      1 - ε_step < boxTopOrthProb d n L r (m : ℝ) (fun _ ↦ false) :=
    (Filter.eventually_all_finset (Finset.Icc T₀ T_top)).mpr fun m hm ↦
      ((continuous_boxTopOrthProb_on_Ici d n L (Nat.cast_nonneg m)
        (fun _ ↦ false)).continuousAt (Ici_mem_nhds hr)).tendsto.eventually
          (Ioi_mem_nhds (htop_orth_gt m hm))
  obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.mem_nhds_iff.mp (hev_side.and hev_top)
  let rate' : ℝ := rate - min (rate / 2) (ρ / 2)
  have hrate'_pos : 0 < rate' := by
    have := min_le_left (rate / 2) (ρ / 2); dsimp only [rate']; linarith
  have hrate'_lt : rate' < rate := by
    have : 0 < min (rate / 2) (ρ / 2) := lt_min (half_pos hr) (half_pos hρ_pos)
    dsimp only [rate']; linarith
  have hrate'_mem : rate' ∈ Metric.ball rate ρ := by
    rw [Metric.mem_ball, Real.dist_eq]
    have h1 : 0 < min (rate / 2) (ρ / 2) := lt_min (half_pos hr) (half_pos hρ_pos)
    have h2 : min (rate / 2) (ρ / 2) ≤ ρ / 2 := min_le_right _ _
    dsimp only [rate']; rw [abs_of_neg (by linarith)]; linarith
  have hprim (r : ℝ) (hr_mem : r ∈ ({rate', rate} : Set ℝ)) :
      (∀ i s σ, 1 - ε_step ≤ boxSideHalfProb d n L r (T_star - 1) i s σ) ∧
      (∀ m ∈ Finset.Icc T₀ T_top, ∀ σ, 1 - ε_step ≤ boxTopOrthProb d n L r (m : ℝ) σ) := by
    have hball_r : r ∈ Metric.ball rate ρ := by
      rcases hr_mem with rfl | rfl
      · exact hrate'_mem
      · exact Metric.mem_ball_self hρ_pos
    obtain ⟨hsb, htb⟩ := hρ_ball hball_r
    refine ⟨fun i s σ ↦ ?_, fun m hm σ ↦ ?_⟩
    · rw [boxSideHalfProb_eq hd n L r (T_star - 1) i s σ]; exact hsb.le
    · rw [boxTopOrthProb_eq d n L r (m : ℝ) σ]; exact (htb m hm).le
  -- Step 5: Fixed-time two-stage steering at T_macro := (5 * d + 2) * (T_top + 1).
  let T_macro : ℕ := (5 * d + 2) * (T_top + 1)
  have hT_macro_pos : 1 ≤ T_macro := Nat.mul_pos (by omega) (by omega)
  refine ⟨n, L, T_macro, rate', hrate'_pos, hrate'_lt, hL_ge1, hnL_succ, hT_macro_pos,
    fun r hr_mem y hy v hv ↦ ?_⟩
  obtain ⟨hside_ge, htop_ge⟩ := hprim r hr_mem
  let A_init : Set (Fin d → ℤ) := (intLInfBall y n : Set (Fin d → ℤ))
  let Gbox := boxSubgraph d (9 * L)
  -- Stage 1: ≤ 5*d SideHalf steps from y ∈ B(0, L) into B(v, L) by time 5*d*(T_top + 1).
  let W1 (k : ℕ) : Finset (Fin d → ℤ) :=
    (intLInfBall (0 : Fin d → ℤ) (5 * L)).filter fun w ↦ stage1Pot v w L ≤ 5 * d - k
  let E1 (k : ℕ) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    {ω | ∃ t ∈ Finset.range (k * (T_top + 1) + 1), ∃ w ∈ W1 k,
      (intLInfBall w n : Set (Fin d → ℤ)) ⊆
        (canonicalHarrisEnv r ω).infectedSet Gbox r A_init (t : ℝ)}
  have hStage1 : ∀ k ≤ 5 * d, 1 - (k : ℝ) * ε_step ≤ μ.real (E1 k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      have hae_zero : ∀ᵐ ω ∂μ, ω ∈ E1 0 := by
        filter_upwards [ae_all_iff.mpr (ae_not_mem_recoveries_zero (d := d) r)] with ω hω
        refine ⟨0, Finset.mem_range.mpr (by omega), y,
          Finset.mem_filter.mpr ⟨mem_intLInfBall.mpr ((mem_intLInfBall.mp hy).trans (by omega)),
            by simpa using stage1Pot_init_le hL_ge1 hy hv⟩, fun u hu ↦ ?_⟩
        rw [Nat.cast_zero]
        exact (HarrisEnv.mem_infectedSet ..).mpr ⟨u, hu, .residence le_rfl
          ((HarrisEnv.isRecoveryFree_iff ..).mpr fun τ hτ ↦ by
            rw [le_antisymm hτ.2 hτ.1]; exact hω u)⟩
      have hle : (1 : ℝ) ≤ (μ (E1 0)).toReal := by
        have h1 : (μ Set.univ).toReal ≤ (μ (E1 0)).toReal :=
          ENNReal.toReal_mono (measure_ne_top μ _)
            (measure_mono_ae (s := Set.univ) (hae_zero.mono fun ω h _ ↦ h))
        simpa [measure_univ] using h1
      rwa [measureReal_def]
    | succ k ih =>
      intro hk
      have hih := ih (by omega)
      let F1 (t : ℕ) (w : Fin d → ℤ) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
        if h0 : stage1Pot v w L = 0 then Set.univ
        else
          let i := Classical.choose (stage1Pot_ne_zero_exists hL_ge1 h0)
          comapGraphicalSample (intLatticeTranslateIso w) ⁻¹'
            boxSideHalfEvent d n L r (T_star - 1) i (decide (v i < w i))
              (fun j ↦ decide (v j < w j))
      have hF1_meas (t : ℕ) (_ : t ∈ Finset.range (k * (T_top + 1) + 1)) (w : Fin d → ℤ)
          (_ : w ∈ W1 k) : MeasurableSet (F1 t w) := by
        dsimp only [F1]; split_ifs
        · exact MeasurableSet.univ
        · exact measurable_comapGraphicalSample _ (measurableSet_boxSideHalfEvent ..)
      have hF1_prob (t : ℕ) (_ : t ∈ Finset.range (k * (T_top + 1) + 1)) (w : Fin d → ℤ)
          (_ : w ∈ W1 k) : 1 - ε_step ≤ μ.real (F1 t w) := by
        dsimp only [F1]; split_ifs
        · simp [measureReal_def]; linarith
        · have hmp := measurePreserving_comapGraphicalSample
            (f := (intLatticeTranslateIso w : (Fin d → ℤ) → Fin d → ℤ))
            (intLatticeTranslateIso w).injective
          rw [measureReal_def, hmp.measure_preimage
            (measurableSet_boxSideHalfEvent .. |>.nullMeasurableSet), ← measureReal_def]
          exact hside_ge _ _ _
      have hstep1 (t : ℕ) (ht : t ∈ Finset.range (k * (T_top + 1) + 1)) (w : Fin d → ℤ)
          (hw : w ∈ W1 k) :
          ∀ᵐ ω ∂μ, (intLInfBall w n : Set (Fin d → ℤ)) ⊆
              (canonicalHarrisEnv r ω).infectedSet Gbox r A_init (t : ℝ) →
            bgmeShiftSample r (t : ℝ) ω ∈ F1 t w → ω ∈ E1 (k + 1) := by
        filter_upwards [ae_timeShiftSample_hasOpenPath_iff Gbox r (Nat.cast_nonneg t)]
          with ω hshift hsub hfut
        have ht_le : t ≤ k * (T_top + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        obtain ⟨hw_ball, hw_pot⟩ := Finset.mem_filter.mp hw
        dsimp only [F1] at hfut
        split_ifs at hfut with h0
        · exact ⟨t, Finset.mem_range.mpr (by nlinarith), w,
            Finset.mem_filter.mpr ⟨hw_ball, by omega⟩, hsub⟩
        · let i := Classical.choose (stage1Pot_ne_zero_exists hL_ge1 h0)
          have hi : L < (w i - v i).natAbs :=
            Classical.choose_spec (stage1Pot_ne_zero_exists hL_ge1 h0)
          obtain ⟨m_exit, hm_exit, z, hz, hz_sub⟩ := hfut
          have hm_le : m_exit + 2 ≤ T_top + 1 := by
            have hlt_c : (m_exit : ℝ) < T_star - 1 := Nat.lt_ceil.mp (Finset.mem_range.mp hm_exit)
            have h1 : m_exit + 1 ≤ T_top := Nat.le_floor (by push_cast; linarith)
            omega
          have hw_dist : intLInfDist 0 w + (L + 2 * n + 1) ≤ 9 * L := by
            have h1 : intLInfDist 0 w ≤ 5 * L := mem_intLInfBall.mp hw_ball; omega
          have htrans := translateBoxHom_infectedSet_subset hw_dist hz_sub
          have hgeom := stage1_sideStep_geometry hL_ge1 hnL_succ hv hw_ball hi hz
          refine ⟨t + (m_exit + 2), Finset.mem_range.mpr (by nlinarith), w + z,
            Finset.mem_filter.mpr ⟨hgeom.1, by omega⟩, fun u hu ↦ ?_⟩
          obtain ⟨u₀, hu₀, hp2⟩ := (HarrisEnv.mem_infectedSet ..).mp (htrans hu)
          obtain ⟨a, ha, hp1⟩ := (HarrisEnv.mem_infectedSet ..).mp (hsub hu₀)
          have hp2' := (hshift (s₁ := 0) (s₂ := (m_exit : ℝ) + 2) le_rfl).mp hp2
          rw [add_zero, show (t : ℝ) + ((m_exit : ℝ) + 2) = ((t + (m_exit + 2) : ℕ) : ℝ) by
            push_cast; ring] at hp2'
          exact (HarrisEnv.mem_infectedSet ..).mpr ⟨a, ha, hp1.trans hp2'⟩
      have hchain := boxSteer_chain_step Gbox hε_pos.le A_init
        (Finset.range (k * (T_top + 1) + 1)) (W1 k) F1 hF1_meas hF1_prob (E1 (k + 1)) hstep1
      push_cast; linarith
  -- Stage 2: ≤ 5*d + 3 TopOrth steps from Stage 1 output to exact time T_macro inside B(v, L).
  let T2 (k : ℕ) : Finset ℕ := (Finset.range (T_macro + 1)).filter fun t ↦
    (t = T_macro ∨ T₀ ≤ T_macro - t) ∧ stage2Budget T_top T_macro t ≤ (5 * d + 3) - k
  let E2 (k : ℕ) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    {ω | ∃ t ∈ T2 k, ∃ w ∈ intLInfBall v L,
      (intLInfBall w n : Set (Fin d → ℤ)) ⊆
        (canonicalHarrisEnv r ω).infectedSet Gbox r A_init (t : ℝ)}
  have hStage2 : ∀ k ≤ 5 * d + 3,
      1 - (5 * (d : ℝ)) * ε_step - (k : ℝ) * ε_step ≤ μ.real (E2 k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      have hsub : E1 (5 * d) ⊆ E2 0 := by
        rintro ω ⟨t, ht, w, hw, hinf⟩
        have ht_le : t ≤ 5 * d * (T_top + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        obtain ⟨_, hw_pot⟩ := Finset.mem_filter.mp hw
        have hw_v : w ∈ intLInfBall v L := (stage1Pot_eq_zero_iff hL_ge1).mp (by omega)
        have hsum : t + 2 * (T_top + 1) ≤ T_macro := by dsimp only [T_macro]; nlinarith
        have hΔ_le : T_macro - t ≤ (5 * d + 3) * T_top := by
          have : T_macro ≤ (5 * d + 3) * T_top := by dsimp only [T_macro]; nlinarith
          omega
        have hbud_le : stage2Budget T_top T_macro t ≤ 5 * d + 3 := by
          have hlt : t < T_macro := by omega
          simp only [stage2Budget, not_le.mpr hlt, ↓reduceIte]
          have h2 := Nat.div_lt_of_lt_mul
            (by rw [mul_comm]; omega : T_macro - t - 1 < T_top * (5 * d + 3))
          omega
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          Or.inr (by omega), by simpa using hbud_le⟩, w, hw_v, hinf⟩
      have h1 := hStage1 (5 * d) le_rfl
      have h2 : μ.real (E1 (5 * d)) ≤ μ.real (E2 0) := measureReal_mono hsub
      push_cast at h1; linarith
    | succ k ih =>
      intro hk
      have hih := ih (by omega)
      let F2 (t : ℕ) (w : Fin d → ℤ) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
        if t = T_macro then Set.univ
        else comapGraphicalSample (intLatticeTranslateIso w) ⁻¹'
          boxTopOrthEvent d n L r ((stage2Step T_top T_macro t : ℕ) : ℝ)
            (fun j ↦ decide (v j < w j))
      have hF2_meas (t : ℕ) (_ : t ∈ T2 k) (w : Fin d → ℤ) (_ : w ∈ intLInfBall v L) :
          MeasurableSet (F2 t w) := by
        dsimp only [F2]; split_ifs
        · exact MeasurableSet.univ
        · exact measurable_comapGraphicalSample _ (measurableSet_boxTopOrthEvent ..)
      have hF2_prob (t : ℕ) (ht : t ∈ T2 k) (w : Fin d → ℤ) (_ : w ∈ intLInfBall v L) :
          1 - ε_step ≤ μ.real (F2 t w) := by
        dsimp only [F2]; split_ifs with hteq
        · simp [measureReal_def]; linarith
        · obtain ⟨ht_rng, ht_low, _⟩ := Finset.mem_filter.mp ht
          have hlt : t < T_macro := by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht_rng); omega
          have hspec := stage2Step_spec (by omega : 2 * T₀ ≤ T_top) hT₀_ge1 hlt
            (ht_low.resolve_left hteq)
          have hmp := measurePreserving_comapGraphicalSample
            (f := (intLatticeTranslateIso w : (Fin d → ℤ) → Fin d → ℤ))
            (intLatticeTranslateIso w).injective
          rw [measureReal_def, hmp.measure_preimage
            (measurableSet_boxTopOrthEvent .. |>.nullMeasurableSet), ← measureReal_def]
          exact htop_ge (stage2Step T_top T_macro t) (Finset.mem_Icc.mpr ⟨hspec.1, hspec.2.1⟩) _
      have hstep2 (t : ℕ) (ht : t ∈ T2 k) (w : Fin d → ℤ) (hw : w ∈ intLInfBall v L) :
          ∀ᵐ ω ∂μ, (intLInfBall w n : Set (Fin d → ℤ)) ⊆
              (canonicalHarrisEnv r ω).infectedSet Gbox r A_init (t : ℝ) →
            bgmeShiftSample r (t : ℝ) ω ∈ F2 t w → ω ∈ E2 (k + 1) := by
        filter_upwards [ae_timeShiftSample_hasOpenPath_iff Gbox r (Nat.cast_nonneg t)]
          with ω hshift hsub hfut
        obtain ⟨ht_rng, ht_low, ht_bud⟩ := Finset.mem_filter.mp ht
        dsimp only [F2] at hfut
        split_ifs at hfut with hteq
        · refine ⟨t, Finset.mem_filter.mpr ⟨ht_rng, Or.inl hteq, ?_⟩, w, hw, hsub⟩
          simp only [stage2Budget, hteq, le_refl, ↓reduceIte]; exact Nat.zero_le _
        · have hlt : t < T_macro := by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht_rng); omega
          set m := stage2Step T_top T_macro t
          have hspec := stage2Step_spec (by omega : 2 * T₀ ≤ T_top) hT₀_ge1 hlt
            (ht_low.resolve_left hteq)
          obtain ⟨z, hz, hz_sub⟩ := hfut
          have hw_dist : intLInfDist 0 w + (L + 2 * n + 1) ≤ 9 * L := by
            have h1 : intLInfDist 0 v ≤ 4 * L := mem_intLInfBall.mp hv
            have h2 : intLInfDist v w ≤ L := mem_intLInfBall.mp hw
            have h3 := intLInfDist_triangle 0 v w; omega
          have htrans := translateBoxHom_infectedSet_subset hw_dist hz_sub
          have hwz : w + z ∈ intLInfBall v L := stage2_topStep_geometry hw hz
          have hbud_dec : stage2Budget T_top T_macro (t + m) + 1 ≤ stage2Budget T_top T_macro t :=
            hspec.2.2.2.2
          refine ⟨t + m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            hspec.2.2.2.1, by omega⟩, w + z, hwz, fun u hu ↦ ?_⟩
          obtain ⟨u₀, hu₀, hp2⟩ := (HarrisEnv.mem_infectedSet ..).mp (htrans hu)
          obtain ⟨a, ha, hp1⟩ := (HarrisEnv.mem_infectedSet ..).mp (hsub hu₀)
          have hp2' := (hshift (s₁ := 0) (s₂ := (m : ℝ)) le_rfl).mp hp2
          rw [add_zero, ← Nat.cast_add] at hp2'
          exact (HarrisEnv.mem_infectedSet ..).mpr ⟨a, ha, hp1.trans hp2'⟩
      have hchain := boxSteer_chain_step Gbox hε_pos.le A_init (T2 k) (intLInfBall v L)
        F2 hF2_meas hF2_prob (E2 (k + 1)) hstep2
      push_cast; linarith
  have hfinal_sub : E2 (5 * d + 3) ⊆ {ω | ∃ z ∈ intLInfBall v L,
      (intLInfBall z n : Set (Fin d → ℤ)) ⊆
        (canonicalHarrisEnv r ω).infectedSet Gbox r A_init (T_macro : ℝ)} := by
    rintro ω ⟨t, ht, z, hz, hinf⟩
    obtain ⟨ht_rng, _, ht_bud⟩ := Finset.mem_filter.mp ht
    have hteq : t = T_macro := by
      have hle : t ≤ T_macro := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht_rng)
      by_contra hne
      simp only [stage2Budget, not_le.mpr (lt_of_le_of_ne hle hne), ↓reduceIte] at ht_bud
      have hpos_b : 0 < (T_macro - t - 1) / T_top + 1 := Nat.succ_pos _
      omega
    exact ⟨z, hz, hteq ▸ hinf⟩
  have hbound := (hStage2 (5 * d + 3) le_rfl).trans (measureReal_mono hfinal_sub)
  push_cast at hbound; linarith

end FixedTimeBgBlockRenorm

end

end

end ProbabilityTheory
