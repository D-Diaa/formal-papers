module

public import PaperLib.Probability.ContactProcessPhaseTransition.BgMarkov
public import PaperLib.Probability.ContactProcessPhaseTransition.PhaseTransition

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.Independence.InfinitePi

/-!
# Spatial Mixing, Unit-Time Ball Spawning, and Growth on $\mathbb{Z}^d$

This module under standard Lean axioms proves three probabilistic building blocks used by
Bezuidenhout–Grimmett
block renormalization on `SimpleGraph.intLatticeGraph d`:

1. **Cylinder approximation and spatial mixing**: any measurable event on `Measure.infinitePi` is
   approximated in symmetric difference by finite-coordinate cylinders, yielding
   `ℙ(S_global(B_n)) → 1` whenever `θ(λ) > 0`.
2. **Unit-time spawning and unit-time killing**: any single site `u ∈ intLInfBall y n` spawns the
   entire ball `intLInfBall y n` inside itself in unit time with uniform positive probability, and
   any finite infected configuration `S` dies out in unit time with probability `≥ q₀ ^ |S|`.
3. **Growth and top-ball creation**: on `globalSurvivalEvent`, the infected set contains a full
   ball `intLInfBall z m` at large integer times with probability arbitrarily close to `1`.

## Main declarations

* `ProbabilityTheory.exists_cylinder_symmDiff_lt`,
  `ProbabilityTheory.tendsto_globalSurvivalEvent_intLInfBall`.
* `ProbabilityTheory.spawnBoxProb`, `ProbabilityTheory.killUnitProb`,
  `ProbabilityTheory.contactGraphicalMeasure_real_spawn_intLInfBall`,
  `ProbabilityTheory.contactGraphicalMeasure_real_kill_finset`,
  `ProbabilityTheory.exists_separated_subset_intLInf`.
* `ProbabilityTheory.tendsto_globalSurvivalEvent_diff_exists_intLInfBall`.
-/

@[expose] public section

noncomputable section

open Combinatorics.Grid Filter Function MeasureTheory SimpleGraph
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Finite-coordinate cylinder approximation and spatial mixing -/

section CylinderMixing

/-- Every measurable event in an infinite product probability space can be approximated arbitrarily
closely in symmetric difference by a finite-coordinate measurable cylinder. -/
theorem exists_cylinder_symmDiff_lt {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {E : Set (∀ i, α i)} (hE : MeasurableSet E) {η : ℝ} (hη : 0 < η) :
    ∃ C ∈ measurableCylinders α, (Measure.infinitePi μ).real (symmDiff E C) < η := by
  let P := Measure.infinitePi μ
  let _ : IsProbabilityMeasure P := inferInstance
  let good : Set (∀ i, α i) → Prop := fun A ↦
    ∀ ε : ℝ, 0 < ε → ∃ C ∈ measurableCylinders α, P.real (symmDiff A C) < ε
  suffices hgood : good E from hgood η hη
  refine MeasurableSpace.induction_on_inter
    (s := measurableCylinders α) generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders ?_ ?_ ?_ ?_ E hE
  · intro ε hε
    exact ⟨∅, empty_mem_measurableCylinders α, by simpa using hε⟩
  · intro A hA ε hε
    exact ⟨A, hA, by simpa using hε⟩
  · intro A _ ih ε hε
    obtain ⟨C, hC, hlt⟩ := ih ε hε
    refine ⟨Cᶜ, compl_mem_measurableCylinders hC, ?_⟩
    have hsd : symmDiff Aᶜ Cᶜ = symmDiff A C := by
      ext x; simp [Set.mem_symmDiff]
    simpa [hsd] using hlt
  · intro f hdisj hf ih ε hε
    have hlim : Tendsto (fun N : ℕ ↦ P.real (⋃ n < N, f n)) atTop (𝓝 (P.real (⋃ n, f n))) := by
      have hmon : Monotone (fun N : ℕ ↦ ⋃ n < N, f n) := fun a b hab x hx ↦ by
        simp only [Set.mem_iUnion] at hx ⊢
        obtain ⟨n, hn, h⟩ := hx
        exact ⟨n, lt_of_lt_of_le hn hab, h⟩
      have hunion : (⋃ N : ℕ, ⋃ n < N, f n) = ⋃ n, f n := by
        ext x
        simp only [Set.mem_iUnion]
        exact ⟨fun ⟨_, n, _, h⟩ ↦ ⟨n, h⟩, fun ⟨n, h⟩ ↦ ⟨n + 1, n, Nat.lt_succ_self n, h⟩⟩
      rw [← hunion]
      exact (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
        (tendsto_measure_iUnion_atTop hmon)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
    have htail : P.real ((⋃ n, f n) \ (⋃ n < N, f n)) < ε / 2 := by
      have hsub : (⋃ n < N, f n) ⊆ ⋃ n, f n := Set.iUnion₂_subset fun n _ ↦ Set.subset_iUnion f n
      have hmN : MeasurableSet (⋃ n < N, f n) :=
        MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦ hf n
      rw [measureReal_sdiff (μ := P) hsub hmN]
      have hdist := hN N le_rfl
      rw [Real.dist_eq, abs_lt] at hdist
      linarith
    have hstep : ∀ n : ℕ, ∃ C ∈ measurableCylinders α,
        P.real (symmDiff (f n) C) < ε / (2 * ((N : ℝ) + 1)) := fun n ↦
      ih n (ε / (2 * ((N : ℝ) + 1))) (div_pos hε (by positivity))
    choose g hg hg_lt using hstep
    let C : Set (∀ i, α i) := ⋃ n ∈ Finset.range N, g n
    have hC_cyl : C ∈ measurableCylinders α := by
      have haux : ∀ s : Finset ℕ, (⋃ n ∈ s, g n) ∈ measurableCylinders α := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using empty_mem_measurableCylinders α
        | @insert a s _ ihs =>
          simpa [Finset.set_biUnion_insert] using union_mem_measurableCylinders (hg a) ihs
      exact haux (Finset.range N)
    refine ⟨C, hC_cyl, ?_⟩
    have hsub : symmDiff (⋃ n, f n) C ⊆
        ((⋃ n, f n) \ (⋃ n < N, f n)) ∪ ⋃ n ∈ Finset.range N, symmDiff (f n) (g n) := by
      intro x hx
      rw [Set.mem_symmDiff] at hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · by_cases hlt : x ∈ ⋃ n < N, f n
        · right
          obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.mp hlt
          refine Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn, Or.inl ⟨hxn, fun hgn ↦ h2 ?_⟩⟩
          exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn, hgn⟩
        · exact Or.inl ⟨h1, hlt⟩
      · right
        obtain ⟨n, hn, hgn⟩ := Set.mem_iUnion₂.mp h1
        exact Set.mem_iUnion₂.mpr ⟨n, hn, Or.inr ⟨hgn, fun hfn ↦ h2 (Set.mem_iUnion.mpr ⟨n, hfn⟩)⟩⟩
    have hle1 := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
    have hle2 := measureReal_biUnion_finset_le (μ := P) (Finset.range N)
      (fun n ↦ symmDiff (f n) (g n))
    have hsum_lt : ∑ n ∈ Finset.range N, P.real (symmDiff (f n) (g n)) < ε / 2 := by
      calc ∑ n ∈ Finset.range N, P.real (symmDiff (f n) (g n))
          ≤ ∑ _n ∈ Finset.range N, (ε / (2 * ((N : ℝ) + 1))) :=
            Finset.sum_le_sum fun n _ ↦ (hg_lt n).le
        _ = (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) := by simp
        _ < ((N : ℝ) + 1) * (ε / (2 * ((N : ℝ) + 1))) := by
            have hpos : 0 < ε / (2 * ((N : ℝ) + 1)) := div_pos hε (by positivity)
            nlinarith
        _ = ε / 2 := by
            have hne : (N : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hne]
    linarith

/-- If events `E j` on `ContactGraphicalSample V` depend on pairwise disjoint finite coordinate
sets `coord j`, then the probability that none of them occurs factors into `∏ j, (1 - P(E j))`. -/
theorem measureReal_iInter_compl_eq_prod_of_disjoint_coords {V ι : Type*} (s : Finset ι)
    (coord : ι → Finset (ContactStreamIndex V))
    (E : ι → Set (ContactGraphicalSample V))
    (hdisj : Pairwise (Disjoint on fun j : ι ↦ (coord j : Set (ContactStreamIndex V))))
    (hE_meas : ∀ j ∈ s, MeasurableSet (E j))
    (hE_coord : ∀ j ∈ s, ∃ D : Set (coord j → ℕ → ℝ), MeasurableSet D ∧
      (E j)ᶜ = (fun ω (i : coord j) ↦ ω i.1) ⁻¹' D) :
    (contactGraphicalMeasure V).real (⋂ j ∈ s, (E j)ᶜ) =
      ∏ j ∈ s, (1 - (contactGraphicalMeasure V).real (E j)) := by
  classical
  let μ := contactGraphicalMeasure V
  have hcoord_ind : iIndepFun (fun i (ω : ContactGraphicalSample V) ↦ ω i) μ := by
    rw [show μ = Measure.infinitePi
        (fun _ : ContactStreamIndex V ↦ poissonStreamMeasure)
      from contactGraphicalMeasure_def _]
    exact iIndepFun_infinitePi (X := fun _ w ↦ w) (fun _ ↦ measurable_id)
  induction s using Finset.induction_on with
  | empty => simp [measureReal_def]
  | @insert a s' ha ih =>
    have hE_meas_a : MeasurableSet (E a) := hE_meas a (Finset.mem_insert_self a s')
    have hE_meas_s' : ∀ j ∈ s', MeasurableSet (E j) :=
      fun j hj ↦ hE_meas j (Finset.mem_insert_of_mem hj)
    have hE_coord_s' : ∀ j ∈ s', ∃ D : Set (coord j → ℕ → ℝ), MeasurableSet D ∧
        (E j)ᶜ = (fun ω (i : coord j) ↦ ω i.1) ⁻¹' D :=
      fun j hj ↦ hE_coord j (Finset.mem_insert_of_mem hj)
    let I₁ : Finset (ContactStreamIndex V) := coord a
    let I₂ : Finset (ContactStreamIndex V) := s'.biUnion coord
    have hI_disj : Disjoint I₁ I₂ := by
      refine Finset.disjoint_left.mpr fun idx h1 h2 ↦ ?_
      obtain ⟨j, hjs', hj2⟩ := Finset.mem_biUnion.mp h2
      have haj : a ≠ j := fun h ↦ ha (h ▸ hjs')
      exact Set.disjoint_left.mp (hdisj haj) (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr hj2)
    have hind12 := ProbabilityTheory.iIndepFun.indepFun_finset I₁ I₂ hI_disj hcoord_ind
      (fun _ ↦ measurable_pi_apply _)
    obtain ⟨D₁, hD₁m, hD₁eq⟩ := hE_coord a (Finset.mem_insert_self a s')
    choose D₀ hD₀m hD₀eq using hE_coord_s'
    let lift (j : ι) (hj : j ∈ s') (f : I₂ → ℕ → ℝ) (i : coord j) : ℕ → ℝ :=
      f ⟨i.1, Finset.mem_biUnion.mpr ⟨j, hj, i.2⟩⟩
    have hlift_meas (j : ι) (hj : j ∈ s') : Measurable (lift j hj) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    let D₂ : Set (I₂ → ℕ → ℝ) := ⋂ j : ↥(s' : Set ι), (lift j.1 j.2) ⁻¹' D₀ j.1 j.2
    have hD₂m : MeasurableSet D₂ :=
      MeasurableSet.iInter fun j ↦ (hlift_meas j.1 j.2) (hD₀m j.1 j.2)
    have hD₂eq : (⋂ j ∈ s', (E j)ᶜ) = (fun ω (i : I₂) ↦ ω i.1) ⁻¹' D₂ := by
      ext ω
      simp only [D₂, lift, Set.mem_iInter, Set.mem_preimage]
      exact ⟨fun h j ↦ by have hj := h j.1 j.2; rw [hD₀eq j.1 j.2] at hj; exact hj,
        fun h j hj ↦ by rw [hD₀eq j hj]; exact h ⟨j, hj⟩⟩
    have hmul : μ ((E a)ᶜ ∩ ⋂ j ∈ s', (E j)ᶜ) = μ (E a)ᶜ * μ (⋂ j ∈ s', (E j)ᶜ) := by
      rw [hD₁eq, hD₂eq]
      exact hind12.measure_inter_preimage_eq_mul D₁ D₂ hD₁m hD₂m
    have hins : (⋂ j ∈ insert a s', (E j)ᶜ) = (E a)ᶜ ∩ ⋂ j ∈ s', (E j)ᶜ := by
      ext ω; simp
    rw [hins, measureReal_def, hmul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      probReal_compl_eq_one_sub hE_meas_a,
      ih hE_meas_s' (fun j hj ↦ hE_coord j (Finset.mem_insert_of_mem hj)), Finset.prod_insert ha]

/-- Spatial mixing on `intLatticeGraph d` ($d \ge 1$): if `θ(λ) > 0`, then the probability of
global survival starting from the closed $\ell_\infty$-ball `intLInfBall 0 n` converges to `1`
(specifically exceeds `1 - ε` for large `n`). -/
theorem tendsto_globalSurvivalEvent_intLInfBall {d : ℕ} (hd : 1 ≤ d) {rate : ℝ}
    (hpos : 0 < contactThetaVert (intLatticeGraph d) rate 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 - ε < (contactGraphicalMeasure (Fin d → ℤ)).real
      (globalSurvivalEvent (intLatticeGraph d) rate
        (intLInfBall (0 : Fin d → ℤ) n : Set (Fin d → ℤ))) := by
  classical
  let μ := contactGraphicalMeasure (Fin d → ℤ)
  let G := intLatticeGraph d
  let E := globalSurvivalEvent G rate {0}
  have hE_meas : MeasurableSet E := measurableSet_globalSurvivalEvent G rate {0}
  have hE_prob : μ.real E = contactThetaVert G rate 0 :=
    contactGraphicalMeasure_real_globalSurvivalEvent_singleton_eq G rate 0
  have hθ : 0 < μ.real E := hE_prob ▸ hpos
  have hθ_le : μ.real E ≤ 1 := measureReal_le_one
  have hbase_lt : 1 - μ.real E / 2 < 1 := by linarith
  have hbase_nn : 0 ≤ 1 - μ.real E / 2 := by linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε) hbase_lt
  let η : ℝ := min (μ.real E / 2) (ε / (2 * ((k : ℝ) + 1)))
  have hη : 0 < η := lt_min (half_pos hθ) (div_pos hε (by positivity))
  have hη1 : η ≤ μ.real E / 2 := min_le_left _ _
  have hη2 : η ≤ ε / (2 * ((k : ℝ) + 1)) := min_le_right _ _
  obtain ⟨C, hC_cyl, hC_diff_pi⟩ := exists_cylinder_symmDiff_lt
    (fun _ : ContactStreamIndex (Fin d → ℤ) ↦ poissonStreamMeasure) hE_meas hη
  obtain ⟨F, B, hB_meas, rfl⟩ := (mem_measurableCylinders C).mp hC_cyl
  have hC_diff : μ.real (symmDiff E (cylinder F B)) < η := by
    simpa [μ, contactGraphicalMeasure_def] using hC_diff_pi
  -- Compute spatial radius R covering every vertex mentioned in the cylinder coordinate set F.
  let idxVerts : ContactStreamIndex (Fin d → ℤ) → Finset (Fin d → ℤ)
    | .inl v => {v}
    | .inr (u, v) => {u, v}
  let V_F : Finset (Fin d → ℤ) := F.biUnion idxVerts
  let R : ℕ := V_F.sup fun x ↦ intLInfDist 0 x
  have hVF_le (x : Fin d → ℤ) (hx : x ∈ V_F) : intLInfDist 0 x ≤ R :=
    Finset.le_sup (f := fun x ↦ intLInfDist 0 x) hx
  -- Choose k translations along axis 0 spaced by 2 * R + 1 so translated index sets are disjoint.
  let i₀ : Fin d := ⟨0, hd⟩
  let shiftVec (j : ℕ) : Fin d → ℤ := fun i ↦ if i = i₀ then ((j * (2 * R + 1) : ℕ) : ℤ) else 0
  let transIso (j : ℕ) := intLatticeTranslateIso (shiftVec j)
  let shiftIdx (j : ℕ) : ContactStreamIndex (Fin d → ℤ) → ContactStreamIndex (Fin d → ℤ)
    | .inl v => .inl (v + shiftVec j)
    | .inr (u, v) => .inr (u + shiftVec j, v + shiftVec j)
  have hF_disj : Pairwise (Disjoint on fun j : Fin k ↦
      (F.image (shiftIdx j.1) : Set (ContactStreamIndex (Fin d → ℤ)))) := by
    intro j₁ j₂ hne
    refine Set.disjoint_left.mpr fun idx h1 h2 ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_image] at h1 h2
    obtain ⟨a₁, ha₁, rfl⟩ := h1
    obtain ⟨a₂, ha₂, hEq⟩ := h2
    have hcoord : ∀ x₁ x₂, x₁ ∈ V_F → x₂ ∈ V_F → x₁ + shiftVec j₁.1 ≠ x₂ + shiftVec j₂.1 := by
      intro x₁ x₂ hx₁ hx₂ hxx
      have h1_le := (intLInfDist_le_iff.mp (hVF_le x₁ hx₁)) i₀
      have h2_le := (intLInfDist_le_iff.mp (hVF_le x₂ hx₂)) i₀
      have hval := congrFun hxx i₀
      simp only [Pi.add_apply, shiftVec, ↓reduceIte, Pi.zero_apply, zero_sub] at h1_le h2_le hval
      have hne_nat : j₁.1 ≠ j₂.1 := fun h ↦ hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_nat with hlt | hgt
      · have hmul : ((j₁.1 * (2 * R + 1) : ℕ) : ℤ) + (2 * R + 1 : ℤ) ≤
            ((j₂.1 * (2 * R + 1) : ℕ) : ℤ) := by
          have : (j₁.1 + 1) * (2 * R + 1) ≤ j₂.1 * (2 * R + 1) := Nat.mul_le_mul_right _ hlt
          have h1 : (j₁.1 + 1) * (2 * R + 1) = j₁.1 * (2 * R + 1) + (2 * R + 1) := by ring
          omega
        omega
      · have hmul : ((j₂.1 * (2 * R + 1) : ℕ) : ℤ) + (2 * R + 1 : ℤ) ≤
            ((j₁.1 * (2 * R + 1) : ℕ) : ℤ) := by
          have : (j₂.1 + 1) * (2 * R + 1) ≤ j₁.1 * (2 * R + 1) := Nat.mul_le_mul_right _ hgt
          have h1 : (j₂.1 + 1) * (2 * R + 1) = j₂.1 * (2 * R + 1) + (2 * R + 1) := by ring
          omega
        omega
    rcases a₁ with v₁ | ⟨u₁, v₁⟩ <;> rcases a₂ with v₂ | ⟨u₂, v₂⟩ <;>
      simp only [shiftIdx, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at hEq
    · exact hcoord v₁ v₂ (Finset.mem_biUnion.mpr ⟨.inl v₁, ha₁, by simp [idxVerts]⟩)
        (Finset.mem_biUnion.mpr ⟨.inl v₂, ha₂, by simp [idxVerts]⟩) hEq.symm
    · exact hcoord u₁ u₂ (Finset.mem_biUnion.mpr ⟨.inr (u₁, v₁), ha₁, by simp [idxVerts]⟩)
        (Finset.mem_biUnion.mpr ⟨.inr (u₂, v₂), ha₂, by simp [idxVerts]⟩) hEq.1.symm
  -- Translated cylinder events C_j are mutually independent.
  let C_j (j : Fin k) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    comapGraphicalSample (transIso j.1) ⁻¹' cylinder F B
  let E_j (j : Fin k) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    comapGraphicalSample (transIso j.1) ⁻¹' E
  have hC_j_meas (j : Fin k) : MeasurableSet (C_j j) :=
    (measurable_comapGraphicalSample _) hB_meas.cylinder
  have hC_j_prob (j : Fin k) : μ.real (C_j j) = μ.real (cylinder F B) :=
    (measurePreserving_comapGraphicalSample (transIso j.1).injective).measureReal_preimage
      hB_meas.cylinder.nullMeasurableSet
  have hC_prob_ge : μ.real E / 2 < μ.real (cylinder F B) := by
    have hdiff : μ.real (E \ cylinder F B) ≤ μ.real (symmDiff E (cylinder F B)) :=
      measureReal_mono (μ := μ) fun x hx ↦ Or.inl hx
    have hsub : E ⊆ cylinder F B ∪ (E \ cylinder F B) := fun x hx ↦
      (em (x ∈ cylinder F B)).elim Or.inl fun h ↦ Or.inr ⟨hx, h⟩
    have hle := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
    linarith
  have hC_j_coord (j : Fin k) :
      ∃ D : Set ((F.image (shiftIdx j.1)) → ℕ → ℝ), MeasurableSet D ∧
        (C_j j)ᶜ = (fun ω (i : F.image (shiftIdx j.1)) ↦ ω i.1) ⁻¹' D := by
    let φ (f : (F.image (shiftIdx j.1)) → ℕ → ℝ) (i : F) : ℕ → ℝ :=
      f ⟨shiftIdx j.1 i.1, Finset.mem_image_of_mem _ i.2⟩
    have hφ : Measurable φ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    refine ⟨(φ ⁻¹' B)ᶜ, (hφ hB_meas).compl, ?_⟩
    ext ω
    have hfun : (fun i : F ↦ ω (shiftIdx j.1 i.1)) =
        fun i : F ↦ ω (Sum.map (transIso j.1) (Prod.map (transIso j.1) (transIso j.1)) i.1) := by
      funext ⟨i, _⟩
      rcases i with v | ⟨u, v⟩ <;> simp [shiftIdx, transIso]
    simp only [C_j, cylinder, Set.mem_compl_iff, Set.mem_preimage, Finset.restrict_def,
      comapGraphicalSample_def, φ, hfun]
  have hAllFail_C : μ.real (⋂ j : Fin k, (C_j j)ᶜ) = ∏ j : Fin k, (1 - μ.real (C_j j)) := by
    simpa using measureReal_iInter_compl_eq_prod_of_disjoint_coords Finset.univ
      (fun j : Fin k ↦ F.image (shiftIdx j.1)) C_j hF_disj
      (fun j _ ↦ hC_j_meas j) (fun j _ ↦ hC_j_coord j)
  have hFailC_lt : μ.real (⋂ j : Fin k, (C_j j)ᶜ) < ε / 2 := by
    rw [hAllFail_C]
    calc ∏ j : Fin k, (1 - μ.real (C_j j))
        ≤ ∏ _j : Fin k, (1 - μ.real E / 2) :=
          Finset.prod_le_prod₀ (fun j _ ↦ sub_nonneg.mpr measureReal_le_one)
            (fun j _ ↦ by rw [hC_j_prob j]; linarith)
      _ = (1 - μ.real E / 2) ^ k := by simp
      _ < ε / 2 := hk
  -- Transfer from C_j to E_j via union bound on symmetric differences.
  have hsub_fail : (⋂ j : Fin k, (E_j j)ᶜ) ⊆
      (⋂ j : Fin k, (C_j j)ᶜ) ∪ ⋃ j : Fin k, (C_j j \ E_j j) := by
    intro ω hω
    by_cases hC : ω ∈ ⋂ j : Fin k, (C_j j)ᶜ
    · exact Or.inl hC
    · right
      simp only [Set.mem_iInter, Set.mem_compl_iff, not_forall, not_not] at hC
      obtain ⟨j, hj⟩ := hC
      exact Set.mem_iUnion.mpr ⟨j, hj, Set.mem_iInter.mp hω j⟩
  have hdiff_j (j : Fin k) : μ.real (C_j j \ E_j j) < η := by
    have hpre : C_j j \ E_j j ⊆ comapGraphicalSample (transIso j.1) ⁻¹' symmDiff E (cylinder F B) :=
      fun ω ⟨hc, he⟩ ↦ Or.inr ⟨hc, he⟩
    have hm_sd : MeasurableSet (symmDiff E (cylinder F B)) :=
      hE_meas.symmDiff hB_meas.cylinder
    calc μ.real (C_j j \ E_j j)
        ≤ μ.real (comapGraphicalSample (transIso j.1) ⁻¹' symmDiff E (cylinder F B)) :=
          measureReal_mono (μ := μ) hpre
      _ = μ.real (symmDiff E (cylinder F B)) :=
          (measurePreserving_comapGraphicalSample (transIso j.1).injective).measureReal_preimage
            hm_sd.nullMeasurableSet
      _ < η := hC_diff
  have hFailE_lt : μ.real (⋂ j : Fin k, (E_j j)ᶜ) < ε := by
    have h1 := (measureReal_mono (μ := μ) hsub_fail).trans (measureReal_union_le _ _)
    have h2 : μ.real (⋃ j : Fin k, (C_j j \ E_j j)) ≤ ∑ j : Fin k, μ.real (C_j j \ E_j j) := by
      simpa using measureReal_biUnion_finset_le (Finset.univ : Finset (Fin k))
        (fun j ↦ C_j j \ E_j j)
    have h3 : ∑ j : Fin k, μ.real (C_j j \ E_j j) < ε / 2 := by
      calc ∑ j : Fin k, μ.real (C_j j \ E_j j)
          ≤ ∑ _j : Fin k, η := Finset.sum_le_sum fun j _ ↦ (hdiff_j j).le
        _ = (k : ℝ) * η := by simp
        _ ≤ (k : ℝ) * (ε / (2 * ((k : ℝ) + 1))) := mul_le_mul_of_nonneg_left hη2 (Nat.cast_nonneg k)
        _ < ((k : ℝ) + 1) * (ε / (2 * ((k : ℝ) + 1))) := by
            have hpos' : 0 < ε / (2 * ((k : ℝ) + 1)) := div_pos hε (by positivity)
            nlinarith
        _ = ε / 2 := by
            have hne : (k : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hne]
    linarith
  -- Every shiftVec j lies inside intLInfBall 0 (k * (2 * R + 1)), so ⋃ j, E_j ⊆ S_global(B_n).
  let n : ℕ := k * (2 * R + 1)
  refine ⟨n, ?_⟩
  have hunion_sub : (⋃ j : Fin k, E_j j) ⊆
      globalSurvivalEvent G rate (intLInfBall (0 : Fin d → ℤ) n : Set (Fin d → ℤ)) := by
    refine Set.iUnion_subset fun j ↦ ?_
    have hEj_eq : E_j j = globalSurvivalEvent G rate {shiftVec j.1} := by
      simpa [E_j, E, transIso, G, Set.image_singleton] using
        preimage_globalSurvivalEvent_comapGraphicalSample_iso (transIso j.1) rate {0}
    rw [hEj_eq]
    refine globalSurvivalEvent_mono_set G rate (Set.singleton_subset_iff.mpr ?_)
    rw [Finset.mem_coe, mem_intLInfBall, intLInfDist_le_iff]
    intro i
    simp only [Pi.zero_apply, zero_sub, shiftVec]
    split_ifs
    · rw [Int.natAbs_neg, Int.natAbs_natCast]
      exact Nat.mul_le_mul_right (2 * R + 1) j.2.le
    · simp
  have hcompl_sub :
      (globalSurvivalEvent G rate (intLInfBall (0 : Fin d → ℤ) n : Set (Fin d → ℤ)))ᶜ ⊆
      ⋂ j : Fin k, (E_j j)ᶜ := by
    rw [← Set.compl_iUnion]
    exact Set.compl_subset_compl.mpr hunion_sub
  have hmeas_Bn := measurableSet_globalSurvivalEvent G rate
    (intLInfBall (0 : Fin d → ℤ) n : Set (Fin d → ℤ))
  have hcompl_lt :
      μ.real (globalSurvivalEvent G rate (intLInfBall (0 : Fin d → ℤ) n : Set (Fin d → ℤ)))ᶜ < ε :=
    (measureReal_mono (μ := μ) hcompl_sub).trans_lt hFailE_lt
  rw [probReal_compl_eq_one_sub hmeas_Bn] at hcompl_lt
  linarith

end CylinderMixing

/-! ### Unit-time ball spawning, unit-time killing, and greedy packing -/

section SpawnKill

/-- Positive lower bound on the probability that a single site `u ∈ intLInfBall y n` spawns the
entire ball `intLInfBall y n` inside `G[intLInfBall y n]` in unit time `[0, 1]`. -/
def spawnBoxProb (d n : ℕ) (rate : ℝ) : ℝ :=
  Real.exp (-(((2 * n + 1) ^ d : ℕ) : ℝ)) *
    (1 - Real.exp (-rate / ((2 * d * n + 1 : ℕ) : ℝ))) ^ ((2 * n + 1) ^ d)

/-- Definitional expansion of `spawnBoxProb`. -/
theorem spawnBoxProb_def (d n : ℕ) (rate : ℝ) :
    spawnBoxProb d n rate =
      Real.exp (-(((2 * n + 1) ^ d : ℕ) : ℝ)) *
        (1 - Real.exp (-rate / ((2 * d * n + 1 : ℕ) : ℝ))) ^ ((2 * n + 1) ^ d) := rfl

/-- `spawnBoxProb d n rate` is strictly positive whenever `0 < rate`. -/
theorem spawnBoxProb_pos (d n : ℕ) {rate : ℝ} (hr : 0 < rate) :
    0 < spawnBoxProb d n rate := by
  rw [spawnBoxProb_def]
  have h1 : 0 < Real.exp (-(((2 * n + 1) ^ d : ℕ) : ℝ)) := Real.exp_pos _
  have h2 : 0 < 1 - Real.exp (-rate / ((2 * d * n + 1 : ℕ) : ℝ)) := by
    have hneg : -rate / ((2 * d * n + 1 : ℕ) : ℝ) < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr hr) (by positivity)
    linarith [Real.exp_lt_one_iff.mpr hneg]
  exact mul_pos h1 (pow_pos h2 _)

/-- Positive lower bound on the probability that a single vertex recovers before transmitting in
unit time `[0, 1]` on `intLatticeGraph d`. -/
def killUnitProb (d : ℕ) (rate : ℝ) : ℝ :=
  (1 - Real.exp (-1)) * Real.exp (-(2 * d : ℝ) * rate)

/-- Definitional expansion of `killUnitProb`. -/
theorem killUnitProb_def (d : ℕ) (rate : ℝ) :
    killUnitProb d rate = (1 - Real.exp (-1)) * Real.exp (-(2 * d : ℝ) * rate) := rfl

/-- `killUnitProb d rate` is strictly positive for every `d : ℕ` and `rate : ℝ`. -/
theorem killUnitProb_pos (d : ℕ) (rate : ℝ) : 0 < killUnitProb d rate := by
  rw [killUnitProb_def]
  have h1 : 0 < 1 - Real.exp (-1) := by
    linarith [Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)]
  exact mul_pos h1 (Real.exp_pos _)

/-- Cardinality of `intLInfBall y n` equals `(2 * n + 1) ^ d`. -/
theorem card_intLInfBall {d : ℕ} (y : Fin d → ℤ) (n : ℕ) :
    (intLInfBall y n).card = (2 * n + 1) ^ d := by
  rw [intLInfBall_def, Fintype.card_piFinset]
  have hcard (i : Fin d) : (Finset.Icc (y i - (n : ℤ)) (y i + (n : ℤ))).card = 2 * n + 1 := by
    rw [Int.card_Icc]; omega
  simp [hcard]

/-- Starting from any single vertex `u ∈ intLInfBall y n`, the probability that the induced process
on `intLInfBall y n` completely infects `intLInfBall y n` at time `1` is at least
`spawnBoxProb d n rate`. -/
theorem contactGraphicalMeasure_real_spawn_intLInfBall {d : ℕ} (y u : Fin d → ℤ) (n : ℕ)
    (hu : u ∈ intLInfBall y n) {rate : ℝ} (hr : 0 < rate) :
    spawnBoxProb d n rate ≤
      (contactGraphicalMeasure (Fin d → ℤ)).real
        {ω | ∀ v (hv : v ∈ intLInfBall y n),
          (canonicalHarrisEnv rate
            (comapGraphicalSample (Subtype.val : ↥(intLInfBall y n : Set _) → _) ω)).HasOpenPath
            ((intLatticeGraph d).induce (intLInfBall y n : Set _)) rate 0 ⟨u, hu⟩ 1 ⟨v, hv⟩} := by
  classical
  let B : Finset (Fin d → ℤ) := intLInfBall y n
  let D : ℕ := 2 * d * n + 1
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  -- Explicit coordinate-wise parent step moving v one unit closer to u inside B.
  let parent (v : Fin d → ℤ) : Fin d → ℤ :=
    if h : ∃ i : Fin d, v i ≠ u i then
      let i := Classical.choose h
      Function.update v i (if v i < u i then v i + 1 else v i - 1)
    else v
  have hparent_mem : ∀ v ∈ B, parent v ∈ B := by
    intro v hv
    by_cases h : ∃ i : Fin d, v i ≠ u i
    · simp only [parent, h, ↓reduceDIte]
      set i := Classical.choose h
      rw [mem_intLInfBall, intLInfDist_le_iff] at hu hv ⊢
      intro j
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self]
        have hu_i := hu i
        have hv_i := hv i
        have hne_i : v i ≠ u i := Classical.choose_spec h
        split_ifs <;> omega
      · simp only [Function.update_of_ne hj]
        exact hv j
    · simp only [parent, h, ↓reduceDIte]
      exact hv
  have hparent_adj : ∀ v : Fin d → ℤ, v ≠ u → (intLatticeGraph d).Adj (parent v) v := by
    intro v hne
    have h : ∃ i : Fin d, v i ≠ u i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    simp only [parent, h, ↓reduceDIte]
    set i := Classical.choose h
    rw [intLatticeGraph_adj]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i, |Function.update v i
        (if v i < u i then v i + 1 else v i - 1) j - v j| = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, add_zero, Function.update_self]
    split_ifs <;> norm_num
  have hparent_dist : ∀ v : Fin d → ℤ, v ≠ u → intL1Dist u (parent v) + 1 = intL1Dist u v := by
    intro v hne
    have h : ∃ i : Fin d, v i ≠ u i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    simp only [parent, h, ↓reduceDIte]
    set i := Classical.choose h
    have hi_ne : v i ≠ u i := Classical.choose_spec h
    suffices hZ : (intL1Dist u
        (Function.update v i (if v i < u i then v i + 1 else v i - 1)) : ℤ) + 1 =
        (intL1Dist u v : ℤ) by omega
    rw [natCast_intL1Dist, natCast_intL1Dist, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i,
        |u j - Function.update v i (if v i < u i then v i + 1 else v i - 1) j| =
        ∑ j ∈ Finset.univ.erase i, |u j - v j| :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, Function.update_self]
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt
    · simp only [hlt, ↓reduceIte]
      rw [abs_of_nonneg (by omega : 0 ≤ u i - (v i + 1)), abs_of_pos (by omega : 0 < u i - v i)]
      omega
    · have hnlt : ¬ v i < u i := not_lt.mpr hgt.le
      simp only [hnlt, ↓reduceIte]
      rw [abs_of_nonpos (by omega : u i - (v i - 1) ≤ 0), abs_of_neg (by omega : u i - v i < 0)]
      omega
  have hdist_le : ∀ v ∈ B, intL1Dist u v ≤ 2 * d * n := by
    intro v hv
    have h1 := intLInfDist_le_iff.mp (mem_intLInfBall.mp hu)
    have h2 := intLInfDist_le_iff.mp (mem_intLInfBall.mp hv)
    have hsum : ∑ i : Fin d, (u i - v i).natAbs ≤ ∑ _i : Fin d, (2 * n) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi1 := h1 i; have hi2 := h2 i; omega
    simpa [intL1Dist_def, intL1Norm_def, mul_comm, mul_left_comm, mul_assoc] using hsum
  -- Define independent per-coordinate conditions on a finite set of stream indices I.
  let Irec : Finset (ContactStreamIndex (Fin d → ℤ)) := B.image Sum.inl
  let Iarr : Finset (ContactStreamIndex (Fin d → ℤ)) :=
    (B.erase u).image fun v ↦ Sum.inr (parent v, v)
  have hdisj_I : Disjoint Irec Iarr := Finset.disjoint_left.mpr fun idx h1 h2 ↦ by
    simp only [Irec, Iarr, Finset.mem_image] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2; exact Sum.inl_ne_inr h.symm
  let I : Finset (ContactStreamIndex (Fin d → ℤ)) := Irec ∪ Iarr
  let coordEv : ContactStreamIndex (Fin d → ℤ) → Set (ℕ → ℝ)
    | .inl _ => {w | ∀ k : ℕ, streamArrival 1 k w ∉ Set.Icc 0 1}
    | .inr (_, v) => {w | ∃ k : ℕ, streamArrival rate k w ∈
        Set.Ioc (((intL1Dist u v - 1 : ℕ) : ℝ) / (D : ℝ)) ((intL1Dist u v : ℝ) / (D : ℝ))}
  have hmeas_coord (idx : ContactStreamIndex (Fin d → ℤ)) : MeasurableSet (coordEv idx) := by
    cases idx with
    | inl v =>
      rw [show coordEv (.inl v) = ⋂ k : ℕ, (streamArrival 1 k ⁻¹' Set.Icc 0 1)ᶜ from by
        ext; simp [coordEv]]
      exact MeasurableSet.iInter fun k ↦ ((measurable_streamArrival 1 k) measurableSet_Icc).compl
    | inr p =>
      rw [show coordEv (.inr p) = ⋃ k : ℕ, streamArrival rate k ⁻¹'
          Set.Ioc (((intL1Dist u p.2 - 1 : ℕ) : ℝ) / (D : ℝ))
            ((intL1Dist u p.2 : ℝ) / (D : ℝ)) from by
        ext; simp [coordEv]]
      exact MeasurableSet.iUnion fun k ↦ (measurable_streamArrival rate k) measurableSet_Ioc
  let goodRect : Set (ContactGraphicalSample (Fin d → ℤ)) := Set.pi (I : Set _) coordEv
  -- Deterministic implication: goodRect guarantees every v ∈ B is reached by time 1 inside G[B].
  have hgood_sub : goodRect ⊆
      {ω | ∀ v (hv : v ∈ B),
        (canonicalHarrisEnv rate
          (comapGraphicalSample (Subtype.val : ↥(B : Set _) → _) ω)).HasOpenPath
          ((intLatticeGraph d).induce (B : Set _)) rate 0 ⟨u, hu⟩ 1 ⟨v, hv⟩} := by
    intro ω hω
    let ωB := comapGraphicalSample (Subtype.val : ↥(B : Set (Fin d → ℤ)) → _) ω
    let env := canonicalHarrisEnv rate ωB
    let HB := (intLatticeGraph d).induce (B : Set _)
    have hrec_free (v : Fin d → ℤ) (hv : v ∈ B) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1) :
        env.IsRecoveryFree ⟨v, hv⟩ s t := by
      rw [HarrisEnv.isRecoveryFree_iff]
      intro τ hτ hmem
      obtain ⟨k, hk⟩ := (mem_recoveries_canonicalHarrisEnv_iff rate ωB ⟨v, hv⟩ τ).mp hmem
      have hno := hω (.inl v)
        (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)))
      have hk' : streamArrival 1 k (ω (.inl v)) = τ := by
        simpa [ωB, recoveryArrival_def, comapGraphicalSample_inl] using hk
      exact hno k (by rw [hk']; exact ⟨hs.trans hτ.1, hτ.2.trans ht⟩)
    -- Prove by induction on intL1Dist u v that ⟨v, hv⟩ is reached at time (intL1Dist u v) / D.
    have hreach : ∀ k : ℕ, ∀ v : Fin d → ℤ, ∀ hv : v ∈ B, intL1Dist u v = k →
        env.HasOpenPath HB rate 0 ⟨u, hu⟩ ((k : ℝ) / (D : ℝ)) ⟨v, hv⟩ := by
      intro k
      induction k with
      | zero =>
        intro v hv h0
        have heq : v = u := (intL1Dist_eq_zero_iff.mp h0).symm
        subst heq
        simpa using HarrisEnv.HasOpenPath.residence le_rfl (hrec_free v hv le_rfl zero_le_one)
      | succ k ih =>
        intro v hv hk
        have hne : v ≠ u := by
          intro heq; subst heq; simp at hk
        have hp_mem : parent v ∈ B := hparent_mem v hv
        have hp_dist : intL1Dist u (parent v) = k := by
          have := hparent_dist v hne; omega
        have hpath_p := ih (parent v) hp_mem hp_dist
        have harr_mem : Sum.inr (parent v, v) ∈ I :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hne, hv⟩, rfl⟩)
        obtain ⟨n_a, hn_a⟩ := hω (.inr (parent v, v)) (Finset.mem_coe.mpr harr_mem)
        simp only [hk, Nat.add_sub_cancel] at hn_a
        let m : ℝ := streamArrival rate n_a (ω (.inr (parent v, v)))
        have hm1 : (k : ℝ) / (D : ℝ) ≤ m := hn_a.1.le
        have hm2 : m ≤ ((k + 1 : ℕ) : ℝ) / (D : ℝ) := hn_a.2
        have hk1_le : ((k + 1 : ℕ) : ℝ) / (D : ℝ) ≤ 1 := by
          rw [div_le_one hD_pos]
          have := hdist_le v hv
          exact_mod_cast (show k + 1 ≤ D by omega)
        have hm_nn : 0 ≤ m := (div_nonneg (Nat.cast_nonneg k) hD_pos.le).trans hm1
        have hstep : env.HasOpenPath HB rate ((k : ℝ) / (D : ℝ)) ⟨parent v, hp_mem⟩
            (((k + 1 : ℕ) : ℝ) / (D : ℝ)) ⟨v, hv⟩ :=
          .arrowStep hm1 hm2
            (hrec_free (parent v) hp_mem
              (div_nonneg (Nat.cast_nonneg k) hD_pos.le) (hm2.trans hk1_le))
            ((hasActiveArrow_canonicalHarrisEnv_iff HB rate _ ⟨parent v, hp_mem⟩ ⟨v, hv⟩ m).mpr
              ⟨hparent_adj v hne, hr, n_a, rfl⟩)
            (.residence hm2 (hrec_free v hv hm_nn hk1_le))
        exact hpath_p.trans hstep
    intro v hv
    have hk_le : ((intL1Dist u v : ℕ) : ℝ) / (D : ℝ) ≤ 1 := by
      rw [div_le_one hD_pos]
      have := hdist_le v hv
      exact_mod_cast (show intL1Dist u v ≤ D by omega)
    exact (hreach (intL1Dist u v) v hv rfl).trans
      (.residence hk_le (hrec_free v hv (div_nonneg (Nat.cast_nonneg _) hD_pos.le) le_rfl))
  -- Compute exact probability of goodRect under Measure.infinitePi.
  have hrect_prob : (contactGraphicalMeasure (Fin d → ℤ)).real goodRect =
      ∏ idx ∈ I, poissonStreamMeasure.real (coordEv idx) := by
    rw [measureReal_def, contactGraphicalMeasure_def,
      Measure.infinitePi_pi _ fun i _ ↦ hmeas_coord i, ENNReal.toReal_prod]
    rfl
  calc spawnBoxProb d n rate
      ≤ ∏ idx ∈ I, poissonStreamMeasure.real (coordEv idx) := by
        rw [Finset.prod_union hdisj_I]
        have hrec_prod : ∏ idx ∈ Irec, poissonStreamMeasure.real (coordEv idx) =
            Real.exp (-(((2 * n + 1) ^ d : ℕ) : ℝ)) := by
          rw [Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
          have hterm (v : Fin d → ℤ) :
              poissonStreamMeasure.real (coordEv (.inl v)) = Real.exp (-1) := by
            simpa [coordEv] using poissonStreamMeasure_real_noArrival_Icc one_pos le_rfl zero_le_one
          simp_rw [hterm, Finset.prod_const]
          rw [show B.card = (2 * n + 1) ^ d from card_intLInfBall y n, ← Real.exp_nat_mul]
          congr 1; ring
        have harr_prod : (1 - Real.exp (-rate / (D : ℝ))) ^ ((2 * n + 1) ^ d) ≤
            ∏ idx ∈ Iarr, poissonStreamMeasure.real (coordEv idx) := by
          have hinj : Set.InjOn (fun v ↦ (Sum.inr (parent v, v) : ContactStreamIndex (Fin d → ℤ)))
              (B.erase u : Set _) := fun v₁ _ v₂ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2
          rw [Finset.prod_image hinj]
          have hterm (v : Fin d → ℤ) (hv : v ∈ B.erase u) :
              poissonStreamMeasure.real (coordEv (.inr (parent v, v))) =
                1 - Real.exp (-rate / (D : ℝ)) := by
            have hne : v ≠ u := (Finset.mem_erase.mp hv).1
            have hpos_d : 1 ≤ intL1Dist u v := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦
              hne (intL1Dist_eq_zero_iff.mp h0).symm)
            have ha_nn : 0 ≤ ((intL1Dist u v - 1 : ℕ) : ℝ) / (D : ℝ) := by positivity
            have hab : ((intL1Dist u v - 1 : ℕ) : ℝ) / (D : ℝ) ≤ (intL1Dist u v : ℝ) / (D : ℝ) :=
              div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hD_pos.le
            have hdiff : (intL1Dist u v : ℝ) / (D : ℝ) - ((intL1Dist u v - 1 : ℕ) : ℝ) / (D : ℝ) =
                1 / (D : ℝ) := by
              rw [← sub_div, Nat.cast_sub hpos_d, Nat.cast_one]; ring
            dsimp only [coordEv]
            rw [poissonStreamMeasure_real_existsArrival_Ioc hr ha_nn hab, hdiff]
            congr 2; ring
          rw [Finset.prod_congr rfl hterm, Finset.prod_const]
          have hcard_le : (B.erase u).card ≤ (2 * n + 1) ^ d :=
            (Finset.card_erase_le).trans (card_intLInfBall y n).le
          have hbase_nn : 0 ≤ 1 - Real.exp (-rate / (D : ℝ)) := by
            have hneg : -rate / (D : ℝ) < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hr) hD_pos
            linarith [Real.exp_lt_one_iff.mpr hneg]
          have hbase_le : 1 - Real.exp (-rate / (D : ℝ)) ≤ 1 := by
            linarith [Real.exp_pos (-rate / (D : ℝ))]
          exact pow_le_pow_of_le_one hbase_nn hbase_le hcard_le
        rw [spawnBoxProb_def, hrec_prod]
        exact mul_le_mul_of_nonneg_left harr_prod (Real.exp_nonneg _)
    _ = (contactGraphicalMeasure (Fin d → ℤ)).real goodRect := hrect_prob.symm
    _ ≤ _ := measureReal_mono hgood_sub

/-- Starting from any finite infected set `S` on `intLatticeGraph d`, the probability that all
vertices in `S` recover before transmitting on `[0, 1]` (causing complete extinction at time `1`)
is at least `(killUnitProb d rate) ^ S.card`. -/
theorem contactGraphicalMeasure_real_kill_finset {d : ℕ} (S : Finset (Fin d → ℤ))
    {rate : ℝ} (hr : 0 < rate) :
    (killUnitProb d rate) ^ S.card ≤
      (contactGraphicalMeasure (Fin d → ℤ)).real
        {ω | (canonicalHarrisEnv rate ω).infectedSet
          (intLatticeGraph d) rate (S : Set _) 1 = ∅} := by
  classical
  let Irec : Finset (ContactStreamIndex (Fin d → ℤ)) := S.image Sum.inl
  let Iarr : Finset (ContactStreamIndex (Fin d → ℤ)) :=
    S.biUnion fun u ↦ (intLatticeNeighbors u).image fun w ↦ Sum.inr (u, w)
  have hdisj : Disjoint Irec Iarr := Finset.disjoint_left.mpr fun idx h1 h2 ↦ by
    simp only [Irec, Iarr, Finset.mem_image, Finset.mem_biUnion] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, _, _, h⟩ := h2; exact Sum.inl_ne_inr h.symm
  let I := Irec ∪ Iarr
  let coordEv : ContactStreamIndex (Fin d → ℤ) → Set (ℕ → ℝ)
    | .inl _ => {w | ∃ k : ℕ, streamArrival 1 k w ∈ Set.Ioc 0 1}
    | .inr _ => {w | ∀ k : ℕ, streamArrival rate k w ∉ Set.Icc 0 1}
  have hmeas_coord (idx : ContactStreamIndex (Fin d → ℤ)) : MeasurableSet (coordEv idx) := by
    cases idx with
    | inl v =>
      rw [show coordEv (.inl v) = ⋃ k : ℕ, streamArrival 1 k ⁻¹' Set.Ioc 0 1 from by
        ext; simp [coordEv]]
      exact MeasurableSet.iUnion fun k ↦ (measurable_streamArrival 1 k) measurableSet_Ioc
    | inr p =>
      rw [show coordEv (.inr p) = ⋂ k : ℕ, (streamArrival rate k ⁻¹' Set.Icc 0 1)ᶜ from by
        ext; simp [coordEv]]
      exact MeasurableSet.iInter fun k ↦ ((measurable_streamArrival rate k) measurableSet_Icc).compl
  let killRect : Set (ContactGraphicalSample (Fin d → ℤ)) := Set.pi (I : Set _) coordEv
  have hsub : killRect ⊆
      {ω | (canonicalHarrisEnv rate ω).infectedSet (intLatticeGraph d) rate (S : Set _) 1 = ∅} := by
    intro ω hω
    ext v
    simp only [Set.mem_empty_iff_false, iff_false, HarrisEnv.mem_infectedSet, not_exists, not_and]
    intro u hu hp
    cases hp with
    | residence _ hf =>
      obtain ⟨k, hk⟩ := hω (.inl v) (Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ hu)))
      exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hf _ ⟨hk.1.le, hk.2⟩
        ((mem_recoveries_canonicalHarrisEnv_iff rate ω v _).mpr ⟨k, rfl⟩)
    | @arrowStep _ m _ _ w _ hsm hmt _ ha _ =>
      obtain ⟨hadj, _, k, hk⟩ := (hasActiveArrow_canonicalHarrisEnv_iff _ rate ω u w m).mp ha
      have hw : w ∈ intLatticeNeighbors u := mem_intLatticeNeighbors.mpr hadj
      have hmem : Sum.inr (u, w) ∈ I := Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image_of_mem _ hw⟩)
      exact hω (.inr (u, w)) (Finset.mem_coe.mpr hmem) k (by rw [hk]; exact ⟨hsm, hmt⟩)
  have hrect_prob : (contactGraphicalMeasure (Fin d → ℤ)).real killRect =
      ∏ idx ∈ I, poissonStreamMeasure.real (coordEv idx) := by
    rw [measureReal_def, contactGraphicalMeasure_def,
      Measure.infinitePi_pi _ fun i _ ↦ hmeas_coord i, ENNReal.toReal_prod]
    rfl
  have hrec_prod : ∏ idx ∈ Irec, poissonStreamMeasure.real (coordEv idx) =
      (1 - Real.exp (-1)) ^ S.card := by
    rw [Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
    have hterm (u : Fin d → ℤ) :
        poissonStreamMeasure.real (coordEv (.inl u)) = 1 - Real.exp (-1) := by
      simpa [coordEv] using poissonStreamMeasure_real_existsArrival_Ioc one_pos le_rfl zero_le_one
    simp [hterm]
  have harr_prod : ∏ idx ∈ Iarr, poissonStreamMeasure.real (coordEv idx) =
      (Real.exp (-(2 * d : ℝ) * rate)) ^ S.card := by
    have hdisj_u : (S : Set (Fin d → ℤ)).PairwiseDisjoint (fun u ↦
        (intLatticeNeighbors u).image fun w ↦ (Sum.inr (u, w) : ContactStreamIndex _)) := by
      intro u₁ _ u₂ _ hne
      refine Finset.disjoint_left.mpr fun idx h1 h2 ↦ ?_
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2
      exact hne (Prod.mk.inj (Sum.inr.inj h)).1.symm
    rw [Finset.prod_biUnion hdisj_u]
    have hterm_u (u : Fin d → ℤ) :
        ∏ idx ∈ (intLatticeNeighbors u).image (fun w ↦ (Sum.inr (u, w) : ContactStreamIndex _)),
          poissonStreamMeasure.real (coordEv idx) = Real.exp (-(2 * d : ℝ) * rate) := by
      rw [Finset.prod_image (fun _ _ _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2)]
      have h1 (w : Fin d → ℤ) :
          poissonStreamMeasure.real (coordEv (.inr (u, w))) = Real.exp (-rate) := by
        simpa [coordEv] using poissonStreamMeasure_real_noArrival_Icc hr le_rfl zero_le_one
      simp_rw [h1, Finset.prod_const]
      rw [card_intLatticeNeighbors, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    simp [hterm_u]
  calc (killUnitProb d rate) ^ S.card
      = (1 - Real.exp (-1)) ^ S.card * (Real.exp (-(2 * d : ℝ) * rate)) ^ S.card := by
        rw [killUnitProb_def, mul_pow]
    _ = ∏ idx ∈ I, poissonStreamMeasure.real (coordEv idx) := by
        rw [Finset.prod_union hdisj, hrec_prod, harr_prod]
    _ = (contactGraphicalMeasure (Fin d → ℤ)).real killRect := hrect_prob.symm
    _ ≤ _ := measureReal_mono hsub

/-- Greedy packing lemma: any finite set `S ⊆ ℤ^d` of size at least `r * (4 * m + 1) ^ d`
contains `r` points whose closed $\ell_\infty$-balls of radius `m` are pairwise disjoint. -/
theorem exists_separated_subset_intLInf {d : ℕ} (m r : ℕ) :
    ∀ S : Finset (Fin d → ℤ), r * (4 * m + 1) ^ d ≤ S.card →
      ∃ T : Finset (Fin d → ℤ), T ⊆ S ∧ T.card = r ∧
        (T : Set (Fin d → ℤ)).PairwiseDisjoint (fun x ↦ intLInfBall x m) := by
  classical
  induction r with
  | zero => intro S _; exact ⟨∅, Finset.empty_subset S, rfl, by simp⟩
  | succ r ih =>
    intro S hS
    have hpos : 0 < S.card :=
      lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos r) (pow_pos (by omega) d)) hS
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    let S' := S \ intLInfBall x (2 * m)
    have hcard_ball : (intLInfBall x (2 * m)).card = (4 * m + 1) ^ d := by
      simpa [show 2 * (2 * m) + 1 = 4 * m + 1 by omega] using card_intLInfBall x (2 * m)
    have hS' : r * (4 * m + 1) ^ d ≤ S'.card := by
      have h1 : S.card ≤ S'.card + (intLInfBall x (2 * m)).card := by
        have hsub : S ⊆ S' ∪ intLInfBall x (2 * m) := fun y hy ↦ by
          by_cases h : y ∈ intLInfBall x (2 * m) <;> simp [S', hy, h]
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [hcard_ball] at h1
      have h2 : (r + 1) * (4 * m + 1) ^ d = r * (4 * m + 1) ^ d + (4 * m + 1) ^ d := by ring
      omega
    obtain ⟨T, hTS', hTcard, hTdisj⟩ := ih S' hS'
    have hxT : x ∉ T := fun hx' ↦
      (Finset.mem_sdiff.mp (hTS' hx')).2 (self_mem_intLInfBall x (2 * m))
    refine ⟨insert x T, Finset.insert_subset hx (hTS'.trans Finset.sdiff_subset),
      by rw [Finset.card_insert_of_notMem hxT, hTcard], ?_⟩
    rw [Finset.coe_insert]
    refine hTdisj.insert fun y hy _ ↦ ?_
    have hy_out : y ∉ intLInfBall x (2 * m) := (Finset.mem_sdiff.mp (hTS' hy)).2
    rw [mem_intLInfBall, not_le] at hy_out
    refine Finset.disjoint_left.mpr fun z hzx hzy ↦ ?_
    have h1 := mem_intLInfBall.mp hzx
    have h2 := mem_intLInfBall.mp hzy
    have htri := intLInfDist_triangle x z y
    rw [intLInfDist_comm z y] at htri
    omega

end SpawnKill

/-! ### Growth and creation of full balls at large integer times -/

section Growth

/-- Given `r` vertices in `T` with pairwise disjoint `m`-balls, the probability that at least one
`intLInfBall x m` ($x \in T$) becomes fully infected inside itself in `[0, 1]` is at least
`1 - (1 - spawnBoxProb d m rate) ^ T.card`. -/
theorem contactGraphicalMeasure_real_exists_spawn_of_disjoint {d : ℕ} (m : ℕ)
    (T : Finset (Fin d → ℤ))
    (hdisj : (T : Set (Fin d → ℤ)).PairwiseDisjoint (fun x ↦ intLInfBall x m))
    {rate : ℝ} (hr : 0 < rate) :
    (contactGraphicalMeasure (Fin d → ℤ)).real
        {ω | ∀ x ∈ T, ¬ ∀ v (hv : v ∈ intLInfBall x m),
          (canonicalHarrisEnv rate
            (comapGraphicalSample (Subtype.val : ↥(intLInfBall x m : Set _) → _) ω)).HasOpenPath
            ((intLatticeGraph d).induce (intLInfBall x m : Set _)) rate 0
              ⟨x, self_mem_intLInfBall x m⟩ 1 ⟨v, hv⟩} ≤
      (1 - spawnBoxProb d m rate) ^ T.card := by
  classical
  let μ := contactGraphicalMeasure (Fin d → ℤ)
  let blockFin (x : Fin d → ℤ) : Finset (ContactStreamIndex (Fin d → ℤ)) :=
    (intLInfBall x m).image Sum.inl ∪
      ((intLInfBall x m ×ˢ intLInfBall x m).image fun p ↦ Sum.inr p)
  have hmem_block_inl {x v : Fin d → ℤ} (hv : v ∈ intLInfBall x m) :
      Sum.inl v ∈ blockFin x :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)
  have hmem_block_inr {x u v : Fin d → ℤ} (hu : u ∈ intLInfBall x m) (hv : v ∈ intLInfBall x m) :
      Sum.inr (u, v) ∈ blockFin x :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩)
  let evX (x : Fin d → ℤ) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    {ω | ∀ v (hv : v ∈ intLInfBall x m),
      (canonicalHarrisEnv rate
        (comapGraphicalSample (Subtype.val : ↥(intLInfBall x m : Set _) → _) ω)).HasOpenPath
        ((intLatticeGraph d).induce (intLInfBall x m : Set _)) rate 0
          ⟨x, self_mem_intLInfBall x m⟩ 1 ⟨v, hv⟩}
  have hevX_meas (x : Fin d → ℤ) : MeasurableSet (evX x) := by
    let B : Finset (Fin d → ℤ) := intLInfBall x m
    have heq : evX x = ⋂ v : ↥(B : Set (Fin d → ℤ)),
        comapGraphicalSample (Subtype.val : ↥(B : Set (Fin d → ℤ)) → _) ⁻¹'
          {ω' | (canonicalHarrisEnv rate ω').HasOpenPath
            ((intLatticeGraph d).induce (B : Set (Fin d → ℤ))) rate 0
              ⟨x, self_mem_intLInfBall x m⟩ 1 v} := by
      ext ω; simp [evX, B]
    rw [heq]
    exact MeasurableSet.iInter fun v ↦
      (measurable_comapGraphicalSample _)
        (measurableSet_hasOpenPath ((intLatticeGraph d).induce (B : Set (Fin d → ℤ))) rate _ v
          measurable_const measurable_const)
  have hevX_pre (x : Fin d → ℤ) (I : Finset (ContactStreamIndex (Fin d → ℤ)))
      (hsub : blockFin x ⊆ I) :
      ∃ C : Set (I → ℕ → ℝ), MeasurableSet C ∧
        (evX x)ᶜ = (fun ω (i : I) ↦ ω i.1) ⁻¹' C := by
    let B : Finset (Fin d → ℤ) := intLInfBall x m
    let proj (f : I → ℕ → ℝ) : ContactGraphicalSample ↥(B : Set (Fin d → ℤ))
      | .inl v => f ⟨.inl v.1, hsub (hmem_block_inl v.2)⟩
      | .inr (u, v) => f ⟨.inr (u.1, v.1), hsub (hmem_block_inr u.2 v.2)⟩
    have hproj : Measurable proj :=
      measurable_pi_iff.mpr fun i ↦ match i with
        | .inl v => measurable_pi_apply _
        | .inr (u, v) => measurable_pi_apply _
    let Esub : Set (ContactGraphicalSample ↥(B : Set (Fin d → ℤ))) :=
      (⋂ v : ↥(B : Set (Fin d → ℤ)),
        {ω' | (canonicalHarrisEnv rate ω').HasOpenPath
          ((intLatticeGraph d).induce (B : Set (Fin d → ℤ))) rate 0
            ⟨x, self_mem_intLInfBall x m⟩ 1 v})ᶜ
    have hEsub_meas : MeasurableSet Esub :=
      (MeasurableSet.iInter fun v ↦
        measurableSet_hasOpenPath _ rate _ v measurable_const measurable_const).compl
    refine ⟨proj ⁻¹' Esub, hproj hEsub_meas, ?_⟩
    ext ω
    have hpeq : proj (fun i : I ↦ ω i.1) =
        comapGraphicalSample (Subtype.val : ↥(B : Set (Fin d → ℤ)) → _) ω := by
      funext i; rcases i with v | ⟨u, v⟩ <;> rfl
    simp [evX, Esub, hpeq, B]
  have hcoord : iIndepFun (fun i (ω : ContactGraphicalSample (Fin d → ℤ)) ↦ ω i) μ := by
    rw [show μ = Measure.infinitePi
        (fun _ : ContactStreamIndex (Fin d → ℤ) ↦ poissonStreamMeasure)
      from contactGraphicalMeasure_def _]
    exact iIndepFun_infinitePi (X := fun _ w ↦ w) (fun _ ↦ measurable_id)
  have hind_set : ∀ (S : Finset (Fin d → ℤ)),
      (S : Set (Fin d → ℤ)).PairwiseDisjoint (fun x ↦ intLInfBall x m) →
      μ.real (⋂ x ∈ S, (evX x)ᶜ) ≤ (1 - spawnBoxProb d m rate) ^ S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp [measureReal_def]
    | @insert x S' hxS' ih =>
      intro hSdisj
      have hS'disj : (S' : Set (Fin d → ℤ)).PairwiseDisjoint (fun y ↦ intLInfBall y m) :=
        hSdisj.subset (by simp)
      let I₁ := blockFin x
      let I₂ := S'.biUnion blockFin
      have hI_disj : Disjoint I₁ I₂ := by
        refine Finset.disjoint_left.mpr fun idx h1 h2 ↦ ?_
        obtain ⟨y, hyS', hy2⟩ := Finset.mem_biUnion.mp h2
        have hxy : x ≠ y := fun h ↦ hxS' (h ▸ hyS')
        have hball := hSdisj (Finset.mem_coe.mpr (Finset.mem_insert_self x S'))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hyS')) hxy
        rcases Finset.mem_union.mp h1 with h1l | h1r <;>
          rcases Finset.mem_union.mp hy2 with h2l | h2r
        · obtain ⟨v, hv1, rfl⟩ := Finset.mem_image.mp h1l
          obtain ⟨v', hv2, hvEq⟩ := Finset.mem_image.mp h2l
          exact Finset.disjoint_left.mp hball hv1 (Sum.inl.inj hvEq ▸ hv2)
        · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h1l
          obtain ⟨p, _, hpEq⟩ := Finset.mem_image.mp h2r
          exact Sum.inl_ne_inr hpEq.symm
        · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h1r
          obtain ⟨v, _, hvEq⟩ := Finset.mem_image.mp h2l
          exact Sum.inl_ne_inr hvEq
        · obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp h1r
          obtain ⟨p₂, hp₂, hpEq⟩ := Finset.mem_image.mp h2r
          have hp := Sum.inr.inj hpEq
          exact Finset.disjoint_left.mp hball (Finset.mem_product.mp hp₁).1
            ((Prod.mk.inj hp).1 ▸ (Finset.mem_product.mp hp₂).1)
      have hind12 := ProbabilityTheory.iIndepFun.indepFun_finset I₁ I₂ hI_disj hcoord
        (fun _ ↦ measurable_pi_apply _)
      obtain ⟨C₁, hC₁m, hC₁eq⟩ := hevX_pre x I₁ Finset.Subset.rfl
      have hC₂_each : ∀ y ∈ S', ∃ C : Set (I₂ → ℕ → ℝ), MeasurableSet C ∧
          (evX y)ᶜ = (fun ω (i : I₂) ↦ ω i.1) ⁻¹' C := fun y hy ↦
        hevX_pre y I₂ (Finset.subset_biUnion_of_mem blockFin hy)
      choose C₂ hC₂m hC₂eq using hC₂_each
      let C_S' : Set (I₂ → ℕ → ℝ) := ⋂ y : ↥(S' : Set _), C₂ y.1 y.2
      have hCS'_meas : MeasurableSet C_S' := MeasurableSet.iInter fun y ↦ hC₂m y.1 y.2
      have hCS'_eq : (⋂ y ∈ S', (evX y)ᶜ) = (fun ω (i : I₂) ↦ ω i.1) ⁻¹' C_S' := by
        ext ω
        simp only [C_S', Set.mem_iInter, Set.mem_preimage]
        exact ⟨fun h y ↦ by have hy := h y.1 y.2; rw [hC₂eq y.1 y.2] at hy; exact hy,
          fun h y hy ↦ by rw [hC₂eq y hy]; exact h ⟨y, hy⟩⟩
      have hmul : μ ((evX x)ᶜ ∩ ⋂ y ∈ S', (evX y)ᶜ) = μ (evX x)ᶜ * μ (⋂ y ∈ S', (evX y)ᶜ) := by
        rw [hC₁eq, hCS'_eq]
        exact hind12.measure_inter_preimage_eq_mul C₁ C_S' hC₁m hCS'_meas
      have hreal_mul : μ.real (⋂ y ∈ insert x S', (evX y)ᶜ) =
          μ.real (evX x)ᶜ * μ.real (⋂ y ∈ S', (evX y)ᶜ) := by
        have hins : (⋂ y ∈ insert x S', (evX y)ᶜ) = (evX x)ᶜ ∩ ⋂ y ∈ S', (evX y)ᶜ := by
          ext ω; simp
        rw [hins, measureReal_def, hmul, ENNReal.toReal_mul, ← measureReal_def,
          ← measureReal_def]
      have hx_le : μ.real (evX x)ᶜ ≤ 1 - spawnBoxProb d m rate := by
        rw [probReal_compl_eq_one_sub (hevX_meas x)]
        exact sub_le_sub_left
          (contactGraphicalMeasure_real_spawn_intLInfBall x x m (self_mem_intLInfBall x m) hr) 1
      rw [hreal_mul, Finset.card_insert_of_notMem hxS', pow_succ']
      exact mul_le_mul hx_le (ih hS'disj) measureReal_nonneg
        (sub_nonneg.mpr ((contactGraphicalMeasure_real_spawn_intLInfBall x x m
          (self_mem_intLInfBall x m) hr).trans measureReal_le_one))
  convert hind_set T hdisj using 2
  ext ω; simp [evX]

private lemma small_infectedSet_prob_lt {d : ℕ} (A : Finset (Fin d → ℤ))
    {rate : ℝ} (hr : 0 < rate) (K N : ℕ) {ε : ℝ}
    (hD : (contactGraphicalMeasure (Fin d → ℤ)).real
        {ω | ((canonicalHarrisEnv rate ω).infectedSet
            (intLatticeGraph d) rate (A : Set _) (N : ℝ)).Nonempty ∧
          (canonicalHarrisEnv rate ω).infectedSet
            (intLatticeGraph d) rate (A : Set _) ((N + 1 : ℕ) : ℝ) = ∅} <
      (killUnitProb d rate) ^ K * ε) :
    (contactGraphicalMeasure (Fin d → ℤ)).real
        {ω | ((canonicalHarrisEnv rate (pastTruncSample rate (N : ℝ) ω)).infectedSet
            (intLatticeGraph d) rate (A : Set _) (N : ℝ)).Nonempty ∧
          ∃ S : Finset (Fin d → ℤ), S.card ≤ K ∧
            (canonicalHarrisEnv rate (pastTruncSample rate (N : ℝ) ω)).infectedSet
              (intLatticeGraph d) rate (A : Set _) (N : ℝ) = (S : Set _)} < ε := by
  classical
  let μ := contactGraphicalMeasure (Fin d → ℤ)
  let G := intLatticeGraph d
  let q₀ := killUnitProb d rate
  have hq_pos : 0 < q₀ := killUnitProb_pos d rate
  let D_N : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    {ω | ((canonicalHarrisEnv rate ω).infectedSet G rate (A : Set _) (N : ℝ)).Nonempty ∧
      (canonicalHarrisEnv rate ω).infectedSet G rate (A : Set _) ((N + 1 : ℕ) : ℝ) = ∅}
  have hD_meas : MeasurableSet D_N := by
    have heq : D_N =
        {ω | ((canonicalHarrisEnv rate ω).infectedSet G rate (A : Set _) (N : ℝ)).Nonempty} ∩
        {ω | ((canonicalHarrisEnv rate ω).infectedSet
          G rate (A : Set _) ((N + 1 : ℕ) : ℝ)).Nonempty}ᶜ := by
      ext ω; simp [D_N, Set.not_nonempty_iff_eq_empty]
    rw [heq]
    exact (measurableSet_nonempty_infectedSet G rate (A : Set _) measurable_const).inter
      (measurableSet_nonempty_infectedSet G rate (A : Set _) measurable_const).compl
  let ξ_past (ω : ContactGraphicalSample (Fin d → ℤ)) : Set (Fin d → ℤ) :=
    (canonicalHarrisEnv rate (pastTruncSample rate (N : ℝ) ω)).infectedSet
      G rate (A : Set _) (N : ℝ)
  let Small : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    {ω | (ξ_past ω).Nonempty ∧ ∃ S : Finset (Fin d → ℤ), S.card ≤ K ∧ ξ_past ω = (S : Set _)}
  let FS : Set (Finset (Fin d → ℤ)) := {S | S.Nonempty ∧ S.card ≤ K}
  let Sl (S : Finset (Fin d → ℤ)) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    {ω | ξ_past ω = (S : Set _)}
  have hSl_pre (S : Finset (Fin d → ℤ)) :
      ∃ B_S, MeasurableSet B_S ∧ Sl S = pastTruncSample rate (N : ℝ) ⁻¹' B_S := by
    refine ⟨(⋂ v ∈ S,
          {ω | v ∈ (canonicalHarrisEnv rate ω).infectedSet G rate (A : Set _) (N : ℝ)}) ∩
        (⋂ v ∈ (S : Set _)ᶜ,
          {ω | v ∈ (canonicalHarrisEnv rate ω).infectedSet G rate (A : Set _) (N : ℝ)}ᶜ),
      ?_, ?_⟩
    · exact (MeasurableSet.biInter (Finset.countable_toSet S) fun v _ ↦
          measurableSet_mem_infectedSet G rate (A : Set _) v measurable_const).inter
        (MeasurableSet.biInter (Set.to_countable _) fun v _ ↦
          (measurableSet_mem_infectedSet G rate (A : Set _) v measurable_const).compl)
    · ext ω
      simp only [Sl, ξ_past, Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff, Finset.mem_coe, Set.ext_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨fun v hv ↦ (h v).mpr hv, fun v hv hm ↦ hv ((h v).mp hm)⟩,
        fun ⟨h1, h2⟩ v ↦ ⟨fun hm ↦ by_contra fun hv ↦ h2 v hv hm, h1 v⟩⟩
  have hSl_meas (S : Finset (Fin d → ℤ)) : MeasurableSet (Sl S) := by
    obtain ⟨B_S, hBS, hEq⟩ := hSl_pre S
    exact hEq ▸ (measurable_pastTruncSample rate (N : ℝ)) hBS
  have hSmall_eq : Small = ⋃ S ∈ FS, Sl S := by
    ext ω
    simp only [Small, Sl, FS, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hne, S, hcard, hEq⟩
      exact ⟨S, ⟨Finset.coe_nonempty.mp (hEq ▸ hne), hcard⟩, hEq⟩
    · rintro ⟨S, ⟨hne, hcard⟩, hEq⟩
      exact ⟨hEq.symm ▸ Finset.coe_nonempty.mpr hne, S, hcard, hEq⟩
  have hKill (S : Finset (Fin d → ℤ)) (hS : S ∈ FS) :
      q₀ ^ K * μ.real (Sl S) ≤ μ.real (Sl S ∩ D_N) := by
    let K_S : Set (ContactGraphicalSample (Fin d → ℤ)) :=
      {ω | (canonicalHarrisEnv rate ω).infectedSet G rate (S : Set _) 1 = ∅}
    have hKS_meas : MeasurableSet K_S := by
      rw [show K_S =
          {ω | ((canonicalHarrisEnv rate ω).infectedSet G rate (S : Set _) 1).Nonempty}ᶜ
        from by ext; simp [K_S, Set.not_nonempty_iff_eq_empty]]
      exact (measurableSet_nonempty_infectedSet G rate (S : Set _) measurable_const).compl
    have hae_sub : ∀ᵐ ω ∂μ, ω ∈ Sl S ∩ bgmeShiftSample rate (N : ℝ) ⁻¹' K_S →
        ω ∈ Sl S ∩ D_N := by
      filter_upwards [ae_pastTruncSample_hasOpenPath_iff G rate (Nat.cast_nonneg N),
        ae_infectedSet_add_eq_timeShiftSample G rate (A : Set _) (Nat.cast_nonneg N) zero_le_one]
        with ω hpast hadd ⟨h1, h2⟩
      have heq :
          (canonicalHarrisEnv rate ω).infectedSet G rate (A : Set _) (N : ℝ) = ξ_past ω := by
        ext v; simp only [ξ_past, HarrisEnv.mem_infectedSet]
        exact exists_congr fun u ↦ and_congr_right fun _ ↦ (hpast le_rfl).symm
      have h1' : ξ_past ω = (S : Set _) := h1
      have h2' : (canonicalHarrisEnv rate (bgmeShiftSample rate (N : ℝ) ω)).infectedSet
          G rate (S : Set _) 1 = ∅ := h2
      refine ⟨h1, ?_, ?_⟩
      · rw [heq, h1']
        exact Finset.coe_nonempty.mpr hS.1
      · rw [Nat.cast_add, Nat.cast_one, hadd]
        change (canonicalHarrisEnv rate (bgmeShiftSample rate (N : ℝ) ω)).infectedSet
          G rate (ξ_past ω) 1 = ∅
        rw [h1']
        exact h2'
    have hle_ae : μ.real (Sl S ∩ bgmeShiftSample rate (N : ℝ) ⁻¹' K_S) ≤ μ.real (Sl S ∩ D_N) :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hae_sub)
    have hind : μ (Sl S ∩ bgmeShiftSample rate (N : ℝ) ⁻¹' K_S) =
        μ (Sl S) * μ (bgmeShiftSample rate (N : ℝ) ⁻¹' K_S) := by
      obtain ⟨B_S, hBS, hEq⟩ := hSl_pre S
      rw [hEq]
      exact (indepFun_pastTruncSample_timeShiftSample rate (N : ℝ)).measure_inter_preimage_eq_mul
        B_S K_S hBS hKS_meas
    have hq_le : q₀ ^ K ≤ μ.real K_S := by
      have hq1 : q₀ ≤ 1 := by
        have := contactGraphicalMeasure_real_kill_finset ({0} : Finset (Fin d → ℤ)) hr
        simpa [q₀] using this.trans measureReal_le_one
      exact (pow_le_pow_of_le_one hq_pos.le hq1 hS.2).trans
        (contactGraphicalMeasure_real_kill_finset S hr)
    calc q₀ ^ K * μ.real (Sl S)
        ≤ μ.real K_S * μ.real (Sl S) := mul_le_mul_of_nonneg_right hq_le measureReal_nonneg
      _ = μ.real (Sl S) * μ.real (bgmeShiftSample rate (N : ℝ) ⁻¹' K_S) := by
          rw [mul_comm, (bgasurePreserving_timeShiftSample rate (N : ℝ)).measureReal_preimage
            hKS_meas.nullMeasurableSet]
      _ = μ.real (Sl S ∩ bgmeShiftSample rate (N : ℝ) ⁻¹' K_S) := by
          simp only [measureReal_def, hind, ENNReal.toReal_mul]
      _ ≤ μ.real (Sl S ∩ D_N) := hle_ae
  have hdisj_Sl : FS.PairwiseDisjoint Sl := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (Finset.coe_injective (h1.symm.trans h2))
  have hSmall_mul : q₀ ^ K * μ.real Small ≤ μ.real D_N := by
    rw [hSmall_eq]
    have h1 : μ (⋃ S ∈ FS, Sl S) = ∑' S : FS, μ (Sl S.1) := by
      rw [Set.biUnion_eq_iUnion, measure_iUnion]
      · intro a b hab; exact hdisj_Sl a.2 b.2 (fun h ↦ hab (Subtype.ext h))
      · intro a; exact hSl_meas a.1
    have h2 : ∑' S : FS, μ (Sl S.1 ∩ D_N) ≤ μ D_N := by
      rw [← measure_iUnion]
      · exact measure_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_right)
      · intro a b hab
        exact (hdisj_Sl a.2 b.2 (fun h ↦ hab (Subtype.ext h))).mono
          Set.inter_subset_left Set.inter_subset_left
      · intro a; exact (hSl_meas a.1).inter hD_meas
    have hsum_Sl : Summable (fun S : FS ↦ μ.real (Sl S.1)) :=
      ENNReal.summable_toReal (by rw [← h1]; exact measure_ne_top μ _)
    have hsum_inter : Summable (fun S : FS ↦ μ.real (Sl S.1 ∩ D_N)) :=
      ENNReal.summable_toReal (ne_top_of_le_ne_top (measure_ne_top μ _) h2)
    have hreal1 : μ.real (⋃ S ∈ FS, Sl S) = ∑' S : FS, μ.real (Sl S.1) := by
      rw [measureReal_def, h1, ENNReal.tsum_toReal_eq fun S ↦ measure_ne_top μ _]; rfl
    have hreal2 : ∑' S : FS, μ.real (Sl S.1 ∩ D_N) ≤ μ.real D_N := by
      simp_rw [measureReal_def]
      rw [← ENNReal.tsum_toReal_eq fun S ↦ measure_ne_top μ _]
      exact ENNReal.toReal_mono (measure_ne_top μ _) h2
    rw [hreal1, ← tsum_mul_left]
    refine le_trans ?_ hreal2
    exact Summable.tsum_le_tsum (fun S ↦ hKill S.1 S.2) (hsum_Sl.mul_left (q₀ ^ K)) hsum_inter
  nlinarith [pow_pos hq_pos K]

private lemma large_infectedSet_diff_ball_prob_le {d : ℕ} (A : Finset (Fin d → ℤ))
    {rate : ℝ} (hr : 0 < rate) (m r N : ℕ) :
    (contactGraphicalMeasure (Fin d → ℤ)).real
        ({ω | ∃ S : Finset (Fin d → ℤ), S.card = r * (4 * m + 1) ^ d ∧
            (S : Set _) ⊆ (canonicalHarrisEnv rate (pastTruncSample rate (N : ℝ) ω)).infectedSet
              (intLatticeGraph d) rate (A : Set _) (N : ℝ)} \
          {ω | ∃ z : Fin d → ℤ, (intLInfBall z m : Set _) ⊆
            (canonicalHarrisEnv rate ω).infectedSet
              (intLatticeGraph d) rate (A : Set _) ((N + 1 : ℕ) : ℝ)}) ≤
      (1 - spawnBoxProb d m rate) ^ r := by
  classical
  let μ := contactGraphicalMeasure (Fin d → ℤ)
  let G := intLatticeGraph d
  let K : ℕ := r * (4 * m + 1) ^ d
  let p_s := spawnBoxProb d m rate
  have hp_le : p_s ≤ 1 :=
    (contactGraphicalMeasure_real_spawn_intLInfBall (0 : Fin d → ℤ) 0 m
      (self_mem_intLInfBall 0 m) hr).trans measureReal_le_one
  let ξ_past (ω : ContactGraphicalSample (Fin d → ℤ)) : Set (Fin d → ℤ) :=
    (canonicalHarrisEnv rate (pastTruncSample rate (N : ℝ) ω)).infectedSet
      G rate (A : Set _) (N : ℝ)
  let Large : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    {ω | ∃ S : Finset (Fin d → ℤ), S.card = K ∧ (S : Set _) ⊆ ξ_past ω}
  let BallEv : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    {ω | ∃ z : Fin d → ℤ, (intLInfBall z m : Set _) ⊆
      (canonicalHarrisEnv rate ω).infectedSet G rate (A : Set _) ((N + 1 : ℕ) : ℝ)}
  let enc := Encodable.ofCountable (Finset (Fin d → ℤ))
  let F_K (n : ℕ) : Option (Finset (Fin d → ℤ)) := @Encodable.decode _ enc n
  let goodS (S : Finset (Fin d → ℤ)) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    {ω | S.card = K ∧ (S : Set _) ⊆ ξ_past ω}
  have hgoodS_pre (S : Finset (Fin d → ℤ)) :
      ∃ B_S, MeasurableSet B_S ∧ goodS S = pastTruncSample rate (N : ℝ) ⁻¹' B_S := by
    refine ⟨{ω | S.card = K} ∩ ⋂ v ∈ S,
        {ω | v ∈ (canonicalHarrisEnv rate ω).infectedSet G rate (A : Set _) (N : ℝ)},
      (MeasurableSet.const _).inter (MeasurableSet.biInter (Finset.countable_toSet S) fun v _ ↦
        measurableSet_mem_infectedSet G rate (A : Set _) v measurable_const), ?_⟩
    ext ω; simp [goodS, ξ_past, Set.subset_def]
  let slice (n : ℕ) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    match F_K n with
    | none => ∅
    | some S => goodS S \ ⋃ j < n, match F_K j with | none => ∅ | some S' => goodS S'
  have hslice_pre (n : ℕ) :
      ∃ B_n, MeasurableSet B_n ∧ slice n = pastTruncSample rate (N : ℝ) ⁻¹' B_n := by
    have hopt (j : ℕ) : ∃ B_j, MeasurableSet B_j ∧
        (match F_K j with | none => ∅ | some S' => goodS S') =
          pastTruncSample rate (N : ℝ) ⁻¹' B_j := by
      cases h : F_K j with
      | none => exact ⟨∅, MeasurableSet.empty, rfl⟩
      | some S' => exact hgoodS_pre S'
    choose B_j hBj hBjeq using hopt
    cases h : F_K n with
    | none => exact ⟨∅, MeasurableSet.empty, by simp [slice, h]⟩
    | some S =>
      obtain ⟨B_S, hBS, hBSeq⟩ := hgoodS_pre S
      refine ⟨B_S \ ⋃ j < n, B_j j,
        hBS.diff (MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ hBj j), ?_⟩
      simp only [slice, h, hBSeq, Set.preimage_sdiff, Set.preimage_iUnion]
      congr 1
      ext ω; simp [hBjeq]
  have hslice_disj : Pairwise (Disjoint on slice) := by
    intro a b hab
    wlog hlt : a < b generalizing a b
    · exact (this hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)).symm
    refine Set.disjoint_left.mpr fun ω ha hb ↦ ?_
    cases hFa : F_K a with
    | none => simp [slice, hFa] at ha
    | some Sa =>
      cases hFb : F_K b with
      | none => simp [slice, hFb] at hb
      | some Sb =>
        simp only [slice, hFa, hFb, Set.mem_sdiff, Set.mem_iUnion] at ha hb
        exact hb.2 ⟨a, hlt, by simpa [hFa] using ha.1⟩
  have hLarge_eq : Large = ⋃ n : ℕ, slice n := by
    ext ω
    simp only [Large, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨S, hcard, hsub⟩
      have hex : ∃ n : ℕ, ω ∈ match F_K n with | none => ∅ | some S' => goodS S' := by
        refine ⟨@Encodable.encode _ enc S, ?_⟩
        simp [F_K, Encodable.encodek, goodS, hcard, hsub]
      let n := Nat.find hex
      have hn : ω ∈ match F_K n with | none => ∅ | some S' => goodS S' := Nat.find_spec hex
      refine ⟨n, ?_⟩
      cases hFn : F_K n with
      | none => rw [hFn] at hn; exact hn.elim
      | some Sn =>
        rw [hFn] at hn
        simp only [slice, hFn, Set.mem_sdiff, Set.mem_iUnion]
        refine ⟨hn, ?_⟩
        rintro ⟨j, hj, hmem⟩
        exact Nat.find_min hex hj hmem
    · rintro ⟨n, hn⟩
      cases hFn : F_K n with
      | none => simp only [slice, hFn] at hn; exact hn.elim
      | some Sn =>
        simp only [slice, hFn, Set.mem_sdiff] at hn
        exact ⟨Sn, hn.1.1, hn.1.2⟩
  have hslice_bound (n : ℕ) : μ.real (slice n \ BallEv) ≤ (1 - p_s) ^ r * μ.real (slice n) := by
    obtain ⟨B_n, hBn, hBn_eq⟩ := hslice_pre n
    cases hFn : F_K n with
    | none => simp [slice, hFn]
    | some S =>
      by_cases hcard : S.card = K
      · obtain ⟨T, hTS, hTcard, hTdisj⟩ := exists_separated_subset_intLInf m r S hcard.ge
        let FailT : Set (ContactGraphicalSample (Fin d → ℤ)) :=
          {ω | ∀ x ∈ T, ¬ ∀ v (hv : v ∈ intLInfBall x m),
            (canonicalHarrisEnv rate
              (comapGraphicalSample (Subtype.val : ↥(intLInfBall x m : Set _) → _) ω)).HasOpenPath
              ((intLatticeGraph d).induce (intLInfBall x m : Set _)) rate 0
                ⟨x, self_mem_intLInfBall x m⟩ 1 ⟨v, hv⟩}
        have hFailT_meas : MeasurableSet FailT := by
          have heq : FailT = ⋂ x ∈ T, (⋂ v : ↥(intLInfBall x m : Set (Fin d → ℤ)),
              comapGraphicalSample (Subtype.val : ↥(intLInfBall x m : Set (Fin d → ℤ)) → _) ⁻¹'
                {ω' | (canonicalHarrisEnv rate ω').HasOpenPath
                  ((intLatticeGraph d).induce (intLInfBall x m : Set (Fin d → ℤ))) rate 0
                    ⟨x, self_mem_intLInfBall x m⟩ 1 v})ᶜ := by
            ext ω; simp [FailT]
          rw [heq]
          exact MeasurableSet.biInter (Finset.countable_toSet T) fun x _ ↦
            (MeasurableSet.iInter fun v ↦ (measurable_comapGraphicalSample _)
              (measurableSet_hasOpenPath _ rate _ v measurable_const measurable_const)).compl
        have hae_sub : ∀ᵐ ω ∂μ, ω ∈ slice n \ BallEv →
            ω ∈ slice n ∩ bgmeShiftSample rate (N : ℝ) ⁻¹' FailT := by
          filter_upwards [ae_infectedSet_add_eq_timeShiftSample G rate (A : Set _)
            (Nat.cast_nonneg N) zero_le_one] with ω hadd ⟨hsn, hnotB⟩
          refine ⟨hsn, ?_⟩
          intro x hxT hspawn
          apply hnotB
          refine ⟨x, fun v hv ↦ ?_⟩
          rw [Nat.cast_add, Nat.cast_one, hadd]
          have hx_past : x ∈ ξ_past ω := by
            have hSsub : (S : Set _) ⊆ ξ_past ω := by
              simp only [slice, hFn, Set.mem_sdiff, goodS] at hsn; exact hsn.1.2
            exact hSsub (hTS hxT)
          have hp_ind := hspawn v hv
          rw [canonicalHarrisEnv_comapGraphicalSample] at hp_ind
          exact ⟨x, hx_past, hp_ind.map_hom (SimpleGraph.Hom.comap Subtype.val G)⟩
        have hle_ae : μ.real (slice n \ BallEv) ≤
            μ.real (slice n ∩ bgmeShiftSample rate (N : ℝ) ⁻¹' FailT) :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hae_sub)
        have hind : μ (slice n ∩ bgmeShiftSample rate (N : ℝ) ⁻¹' FailT) =
            μ (slice n) * μ (bgmeShiftSample rate (N : ℝ) ⁻¹' FailT) := by
          rw [hBn_eq]
          exact (indepFun_pastTruncSample_timeShiftSample rate
            (N : ℝ)).measure_inter_preimage_eq_mul B_n FailT hBn hFailT_meas
        have hFailT_le : μ.real FailT ≤ (1 - p_s) ^ r := by
          rw [← hTcard]
          exact contactGraphicalMeasure_real_exists_spawn_of_disjoint m T hTdisj hr
        calc μ.real (slice n \ BallEv)
            ≤ μ.real (slice n ∩ bgmeShiftSample rate (N : ℝ) ⁻¹' FailT) := hle_ae
          _ = μ.real (slice n) * μ.real FailT := by
              rw [measureReal_def, hind, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
                (bgasurePreserving_timeShiftSample rate (N : ℝ)).measureReal_preimage
                  hFailT_meas.nullMeasurableSet]
          _ ≤ μ.real (slice n) * (1 - p_s) ^ r :=
              mul_le_mul_of_nonneg_left hFailT_le measureReal_nonneg
          _ = (1 - p_s) ^ r * μ.real (slice n) := mul_comm _ _
      · have hemp : slice n = ∅ := by
          ext ω; simp [slice, hFn, goodS, hcard]
        simp [hemp]
  have hslice_meas (n : ℕ) : MeasurableSet (slice n) := by
    obtain ⟨B_n, hBn, hEq⟩ := hslice_pre n
    exact hEq ▸ (measurable_pastTruncSample rate (N : ℝ)) hBn
  have hBall_meas : MeasurableSet BallEv := by
    have heq : BallEv = ⋃ z : Fin d → ℤ, ⋂ v ∈ intLInfBall z m,
        {ω | v ∈ (canonicalHarrisEnv rate ω).infectedSet
          G rate (A : Set _) ((N + 1 : ℕ) : ℝ)} := by
      ext ω; simp [BallEv, Set.subset_def]
    rw [heq]
    exact MeasurableSet.iUnion fun z ↦ MeasurableSet.biInter (Finset.countable_toSet _) fun v _ ↦
      measurableSet_mem_infectedSet G rate (A : Set _) v measurable_const
  have h1 : μ (Large \ BallEv) = ∑' n : ℕ, μ (slice n \ BallEv) := by
    rw [hLarge_eq, Set.iUnion_sdiff, measure_iUnion]
    · exact hslice_disj.mono fun _ _ h ↦ h.mono Set.sdiff_subset Set.sdiff_subset
    · exact fun n ↦ (hslice_meas n).diff hBall_meas
  have h2 : ∑' n : ℕ, μ (slice n) = μ Large := by
    rw [hLarge_eq, measure_iUnion hslice_disj hslice_meas]
  have hsum1 : Summable (fun n : ℕ ↦ μ.real (slice n \ BallEv)) :=
    ENNReal.summable_toReal (by rw [← h1]; exact measure_ne_top μ _)
  have hsum2 : Summable (fun n : ℕ ↦ μ.real (slice n)) :=
    ENNReal.summable_toReal (by rw [h2]; exact measure_ne_top μ _)
  have hle_sum : μ.real (Large \ BallEv) ≤ (1 - p_s) ^ r * μ.real Large := by
    rw [measureReal_def, h1, ENNReal.tsum_toReal_eq fun n ↦ measure_ne_top μ _,
      measureReal_def, ← h2, ENNReal.tsum_toReal_eq fun n ↦ measure_ne_top μ _, ← tsum_mul_left]
    exact hsum1.tsum_le_tsum hslice_bound (hsum2.mul_left _)
  calc μ.real (Large \ BallEv)
      ≤ (1 - p_s) ^ r * μ.real Large := hle_sum
    _ ≤ (1 - p_s) ^ r * 1 :=
      mul_le_mul_of_nonneg_left measureReal_le_one (pow_nonneg (by linarith) r)
    _ = (1 - p_s) ^ r := mul_one _

/-- Growth and ball-spawning at large integer times: for any finite initial set `A`, `rate > 0`,
ball radius `m`, and tolerance `ε > 0`, there exists `N₀` such that for all `N ≥ N₀`, the event
`S_global(A)` without a full infected ball `intLInfBall z m` at time `N + 1` has prob `< ε`. -/
theorem tendsto_globalSurvivalEvent_diff_exists_intLInfBall {d : ℕ} (A : Finset (Fin d → ℤ))
    {rate : ℝ} (hr : 0 < rate) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (contactGraphicalMeasure (Fin d → ℤ)).real
        (globalSurvivalEvent (intLatticeGraph d) rate (A : Set _) \
          {ω | ∃ z : Fin d → ℤ, (intLInfBall z m : Set _) ⊆
            (canonicalHarrisEnv rate ω).infectedSet
              (intLatticeGraph d) rate (A : Set _) ((N + 1 : ℕ) : ℝ)}) < ε := by
  classical
  let μ := contactGraphicalMeasure (Fin d → ℤ)
  let G := intLatticeGraph d
  let p_s := spawnBoxProb d m rate
  have hp_pos : 0 < p_s := spawnBoxProb_pos d m hr
  obtain ⟨r, hr_pow⟩ := exists_pow_lt_of_lt_one (half_pos hε) (show 1 - p_s < 1 by linarith)
  let K : ℕ := r * (4 * m + 1) ^ d
  let q₀ := killUnitProb d rate
  have hq_pos : 0 < q₀ := killUnitProb_pos d rate
  let D (N : ℕ) : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    {ω | ((canonicalHarrisEnv rate ω).infectedSet G rate (A : Set _) (N : ℝ)).Nonempty ∧
      (canonicalHarrisEnv rate ω).infectedSet G rate (A : Set _) ((N + 1 : ℕ) : ℝ) = ∅}
  have hD_meas (N : ℕ) : MeasurableSet (D N) := by
    have heq : D N =
        {ω | ((canonicalHarrisEnv rate ω).infectedSet G rate (A : Set _) (N : ℝ)).Nonempty} ∩
        {ω | ((canonicalHarrisEnv rate ω).infectedSet
          G rate (A : Set _) ((N + 1 : ℕ) : ℝ)).Nonempty}ᶜ := by
      ext ω; simp [D, Set.not_nonempty_iff_eq_empty]
    rw [heq]
    exact (measurableSet_nonempty_infectedSet G rate (A : Set _) measurable_const).inter
      (measurableSet_nonempty_infectedSet G rate (A : Set _) measurable_const).compl
  have hD_disj : Pairwise (Disjoint on D) := by
    intro a b hab
    wlog hlt : a < b generalizing a b
    · exact (this hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)).symm
    refine Set.disjoint_left.mpr fun ω ha hb ↦ ?_
    obtain ⟨v, u, huA, hp⟩ := hb.1
    have hle : ((a + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    obtain ⟨w, hpw, _⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid (Nat.cast_nonneg _) hle).mp hp
    have hmem : w ∈ (canonicalHarrisEnv rate ω).infectedSet G rate (A : Set _) ((a + 1 : ℕ) : ℝ) :=
      ⟨u, huA, hpw⟩
    rw [ha.2] at hmem
    exact hmem
  have hD_sum : Summable (fun N : ℕ ↦ μ.real (D N)) := by
    have hle : ∑' N : ℕ, μ (D N) ≤ 1 := by
      rw [← measure_iUnion hD_disj hD_meas]
      exact prob_le_one
    exact ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle)
  have hD_zero : Tendsto (fun N : ℕ ↦ μ.real (D N)) atTop (𝓝 0) := hD_sum.tendsto_atTop_zero
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hD_zero (q₀ ^ K * (ε / 2))
    (mul_pos (pow_pos hq_pos K) (half_pos hε))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hN_small : μ.real (D N) < q₀ ^ K * (ε / 2) := by
    have h := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
    exact h
  let ξ_past (ω : ContactGraphicalSample (Fin d → ℤ)) : Set (Fin d → ℤ) :=
    (canonicalHarrisEnv rate (pastTruncSample rate (N : ℝ) ω)).infectedSet
      G rate (A : Set _) (N : ℝ)
  let Small : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    {ω | (ξ_past ω).Nonempty ∧ ∃ S : Finset (Fin d → ℤ), S.card ≤ K ∧ ξ_past ω = (S : Set _)}
  let Large : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    {ω | ∃ S : Finset (Fin d → ℤ), S.card = K ∧ (S : Set _) ⊆ ξ_past ω}
  let BallEv : Set (ContactGraphicalSample (Fin d → ℤ)) :=
    {ω | ∃ z : Fin d → ℤ, (intLInfBall z m : Set _) ⊆
      (canonicalHarrisEnv rate ω).infectedSet G rate (A : Set _) ((N + 1 : ℕ) : ℝ)}
  have hSmall_lt : μ.real Small < ε / 2 := small_infectedSet_prob_lt A hr K N hN_small
  have hLarge_lt : μ.real (Large \ BallEv) < ε / 2 :=
    (large_infectedSet_diff_ball_prob_le A hr m r N).trans_lt hr_pow
  have hae_cover : ∀ᵐ ω ∂μ, ω ∈ globalSurvivalEvent G rate (A : Set _) \ BallEv →
      ω ∈ Small ∪ (Large \ BallEv) := by
    filter_upwards [ae_pastTruncSample_hasOpenPath_iff G rate (Nat.cast_nonneg N)]
      with ω hpast ⟨hsurv, hnotB⟩
    have hne : (ξ_past ω).Nonempty := by
      obtain ⟨v, u, huA, hp⟩ := hsurv (N : ℝ) (Nat.cast_nonneg N)
      exact ⟨v, u, huA, (hpast le_rfl).mpr hp⟩
    by_cases hL : ω ∈ Large
    · exact Or.inr ⟨hL, hnotB⟩
    · left
      refine ⟨hne, ?_⟩
      have hfin : (ξ_past ω).Finite := by
        by_contra hinf
        obtain ⟨S, hSsub, hScard⟩ := (Set.Infinite.exists_subset_card_eq hinf K)
        exact hL ⟨S, hScard, hSsub⟩
      refine ⟨hfin.toFinset, ?_, by simp⟩
      by_contra hgt
      push Not at hgt
      obtain ⟨S, hSS, hScard⟩ := Finset.exists_subset_card_eq hgt.le
      exact hL ⟨S, hScard, fun x hx ↦ hfin.mem_toFinset.mp (hSS hx)⟩
  have hle_tot : μ.real (globalSurvivalEvent G rate (A : Set _) \ BallEv) ≤
      μ.real Small + μ.real (Large \ BallEv) :=
    (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hae_cover)).trans
      (measureReal_union_le _ _)
  linarith

end Growth

end ProbabilityTheory
