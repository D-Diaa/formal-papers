module

public import PaperLib.Probability.Percolation.DirectedLPP.Basic
public import PaperLib.Probability.Percolation.DisjointOccurrenceReal
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

import PaperLib.Probability.Percolation.HalfSpaceLPP.Basic
import Mathlib.Dynamics.Ergodic.Function
import TauCeti.MeasureTheory.Constructions.CylinderApproximation
import TauCeti.Probability.Independence.InfinitePi

/-!
# Full-Space Directed Last-Passage Percolation on $\mathbb{Z}^2$: Ergodicity and Geodesics

Measure-theoretic, ergodic, uniqueness, and rightmost-geodesic foundations under standard Lean
axioms for point-to-point directed last-passage percolation on $\mathbb{Z} \times \mathbb{Z}$
under i.i.d. product laws `lppMeasure ρ`:

1. **Product laws, lattice shifts, transpose symmetry, and ergodicity**:
   `lppMeasure`, `lppShift`, `lppTranspose`, `measurePreserving_lppShift`,
   `measurePreserving_lppTranspose`, `ergodic_lppShift`, box/disjoint-support independence
   (`lppMeasure_inter_eq_mul_of_piDependsOn`, `iIndepSet_of_piDependsOn`,
   `iIndepFun_of_dependsOn`, `indepFun_of_dependsOn`).
2. **Almost-sure uniqueness of geodesics**: `HasDistinctFiniteBoxSums`,
   `ae_hasDistinctFiniteBoxSums`, `HasDistinctFiniteBoxSums.geodesic_unique`, and
   `HasDistinctFiniteBoxSums.eq_of_isUpRightPath_weight_eq`.
3. **Deterministic rightmost geodesics**: `IsGeodesic`, `gridLPP_dp_start`,
   `lppRightGeodesic`, `isGeodesic_lppRightGeodesic`, `IsGeodesic.fst_le_lppRightGeodesic`,
   and `HasDistinctFiniteBoxSums.geodesic_eq_lppRightGeodesic`.

## Main declarations

- `PaperLib.ProbabilityTheory.lppMeasure`, `PaperLib.ProbabilityTheory.lppShift`,
  `PaperLib.ProbabilityTheory.lppTranspose`,
  `PaperLib.ProbabilityTheory.measurePreserving_lppShift`,
  `PaperLib.ProbabilityTheory.ergodic_lppShift`,
  `PaperLib.ProbabilityTheory.iIndepFun_of_dependsOn`,
  `PaperLib.ProbabilityTheory.indepFun_of_dependsOn`.
- `PaperLib.ProbabilityTheory.HasDistinctFiniteBoxSums`,
  `PaperLib.ProbabilityTheory.ae_hasDistinctFiniteBoxSums`.
- `PaperLib.ProbabilityTheory.IsGeodesic`, `PaperLib.ProbabilityTheory.gridLPP_dp_start`,
  `PaperLib.ProbabilityTheory.lppRightGeodesic`,
  `PaperLib.ProbabilityTheory.isGeodesic_lppRightGeodesic`,
  `PaperLib.ProbabilityTheory.IsGeodesic.fst_le_lppRightGeodesic`,
  `PaperLib.ProbabilityTheory.HasDistinctFiniteBoxSums.geodesic_eq_lppRightGeodesic`.
-/

public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal symmDiff

namespace PaperLib.ProbabilityTheory

/-! ### 1. Product Law, Lattice Shifts, Transpose, Independence, and Ergodicity -/

section MeasureAndErgodicity

/-- Infinite i.i.d. product probability law $\rho^{\otimes \mathbb{Z}^2}$ on site weight
configurations $\omega : \mathbb{Z} \times \mathbb{Z} \to \mathbb{R}$. -/
noncomputable def lppMeasure (ρ : Measure ℝ) : Measure (ℤ × ℤ → ℝ) :=
  Measure.infinitePi fun _ : ℤ × ℤ ↦ ρ

lemma lppMeasure_def (ρ : Measure ℝ) :
    lppMeasure ρ = Measure.infinitePi fun _ : ℤ × ℤ ↦ ρ := by rfl

instance instIsProbabilityMeasureLppMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (lppMeasure ρ) := by
  rw [lppMeasure_def]
  infer_instance

/-- Lattice translation shift $\tau_s(\omega)(p) = \omega(p + s)$ on $\mathbb{Z}^2$. -/
def lppShift (s : ℤ × ℤ) (ω : ℤ × ℤ → ℝ) : ℤ × ℤ → ℝ :=
  fun p ↦ ω (p + s)

lemma lppShift_def (s : ℤ × ℤ) (ω : ℤ × ℤ → ℝ) :
    lppShift s ω = fun p ↦ ω (p + s) := by rfl

@[grind =]
lemma lppShift_apply (s : ℤ × ℤ) (ω : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    lppShift s ω p = ω (p + s) := by rfl

@[simp]
lemma lppShift_zero (ω : ℤ × ℤ → ℝ) : lppShift 0 ω = ω := by
  ext p
  simp [lppShift_apply]

@[simp]
lemma lppShift_add (s t : ℤ × ℤ) (ω : ℤ × ℤ → ℝ) :
    lppShift (s + t) ω = lppShift s (lppShift t ω) := by
  ext p
  simp [lppShift_apply, add_assoc]

lemma lppShift_iterate (s : ℤ × ℤ) (n : ℕ) (ω : ℤ × ℤ → ℝ) :
    (lppShift s)^[n] ω = lppShift (n • s) ω := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, ← lppShift_add, succ_nsmul']

lemma measurable_lppShift (s : ℤ × ℤ) : Measurable (lppShift s) :=
  Measurable.of_eval fun p ↦ measurable_pi_apply (p + s)

/-- Lattice shift `lppShift s` preserves the i.i.d. product measure `lppMeasure ρ`. -/
theorem measurePreserving_lppShift (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (s : ℤ × ℤ) :
    MeasurePreserving (lppShift s) (lppMeasure ρ) (lppMeasure ρ) :=
  ⟨measurable_lppShift s, by
    rw [lppMeasure_def]
    change Measure.map (fun ω p ↦ ω (p + s)) (Measure.infinitePi fun _ : ℤ × ℤ ↦ ρ) = _
    exact Measure.map_infinitePi_infinitePi_of_inj (add_left_injective s)⟩

/-- Coordinate transpose involution $\omega \mapsto (p \mapsto \omega(p.\mathrm{swap}))$. -/
def lppTranspose (ω : ℤ × ℤ → ℝ) : ℤ × ℤ → ℝ :=
  fun p ↦ ω p.swap

lemma lppTranspose_def (ω : ℤ × ℤ → ℝ) : lppTranspose ω = fun p ↦ ω p.swap := by rfl

@[grind =]
lemma lppTranspose_apply (ω : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : lppTranspose ω p = ω p.swap := by rfl

@[simp]
lemma lppTranspose_lppTranspose (ω : ℤ × ℤ → ℝ) : lppTranspose (lppTranspose ω) = ω := by
  ext p
  simp [lppTranspose_apply]

lemma measurable_lppTranspose : Measurable lppTranspose :=
  Measurable.of_eval fun p : ℤ × ℤ ↦ measurable_pi_apply (Prod.swap p)

/-- Coordinate transpose `lppTranspose` preserves `lppMeasure ρ`. -/
theorem measurePreserving_lppTranspose (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    MeasurePreserving lppTranspose (lppMeasure ρ) (lppMeasure ρ) :=
  ⟨measurable_lppTranspose, by
    rw [lppMeasure_def]
    change Measure.map (fun ω p ↦ ω (Prod.swap p)) (Measure.infinitePi fun _ : ℤ × ℤ ↦ ρ) = _
    exact Measure.map_infinitePi_infinitePi_of_inj Prod.swap_injective⟩

@[simp]
lemma gridLPP_lppShift (ω : ℤ × ℤ → ℝ) (u v s : ℤ × ℤ) :
    gridLPP (lppShift s ω) u v = gridLPP ω (u + s) (v + s) :=
  gridLPP_translate ω u v s

@[simp]
lemma gridLPP_lppTranspose (ω : ℤ × ℤ → ℝ) (u v : ℤ × ℤ) :
    gridLPP (lppTranspose ω) u.swap v.swap = gridLPP ω u v :=
  gridLPP_transpose ω u v

lemma identDistrib_gridLPP_shift (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (u v s : ℤ × ℤ) :
    IdentDistrib (fun ω ↦ gridLPP ω u v) (fun ω ↦ gridLPP ω (u + s) (v + s))
      (lppMeasure ρ) (lppMeasure ρ) :=
  ⟨(measurable_gridLPP measurable_pi_apply u v).aemeasurable,
    (measurable_gridLPP measurable_pi_apply (u + s) (v + s)).aemeasurable, by
      have hmp := measurePreserving_lppShift ρ s
      have heq : (fun ω ↦ gridLPP ω (u + s) (v + s)) =
          (fun ω ↦ gridLPP ω u v) ∘ lppShift s := by
        ext ω
        exact (gridLPP_lppShift ω u v s).symm
      rw [heq, ← Measure.map_map (measurable_gridLPP measurable_pi_apply u v)
        (measurable_lppShift s), hmp.map_eq]⟩

lemma identDistrib_gridLPP_transpose (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (u v : ℤ × ℤ) :
    IdentDistrib (fun ω ↦ gridLPP ω u v) (fun ω ↦ gridLPP ω u.swap v.swap)
      (lppMeasure ρ) (lppMeasure ρ) :=
  ⟨(measurable_gridLPP measurable_pi_apply u v).aemeasurable,
    (measurable_gridLPP measurable_pi_apply u.swap v.swap).aemeasurable, by
      have hmp := measurePreserving_lppTranspose ρ
      have heq : (fun ω ↦ gridLPP ω u.swap v.swap) =
          (fun ω ↦ gridLPP ω u v) ∘ lppTranspose := by
        ext ω
        simpa using gridLPP_lppTranspose (lppTranspose ω) u v
      rw [heq, ← Measure.map_map (measurable_gridLPP measurable_pi_apply u v)
        measurable_lppTranspose, hmp.map_eq]⟩

private lemma exists_disjoint_add_finset {s : ℤ × ℤ} (hs : s ≠ 0) (F : Finset (ℤ × ℤ)) :
    ∃ n : ℕ, Disjoint (F : Set (ℤ × ℤ)) ((fun p ↦ p + n • s) '' (F : Set (ℤ × ℤ))) := by
  let M : ℕ := F.sup fun p ↦ max p.1.natAbs p.2.natAbs
  have hle : ∀ p ∈ F, |p.1| ≤ (M : ℤ) ∧ |p.2| ≤ (M : ℤ) := fun p hp ↦ by
    have h1 : p.1.natAbs ≤ M := (le_max_left _ _).trans
      (Finset.le_sup (f := fun q : ℤ × ℤ ↦ max q.1.natAbs q.2.natAbs) hp)
    have h2 : p.2.natAbs ≤ M := (le_max_right _ _).trans
      (Finset.le_sup (f := fun q : ℤ × ℤ ↦ max q.1.natAbs q.2.natAbs) hp)
    exact ⟨by simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr h1,
      by simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr h2⟩
  refine ⟨2 * M + 1, Set.disjoint_left.mpr fun q hqF ⟨p, hpF, hEq⟩ ↦ ?_⟩
  have hpM := hle p hpF
  have hqM := hle q hqF
  have hns : (2 * M + 1) • s =
      (((2 * M + 1 : ℕ) : ℤ) * s.1, ((2 * M + 1 : ℕ) : ℤ) * s.2) := by
    ext <;> simp [nsmul_eq_mul]
  rw [hns] at hEq
  have hs1 : q.1 - p.1 = ((2 * M + 1 : ℕ) : ℤ) * s.1 := by
    have := congrArg Prod.fst hEq
    change p.1 + ((2 * M + 1 : ℕ) : ℤ) * s.1 = q.1 at this
    omega
  have hs2 : q.2 - p.2 = ((2 * M + 1 : ℕ) : ℤ) * s.2 := by
    have := congrArg Prod.snd hEq
    change p.2 + ((2 * M + 1 : ℕ) : ℤ) * s.2 = q.2 at this
    omega
  have hbnd1 : |q.1 - p.1| ≤ 2 * (M : ℤ) :=
    (abs_sub q.1 p.1).trans (by linarith [hqM.1, hpM.1])
  have hbnd2 : |q.2 - p.2| ≤ 2 * (M : ℤ) :=
    (abs_sub q.2 p.2).trans (by linarith [hqM.2, hpM.2])
  have hk_pos : (0 : ℤ) ≤ ((2 * M + 1 : ℕ) : ℤ) := by omega
  by_cases h1 : s.1 = 0
  · have h2 : s.2 ≠ 0 := fun h2 ↦ hs (Prod.ext h1 h2)
    have hsabs : 1 ≤ |s.2| := Int.one_le_abs h2
    have hmul : ((2 * M + 1 : ℕ) : ℤ) ≤ ((2 * M + 1 : ℕ) : ℤ) * |s.2| :=
      le_mul_of_one_le_right hk_pos hsabs
    rw [hs2, abs_mul, abs_of_nonneg hk_pos] at hbnd2
    omega
  · have hsabs : 1 ≤ |s.1| := Int.one_le_abs h1
    have hmul : ((2 * M + 1 : ℕ) : ℤ) ≤ ((2 * M + 1 : ℕ) : ℤ) * |s.1| :=
      le_mul_of_one_le_right hk_pos hsabs
    rw [hs1, abs_mul, abs_of_nonneg hk_pos] at hbnd1
    omega

/-- **Ergodicity of nonzero lattice shifts** on $\mathbb{Z}^2$ under `lppMeasure ρ`. -/
theorem ergodic_lppShift (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {s : ℤ × ℤ} (hs : s ≠ 0) :
    Ergodic (lppShift s) (lppMeasure ρ) := by
  let μ := lppMeasure ρ
  let T := lppShift s
  have hmp : MeasurePreserving T μ μ := measurePreserving_lppShift ρ s
  refine Ergodic.of_preimage_eq hmp fun A hA hinv ↦ ?_
  have hinv_n (m : ℕ) : (T^[m]) ⁻¹' A = A := by
    induction m with
    | zero => rfl
    | succ _ ih => rw [Function.iterate_succ, Set.preimage_comp, ih, hinv]
  have hdiff : ∀ X Y : Set (ℤ × ℤ → ℝ), |μ.real X - μ.real Y| ≤ μ.real (X ∆ Y) :=
    fun X Y ↦ abs_sub_le_iff.mpr
      ⟨by linarith [measureReal_mono (μ := μ) (show X ⊆ Y ∪ (X ∆ Y) from fun ω h ↦ by
            by_cases hY : ω ∈ Y <;> simp_all), measureReal_union_le (μ := μ) Y (X ∆ Y)],
       by linarith [measureReal_mono (μ := μ) (show Y ⊆ X ∪ (X ∆ Y) from fun ω h ↦ by
            by_cases hX : ω ∈ X <;> simp_all), measureReal_union_le (μ := μ) X (X ∆ Y)]⟩
  have hprob_eq : μ.real A = μ.real A * μ.real A := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨F, S, hS, hC_dist⟩ := TauCeti.MeasureTheory.exists_cylinder_measure_symmDiff_lt
      (α := fun _ : ℤ × ℤ ↦ ℝ) (ρ := μ) hA.nullMeasurableSet
      (ENNReal.ofReal_pos.mpr (by linarith : 0 < ε / 4))
    let C : Set (ℤ × ℤ → ℝ) := cylinder (α := fun _ : ℤ × ℤ ↦ ℝ) F S
    obtain ⟨n, hdisj⟩ := exists_disjoint_add_finset hs F
    let U : Set (ℤ × ℤ) := F
    let V : Set (ℤ × ℤ) := (fun p ↦ p + n • s) '' U
    let g : (V → ℝ) → (F → ℝ) := fun η p ↦ η ⟨p.1 + n • s, ⟨p.1, p.2, rfl⟩⟩
    have hmU_cyl : C = U.domRestrict ⁻¹' S := rfl
    have hpre : ((T^[n]) ⁻¹' C) = V.domRestrict ⁻¹' (g ⁻¹' S) := by
      ext ω
      simp [C, T, lppShift_iterate, lppShift_apply, mem_cylinder, Finset.restrict_def, U, V, g]
    have hg_meas : Measurable g := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have hmix : μ (C ∩ (T^[n]) ⁻¹' C) = μ C * μ C := by
      have hmS' : MeasurableSet (g ⁻¹' S) := hg_meas hS
      have hind := TauCeti.Probability.indepFun_domRestrict_infinitePi
        (fun _ : ℤ × ℤ ↦ ρ) hdisj
      have hμ_eq : μ = Measure.infinitePi fun _ : ℤ × ℤ ↦ ρ := rfl
      rw [hpre, hmU_cyl, hμ_eq, hind.measure_inter_preimage_eq_mul S (g ⁻¹' S) hS hmS']
      congr 1
      rw [← hpre, ← hmU_cyl, ← hμ_eq]
      exact (hmp.iterate n).measure_preimage (hS.cylinder).nullMeasurableSet
    have hmC : MeasurableSet C := hS.cylinder
    have hsym_n : μ (((T^[n]) ⁻¹' C) ∆ A) = μ (C ∆ A) := by
      rw [show ((T^[n]) ⁻¹' C) ∆ A = (T^[n]) ⁻¹' (C ∆ A) by
        ext ω
        simp only [Set.mem_symmDiff, Set.mem_preimage]
        have : (T^[n]) ω ∈ A ↔ ω ∈ A := by
          change ω ∈ (T^[n]) ⁻¹' A ↔ ω ∈ A
          rw [hinv_n n]
        tauto]
      exact (hmp.iterate n).measure_preimage (hmC.symmDiff hA).nullMeasurableSet
    have hC_real : μ.real (C ∆ A) < ε / 4 :=
      (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hC_dist).trans_eq
        (ENNReal.toReal_ofReal (by linarith))
    have hinter_abs : |μ.real A - μ.real C * μ.real C| ≤ 2 * μ.real (C ∆ A) := by
      rw [show μ.real C * μ.real C = μ.real (C ∩ (T^[n]) ⁻¹' C) by
        change _ = (μ _).toReal
        rw [hmix, ENNReal.toReal_mul]
        rfl]
      refine (hdiff _ _).trans <| (measureReal_mono (show A ∆ (C ∩ (T^[n]) ⁻¹' C) ⊆
        (C ∆ A) ∪ (((T^[n]) ⁻¹' C) ∆ A) from fun ω hω ↦ by
          simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union] at hω ⊢
          tauto)).trans <| (measureReal_union_le _ _).trans ?_
      rw [measureReal_def (s := ((T^[n]) ⁻¹' C) ∆ A), hsym_n, ← measureReal_def]
      linarith
    have hsq : |μ.real C * μ.real C - μ.real A * μ.real A| ≤ 2 * |μ.real A - μ.real C| := by
      have hle2 : |μ.real C + μ.real A| ≤ 2 := by
        rw [abs_of_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)]
        linarith [show μ.real C ≤ 1 by simp, show μ.real A ≤ 1 by simp]
      rw [show μ.real C * μ.real C - μ.real A * μ.real A =
          (μ.real C - μ.real A) * (μ.real C + μ.real A) by ring, abs_mul, abs_sub_comm]
      nlinarith [abs_nonneg (μ.real A - μ.real C)]
    rw [Real.dist_eq]
    have hAC : |μ.real A - μ.real C| ≤ μ.real (C ∆ A) := abs_sub_comm (μ.real C) _ ▸ hdiff C A
    linarith [abs_sub_le (μ.real A) (μ.real C * μ.real C) (μ.real A * μ.real A)]
  rw [Filter.eventuallyEmptyOrUniv_iff']
  rcases mul_eq_zero.mp (by linarith : μ.real A * (1 - μ.real A) = 0) with h0 | h1
  · left
    rw [ae_eq_empty]
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
  · right
    rw [ae_eq_univ, prob_compl_eq_zero_iff hA]
    exact (ENNReal.toReal_eq_one_iff (μ A)).mp (by rw [measureReal_def] at h1; linarith)

/-- Dependence of `{ω | r ≤ gridLPP ω u v}` on the tail rectangle `lppBoxTail u v`. -/
lemma piDependsOn_gridLPP_ge (u v : ℤ × ℤ) (r : ℝ) :
    piDependsOn {ω : ℤ × ℤ → ℝ | r ≤ gridLPP ω u v} (lppBoxTail u v : Set (ℤ × ℤ)) :=
  fun _ _ hω ↦ by simp only [Set.mem_ofPred_eq, gridLPP_congr hω]

/-- Two measurable events supported on disjoint coordinate subsets are independent under
`lppMeasure ρ`. -/
theorem lppMeasure_inter_eq_mul_of_piDependsOn (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {A B : Set (ℤ × ℤ → ℝ)} {S T : Set (ℤ × ℤ)}
    (hmA : MeasurableSet A) (hmB : MeasurableSet B)
    (hA : piDependsOn A S) (hB : piDependsOn B T) (hdisj : Disjoint S T) :
    lppMeasure ρ (A ∩ B) = lppMeasure ρ A * lppMeasure ρ B := by
  let d : ℤ × ℤ → ℝ := fun _ ↦ 0
  have hmAS := measurableSet_piRestrict hmA S d
  have hmBS := measurableSet_piRestrict hmB T d
  conv_lhs =>
    rw [← preimage_domRestrict_piRestrict hA d, ← preimage_domRestrict_piRestrict hB d]
  conv_rhs =>
    rw [← preimage_domRestrict_piRestrict hA d, ← preimage_domRestrict_piRestrict hB d]
  have hind := TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℤ × ℤ ↦ ρ) hdisj
  rw [lppMeasure_def]
  exact hind.measure_inter_preimage_eq_mul (piRestrict A S d) (piRestrict B T d) hmAS hmBS

/-- Factorization of a finite intersection of measurable events supported on pairwise disjoint
coordinate subsets under `lppMeasure ρ`. -/
theorem lppMeasure_biInter_eq_prod_of_piDependsOn {ι : Type*}
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (s : Finset ι) {A : ι → Set (ℤ × ℤ → ℝ)} {S : ι → Set (ℤ × ℤ)}
    (hm : ∀ i ∈ s, MeasurableSet (A i)) (hdep : ∀ i ∈ s, piDependsOn (A i) (S i))
    (hdisj : (s : Set ι).PairwiseDisjoint S) :
    lppMeasure ρ (⋂ i ∈ s, A i) = ∏ i ∈ s, lppMeasure ρ (A i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t hat ih =>
    have hma : MeasurableSet (A a) := hm a (Finset.mem_insert_self a t)
    have hmt : ∀ i ∈ t, MeasurableSet (A i) := fun i hi ↦ hm i (Finset.mem_insert_of_mem hi)
    have hdepa : piDependsOn (A a) (S a) := hdep a (Finset.mem_insert_self a t)
    have hdept : ∀ i ∈ t, piDependsOn (A i) (S i) :=
      fun i hi ↦ hdep i (Finset.mem_insert_of_mem hi)
    have hdisjt : (t : Set ι).PairwiseDisjoint S :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a t))
    have hdep_inter : piDependsOn (⋂ i ∈ t, A i) (⋃ i ∈ t, S i) := by
      intro ω ω' hω
      simp only [Set.mem_iInter]
      refine forall₂_congr fun i hi ↦ hdept i hi ω ω' fun p hp ↦ hω p (Set.mem_biUnion hi hp)
    have hdisj_at : Disjoint (S a) (⋃ i ∈ t, S i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦
        hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (ne_of_mem_of_not_mem hi hat).symm
    rw [Finset.set_biInter_insert, Finset.prod_insert hat,
      lppMeasure_inter_eq_mul_of_piDependsOn ρ hma (t.measurableSet_biInter hmt) hdepa
        hdep_inter hdisj_at, ih hmt hdept hdisjt]

/-- Mutual independence of a family of measurable events supported on pairwise disjoint coordinate
sets under `lppMeasure ρ`. -/
theorem iIndepSet_of_piDependsOn {ι : Type*} (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {A : ι → Set (ℤ × ℤ → ℝ)} {S : ι → Set (ℤ × ℤ)}
    (hm : ∀ i, MeasurableSet (A i)) (hdep : ∀ i, piDependsOn (A i) (S i))
    (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j)) :
    iIndepSet A (lppMeasure ρ) := by
  rw [iIndepSet_iff_meas_biInter hm]
  intro s
  exact lppMeasure_biInter_eq_prod_of_piDependsOn ρ s (fun i _ ↦ hm i) (fun i _ ↦ hdep i)
    (hdisj.set_pairwise s)

/-- Mutual independence of a family of measurable observables each depending only on one of a
pairwise disjoint family of coordinate sets under `lppMeasure ρ`. -/
theorem iIndepFun_of_dependsOn {ι : Type*} {γ : ι → Type*} [∀ i, MeasurableSpace (γ i)]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {f : ∀ i, (ℤ × ℤ → ℝ) → γ i} {S : ι → Set (ℤ × ℤ)}
    (hm : ∀ i, Measurable (f i))
    (hdep : ∀ i (ω ω' : ℤ × ℤ → ℝ), (∀ p ∈ S i, ω p = ω' p) → f i ω = f i ω')
    (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j)) :
    iIndepFun f (lppMeasure ρ) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hsets
  refine lppMeasure_biInter_eq_prod_of_piDependsOn ρ s
    (fun i hi ↦ (hm i) (hsets i hi)) (fun i _ ω ω' hω ↦ ?_) (hdisj.set_pairwise s)
  simp only [Set.mem_preimage, hdep i ω ω' hω]

/-- Pairwise independence of two measurable observables depending on disjoint coordinate sets under
`lppMeasure ρ`. -/
theorem indepFun_of_dependsOn {γ₁ γ₂ : Type*} [MeasurableSpace γ₁] [MeasurableSpace γ₂]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {f : (ℤ × ℤ → ℝ) → γ₁} {g : (ℤ × ℤ → ℝ) → γ₂} {S₁ S₂ : Set (ℤ × ℤ)}
    (hmf : Measurable f) (hmg : Measurable g)
    (hdepf : ∀ ω ω' : ℤ × ℤ → ℝ, (∀ p ∈ S₁, ω p = ω' p) → f ω = f ω')
    (hdepg : ∀ ω ω' : ℤ × ℤ → ℝ, (∀ p ∈ S₂, ω p = ω' p) → g ω = g ω')
    (hdisj : Disjoint S₁ S₂) :
    IndepFun f g (lppMeasure ρ) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  exact lppMeasure_inter_eq_mul_of_piDependsOn ρ (hmf hs) (hmg ht)
    (fun ω ω' hω ↦ by simp only [Set.mem_preimage, hdepf ω ω' hω])
    (fun ω ω' hω ↦ by simp only [Set.mem_preimage, hdepg ω ω' hω]) hdisj

end MeasureAndErgodicity

/-! ### 2. Almost-Sure Uniqueness of Geodesics -/

section GeodesicUniqueness

/-- Distinct finite subsets of $\mathbb{Z}^2$ have distinct cumulative $\omega$-sums. -/
def HasDistinctFiniteBoxSums (ω : ℤ × ℤ → ℝ) : Prop :=
  ∀ S₁ S₂ : Finset (ℤ × ℤ), S₁ ≠ S₂ → ∑ p ∈ S₁, ω p ≠ ∑ p ∈ S₂, ω p

lemma hasDistinctFiniteBoxSums_iff {ω : ℤ × ℤ → ℝ} :
    HasDistinctFiniteBoxSums ω ↔
      ∀ S₁ S₂ : Finset (ℤ × ℤ), S₁ ≠ S₂ → ∑ p ∈ S₁, ω p ≠ ∑ p ∈ S₂, ω p := Iff.rfl

lemma IsUpRightPath.nodup {u v : ℤ × ℤ} {γ : List (ℤ × ℤ)} (h : IsUpRightPath u v γ) :
    γ.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  ext
  dsimp only
  have heq : γ[i] = γ[j] := hij
  have hsi := h.sum_coords_getElem hi
  have hsj := h.sum_coords_getElem hj
  rw [heq] at hsi
  omega

lemma IsUpRightPath.tail_nodup {u v : ℤ × ℤ} {γ : List (ℤ × ℤ)} (h : IsUpRightPath u v γ) :
    γ.tail.Nodup :=
  h.nodup.tail

lemma gridPathWeight_eq_sum_toFinset {u v : ℤ × ℤ} {γ : List (ℤ × ℤ)} (h : IsUpRightPath u v γ)
    (ω : ℤ × ℤ → ℝ) :
    gridPathWeight ω γ = ∑ p ∈ γ.tail.toFinset, ω p := by
  rw [gridPathWeight_def, List.sum_toFinset ω h.tail_nodup]

lemma IsUpRightPath.tail_toFinset_ne_of_ne {u v₁ v₂ : ℤ × ℤ} {γ₁ γ₂ : List (ℤ × ℤ)}
    (h₁ : IsUpRightPath u v₁ γ₁) (h₂ : IsUpRightPath u v₂ γ₂) (hne : γ₁ ≠ γ₂) :
    γ₁.tail.toFinset ≠ γ₂.tail.toFinset := by
  intro heq
  have hlen : γ₁.length = γ₂.length := by
    have hc := congrArg Finset.card heq
    rw [List.toFinset_card_of_nodup h₁.tail_nodup, List.toFinset_card_of_nodup h₂.tail_nodup,
      List.length_tail, List.length_tail] at hc
    have := List.length_pos_of_ne_nil h₁.ne_nil
    have := List.length_pos_of_ne_nil h₂.ne_nil
    omega
  refine hne (List.ext_getElem hlen fun r hr₁ hr₂ ↦ ?_)
  cases r with
  | zero => rw [h₁.getElem_zero, h₂.getElem_zero]
  | succ s =>
    have hmem_tail : γ₁[s + 1] ∈ γ₁.tail := by
      cases γ₁ with
      | nil => exact (h₁.ne_nil rfl).elim
      | cons _ xs => exact List.getElem_mem _
    have hmem_fin : γ₁[s + 1] ∈ γ₂.tail.toFinset := heq ▸ List.mem_toFinset.mpr hmem_tail
    have hmem₂ : γ₁[s + 1] ∈ γ₂ := List.tail_subset _ (List.mem_toFinset.mp hmem_fin)
    have hsum : (γ₂[s + 1]).1 + (γ₂[s + 1]).2 = (γ₁[s + 1]).1 + (γ₁[s + 1]).2 := by
      rw [h₁.sum_coords_getElem hr₁, h₂.sum_coords_getElem hr₂]
    exact (h₂.eq_getElem_of_mem_sum_coords hmem₂ hr₂ hsum).symm

private lemma ae_sum_ne_sum_of_mem_sdiff (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    [NullSingletonClass ρ] {S₁ S₂ : Finset (ℤ × ℤ)} {p₀ : ℤ × ℤ}
    (hp₁ : p₀ ∈ S₁) (hp₂ : p₀ ∉ S₂) :
    ∀ᵐ ω ∂(lppMeasure ρ), ∑ p ∈ S₁, ω p ≠ ∑ p ∈ S₂, ω p := by
  let X : (ℤ × ℤ → ℝ) → ℝ := fun ω ↦ ω p₀
  let Y : (ℤ × ℤ → ℝ) → ℝ := fun ω ↦ ∑ p ∈ S₂, ω p - ∑ p ∈ S₁.erase p₀, ω p
  have hmX : Measurable X := measurable_pi_apply p₀
  have hmY : Measurable Y :=
    (Finset.measurable_sum S₂ fun p _ ↦ measurable_pi_apply p).sub
      (Finset.measurable_sum (S₁.erase p₀) fun p _ ↦ measurable_pi_apply p)
  have hdisj :
      Disjoint ({p₀} : Set (ℤ × ℤ)) ((S₂ ∪ S₁.erase p₀ : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) :=
    Set.disjoint_singleton_left.mpr (by simp [hp₂])
  have hind : IndepFun X Y (lppMeasure ρ) :=
    indepFun_of_dependsOn ρ hmX hmY (fun ω ω' hω ↦ hω p₀ rfl)
      (fun ω ω' hω ↦ by
        simp only [Y]
        rw [Finset.sum_congr rfl fun p hp ↦ hω p (Finset.mem_coe.mpr (Finset.mem_union_left _ hp)),
          Finset.sum_congr rfl fun p hp ↦ hω p (Finset.mem_coe.mpr (Finset.mem_union_right _ hp))])
      hdisj
  have hmapX : (lppMeasure ρ).map X = ρ := by
    simpa [lppMeasure_def, X] using Measure.infinitePi_map_eval (fun _ : ℤ × ℤ ↦ ρ) p₀
  have hprod : (lppMeasure ρ).map (fun ω ↦ (X ω, Y ω)) =
      ρ.prod ((lppMeasure ρ).map Y) := by
    rw [hind.map_prod_eq_prod_map_map hmX.aemeasurable hmY.aemeasurable, hmapX]
  let diag : Set (ℝ × ℝ) := {q | q.1 = q.2}
  have hmdiag : MeasurableSet diag := measurableSet_eq_fun measurable_fst measurable_snd
  have hset : {ω : ℤ × ℤ → ℝ | ¬ ∑ p ∈ S₁, ω p ≠ ∑ p ∈ S₂, ω p} =
      (fun ω ↦ (X ω, Y ω)) ⁻¹' diag := by
    ext ω
    simp only [Set.mem_ofPred_eq, not_not, Set.mem_preimage, diag, X, Y]
    have hsplit := Finset.add_sum_erase S₁ ω hp₁
    constructor <;> intro h <;> linarith
  rw [ae_iff, hset, ← Measure.map_apply (hmX.prodMk hmY) hmdiag, hprod,
    Measure.prod_apply_symm hmdiag]
  have hnull : ∀ y : ℝ, ρ ((fun x : ℝ ↦ (x, y)) ⁻¹' diag) = 0 := fun y ↦ by
    have : (fun x : ℝ ↦ (x, y)) ⁻¹' diag = {y} := by ext x; simp [diag]
    rw [this, measure_singleton]
  simp [hnull]

/-- Under a continuous (`NullSingletonClass`) marginal law, `HasDistinctFiniteBoxSums` holds
almost surely under `lppMeasure ρ`. -/
theorem ae_hasDistinctFiniteBoxSums (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    [NullSingletonClass ρ] :
    ∀ᵐ ω ∂(lppMeasure ρ), HasDistinctFiniteBoxSums ω := by
  have hpair : ∀ q : {p : Finset (ℤ × ℤ) × Finset (ℤ × ℤ) // p.1 ≠ p.2},
      ∀ᵐ ω ∂(lppMeasure ρ), ∑ p ∈ q.1.1, ω p ≠ ∑ p ∈ q.1.2, ω p := fun ⟨⟨S₁, S₂⟩, hne⟩ ↦ by
    by_cases hsub : S₁ ⊆ S₂
    · have hnsub : ¬ S₂ ⊆ S₁ := fun h ↦ hne (Finset.Subset.antisymm hsub h)
      obtain ⟨p₀, hp₂, hp₁⟩ := Finset.not_subset.mp hnsub
      exact (ae_sum_ne_sum_of_mem_sdiff ρ hp₂ hp₁).mono fun ω hω heq ↦ hω heq.symm
    · obtain ⟨p₀, hp₁, hp₂⟩ := Finset.not_subset.mp hsub
      exact ae_sum_ne_sum_of_mem_sdiff ρ hp₁ hp₂
  filter_upwards [ae_all_iff.mpr hpair] with ω hω S₁ S₂ hne
  exact hω ⟨(S₁, S₂), hne⟩

end GeodesicUniqueness

/-! ### 3. Geodesics and Deterministic Rightmost Extremality -/

section RightmostGeodesic

/-- Predicate asserting that `γ` is an optimal up-right path (a geodesic) from `u` to `v`. -/
def IsGeodesic (ω : ℤ × ℤ → ℝ) (u v : ℤ × ℤ) (γ : List (ℤ × ℤ)) : Prop :=
  IsUpRightPath u v γ ∧ gridPathWeight ω γ = gridLPP ω u v

@[grind =]
lemma isGeodesic_iff {ω : ℤ × ℤ → ℝ} {u v : ℤ × ℤ} {γ : List (ℤ × ℤ)} :
    IsGeodesic ω u v γ ↔ IsUpRightPath u v γ ∧ gridPathWeight ω γ = gridLPP ω u v := Iff.rfl

/-- Under `HasDistinctFiniteBoxSums ω`, geodesics between `u` and `v` are unique. -/
theorem HasDistinctFiniteBoxSums.geodesic_unique {ω : ℤ × ℤ → ℝ}
    (hω : HasDistinctFiniteBoxSums ω) {u v : ℤ × ℤ} {γ₁ γ₂ : List (ℤ × ℤ)}
    (h₁ : IsGeodesic ω u v γ₁) (h₂ : IsGeodesic ω u v γ₂) : γ₁ = γ₂ := by
  by_contra hne
  have hfin := h₁.1.tail_toFinset_ne_of_ne h₂.1 hne
  have hsum : ∑ p ∈ γ₁.tail.toFinset, ω p = ∑ p ∈ γ₂.tail.toFinset, ω p := by
    rw [← gridPathWeight_eq_sum_toFinset h₁.1 ω, ← gridPathWeight_eq_sum_toFinset h₂.1 ω,
      h₁.2, h₂.2]
  exact hω _ _ hfin hsum

/-- Under `HasDistinctFiniteBoxSums ω`, optimal paths from `u` with equal passage weight must
share both their path and endpoint. -/
theorem HasDistinctFiniteBoxSums.eq_of_isUpRightPath_weight_eq {ω : ℤ × ℤ → ℝ}
    (hω : HasDistinctFiniteBoxSums ω) {u v₁ v₂ : ℤ × ℤ} {γ₁ γ₂ : List (ℤ × ℤ)}
    (h₁ : IsUpRightPath u v₁ γ₁) (h₂ : IsUpRightPath u v₂ γ₂)
    (hw : gridPathWeight ω γ₁ = gridPathWeight ω γ₂) : γ₁ = γ₂ ∧ v₁ = v₂ := by
  by_cases hne : γ₁ = γ₂
  · refine ⟨hne, ?_⟩
    have hl := congrArg List.getLast? hne
    rw [(isUpRightPath_iff.mp h₁).2.1, (isUpRightPath_iff.mp h₂).2.1] at hl
    exact Option.some.inj hl
  · refine absurd ?_ (hω _ _ (h₁.tail_toFinset_ne_of_ne h₂ hne))
    rw [← gridPathWeight_eq_sum_toFinset h₁ ω, ← gridPathWeight_eq_sum_toFinset h₂ ω, hw]

/-- Forward dynamic programming identity for `gridLPP` from the starting corner. -/
theorem gridLPP_dp_start (ω : ℤ × ℤ → ℝ) {u v : ℤ × ℤ} (h1 : u.1 < v.1) (h2 : u.2 < v.2) :
    gridLPP ω u v =
      max (ω (u.1 + 1, u.2) + gridLPP ω (u.1 + 1, u.2) v)
        (ω (u.1, u.2 + 1) + gridLPP ω (u.1, u.2 + 1) v) := by
  have hu1 : gridLe (u.1 + 1, u.2) v := gridLe_iff.mpr ⟨h1, h2.le⟩
  have hu2 : gridLe (u.1, u.2 + 1) v := gridLe_iff.mpr ⟨h1.le, h2⟩
  have hw1 : gridLPP ω u (u.1 + 1, u.2) = ω (u.1 + 1, u.2) := by
    simpa using gridLPP_horiz ω u 1
  have hw2 : gridLPP ω u (u.1, u.2 + 1) = ω (u.1, u.2 + 1) := by
    simpa using gridLPP_vert ω u 1
  apply le_antisymm
  · obtain ⟨z, hz, huz, hzv, heq⟩ := gridLPP_add_cut ω (gridLe_iff.mpr ⟨h1.le, h2.le⟩)
      (by omega : u.1 + u.2 ≤ u.1 + u.2 + 1) (by omega : u.1 + u.2 + 1 ≤ v.1 + v.2)
    rw [mem_lppLinePoints] at hz
    have hzx : z.1 = u.1 ∨ z.1 = u.1 + 1 := by
      have ⟨_, _⟩ := gridLe_iff.mp huz
      omega
    rcases hzx with hzx | hzx
    · have hzpt : z = (u.1, u.2 + 1) := Prod.ext hzx (by omega)
      rw [hzpt, hw2] at heq
      rw [heq]
      exact le_max_right _ _
    · have hzpt : z = (u.1 + 1, u.2) := Prod.ext hzx (by omega)
      rw [hzpt, hw1] at heq
      rw [heq]
      exact le_max_left _ _
  · have huw1 : gridLe u (u.1 + 1, u.2) := gridLe_iff.mpr ⟨by omega, le_rfl⟩
    have huw2 : gridLe u (u.1, u.2 + 1) := gridLe_iff.mpr ⟨le_rfl, by omega⟩
    refine max_le ?_ ?_
    · simpa [hw1] using gridLPP_superadd ω huw1 hu1
    · simpa [hw2] using gridLPP_superadd ω huw2 hu2

/-- Canonical deterministic rightmost geodesic from `u` to `v` (empty if `¬ gridLe u v`). -/
noncomputable def lppRightGeodesic (ω : ℤ × ℤ → ℝ) (u v : ℤ × ℤ) : List (ℤ × ℤ) :=
  if h : gridLe u v then
    if heq : u = v then [u]
    else if hx : u.1 < v.1 ∧ (u.2 = v.2 ∨
        ω (u.1, u.2 + 1) + gridLPP ω (u.1, u.2 + 1) v ≤
          ω (u.1 + 1, u.2) + gridLPP ω (u.1 + 1, u.2) v) then
      u :: lppRightGeodesic ω (u.1 + 1, u.2) v
    else
      u :: lppRightGeodesic ω (u.1, u.2 + 1) v
  else []
termination_by (v.1 - u.1).toNat + (v.2 - u.2).toNat
decreasing_by
  · have ⟨_, _⟩ := gridLe_iff.mp h
    have : u.1 < v.1 := hx.1
    omega
  · have ⟨_, _⟩ := gridLe_iff.mp h
    have hlt2 : u.2 < v.2 := by
      by_cases hx1 : u.1 < v.1
      · by_cases hy : u.2 = v.2
        · exfalso; exact hx ⟨hx1, Or.inl hy⟩
        · omega
      · have : u.1 = v.1 := by omega
        by_contra hnot
        exact heq (Prod.ext this (by omega))
    omega

/-- Outside the coordinate order `gridLe u v`, `lppRightGeodesic ω u v` is empty. -/
lemma lppRightGeodesic_of_not_gridLe (ω : ℤ × ℤ → ℝ) {u v : ℤ × ℤ} (h : ¬ gridLe u v) :
    lppRightGeodesic ω u v = [] := by
  rw [lppRightGeodesic, dite_eq_right h]

/-- On a single vertex `u`, `lppRightGeodesic ω u u` is `[u]`. -/
@[simp, grind =]
lemma lppRightGeodesic_self (ω : ℤ × ℤ → ℝ) (u : ℤ × ℤ) :
    lppRightGeodesic ω u u = [u] := by
  rw [lppRightGeodesic, dite_eq_left (gridLe_refl u), dite_eq_left rfl]

/-- First-step horizontal recursion for `lppRightGeodesic` when stepping right is weakly
optimal or `u.2 = v.2`. -/
lemma lppRightGeodesic_cons_right {ω : ℤ × ℤ → ℝ} {u v : ℤ × ℤ} (huv : gridLe u v)
    (hne : u ≠ v) (hx : u.1 < v.1 ∧ (u.2 = v.2 ∨
      ω (u.1, u.2 + 1) + gridLPP ω (u.1, u.2 + 1) v ≤
        ω (u.1 + 1, u.2) + gridLPP ω (u.1 + 1, u.2) v)) :
    lppRightGeodesic ω u v = u :: lppRightGeodesic ω (u.1 + 1, u.2) v := by
  rw [lppRightGeodesic, dite_eq_left huv, dite_eq_right hne, dite_eq_left hx]

/-- First-step vertical recursion for `lppRightGeodesic` when stepping up is strictly
better or `u.1 = v.1`. -/
lemma lppRightGeodesic_cons_up {ω : ℤ × ℤ → ℝ} {u v : ℤ × ℤ} (huv : gridLe u v)
    (hne : u ≠ v) (hx : ¬ (u.1 < v.1 ∧ (u.2 = v.2 ∨
      ω (u.1, u.2 + 1) + gridLPP ω (u.1, u.2 + 1) v ≤
        ω (u.1 + 1, u.2) + gridLPP ω (u.1 + 1, u.2) v))) :
    lppRightGeodesic ω u v = u :: lppRightGeodesic ω (u.1, u.2 + 1) v := by
  rw [lppRightGeodesic, dite_eq_left huv, dite_eq_right hne, dite_eq_right hx]

private lemma isGeodesic_lppRightGeodesic_aux :
    ∀ (d : ℕ) (ω : ℤ × ℤ → ℝ) (u v : ℤ × ℤ),
      gridLe u v → (v.1 - u.1).toNat + (v.2 - u.2).toNat = d →
      IsGeodesic ω u v (lppRightGeodesic ω u v) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro ω u v huv hd
    by_cases heq : u = v
    · subst heq
      rw [lppRightGeodesic_self]
      exact ⟨isUpRightPath_singleton u, by simp⟩
    · by_cases hx : u.1 < v.1 ∧ (u.2 = v.2 ∨
          ω (u.1, u.2 + 1) + gridLPP ω (u.1, u.2 + 1) v ≤
            ω (u.1 + 1, u.2) + gridLPP ω (u.1 + 1, u.2) v)
      · rw [lppRightGeodesic_cons_right huv heq hx]
        have hu' : gridLe (u.1 + 1, u.2) v := gridLe_iff.mpr ⟨hx.1, (gridLe_iff.mp huv).2⟩
        have hd' : (v.1 - (u.1 + 1)).toNat + (v.2 - u.2).toNat < d := by
          have ⟨_, _⟩ := gridLe_iff.mp huv; omega
        obtain ⟨hp', hw'⟩ := ih _ hd' ω (u.1 + 1, u.2) v hu' rfl
        have hp : IsUpRightPath u v (u :: lppRightGeodesic ω (u.1 + 1, u.2) v) :=
          hp'.cons (Or.inl rfl)
        refine ⟨hp, ?_⟩
        cases hlist : lppRightGeodesic ω (u.1 + 1, u.2) v with
        | nil => exact (hp'.ne_nil hlist).elim
        | cons x xs =>
          have hxu : x = (u.1 + 1, u.2) := by
            have := (isUpRightPath_iff.mp hp').1
            rw [hlist] at this
            simpa using this
          subst hxu
          rw [gridPathWeight_cons_cons, ← hlist, hw']
          by_cases hy : u.2 = v.2
          · have hv1 : v = (u.1 + (v.1 - u.1).toNat, u.2) :=
              Prod.ext (by have := (gridLe_iff.mp huv).1; omega) hy.symm
            have hv2 : v = ((u.1 + 1) + (v.1 - (u.1 + 1)).toNat, u.2) :=
              Prod.ext (by have := hx.1; omega) hy.symm
            conv_rhs => rw [hv1]
            conv_lhs => rw [congrArg (ω (u.1 + 1, u.2) + gridLPP ω (u.1 + 1, u.2) ·) hv2]
            rw [gridLPP_horiz, gridLPP_horiz]
            have hspan : (v.1 - u.1).toNat = (v.1 - (u.1 + 1)).toNat + 1 := by
              have := hx.1; omega
            rw [hspan, Finset.sum_range_succ']
            simp only [Nat.cast_zero, add_zero, add_comm]
            refine congrArg (ω (u.1 + 1, u.2) + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
            congr 1; ext <;> [push_cast; skip] <;> [ring; rfl]
          · have hlt2 : u.2 < v.2 := by have := (gridLe_iff.mp huv).2; omega
            have hcmp : ω (u.1, u.2 + 1) + gridLPP ω (u.1, u.2 + 1) v ≤
                ω (u.1 + 1, u.2) + gridLPP ω (u.1 + 1, u.2) v := hx.2.resolve_left hy
            rw [gridLPP_dp_start ω hx.1 hlt2, max_eq_left hcmp]
      · rw [lppRightGeodesic_cons_up huv heq hx]
        have hlt2 : u.2 < v.2 := by
          have ⟨h1, h2⟩ := gridLe_iff.mp huv
          by_cases hx1 : u.1 < v.1
          · by_cases hy : u.2 = v.2
            · exact absurd ⟨hx1, Or.inl hy⟩ hx
            · omega
          · exact lt_of_le_of_ne h2 fun h2eq ↦ heq (Prod.ext (by omega) h2eq)
        have hu'' : gridLe (u.1, u.2 + 1) v := gridLe_iff.mpr ⟨(gridLe_iff.mp huv).1, hlt2⟩
        have hd'' : (v.1 - u.1).toNat + (v.2 - (u.2 + 1)).toNat < d := by
          have ⟨_, _⟩ := gridLe_iff.mp huv; omega
        obtain ⟨hp'', hw''⟩ := ih _ hd'' ω (u.1, u.2 + 1) v hu'' rfl
        have hp : IsUpRightPath u v (u :: lppRightGeodesic ω (u.1, u.2 + 1) v) :=
          hp''.cons (Or.inr rfl)
        refine ⟨hp, ?_⟩
        cases hlist : lppRightGeodesic ω (u.1, u.2 + 1) v with
        | nil => exact (hp''.ne_nil hlist).elim
        | cons x xs =>
          have hxu : x = (u.1, u.2 + 1) := by
            have := (isUpRightPath_iff.mp hp'').1
            rw [hlist] at this
            simpa using this
          subst hxu
          rw [gridPathWeight_cons_cons, ← hlist, hw'']
          by_cases hx1 : u.1 < v.1
          · have hcmp : ω (u.1 + 1, u.2) + gridLPP ω (u.1 + 1, u.2) v <
                ω (u.1, u.2 + 1) + gridLPP ω (u.1, u.2 + 1) v := by
              by_contra hle
              exact hx ⟨hx1, Or.inr (not_lt.mp hle)⟩
            rw [gridLPP_dp_start ω hx1 hlt2, max_eq_right hcmp.le]
          · have hu1v1 : u.1 = v.1 := by have := (gridLe_iff.mp huv).1; omega
            have hv1 : v = (u.1, u.2 + (v.2 - u.2).toNat) :=
              Prod.ext hu1v1.symm (by have := (gridLe_iff.mp huv).2; omega)
            have hv2 : v = (u.1, (u.2 + 1) + (v.2 - (u.2 + 1)).toNat) :=
              Prod.ext hu1v1.symm (by have := hlt2; omega)
            conv_rhs => rw [hv1]
            conv_lhs => rw [congrArg (ω (u.1, u.2 + 1) + gridLPP ω (u.1, u.2 + 1) ·) hv2]
            rw [gridLPP_vert, gridLPP_vert]
            have hspan : (v.2 - u.2).toNat = (v.2 - (u.2 + 1)).toNat + 1 := by omega
            rw [hspan, Finset.sum_range_succ']
            simp only [Nat.cast_zero, add_zero, add_comm]
            refine congrArg (ω (u.1, u.2 + 1) + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
            congr 1; ext <;> [skip; push_cast] <;> [rfl; ring]

/-- Whenever `gridLe u v`, `lppRightGeodesic ω u v` is a geodesic from `u` to `v`. -/
theorem isGeodesic_lppRightGeodesic (ω : ℤ × ℤ → ℝ) {u v : ℤ × ℤ} (huv : gridLe u v) :
    IsGeodesic ω u v (lppRightGeodesic ω u v) :=
  isGeodesic_lppRightGeodesic_aux _ ω u v huv rfl

private lemma exists_geodesic_switch_of_lt {ω : ℤ × ℤ → ℝ} {u₁ u₂ v : ℤ × ℤ}
    {γ₁ γ₂ : List (ℤ × ℤ)} (h₁ : IsGeodesic ω u₁ v γ₁) (h₂ : IsGeodesic ω u₂ v γ₂)
    (hsum : u₁.1 + u₁.2 = u₂.1 + u₂.2) (hu : u₁.1 ≤ u₂.1)
    {s : ℕ} (hs₁ : s < γ₁.length) (hs₂ : s < γ₂.length)
    (hlt : (γ₂[s]'hs₂).1 < (γ₁[s]'hs₁).1) :
    ∃ γ₂', IsGeodesic ω u₂ v γ₂' ∧ ∃ (hs' : s < γ₂'.length), γ₂'[s]'hs' = γ₁[s]'hs₁ := by
  have hlen : γ₁.length = γ₂.length := by
    rw [h₁.1.length_eq, h₂.1.length_eq]
    have hg₁ := gridLe_iff.mp h₁.1.gridLe
    have hg₂ := gridLe_iff.mp h₂.1.gridLe
    omega
  have hstep_fst {u₀ v₀ : ℤ × ℤ} {π : List (ℤ × ℤ)} (hπ : IsUpRightPath u₀ v₀ π)
      {i : ℕ} (hi' : i + 1 < π.length) :
      (π[i + 1]'hi').1 = (π[i]'(by omega)).1 ∨
        (π[i + 1]'hi').1 = (π[i]'(by omega)).1 + 1 := by
    rcases hπ.step_getElem hi' with h | h <;> rw [h]
    · right; rfl
    · left; rfl
  let f : ℕ → ℤ := fun i ↦
    if hi : i < γ₁.length ∧ i < γ₂.length then (γ₁[i]'hi.1).1 - (γ₂[i]'hi.2).1 else 0
  have hf_val : ∀ (i : ℕ) (hi₁ : i < γ₁.length) (hi₂ : i < γ₂.length),
      f i = (γ₁[i]'hi₁).1 - (γ₂[i]'hi₂).1 := fun i hi₁ hi₂ ↦ dite_eq_left ⟨hi₁, hi₂⟩
  have hf0 : f 0 ≤ 0 := by
    rw [hf_val 0 (List.length_pos_of_ne_nil h₁.1.ne_nil) (List.length_pos_of_ne_nil h₂.1.ne_nil),
      h₁.1.getElem_zero, h₂.1.getElem_zero]
    omega
  have hfs : 0 ≤ f s := by
    rw [hf_val s hs₁ hs₂]
    omega
  obtain ⟨a, _, has, ha0⟩ :=
    discrete_ivt_int (Nat.zero_le s) hf0 hfs fun i _ his ↦ by
    have hi₁ : i < γ₁.length := by omega
    have hi₂ : i < γ₂.length := by omega
    have hi₁' : i + 1 < γ₁.length := by omega
    have hi₂' : i + 1 < γ₂.length := by omega
    rw [hf_val (i + 1) hi₁' hi₂', hf_val i hi₁ hi₂]
    rcases hstep_fst h₁.1 hi₁' with h1 | h1 <;>
      rcases hstep_fst h₂.1 hi₂' with h2 | h2 <;> rw [h1, h2] <;> omega
  have ha₁ : a < γ₁.length := by omega
  have ha₂ : a < γ₂.length := by omega
  rw [hf_val a ha₁ ha₂] at ha0
  have ha_eq : γ₁[a]'ha₁ = γ₂[a]'ha₂ := by
    have s1 := h₁.1.sum_coords_getElem ha₁
    have s2 := h₂.1.sum_coords_getElem ha₂
    exact Prod.ext (by omega) (by omega)
  obtain ⟨hpre₁, hsuf₁, _⟩ := h₁.1.split_at_index ha₁
  obtain ⟨hpre₂, hsuf₂, _⟩ := h₂.1.split_at_index ha₂
  rw [← ha_eq] at hpre₂ hsuf₂
  have hγ₁'_path : IsUpRightPath u₁ v (γ₁.take (a + 1) ++ (γ₂.drop a).tail) := hpre₁.append hsuf₂
  have hγ₂'_path : IsUpRightPath u₂ v (γ₂.take (a + 1) ++ (γ₁.drop a).tail) := hpre₂.append hsuf₁
  have hsum_w :
      gridPathWeight ω (γ₁.take (a + 1) ++ (γ₂.drop a).tail) +
          gridPathWeight ω (γ₂.take (a + 1) ++ (γ₁.drop a).tail) =
        gridLPP ω u₁ v + gridLPP ω u₂ v := by
    rw [gridPathWeight_append_tail ω hpre₁.ne_nil,
      gridPathWeight_append_tail ω hpre₂.ne_nil,
      ← h₁.2, ← h₂.2,
      gridPathWeight_split_at_index ω h₁.1 ha₁,
      gridPathWeight_split_at_index ω h₂.1 ha₂]
    ring
  have hγ₂'_geo : IsGeodesic ω u₂ v (γ₂.take (a + 1) ++ (γ₁.drop a).tail) := by
    refine ⟨hγ₂'_path, le_antisymm (pathWeight_le_gridLPP ω hγ₂'_path) ?_⟩
    linarith [pathWeight_le_gridLPP ω hγ₁'_path]
  have hs' : s < (γ₂.take (a + 1) ++ (γ₁.drop a).tail).length := by
    have hlen' := hγ₂'_path.length_eq
    have hlen₂ := h₂.1.length_eq
    omega
  refine ⟨γ₂.take (a + 1) ++ (γ₁.drop a).tail, hγ₂'_geo, hs', ?_⟩
  have htk : (γ₂.take (a + 1)).length = a + 1 :=
    List.length_take_of_le (show a + 1 ≤ γ₂.length by omega)
  have has_lt : a < s := by
    by_contra hle
    have haseq : a = s := by omega
    have hx1 : (γ₁[a]'ha₁).1 = (γ₁[s]'hs₁).1 := by congr 2
    have hx2 : (γ₂[a]'ha₂).1 = (γ₂[s]'hs₂).1 := by congr 2
    omega
  have hge : (γ₂.take (a + 1)).length ≤ s := by omega
  rw [List.getElem_append_right hge]
  simp only [List.tail_drop, List.getElem_drop]
  congr 1
  omega

private lemma fst_le_lppRightGeodesic_aux :
    ∀ (d : ℕ) (ω : ℤ × ℤ → ℝ) (u v : ℤ × ℤ),
      gridLe u v → (v.1 - u.1).toNat + (v.2 - u.2).toNat = d →
      ∀ γ : List (ℤ × ℤ), IsGeodesic ω u v γ →
      ∀ r : ℕ, ∀ (hr₁ : r < γ.length) (hr₂ : r < (lppRightGeodesic ω u v).length),
        (γ[r]'hr₁).1 ≤ ((lppRightGeodesic ω u v)[r]'hr₂).1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro ω u v huv hd γ hγ r hr₁ hr₂
    have hrg := isGeodesic_lppRightGeodesic ω huv
    cases r with
    | zero =>
      rw [hγ.1.getElem_zero, hrg.1.getElem_zero]
    | succ s =>
      cases γ with
      | nil => exact (hγ.1.ne_nil rfl).elim
      | cons x xs =>
        have hxu : x = u := by simpa using (isUpRightPath_iff.mp hγ.1).1
        subst hxu
        cases xs with
        | nil =>
          simp only [List.length_singleton] at hr₁
          omega
        | cons y ys =>
          have hstep : y = (x.1 + 1, x.2) ∨ y = (x.1, x.2 + 1) := by
            cases (isUpRightPath_iff.mp hγ.1).2.2 with | cons_cons hs _ => exact hs
          have hp_tail : IsUpRightPath y v (y :: ys) :=
            isUpRightPath_iff.mpr
              ⟨rfl, by simpa using (isUpRightPath_iff.mp hγ.1).2.1,
                by cases (isUpRightPath_iff.mp hγ.1).2.2 with | cons_cons _ hc => exact hc⟩
          have hgeo_tail : IsGeodesic ω y v (y :: ys) := by
            refine ⟨hp_tail, le_antisymm (pathWeight_le_gridLPP ω hp_tail) ?_⟩
            have hle_xy : gridLe x y := by
              rcases hstep with h | h <;> rw [h]
              · exact gridLe_iff.mpr ⟨by omega, le_rfl⟩
              · exact gridLe_iff.mpr ⟨le_rfl, by omega⟩
            have hle := gridLPP_superadd ω hle_xy hp_tail.gridLe
            have hw : gridLPP ω x y = ω y := by
              rcases hstep with h | h <;> rw [h]
              · simpa using gridLPP_horiz ω x 1
              · simpa using gridLPP_vert ω x 1
            have hfull := hγ.2
            rw [gridPathWeight_cons_cons] at hfull
            linarith [pathWeight_le_gridLPP ω hp_tail]
          have hne_uv : x ≠ v := by
            intro hxv
            have hlen := hγ.1.length_eq
            rw [hxv] at hlen
            simp only [sub_self, Int.toNat_zero, zero_add, List.length_cons] at hlen hr₁
            omega
          by_cases hx : x.1 < v.1 ∧ (x.2 = v.2 ∨
              ω (x.1, x.2 + 1) + gridLPP ω (x.1, x.2 + 1) v ≤
                ω (x.1 + 1, x.2) + gridLPP ω (x.1 + 1, x.2) v)
          · simp only [lppRightGeodesic_cons_right huv hne_uv hx] at hr₂ ⊢
            have hu' : gridLe (x.1 + 1, x.2) v := gridLe_iff.mpr ⟨hx.1, (gridLe_iff.mp huv).2⟩
            have hd' : (v.1 - (x.1 + 1)).toNat + (v.2 - x.2).toNat < d := by
              have := gridLe_iff.mp huv; omega
            have hr' : s < (lppRightGeodesic ω (x.1 + 1, x.2) v).length := by
              simpa using Nat.lt_of_succ_lt_succ hr₂
            have hs1 : s < (y :: ys).length := by simpa using Nat.lt_of_succ_lt_succ hr₁
            simp only [List.getElem_cons_succ]
            rcases hstep with hy | hy
            · subst hy
              exact ih _ hd' ω (x.1 + 1, x.2) v hu' rfl ((x.1 + 1, x.2) :: ys) hgeo_tail s hs1 hr'
            · subst hy
              by_contra hlt
              rw [not_le] at hlt
              have hβ := isGeodesic_lppRightGeodesic ω hu'
              obtain ⟨β', hβ', hs_lt_β', hβ'_s⟩ :=
                exists_geodesic_switch_of_lt hgeo_tail hβ (by dsimp only; omega)
                  (by dsimp only; omega) hs1 hr' hlt
              have hcontra := ih _ hd' ω (x.1 + 1, x.2) v hu' rfl β' hβ' s hs_lt_β' hr'
              have hfst := congrArg Prod.fst hβ'_s
              omega
          · simp only [lppRightGeodesic_cons_up huv hne_uv hx] at hr₂ ⊢
            have hlt2 : x.2 < v.2 := by
              have ⟨h1, h2⟩ := gridLe_iff.mp huv
              by_cases hx1 : x.1 < v.1
              · by_cases hy : x.2 = v.2
                · exact absurd ⟨hx1, Or.inl hy⟩ hx
                · omega
              · exact lt_of_le_of_ne h2 fun h2eq ↦ hne_uv (Prod.ext (by omega) h2eq)
            have hu'' : gridLe (x.1, x.2 + 1) v := gridLe_iff.mpr ⟨(gridLe_iff.mp huv).1, hlt2⟩
            have hd'' : (v.1 - x.1).toNat + (v.2 - (x.2 + 1)).toNat < d := by
              have ⟨_, _⟩ := gridLe_iff.mp huv; omega
            have hr'' : s < (lppRightGeodesic ω (x.1, x.2 + 1) v).length := by
              simpa using Nat.lt_of_succ_lt_succ hr₂
            have hs1 : s < (y :: ys).length := by simpa using Nat.lt_of_succ_lt_succ hr₁
            simp only [List.getElem_cons_succ]
            rcases hstep with hy | hy
            · exfalso
              subst hy
              have h1' : x.1 < v.1 := (gridLe_iff.mp hp_tail.gridLe).1
              have hcmp : ω (x.1 + 1, x.2) + gridLPP ω (x.1 + 1, x.2) v <
                  ω (x.1, x.2 + 1) + gridLPP ω (x.1, x.2 + 1) v := by
                by_contra hle
                exact hx ⟨h1', Or.inr (not_lt.mp hle)⟩
              have hfull := hγ.2
              rw [gridPathWeight_cons_cons, gridLPP_dp_start ω h1' hlt2,
                max_eq_right hcmp.le] at hfull
              linarith [pathWeight_le_gridLPP ω hp_tail]
            · subst hy
              exact ih _ hd'' ω (x.1, x.2 + 1) v hu'' rfl ((x.1, x.2 + 1) :: ys)
                hgeo_tail s hs1 hr''

/-- Deterministic rightmost extremality of `lppRightGeodesic`: every geodesic `γ : u → v` lies
weakly to the left of `lppRightGeodesic ω u v` at every step index. -/
theorem IsGeodesic.fst_le_lppRightGeodesic {ω : ℤ × ℤ → ℝ} {u v : ℤ × ℤ} {γ : List (ℤ × ℤ)}
    (hγ : IsGeodesic ω u v γ) {r : ℕ} (hr₁ : r < γ.length)
    (hr₂ : r < (lppRightGeodesic ω u v).length) :
    (γ[r]'hr₁).1 ≤ ((lppRightGeodesic ω u v)[r]'hr₂).1 :=
  fst_le_lppRightGeodesic_aux _ ω u v hγ.1.gridLe rfl γ hγ r hr₁ hr₂

/-- Under `HasDistinctFiniteBoxSums ω`, every geodesic from `u` to `v` coincides with
`lppRightGeodesic ω u v`. -/
theorem HasDistinctFiniteBoxSums.geodesic_eq_lppRightGeodesic {ω : ℤ × ℤ → ℝ}
    (hω : HasDistinctFiniteBoxSums ω) {u v : ℤ × ℤ} {γ : List (ℤ × ℤ)}
    (hγ : IsGeodesic ω u v γ) :
    γ = lppRightGeodesic ω u v :=
  hω.geodesic_unique hγ (isGeodesic_lppRightGeodesic ω hγ.1.gridLe)

end RightmostGeodesic

end PaperLib.ProbabilityTheory
