module

public import PaperLib.Analysis.SeveralComplexVariables.PolydiscBoundary.LinearMeasureZero

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Rudin's Strictly Decreasing Graph Interpolation Theorem on the Two-Torus

This module proves Rudin's theorem that every compact subset of the exponential two-torus image
of the graph of an arbitrary strictly decreasing function $\psi \colon \mathbb{R} \to \mathbb{R}$
(not assumed continuous) is an annihilator-null set and hence an interpolation set for the
bidisc boundary algebra $A(\mathbb{T}^2)$, together with the positive-slope sharpness witness given
by the diagonal circle $\{(\zeta, \zeta) : \zeta \in \mathbb{T}\} \subseteq \mathbb{T}^2$.

## Main declarations

* `PaperLib.PolydiscBoundary.isAnnihilatorNullSet_polydiscBoundaryAlg_of_strictAnti_graph`:
  compact subsets of $\Phi(\Gamma_\psi)$ for strictly anti-monotone $\psi \colon \mathbb{R} \to
  \mathbb{R}$ are annihilator-null for $A(\mathbb{T}^2)$.
* `PaperLib.PolydiscBoundary.isInterpolationSet_polydiscBoundaryAlg_of_strictAnti_graph`:
  compact subsets of $\Phi(\Gamma_\psi)$ for strictly anti-monotone $\psi \colon \mathbb{R} \to
  \mathbb{R}$ are interpolation sets for $A(\mathbb{T}^2)$.
* `PaperLib.PolydiscBoundary.polytorusDiagTwo`, `PaperLib.PolydiscBoundary.polytorusDiagTwo_def`,
  `PaperLib.PolydiscBoundary.mem_polytorusDiagTwo_iff`,
`PaperLib.PolydiscBoundary.polytorusDiagTwo_eq_image_graph`,
  `PaperLib.PolydiscBoundary.isCompact_polytorusDiagTwo`,
  `PaperLib.PolydiscBoundary.not_isInterpolationSet_polydiscBoundaryAlg_polytorusDiagTwo`,
  `PaperLib.PolydiscBoundary.not_isAnnihilatorNullSet_polydiscBoundaryAlg_polytorusDiagTwo`:
  the compact diagonal circle $K_+ = \{(\zeta, \zeta) : \zeta \in \mathbb{T}\}$ witnesses failure
  of interpolation and annihilator-nullity for positive-slope graphs.

## References

* W. Rudin, *Function Theory in Polydisks*, W. A. Benjamin, New York, 1969, Theorem 6.3.5.
* T. W. Gamelin, *Uniform Algebras and Jensen Measures*, Cambridge University Press, 1979,
  doi:10.1017/cbo9780511662409.
-/

public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace PaperLib.PolydiscBoundary

open Complex

section DecreasingGraphHelpers

private lemma complexMeasure_variation_eq_zero_of_forall_isCompact_eq_zero {n : ℕ}
    (μ : ComplexMeasure (Fin n → Circle)) {S : Set (Fin n → Circle)} (hS : MeasurableSet S)
    (hcomp : ∀ E, E ⊆ S → IsCompact E → μ E = 0) :
    μ.variation S = 0 := by
  rw [VectorMeasure.variation_apply_eq_zero hS]
  intro B hBS hBm
  have hle_all : ∀ ε : ℝ, 0 < ε → ‖μ B‖ₑ ≤ ENNReal.ofReal ε := fun ε hε ↦ by
    by_cases hsmall : μ.variation B ≤ ENNReal.ofReal ε
    · exact (VectorMeasure.eNorm_measure_le_variation μ B).trans hsmall
    · push Not at hsmall
      obtain ⟨E, hEB, hEc, hE_gt⟩ := hBm.exists_lt_isCompact (ENNReal.sub_lt_self
        (measure_ne_top μ.variation B) hsmall.ne_bot (ENNReal.ofReal_pos.mpr hε).ne')
      have hEm : MeasurableSet E := hEc.isClosed.measurableSet
      have hdisj : Disjoint E (B \ E) := disjoint_sdiff_self_right
      have hBE_eq : μ B = μ E + μ (B \ E) := by
        rw [← VectorMeasure.of_union hdisj hEm (hBm.diff hEm), union_sdiff_cancel hEB]
      have hvar_add : μ.variation E + μ.variation (B \ E) = μ.variation B := by
        rw [← measure_union hdisj (hBm.diff hEm), union_sdiff_cancel hEB]
      have hvar_diff : μ.variation (B \ E) ≤ ENNReal.ofReal ε := by
        by_contra hgt; push Not at hgt
        have hadd := ENNReal.add_lt_add hE_gt hgt
        rw [hvar_add, tsub_add_cancel_of_le hsmall.le] at hadd; exact lt_irrefl _ hadd
      rw [hBE_eq, hcomp E (hEB.trans hBS) hEc, zero_add]
      exact (VectorMeasure.eNorm_measure_le_variation μ (B \ E)).trans hvar_diff
  exact eNorm_eq_zero.mp (le_bot_iff.mp (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦
    (hle_all (ε : ℝ) hε).trans (by simp)))

private lemma isAnnihilatorNullSet_of_hasLinearMeasureZero_set {n : ℕ}
    {S : Set (Fin n → Circle)} (hlmz : HasLinearMeasureZero S) :
    IsAnnihilatorNullSet (polydiscBoundaryAlg n : Set C(Fin n → Circle, ℂ)) S := by
  intro μ hμ
  choose V hVo hSV hVsum using fun k : ℕ ↦
    (hasLinearMeasureZero_iff.mp hlmz) ((k + 1 : ℝ)⁻¹) (by positivity)
  let G : Set (Fin n → Circle) := ⋂ k : ℕ, ⋃ m : ℕ, V k m
  have hG_meas : MeasurableSet G :=
    MeasurableSet.iInter fun k ↦ (isOpen_iUnion (hVo k)).measurableSet
  have hG_lmz : HasLinearMeasureZero G := by
    rw [hasLinearMeasureZero_iff]; intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨V k, hVo k, iInter_subset _ k, (hVsum k).trans
      ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (by simpa only [one_div] using hk))⟩
  have hG_zero : μ.variation G = 0 := by
    rw [hG_meas.measure_eq_iSup_isCompact, ← nonpos_iff_eq_zero]
    exact iSup₂_le fun E hEG ↦ iSup_le fun hE ↦
      (isAnnihilatorNullSet_polydiscBoundaryAlg_of_hasLinearMeasureZero
        hE (hG_lmz.mono hEG) μ hμ).le
  exact measure_mono_null (subset_iInter fun k ↦ hSV k) hG_zero

private lemma complexMeasure_eq_zero_of_tendsto_indicator
    (μ : ComplexMeasure (Fin 2 → Circle)) {E : Set (Fin 2 → Circle)} (hE : IsCompact E)
    {g : ℕ → (Fin 2 → Circle) → ℂ} {C : ℝ}
    (hg_meas : ∀ m, AEStronglyMeasurable (g m) μ.variation) (hg_bdd : ∀ m ζ, ‖g m ζ‖ ≤ C)
    (hg_zero : ∀ m, ∫ ζ, g m ζ * VectorMeasure.scalarRNDeriv μ μ.variation ζ ∂μ.variation = 0)
    (hg_on : ∀ ζ ∈ E, Tendsto (fun m ↦ g m ζ) atTop (𝓝 1))
    (hg_off : ∀ ζ ∉ E, Tendsto (fun m ↦ g m ζ) atTop (𝓝 0)) : μ E = 0 := by
  set u := VectorMeasure.scalarRNDeriv μ μ.variation
  have hu_int : Integrable u μ.variation := VectorMeasure.integrable_scalarRNDeriv μ μ.variation
  have hdens : μ.variation.withDensityᵥ u = μ :=
    VectorMeasure.withDensityᵥ_scalarRNDeriv μ μ.variation Measure.AbsolutelyContinuous.rfl
  have htend : Tendsto (fun m ↦ ∫ ζ, g m ζ * u ζ ∂μ.variation) atTop
      (𝓝 (∫ ζ, E.indicator u ζ ∂μ.variation)) := by
    refine tendsto_integral_of_dominated_convergence (fun ζ ↦ C * ‖u ζ‖)
      (fun m ↦ (hg_meas m).mul hu_int.aestronglyMeasurable) (hu_int.norm.const_mul C)
      (fun m ↦ ae_of_all _ fun ζ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hg_bdd m ζ) (norm_nonneg _))
      (ae_of_all _ fun ζ ↦ ?_)
    by_cases hζ : ζ ∈ E
    · rw [indicator_of_mem hζ]; simpa using (hg_on ζ hζ).mul_const (u ζ)
    · rw [indicator_of_notMem hζ]; simpa using (hg_off ζ hζ).mul_const (u ζ)
  rw [← hdens, withDensityᵥ_apply hu_int hE.isClosed.measurableSet,
    ← integral_indicator hE.isClosed.measurableSet]
  exact tendsto_nhds_unique htend (by simp_rw [hg_zero]; exact tendsto_const_nhds)

private lemma exists_compact_subset_image_eq {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {S A : Set X} (hS : IsCompact S) (hAS : A ⊆ S)
    {f : X → Y} (hf_cont : Continuous f) (hf_inj : InjOn f S) {E : Set Y}
    (hE : IsCompact E) (hEf : E ⊆ f '' A) :
    ∃ W : Set X, W ⊆ A ∧ IsCompact W ∧ f '' W = E := by
  refine ⟨S ∩ f ⁻¹' E, fun x ⟨hxS, hxE⟩ ↦ ?_, hS.inter_right (hE.isClosed.preimage hf_cont), ?_⟩
  · obtain ⟨y, hyA, hyfx⟩ := hEf hxE; rwa [← hf_inj (hAS hyA) hxS hyfx]
  · ext y
    refine ⟨by rintro ⟨x, ⟨_, hxE⟩, rfl⟩; exact hxE, fun hyE ↦ ?_⟩
    obtain ⟨x, hxA, rfl⟩ := hEf hyE; exact ⟨x, ⟨hAS hxA, hyE⟩, rfl⟩

private def squareQ (a b : ℤ) : Set (Fin 2 → ℝ) :=
  {p | p 0 ∈ Icc ((a : ℝ) * π) (((a : ℝ) + 1) * π) ∧
    p 1 ∈ Icc ((b : ℝ) * π) (((b : ℝ) + 1) * π)}

private lemma isCompact_squareQ (a b : ℤ) : IsCompact (squareQ a b) := by
  have heq : squareQ a b = Set.univ.pi ![Icc ((a : ℝ) * π) (((a : ℝ) + 1) * π),
      Icc ((b : ℝ) * π) (((b : ℝ) + 1) * π)] := by
    ext p; simp only [squareQ, mem_ofPred_eq, mem_univ_pi, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [heq]; exact isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc

private lemma iUnion_squareQ : (⋃ q : ℤ × ℤ, squareQ q.1 q.2) = Set.univ := by
  refine eq_univ_of_forall fun p ↦ mem_iUnion.mpr ⟨(⌊p 0 / π⌋, ⌊p 1 / π⌋), ?_⟩
  have hpi : 0 < π := Real.pi_pos
  exact ⟨⟨(le_div_iff₀ hpi).mp (Int.floor_le _), ((div_lt_iff₀ hpi).mp
      (Int.lt_floor_add_one _)).le⟩,
    ⟨(le_div_iff₀ hpi).mp (Int.floor_le _), ((div_lt_iff₀ hpi).mp (Int.lt_floor_add_one _)).le⟩⟩

private lemma injOn_polytorusExpCover_squareQ (a b : ℤ) :
    InjOn (polytorusExpCover 2) (squareQ a b) := by
  intro p hp q hq hpq
  have hpq0 : p 0 = q 0 := Circle.exp_injOn_Icc (by linarith [Real.pi_pos]) hp.1 hq.1
    (by simpa only [polytorusExpCover_apply] using congrFun hpq 0)
  have hpq1 : p 1 = q 1 := Circle.exp_injOn_Icc (by linarith [Real.pi_pos]) hp.2 hq.2
    (by simpa only [polytorusExpCover_apply] using congrFun hpq 1)
  ext i; fin_cases i <;> assumption

private lemma exists_graph_param {ψ : ℝ → ℝ} (hψ : StrictAnti ψ) {a b : ℤ}
    {L : Set (Fin 2 → ℝ)} (hL : IsCompact L) (hL_ne : L.Nonempty)
    (hL_sub : L ⊆ squareQ a b) (hL_graph : L ⊆ Set.range fun x : ℝ ↦ ![x, ψ x]) :
    ∃ (U : Set ℝ) (α : ℝ → ℝ),
      IsCompact U ∧ U.Nonempty ∧ Monotone α ∧ LipschitzWith 1 α ∧
      Monotone (fun u ↦ u - α u) ∧ LipschitzWith 1 (fun u ↦ u - α u) ∧
      (∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ < u₂ → α u₁ < α u₂) ∧
      (∀ u ∈ U, α u ∈ Icc ((a : ℝ) * π) (((a : ℝ) + 1) * π) ∧
        α u - u ∈ Icc ((b : ℝ) * π) (((b : ℝ) + 1) * π) ∧ ![α u, α u - u] ∈ L) ∧
      (polytorusExpCover 2 '' L =
        (fun u : ℝ ↦ polytorusExpCover 2 ![α u, α u - u]) '' U) := by
  let diff : (Fin 2 → ℝ) → ℝ := fun p ↦ p 0 - p 1
  let U : Set ℝ := diff '' L
  have hdiff_mono : StrictMono (fun x : ℝ ↦ x - ψ x) := fun _ _ hx ↦ sub_lt_sub hx (hψ hx)
  have hgraph_eq : ∀ p ∈ L, p 1 = ψ (p 0) := fun p hp ↦ by
    obtain ⟨x, hx⟩ := hL_graph hp; rw [← hx]; rfl
  have hdiff_inj : InjOn diff L := fun p hp q hq hpq ↦ by
    have hp0q0 : p 0 = q 0 := hdiff_mono.injective
      (by rwa [← hgraph_eq p hp, ← hgraph_eq q hq])
    ext i; fin_cases i <;> simp [hp0q0, hgraph_eq p hp, hgraph_eq q hq]
  have hdiff_le : ∀ p ∈ L, ∀ q ∈ L, diff p ≤ diff q →
      p 0 ≤ q 0 ∧ q 0 - p 0 ≤ diff q - diff p := fun p hp q hq hpq ↦ by
    have hp0q0 : p 0 ≤ q 0 := hdiff_mono.le_iff_le.mp (by
      simpa only [← hgraph_eq p hp, ← hgraph_eq q hq] using hpq)
    have hψ_le : ψ (q 0) ≤ ψ (p 0) := hψ.antitone hp0q0
    refine ⟨hp0q0, ?_⟩
    change q 0 - p 0 ≤ (q 0 - q 1) - (p 0 - p 1); rw [hgraph_eq p hp, hgraph_eq q hq]; linarith
  classical
  let pU : U → Fin 2 → ℝ := fun y ↦ y.2.choose
  have hpU_mem : ∀ y : U, pU y ∈ L := fun y ↦ y.2.choose_spec.1
  have hpU_diff : ∀ y : U, diff (pU y) = y.1 := fun y ↦ y.2.choose_spec.2
  let α : ℝ → ℝ := fun u ↦ ⨅ y : U, ((pU y) 0 + max 0 (u - y.1))
  have : Nonempty U := (hL_ne.image diff).to_subtype
  have hbdd : ∀ u : ℝ, BddBelow (Set.range fun y : U ↦ (pU y) 0 + max 0 (u - y.1)) := fun u ↦
    ⟨(a : ℝ) * π, by
      rintro _ ⟨y, rfl⟩
      exact le_add_of_le_of_nonneg (hL_sub (hpU_mem y)).1.1 (le_max_left _ _)⟩
  have hα_eq : ∀ y : U, α y.1 = (pU y) 0 := fun y ↦
    le_antisymm ((ciInf_le (hbdd y.1) y).trans_eq (by simp)) (le_ciInf fun z ↦ by
      rcases le_total z.1 y.1 with hzy | hyz
      · have hle := (hdiff_le (pU z) (hpU_mem z) (pU y) (hpU_mem y)
          (by simpa [hpU_diff] using hzy)).2
        rw [hpU_diff z, hpU_diff y] at hle; rw [max_eq_right (sub_nonneg.mpr hzy)]; linarith
      · exact (hdiff_le (pU y) (hpU_mem y) (pU z) (hpU_mem z)
          (by simpa [hpU_diff] using hyz)).1.trans (le_add_of_nonneg_right (le_max_left _ _)))
  have hα_mono : Monotone α := fun u v huv ↦ ciInf_mono (hbdd u) fun y ↦
    add_le_add_right (max_le_max_left 0 (sub_le_sub_right huv y.1)) _
  have hα_step : ∀ u v : ℝ, u ≤ v → α v ≤ α u + (v - u) := fun u v huv ↦ by
    rw [← sub_le_iff_le_add]; refine le_ciInf fun y ↦ ?_; rw [sub_le_iff_le_add]
    have hmax : max 0 (v - y.1) ≤ max 0 (u - y.1) + (v - u) :=
      max_le (by linarith [le_max_left (0 : ℝ) (u - y.1)])
        (by linarith [le_max_right (0 : ℝ) (u - y.1)])
    exact (ciInf_le (hbdd v) y).trans (by linarith)
  have hα_lip : LipschitzWith 1 α := LipschitzWith.of_le_add fun u v ↦ by
    rcases le_total u v with huv | hvu
    · exact (hα_mono huv).trans (le_add_of_nonneg_right dist_nonneg)
    · exact (hα_step v u hvu).trans_eq (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hvu)])
  have hnegβ_mono : Monotone (fun u ↦ u - α u) := fun u v huv ↦ by linarith [hα_step u v huv]
  have hnegβ_lip : LipschitzWith 1 (fun u ↦ u - α u) := LipschitzWith.of_le_add fun u v ↦ by
    rcases le_total u v with huv | hvu
    · exact (hnegβ_mono huv).trans (le_add_of_nonneg_right dist_nonneg)
    · have h1 := hα_mono hvu; rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hvu)]; linarith
  refine ⟨U, α, hL.image (by fun_prop), hL_ne.image diff, hα_mono, hα_lip, hnegβ_mono,
      hnegβ_lip, ?_, ?_, ?_⟩
  · intro u₁ hu₁ u₂ hu₂ hlt
    rw [hα_eq ⟨u₁, hu₁⟩, hα_eq ⟨u₂, hu₂⟩]
    have hle := (hdiff_le (pU ⟨u₁, hu₁⟩) (hpU_mem ⟨u₁, hu₁⟩)
      (pU ⟨u₂, hu₂⟩) (hpU_mem ⟨u₂, hu₂⟩) (by simp only [hpU_diff]; exact hlt.le)).1
    refine lt_of_le_of_ne hle fun heq ↦ hlt.ne ?_
    have h1 := hgraph_eq (pU ⟨u₁, hu₁⟩) (hpU_mem ⟨u₁, hu₁⟩)
    have h2 := hgraph_eq (pU ⟨u₂, hu₂⟩) (hpU_mem ⟨u₂, hu₂⟩)
    calc u₁ = diff (pU ⟨u₁, hu₁⟩) := (hpU_diff ⟨u₁, hu₁⟩).symm
      _ = (pU ⟨u₁, hu₁⟩) 0 - (pU ⟨u₁, hu₁⟩) 1 := rfl
      _ = (pU ⟨u₂, hu₂⟩) 0 - (pU ⟨u₂, hu₂⟩) 1 := by rw [h1, h2, heq]
      _ = u₂ := hpU_diff ⟨u₂, hu₂⟩
  · intro u hu
    have hmem := hpU_mem ⟨u, hu⟩; have hq := hL_sub hmem
    have h1 : (pU ⟨u, hu⟩) 0 - (pU ⟨u, hu⟩) 1 = u := hpU_diff ⟨u, hu⟩
    have hαu : α u = (pU ⟨u, hu⟩) 0 := hα_eq ⟨u, hu⟩
    have hvec : ![α u, α u - u] = pU ⟨u, hu⟩ := by
      ext i; fin_cases i <;> simp [hαu]; linarith
    refine ⟨hαu ▸ hq.1, ?_, hvec ▸ hmem⟩
    rw [hαu, show (pU ⟨u, hu⟩) 0 - u = (pU ⟨u, hu⟩) 1 by linarith]; exact hq.2
  · ext ζ; refine ⟨?_, ?_⟩
    · rintro ⟨p, hpL, rfl⟩
      refine ⟨diff p, mem_image_of_mem diff hpL, ?_⟩
      have hαp : α (diff p) = p 0 := by
        rw [hα_eq ⟨diff p, mem_image_of_mem diff hpL⟩]
        exact congrFun (hdiff_inj (hpU_mem ⟨diff p, _⟩) hpL (hpU_diff ⟨diff p, _⟩)) 0
      exact congrArg (polytorusExpCover 2) (by
        ext i; fin_cases i
        · exact hαp
        · change α (diff p) - diff p = p 1; rw [hαp]; dsimp only [diff]; ring)
    · rintro ⟨u, hu, rfl⟩
      have h1 : (pU ⟨u, hu⟩) 0 - (pU ⟨u, hu⟩) 1 = u := hpU_diff ⟨u, hu⟩
      have hαu : α u = (pU ⟨u, hu⟩) 0 := hα_eq ⟨u, hu⟩
      refine ⟨pU ⟨u, hu⟩, hpU_mem ⟨u, hu⟩, congrArg (polytorusExpCover 2) ?_⟩
      ext i; fin_cases i
      · exact hαu.symm
      · change (pU ⟨u, hu⟩) 1 = α u - u; rw [hαu]; linarith

private lemma deriv_mem_Icc_zero_one_of_monotone_lipschitz {α : ℝ → ℝ}
    (hmono : Monotone α) (hlip : LipschitzWith 1 α) {u : ℝ} (hd : DifferentiableAt ℝ α u) :
    0 ≤ deriv α u ∧ deriv α u ≤ 1 := by
  have h1 : ∀ t : ℝ, u < t → 0 ≤ (α t - α u) / (t - u) ∧ (α t - α u) / (t - u) ≤ 1 :=
    fun t ht ↦ by
      have hpos : 0 < t - u := sub_pos.mpr ht
      have hle := hlip.dist_le_mul t u
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_of_pos hpos] at hle
      exact ⟨div_nonneg (sub_nonneg.mpr (hmono ht.le)) hpos.le,
        (div_le_one hpos).mpr ((le_abs_self _).trans hle)⟩
  have htend : Tendsto (fun t ↦ (α t - α u) / (t - u)) (𝓝[>] u) (𝓝 (deriv α u)) := by
    simpa only [slope_fun_def_field] using
      (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left (nhdsGT_le_nhdsNE u)
  exact ⟨ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht ↦ (h1 t ht).1),
    le_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht ↦ (h1 t ht).2)⟩

private lemma hasDerivAt_one_sub_exp_mul_I {θ : ℝ → ℝ} {θ' u₀ : ℝ} (hθ : HasDerivAt θ θ' u₀) :
    HasDerivAt (fun u ↦ 1 - star (Circle.exp (θ u₀) : ℂ) * (Circle.exp (θ u) : ℂ))
      (-((θ' : ℂ) * Complex.I)) u₀ := by
  have h1 : HasDerivAt (fun u ↦ ((θ u : ℂ) * Complex.I)) ((θ' : ℂ) * Complex.I) u₀ :=
    hθ.ofReal_comp.mul_const Complex.I
  have h2 : HasDerivAt (fun u ↦ (Circle.exp (θ u) : ℂ))
      ((Circle.exp (θ u₀) : ℂ) * ((θ' : ℂ) * Complex.I)) u₀ := by
    have hs := (Complex.hasDerivAt_exp ((θ u₀ : ℂ) * Complex.I)).scomp u₀ h1
    rw [smul_eq_mul, mul_comm] at hs
    simpa only [Function.comp_def, Circle.coe_exp] using hs
  have h3 := (hasDerivAt_const u₀ (1 : ℂ)).fun_sub (h2.const_mul (star (Circle.exp (θ u₀) : ℂ)))
  have hstar : star (Circle.exp (θ u₀) : ℂ) * (Circle.exp (θ u₀) : ℂ) = 1 := by
    rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe]; norm_num
  simpa only [zero_sub, ← mul_assoc, hstar, one_mul] using h3

private lemma lipschitzWith_one_gamma {α : ℝ → ℝ}
    (hα_lip : LipschitzWith 1 α) (hβ_lip : LipschitzWith 1 (fun u ↦ u - α u)) :
    LipschitzWith 1 (fun u : ℝ ↦ polytorusExpCover 2 ![α u, α u - u]) :=
  LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ by
    rw [NNReal.coe_one, one_mul]
    refine ((lipschitzWith_one_polytorusExpCover 2).dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]; intro i; fin_cases i
    · simpa using hα_lip.dist_le_mul u v
    · have h1 := hβ_lip.dist_le_mul u v
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h1
      change |((α u - u) - (α v - v))| ≤ |u - v|
      rw [show α u - u - (α v - v) = -((u - α u) - (v - α v)) by ring, abs_neg]; exact h1

end DecreasingGraphHelpers

section ProjectionCases

private def pullbackDomainAlg {m n : ℕ} (T : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ))
    (hT_ball : ∀ z ∈ ball (0 : Fin m → ℂ) 1, T z ∈ ball (0 : Fin n → ℂ) 1)
    (hT_cb : ∀ z ∈ closure (ball (0 : Fin m → ℂ) 1), T z ∈ closure (ball (0 : Fin n → ℂ) 1))
    (f : Complex.DomainAlg (ball (0 : Fin n → ℂ) 1)) :
    Complex.DomainAlg (ball (0 : Fin m → ℂ) 1) :=
  Complex.DomainAlg.of (ball (0 : Fin m → ℂ) 1)
    ((continuousOn_iff_continuous_domRestrict (f := fun z ↦
      Complex.bcfZeroExtendOn (closure (ball (0 : Fin n → ℂ) 1)) f.1 (T z))).mpr
      ((f.1.continuous.comp ((T.continuous.comp continuous_subtype_val).subtype_mk
        fun z ↦ hT_cb z.1 z.2)).congr
        fun z ↦ (Complex.bcfZeroExtendOn_of_mem _ f.1 (hT_cb z.1 z.2)).symm))
    ((Complex.mem_domainAlg_iff.mp f.2).comp T.differentiable.differentiableOn hT_ball)
    fun _ _ ↦ Complex.norm_bcfZeroExtendOn_le _ f.1 _

private lemma pullbackDomainAlg_apply {m n : ℕ} (T : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ))
    (hT_ball : ∀ z ∈ ball (0 : Fin m → ℂ) 1, T z ∈ ball (0 : Fin n → ℂ) 1)
    (hT_cb : ∀ z ∈ closure (ball (0 : Fin m → ℂ) 1), T z ∈ closure (ball (0 : Fin n → ℂ) 1))
    (f : Complex.DomainAlg (ball (0 : Fin n → ℂ) 1)) (z : closure (ball (0 : Fin m → ℂ) 1)) :
    (pullbackDomainAlg T hT_ball hT_cb f).1 z = f.1 ⟨T z.1, hT_cb z.1 z.2⟩ :=
  (Complex.DomainAlg.of_apply _ _ _ _ z).trans
    (Complex.bcfZeroExtendOn_of_mem _ f.1 (hT_cb z.1 z.2))

private lemma piProjCLM_mem_ball {m n : ℕ} (k : Fin m)
    {z : Fin m → ℂ} (hz : z ∈ ball (0 : Fin m → ℂ) 1) :
    (ContinuousLinearMap.pi fun _ : Fin n ↦ ContinuousLinearMap.proj (R := ℂ) k) z ∈
      ball (0 : Fin n → ℂ) 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one] at hz ⊢; exact fun _ ↦ hz k

private lemma piProjCLM_mem_closure_ball {m n : ℕ} (k : Fin m)
    {z : Fin m → ℂ} (hz : z ∈ closure (ball (0 : Fin m → ℂ) 1)) :
    (ContinuousLinearMap.pi fun _ : Fin n ↦ ContinuousLinearMap.proj (R := ℂ) k) z ∈
      closure (ball (0 : Fin n → ℂ) 1) := by
  rw [closure_ball (0 : Fin m → ℂ) one_ne_zero, mem_closedBall_zero_iff,
    pi_norm_le_iff_of_nonneg zero_le_one] at hz
  rw [closure_ball (0 : Fin n → ℂ) one_ne_zero, mem_closedBall_zero_iff,
    pi_norm_le_iff_of_nonneg zero_le_one]; exact fun _ ↦ hz k

private lemma comp_proj_mem_polydiscBoundaryAlg (j : Fin 2) {g : C(Fin 1 → Circle, ℂ)}
    (hg : g ∈ polydiscBoundaryAlg 1) :
    (⟨fun ζ : Fin 2 → Circle ↦ g (fun _ ↦ ζ j),
      g.continuous.comp (continuous_pi fun _ ↦ continuous_apply j)⟩ : C(Fin 2 → Circle, ℂ)) ∈
      polydiscBoundaryAlg 2 := by
  obtain ⟨f, rfl⟩ := mem_polydiscBoundaryAlg_iff.mp hg
  let T : (Fin 2 → ℂ) →L[ℂ] (Fin 1 → ℂ) :=
    ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.proj j
  refine mem_polydiscBoundaryAlg_iff.mpr
    ⟨pullbackDomainAlg T (fun _ ↦ piProjCLM_mem_ball j)
      (fun _ ↦ piProjCLM_mem_closure_ball j) f, ?_⟩
  ext ζ
  simp only [polydiscToBoundary_apply, ContinuousMap.coe_mk, pullbackDomainAlg_apply]
  have hmem : T (polytorusCoe 2 ζ) = polytorusCoe 1 (fun _ ↦ ζ j) := by
    ext _; simp [T, polytorusCoe_apply]
  exact congrArg f.1 (Subtype.ext hmem)

private lemma annihilating_restrict_proj_preimage {μ : ComplexMeasure (Fin 2 → Circle)}
    (hμ : IsAnnihilatingMeasure (polydiscBoundaryAlg 2 : Set C(Fin 2 → Circle, ℂ)) μ)
    (j : Fin 2) {E : Set (Fin 1 → Circle)} (hE : IsCompact E)
    (hlmz : HasLinearMeasureZero E) :
    let proj : (Fin 2 → Circle) → (Fin 1 → Circle) := fun ζ _ ↦ ζ j
    let indS : (Fin 2 → Circle) → ℂ := (proj ⁻¹' E).indicator fun _ ↦ (1 : ℂ)
    μ.Integrable indS ∧ IsAnnihilatingMeasure
      (polydiscBoundaryAlg 2 : Set C(Fin 2 → Circle, ℂ))
      (μ.withDensity indS (ContinuousLinearMap.mul ℝ ℂ)) := by
  intro proj indS
  have hproj_cont : Continuous proj := continuous_pi fun _ ↦ continuous_apply j
  have hS_meas : MeasurableSet (proj ⁻¹' E) :=
    hE.isClosed.measurableSet.preimage hproj_cont.measurable
  have hindS_int : μ.Integrable indS :=
    Integrable.of_bound (aestronglyMeasurable_const.indicator hS_meas) 1
      (ae_of_all _ fun ζ ↦ by by_cases hζ : ζ ∈ proj ⁻¹' E <;> simp [indS, hζ])
  refine ⟨hindS_int, ?_⟩
  obtain ⟨g, hg_mem, hg_norm, hg_on, hg_off⟩ :=
    exists_polydiscBoundaryAlg_peaking_seq_of_hasLinearMeasureZero hE hlmz
  set u := VectorMeasure.scalarRNDeriv μ μ.variation
  have hu_int : Integrable u μ.variation := VectorMeasure.integrable_scalarRNDeriv μ μ.variation
  have hdens : μ.variation.withDensityᵥ u = μ :=
    VectorMeasure.withDensityᵥ_scalarRNDeriv μ μ.variation Measure.AbsolutelyContinuous.rfl
  rw [isAnnihilatingMeasure_iff]
  intro f hf
  let g' : ℕ → C(Fin 2 → Circle, ℂ) :=
    fun m ↦ ⟨fun ζ ↦ g m (proj ζ), (g m).continuous.comp hproj_cont⟩
  have htend : Tendsto (fun m ↦ ∫ ζ, (f ζ * g' m ζ) * u ζ ∂μ.variation) atTop
      (𝓝 (∫ ζ, (f ζ * indS ζ) * u ζ ∂μ.variation)) := by
    refine tendsto_integral_of_dominated_convergence (fun ζ ↦ ‖f‖ * 2 * ‖u ζ‖)
      (fun m ↦ (f.continuous.aestronglyMeasurable.mul
        (g' m).continuous.aestronglyMeasurable).mul hu_int.aestronglyMeasurable)
      (hu_int.norm.const_mul (‖f‖ * 2)) (fun m ↦ ae_of_all _ fun ζ ↦ ?_) (ae_of_all _ fun ζ ↦ ?_)
    · rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (f.norm_coe_le_norm ζ)
        (((g m).norm_coe_le_norm (proj ζ)).trans (hg_norm m)) (norm_nonneg _) (norm_nonneg _))
        (norm_nonneg _)
    · by_cases hζ : ζ ∈ proj ⁻¹' E
      · simpa [indS, hζ, g'] using ((tendsto_const_nhds (x := f ζ)).mul (hg_on _ hζ)).mul_const _
      · simpa [indS, hζ, g'] using ((tendsto_const_nhds (x := f ζ)).mul (hg_off _ hζ)).mul_const _
  rw [VectorMeasure.integral_withDensity_mul hindS_int, ← hdens,
    VectorMeasure.integral_mul_withDensityᵥ hu_int]
  refine tendsto_nhds_unique htend (by
    simp_rw [show ∀ m, ∫ ζ, (f ζ * g' m ζ) * u ζ ∂μ.variation = 0 from fun m ↦ by
      rw [← VectorMeasure.integral_mul_withDensityᵥ hu_int, hdens]
      simpa only [ContinuousMap.mul_apply] using (isAnnihilatingMeasure_iff.mp hμ) (f * g' m)
        ((polydiscBoundaryAlg 2).mul_mem hf
          (comp_proj_mem_polydiscBoundaryAlg j (hg_mem m)))]
    exact tendsto_const_nhds)

private lemma tendsto_one_sub_sq_inv_pow :
    Tendsto (fun k : ℕ ↦
      ((1 - ((k + 1 : ℝ) ^ 2)⁻¹ / (2 * (1 + ((k + 1 : ℝ) ^ 2)⁻¹)) : ℝ) : ℂ) ^ (k + 1))
      atTop (𝓝 1) := by
  let ε : ℕ → ℝ := fun k ↦ ((k + 1 : ℝ) ^ 2)⁻¹
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by dsimp only [ε]; positivity
  have hle1 : ∀ k, ε k / (2 * (1 + ε k)) ≤ 1 := fun k ↦
    (div_le_one (by linarith [hε_pos k])).mpr (by linarith [hε_pos k])
  have hlo : ∀ k : ℕ, 1 - ((k + 1 : ℝ) * (ε k / (2 * (1 + ε k)))) ≤
      (1 - ε k / (2 * (1 + ε k))) ^ (k + 1) := fun k ↦ by
    have hber := one_add_mul_le_pow (a := -(ε k / (2 * (1 + ε k)))) (by linarith [hle1 k]) (k + 1)
    push_cast at hber; rwa [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at hber
  have hhi : ∀ k : ℕ, (1 - ε k / (2 * (1 + ε k))) ^ (k + 1) ≤ 1 := fun k ↦
    pow_le_one₀ (by linarith [hle1 k]) (sub_le_self 1 (by positivity [hε_pos k]))
  have hterm_lim : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ) * (ε k / (2 * (1 + ε k)))) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ by positivity [hε_pos k]) (fun k ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    dsimp only [ε]
    have h1 : ((k : ℝ) + 1) * ((((k : ℝ) + 1) ^ 2)⁻¹ / (2 * (1 + (((k : ℝ) + 1) ^ 2)⁻¹))) ≤
        ((k : ℝ) + 1) * (((k : ℝ) + 1) ^ 2)⁻¹ := by
      gcongr; exact div_le_self (by positivity)
        (by linarith [show (0 : ℝ) ≤ (((k : ℝ) + 1) ^ 2)⁻¹ by positivity])
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact h1.trans_eq (by field_simp [hkpos.ne'])
  have hreal_lim := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hterm_lim) tendsto_const_nhds hlo hhi
  simp_rw [← Complex.ofReal_pow]
  exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp hreal_lim).congr fun _ ↦ rfl).trans
    (by rw [Complex.ofReal_one])

private lemma tendsto_half_add_approx_pow {w : ℂ} (hw_norm : ‖w‖ = 1) (hw_ne : w ≠ 1)
    {a : ℕ → ℂ} (ha : ∀ k, a k = ((1 / 2 : ℂ) *
      (1 + ((1 + ((k + 1 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)⁻¹ * w)) ^ (k + 1)) :
    Tendsto a atTop (𝓝 0) := by
  let ε : ℕ → ℝ := fun k ↦ ((k + 1 : ℝ) ^ 2)⁻¹
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by dsimp only [ε]; positivity
  have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw_norm, one_pow]
  have hw_re_lt : w.re < 1 := lt_of_le_of_ne ((Complex.re_le_norm w).trans_eq hw_norm)
    fun hre1 ↦ hw_ne (Complex.ext hre1 (sq_eq_zero_iff.mp (by nlinarith [hsq])))
  have hr_lt : ‖(1 + w) / 2‖ < 1 := by
    rw [← sq_lt_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [show ((1 + w) / 2).re = (1 + w.re) / 2 by simp,
      show ((1 + w) / 2).im = w.im / 2 by simp]; nlinarith
  let r : ℝ := (‖(1 + w) / 2‖ + 1) / 2
  have hbound_ev : ∀ᶠ k in atTop, ‖a k‖ ≤ r ^ (k + 1) := by
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (1 - ‖(1 + w) / 2‖) / 2 by linarith)
    refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
    rw [ha k, norm_pow]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ (k + 1)
    rw [show (1 / 2 : ℂ) * (1 + ((1 + ε k : ℝ) : ℂ)⁻¹ * w) =
        (1 + w) / 2 + ((((1 + ε k)⁻¹ - 1 : ℝ) : ℂ) * w) / 2 by push_cast; ring]
    have hdiff_norm : ‖((((1 + ε k)⁻¹ - 1 : ℝ) : ℂ) * w) / 2‖ ≤ ε k / 2 := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, hw_norm, mul_one,
        show ‖(2 : ℂ)‖ = 2 by norm_num,
        abs_of_nonpos (sub_nonpos.mpr (inv_le_one_of_one_le₀ (by linarith [hε_pos k]))),
        show -((1 + ε k)⁻¹ - 1) = ε k / (1 + ε k) by
          field_simp [show (1 + ε k : ℝ) ≠ 0 by linarith [hε_pos k]]; ring]
      gcongr; exact div_le_self (hε_pos k).le (by linarith [hε_pos k])
    have hε_le : ε k / 2 ≤ (1 - ‖(1 + w) / 2‖) / 2 := by
      have hk1 : ((K : ℝ) + 1) ≤ ((k : ℝ) + 1) := by exact_mod_cast Nat.succ_le_succ hk
      have hk_sq : (((k : ℝ) + 1) ^ 2)⁻¹ ≤ 1 / ((k : ℝ) + 1) := by
        rw [one_div]; exact inv_anti₀ (by positivity) (by nlinarith)
      have h1k : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by gcongr
      dsimp only [ε]; linarith
    exact (norm_add_le _ _).trans (by dsimp only [r]; linarith)
  exact squeeze_zero_norm' hbound_ev
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by dsimp only [r]; linarith)).comp
      (tendsto_add_atTop_nat 1))

private lemma exists_proj_continuous_section {F : Set (Fin 2 → Circle)} (hF : IsCompact F)
    (j : Fin 2) (hinj : InjOn (fun ζ : Fin 2 → Circle ↦ (fun _ : Fin 1 ↦ ζ j)) F) :
    let proj : (Fin 2 → Circle) → (Fin 1 → Circle) := fun ζ _ ↦ ζ j
    let other : Fin 2 := if j = 0 then 1 else 0
    ∃ τ : C(proj '' F, Circle),
      (∀ ζ ∈ F, ∀ hζ : proj ζ ∈ proj '' F, τ ⟨proj ζ, hζ⟩ = ζ other) ∧
      (∀ ζ : Fin 2 → Circle, ∀ hζ : proj ζ ∈ proj '' F, τ ⟨proj ζ, hζ⟩ = ζ other → ζ ∈ F) := by
  intro proj other
  have hproj_cont : Continuous proj := continuous_pi fun _ ↦ continuous_apply j
  have hcoord_cover : ∀ i : Fin 2, i = j ∨ i = other := fun i ↦ by
    fin_cases i <;> fin_cases j <;> simp [other]
  let φ : F → proj '' F := fun ζ ↦ ⟨proj ζ.1, mem_image_of_mem proj ζ.2⟩
  let e : F ≃ proj '' F := Equiv.ofBijective φ
    ⟨fun ζ₁ ζ₂ h ↦ Subtype.ext (hinj ζ₁.2 ζ₂.2 (congrArg Subtype.val h)),
      fun ⟨_, ζ, hζ, rfl⟩ ↦ ⟨⟨ζ, hζ⟩, rfl⟩⟩
  have he_symm_cont : Continuous e.symm := by
    have : CompactSpace F := isCompact_iff_compactSpace.mp hF
    refine continuous_iff_isClosed.mpr fun C hC ↦ ?_
    rw [← e.image_eq_preimage_symm C]
    exact (hC.isCompact.image ((hproj_cont.comp continuous_subtype_val).subtype_mk _)).isClosed
  let τ : C(proj '' F, Circle) :=
    ⟨fun ξ ↦ (e.symm ξ).1 other,
      (continuous_apply other).comp (continuous_subtype_val.comp he_symm_cont)⟩
  refine ⟨τ, fun ζ hζ hζimg ↦ ?_, fun ζ hζimg hτ ↦ ?_⟩
  · change (e.symm (e ⟨ζ, hζ⟩)).1 other = ζ other; rw [e.symm_apply_apply]
  · have hζ₀ : (e.symm ⟨proj ζ, hζimg⟩).1 = ζ := funext fun i ↦ by
      rcases hcoord_cover i with rfl | rfl
      · exact congrFun (congrArg Subtype.val (e.apply_symm_apply ⟨proj ζ, hζimg⟩)) 0
      · exact hτ
    exact hζ₀ ▸ (e.symm ⟨proj ζ, hζimg⟩).2

private lemma exists_proj_approx_alg1 {E : Set (Fin 1 → Circle)} (hE : IsCompact E)
    (hlmz : HasLinearMeasureZero E) (τ : C(E, Circle)) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ polydiscBoundaryAlg 1,
      (∀ ξ : E, q ξ.1 = star ((τ ξ : Circle) : ℂ)) ∧ ‖q‖ ≤ 1 + ε := by
  have : CompactSpace E := isCompact_iff_compactSpace.mp hE
  let φStar : C(E, ℂ) := ⟨fun ξ ↦ star ((τ ξ : Circle) : ℂ), by fun_prop⟩
  obtain ⟨q, hq_mem, hq_res, hq_norm⟩ :=
    exists_mem_of_isAnnihilatorNullSet (X := (polydiscBoundaryAlg 1).toSubmodule)
      (isClosed_polydiscBoundaryAlg 1) hE
      (isAnnihilatorNullSet_polydiscBoundaryAlg_of_hasLinearMeasureZero hE hlmz) φStar hε
  refine ⟨q, hq_mem, fun ξ ↦ ?_, hq_norm.trans (mul_le_of_le_one_right (by linarith)
    ((ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ by simp [φStar]))⟩
  simpa only [ContinuousMap.restrict_apply, φStar, ContinuousMap.coe_mk] using
    DFunLike.congr_fun hq_res ξ

private lemma proj_peaking_step {F : Set (Fin 2 → Circle)} (hF : IsCompact F) (j : Fin 2)
    (hlmz : HasLinearMeasureZero ((fun ζ : Fin 2 → Circle ↦ (fun _ : Fin 1 ↦ ζ j)) '' F))
    (τ : C(((fun ζ : Fin 2 → Circle ↦ (fun _ : Fin 1 ↦ ζ j)) '' F), Circle))
    (hτ_on : ∀ ζ ∈ F, ∀ hζ, τ ⟨fun _ ↦ ζ j, hζ⟩ = ζ (if j = 0 then 1 else 0)) (k : ℕ) :
    ∃ P : C(Fin 2 → Circle, ℂ),
      P ∈ polydiscBoundaryAlg 2 ∧ (∀ ζ, ‖P ζ‖ ≤ 1) ∧
      (∀ ζ ∈ F, P ζ = ((1 - ((k + 1 : ℝ) ^ 2)⁻¹ / (2 * (1 + ((k + 1 : ℝ) ^ 2)⁻¹)) : ℝ) : ℂ) ^
        (k + 1)) ∧
      (∀ ζ, ∀ hζ : (fun _ : Fin 1 ↦ ζ j) ∈ (fun ζ : Fin 2 → Circle ↦ (fun _ : Fin 1 ↦ ζ j)) '' F,
        P ζ = ((1 / 2 : ℂ) * (1 + ((1 + ((k + 1 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)⁻¹ *
          (star ((τ ⟨fun _ ↦ ζ j, hζ⟩ : Circle) : ℂ) *
            (ζ (if j = 0 then 1 else 0) : ℂ)))) ^ (k + 1)) := by
  let proj : (Fin 2 → Circle) → (Fin 1 → Circle) := fun ζ _ ↦ ζ j
  let other : Fin 2 := if j = 0 then 1 else 0
  let ε : ℝ := ((k + 1 : ℝ) ^ 2)⁻¹
  have hproj_cont : Continuous proj := continuous_pi fun _ ↦ continuous_apply j
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨q, hq_mem, hq_res, hq_bdd⟩ := exists_proj_approx_alg1 (hF.image hproj_cont) hlmz τ hε_pos
  let q' : C(Fin 2 → Circle, ℂ) := ⟨fun ζ ↦ q (proj ζ), q.continuous.comp hproj_cont⟩
  let mIdx : Fin 2 → ℕ := fun i ↦ if i = other then 1 else 0
  let zOther : C(Fin 2 → Circle, ℂ) := polytorusMonomial (fun i ↦ (mIdx i : ℤ))
  have hzOther_apply : ∀ ζ : Fin 2 → Circle, zOther ζ = (ζ other : ℂ) := fun ζ ↦ by
    simp only [zOther, mIdx, polytorusMonomial_apply]; fin_cases j <;> simp [other]
  have hbase_mem : (1 / 2 : ℂ) • (1 + ((1 + ε : ℝ) : ℂ)⁻¹ • (q' * zOther)) ∈
      polydiscBoundaryAlg 2 :=
    (polydiscBoundaryAlg 2).smul_mem ((polydiscBoundaryAlg 2).add_mem
      (polydiscBoundaryAlg 2).one_mem ((polydiscBoundaryAlg 2).smul_mem
        ((polydiscBoundaryAlg 2).mul_mem (comp_proj_mem_polydiscBoundaryAlg j hq_mem)
          (polytorusNatMonomial_mem_polydiscBoundaryAlg mIdx)) _)) _
  let P : C(Fin 2 → Circle, ℂ) :=
    ((1 / 2 : ℂ) • (1 + ((1 + ε : ℝ) : ℂ)⁻¹ • (q' * zOther))) ^ (k + 1)
  have hP_apply : ∀ ζ : Fin 2 → Circle, P ζ =
      ((1 / 2 : ℂ) * (1 + ((1 + ε : ℝ) : ℂ)⁻¹ * (q (proj ζ) * (ζ other : ℂ)))) ^ (k + 1) :=
    fun ζ ↦ by simp only [P, ContinuousMap.pow_apply, ContinuousMap.smul_apply,
      ContinuousMap.add_apply, ContinuousMap.one_apply, ContinuousMap.mul_apply, smul_eq_mul, q',
      ContinuousMap.coe_mk, hzOther_apply]
  refine ⟨P, (polydiscBoundaryAlg 2).pow_mem hbase_mem (k + 1),
    fun ζ ↦ ?_, fun ζ hζ ↦ ?_, fun ζ hζ ↦ ?_⟩
  · rw [hP_apply ζ, norm_pow]; refine pow_le_one₀ (norm_nonneg _) ?_
    have hq_le : ‖q (proj ζ)‖ ≤ 1 + ε := (q.norm_coe_le_norm (proj ζ)).trans hq_bdd
    have hterm : ‖((1 + ε : ℝ) : ℂ)⁻¹ * (q (proj ζ) * (ζ other : ℂ))‖ ≤ 1 := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith [hε_pos]),
        norm_mul, Circle.norm_coe, mul_one]
      exact (mul_le_mul_of_nonneg_left hq_le (by positivity)).trans_eq
        (inv_mul_cancel₀ (by linarith [hε_pos]))
    have hsum : ‖1 + ((1 + ε : ℝ) : ℂ)⁻¹ * (q (proj ζ) * (ζ other : ℂ))‖ ≤ 2 :=
      (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    calc ‖(1 / 2 : ℂ) * (1 + ((1 + ε : ℝ) : ℂ)⁻¹ * (q (proj ζ) * (ζ other : ℂ)))‖
        = (1 / 2 : ℝ) * ‖1 + ((1 + ε : ℝ) : ℂ)⁻¹ * (q (proj ζ) * (ζ other : ℂ))‖ := by
          rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      _ ≤ 1 := by linarith
  · have hres := hq_res ⟨proj ζ, mem_image_of_mem proj hζ⟩
    rw [hτ_on ζ hζ (mem_image_of_mem proj hζ)] at hres
    have hstar : star (ζ other : ℂ) * (ζ other : ℂ) = 1 := by
      rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe]; norm_num
    have hbase_eq : (1 / 2 : ℝ) * (1 + (1 + ε)⁻¹) = 1 - ε / (2 * (1 + ε)) := by
      field_simp [show 1 + ε ≠ 0 by linarith [hε_pos]]; ring
    dsimp only [ε] at hbase_eq
    rw [hP_apply ζ, hres, hstar, mul_one]
    exact congrArg (· ^ (k + 1)) (by
      simpa only [ε, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
        Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_ofNat] using
        congrArg Complex.ofReal hbase_eq)
  · rw [hP_apply ζ, hq_res ⟨proj ζ, hζ⟩]

private lemma complexMeasure_eq_zero_of_proj_hasLinearMeasureZero
    {μ : ComplexMeasure (Fin 2 → Circle)}
    (hμ : IsAnnihilatingMeasure (polydiscBoundaryAlg 2 : Set C(Fin 2 → Circle, ℂ)) μ)
    {F : Set (Fin 2 → Circle)} (hF : IsCompact F) (j : Fin 2)
    (hinj : InjOn (fun ζ : Fin 2 → Circle ↦ (fun _ : Fin 1 ↦ ζ j)) F)
    (hlmz : HasLinearMeasureZero
      ((fun ζ : Fin 2 → Circle ↦ (fun _ : Fin 1 ↦ ζ j)) '' F)) :
    μ F = 0 := by
  let proj : (Fin 2 → Circle) → (Fin 1 → Circle) := fun ζ _ ↦ ζ j
  have hproj_cont : Continuous proj := continuous_pi fun _ ↦ continuous_apply j
  have hE : IsCompact (proj '' F) := hF.image hproj_cont
  have hS_meas : MeasurableSet (proj ⁻¹' (proj '' F)) :=
    hE.isClosed.measurableSet.preimage hproj_cont.measurable
  let indS : (Fin 2 → Circle) → ℂ := (proj ⁻¹' (proj '' F)).indicator fun _ ↦ (1 : ℂ)
  obtain ⟨hindS_int, hν_ann⟩ := annihilating_restrict_proj_preimage hμ j hE hlmz
  obtain ⟨τ, hτ_on, hτ_mem⟩ := exists_proj_continuous_section hF j hinj
  choose P hP_mem hP_norm hP_on hP_off using fun k : ℕ ↦ proj_peaking_step hF j hlmz τ hτ_on k
  set u := VectorMeasure.scalarRNDeriv μ μ.variation
  have hu_int : Integrable u μ.variation := VectorMeasure.integrable_scalarRNDeriv μ μ.variation
  have hdens : μ.variation.withDensityᵥ u = μ :=
    VectorMeasure.withDensityᵥ_scalarRNDeriv μ μ.variation Measure.AbsolutelyContinuous.rfl
  refine complexMeasure_eq_zero_of_tendsto_indicator μ hF (g := fun k ζ ↦ P k ζ * indS ζ) (C := 1)
    (fun k ↦ (P k).continuous.aestronglyMeasurable.mul
      (aestronglyMeasurable_const.indicator hS_meas))
    (fun k ζ ↦ by
      have hind_le : ‖indS ζ‖ ≤ 1 := by
        by_cases hζ : ζ ∈ proj ⁻¹' (proj '' F) <;> simp [indS, hζ]
      exact (norm_mul_le _ _).trans (by
        calc ‖P k ζ‖ * ‖indS ζ‖ ≤ 1 * 1 :=
              mul_le_mul (hP_norm k ζ) hind_le (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1))
    (fun k ↦ by
      rw [← VectorMeasure.integral_mul_withDensityᵥ hu_int, hdens,
        ← VectorMeasure.integral_withDensity_mul hindS_int]
      exact (isAnnihilatingMeasure_iff.mp hν_ann) (P k) (hP_mem k))
    (fun ζ hζF ↦ by
      simpa [indS, subset_preimage_image proj F hζF] using
        tendsto_one_sub_sq_inv_pow.congr fun k ↦ (hP_on k ζ hζF).symm)
    (fun ζ hζF ↦ by
      by_cases hζS : ζ ∈ proj ⁻¹' (proj '' F)
      · have hlim : Tendsto (fun k ↦ P k ζ) atTop (𝓝 0) :=
          tendsto_half_add_approx_pow (by simp) (fun hw1 ↦ hζF (hτ_mem ζ hζS (by
            have h1 := congrArg (fun z : ℂ ↦ (τ ⟨proj ζ, hζS⟩ : ℂ) * z) hw1
            have hstar : ((τ ⟨proj ζ, hζS⟩ : Circle) : ℂ) *
                star ((τ ⟨proj ζ, hζS⟩ : Circle) : ℂ) = 1 := by
              rw [Complex.star_def, Complex.mul_conj', Circle.norm_coe]; norm_num
            rw [← mul_assoc, hstar, one_mul, mul_one] at h1
            exact Circle.coe_injective h1.symm))) (fun k ↦ hP_off k ζ hζS)
        simpa [indS, hζS] using hlim
      · simp [indS, hζS])

end ProjectionCases

section InteriorCase

private lemma exists_multiplicity_le_two_subcover {ι : Type*}
    (a b : ι → ℝ) {W : Set ℝ} (S : Finset ι) (hW : W ⊆ ⋃ i ∈ S, Ioo (a i) (b i)) :
    ∃ S' ⊆ S, W ⊆ ⋃ i ∈ S', Ioo (a i) (b i) ∧
      ∀ x : ℝ, (S'.filter fun i ↦ x ∈ Ioo (a i) (b i)).card ≤ 2 := by
  classical
  suffices h : ∀ (n : ℕ) (S : Finset ι), S.card = n → W ⊆ ⋃ i ∈ S, Ioo (a i) (b i) →
      ∃ S' ⊆ S, W ⊆ ⋃ i ∈ S', Ioo (a i) (b i) ∧
        ∀ x : ℝ, (S'.filter fun i ↦ x ∈ Ioo (a i) (b i)).card ≤ 2 from
    h S.card S rfl hW
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hcov
    by_cases hmult : ∀ x : ℝ, (S.filter fun i ↦ x ∈ Ioo (a i) (b i)).card ≤ 2
    · exact ⟨S, Subset.rfl, hcov, hmult⟩
    · push Not at hmult; obtain ⟨x, hx⟩ := hmult
      let T : Finset ι := S.filter fun i ↦ x ∈ Ioo (a i) (b i)
      have hT_pos : 2 < T.card := hx
      have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨iL, hiL_mem, hiL_min⟩ := T.exists_min_image a hT_ne
      obtain ⟨iR, hiR_mem, hiR_max⟩ := T.exists_max_image b hT_ne
      have hdiff_ne : (T \ {iL, iR}).Nonempty := by
        by_contra h_empty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h_empty
        have hle := Finset.card_le_card h_empty
        have hcard2 : ({iL, iR} : Finset ι).card ≤ 2 := Finset.card_le_two; omega
      obtain ⟨iM, hiM⟩ := hdiff_ne
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hiM
      have hiM_S : iM ∈ S := (Finset.mem_filter.mp hiM.1).1
      have hiL_S : iL ∈ S.erase iM :=
        Finset.mem_erase.mpr ⟨Ne.symm hiM.2.1, (Finset.mem_filter.mp hiL_mem).1⟩
      have hiR_S : iR ∈ S.erase iM :=
        Finset.mem_erase.mpr ⟨Ne.symm hiM.2.2, (Finset.mem_filter.mp hiR_mem).1⟩
      have hcov' : W ⊆ ⋃ i ∈ S.erase iM, Ioo (a i) (b i) := fun y hy ↦ by
        obtain ⟨i, hiS, hyi⟩ := mem_iUnion₂.mp (hcov hy)
        by_cases him : i = iM
        · rw [him] at hyi
          rcases lt_or_ge y (b iL) with hyL | hyR
          · exact mem_iUnion₂.mpr ⟨iL, hiL_S, (hiL_min iM hiM.1).trans_lt hyi.1, hyL⟩
          · exact mem_iUnion₂.mpr ⟨iR, hiR_S,
              (Finset.mem_filter.mp hiR_mem).2.1.trans ((Finset.mem_filter.mp hiL_mem).2.2.trans_le
                hyR), hyi.2.trans_le (hiR_max iM hiM.1)⟩
        · exact mem_iUnion₂.mpr ⟨i, Finset.mem_erase.mpr ⟨him, hiS⟩, hyi⟩
      obtain ⟨S', hS'_sub, hS'_cov, hS'_mult⟩ := ih (S.erase iM).card
        (by rw [← hcard]; exact Finset.card_erase_lt_of_mem hiM_S) (S.erase iM) rfl hcov'
      exact ⟨S', hS'_sub.trans (Finset.erase_subset _ _), hS'_cov, hS'_mult⟩

private lemma sum_sub_le_two_mul_of_multiplicity_le_two {ι : Type*}
    (a b : ι → ℝ) (S : Finset ι) {A B : ℝ} (hAB : A ≤ B)
    (hsub : ∀ i ∈ S, a i ≤ b i ∧ Ioo (a i) (b i) ⊆ Ioo A B)
    (hmult : ∀ x : ℝ, (S.filter fun i ↦ x ∈ Ioo (a i) (b i)).card ≤ 2) :
    ∑ i ∈ S, (b i - a i) ≤ 2 * (B - A) := by
  classical
  let f : ι → ℝ → ℝ := fun i x ↦ (Ioo (a i) (b i)).indicator (fun _ ↦ (1 : ℝ)) x
  let g : ℝ → ℝ := fun x ↦ 2 * (Ioo A B).indicator (fun _ ↦ (1 : ℝ)) x
  have hint_ind : ∀ u v : ℝ, u ≤ v → Integrable ((Ioo u v).indicator fun _ ↦ (1 : ℝ)) volume ∧
      ∫ x, (Ioo u v).indicator (fun _ ↦ (1 : ℝ)) x ∂volume = v - u := fun u v huv ↦
    ⟨(integrableOn_const (hs := by simp [Real.volume_Ioo])).integrable_indicator measurableSet_Ioo,
      by rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]⟩
  have hf_int : ∀ i ∈ S, Integrable (f i) volume := fun i hi ↦ (hint_ind _ _ (hsub i hi).1).1
  have hsum_le : ∀ x : ℝ, ∑ i ∈ S, f i x ≤ g x := fun x ↦ by
    have hcard_eq : ∑ i ∈ S, f i x = ((S.filter fun i ↦ x ∈ Ioo (a i) (b i)).card : ℝ) := by
      simp only [f, Set.indicator_apply]; rw [Finset.sum_boole]
    rw [hcard_eq]
    by_cases hne : (S.filter fun i ↦ x ∈ Ioo (a i) (b i)).Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne; rw [Finset.mem_filter] at hi₀
      simp only [g, indicator_of_mem ((hsub i₀ hi₀.1).2 hi₀.2), mul_one]; exact_mod_cast hmult x
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg zero_le_two (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  calc ∑ i ∈ S, (b i - a i)
      = ∑ i ∈ S, ∫ x, f i x ∂volume := Finset.sum_congr rfl fun i hi ↦
          (hint_ind _ _ (hsub i hi).1).2.symm
    _ = ∫ x, ∑ i ∈ S, f i x ∂volume := (integral_finsetSum S hf_int).symm
    _ ≤ ∫ x, g x ∂volume := integral_mono (integrable_finsetSum S hf_int)
          ((hint_ind _ _ hAB).1.const_mul 2) hsum_le
    _ = 2 * (B - A) := by rw [integral_const_mul, (hint_ind _ _ hAB).2]

private def weightedKer (w₁ w₂ : ℝ) (p : Fin 2 → Circle) (z : Fin 2 → ℂ) : ℂ :=
  (w₁ : ℂ) * (1 - star (p 0 : ℂ) * z 0) + (w₂ : ℂ) * (1 - star (p 1 : ℂ) * z 1)

private lemma weightedKer_re_nonneg {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (p : Fin 2 → Circle) {z : Fin 2 → ℂ} (hz : z ∈ closure (ball (0 : Fin 2 → ℂ) 1)) :
    0 ≤ (weightedKer w₁ w₂ p z).re := by
  have hz_cb := mem_closedBall_zero_iff.mp
    (closure_minimal ball_subset_closedBall isClosed_closedBall hz)
  have hcoord : ∀ j : Fin 2, 0 ≤ (1 - star (p j : ℂ) * z j).re := fun j ↦ by
    have h1 := Complex.re_le_norm (star (p j : ℂ) * z j)
    have h2 : ‖star (p j : ℂ) * z j‖ ≤ 1 := by
      rw [norm_mul, norm_star, Circle.norm_coe, one_mul]; exact (norm_le_pi_norm z j).trans hz_cb
    simp only [Complex.sub_re, Complex.one_re]; linarith
  simp only [weightedKer, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  exact add_nonneg (mul_nonneg hw₁ (hcoord 0)) (mul_nonneg hw₂ (hcoord 1))

private lemma weightedKer_re_lb {N : ℕ} {w₁ w₂ : ℝ} (hw₁ : (N : ℝ)⁻¹ ≤ w₁) (hw₂ : (N : ℝ)⁻¹ ≤ w₂)
    (p ζ : Fin 2 → Circle) :
    ((2 * (N : ℝ))⁻¹) * dist ζ p ^ 2 ≤ (weightedKer w₁ w₂ p (polytorusCoe 2 ζ)).re := by
  have hcoord : ∀ j : Fin 2, (1 - star (p j : ℂ) * (ζ j : ℂ)).re =
      (1 / 2 : ℝ) * ‖(ζ j : ℂ) - (p j : ℂ)‖ ^ 2 := fun j ↦ by
    set u : ℂ := (ζ j : ℂ); set v : ℂ := (p j : ℂ)
    have hsq (w : Circle) : (w : ℂ).re * (w : ℂ).re + (w : ℂ).im * (w : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
    have huv : ‖u - v‖ ^ 2 = (u.re - v.re) * (u.re - v.re) + (u.im - v.im) * (u.im - v.im) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    have hre : (1 - star v * u).re = 1 - (v.re * u.re + v.im * u.im) := by simp [Complex.mul_re]
    linarith [hsq (ζ j), hsq (p j)]
  have hdist_sq : dist ζ p ^ 2 ≤ ‖(ζ 0 : ℂ) - (p 0 : ℂ)‖ ^ 2 + ‖(ζ 1 : ℂ) - (p 1 : ℂ)‖ ^ 2 := by
    have hnn : 0 ≤ ‖(ζ 0 : ℂ) - (p 0 : ℂ)‖ ^ 2 + ‖(ζ 1 : ℂ) - (p 1 : ℂ)‖ ^ 2 := by positivity
    have hle : dist ζ p ≤ Real.sqrt (‖(ζ 0 : ℂ) - (p 0 : ℂ)‖ ^ 2 + ‖(ζ 1 : ℂ) - (p 1 : ℂ)‖ ^ 2) :=
      (dist_pi_le_iff (Real.sqrt_nonneg _)).mpr fun j ↦ by
        rw [show dist (ζ j) (p j) = dist (ζ j : ℂ) (p j : ℂ) from rfl, dist_eq_norm,
          ← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt (by
          fin_cases j <;> [exact le_add_of_nonneg_right (sq_nonneg _);
            exact le_add_of_nonneg_left (sq_nonneg _)])
    exact (pow_le_pow_left₀ dist_nonneg hle 2).trans_eq (Real.sq_sqrt hnn)
  simp only [weightedKer, polytorusCoe_apply, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hcoord]
  have hle1 : ((2 * (N : ℝ))⁻¹) * dist ζ p ^ 2 ≤
      (N : ℝ)⁻¹ * ((1 / 2 : ℝ) * ‖(ζ 0 : ℂ) - (p 0 : ℂ)‖ ^ 2) +
        (N : ℝ)⁻¹ * ((1 / 2 : ℝ) * ‖(ζ 1 : ℂ) - (p 1 : ℂ)‖ ^ 2) := by
    rw [show (2 * (N : ℝ))⁻¹ = (N : ℝ)⁻¹ * (1 / 2 : ℝ) by ring, mul_assoc, ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hdist_sq (by norm_num)) (by positivity)
  exact hle1.trans (add_le_add (mul_le_mul_of_nonneg_right hw₁ (by positivity))
    (mul_le_mul_of_nonneg_right hw₂ (by positivity)))

private lemma differentiable_weightedKer (w₁ w₂ : ℝ) (p : Fin 2 → Circle) :
    Differentiable ℂ (weightedKer w₁ w₂ p) :=
  (((differentiable_const (1 : ℂ)).sub
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).differentiable.const_mul
      _)).const_mul _).add (((differentiable_const (1 : ℂ)).sub
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).differentiable.const_mul
      _)).const_mul _)

private def weightedRat (w₁ w₂ : ℝ) (p : Fin 2 → Circle) (c : ℝ) (z : Fin 2 → ℂ) : ℂ :=
  (c : ℂ) / (weightedKer w₁ w₂ p z + (c : ℂ))

private lemma weightedKer_add_ne_zero {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (p : Fin 2 → Circle) {c : ℝ} (hc : 0 < c) {z : Fin 2 → ℂ}
    (hz : z ∈ closure (ball (0 : Fin 2 → ℂ) 1)) :
    weightedKer w₁ w₂ p z + (c : ℂ) ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
  linarith [weightedKer_re_nonneg hw₁ hw₂ p hz]

private lemma weightedRat_re_nonneg {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (p : Fin 2 → Circle) {c : ℝ} (hc : 0 < c) {z : Fin 2 → ℂ}
    (hz : z ∈ closure (ball (0 : Fin 2 → ℂ) 1)) :
    0 ≤ (weightedRat w₁ w₂ p c z).re := by
  dsimp only [weightedRat]
  rw [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
  have hre : 0 ≤ (weightedKer w₁ w₂ p z + (c : ℂ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re]; linarith [weightedKer_re_nonneg hw₁ hw₂ p hz]
  exact div_nonneg (mul_nonneg hc.le hre) (Complex.normSq_nonneg _)

private lemma quarter_le_re_weightedRat {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (p ζ : Fin 2 → Circle) {c : ℝ} (hc : 0 < c)
    (hker : ‖weightedKer w₁ w₂ p (polytorusCoe 2 ζ)‖ ≤ c) :
    (1 / 4 : ℝ) ≤ (weightedRat w₁ w₂ p c (polytorusCoe 2 ζ)).re := by
  set w : ℂ := weightedKer w₁ w₂ p (polytorusCoe 2 ζ) + (c : ℂ)
  have hw_re : c ≤ w.re := by
    simp only [w, Complex.add_re, Complex.ofReal_re]
    linarith [weightedKer_re_nonneg hw₁ hw₂ p (polytorusCoe_mem_closedPolydisc 2 ζ)]
  have hw_norm : ‖w‖ ≤ 2 * c := calc
    ‖w‖ ≤ ‖weightedKer w₁ w₂ p (polytorusCoe 2 ζ)‖ + ‖(c : ℂ)‖ := norm_add_le _ _
    _ ≤ c + c := by rw [Complex.norm_real, Real.norm_of_nonneg hc.le]; gcongr
    _ = 2 * c := (two_mul c).symm
  have hw_sq_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr
    (weightedKer_add_ne_zero hw₁ hw₂ p hc (polytorusCoe_mem_closedPolydisc 2 ζ))
  have hw_sq_le : Complex.normSq w ≤ 4 * c ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg w) hw_norm 2).trans_eq (by ring)
  change (1 / 4 : ℝ) ≤ ((c : ℂ) / w).re
  rw [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero,
    le_div_iff₀ hw_sq_pos]; nlinarith

private lemma norm_weightedRat_le {N : ℕ} (hN : 0 < N) {w₁ w₂ : ℝ}
    (hw₁ : (N : ℝ)⁻¹ ≤ w₁) (hw₂ : (N : ℝ)⁻¹ ≤ w₂) (p ζ : Fin 2 → Circle) {c δ : ℝ}
    (hc : 0 < c) (hδ_pos : 0 < δ) (hδ : δ ≤ dist ζ p) :
    ‖weightedRat w₁ w₂ p c (polytorusCoe 2 ζ)‖ ≤ (2 * (N : ℝ) / δ ^ 2) * c := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hre_lb : δ ^ 2 / (2 * (N : ℝ)) ≤
      ‖weightedKer w₁ w₂ p (polytorusCoe 2 ζ) + (c : ℂ)‖ := by
    have h1 : δ ^ 2 / (2 * (N : ℝ)) ≤ (weightedKer w₁ w₂ p (polytorusCoe 2 ζ)).re :=
      (show δ ^ 2 / (2 * (N : ℝ)) = (2 * (N : ℝ))⁻¹ * δ ^ 2 by ring) ▸
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ_pos.le hδ 2) (by positivity)).trans
          (weightedKer_re_lb hw₁ hw₂ p ζ)
    have h2 : (weightedKer w₁ w₂ p (polytorusCoe 2 ζ)).re ≤
        (weightedKer w₁ w₂ p (polytorusCoe 2 ζ) + (c : ℂ)).re := by simp [hc.le]
    exact h1.trans (h2.trans (Complex.re_le_norm _))
  change ‖(c : ℂ) / (weightedKer w₁ w₂ p (polytorusCoe 2 ζ) + (c : ℂ))‖ ≤ _
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le]
  calc c / ‖weightedKer w₁ w₂ p (polytorusCoe 2 ζ) + (c : ℂ)‖
      ≤ c / (δ ^ 2 / (2 * (N : ℝ))) := div_le_div_of_nonneg_left hc.le (by positivity) hre_lb
    _ = (2 * (N : ℝ) / δ ^ 2) * c := by rw [div_div_eq_mul_div, mul_comm c]; ring

private lemma exists_weighted_kernel_peaking_step
    {a b : ℤ} {α : ℝ → ℝ} {W : Set ℝ} (hW : IsCompact W) (hW_ne : W.Nonempty)
    (hW_sub : ∀ u ∈ W, α u ∈ Icc ((a : ℝ) * π) (((a : ℝ) + 1) * π) ∧
      α u - u ∈ Icc ((b : ℝ) * π) (((b : ℝ) + 1) * π))
    (N : ℕ) (hN : 3 ≤ N)
    (hW_diff : ∀ u ∈ W, DifferentiableAt ℝ α u ∧
      (N : ℝ)⁻¹ ≤ deriv α u ∧ deriv α u ≤ 1 - (N : ℝ)⁻¹)
    (hγ_cont : Continuous fun u : ℝ ↦ polytorusExpCover 2 ![α u, α u - u]) (m : ℕ) :
    let γ : ℝ → Fin 2 → Circle := fun u ↦ polytorusExpCover 2 ![α u, α u - u]
    let E : Set (Fin 2 → Circle) := γ '' W
    ∃ g ∈ polydiscBoundaryAlg 2, ‖g‖ ≤ 2 ∧
      (∀ ζ ∈ E, ‖g ζ - 1‖ ≤ Real.exp (-(2 : ℝ) ^ m / 4)) ∧
      (∀ ζ ∉ E, ∃ H : ℂ, g ζ = 1 - Complex.exp (-H) ∧
        ‖H‖ ≤ (18 * (N : ℝ) / infDist ζ E ^ 2) * (2⁻¹ : ℝ) ^ m) := by
  classical
  intro γ E
  have hE : IsCompact E := hW.image hγ_cont
  have hE_ne : E.Nonempty := hW_ne.image γ
  let w₁ : ℝ → ℝ := fun u₀ ↦ 1 - deriv α u₀
  let w₂ : ℝ → ℝ := fun u₀ ↦ deriv α u₀
  have hw₁_ge : ∀ u₀ ∈ W, (N : ℝ)⁻¹ ≤ w₁ u₀ := fun u₀ hu₀ ↦ by linarith [(hW_diff u₀ hu₀).2.2]
  have hw₂_ge : ∀ u₀ ∈ W, (N : ℝ)⁻¹ ≤ w₂ u₀ := fun u₀ hu₀ ↦ (hW_diff u₀ hu₀).2.1
  have hw₁_nn : ∀ u₀ ∈ W, 0 ≤ w₁ u₀ := fun u₀ hu₀ ↦
    (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹).trans (hw₁_ge u₀ hu₀)
  have hw₂_nn : ∀ u₀ ∈ W, 0 ≤ w₂ u₀ := fun u₀ hu₀ ↦
    (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹).trans (hw₂_ge u₀ hu₀)
  have hφ_self : ∀ u₀ : ℝ, weightedKer (w₁ u₀) (w₂ u₀) (γ u₀)
      (polytorusCoe 2 (γ u₀)) = 0 := fun u₀ ↦ by
    have hs (j : Fin 2) : 1 - star (γ u₀ j : ℂ) * (γ u₀ j : ℂ) = 0 := by
      rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe]; norm_num
    rw [weightedKer, polytorusCoe_apply, polytorusCoe_apply, hs 0, hs 1,
      mul_zero, mul_zero, add_zero]
  have hφ_deriv : ∀ u₀ ∈ W,
      HasDerivAt (fun u ↦ weightedKer (w₁ u₀) (w₂ u₀) (γ u₀) (polytorusCoe 2 (γ u)))
        0 u₀ := fun u₀ hu₀ ↦ by
    obtain ⟨hd, _, _⟩ := hW_diff u₀ hu₀
    have h0 := hasDerivAt_one_sub_exp_mul_I hd.hasDerivAt
    have h1 := hasDerivAt_one_sub_exp_mul_I (hd.hasDerivAt.fun_sub (hasDerivAt_id u₀))
    rw [show Circle.exp (α u₀) = γ u₀ 0 from
      (polytorusExpCover_apply 2 ![α u₀, α u₀ - u₀] 0).symm] at h0
    rw [show Circle.exp (α u₀ - id u₀) = γ u₀ 1 from
      (polytorusExpCover_apply 2 ![α u₀, α u₀ - u₀] 1).symm] at h1
    have hsum := (h0.const_mul (w₁ u₀ : ℂ)).add (h1.const_mul (w₂ u₀ : ℂ))
    have hcoeff : (w₁ u₀ : ℂ) * (-((deriv α u₀ : ℝ) : ℂ) * Complex.I) +
        (w₂ u₀ : ℂ) * (-(((deriv α u₀ - 1 : ℝ) : ℂ) * Complex.I)) = 0 := by
      dsimp only [w₁, w₂]; push_cast; ring
    rw [show -((deriv α u₀ : ℝ) : ℂ) * Complex.I =
      -(((deriv α u₀ : ℝ) : ℂ) * Complex.I) by ring] at hcoeff
    rw [hcoeff] at hsum
    exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
      simp [weightedKer, γ, polytorusExpCover_apply, polytorusCoe_apply])
  let η : ℝ := (4 : ℝ)⁻¹ ^ m
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  choose r hr_pos hr_lt1 hr_bound using fun u₀ : W ↦
    show ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ u ∈ Ioo (u₀.1 - r) (u₀.1 + r),
        ‖weightedKer (w₁ u₀.1) (w₂ u₀.1) (γ u₀.1) (polytorusCoe 2 (γ u))‖ ≤ η * r from by
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (hasDerivAt_iff_tendsto_slope.mp (hφ_deriv u₀.1 u₀.2)) η hη_pos
      refine ⟨min (δ / 2) (1 / 2), lt_min (half_pos hδ_pos) (by norm_num),
        (min_le_right _ _).trans_lt (by norm_num), fun u ⟨hu1, hu2⟩ ↦ ?_⟩
      by_cases hu0 : u = u₀.1
      · rw [hu0, hφ_self u₀.1, norm_zero]
        exact mul_nonneg hη_pos.le (lt_min (half_pos hδ_pos) (by norm_num)).le
      · have hdist : dist u u₀.1 < δ := by
          rw [Real.dist_eq, abs_lt]
          have hr_le : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
          constructor <;> linarith
        have hslope := hδ hu0 hdist
        rw [dist_zero_right, slope_def_module, hφ_self u₀.1, sub_zero, norm_smul,
          Real.norm_eq_abs, abs_inv, ← div_eq_inv_mul,
          div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hu0))] at hslope
        exact hslope.le.trans (mul_le_mul_of_nonneg_left
          (abs_lt.mpr ⟨by linarith, by linarith⟩).le hη_pos.le)
  obtain ⟨S, hSW⟩ := hW.elim_finite_subcover
    (fun u₀ : W ↦ Ioo (u₀.1 - r u₀) (u₀.1 + r u₀)) (fun _ ↦ isOpen_Ioo)
    fun u hu ↦ mem_iUnion.mpr ⟨⟨u, hu⟩, by have := hr_pos ⟨u, hu⟩; exact ⟨by linarith, by linarith⟩⟩
  obtain ⟨S', -, hS'_cov, hS'_mult⟩ := exists_multiplicity_le_two_subcover
    (fun u₀ : W ↦ u₀.1 - r u₀) (fun u₀ : W ↦ u₀.1 + r u₀) S hSW
  let A : ℝ := ((a : ℝ) - b - 1) * π - 1
  let B : ℝ := ((a : ℝ) - b + 1) * π + 1
  have hr_sum_lt : ∑ u₀ ∈ S', r u₀ < 9 := by
    have hr_sum_2 := sum_sub_le_two_mul_of_multiplicity_le_two
      (fun u₀ : W ↦ u₀.1 - r u₀) (fun u₀ : W ↦ u₀.1 + r u₀) S' (A := A) (B := B)
      (by linarith [Real.pi_pos])
      (fun u₀ _ ↦ by
        obtain ⟨⟨hα0, hα1⟩, ⟨hβ0, hβ1⟩⟩ := hW_sub u₀.1 u₀.2
        have hrp := hr_pos u₀; have hr1 := hr_lt1 u₀
        refine ⟨by linarith, fun x ⟨hx1, hx2⟩ ↦ ⟨by linarith, by linarith⟩⟩)
      hS'_mult
    have h2sum : ∑ u₀ ∈ S', ((u₀.1 + r u₀) - (u₀.1 - r u₀)) = 2 * ∑ u₀ ∈ S', r u₀ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hpi : B - A = 2 * π + 2 := by ring
    rw [h2sum, hpi] at hr_sum_2; linarith [Real.pi_lt_d2]
  let hTerm : W → (Fin 2 → ℂ) → ℂ := fun u₀ z ↦
    weightedRat (w₁ u₀.1) (w₂ u₀.1) (γ u₀.1) (η * r u₀) z
  let H_raw : (Fin 2 → ℂ) → ℂ := fun z ↦ ((2 : ℂ) ^ m) * ∑ u₀ ∈ S', hTerm u₀ z
  let G_raw : (Fin 2 → ℂ) → ℂ := fun z ↦ 1 - Complex.exp (-H_raw z)
  have hH_cont : ContinuousOn H_raw (closure (ball (0 : Fin 2 → ℂ) 1)) :=
    continuousOn_const.mul (continuousOn_finsetSum S' fun u₀ _ ↦ continuousOn_const.div
      (((differentiable_weightedKer (w₁ u₀.1) (w₂ u₀.1) (γ u₀.1)).continuous.add
        continuous_const).continuousOn)
      fun z hz ↦ weightedKer_add_ne_zero (hw₁_nn u₀.1 u₀.2) (hw₂_nn u₀.1 u₀.2) (γ u₀.1)
        (mul_pos hη_pos (hr_pos u₀)) hz)
  have hH_diff : DifferentiableOn ℂ H_raw (ball (0 : Fin 2 → ℂ) 1) :=
    ((DifferentiableOn.fun_sum (u := S') fun u₀ _ ↦
      (((differentiable_weightedKer (w₁ u₀.1) (w₂ u₀.1) (γ u₀.1)).add
        (differentiable_const _)).differentiableOn.fun_inv
        fun z hz ↦ weightedKer_add_ne_zero (hw₁_nn u₀.1 u₀.2) (hw₂_nn u₀.1 u₀.2) (γ u₀.1)
          (mul_pos hη_pos (hr_pos u₀)) (subset_closure hz)).const_smul
        ((η * r u₀ : ℝ) : ℂ) |>.congr fun _ _ ↦ div_eq_mul_inv _ _).const_smul
      ((2 : ℂ) ^ m)).congr fun _ _ ↦ rfl
  have hG_bdd : ∀ z ∈ closure (ball (0 : Fin 2 → ℂ) 1), ‖G_raw z‖ ≤ 2 := fun z hz ↦ by
    have hre : 0 ≤ (H_raw z).re := by
      have h2 : H_raw z = (((2 : ℝ) ^ m : ℝ) : ℂ) * ∑ u₀ ∈ S', hTerm u₀ z := by
        dsimp [H_raw]; push_cast; rfl
      rw [h2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun u₀ _ ↦ weightedRat_re_nonneg
        (hw₁_nn u₀.1 u₀.2) (hw₂_nn u₀.1 u₀.2) (γ u₀.1) (mul_pos hη_pos (hr_pos u₀)) hz)
    calc ‖1 - Complex.exp (-H_raw z)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-H_raw z)‖ := norm_sub_le _ _
      _ = 1 + Real.exp (-(H_raw z).re) := by rw [norm_one, Complex.norm_exp, Complex.neg_re]
      _ ≤ 1 + 1 := add_le_add_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hre)) 1
      _ = 2 := one_add_one_eq_two
  let f : Complex.DomainAlg (ball (0 : Fin 2 → ℂ) 1) := Complex.DomainAlg.of _
    (continuousOn_const.sub (Complex.continuous_exp.comp_continuousOn hH_cont.neg))
    ((differentiable_const (1 : ℂ)).differentiableOn.sub
      (Complex.differentiable_exp.comp_differentiableOn hH_diff.neg)) hG_bdd
  refine ⟨polydiscToBoundary 2 f, ⟨f, rfl⟩, (ContinuousMap.norm_le _ zero_le_two).mpr
    fun ζ ↦ hG_bdd _ (polytorusCoe_mem_closedPolydisc 2 ζ), fun ζ ⟨u, huW, hu_eq⟩ ↦ ?_,
    fun ζ hζ ↦ ?_⟩
  · subst hu_eq; obtain ⟨u₀, hu₀S', huI⟩ := mem_iUnion₂.mp (hS'_cov huW)
    have hq := quarter_le_re_weightedRat (hw₁_nn u₀.1 u₀.2) (hw₂_nn u₀.1 u₀.2) (γ u₀.1) (γ u)
      (mul_pos hη_pos (hr_pos u₀)) (hr_bound u₀ u huI)
    have hre_ge : (2 : ℝ) ^ m / 4 ≤ (H_raw (polytorusCoe 2 (γ u))).re := by
      have h2 : H_raw (polytorusCoe 2 (γ u)) =
          (((2 : ℝ) ^ m : ℝ) : ℂ) * ∑ v ∈ S', hTerm v (polytorusCoe 2 (γ u)) := by
        dsimp [H_raw]; push_cast; rfl
      rw [h2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum]
      have hterm := Finset.single_le_sum (f := fun v ↦ (hTerm v (polytorusCoe 2 (γ u))).re)
        (fun v _ ↦ weightedRat_re_nonneg (hw₁_nn v.1 v.2) (hw₂_nn v.1 v.2) (γ v.1)
          (mul_pos hη_pos (hr_pos v)) (polytorusCoe_mem_closedPolydisc 2 (γ u))) hu₀S'
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
    change ‖(1 - Complex.exp (-H_raw (polytorusCoe 2 (γ u)))) - 1‖ ≤ _
    rw [sub_sub_cancel_left, norm_neg, Complex.norm_exp, Complex.neg_re]
    exact Real.exp_le_exp.mpr (by linarith)
  · refine ⟨H_raw (polytorusCoe 2 ζ), rfl, ?_⟩
    have hδ_pos : 0 < infDist ζ E := (hE.isClosed.notMem_iff_infDist_pos hE_ne).mp hζ
    have h24 : (2 : ℝ) ^ m * η = (2⁻¹ : ℝ) ^ m := by dsimp only [η]; rw [← mul_pow]; norm_num
    calc ‖H_raw (polytorusCoe 2 ζ)‖
        = (2 : ℝ) ^ m * ‖∑ u₀ ∈ S', hTerm u₀ (polytorusCoe 2 ζ)‖ := by
          rw [norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
      _ ≤ (2 : ℝ) ^ m * ∑ u₀ ∈ S', ‖hTerm u₀ (polytorusCoe 2 ζ)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (2 : ℝ) ^ m * ∑ u₀ ∈ S', (2 * (N : ℝ) / infDist ζ E ^ 2) * (η * r u₀) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u₀ _ ↦
            norm_weightedRat_le (by omega) (hw₁_ge u₀.1 u₀.2) (hw₂_ge u₀.1 u₀.2) (γ u₀.1) ζ
              (mul_pos hη_pos (hr_pos u₀)) hδ_pos
              (infDist_le_dist_of_mem (mem_image_of_mem γ u₀.2))) (by positivity)
      _ = (2 * (N : ℝ) / infDist ζ E ^ 2) * ((2 : ℝ) ^ m * η) * ∑ u₀ ∈ S', r u₀ := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ ≤ (2 * (N : ℝ) / infDist ζ E ^ 2) * ((2 : ℝ) ^ m * η) * 9 :=
          mul_le_mul_of_nonneg_left hr_sum_lt.le (by positivity)
      _ = (18 * (N : ℝ) / infDist ζ E ^ 2) * (2⁻¹ : ℝ) ^ m := by rw [h24]; ring

private lemma complexMeasure_eq_zero_case_interior {μ : ComplexMeasure (Fin 2 → Circle)}
    (hμ : IsAnnihilatingMeasure (polydiscBoundaryAlg 2 : Set C(Fin 2 → Circle, ℂ)) μ)
    {a b : ℤ} {α : ℝ → ℝ} {W : Set ℝ} (hW : IsCompact W) (hW_ne : W.Nonempty)
    (hW_sub : ∀ u ∈ W, α u ∈ Icc ((a : ℝ) * π) (((a : ℝ) + 1) * π) ∧
      α u - u ∈ Icc ((b : ℝ) * π) (((b : ℝ) + 1) * π))
    (N : ℕ) (hN : 3 ≤ N) (hW_diff : ∀ u ∈ W, DifferentiableAt ℝ α u ∧
      (N : ℝ)⁻¹ ≤ deriv α u ∧ deriv α u ≤ 1 - (N : ℝ)⁻¹)
    (hγ_cont : Continuous fun u : ℝ ↦ polytorusExpCover 2 ![α u, α u - u]) :
    μ ((fun u : ℝ ↦ polytorusExpCover 2 ![α u, α u - u]) '' W) = 0 := by
  let γ : ℝ → Fin 2 → Circle := fun u ↦ polytorusExpCover 2 ![α u, α u - u]
  let E : Set (Fin 2 → Circle) := γ '' W
  have hE : IsCompact E := hW.image hγ_cont
  choose g hg_mem hg_norm hg_on hg_off using fun m ↦
    exists_weighted_kernel_peaking_step hW hW_ne hW_sub N hN hW_diff hγ_cont m
  set u := VectorMeasure.scalarRNDeriv μ μ.variation
  have hu_int : Integrable u μ.variation := VectorMeasure.integrable_scalarRNDeriv μ μ.variation
  have hdens : μ.variation.withDensityᵥ u = μ :=
    VectorMeasure.withDensityᵥ_scalarRNDeriv μ μ.variation Measure.AbsolutelyContinuous.rfl
  refine complexMeasure_eq_zero_of_tendsto_indicator μ hE (g := fun m ζ ↦ g m ζ) (C := 2)
    (fun m ↦ (g m).continuous.aestronglyMeasurable)
    (fun m ζ ↦ ((g m).norm_coe_le_norm ζ).trans (hg_norm m))
    (fun m ↦ by
      rw [← VectorMeasure.integral_mul_withDensityᵥ hu_int, hdens]
      exact (isAnnihilatingMeasure_iff.mp hμ) (g m) (hg_mem m))
    (fun ζ hζ ↦ by
      have hexp : Tendsto (fun m : ℕ ↦ Real.exp (-(2 : ℝ) ^ m / 4)) atTop (𝓝 0) := by
        have hcongr : (fun m : ℕ ↦ Real.exp (-(2 : ℝ) ^ m / 4)) =
            fun m : ℕ ↦ Real.exp ((-4⁻¹ : ℝ) * (2 : ℝ) ^ m) := by ext m; congr 1; ring
        rw [hcongr]; exact Real.tendsto_exp_atBot.comp
          ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop_of_neg (by norm_num))
      exact tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm (fun m ↦ hg_on m ζ hζ) hexp))
    (fun ζ hζ ↦ by
      choose H hH_eq hH_norm using fun m ↦ hg_off m ζ hζ
      have hH_zero : Tendsto H atTop (𝓝 0) := squeeze_zero_norm hH_norm (by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul (18 * (N : ℝ) / infDist ζ E ^ 2))
      have hlim := ((by fun_prop : Continuous fun w : ℂ ↦ 1 - Complex.exp (-w)).tendsto 0).comp
        hH_zero
      simp only [Function.comp_def, neg_zero, Complex.exp_zero, sub_self] at hlim
      exact hlim.congr fun m ↦ (hH_eq m).symm)

end InteriorCase

/-! ### Rudin's Strictly Decreasing Graph Theorem -/

section StrictlyDecreasingGraph

private lemma hasLinearMeasureZero_image_of_monotone_deriv_zero {f : ℝ → ℝ} {W : Set ℝ}
    (hW : IsCompact W) (hf_mono : Monotone f) (hf_deriv : ∀ u ∈ W, HasDerivAt f 0 u) :
    HasLinearMeasureZero (f '' W) := by
  have hvol : volume (f '' W) = 0 := by
    have hjac := lintegral_deriv_eq_volume_image_of_monotoneOn (f := f) (f' := fun _ ↦ (0 : ℝ))
      hW.isClosed.measurableSet (fun u hu ↦ (hf_deriv u hu).hasDerivWithinAt)
      (hf_mono.monotoneOn W)
    simpa using hjac.symm
  exact hasLinearMeasureZero_iff_hausdorffMeasure_one_eq_zero.mpr
    (by rw [MeasureTheory.hausdorffMeasure_real]; exact hvol)

private lemma measurableSet_polytorusExpCover_piece {ψ : ℝ → ℝ} (hψ : StrictAnti ψ) (a b : ℤ) :
    MeasurableSet (polytorusExpCover 2 ''
      {p ∈ squareQ a b | p 1 = ψ (p 0) ∧ ContinuousAt ψ (p 0)}) := by
  let S : Set (Fin 2 → ℝ) := {p ∈ squareQ a b | p 1 = ψ (p 0) ∧ ContinuousAt ψ (p 0)}
  let D : Set ℝ := {x : ℝ | ¬ ContinuousAt ψ x}
  have hD_count : D.Countable := hψ.antitone.countable_not_continuousAt
  have hcl_sub_Q : closure {p ∈ squareQ a b | p 1 = ψ (p 0)} ⊆ squareQ a b :=
    (isCompact_squareQ a b).isClosed.closure_subset_iff.mpr fun _ h ↦ h.1
  have hS_eq : S = closure {p ∈ squareQ a b | p 1 = ψ (p 0)} \
      (⋃ x ∈ D, {p ∈ squareQ a b | p 0 = x}) := by
    ext p
    refine ⟨fun ⟨hpQ, hp1, hpC⟩ ↦ ⟨subset_closure ⟨hpQ, hp1⟩, ?_⟩, fun ⟨hpcl, hpnot⟩ ↦ ?_⟩
    · simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_and]
      intro x hxD _ hp0; exact hxD (hp0 ▸ hpC)
    · have hpQ : p ∈ squareQ a b := hcl_sub_Q hpcl
      have hpC : ContinuousAt ψ (p 0) := by
        by_contra hxD; simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_and] at hpnot
        exact hpnot (p 0) hxD hpQ rfl
      obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hpcl
      have hu0 := (continuous_apply 0).continuousAt.tendsto.comp hu_lim
      have hu1 := (continuous_apply 1).continuousAt.tendsto.comp hu_lim
      exact ⟨hpQ, tendsto_nhds_unique hu1
        ((hpC.tendsto.comp hu0).congr fun k ↦ (hu_mem k).2.symm), hpC⟩
  have himg_eq : polytorusExpCover 2 '' S =
      (polytorusExpCover 2 '' closure {p ∈ squareQ a b | p 1 = ψ (p 0)}) \
        (⋃ x ∈ D, polytorusExpCover 2 '' {p ∈ squareQ a b | p 0 = x}) := by
    rw [hS_eq]
    have hdiff_img : polytorusExpCover 2 ''
        (closure {p ∈ squareQ a b | p 1 = ψ (p 0)} \
          (⋃ x ∈ D, {p ∈ squareQ a b | p 0 = x})) =
        (polytorusExpCover 2 '' closure {p ∈ squareQ a b | p 1 = ψ (p 0)}) \
          (polytorusExpCover 2 '' (⋃ x ∈ D, {p ∈ squareQ a b | p 0 = x})) := by
      ext ζ
      refine ⟨?_, fun ⟨⟨p, hpcl, hp_eq⟩, hpnot⟩ ↦
        ⟨p, ⟨hpcl, fun hpU ↦ hpnot ⟨p, hpU, hp_eq⟩⟩, hp_eq⟩⟩
      rintro ⟨p, ⟨hpcl, hpnot⟩, rfl⟩
      refine ⟨⟨p, hpcl, rfl⟩, ?_⟩
      rintro ⟨q, hqU, hqp⟩
      obtain ⟨x, _, hqx⟩ := mem_iUnion₂.mp hqU
      exact hpnot ((injOn_polytorusExpCover_squareQ a b hqx.1 (hcl_sub_Q hpcl) hqp) ▸ hqU)
    rw [hdiff_img, image_iUnion₂]
  rw [himg_eq]
  have h1 : MeasurableSet
      (polytorusExpCover 2 '' closure {p ∈ squareQ a b | p 1 = ψ (p 0)}) :=
    (((isCompact_squareQ a b).of_isClosed_subset isClosed_closure hcl_sub_Q).image
      (continuous_polytorusExpCover 2)).isClosed.measurableSet
  have h2 : MeasurableSet
      (⋃ x ∈ D, polytorusExpCover 2 '' {p ∈ squareQ a b | p 0 = x}) :=
    MeasurableSet.biUnion hD_count fun x _ ↦
      (((isCompact_squareQ a b).of_isClosed_subset
        ((isCompact_squareQ a b).isClosed.inter (isClosed_eq (continuous_apply 0) continuous_const))
        fun _ h ↦ h.1).image (continuous_polytorusExpCover 2)).isClosed.measurableSet
  exact h1.diff h2

private lemma variation_U0_eq_zero {μ : ComplexMeasure (Fin 2 → Circle)}
    (hμ : IsAnnihilatingMeasure (polydiscBoundaryAlg 2 : Set C(Fin 2 → Circle, ℂ)) μ)
    {a : ℤ} {U : Set ℝ} {α : ℝ → ℝ} (hU_comp : IsCompact U)
    (hα_mono : Monotone α) (hα_smono : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ < u₂ → α u₁ < α u₂)
    (hα_Icc : ∀ u ∈ U, α u ∈ Icc ((a : ℝ) * π) (((a : ℝ) + 1) * π))
    (hγ_inj : InjOn (fun u ↦ polytorusExpCover 2 ![α u, α u - u]) U)
    (hγ_cont : Continuous fun u ↦ polytorusExpCover 2 ![α u, α u - u])
    (hγ_sub_meas : ∀ A : Set ℝ, A ⊆ U → MeasurableSet A →
      MeasurableSet ((fun u ↦ polytorusExpCover 2 ![α u, α u - u]) '' A)) :
    μ.variation ((fun u ↦ polytorusExpCover 2 ![α u, α u - u]) ''
      ((U ∩ {u | DifferentiableAt ℝ α u}) ∩ deriv α ⁻¹' {0})) = 0 := by
  let γ : ℝ → Fin 2 → Circle := fun u ↦ polytorusExpCover 2 ![α u, α u - u]
  let U0 : Set ℝ := (U ∩ {u | DifferentiableAt ℝ α u}) ∩ deriv α ⁻¹' {0}
  have hU0_meas : MeasurableSet U0 :=
    (hU_comp.isClosed.measurableSet.inter (measurableSet_of_differentiableAt ℝ α)).inter
      ((measurable_deriv α) (measurableSet_singleton 0))
  refine complexMeasure_variation_eq_zero_of_forall_isCompact_eq_zero μ
    (hγ_sub_meas U0 (inter_subset_left.trans inter_subset_left) hU0_meas) fun F hFγ hF ↦ ?_
  obtain ⟨W, hWU0, hW_comp, hW_img⟩ := exists_compact_subset_image_eq hU_comp
    (inter_subset_left.trans inter_subset_left) hγ_cont hγ_inj hF hFγ
  rw [← hW_img]
  have hlmz_αW := hasLinearMeasureZero_image_of_monotone_deriv_zero hW_comp hα_mono fun u hu ↦ by
    have h0 := (hWU0 hu).2; rw [mem_preimage, mem_singleton_iff] at h0
    exact h0 ▸ (hWU0 hu).1.2.hasDerivAt
  let proj0 : (Fin 2 → Circle) → (Fin 1 → Circle) := fun ζ _ ↦ ζ 0
  have hproj0_eq : proj0 '' (γ '' W) =
      (fun t : ℝ ↦ polytorusExpCover 1 (fun _ ↦ t)) '' (α '' W) := by
    ext ξ; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨α u, ⟨u, hu, rfl⟩, by ext _; simp [proj0, γ, polytorusExpCover_apply]⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨γ u, ⟨u, hu, rfl⟩, by ext _; simp [proj0, γ, polytorusExpCover_apply]⟩
  have hline_lip : LipschitzWith 1 (fun t : ℝ ↦ polytorusExpCover 1 (fun _ ↦ t)) :=
    LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      rw [NNReal.coe_one, one_mul]
      refine ((lipschitzWith_one_polytorusExpCover 1).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]; exact fun _ ↦ le_rfl
  have hinj0 : InjOn proj0 (γ '' W) := by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ h12
    have hexp : Circle.exp (α u₁) = Circle.exp (α u₂) := by
      simpa [proj0, γ, polytorusExpCover_apply] using congrFun h12 0
    have hαeq : α u₁ = α u₂ := Circle.exp_injOn_Icc (by linarith [Real.pi_pos])
      (hα_Icc u₁ (hWU0 hu₁).1.1) (hα_Icc u₂ (hWU0 hu₂).1.1) hexp
    rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
    · exact ((hα_smono u₁ (hWU0 hu₁).1.1 u₂ (hWU0 hu₂).1.1 hlt).ne hαeq).elim
    · rfl
    · exact ((hα_smono u₂ (hWU0 hu₂).1.1 u₁ (hWU0 hu₁).1.1 hgt).ne hαeq.symm).elim
  exact complexMeasure_eq_zero_of_proj_hasLinearMeasureZero hμ
    (hW_comp.image hγ_cont) 0 hinj0
    (hproj0_eq ▸ LipschitzWith.hasLinearMeasureZero_image hline_lip hlmz_αW)

private lemma variation_U1_eq_zero {ψ : ℝ → ℝ} (hψ : StrictAnti ψ)
    {μ : ComplexMeasure (Fin 2 → Circle)}
    (hμ : IsAnnihilatingMeasure (polydiscBoundaryAlg 2 : Set C(Fin 2 → Circle, ℂ)) μ)
    {b : ℤ} {U : Set ℝ} {α : ℝ → ℝ} (hU_comp : IsCompact U)
    (hnegβ_mono : Monotone (fun u ↦ u - α u))
    (hβ_Icc : ∀ u ∈ U, α u - u ∈ Icc ((b : ℝ) * π) (((b : ℝ) + 1) * π))
    (hU_graph : ∀ u ∈ U, ∃ x : ℝ, ![x, ψ x] = ![α u, α u - u])
    (hγ_inj : InjOn (fun u ↦ polytorusExpCover 2 ![α u, α u - u]) U)
    (hγ_cont : Continuous fun u ↦ polytorusExpCover 2 ![α u, α u - u])
    (hγ_sub_meas : ∀ A : Set ℝ, A ⊆ U → MeasurableSet A →
      MeasurableSet ((fun u ↦ polytorusExpCover 2 ![α u, α u - u]) '' A)) :
    μ.variation ((fun u ↦ polytorusExpCover 2 ![α u, α u - u]) ''
      ((U ∩ {u | DifferentiableAt ℝ α u}) ∩ deriv α ⁻¹' {1})) = 0 := by
  let γ : ℝ → Fin 2 → Circle := fun u ↦ polytorusExpCover 2 ![α u, α u - u]
  let U1 : Set ℝ := (U ∩ {u | DifferentiableAt ℝ α u}) ∩ deriv α ⁻¹' {1}
  have hU1_meas : MeasurableSet U1 :=
    (hU_comp.isClosed.measurableSet.inter (measurableSet_of_differentiableAt ℝ α)).inter
      ((measurable_deriv α) (measurableSet_singleton 1))
  refine complexMeasure_variation_eq_zero_of_forall_isCompact_eq_zero μ
    (hγ_sub_meas U1 (inter_subset_left.trans inter_subset_left) hU1_meas) fun F hFγ hF ↦ ?_
  obtain ⟨W, hWU1, hW_comp, hW_img⟩ := exists_compact_subset_image_eq hU_comp
    (inter_subset_left.trans inter_subset_left) hγ_cont hγ_inj hF hFγ
  rw [← hW_img]
  let negβ : ℝ → ℝ := fun u ↦ u - α u
  have hlmz_βW := hasLinearMeasureZero_image_of_monotone_deriv_zero hW_comp hnegβ_mono fun u hu ↦ by
    have h1 := (hWU1 hu).2; rw [mem_preimage, mem_singleton_iff] at h1
    have hhd : HasDerivAt negβ (1 - deriv α u) u := (hasDerivAt_id u).sub (hWU1 hu).1.2.hasDerivAt
    rwa [h1, sub_self] at hhd
  let proj1 : (Fin 2 → Circle) → (Fin 1 → Circle) := fun ζ _ ↦ ζ 1
  have hproj1_eq : proj1 '' (γ '' W) =
      (fun t : ℝ ↦ polytorusExpCover 1 (fun _ ↦ -t)) '' (negβ '' W) := by
    ext ξ; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨negβ u, ⟨u, hu, rfl⟩, by ext _; simp [proj1, γ, negβ, polytorusExpCover_apply]⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨γ u, ⟨u, hu, rfl⟩, by ext _; simp [proj1, γ, negβ, polytorusExpCover_apply]⟩
  have hline_lip : LipschitzWith 1 (fun t : ℝ ↦ polytorusExpCover 1 (fun _ ↦ -t)) :=
    LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      rw [NNReal.coe_one, one_mul]
      refine ((lipschitzWith_one_polytorusExpCover 1).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]; intro _
      rw [Real.dist_eq, Real.dist_eq, show -x - -y = -(x - y) by ring, abs_neg]
  have hinj1 : InjOn proj1 (γ '' W) := by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ h12
    have hexp : Circle.exp (α u₁ - u₁) = Circle.exp (α u₂ - u₂) := by
      simpa [proj1, γ, polytorusExpCover_apply] using congrFun h12 0
    have hβeq : α u₁ - u₁ = α u₂ - u₂ := Circle.exp_injOn_Icc (by linarith [Real.pi_pos])
      (hβ_Icc u₁ (hWU1 hu₁).1.1) (hβ_Icc u₂ (hWU1 hu₂).1.1) hexp
    obtain ⟨x₁, hx₁⟩ := hU_graph u₁ (hWU1 hu₁).1.1
    obtain ⟨x₂, hx₂⟩ := hU_graph u₂ (hWU1 hu₂).1.1
    have hx10 : x₁ = α u₁ := by simpa using congrFun hx₁ 0
    have hx11 : ψ x₁ = α u₁ - u₁ := by simpa using congrFun hx₁ 1
    have hx20 : x₂ = α u₂ := by simpa using congrFun hx₂ 0
    have hx21 : ψ x₂ = α u₂ - u₂ := by simpa using congrFun hx₂ 1
    have hαeq : α u₁ = α u₂ := by rw [← hx10, ← hx20]; exact hψ.injective (by rw [hx11, hx21, hβeq])
    have hu : u₁ = u₂ := by linarith
    rw [hu]
  exact complexMeasure_eq_zero_of_proj_hasLinearMeasureZero hμ
    (hW_comp.image hγ_cont) 1 hinj1
    (hproj1_eq ▸ LipschitzWith.hasLinearMeasureZero_image hline_lip hlmz_βW)

private lemma variation_piece_eq_zero_of_strictAnti_graph {ψ : ℝ → ℝ} (hψ : StrictAnti ψ)
    {μ : ComplexMeasure (Fin 2 → Circle)}
    (hμ : IsAnnihilatingMeasure (polydiscBoundaryAlg 2 : Set C(Fin 2 → Circle, ℂ)) μ)
    {K : Set (Fin 2 → Circle)} (hK : IsCompact K) (a b : ℤ) :
    μ.variation (K ∩ polytorusExpCover 2 ''
      {p ∈ squareQ a b | p 1 = ψ (p 0) ∧ ContinuousAt ψ (p 0)}) = 0 := by
  let S : Set (Fin 2 → ℝ) := {p ∈ squareQ a b | p 1 = ψ (p 0) ∧ ContinuousAt ψ (p 0)}
  have hS_sub_Q : S ⊆ squareQ a b := fun _ h ↦ h.1
  refine complexMeasure_variation_eq_zero_of_forall_isCompact_eq_zero μ
    (hK.isClosed.measurableSet.inter (measurableSet_polytorusExpCover_piece hψ a b))
    fun E hEK hE ↦ ?_
  rcases E.eq_empty_or_nonempty with rfl | hE_ne
  · exact μ.empty
  obtain ⟨L, hLS, hL_comp, hL_img⟩ := exists_compact_subset_image_eq (isCompact_squareQ a b)
    hS_sub_Q (continuous_polytorusExpCover 2) (injOn_polytorusExpCover_squareQ a b)
    hE (hEK.trans inter_subset_right)
  have hL_ne : L.Nonempty := by
    obtain ⟨ζ, hζ⟩ := hE_ne; rw [← hL_img] at hζ; obtain ⟨p, hpL, _⟩ := hζ; exact ⟨p, hpL⟩
  have hL_graph : L ⊆ Set.range fun x : ℝ ↦ ![x, ψ x] := fun p hp ↦ ⟨p 0, by
    ext i; fin_cases i <;> [rfl; exact (hLS hp).2.1.symm]⟩
  obtain ⟨U, α, hU_comp, hU_ne, hα_mono, hα_lip, hnegβ_mono, hnegβ_lip, hα_smono, hU_prop,
      hLU_img⟩ := exists_graph_param hψ hL_comp hL_ne (hLS.trans hS_sub_Q) hL_graph
  let γ : ℝ → Fin 2 → Circle := fun u ↦ polytorusExpCover 2 ![α u, α u - u]
  have hγ_lip : LipschitzWith 1 γ := lipschitzWith_one_gamma hα_lip hnegβ_lip
  have hγ_cont : Continuous γ := hγ_lip.continuous
  have hγ_inj : InjOn γ U := fun u₁ hu₁ u₂ hu₂ h12 ↦ by
    have hvec := injOn_polytorusExpCover_squareQ a b ((hLS.trans hS_sub_Q) (hU_prop u₁ hu₁).2.2)
      ((hLS.trans hS_sub_Q) (hU_prop u₂ hu₂).2.2) h12
    have h0 : α u₁ = α u₂ := by simpa using congrFun hvec 0
    have h1 : α u₁ - u₁ = α u₂ - u₂ := by simpa using congrFun hvec 1
    linarith
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU_comp
  let γU : U → Fin 2 → Circle := fun u ↦ γ u.1
  have hγU_emb : MeasurableEmbedding γU :=
    ((hγ_cont.comp continuous_subtype_val).isClosedEmbedding
      (fun u₁ u₂ h ↦ Subtype.ext (hγ_inj u₁.2 u₂.2 h))).measurableEmbedding
  have hγ_sub_meas : ∀ A : Set ℝ, A ⊆ U → MeasurableSet A → MeasurableSet (γ '' A) :=
    fun A hAU hAm ↦ by
      have himg : γ '' A = γU '' (Subtype.val ⁻¹' A) := by
        ext ζ; exact ⟨fun ⟨u, huA, h⟩ ↦ ⟨⟨u, hAU huA⟩, huA, h⟩,
          fun ⟨⟨u, _⟩, huA, h⟩ ↦ ⟨u, huA, h⟩⟩
      rw [himg]; exact hγU_emb.measurableSet_image.mpr (hAm.preimage measurable_subtype_coe)
  let Und : Set ℝ := {u ∈ U | ¬ DifferentiableAt ℝ α u}
  let U0 : Set ℝ := (U ∩ {u | DifferentiableAt ℝ α u}) ∩ deriv α ⁻¹' {0}
  let U1 : Set ℝ := (U ∩ {u | DifferentiableAt ℝ α u}) ∩ deriv α ⁻¹' {1}
  let UN : ℕ → Set ℝ := fun N ↦
    (U ∩ {u | DifferentiableAt ℝ α u}) ∩ deriv α ⁻¹' Icc (N : ℝ)⁻¹ (1 - (N : ℝ)⁻¹)
  have hU_part : U ⊆ Und ∪ U0 ∪ U1 ∪ ⋃ N : ℕ, UN (N + 3) := fun u hu ↦ by
    by_cases hd : DifferentiableAt ℝ α u
    · obtain ⟨h0, h1⟩ := deriv_mem_Icc_zero_one_of_monotone_lipschitz hα_mono hα_lip hd
      rcases eq_or_lt_of_le h0 with hz | hpos
      · exact Or.inl (Or.inl (Or.inr ⟨⟨hu, hd⟩, hz.symm⟩))
      · rcases eq_or_lt_of_le h1 with ho | hlt1
        · exact Or.inl (Or.inr ⟨⟨hu, hd⟩, ho⟩)
        · obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hpos
          obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt1)
          let M : ℕ := max N₁ N₂
          refine Or.inr (mem_iUnion.mpr ⟨M, ⟨hu, hd⟩, ?_, ?_⟩)
          · have hM1 : (((M + 3 : ℕ) : ℝ))⁻¹ ≤ ((N₁ : ℝ) + 1)⁻¹ := by
              rw [← one_div, ← one_div]; gcongr
              exact_mod_cast Nat.succ_le_succ ((le_max_left N₁ N₂).trans (Nat.le_add_right _ _))
            rw [one_div] at hN₁; exact hM1.trans hN₁.le
          · have hM2 : (((M + 3 : ℕ) : ℝ))⁻¹ ≤ ((N₂ : ℝ) + 1)⁻¹ := by
              rw [← one_div, ← one_div]; gcongr
              exact_mod_cast Nat.succ_le_succ ((le_max_right N₁ N₂).trans (Nat.le_add_right _ _))
            rw [one_div] at hN₂; linarith
    · exact Or.inl (Or.inl (Or.inl ⟨hu, hd⟩))
  have hUnd_var : μ.variation (γ '' Und) = 0 := by
    have hvol : volume Und = 0 :=
      measure_mono_null (fun _ hu ↦ hu.2) (ae_iff.mp hα_mono.ae_differentiableAt)
    have hlmz_Und : HasLinearMeasureZero Und :=
      hasLinearMeasureZero_iff_hausdorffMeasure_one_eq_zero.mpr
        (by rw [MeasureTheory.hausdorffMeasure_real]; exact hvol)
    exact isAnnihilatorNullSet_of_hasLinearMeasureZero_set
      (LipschitzWith.hasLinearMeasureZero_image hγ_lip hlmz_Und) μ hμ
  have hU0_var : μ.variation (γ '' U0) = 0 := variation_U0_eq_zero hμ hU_comp hα_mono hα_smono
    (fun u hu ↦ (hU_prop u hu).1) hγ_inj hγ_cont hγ_sub_meas
  have hU1_var : μ.variation (γ '' U1) = 0 := variation_U1_eq_zero hψ hμ hU_comp hnegβ_mono
    (fun u hu ↦ (hU_prop u hu).2.1) (fun u hu ↦ hL_graph (hU_prop u hu).2.2)
    hγ_inj hγ_cont hγ_sub_meas
  have hUN_var : ∀ N : ℕ, μ.variation (γ '' UN (N + 3)) = 0 := fun N ↦ by
    have hUN_meas : MeasurableSet (UN (N + 3)) :=
      (hU_comp.isClosed.measurableSet.inter (measurableSet_of_differentiableAt ℝ α)).inter
        ((measurable_deriv α) measurableSet_Icc)
    refine complexMeasure_variation_eq_zero_of_forall_isCompact_eq_zero μ
      (hγ_sub_meas (UN (N + 3)) (inter_subset_left.trans inter_subset_left) hUN_meas)
      fun F hFγ hF ↦ ?_
    obtain ⟨W, hWUN, hW_comp, hW_img⟩ := exists_compact_subset_image_eq hU_comp
      (inter_subset_left.trans inter_subset_left) hγ_cont hγ_inj hF hFγ
    rcases W.eq_empty_or_nonempty with rfl | hW_ne
    · rw [← hW_img, image_empty, μ.empty]
    rw [← hW_img]
    exact complexMeasure_eq_zero_case_interior hμ hW_comp hW_ne
      (fun u hu ↦ ⟨(hU_prop u (hWUN hu).1.1).1, (hU_prop u (hWUN hu).1.1).2.1⟩)
      (N + 3) (Nat.le_add_left 3 N)
      (fun u hu ↦ ⟨(hWUN hu).1.2, (hWUN hu).2.1, (hWUN hu).2.2⟩) hγ_cont
  have hE_sub : E ⊆ (γ '' Und) ∪ (γ '' U0) ∪ (γ '' U1) ∪ ⋃ N : ℕ, γ '' UN (N + 3) := by
    rw [hL_img.symm.trans hLU_img, ← image_iUnion, ← image_union, ← image_union, ← image_union]
    exact image_mono hU_part
  have hunion_null : μ.variation ((γ '' Und) ∪ (γ '' U0) ∪ (γ '' U1) ∪
      ⋃ N : ℕ, γ '' UN (N + 3)) = 0 := nonpos_iff_eq_zero.mp (by
    calc μ.variation ((γ '' Und) ∪ (γ '' U0) ∪ (γ '' U1) ∪ ⋃ N : ℕ, γ '' UN (N + 3))
        ≤ μ.variation ((γ '' Und) ∪ (γ '' U0) ∪ (γ '' U1)) +
            μ.variation (⋃ N : ℕ, γ '' UN (N + 3)) := measure_union_le _ _
      _ ≤ (μ.variation (γ '' Und) + μ.variation (γ '' U0) + μ.variation (γ '' U1)) +
            ∑' N : ℕ, μ.variation (γ '' UN (N + 3)) :=
          add_le_add ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
            (measure_iUnion_le _)
      _ = 0 := by simp [hUnd_var, hU0_var, hU1_var, hUN_var])
  have hE_var : μ.variation E = 0 := measure_mono_null hE_sub hunion_null
  rw [VectorMeasure.variation_apply_eq_zero hE.isClosed.measurableSet] at hE_var
  exact hE_var E Subset.rfl hE.isClosed.measurableSet

/-- **Rudin's strictly decreasing graph theorem (annihilator-null form)**: for any strictly
decreasing function $\psi \colon \mathbb{R} \to \mathbb{R}$ (not assumed continuous), every compact
subset $K \subseteq \mathbb{T}^2$ of the exponential two-torus image $\Phi(\Gamma_\psi)$ of its
graph satisfies $|\mu|(K) = 0$ for every annihilating measure $\mu \in A(\mathbb{T}^2)^\perp$. -/
theorem isAnnihilatorNullSet_polydiscBoundaryAlg_of_strictAnti_graph
    {ψ : ℝ → ℝ} (hψ : StrictAnti ψ) {K : Set (Fin 2 → Circle)} (hK : IsCompact K)
    (hKsub : K ⊆ polytorusExpCover 2 '' Set.range (fun x : ℝ ↦ ![x, ψ x])) :
    IsAnnihilatorNullSet (polydiscBoundaryAlg 2 : Set C(Fin 2 → Circle, ℂ)) K := by
  intro μ hμ
  let D : Set ℝ := {x : ℝ | ¬ ContinuousAt ψ x}
  let E_disc : Set (Fin 2 → Circle) :=
    polytorusExpCover 2 '' ((fun x : ℝ ↦ ![x, ψ x]) '' D)
  let piece : ℤ × ℤ → Set (Fin 2 → Circle) := fun q ↦
    K ∩ polytorusExpCover 2 '' {p ∈ squareQ q.1 q.2 | p 1 = ψ (p 0) ∧ ContinuousAt ψ (p 0)}
  have hE_disc_null : μ.variation E_disc = 0 :=
    isAnnihilatorNullSet_polydiscBoundaryAlg_of_countable
      ((hψ.antitone.countable_not_continuousAt.image _).image _) μ hμ
  have hK_cover : K ⊆ E_disc ∪ ⋃ q : ℤ × ℤ, piece q := fun ζ hζ ↦ by
    obtain ⟨p, ⟨x, rfl⟩, rfl⟩ := hKsub hζ
    by_cases hxD : x ∈ D
    · exact Or.inl ⟨![x, ψ x], ⟨x, hxD, rfl⟩, rfl⟩
    · obtain ⟨q, hq⟩ := mem_iUnion.mp (iUnion_squareQ ▸ mem_univ ![x, ψ x])
      exact Or.inr (mem_iUnion.mpr ⟨q, hζ, ![x, ψ x], ⟨hq, rfl, not_not.mp hxD⟩, rfl⟩)
  have hpiece_null : ∀ q : ℤ × ℤ, μ.variation (piece q) = 0 := fun q ↦
    variation_piece_eq_zero_of_strictAnti_graph hψ hμ hK q.1 q.2
  refine measure_mono_null hK_cover (nonpos_iff_eq_zero.mp ?_)
  calc μ.variation (E_disc ∪ ⋃ q : ℤ × ℤ, piece q)
      ≤ μ.variation E_disc + μ.variation (⋃ q : ℤ × ℤ, piece q) := measure_union_le _ _
    _ ≤ μ.variation E_disc + ∑' q : ℤ × ℤ, μ.variation (piece q) :=
        add_le_add le_rfl (measure_iUnion_le piece)
    _ = 0 := by simp [hE_disc_null, hpiece_null]

end StrictlyDecreasingGraph

section StrictlyDecreasingGraph

/-- **Rudin's strictly decreasing graph interpolation theorem**: for any strictly decreasing
function $\psi \colon \mathbb{R} \to \mathbb{R}$ (not assumed continuous), every compact subset
$K \subseteq \mathbb{T}^2$ of the exponential two-torus image $\Phi(\Gamma_\psi)$ of its graph
is an interpolation set for the bidisc boundary algebra $A(\mathbb{T}^2)$. -/
theorem isInterpolationSet_polydiscBoundaryAlg_of_strictAnti_graph
    {ψ : ℝ → ℝ} (hψ : StrictAnti ψ) {K : Set (Fin 2 → Circle)} (hK : IsCompact K)
    (hKsub : K ⊆ polytorusExpCover 2 '' Set.range (fun x : ℝ ↦ ![x, ψ x])) :
    IsInterpolationSet (polydiscBoundaryAlg 2 : Set C(Fin 2 → Circle, ℂ)) K :=
  (isInterpolationSet_polydiscBoundaryAlg_iff_isAnnihilatorNullSet hK).mpr
    (isAnnihilatorNullSet_polydiscBoundaryAlg_of_strictAnti_graph hψ hK hKsub)

end StrictlyDecreasingGraph

/-! ### Positive-Slope Sharpness Witness: The Diagonal Circle on $\mathbb{T}^2$ -/

section PositiveSlopeSharpness

/-- The compact diagonal circle $K_+ = \{(\zeta, \zeta) : \zeta \in \mathbb{T}\} \subseteq
\mathbb{T}^2$. -/
@[expose] def polytorusDiagTwo : Set (Fin 2 → Circle) :=
  Set.range fun ζ : Circle ↦ ![ζ, ζ]

lemma polytorusDiagTwo_def :
    polytorusDiagTwo = Set.range fun ζ : Circle ↦ ![ζ, ζ] := rfl

@[simp, grind =] lemma mem_polytorusDiagTwo_iff {ζ : Fin 2 → Circle} :
    ζ ∈ polytorusDiagTwo ↔ ζ 0 = ζ 1 :=
  ⟨fun ⟨_, h⟩ ↦ h ▸ rfl, fun h ↦ ⟨ζ 0, by ext i; fin_cases i <;> simp [h]⟩⟩

/-- The diagonal circle $K_+ = \{(\zeta, \zeta) : \zeta \in \mathbb{T}\}$ coincides with the
exponential two-torus image of the positive-slope diagonal graph $\{(x, x) : x \in \mathbb{R}\}$. -/
theorem polytorusDiagTwo_eq_image_graph :
    polytorusDiagTwo = polytorusExpCover 2 '' Set.range (fun x : ℝ ↦ ![x, x]) := by
  ext ζ; simp only [mem_polytorusDiagTwo_iff, Set.mem_image, Set.mem_range]
  refine ⟨fun h ↦ ⟨![Complex.arg (ζ 0 : ℂ), Complex.arg (ζ 0 : ℂ)],
      ⟨Complex.arg (ζ 0 : ℂ), rfl⟩, ?_⟩, ?_⟩
  · ext i; fin_cases i <;> simp [polytorusExpCover_apply, h]
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; simp [polytorusExpCover_apply]

/-- The diagonal circle $K_+ \subseteq \mathbb{T}^2$ is compact. -/
theorem isCompact_polytorusDiagTwo : IsCompact polytorusDiagTwo := by
  rw [polytorusDiagTwo_def]
  exact isCompact_range (continuous_pi fun i ↦ by fin_cases i <;> exact continuous_id)

/-- Positive-slope sharpness witness: the compact diagonal circle
$K_+ = \{(\zeta, \zeta) : \zeta \in \mathbb{T}\}$ is not an interpolation set for
$A(\mathbb{T}^2)$. -/
theorem not_isInterpolationSet_polydiscBoundaryAlg_polytorusDiagTwo :
    ¬ IsInterpolationSet (polydiscBoundaryAlg 2 : Set C(Fin 2 → Circle, ℂ)) polytorusDiagTwo := by
  intro hint
  let φ : C(polytorusDiagTwo, ℂ) :=
    ⟨fun ζ ↦ star ((ζ.1 0 : Circle) : ℂ), continuous_star.comp
      (continuous_subtype_val.comp ((continuous_apply 0).comp continuous_subtype_val))⟩
  obtain ⟨_, ⟨f, rfl⟩, hgres⟩ := hint φ
  let T : (Fin 1 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
    ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.proj 0
  let f₁ : DomainAlg (ball (0 : Fin 1 → ℂ) 1) := pullbackDomainAlg T
    (fun _ ↦ piProjCLM_mem_ball 0)
    (fun _ ↦ piProjCLM_mem_closure_ball 0) f
  let w₀ := DomainAlg.coord (isBounded_ball (x := (0 : Fin 1 → ℂ)) (r := 1)) 0
  have hbdry : polydiscToBoundary 1 (w₀ * f₁) = polydiscToBoundary 1 1 := by
    ext ξ
    have hres := DFunLike.congr_fun hgres ⟨![ξ 0, ξ 0], mem_polytorusDiagTwo_iff.mpr rfl⟩
    change polydiscToBoundary 2 f ![ξ 0, ξ 0] = star ((ξ 0 : Circle) : ℂ) at hres
    rw [polydiscToBoundary_apply] at hres
    have hcoe_eq : T (polytorusCoe 1 ξ) = polytorusCoe 2 ![ξ 0, ξ 0] := by
      ext i; fin_cases i <;> simp [T, polytorusCoe_apply]
    have hf₁_eq : f₁.1 ⟨polytorusCoe 1 ξ, polytorusCoe_mem_closedPolydisc 1 ξ⟩ =
        f.1 ⟨polytorusCoe 2 ![ξ 0, ξ 0], polytorusCoe_mem_closedPolydisc 2 ![ξ 0, ξ 0]⟩ := by
      simpa only [f₁, pullbackDomainAlg_apply] using
        congrArg f.1 (Subtype.ext hcoe_eq)
    rw [map_mul, map_one, ContinuousMap.mul_apply, ContinuousMap.one_apply,
      polydiscToBoundary_apply, polydiscToBoundary_apply, DomainAlg.coord_apply, hf₁_eq, hres]
    change polytorusCoe 1 ξ 0 * star (ξ 0 : ℂ) = 1
    rw [polytorusCoe_apply, Complex.star_def, Complex.mul_conj', Circle.norm_coe]; norm_num
  let z₀ : closure (ball (0 : Fin 1 → ℂ) 1) := ⟨0, subset_closure (mem_ball_self zero_lt_one)⟩
  have heval := congrArg (fun h : DomainAlg (ball (0 : Fin 1 → ℂ) 1) ↦ h.1 z₀)
    (polydiscToBoundary_injective 1 hbdry)
  change w₀.1 z₀ * f₁.1 z₀ = 1 at heval; rw [DomainAlg.coord_apply] at heval; simp [z₀] at heval

end PositiveSlopeSharpness

/-- Positive-slope sharpness witness: the compact diagonal circle
$K_+ = \{(\zeta, \zeta) : \zeta \in \mathbb{T}\}$ is not an annihilator-null set for
$A(\mathbb{T}^2)$. -/
theorem not_isAnnihilatorNullSet_polydiscBoundaryAlg_polytorusDiagTwo :
    ¬ IsAnnihilatorNullSet (polydiscBoundaryAlg 2 : Set C(Fin 2 → Circle, ℂ))
      polytorusDiagTwo :=
  fun hnull ↦ not_isInterpolationSet_polydiscBoundaryAlg_polytorusDiagTwo
    ((isInterpolationSet_polydiscBoundaryAlg_iff_isAnnihilatorNullSet
      isCompact_polytorusDiagTwo).mpr hnull)

end PaperLib.PolydiscBoundary
