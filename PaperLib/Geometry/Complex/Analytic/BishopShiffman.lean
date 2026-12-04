module

public import PaperLib.Geometry.Complex.Analytic.AnalyticSet
public import PaperLib.Meta.Megatheorem

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# Bishop's and Shiffman's Complex-Analytic Extension Theorems and Corollaries

Formalizes Bishop's complex-analytic continuation theorem across complex-analytic obstacles of
vanishing `2k`-Hausdorff measure, Shiffman's metric removability theorem across arbitrary
relatively closed obstacles of vanishing `(2k - 1)`-Hausdorff measure (`k ≥ 1`), chart Hausdorff
nullity bounds for complex submanifolds and countable sets under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), `@[megatheorem_corollary]` consequences (global continuation,
submanifold removability, `C¹` dimension-drop removability, countable-set removability,
Remmert–Stein continuation, preconnected dichotomy continuation, and coordinate-equivalence
invariance), and `k = 0` base-case and hypothesis-sharpness theorems under standard Lean axioms.

## Main results

All declarations below are in `namespace PaperLib.Geometry.Complex.Analytic`:

* Canonical `megatheorem`s:
  `bishop_isPureDimComplexAnalyticSetIn_closure_inter`,
  `shiffman_isPureDimComplexAnalyticSetIn_closure_inter`.
* Chart Hausdorff nullity helpers (under standard Lean axioms):
  `IsChartHausdorffNull.of_countable`,
  `IsMAnalyticSubmanifold.isChartHausdorffNull_of_lt`.
* `@[megatheorem_corollary]` continuation theorems:
  `IsPureDimComplexAnalyticSetIn.bishop_closure_inter_of_isMComplexAnalyticSet`,
  `IsPureDimComplexAnalyticSetIn.bishop_closure_inter_of_isMAnalyticSubmanifold`,
  `IsPureDimComplexAnalyticSetIn.bishop_closure_inter_of_isClosed_isMAnalyticSubmanifold`,
  `IsPureDimComplexAnalyticSetIn.shiffman_closure_inter_of_isMAnalyticSubmanifold`,
  `IsPureDimComplexAnalyticSetIn.shiffman_closure_inter_of_finrank_lt`,
  `IsPureDimComplexAnalyticSetIn.shiffman_closure_inter_of_countable`,
  `IsPureDimComplexAnalyticSetIn.bishop_closure_inter_of_preconnected`,
  `IsPureDimComplexAnalyticSetIn.bishop_closure_univ`,
  `IsPureDimComplexAnalyticSetIn.remmertStein_closure_univ`,
  `IsPureDimComplexAnalyticSetIn.shiffman_closure_univ`,
  `IsPureDimComplexAnalyticSetIn.bishop_closure_inter_of_continuousLinearEquiv`,
  `IsPureDimComplexAnalyticSetIn.shiffman_closure_inter_of_continuousLinearEquiv`.
* Base-case and sharpness theorems (under standard Lean axioms):
  `IsPureDimComplexAnalyticSetIn.bishop_closure_inter_zero`,
  `not_isPureDimComplexAnalyticSetIn_puncturedSequence_zero`,
  `not_isPureDimComplexAnalyticSetIn_upperHalfPlane`.

## References

* E. Bishop (1964), *Conditions for the analyticity of certain sets*, *Michigan Math. J.* **11**,
  no. 4, 289–304, Lemma 9 (DOI: `10.1307/mmj/1028999180`).
* B. Shiffman (1968), *On the removal of singularities of analytic sets*, *Michigan Math. J.*
  **15**, no. 1, 111–120 (DOI: `10.1307/mmj/1028999912`).
* R. Remmert and K. Stein (1953), *Über die wesentlichen Singularitäten analytischer Mengen*,
  *Math. Ann.* **126**, 263–306 (DOI: `10.1007/BF01343164`).
* E. M. Chirka (1989), *Complex Analytic Sets*, Mathematics and Its Applications (Soviet Series)
  **46**, Kluwer Academic Publishers, Dordrecht (ISBN `978-0-7923-0234-6`,
  DOI: `10.1007/978-94-009-2366-9`).
-/

public section

open Filter Function IsManifold MeasureTheory Measure Metric Set Topology TauCeti
open scoped ContDiff ENNReal Manifold NNReal

namespace PaperLib.Geometry.Complex.Analytic

/-! ### Canonical `megatheorem`s: Bishop and Shiffman -/

/-- **Bishop's complex-analytic extension theorem** (E. Bishop, *Conditions for the analyticity of
certain sets*, *Michigan Math. J.* **11** (1964), no. 4, 289–304, Lemma 9,
DOI: `10.1307/mmj/1028999180`; see also E. M. Chirka, *Complex Analytic Sets*, Kluwer Academic
Publishers, 1989, DOI: `10.1007/978-94-009-2366-9`): on a Hausdorff complex `C^ω` manifold `M`
modeled on `E` with `e : E ≃L[ℂ] Fin n → ℂ`, if `U ⊆ M` is open, `B ⊆ U` is a complex-analytic
subset of `U`, `A ⊆ U \ B` is a pure `k`-dimensional complex-analytic subset of `U \ B`, and
`closure A ∩ B ∩ U` is chart `2k`-Hausdorff null in `M`, then `closure A ∩ U` is a pure
`k`-dimensional complex-analytic subset of `U`. -/
megatheorem bishop_isPureDimComplexAnalyticSetIn_closure_inter
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} (e : E ≃L[ℂ] Fin n → ℂ)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]
    {k : ℕ} {U B A : Set M} (hU : IsOpen U) (hB : IsMComplexAnalyticSetIn E B U)
    (hA : IsPureDimComplexAnalyticSetIn e k A (U \ B))
    (hnull : IsChartHausdorffNull E (2 * (k : ℝ)) (closure A ∩ B ∩ U)) :
    IsPureDimComplexAnalyticSetIn e k (closure A ∩ U) U

/-- **Shiffman's metric removability theorem** (B. Shiffman, *On the removal of singularities of
analytic sets*, *Michigan Math. J.* **15** (1968), no. 1, 111–120, DOI: `10.1307/mmj/1028999912`;
see also E. M. Chirka, *Complex Analytic Sets*, Kluwer Academic Publishers, 1989,
DOI: `10.1007/978-94-009-2366-9`): on a Hausdorff complex `C^ω` manifold `M` modeled on `E` with
`e : E ≃L[ℂ] Fin n → ℂ`, if `U ⊆ M` is open, `S ⊆ M` satisfies that `U \ S` is open, `k ≥ 1`,
`A ⊆ U \ S` is a pure `k`-dimensional complex-analytic subset of `U \ S`, and `S ∩ U` is chart
`(2k - 1)`-Hausdorff null in `M`, then `closure A ∩ U` is a pure `k`-dimensional complex-analytic
subset of `U`. -/
megatheorem shiffman_isPureDimComplexAnalyticSetIn_closure_inter
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} (e : E ≃L[ℂ] Fin n → ℂ)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]
    {k : ℕ} {U S A : Set M} (hU : IsOpen U) (hUS : IsOpen (U \ S)) (hk : 1 ≤ k)
    (hA : IsPureDimComplexAnalyticSetIn e k A (U \ S))
    (hnull : IsChartHausdorffNull E (2 * (k : ℝ) - 1) (S ∩ U)) :
    IsPureDimComplexAnalyticSetIn e k (closure A ∩ U) U

/-! ### Chart Hausdorff nullity helpers (under standard Lean axioms) -/

section HausdorffHelpers

/-- Any countable subset of a normed charted space `M` is chart `r`-Hausdorff null for every
strictly positive exponent `r > 0`. -/
theorem IsChartHausdorffNull.of_countable {E : Type*} [NormedAddCommGroup E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {r : ℝ} (hr : 0 < r) {s : Set M}
    (hs : s.Countable) : IsChartHausdorffNull E r s := by
  borelize E
  rw [isChartHausdorffNull_def]
  intro x
  have := Measure.nullSingletonClass_hausdorff E hr
  exact ((hs.mono inter_subset_left).image (chartAt E x)).measure_zero _

/-- On a second-countable complex `C^ω` manifold `M` modeled on `E` with `e : E ≃L[ℂ] Fin n → ℂ`,
every `d`-dimensional complex-analytic submanifold `B ⊆ M` is chart `r`-Hausdorff null for every
`r > 2d`. -/
theorem IsMAnalyticSubmanifold.isChartHausdorffNull_of_lt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n d : ℕ} {e : E ≃L[ℂ] Fin n → ℂ}
    {M : Type*} [TopologicalSpace M] [SecondCountableTopology M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ω M] {B : Set M} (hB : IsMAnalyticSubmanifold 𝓘(ℂ, E) e d B)
    {r : ℝ} (hr : 2 * (d : ℝ) < r) : IsChartHausdorffNull E r B := by
  borelize E
  have : FiniteDimensional ℂ E := e.symm.toLinearEquiv.finiteDimensional
  have : IsManifold 𝓘(ℝ, E) 1 M :=
    IsManifold.restrictScalars_of_ne_zero 1 (m := ω) (by simp) ‹IsManifold 𝓘(ℂ, E) ω M›
  refine isChartHausdorffNull_of_forall_exists_nhds fun p hpB ↦ ?_
  set C := (chartAt E p).extendTrans 𝓘(ℂ, E) e.toHomeomorph
  have hpC : p ∈ C.source := by simp [C]
  have hC_coe : ⇑C = e ∘ extChartAt 𝓘(ℂ, E) p := by ext y; simp [C, extChartAt]
  have hB_coord : IsAnalyticSubmanifold d (C '' (B ∩ C.source)) := by
    simpa [hC_coe, C, extChartAt] using hB.image_extChartAt hpB
  obtain ⟨χ, hpχ, hχ⟩ := hB_coord.exists_isAnalyticChart (C p) ⟨p, ⟨hpB, hpC⟩, rfl⟩
  let W₀ := C.target ∩ χ.source
  have hpW₀ : C p ∈ W₀ := ⟨C.map_source hpC, hpχ⟩
  have hW₀o : IsOpen W₀ := C.open_target.inter χ.open_source
  let u₀ : Fin d → ℂ := firstCoords ℂ n d (χ (C p))
  let Ψ : (Fin d → ℂ) → Fin n → ℂ := fun u ↦ χ.symm (firstCoords ℂ d n u)
  have hΨu₀ : Ψ u₀ = C p := hχ.symm_firstCoords_firstCoords_apply hpχ ⟨p, ⟨hpB, hpC⟩, rfl⟩
  have hUparam_nhds : (firstCoords ℂ d n ⁻¹' χ.target) ∩ (Ψ ⁻¹' W₀) ∈ 𝓝 u₀ := by
    have h1 : firstCoords ℂ d n ⁻¹' χ.target ∈ 𝓝 u₀ :=
      (firstCoords ℂ d n).continuous.continuousAt.preimage_mem_nhds (χ.open_target.mem_nhds <| by
        rw [hχ.firstCoords_firstCoords_apply hpχ ⟨p, ⟨hpB, hpC⟩, rfl⟩]; exact χ.map_source hpχ)
    have hΨan : AnalyticAt ℂ Ψ u₀ := hχ.analyticAt_symm_firstCoords hpχ ⟨p, ⟨hpB, hpC⟩, rfl⟩
    exact inter_mem h1 (hΨan.continuousAt.preimage_mem_nhds (hW₀o.mem_nhds (hΨu₀ ▸ hpW₀)))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hUparam_nhds
  let D := ball u₀ ρ
  let π_d : (Fin n → ℂ) → Fin d → ℂ := fun y ↦ firstCoords ℂ n d (χ y)
  let V_coord := W₀ ∩ π_d ⁻¹' D
  let Op := C.source ∩ C ⁻¹' V_coord
  have hV_coord : IsOpen V_coord :=
    (ContinuousOn.comp (firstCoords ℂ n d).continuous.continuousOn
      (χ.continuousOn.mono inter_subset_right) (mapsTo_univ _ _)).isOpen_inter_preimage
      hW₀o isOpen_ball
  have hOp : IsOpen Op := C.continuousOn.isOpen_inter_preimage C.open_source hV_coord
  have hpOp : p ∈ Op := ⟨hpC, hpW₀, mem_ball_self hρ⟩
  let α : (Fin d → ℂ) → M := fun u ↦ C.symm (Ψ u)
  have hΨ_an : AnalyticOnNhd ℂ Ψ D := fun u hu ↦
    (hχ.analyticOnNhd_symm _ (hball hu).1).comp ((firstCoords ℂ d n).analyticAt u)
  have hα_smooth : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) 1 α D := by
    have hE_an : AnalyticOnNhd ℝ (fun u ↦ e.symm (Ψ u)) D := fun u hu ↦
      ((e.symm.analyticAt (Ψ u)).comp (hΨ_an u hu)).restrictScalars (𝕜 := ℝ)
    have hE_mdiff : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) 1 (fun u ↦ e.symm (Ψ u)) D :=
      ((hE_an.contDiffOn isOpen_ball.uniqueDiffOn).of_le le_top).contMDiffOn
    refine ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) p).comp hE_mdiff fun u hu ↦ ?_).congr
      fun u _ ↦ by simp [α, C, extChartAt]
    simpa [C, extChartAt] using (hball hu).2.1
  have hB_sub : B ∩ Op ⊆ α '' D := fun q ⟨hqB, hqC, hqW₀, hqD⟩ ↦
    ⟨π_d (C q), hqD, by
      dsimp only [α, Ψ, π_d]
      rw [hχ.symm_firstCoords_firstCoords_apply hqW₀.2 ⟨q, ⟨hqB, hqC⟩, rfl⟩, C.left_inv hqC]⟩
  have hfin : (Module.finrank ℝ (Fin d → ℂ) : ℝ) < r := by
    have hdim : Module.finrank ℝ (Fin d → ℂ) = 2 * d := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
        Complex.equivRealProdLm.finrank_eq, Module.finrank_prod, Module.finrank_self]
      ring
    rw [hdim]
    exact_mod_cast hr
  exact ⟨Op, hOp.mem_nhds hpOp,
    (ContMDiffOn.isChartHausdorffNull_image_of_finrank_lt hα_smooth hfin).mono hB_sub⟩

end HausdorffHelpers

/-! ### Corollaries of Bishop and Shiffman (`@[megatheorem_corollary]`) -/

section MegatheoremCorollaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} (e : E ≃L[ℂ] Fin n → ℂ)
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]

/-- **Bishop extension across a global complex-analytic set.** If `B ⊆ M` is globally
complex-analytic, `A ⊆ U \ B` is pure `k`-dimensional complex-analytic in `U \ B`, and
`closure A ∩ B ∩ U` is chart `2k`-Hausdorff null, then `closure A ∩ U` is pure `k`-dimensional
complex-analytic in `U`. -/
@[megatheorem_corollary]
theorem IsPureDimComplexAnalyticSetIn.bishop_closure_inter_of_isMComplexAnalyticSet
    {k : ℕ} {U B A : Set M} (hU : IsOpen U) (hB : IsMComplexAnalyticSet E B)
    (hA : IsPureDimComplexAnalyticSetIn e k A (U \ B))
    (hnull : IsChartHausdorffNull E (2 * (k : ℝ)) (closure A ∩ B ∩ U)) :
    IsPureDimComplexAnalyticSetIn e k (closure A ∩ U) U := by
  have hBU : IsMComplexAnalyticSetIn E (B ∩ U) U := by
    simpa only [univ_inter] using (isMComplexAnalyticSetIn_univ_iff.2 hB).inter_open hU
  have heqU : U \ (B ∩ U) = U \ B := by ext x; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
  have hA' : IsPureDimComplexAnalyticSetIn e k A (U \ (B ∩ U)) := heqU ▸ hA
  have hnull' : IsChartHausdorffNull E (2 * (k : ℝ)) (closure A ∩ (B ∩ U) ∩ U) := by
    have heq : closure A ∩ (B ∩ U) ∩ U = closure A ∩ B ∩ U := by
      ext x; simp only [mem_inter_iff]; tauto
    rwa [heq]
  exact bishop_isPureDimComplexAnalyticSetIn_closure_inter e hU hBU hA' hnull'

/-- **Bishop extension across a complex-analytic submanifold closed in `U`.** -/
@[megatheorem_corollary]
theorem IsPureDimComplexAnalyticSetIn.bishop_closure_inter_of_isMAnalyticSubmanifold
    {k d : ℕ} {U B A : Set M} (hU : IsOpen U) (hB : IsMAnalyticSubmanifold 𝓘(ℂ, E) e d B)
    (hcl : closure B ∩ U = B) (hA : IsPureDimComplexAnalyticSetIn e k A (U \ B))
    (hnull : IsChartHausdorffNull E (2 * (k : ℝ)) (closure A ∩ B ∩ U)) :
    IsPureDimComplexAnalyticSetIn e k (closure A ∩ U) U := by
  have hBU : B ⊆ U := hcl ▸ inter_subset_right
  have hB_in : IsMComplexAnalyticSetIn E B U :=
    (isPureDimComplexAnalyticSetIn_iff.1
      (IsMAnalyticSubmanifold.isPureDimComplexAnalyticSetIn hB hU hBU hcl)).1
  exact bishop_isPureDimComplexAnalyticSetIn_closure_inter e hU hB_in hA hnull

/-- **Bishop extension across a closed complex-analytic submanifold.** -/
@[megatheorem_corollary]
theorem IsPureDimComplexAnalyticSetIn.bishop_closure_inter_of_isClosed_isMAnalyticSubmanifold
    {k d : ℕ} {U B A : Set M} (hU : IsOpen U) (hB : IsMAnalyticSubmanifold 𝓘(ℂ, E) e d B)
    (hcl : IsClosed B) (hA : IsPureDimComplexAnalyticSetIn e k A (U \ B))
    (hnull : IsChartHausdorffNull E (2 * (k : ℝ)) (closure A ∩ B ∩ U)) :
    IsPureDimComplexAnalyticSetIn e k (closure A ∩ U) U := by
  have hB_glob : IsMComplexAnalyticSet E B :=
    isMComplexAnalyticSetIn_univ_iff.1
      (isPureDimComplexAnalyticSetIn_iff.1
        (isPureDimComplexAnalyticSet_def.1
          (IsMAnalyticSubmanifold.isPureDimComplexAnalyticSet hB hcl))).1
  exact hA.bishop_closure_inter_of_isMComplexAnalyticSet e hU hB_glob hnull

/-- **Complex codimension-`≥ 1` removable singularities via Shiffman.** On a second-countable
Hausdorff complex `C^ω` manifold, any complex-analytic submanifold `B` of dimension `d < k`
(real dimension `2d < 2k - 1`) with `U \ B` open is removable for any pure `k`-dimensional
complex-analytic subset `A ⊆ U \ B`. -/
@[megatheorem_corollary]
theorem IsPureDimComplexAnalyticSetIn.shiffman_closure_inter_of_isMAnalyticSubmanifold
    [SecondCountableTopology M] {k d : ℕ} {U B A : Set M} (hU : IsOpen U)
    (hUS : IsOpen (U \ B)) (hd : d < k) (hB : IsMAnalyticSubmanifold 𝓘(ℂ, E) e d B)
    (hA : IsPureDimComplexAnalyticSetIn e k A (U \ B)) :
    IsPureDimComplexAnalyticSetIn e k (closure A ∩ U) U := by
  have hk : 1 ≤ k := Nat.succ_le_of_lt ((Nat.zero_le d).trans_lt hd)
  have hlt : 2 * (d : ℝ) < 2 * (k : ℝ) - 1 := by
    have : 2 * d < 2 * k - 1 := by omega
    have hcast : (2 * (d : ℝ)) < ((2 * k - 1 : ℕ) : ℝ) := by exact_mod_cast this
    rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hcast
  exact shiffman_isPureDimComplexAnalyticSetIn_closure_inter e hU hUS hk hA
    ((IsMAnalyticSubmanifold.isChartHausdorffNull_of_lt hB hlt).mono inter_subset_left)

/-- **Removability of `C¹` submanifold images of real dimension `< 2k - 1` via Shiffman.** -/
@[megatheorem_corollary]
theorem IsPureDimComplexAnalyticSetIn.shiffman_closure_inter_of_finrank_lt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {k : ℕ} {U A : Set M} {V : Set F} {Φ : F → M}
    (hU : IsOpen U) (hUS : IsOpen (U \ Φ '' V)) (hk : 1 ≤ k)
    (hΦ : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 Φ V)
    (hdim : (Module.finrank ℝ F : ℝ) < 2 * (k : ℝ) - 1)
    (hA : IsPureDimComplexAnalyticSetIn e k A (U \ Φ '' V)) :
    IsPureDimComplexAnalyticSetIn e k (closure A ∩ U) U := by
  have : FiniteDimensional ℂ E := e.symm.toLinearEquiv.finiteDimensional
  have : IsManifold 𝓘(ℝ, E) 1 M :=
    IsManifold.restrictScalars_of_ne_zero 1 (m := ω) (by simp) ‹IsManifold 𝓘(ℂ, E) ω M›
  have hnull : IsChartHausdorffNull E (2 * (k : ℝ) - 1) (Φ '' V ∩ U) :=
    (ContMDiffOn.isChartHausdorffNull_image_of_finrank_lt hΦ hdim).mono inter_subset_left
  exact shiffman_isPureDimComplexAnalyticSetIn_closure_inter e hU hUS hk hA hnull

/-- **Countable removable singularities (`k ≥ 1`) via Shiffman.** Any countable relatively closed
subset `S` of `U` (in particular any finite or discrete closed set of points) is removable for
every pure `k`-dimensional complex-analytic subset `A ⊆ U \ S` when `k ≥ 1`. -/
@[megatheorem_corollary]
theorem IsPureDimComplexAnalyticSetIn.shiffman_closure_inter_of_countable
    {k : ℕ} {U S A : Set M} (hU : IsOpen U) (hUS : IsOpen (U \ S)) (hk : 1 ≤ k)
    (hS : S.Countable) (hA : IsPureDimComplexAnalyticSetIn e k A (U \ S)) :
    IsPureDimComplexAnalyticSetIn e k (closure A ∩ U) U := by
  have hpos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hnull : IsChartHausdorffNull E (2 * (k : ℝ) - 1) (S ∩ U) :=
    (IsChartHausdorffNull.of_countable hpos hS).mono inter_subset_left
  exact shiffman_isPureDimComplexAnalyticSetIn_closure_inter e hU hUS hk hA hnull

/-- **Preconnected submanifold dichotomy + Bishop continuation.** On a second-countable
Hausdorff complex `C^ω` manifold, if `S` is a preconnected `k`-dimensional complex-analytic
submanifold not contained in a global complex-analytic set `B`, and `A` is a pure `k`-dimensional
complex-analytic subset of `U \ B` with `closure A ∩ B ∩ U ⊆ S`, then `closure A ∩ U` extends
to a pure `k`-dimensional complex-analytic subset of `U`. -/
@[megatheorem_corollary]
theorem IsPureDimComplexAnalyticSetIn.bishop_closure_inter_of_preconnected
    [SecondCountableTopology M] {k : ℕ} {U S B A : Set M} (hU : IsOpen U)
    (hB : IsMComplexAnalyticSet E B) (hS : IsMAnalyticSubmanifold 𝓘(ℂ, E) e k S)
    (hSconn : IsPreconnected S) (hnsub : ¬ S ⊆ B)
    (hA : IsPureDimComplexAnalyticSetIn e k A (U \ B)) (hsub : closure A ∩ B ∩ U ⊆ S) :
    IsPureDimComplexAnalyticSetIn e k (closure A ∩ U) U := by
  have hdich :=
    (IsMAnalyticSubmanifold.subset_or_closure_sdiff_and_isChartHausdorffNull
      e hS hSconn hB).resolve_left hnsub
  have hsub' : closure A ∩ B ∩ U ⊆ S ∩ B := fun x hx ↦ ⟨hsub hx, hx.1.2⟩
  exact hA.bishop_closure_inter_of_isMComplexAnalyticSet e hU hB (hdich.2.mono hsub')

/-- **Global Bishop continuation** (`U = univ`). -/
@[megatheorem_corollary]
theorem IsPureDimComplexAnalyticSetIn.bishop_closure_univ {k : ℕ} {B A : Set M}
    (hB : IsMComplexAnalyticSet E B) (hA : IsPureDimComplexAnalyticSetIn e k A Bᶜ)
    (hnull : IsChartHausdorffNull E (2 * (k : ℝ)) (closure A ∩ B)) :
    IsPureDimComplexAnalyticSet e k (closure A) := by
  have hA' : IsPureDimComplexAnalyticSetIn e k A (univ \ B) := by
    simpa [compl_eq_univ_sdiff] using hA
  have hnull' : IsChartHausdorffNull E (2 * (k : ℝ)) (closure A ∩ B ∩ univ) := by simpa using hnull
  have hres := hA'.bishop_closure_inter_of_isMComplexAnalyticSet e isOpen_univ hB hnull'
  simpa [isPureDimComplexAnalyticSet_def] using hres

/-- **Global Remmert–Stein continuation** across a global complex-analytic set `B` covered by a
countable family of complex-analytic submanifolds of dimension `< k`. -/
@[megatheorem_corollary]
theorem IsPureDimComplexAnalyticSetIn.remmertStein_closure_univ [SecondCountableTopology M]
    {ι : Type*} [Countable ι] {k : ℕ} {B A : Set M} {S : ι → Set M} {d : ι → ℕ}
    (hB : IsMComplexAnalyticSet E B) (hBS : B ⊆ ⋃ i, S i)
    (hS : ∀ i, IsMAnalyticSubmanifold 𝓘(ℂ, E) e (d i) (S i)) (hd : ∀ i, d i < k)
    (hA : IsPureDimComplexAnalyticSetIn e k A Bᶜ) :
    IsPureDimComplexAnalyticSet e k (closure A) := by
  have hnull_i : ∀ i, IsChartHausdorffNull E (2 * (k : ℝ)) (S i) := fun i ↦
    IsMAnalyticSubmanifold.isChartHausdorffNull_of_lt (hS i)
      (by exact_mod_cast (by have := hd i; omega : 2 * d i < 2 * k))
  have hnull_B : IsChartHausdorffNull E (2 * (k : ℝ)) B :=
    (isChartHausdorffNull_iUnion hnull_i).mono hBS
  exact hA.bishop_closure_univ e hB (hnull_B.mono inter_subset_right)

/-- **Global Shiffman continuation** (`U = univ`). -/
@[megatheorem_corollary]
theorem IsPureDimComplexAnalyticSetIn.shiffman_closure_univ {k : ℕ} {S A : Set M}
    (hS : IsClosed S) (hk : 1 ≤ k) (hA : IsPureDimComplexAnalyticSetIn e k A Sᶜ)
    (hnull : IsChartHausdorffNull E (2 * (k : ℝ) - 1) S) :
    IsPureDimComplexAnalyticSet e k (closure A) := by
  have hA' : IsPureDimComplexAnalyticSetIn e k A (univ \ S) := by
    simpa [compl_eq_univ_sdiff] using hA
  have hUS : IsOpen (univ \ S) := isOpen_univ.sdiff hS
  have hnull' : IsChartHausdorffNull E (2 * (k : ℝ) - 1) (S ∩ univ) := by simpa using hnull
  have hres := shiffman_isPureDimComplexAnalyticSetIn_closure_inter e isOpen_univ hUS hk hA' hnull'
  simpa [isPureDimComplexAnalyticSet_def] using hres

/-- **Coordinate-equivalence invariance of Bishop's theorem.** -/
@[megatheorem_corollary]
theorem IsPureDimComplexAnalyticSetIn.bishop_closure_inter_of_continuousLinearEquiv
    {n' k : ℕ} (e' : E ≃L[ℂ] Fin n' → ℂ) {U B A : Set M}
    (hU : IsOpen U) (hB : IsMComplexAnalyticSetIn E B U)
    (hA : IsPureDimComplexAnalyticSetIn e k A (U \ B))
    (hnull : IsChartHausdorffNull E (2 * (k : ℝ)) (closure A ∩ B ∩ U)) :
    IsPureDimComplexAnalyticSetIn e' k (closure A ∩ U) U :=
  (bishop_isPureDimComplexAnalyticSetIn_closure_inter e hU hB hA hnull).of_continuousLinearEquiv e'

/-- **Coordinate-equivalence invariance of Shiffman's theorem.** -/
@[megatheorem_corollary]
theorem IsPureDimComplexAnalyticSetIn.shiffman_closure_inter_of_continuousLinearEquiv
    {n' k : ℕ} (e' : E ≃L[ℂ] Fin n' → ℂ) {U S A : Set M}
    (hU : IsOpen U) (hUS : IsOpen (U \ S)) (hk : 1 ≤ k)
    (hA : IsPureDimComplexAnalyticSetIn e k A (U \ S))
    (hnull : IsChartHausdorffNull E (2 * (k : ℝ) - 1) (S ∩ U)) :
    IsPureDimComplexAnalyticSetIn e' k (closure A ∩ U) U :=
  (shiffman_isPureDimComplexAnalyticSetIn_closure_inter e hU hUS hk hA hnull)
    |>.of_continuousLinearEquiv e'

end MegatheoremCorollaries

/-! ### Base case (under standard Lean axioms) (`k = 0`) and hypothesis-sharpness counterexamples -/

section StandardLeanAxiomsBaseAndSharpness

/-- **Disjoint-closure complex-analytic extension (under standard Lean axioms).** For every
`k : ℕ`, if `A` is a pure `k`-dimensional complex-analytic subset of `U \ B` and
`closure A ∩ B ∩ U = ∅`, then `closure A ∩ U` is a pure `k`-dimensional complex-analytic subset of
`U` without invoking any megatheorem axiom. -/
private theorem IsPureDimComplexAnalyticSetIn.closure_inter_of_disjoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n k : ℕ} (e : E ≃L[ℂ] Fin n → ℂ)
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {U B A : Set M}
    (hA : IsPureDimComplexAnalyticSetIn e k A (U \ B))
    (hdisj : closure A ∩ B ∩ U = ∅) :
    IsPureDimComplexAnalyticSetIn e k (closure A ∩ U) U := by
  have hA' := isPureDimComplexAnalyticSetIn_iff.1 hA
  have hcl_diff : closure A ∩ (U \ B) = A := hA'.1.closure_inter_eq
  have hclU : closure A ∩ U = A := by
    refine Subset.antisymm (fun x ⟨hxcl, hxU⟩ ↦ ?_) (subset_inter subset_closure
      ((isMComplexAnalyticSetIn_iff.1 hA'.1).1.trans sdiff_subset))
    by_cases hxB : x ∈ B
    · exfalso; have hmem : x ∈ closure A ∩ B ∩ U := ⟨⟨hxcl, hxB⟩, hxU⟩
      rw [hdisj] at hmem; exact hmem
    · exact hcl_diff ▸ ⟨hxcl, hxU, hxB⟩
  have hreg : A ⊆ closure (complexAnalyticRegLocus e k (closure A ∩ U) U) :=
    hA'.2.trans (closure_mono (complexAnalyticRegLocus_subset_closure_inter sdiff_subset hcl_diff))
  refine isPureDimComplexAnalyticSetIn_iff.2 ⟨?_, fun x hx ↦ hreg (hclU ▸ hx)⟩
  rw [hclU, isMComplexAnalyticSetIn_iff_closure_inter_eq_and_forall_mem]
  exact ⟨hclU, fun x hxA ↦ (isMComplexAnalyticSetIn_iff.1 hA'.1).2 x
    ((isMComplexAnalyticSetIn_iff.1 hA'.1).1 hxA)⟩

/-- **Dimension-zero Bishop extension (under standard Lean axioms).** When `k = 0`, chart
`2 * (0 : ℕ)`-Hausdorff nullity forces `closure A ∩ B ∩ U = ∅`, so `closure A ∩ U = A` is a pure
`0`-dimensional complex-analytic subset of `U` without invoking any megatheorem axiom. -/
theorem IsPureDimComplexAnalyticSetIn.bishop_closure_inter_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} (e : E ≃L[ℂ] Fin n → ℂ)
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {U B A : Set M}
    (hA : IsPureDimComplexAnalyticSetIn e 0 A (U \ B))
    (hnull : IsChartHausdorffNull E (2 * ((0 : ℕ) : ℝ)) (closure A ∩ B ∩ U)) :
    IsPureDimComplexAnalyticSetIn e 0 (closure A ∩ U) U := by
  have h0 : IsChartHausdorffNull E 0 (closure A ∩ B ∩ U) := by simpa using hnull
  exact hA.closure_inter_of_disjoint e (isChartHausdorffNull_zero_iff.1 h0)

private lemma not_complexAnalyticAt_zero_of_tendsto_im_zero {S : Set ℂ}
    (hS_im : S ⊆ {z : ℂ | z.im = 0}) {seq : ℕ → ℂ} (hlim : Tendsto seq atTop (𝓝 0))
    (hne : ∀ m, seq m ≠ 0) (hmem : ∀ m, seq m ∈ S) : ¬ ComplexAnalyticAt S 0 := by
  intro hca
  obtain ⟨W, hWo, h0W, m, f, hf, hW⟩ := hca.exists_isOpen
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hWo 0 h0W
  have hzero (i : Fin m) : EqOn (f i) 0 (ball 0 r) := by
    rcases ((hf i 0 (hball (mem_ball_self hr))).eventually_eq_zero_or_eventually_ne_zero) with
      h0 | hne0
    · exact ((hf i).mono hball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball 0 r).isPreconnected (mem_ball_self hr) h0
    · exfalso
      have hlim' : Tendsto seq atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hne⟩
      have hev_ball : ∀ᶠ k in atTop, seq k ∈ ball (0 : ℂ) r :=
        hlim.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))
      obtain ⟨k, hk_ne, hk_ball⟩ := ((hlim'.eventually hne0).and hev_ball).exists
      have hk_eq : f i (seq k) = 0 :=
        (Set.ext_iff.1 hW (seq k) |>.1 ⟨hmem k, hball hk_ball⟩).1 i
      exact hk_ne hk_eq
  have hpt : Complex.ofReal (r / 2) * Complex.I ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hr).le]
    exact half_lt_self hr
  have him0 : Complex.ofReal (r / 2) * Complex.I ∈ {y | ∀ i, f i y = 0} ∩ W :=
    ⟨fun i ↦ hzero i hpt, hball hpt⟩
  rw [← hW] at him0
  have him := hS_im him0.1
  change (Complex.ofReal (r / 2) * Complex.I).im = 0 at him
  simp at him
  linarith

/-- **`k = 0` sharpness of `μH[0] = 0` in Bishop's theorem (under standard Lean axioms).**
Taking `B = {0}` and `A = {1 / (m + 1) | m ∈ ℕ}` in `ℂ`, `B` is globally complex-analytic,
`A` is a pure `0`-dimensional complex-analytic subset of `univ \ B`, and `closure A ∩ B = {0}`
violates chart `0`-Hausdorff nullity, while `closure A ∩ univ` fails to be a pure
`0`-dimensional complex-analytic subset of `univ`. -/
theorem not_isPureDimComplexAnalyticSetIn_puncturedSequence_zero :
    let e₁ := (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
    let B : Set ℂ := {0}
    let A : Set ℂ := Set.range (fun m : ℕ ↦ Complex.ofReal ((m + 1 : ℝ)⁻¹))
    IsMComplexAnalyticSetIn ℂ B univ ∧
    IsPureDimComplexAnalyticSetIn e₁ 0 A (univ \ B) ∧
    ¬ IsChartHausdorffNull ℂ (2 * ((0 : ℕ) : ℝ)) (closure A ∩ B ∩ univ) ∧
    ¬ IsPureDimComplexAnalyticSetIn e₁ 0 (closure A ∩ univ) univ := by
  intro e₁ B A
  have hB : IsMComplexAnalyticSetIn ℂ B univ := by
    rw [isMComplexAnalyticSetIn_model_iff, isComplexAnalyticSetIn_univ_iff]
    simpa [B] using AnalyticOnNhd.isComplexAnalyticSet_setOf_eq_zero analyticOnNhd_id
  have hA_im : A ⊆ {z : ℂ | z.im = 0} := by
    rintro _ ⟨m, rfl⟩; simp
  have hA_sub : IsMAnalyticSubmanifold 𝓘(ℂ, ℂ) e₁ 0 A := by
    have hdisc : IsDiscrete A := by
      rw [isDiscrete_iff_forall_mem_exists_isOpen]
      rintro _ ⟨m, rfl⟩
      let ρ : ℝ := ((m + 1 : ℝ) * (m + 2 : ℝ))⁻¹
      have hρ : 0 < ρ := by positivity
      refine ⟨ball (Complex.ofReal ((m + 1 : ℝ)⁻¹)) ρ, isOpen_ball, ?_⟩
      ext y; constructor
      · rintro ⟨hy_ball, m', rfl⟩
        rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hy_ball
        have hm : m' = m := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : (m' + 1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt hlt
            have hm_pos : (0 : ℝ) < m := by
              have : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le m') hlt
              exact_mod_cast this
            have hdiff : ((m + 1 : ℝ)⁻¹ : ℝ) < (m' + 1 : ℝ)⁻¹ :=
              inv_strictAnti₀ (by positivity) (by linarith)
            have hbound : ρ ≤ |(m' + 1 : ℝ)⁻¹ - (m + 1 : ℝ)⁻¹| := by
              rw [abs_of_pos (sub_pos.2 hdiff)]
              have h1 : (m : ℝ)⁻¹ ≤ (m' + 1 : ℝ)⁻¹ := inv_anti₀ (by positivity) hle
              have h2 : ρ ≤ (m : ℝ)⁻¹ - (m + 1 : ℝ)⁻¹ := by
                have hmul1 : 0 < (m : ℝ) * (m + 1) := mul_pos hm_pos (by positivity)
                have hmul2 : (m : ℝ) * (m + 1) ≤ (m + 1) * (m + 2) := by nlinarith
                calc ρ = ((m + 1 : ℝ) * (m + 2 : ℝ))⁻¹ := rfl
                  _ ≤ ((m : ℝ) * (m + 1 : ℝ))⁻¹ := inv_anti₀ hmul1 hmul2
                  _ = (m : ℝ)⁻¹ - (m + 1 : ℝ)⁻¹ := by field_simp; ring
              linarith
            linarith
          · have hle : (m + 2 : ℝ) ≤ m' + 1 := by
              exact_mod_cast (by omega : m + 2 ≤ m' + 1)
            have hdiff : ((m' + 1 : ℝ)⁻¹ : ℝ) < (m + 1 : ℝ)⁻¹ :=
              inv_strictAnti₀ (by positivity) (by linarith)
            have hbound : ρ ≤ |(m' + 1 : ℝ)⁻¹ - (m + 1 : ℝ)⁻¹| := by
              rw [abs_sub_comm, abs_of_pos (sub_pos.2 hdiff)]
              have h1 : (m' + 1 : ℝ)⁻¹ ≤ (m + 2 : ℝ)⁻¹ := inv_anti₀ (by positivity) hle
              have h2 : ρ = (m + 1 : ℝ)⁻¹ - (m + 2 : ℝ)⁻¹ := by
                have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
                have hm2 : (m + 2 : ℝ) ≠ 0 := by positivity
                dsimp only [ρ]; field_simp; ring
              linarith
            linarith
        rw [hm]; rfl
      · rintro rfl; exact ⟨mem_ball_self hρ, ⟨m, rfl⟩⟩
    have hdisc_img : IsDiscrete (e₁ '' A) := by
      rw [isDiscrete_iff_forall_mem_exists_isOpen]
      rintro y ⟨x, hxA, rfl⟩
      obtain ⟨U, hUo, hUA⟩ := isDiscrete_iff_forall_mem_exists_isOpen.1 hdisc x hxA
      refine ⟨e₁.symm ⁻¹' U, hUo.preimage e₁.symm.continuous, ?_⟩
      ext z; constructor
      · rintro ⟨hzU, w, hwA, rfl⟩
        have hw : w ∈ U ∩ A := ⟨by simpa using hzU, hwA⟩
        rw [hUA, mem_singleton_iff] at hw
        simp [hw]
      · rintro rfl; exact ⟨by simpa using (hUA ▸ mem_singleton x).1, x, hxA, rfl⟩
    have hne_img : (e₁ '' A).Nonempty := (Set.range_nonempty _).image e₁
    exact (isMAnalyticSubmanifold_model_iff e₁).2 (hdisc_img.isAnalyticSubmanifold_zero hne_img)
  have hcl_diff : closure A ∩ (univ \ B) = A := by
    refine Subset.antisymm (fun z ⟨hzcl, _, hzne⟩ ↦ ?_)
      (subset_inter subset_closure (fun _ ⟨m, hm⟩ ↦ ⟨trivial, fun h0 ↦ by
        have hpos : (0 : ℝ) < (m + 1 : ℝ)⁻¹ := by positivity
        exact hpos.ne' (Complex.ofReal_eq_zero.1 (hm.trans h0))⟩))
    have hnorm : 0 < ‖z‖ := norm_pos_iff.2 hzne
    obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt (half_pos hnorm)
    have hfin_set : (A ∩ ball z (‖z‖ / 2)).Finite := by
      have hsub : A ∩ ball z (‖z‖ / 2) ⊆
          (fun m : Fin (M₀ + 1) ↦ Complex.ofReal (((m : ℕ) + 1 : ℝ)⁻¹)) '' univ := by
        rintro _ ⟨⟨m, rfl⟩, hm_ball⟩
        by_contra hnot
        have hm_gt : M₀ < m := by
          by_contra hm_le
          exact hnot ⟨⟨m, Nat.lt_succ_of_le (not_lt.1 hm_le)⟩, trivial, rfl⟩
        have hlt_norm : ‖Complex.ofReal ((m + 1 : ℝ)⁻¹)‖ < ‖z‖ / 2 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          calc (m + 1 : ℝ)⁻¹ ≤ (M₀ + 1 : ℝ)⁻¹ :=
                inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hm_gt.le)
            _ = 1 / ((M₀ : ℝ) + 1) := (one_div ((M₀ : ℝ) + 1)).symm
            _ < ‖z‖ / 2 := hM₀
        have hdist : ‖z‖ / 2 ≤ dist (Complex.ofReal ((m + 1 : ℝ)⁻¹)) z := by
          calc ‖z‖ / 2 = ‖z‖ - ‖z‖ / 2 := by ring
            _ ≤ ‖z‖ - ‖Complex.ofReal ((m + 1 : ℝ)⁻¹)‖ := by linarith
            _ ≤ ‖z - Complex.ofReal ((m + 1 : ℝ)⁻¹)‖ := norm_sub_norm_le _ _
            _ = dist (Complex.ofReal ((m + 1 : ℝ)⁻¹)) z := by rw [dist_comm, dist_eq_norm]
        exact (mem_ball.1 hm_ball).not_ge hdist
      exact (finite_univ.image _).subset hsub
    have hmem : z ∈ closure (A ∩ ball z (‖z‖ / 2)) := by
      rw [mem_closure_iff_nhds]; intro V hV
      obtain ⟨w, ⟨hwV, hwB⟩, hwA⟩ := mem_closure_iff_nhds.1 hzcl (V ∩ ball z (‖z‖ / 2))
        (inter_mem hV (ball_mem_nhds z (half_pos hnorm)))
      exact ⟨w, hwV, hwA, hwB⟩
    rw [hfin_set.isClosed.closure_eq] at hmem
    exact hmem.1
  have hA_pure : IsPureDimComplexAnalyticSetIn e₁ 0 A (univ \ B) :=
    IsMAnalyticSubmanifold.isPureDimComplexAnalyticSetIn hA_sub
      (isOpen_univ.sdiff isClosed_singleton)
      (fun _ ⟨m, hm⟩ ↦ ⟨trivial, fun h0 ↦ by
        have hpos : (0 : ℝ) < (m + 1 : ℝ)⁻¹ := by positivity
        exact hpos.ne' (Complex.ofReal_eq_zero.1 (hm.trans h0))⟩) hcl_diff
  have hlim_zero : Tendsto (fun m : ℕ ↦ Complex.ofReal ((m + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have h0_cl : (0 : ℂ) ∈ closure A :=
    mem_closure_of_tendsto hlim_zero (Eventually.of_forall fun m ↦ ⟨m, rfl⟩)
  have hnot_null : ¬ IsChartHausdorffNull ℂ (2 * ((0 : ℕ) : ℝ)) (closure A ∩ B ∩ univ) := by
    intro hnull
    have h0 : IsChartHausdorffNull ℂ 0 (closure A ∩ B ∩ univ) := by simpa using hnull
    have hempty := isChartHausdorffNull_zero_iff.1 h0
    have hmem : (0 : ℂ) ∈ closure A ∩ B ∩ univ := ⟨⟨h0_cl, rfl⟩, trivial⟩
    rw [hempty] at hmem; exact hmem
  have hnot_pure : ¬ IsPureDimComplexAnalyticSetIn e₁ 0 (closure A ∩ univ) univ := by
    intro hpure
    have hca : ComplexAnalyticAt (closure A) 0 := by
      have h0 := (isMComplexAnalyticSetIn_iff.1 (isPureDimComplexAnalyticSetIn_iff.1 hpure).1).2
        0 trivial
      rw [inter_univ] at h0
      exact mComplexAnalyticAt_model_iff.1 h0
    have hcl_im : closure A ⊆ {z : ℂ | z.im = 0} :=
      closure_minimal hA_im (isClosed_eq Complex.continuous_im continuous_const)
    exact not_complexAnalyticAt_zero_of_tendsto_im_zero hcl_im hlim_zero
      (fun m h0 ↦ (by positivity : (0 : ℝ) < (m + 1 : ℝ)⁻¹).ne' (Complex.ofReal_eq_zero.1 h0))
      (fun m ↦ subset_closure ⟨m, rfl⟩) hca
  exact ⟨hB, hA_pure, hnot_null, hnot_pure⟩

/-- **`k = 1` sharpness of complex-analyticity of `B` in Bishop and exponent `2k - 1` in Shiffman
(under standard Lean axioms).** In `ℂ`, `B = {z | z.im = 0}` is closed and
`closure {z | 0 < z.im} ∩ B` is chart `2`-Hausdorff null, yet `closure {z | 0 < z.im} ∩ univ` fails
to be a pure `1`-dimensional complex-analytic subset of `univ`. -/
theorem not_isPureDimComplexAnalyticSetIn_upperHalfPlane :
    let e₁ := (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
    let B : Set ℂ := {z : ℂ | z.im = 0}
    let A : Set ℂ := {z : ℂ | 0 < z.im}
    IsClosed B ∧
    IsChartHausdorffNull ℂ 2 (closure A ∩ B) ∧
    ¬ IsPureDimComplexAnalyticSetIn e₁ 1 (closure A ∩ univ) univ := by
  intro e₁ B A
  have hBc : IsClosed B := isClosed_eq Complex.continuous_im continuous_const
  have hcl_sub : closure A ⊆ {z : ℂ | 0 ≤ z.im} :=
    closure_minimal (fun _ (hz : 0 < _) ↦ hz.le)
      (isClosed_le continuous_const Complex.continuous_im)
  have himg : B = Complex.ofRealCLM '' univ := by
    ext z; constructor
    · intro hz; exact ⟨z.re, trivial, Complex.ext rfl hz.symm⟩
    · rintro ⟨r, -, rfl⟩; simp [B]
  have hnullB : IsChartHausdorffNull ℂ 2 B := by
    rw [himg]
    refine ContMDiffOn.isChartHausdorffNull_image_of_finrank_lt
      (Complex.ofRealCLM.contDiff.contMDiff.contMDiffOn (s := univ)) ?_
    simp
  have hnot_pure : ¬ IsPureDimComplexAnalyticSetIn e₁ 1 (closure A ∩ univ) univ := by
    intro hpure
    have hca : ComplexAnalyticAt (closure A) 0 := by
      have h0 := (isMComplexAnalyticSetIn_iff.1 (isPureDimComplexAnalyticSetIn_iff.1 hpure).1).2
        0 trivial
      rw [inter_univ] at h0
      exact mComplexAnalyticAt_model_iff.1 h0
    obtain ⟨W, hWo, h0W, m, f, hf, hW⟩ := hca.exists_isOpen
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hWo 0 h0W
    have hpt : Complex.ofReal (r / 2) * Complex.I ∈ ball (0 : ℂ) r ∩ A := by
      refine ⟨?_, by simpa [A] using half_pos hr⟩
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hr).le]
      exact half_lt_self hr
    have hzero (i : Fin m) : EqOn (f i) 0 (ball 0 r) := by
      have hnhds : ball (0 : ℂ) r ∩ A ∈ 𝓝 (Complex.ofReal (r / 2) * Complex.I) :=
        (isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)).mem_nhds hpt
      refine ((hf i).mono hball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball 0 r).isPreconnected hpt.1 ?_
      filter_upwards [hnhds] with z ⟨hzb, hzim⟩
      exact (Set.ext_iff.1 hW z |>.1 ⟨subset_closure hzim, hball hzb⟩).1 i
    have hneg_ball : -(Complex.ofReal (r / 2) * Complex.I) ∈ ball (0 : ℂ) r := by
      simpa only [mem_ball_zero_iff, norm_neg] using mem_ball_zero_iff.1 hpt.1
    have hneg : -(Complex.ofReal (r / 2) * Complex.I) ∈ {y | ∀ i, f i y = 0} ∩ W :=
      ⟨fun i ↦ hzero i hneg_ball, hball hneg_ball⟩
    rw [← hW] at hneg
    have hle : (0 : ℝ) ≤ (-(Complex.ofReal (r / 2) * Complex.I)).im := hcl_sub hneg.1
    simp at hle
    linarith
  exact ⟨hBc, hnullB.mono inter_subset_right, hnot_pure⟩

/- Non-degenerate `k = 1` joint-hypothesis witness for both
`bishop_isPureDimComplexAnalyticSetIn_closure_inter` and
`shiffman_isPureDimComplexAnalyticSetIn_closure_inter` on `M = ℂ` with nonempty obstacle `S = {0}`
and punctured ambient domain `A = univ \ {0}` (proved under standard Lean axioms). -/
private theorem isPureDimComplexAnalyticSetIn_puncturedComplex_nondegenerate :
    let e₁ := (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
    let S : Set ℂ := {0}
    let A : Set ℂ := univ \ S
    IsOpen (univ : Set ℂ) ∧
    IsOpen ((univ : Set ℂ) \ S) ∧
    IsMComplexAnalyticSetIn ℂ S univ ∧
    1 ≤ (1 : ℕ) ∧
    IsPureDimComplexAnalyticSetIn e₁ 1 A (univ \ S) ∧
    IsChartHausdorffNull ℂ (2 * ((1 : ℕ) : ℝ)) (closure A ∩ S ∩ univ) ∧
    IsChartHausdorffNull ℂ (2 * ((1 : ℕ) : ℝ) - 1) (S ∩ univ) ∧
    closure A ∩ univ = univ ∧
    IsPureDimComplexAnalyticSetIn e₁ 1 (closure A ∩ univ) univ := by
  intro e₁ S A
  have hUS : IsOpen ((univ : Set ℂ) \ S) := isOpen_univ.sdiff isClosed_singleton
  have hS_an : IsMComplexAnalyticSetIn ℂ S univ := by
    rw [isMComplexAnalyticSetIn_model_iff, isComplexAnalyticSetIn_univ_iff]
    simpa [S] using AnalyticOnNhd.isComplexAnalyticSet_setOf_eq_zero analyticOnNhd_id
  have hAne : A.Nonempty := ⟨(1 : ℂ), trivial, one_ne_zero⟩
  have hA_sub : IsMAnalyticSubmanifold 𝓘(ℂ, ℂ) e₁ 1 A :=
    (isMAnalyticSubmanifold_model_iff e₁).2 <|
      (e₁.toHomeomorph.isOpenMap A hUS).isAnalyticSubmanifold (hAne.image e₁)
  have hA_pure : IsPureDimComplexAnalyticSetIn e₁ 1 A (univ \ S) :=
    IsMAnalyticSubmanifold.isPureDimComplexAnalyticSetIn hA_sub hUS Subset.rfl
      (Subset.antisymm inter_subset_right (subset_inter subset_closure Subset.rfl))
  have hclA : closure A = univ := by
    refine Subset.antisymm (subset_univ _) fun z _ ↦ ?_
    by_cases hz : z = 0
    · subst hz
      have hlim : Tendsto (fun m : ℕ ↦ Complex.ofReal ((m + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      exact mem_closure_of_tendsto hlim (Eventually.of_forall fun m ↦ ⟨trivial, fun h0 ↦
        (by positivity : (0 : ℝ) < (m + 1 : ℝ)⁻¹).ne' (Complex.ofReal_eq_zero.1 h0)⟩)
    · exact subset_closure ⟨trivial, hz⟩
  have hnull2 : IsChartHausdorffNull ℂ (2 * ((1 : ℕ) : ℝ)) (closure A ∩ S ∩ univ) :=
    (IsChartHausdorffNull.of_countable (by norm_num) (countable_singleton 0)).mono
      (inter_subset_left.trans inter_subset_right)
  have hnull1 : IsChartHausdorffNull ℂ (2 * ((1 : ℕ) : ℝ) - 1) (S ∩ univ) :=
    (IsChartHausdorffNull.of_countable (by norm_num) (countable_singleton 0)).mono
      inter_subset_left
  have huniv_sub : IsMAnalyticSubmanifold 𝓘(ℂ, ℂ) e₁ 1 (univ : Set ℂ) :=
    (isMAnalyticSubmanifold_model_iff e₁).2 <|
      (e₁.toHomeomorph.isOpenMap univ isOpen_univ).isAnalyticSubmanifold
        (Set.Nonempty.image e₁ (univ_nonempty : (univ : Set ℂ).Nonempty))
  have huniv_pure : IsPureDimComplexAnalyticSetIn e₁ 1 (closure A ∩ univ) univ := by
    rw [hclA, univ_inter]
    exact IsMAnalyticSubmanifold.isPureDimComplexAnalyticSetIn huniv_sub isOpen_univ Subset.rfl
      (by simp)
  exact ⟨isOpen_univ, hUS, hS_an, le_rfl, hA_pure, hnull2, hnull1, by simp [hclA], huniv_pure⟩

end StandardLeanAxiomsBaseAndSharpness

end PaperLib.Geometry.Complex.Analytic
