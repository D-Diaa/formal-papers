module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.BernsteinSmoothTransfer
public import PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.BesselPoincareOrbital
public import PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.PlancherelDensity

import all PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.BesselPoincareOrbital
import all PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.PlancherelDensity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.UrysohnsLemma

/-!
# Whittaker–Kuznetsov Tempered Plancherel Support, Cuspidal Atom Isolation, and `GL₂` Bruhat Cells

This module synthesizes Sauvageot's Plancherel density principle, Bessel–Poincaré spectral
isolation, and multi-place Bernstein multiplier transfer (`PlancherelDensity`,
`BesselPoincareOrbital`, `BernsteinSmoothTransfer`) to establish tempered Plancherel concentration,
discrete cuspidal atom period isolation, and concrete `GL₂` Whittaker–Kuznetsov Bruhat cell
geometry (Sauvageot 1997, §7; Jacquet–Shalika 1981; Iwaniec–Kowalski 2004, Ch. 16; Baruch–Mao
2007). All results are proved unconditionally under standard Lean axioms.

1. **Compact continuity-set separation**: Urysohn sublevel separation
   (`exists_compact_isContinuitySet_between`), exact continuity-set indicator equivalence for
   `IsSandwichDense` (`isSandwichDense_iff_indicator_continuous`), and open non-tempered nullity.
2. **Tempered Plancherel support**: vanishing `μ_Pl (Set.univ \ Θ_temp) = 0`
   (`plancherel_nonTempered_compl_eq_zero`), lossless integral restriction
   (`setIntegral_tempered_eq_integral`), bounded limiting amplitude isolation, and product support.
3. **Discrete cuspidal atom isolation**: automatic continuity-set status of isolated atoms
   (`frontier_singleton_of_isOpen`), single-atom Bessel–Whittaker period recovery
   (`sauvageot_bessel_isolated_atom_limit`), and generic atom temperedness
   (`mem_tempered_of_isolated_atom_bessel_pos`).
4. **Concrete `GL₂` Bruhat cells**: group isomorphism `unipotentUpperMulEquiv R` on
   `unipotentUpperSubgroup R`, symplectic Weyl element `weylSymplecticGL2 R`, diagonal torus
   `diagGL2 a d`, regularity `g 1 0 ≠ 0`, Bruhat–Kloosterman decomposition, and generic (`ψ ≠ 1`)
   Borel center-collapse (`isRelevantCell_diagGL2_iff_eq_of_generic`).
5. **Realizations and sharpness**: characteristic-`2` (`𝔽_{2^k}`, e.g. `𝔽₄`), `GL₂(𝔽₃)`, and
   spectral realizations together with non-generic residual atom sharpness.

## Main definitions

* `SauvageotPlancherel.shearUpperGL2`, `SauvageotPlancherel.unipotentUpperMulEquiv`: upper shear
  `[[1, x], [0, 1]] ∈ GL₂(R)` and isomorphism `Multiplicative R ≃* unipotentUpperSubgroup R`.
* `SauvageotPlancherel.weylSymplecticGL2`, `SauvageotPlancherel.diagGL2`,
  `SauvageotPlancherel.IsGenericUnipotentChar`: symplectic Weyl element `[[0, -1], [1, 0]]`,
  diagonal torus `[[a, 0], [0, d]]`, and Jacquet–Shalika generic character predicate (`ψ ≠ 1`).
* `SauvageotPlancherel.zmod3CubeRootChar`: order-3 generic unitary character on `N(𝔽₃)`.

## Main results

* `SauvageotPlancherel.exists_compact_isContinuitySet_between`,
  `SauvageotPlancherel.isSandwichDense_iff_indicator_continuous`
* `SauvageotPlancherel.plancherel_nonTempered_compl_eq_zero`,
  `SauvageotPlancherel.setIntegral_tempered_eq_integral`,
  `SauvageotPlancherel.sauvageot_prod_nonTempered_compl_eq_zero`
* `SauvageotPlancherel.sauvageot_bessel_isolated_atom_limit`,
  `SauvageotPlancherel.mem_tempered_of_isolated_atom_bessel_pos`,
  `SauvageotPlancherel.mem_tempered_of_atom_pos_of_bessel_ne_zero`
* `SauvageotPlancherel.isGenericUnipotentChar_iff_ne_one`,
  `SauvageotPlancherel.isRegularCell_unipotentUpperSubgroup_iff`,
  `SauvageotPlancherel.bruhat_kloosterman_decomposition_gl2`,
  `SauvageotPlancherel.isRelevantCell_diagGL2_iff_eq_of_generic`
* `SauvageotPlancherel.exists_isGenericUnipotentChar_of_char_two`,
  `SauvageotPlancherel.exists_char_two_kloosterman_bruhat_dichotomy`,
  `SauvageotPlancherel.exists_gl2_f3_kloosterman_bruhat_dichotomy`,
  `SauvageotPlancherel.exists_tempered_plancherel_and_cuspidal_isolation`,
  `SauvageotPlancherel.not_forall_mem_tempered_without_bessel_pos`

## References

* F. Sauvageot, *Principe de densité pour les groupes réductifs*, Compositio Mathematica 108
  (1997), no. 2, 151–184, Section 7, doi:10.1023/A:1000216412619.
* H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I*, American Journal of Mathematics 103 (1981), no. 3, 499–558,
  doi:10.2307/2374103.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, American Mathematical Society Colloquium
  Publications 53 (2004), Chapter 16, ISBN 978-0-8218-3633-0.
* E. M. Baruch and Z. Mao, *Bessel identities in the Waldspurger correspondence over the real
  numbers*, Israel Journal of Mathematics 145 (2007), 1–81, doi:10.1007/BF02785745.

## Tags

tempered spectrum, Plancherel measure, Whittaker model, Kuznetsov trace formula, cuspidal atom,
Bruhat decomposition, Kloosterman cell, Sauvageot density
-/

public section

namespace PaperLib.NumberTheory.Automorphic.SauvageotPlancherel

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal

/-! ### 1. Compact Continuity-Set Separation and Non-Tempered Plancherel Nullity -/

section CompactContinuitySeparationAndNullity

/-- Internal Lebesgue pigeonhole helper: if the fibers `{θ | g θ = r}` of a measurable function
`g : Θ → ℝ` for `r ∈ (0, 1)` lie inside `K'` with `μ K' < ⊤`, at least one fiber is `μ`-null. -/
private theorem exists_null_fiber_in_Ioo {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    {K' : Set Θ} (hK'_fin : μ K' < ⊤) {g : Θ → ℝ} (hg_meas : Measurable g)
    (hsub : ∀ r ∈ Set.Ioo (0 : ℝ) 1, {θ | g θ = r} ⊆ K') :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, μ {θ | g θ = r} = 0 := by
  by_contra hnone
  push Not at hnone
  let L : ℝ → Set Θ := fun r ↦ {θ | g θ = r}
  have hL_meas : ∀ r : ℝ, MeasurableSet (L r) := fun r ↦ hg_meas (measurableSet_singleton r)
  have hL_fin : ∀ r ∈ Set.Ioo (0 : ℝ) 1, μ (L r) ≠ ⊤ :=
    fun r hr ↦ ((measure_mono (hsub r hr)).trans_lt hK'_fin).ne
  let S : ℕ → Set ℝ := fun n ↦ {r ∈ Set.Ioo (0 : ℝ) 1 | 1 / ((n : ℝ) + 1) ≤ μ.real (L r)}
  have hcov : Set.Ioo (0 : ℝ) 1 ⊆ ⋃ n : ℕ, S n := fun r hr ↦ by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos (hnone r hr) (hL_fin r hr))
    exact Set.mem_iUnion.mpr ⟨n, hr, hn.le⟩
  have hS_fin : ∀ n : ℕ, (S n).Finite := fun n ↦ by
    set N : ℕ := Nat.floor (((n : ℝ) + 1) * μ.real K') + 1
    by_contra hinf
    obtain ⟨F, hFS, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
    have hdisj : (↑F : Set ℝ).PairwiseDisjoint L := fun _ _ _ _ hne ↦
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    have hsum_eq : μ.real (⋃ r ∈ F, L r) = ∑ r ∈ F, μ.real (L r) :=
      measureReal_biUnion_finset hdisj (fun r _ ↦ hL_meas r) (fun r hr ↦ hL_fin r (hFS hr).1)
    have hunion_le : μ.real (⋃ r ∈ F, L r) ≤ μ.real K' :=
      measureReal_mono (Set.iUnion₂_subset fun r hr ↦ hsub r (hFS hr).1) hK'_fin.ne
    have hlow : (F.card : ℝ) * (1 / ((n : ℝ) + 1)) ≤ ∑ r ∈ F, μ.real (L r) := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun r hr ↦ (hFS hr).2
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : (F.card : ℝ) * (1 / ((n : ℝ) + 1)) ≤ μ.real K' := by
      linarith [hlow, hsum_eq, hunion_le]
    have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
    have h3 : ((n : ℝ) + 1) * ((F.card : ℝ) * (1 / ((n : ℝ) + 1))) = (F.card : ℝ) := by
      field_simp [hn_pos.ne']
    have hgt : ((n : ℝ) + 1) * μ.real K' < (N : ℝ) := by
      dsimp only [N]; push_cast; exact Nat.lt_floor_add_one (((n : ℝ) + 1) * μ.real K')
    rw [hFcard] at h2 h3
    linarith [h2, h3, hgt]
  have hvol0 : (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1) = 0 :=
    ((Set.countable_iUnion fun n ↦ (hS_fin n).countable).mono hcov).measure_zero _
  rw [Real.volume_Ioo] at hvol0
  norm_num at hvol0

/-- **Compact Continuity-Set Interpolation Theorem**: on any locally compact Hausdorff Borel space
`(Θ, μ)` with `[IsFiniteMeasureOnCompacts μ]`, between every compact subset `K ⊆ Θ` and every open
superset `V ⊇ K` there exists a compact closed `μ`-continuity set `Ω` satisfying
`K ⊆ interior Ω` and `Ω ⊆ V`. -/
theorem exists_compact_isContinuitySet_between {Θ : Type*}
    [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (μ : Measure Θ) [IsFiniteMeasureOnCompacts μ]
    {K V : Set Θ} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ Ω : Set Θ, IsCompact Ω ∧ IsClosed Ω ∧ K ⊆ interior Ω ∧ Ω ⊆ V ∧ IsContinuitySet μ Ω := by
  obtain ⟨K', hK'_comp, _, hK_intK', hK'_V⟩ := exists_compact_closed_between hK hV hKV
  obtain ⟨g, hg_zero, hg_one, _⟩ := exists_continuous_zero_one_of_isCompact
    hK isOpen_interior.isClosed_compl (Set.disjoint_compl_right_iff_subset.mpr hK_intK')
  have hsub_le : ∀ {r : ℝ}, r < 1 → {θ | g θ ≤ r} ⊆ K' := fun {r} hr θ hθ ↦ by
    by_contra hnotK'
    have hg1 : g θ = 1 := hg_one fun hint ↦ hnotK' (interior_subset hint)
    change g θ ≤ r at hθ
    linarith [hr, hg1, hθ]
  obtain ⟨r, hr_Ioo, hr_null⟩ := exists_null_fiber_in_Ioo μ hK'_comp.measure_lt_top
    g.continuous.measurable fun r hr θ hθ ↦ hsub_le hr.2 (le_of_eq hθ)
  let Ω : Set Θ := {θ | g θ ≤ r}
  have hΩ_closed : IsClosed Ω := isClosed_Iic.preimage g.continuous
  have hΩ_sub_K' : Ω ⊆ K' := hsub_le hr_Ioo.2
  have hW_sub_int : {θ | g θ < r} ⊆ interior Ω :=
    interior_maximal (fun x (hlt : g x < r) ↦ show g x ≤ r from le_of_lt hlt)
      (isOpen_Iio.preimage g.continuous)
  have hK_intΩ : K ⊆ interior Ω := fun θ hθ ↦
    hW_sub_int (show g θ < r from (hg_zero hθ).symm ▸ hr_Ioo.1)
  have hΩ_cont : IsContinuitySet μ Ω := by
    rw [isContinuitySet_iff]
    refine measure_mono_null (fun θ hθ ↦ ?_) hr_null
    have hcl : g θ ≤ r := by
      have hm : θ ∈ closure Ω := hθ.1
      rwa [hΩ_closed.closure_eq] at hm
    have hge : r ≤ g θ := not_lt.mp fun hlt ↦ hθ.2 (hW_sub_int hlt)
    exact le_antisymm hcl hge
  exact ⟨Ω, hK'_comp.of_isClosed_subset hΩ_closed hΩ_sub_K', hΩ_closed,
    hK_intΩ, hΩ_sub_K'.trans hK'_V, hΩ_cont⟩

/-- **Continuity-Set Indicator Criterion for `IsSandwichDense`**: on any locally compact Hausdorff
Borel space `(Θ, μ)` with `[IsFiniteMeasureOnCompacts μ]`, if `Ω.indicator w` admits `ε`-tight
admissible sandwiches in `𝒜` for every compact `μ`-continuity set `Ω` and every continuous weight
`w : Θ → ℝ`, then `IsSandwichDense transform μ` holds. -/
theorem isSandwichDense_of_indicator_continuous {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ}
    [IsFiniteMeasureOnCompacts μ]
    (hind : ∀ (Ω : Set Θ), IsCompact Ω → IsContinuitySet μ Ω →
      ∀ (w : Θ → ℝ), Continuous w → ∀ {ε : ℝ}, 0 < ε →
        ∃ s : AdmissibleSandwich transform μ (Ω.indicator w), s.gap < ε) :
    IsSandwichDense transform μ := by
  intro φ ε hε
  obtain ⟨Ω, hΩ_comp, _, hsupp_int, _, hΩ_cont⟩ :=
    exists_compact_isContinuitySet_between μ φ.hasCompactSupport isOpen_univ (Set.subset_univ _)
  have heq : Ω.indicator (⇑φ) = ⇑φ := by
    ext θ
    by_cases hθ : θ ∈ Ω
    · exact Set.indicator_of_mem hθ (⇑φ)
    · rw [Set.indicator_of_notMem hθ]
      exact (image_eq_zero_of_notMem_tsupport fun hs ↦ hθ (interior_subset (hsupp_int hs))).symm
  rw [← heq]
  exact hind Ω hΩ_comp hΩ_cont (⇑φ) φ.toContinuousMap.continuous hε

/-- **Equivalence Between `C_c` Sandwich Density and Compact Continuity-Set Indicator Sandwiches**:
on any locally compact Hausdorff Borel space `(Θ, μ)` with outer-regular and compact-inner-regular
Radon measure `μ`, `IsSandwichDense transform μ` holds if and only if `Ω.indicator w` admits
`ε`-tight admissible sandwiches for every compact `μ`-continuity set `Ω` and continuous
`w : Θ → ℝ`. -/
theorem isSandwichDense_iff_indicator_continuous {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ}
    [IsFiniteMeasureOnCompacts μ] [μ.OuterRegular] [μ.InnerRegularCompactLTTop] :
    IsSandwichDense transform μ ↔
      ∀ (Ω : Set Θ), IsCompact Ω → IsContinuitySet μ Ω →
        ∀ (w : Θ → ℝ), Continuous w → ∀ {ε : ℝ}, 0 < ε →
          ∃ s : AdmissibleSandwich transform μ (Ω.indicator w), s.gap < ε :=
  ⟨fun hdense _ hΩ_comp hΩ_cont _ hw _ hε ↦
    hdense.exists_admissibleSandwich_indicator_continuous
      (by rw [hΩ_comp.isClosed.closure_eq]; exact hΩ_comp) hΩ_cont hw hε,
   isSandwichDense_of_indicator_continuous⟩

/-- **Urysohn Compact Nullity Criterion**: if every nonnegative `φ ∈ C_c(Θ, ℝ)` supported inside an
open set `U ⊆ Θ` has nonpositive integral `∫ φ dμ ≤ 0`, then `μ K = 0` for every compact `K ⊆ U`. -/
theorem measure_compact_eq_zero_of_compactlySupported_vanishing {Θ : Type*}
    [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (μ : Measure Θ) [IsFiniteMeasureOnCompacts μ] {U : Set Θ} (hU : IsOpen U)
    (hvanish : ∀ φ : CompactlySupportedContinuousMap Θ ℝ,
      (∀ θ, 0 ≤ φ θ) → tsupport φ ⊆ U → ∫ θ, φ θ ∂μ ≤ 0)
    {K : Set Θ} (hK : IsCompact K) (hKU : K ⊆ U) :
    μ K = 0 := by
  obtain ⟨f, hf_one, hf_comp, hf_sub, hf_Icc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
  let φ : CompactlySupportedContinuousMap Θ ℝ := ⟨f, hf_comp⟩
  have hφ_nonneg : ∀ θ, 0 ≤ φ θ := fun θ ↦ (hf_Icc θ).1
  have hind_le : ∀ θ, K.indicator (1 : Θ → ℝ) θ ≤ φ θ := fun θ ↦ by
    by_cases hθ : θ ∈ K
    · rw [Set.indicator_of_mem hθ, Pi.one_apply]
      exact (hf_one hθ).ge
    · rw [Set.indicator_of_notMem hθ]
      exact hφ_nonneg θ
  have hK_fin : μ K < ⊤ := hK.measure_lt_top
  have hK_int : Integrable (K.indicator (1 : Θ → ℝ)) μ :=
    (integrableOn_const hK_fin.ne).integrable_indicator hK.isClosed.measurableSet
  have hφ_int : Integrable (⇑φ) μ :=
    φ.toContinuousMap.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hle_zero : μ.real K ≤ 0 := by
    rw [← integral_indicator_one hK.isClosed.measurableSet]
    exact (integral_mono hK_int hφ_int hind_le).trans (hvanish φ hφ_nonneg hf_sub)
  exact (measureReal_eq_zero_iff (h := hK_fin.ne)).mp (le_antisymm hle_zero measureReal_nonneg)

/-- **Compact-Exhaustion Open Nullity Criterion**: on a locally compact second-countable Hausdorff
Borel space `(Θ, μ)` with `[IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop]`, an open set
`U ⊆ Θ` has `μ U = 0` whenever `μ K = 0` for every compact `K ⊆ U`. -/
theorem measure_open_eq_zero_of_compact_eq_zero {Θ : Type*}
    [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ] [SecondCountableTopology Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] (μ : Measure Θ)
    [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop]
    {U : Set Θ} (hU : IsOpen U) (hK_zero : ∀ K : Set Θ, IsCompact K → K ⊆ U → μ K = 0) :
    μ U = 0 := by
  let A : ℕ → Set Θ := fun n ↦ U ∩ compactCovering Θ n
  have hA_zero : ∀ n : ℕ, μ (A n) = 0 := fun n ↦ by
    have hB_comp : IsCompact (compactCovering Θ n) := isCompact_compactCovering Θ n
    have hA_meas : MeasurableSet (A n) := hU.measurableSet.inter hB_comp.isClosed.measurableSet
    have hA_fin : μ (A n) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_right).trans_lt hB_comp.measure_lt_top).ne
    rw [hA_meas.measure_eq_iSup_isCompact_of_ne_top hA_fin]
    refine le_antisymm (iSup₂_le fun K hKA ↦ iSup_le fun hK ↦ ?_) zero_le
    exact le_of_eq (hK_zero K hK (hKA.trans Set.inter_subset_left))
  have hU_union : U = ⋃ n : ℕ, A n := by
    simp only [A, ← Set.inter_iUnion, iUnion_compactCovering, Set.inter_univ]
  rw [hU_union]
  exact measure_iUnion_null hA_zero

/-- **Non-Tempered Nullity from Compact Continuity-Set Vanishing**: for a closed tempered locus
`Θ_temp ⊆ Θ`, if `μ_Pl Ω = 0` on every compact `μ_Pl`-continuity set `Ω ⊆ Set.univ \ Θ_temp`, then
`μ_Pl (Set.univ \ Θ_temp) = 0`. -/
theorem plancherel_nonTempered_compl_eq_zero_of_continuitySet_vanishing {Θ : Type*}
    [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ] [SecondCountableTopology Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] (μ_Pl : Measure Θ)
    [IsFiniteMeasureOnCompacts μ_Pl] [μ_Pl.InnerRegularCompactLTTop]
    {Θ_temp : Set Θ} (h_closed : IsClosed Θ_temp)
    (hvanish : ∀ Ω : Set Θ, IsCompact Ω → Ω ⊆ Set.univ \ Θ_temp →
      IsContinuitySet μ_Pl Ω → μ_Pl Ω = 0) :
    μ_Pl (Set.univ \ Θ_temp) = 0 := by
  have hU_open : IsOpen (Set.univ \ Θ_temp) := isOpen_univ.sdiff h_closed
  refine measure_open_eq_zero_of_compact_eq_zero μ_Pl hU_open fun K hK hKU ↦ ?_
  obtain ⟨Ω, hΩ_comp, _, hK_intΩ, hΩ_sub, hΩ_cont⟩ :=
    exists_compact_isContinuitySet_between μ_Pl hK hU_open hKU
  exact measure_mono_null (hK_intΩ.trans interior_subset) (hvanish Ω hΩ_comp hΩ_sub hΩ_cont)

/-- **Non-Tempered Nullity from `C_c` Bump Vanishing**: for a closed tempered locus `Θ_temp ⊆ Θ`, if
`∫ φ dμ_Pl ≤ 0` for every nonnegative `φ ∈ C_c(Θ, ℝ)` supported in `Set.univ \ Θ_temp`, then
`μ_Pl (Set.univ \ Θ_temp) = 0`. -/
theorem plancherel_nonTempered_compl_eq_zero_of_compactlySupported_vanishing {Θ : Type*}
    [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ] [SecondCountableTopology Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] (μ_Pl : Measure Θ)
    [IsFiniteMeasureOnCompacts μ_Pl] [μ_Pl.InnerRegularCompactLTTop]
    {Θ_temp : Set Θ} (h_closed : IsClosed Θ_temp)
    (hvanish : ∀ φ : CompactlySupportedContinuousMap Θ ℝ,
      (∀ θ, 0 ≤ φ θ) → tsupport φ ⊆ Set.univ \ Θ_temp → ∫ θ, φ θ ∂μ_Pl ≤ 0) :
    μ_Pl (Set.univ \ Θ_temp) = 0 := by
  have hU_open : IsOpen (Set.univ \ Θ_temp) := isOpen_univ.sdiff h_closed
  exact measure_open_eq_zero_of_compact_eq_zero μ_Pl hU_open fun K hK hKU ↦
    measure_compact_eq_zero_of_compactlySupported_vanishing μ_Pl hU_open hvanish hK hKU

end CompactContinuitySeparationAndNullity

/-! ### 2. Sauvageot–Whittaker Tempered Plancherel Support and Lossless Spectral Restriction -/

section TemperedPlancherelSupportAndRestriction

/-- **Sauvageot–Whittaker Tempered Plancherel Support Theorem**: on a locally compact
second-countable Hausdorff Borel unitary dual `(Θ, μ_Pl)` with closed tempered locus `Θ_temp ⊆ Θ`,
suppose `transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)` is `L¹(μ_Pl)`-sandwich-dense, geometric relative trace
functionals `I_geom n f = ∫ transform f * ‖B n‖² d(μ_spec n)` converge to `∫ transform f dμ_Pl`, and
asymptotic Bessel–Whittaker spectral windows vanish on compact `μ_Pl`-continuity sets
`Ω ⊆ Set.univ \ Θ_temp`. Then `μ_Pl (Set.univ \ Θ_temp) = 0`. -/
theorem plancherel_nonTempered_compl_eq_zero {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ]
    [SecondCountableTopology Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ_Pl : Measure Θ}
    [IsFiniteMeasureOnCompacts μ_Pl] [μ_Pl.OuterRegular] [μ_Pl.InnerRegularCompactLTTop]
    (hdense : IsSandwichDense transform μ_Pl)
    {μ_spec : ℕ → Measure Θ} {B : ℕ → Θ → ℂ}
    (hB : ∀ n : ℕ, Measurable (besselPeriodWeight (B n)))
    {I_geom : ℕ → 𝒜 → ℝ}
    (hrtf : ∀ (n : ℕ) (f : 𝒜), I_geom n f = ∫ θ, transform f θ * ‖B n θ‖ ^ 2 ∂(μ_spec n))
    (hint : ∀ f : 𝒜, Integrable (transform f) μ_Pl →
      ∀ᶠ n in atTop, Integrable (fun θ ↦ transform f θ * ‖B n θ‖ ^ 2) (μ_spec n))
    (hlim : ∀ f : 𝒜, Integrable (transform f) μ_Pl →
      Tendsto (fun n ↦ I_geom n f) atTop (𝓝 (∫ θ, transform f θ ∂μ_Pl)))
    {Θ_temp : Set Θ} (h_closed : IsClosed Θ_temp)
    (hvanish : ∀ Ω : Set Θ, IsCompact Ω → Ω ⊆ Set.univ \ Θ_temp → IsContinuitySet μ_Pl Ω →
      Tendsto (fun n ↦ ∫ θ in Ω, ‖B n θ‖ ^ 2 ∂(μ_spec n)) atTop (𝓝 0)) :
    μ_Pl (Set.univ \ Θ_temp) = 0 := by
  refine plancherel_nonTempered_compl_eq_zero_of_continuitySet_vanishing μ_Pl h_closed
    fun Ω hΩ_comp hΩ_sub hΩ_cont ↦ ?_
  have hΩ_cl_comp : IsCompact (closure Ω) := by rw [hΩ_comp.isClosed.closure_eq]; exact hΩ_comp
  have h_iso := sauvageot_bessel_spectral_isolation hdense hB hrtf hint hlim
    hΩ_comp.isClosed.measurableSet hΩ_cl_comp hΩ_cont
  have hreal_zero : μ_Pl.real Ω = 0 :=
    tendsto_nhds_unique h_iso (hvanish Ω hΩ_comp hΩ_sub hΩ_cont)
  exact (measureReal_eq_zero_iff (h := hΩ_comp.measure_lt_top.ne)).mp hreal_zero

/-- **Unconditional `C_c(Θ, ℝ)` Tempered Plancherel Support Theorem**: if `I_geom n φ =
∫ φ * ‖B n‖² d(μ_spec n)` on `C_c(Θ, ℝ)` converges to `∫ φ dμ_Pl` and Bessel–Whittaker windows
vanish on compact sets `Ω ⊆ Set.univ \ Θ_temp` with `μ_Pl (frontier Ω) = 0`, then
`μ_Pl (Set.univ \ Θ_temp) = 0`. -/
theorem plancherel_nonTempered_compl_eq_zero_compactlySupported {Θ : Type*}
    [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ] [SecondCountableTopology Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {μ_Pl : Measure Θ}
    [IsFiniteMeasureOnCompacts μ_Pl] [μ_Pl.OuterRegular] [μ_Pl.InnerRegularCompactLTTop]
    {μ_spec : ℕ → Measure Θ} {B : ℕ → Θ → ℂ}
    (hB : ∀ n : ℕ, Measurable (besselPeriodWeight (B n)))
    {I_geom : ℕ → CompactlySupportedContinuousMap Θ ℝ → ℝ}
    (hrtf : ∀ (n : ℕ) (φ : CompactlySupportedContinuousMap Θ ℝ),
      I_geom n φ = ∫ θ, φ θ * ‖B n θ‖ ^ 2 ∂(μ_spec n))
    (hint : ∀ φ : CompactlySupportedContinuousMap Θ ℝ,
      ∀ᶠ n in atTop, Integrable (fun θ ↦ φ θ * ‖B n θ‖ ^ 2) (μ_spec n))
    (hlim : ∀ φ : CompactlySupportedContinuousMap Θ ℝ,
      Tendsto (fun n ↦ I_geom n φ) atTop (𝓝 (∫ θ, φ θ ∂μ_Pl)))
    {Θ_temp : Set Θ} (h_closed : IsClosed Θ_temp)
    (hvanish : ∀ Ω : Set Θ, IsCompact Ω → Ω ⊆ Set.univ \ Θ_temp → μ_Pl (frontier Ω) = 0 →
      Tendsto (fun n ↦ ∫ θ in Ω, ‖B n θ‖ ^ 2 ∂(μ_spec n)) atTop (𝓝 0)) :
    μ_Pl (Set.univ \ Θ_temp) = 0 :=
  plancherel_nonTempered_compl_eq_zero (isSandwichDense_compactlySupported μ_Pl) hB hrtf
    (fun φ _ ↦ hint φ) (fun φ _ ↦ hlim φ) h_closed
    fun Ω hΩc hΩs hΩcont ↦ hvanish Ω hΩc hΩs (isContinuitySet_iff.mp hΩcont)

/-- When `μ_Pl (Set.univ \ Θ_temp) = 0`, restricting `μ_Pl` to `Θ_temp` recovers `μ_Pl` without
loss. -/
theorem restrict_tempered_eq_self {Θ : Type*} [MeasurableSpace Θ] {μ_Pl : Measure Θ}
    {Θ_temp : Set Θ} (hnull : μ_Pl (Set.univ \ Θ_temp) = 0) :
    μ_Pl.restrict Θ_temp = μ_Pl := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff]
  have hcompl : {θ : Θ | θ ∉ Θ_temp} = Set.univ \ Θ_temp := by
    ext θ; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_univ, true_and]
  rwa [hcompl]

/-- **Lossless Tempered Spectral Integral Restriction**: whenever `μ_Pl (Set.univ \ Θ_temp) = 0`,
every Bochner spectral integral `∫_Θ Φ dμ_Pl` restricts without loss to `∫_{Θ_temp} Φ dμ_Pl`. -/
theorem setIntegral_tempered_eq_integral {Θ E : Type*} [MeasurableSpace Θ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ_Pl : Measure Θ} {Θ_temp : Set Θ}
    (hnull : μ_Pl (Set.univ \ Θ_temp) = 0) (Φ : Θ → E) :
    (∫ θ in Θ_temp, Φ θ ∂μ_Pl) = ∫ θ, Φ θ ∂μ_Pl := by
  rw [restrict_tempered_eq_self hnull]

/-- **Sauvageot–Bessel Limiting Period Isolation (Bounded Amplitude Form)**: if `I_geom n f`
converges on integrable transforms to `∫ transform f * ‖B_lim‖² dμ_Pl` for a bounded measurable
limiting amplitude `B_lim : Θ → ℂ` (`‖B_lim θ‖ ≤ M`), then for every relatively compact measurable
`μ_Pl`-continuity set `Ω` and continuous weight `w : Θ → ℝ`,
`∫_Ω w * ‖B_n‖² d(μ_spec n) → ∫_Ω w * ‖B_lim‖² dμ_Pl`. -/
theorem sauvageot_bessel_period_isolation_of_bounded {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ_Pl : Measure Θ}
    [IsFiniteMeasureOnCompacts μ_Pl] [μ_Pl.OuterRegular] [μ_Pl.InnerRegularCompactLTTop]
    (hdense : IsSandwichDense transform μ_Pl)
    {μ_spec : ℕ → Measure Θ} {B : ℕ → Θ → ℂ}
    (hB : ∀ n : ℕ, AEStronglyMeasurable (fun θ ↦ ‖B n θ‖ ^ 2) (μ_spec n))
    {B_lim : Θ → ℂ} (hB_lim : AEStronglyMeasurable B_lim μ_Pl)
    {M : ℝ} (hB_lim_bdd : ∀ θ : Θ, ‖B_lim θ‖ ≤ M)
    {I_geom : ℕ → 𝒜 → ℝ}
    (hrtf : ∀ (n : ℕ) (f : 𝒜), I_geom n f = ∫ θ, transform f θ * ‖B n θ‖ ^ 2 ∂(μ_spec n))
    (hint : ∀ f : 𝒜, Integrable (transform f) μ_Pl →
      ∀ᶠ n in atTop, Integrable (fun θ ↦ transform f θ * ‖B n θ‖ ^ 2) (μ_spec n))
    (hlim : ∀ f : 𝒜, Integrable (transform f) μ_Pl →
      Tendsto (fun n ↦ I_geom n f) atTop (𝓝 (∫ θ, transform f θ * ‖B_lim θ‖ ^ 2 ∂μ_Pl)))
    {Ω : Set Θ} (hΩ_meas : MeasurableSet Ω) (hΩ_compact : IsCompact (closure Ω))
    (hΩ_cont : IsContinuitySet μ_Pl Ω) {w : Θ → ℝ} (hw : Continuous w) :
    Tendsto (fun n ↦ ∫ θ in Ω, w θ * ‖B n θ‖ ^ 2 ∂(μ_spec n)) atTop
      (𝓝 (∫ θ in Ω, w θ * ‖B_lim θ‖ ^ 2 ∂μ_Pl)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let W_lim : Θ → ℝ := fun θ ↦ ‖B_lim θ‖ ^ 2
  have hW_meas : AEStronglyMeasurable W_lim μ_Pl := (hB_lim.norm).pow 2
  have hW_bdd : ∀ᵐ θ ∂μ_Pl, ‖W_lim θ‖ ≤ M ^ 2 := Eventually.of_forall fun θ ↦ by
    dsimp only [W_lim]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖B_lim θ‖)]
    exact pow_le_pow_left₀ (norm_nonneg (B_lim θ)) (hB_lim_bdd θ) 2
  set C : ℝ := M ^ 2 + 1
  have h2C_pos : 0 < 2 * C := by positivity
  set δ : ℝ := ε / (2 * C)
  obtain ⟨s, hs_gap⟩ := hdense.exists_admissibleSandwich_indicator_continuous
    hΩ_compact hΩ_cont hw (div_pos hε h2C_pos)
  have hmul_int : ∀ g : Θ → ℝ, Integrable g μ_Pl → Integrable (fun θ ↦ g θ * W_lim θ) μ_Pl :=
    fun g hg ↦ (hg.bdd_mul hW_meas hW_bdd).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hlow_W_int : Integrable (fun θ ↦ transform s.lower θ * W_lim θ) μ_Pl :=
    hmul_int _ s.integrable_lower
  have hupp_W_int : Integrable (fun θ ↦ transform s.upper θ * W_lim θ) μ_Pl :=
    hmul_int _ s.integrable_upper
  have htar_W_int : Integrable (fun θ ↦ Ω.indicator w θ * W_lim θ) μ_Pl :=
    hmul_int _ (s.integrable_target (hw.aestronglyMeasurable.indicator hΩ_meas))
  have htar_eq :
      (∫ θ, Ω.indicator w θ * W_lim θ ∂μ_Pl) = ∫ θ in Ω, w θ * ‖B_lim θ‖ ^ 2 ∂μ_Pl := by
    rw [← integral_indicator hΩ_meas]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only [W_lim]
    by_cases hθ : θ ∈ Ω <;> simp [hθ]
  have hIl : (∫ θ, transform s.lower θ * W_lim θ ∂μ_Pl) ≤ ∫ θ in Ω, w θ * ‖B_lim θ‖ ^ 2 ∂μ_Pl := by
    rw [← htar_eq]
    exact integral_mono hlow_W_int htar_W_int fun θ ↦
      mul_le_mul_of_nonneg_right (s.lower_le θ) (sq_nonneg _)
  have hIu : (∫ θ in Ω, w θ * ‖B_lim θ‖ ^ 2 ∂μ_Pl) ≤ ∫ θ, transform s.upper θ * W_lim θ ∂μ_Pl := by
    rw [← htar_eq]
    exact integral_mono htar_W_int hupp_W_int fun θ ↦
      mul_le_mul_of_nonneg_right (s.le_upper θ) (sq_nonneg _)
  have hgap_W : (∫ θ, transform s.upper θ * W_lim θ ∂μ_Pl) -
      (∫ θ, transform s.lower θ * W_lim θ ∂μ_Pl) < ε / 2 := by
    rw [← integral_sub hupp_W_int hlow_W_int]
    have hpt : ∀ θ, transform s.upper θ * W_lim θ - transform s.lower θ * W_lim θ ≤
        M ^ 2 * (transform s.upper θ - transform s.lower θ) := fun θ ↦ by
      have hb : W_lim θ ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg (B_lim θ)) (hB_lim_bdd θ) 2
      have hsub := s.transform_sub_nonneg θ
      calc
        transform s.upper θ * W_lim θ - transform s.lower θ * W_lim θ
          = W_lim θ * (transform s.upper θ - transform s.lower θ) := by ring
        _ ≤ M ^ 2 * (transform s.upper θ - transform s.lower θ) :=
          mul_le_mul_of_nonneg_right hb hsub
    have hle₁ : (∫ θ, (transform s.upper θ * W_lim θ - transform s.lower θ * W_lim θ) ∂μ_Pl) ≤
        M ^ 2 * s.gap := by
      calc
        (∫ θ, (transform s.upper θ * W_lim θ - transform s.lower θ * W_lim θ) ∂μ_Pl)
          ≤ ∫ θ, M ^ 2 * (transform s.upper θ - transform s.lower θ) ∂μ_Pl :=
            integral_mono (hupp_W_int.sub hlow_W_int) (s.integrable_sub.const_mul (M ^ 2)) hpt
        _ = M ^ 2 * s.gap := by
            rw [integral_const_mul, s.gap_eq_sub,
              ← integral_sub s.integrable_upper s.integrable_lower]
    have hMC : M ^ 2 ≤ C := by dsimp only [C]; linarith
    have hC_pos : 0 < C := by dsimp only [C]; positivity
    have hlt₂ : M ^ 2 * s.gap < C * δ :=
      (mul_le_mul_of_nonneg_right hMC s.gap_nonneg).trans_lt
        (mul_lt_mul_of_pos_left hs_gap hC_pos)
    have hCδ : C * δ = ε / 2 := by
      dsimp only [δ]; rw [← mul_div_assoc, mul_comm (2 : ℝ) C, mul_div_mul_left ε 2 hC_pos.ne']
    linarith [hle₁, hlt₂, hCδ]
  have hε2 : 0 < ε / 2 := half_pos hε
  filter_upwards [hint s.lower s.integrable_lower, hint s.upper s.integrable_upper,
    Metric.tendsto_nhds.mp (hlim s.lower s.integrable_lower) (ε / 2) hε2,
    Metric.tendsto_nhds.mp (hlim s.upper s.integrable_upper) (ε / 2) hε2] with
    n hlow_n hupp_n hd_low hd_upp
  have hlow_n_le : ∀ θ, transform s.lower θ * ‖B n θ‖ ^ 2 ≤
      Ω.indicator (fun θ ↦ w θ * ‖B n θ‖ ^ 2) θ := fun θ ↦ by
    have h1 := mul_le_mul_of_nonneg_right (s.lower_le θ) (sq_nonneg ‖B n θ‖)
    by_cases hθ : θ ∈ Ω <;> simpa [hθ] using h1
  have hupp_n_ge : ∀ θ, Ω.indicator (fun θ ↦ w θ * ‖B n θ‖ ^ 2) θ ≤
      transform s.upper θ * ‖B n θ‖ ^ 2 := fun θ ↦ by
    have h1 := mul_le_mul_of_nonneg_right (s.le_upper θ) (sq_nonneg ‖B n θ‖)
    by_cases hθ : θ ∈ Ω <;> simpa [hθ] using h1
  have htar_n_int : Integrable (Ω.indicator (fun θ ↦ w θ * ‖B n θ‖ ^ 2)) (μ_spec n) := by
    refine (hlow_n.norm.add hupp_n.norm).mono'
      ((hw.aestronglyMeasurable.mul (hB n)).indicator hΩ_meas) (Eventually.of_forall fun θ ↦ ?_)
    have hl := hlow_n_le θ
    have hu := hupp_n_ge θ
    simp only [Real.norm_eq_abs, Pi.add_apply]
    rcases le_total 0 (Ω.indicator (fun x ↦ w x * ‖B n x‖ ^ 2) θ) with h0 | h0
    · rw [abs_of_nonneg h0]
      exact hu.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
    · rw [abs_of_nonpos h0]
      exact (neg_le_neg hl).trans ((neg_le_abs _).trans (le_add_of_nonneg_right (abs_nonneg _)))
  have hbr_low : I_geom n s.lower ≤ ∫ θ in Ω, w θ * ‖B n θ‖ ^ 2 ∂(μ_spec n) := by
    rw [hrtf n s.lower, ← integral_indicator hΩ_meas]
    exact integral_mono hlow_n htar_n_int hlow_n_le
  have hbr_upp : (∫ θ in Ω, w θ * ‖B n θ‖ ^ 2 ∂(μ_spec n)) ≤ I_geom n s.upper := by
    rw [hrtf n s.upper, ← integral_indicator hΩ_meas]
    exact integral_mono htar_n_int hupp_n hupp_n_ge
  rw [Real.dist_eq] at hd_low hd_upp ⊢
  have hlow' := (abs_lt.mp hd_low).1
  have hupp' := (abs_lt.mp hd_upp).2
  refine abs_lt.mpr ⟨?_, ?_⟩ <;>
    linarith [hbr_low, hbr_upp, hIl, hIu, hgap_W, hlow', hupp']

/-- **Almost-Everywhere Non-Tempered Bessel Vanishing**: if `Θ_temp ⊆ Θ` is closed and
`∫_Ω ‖B_lim‖² dμ_Pl = 0` on every compact `μ_Pl`-continuity set `Ω ⊆ Set.univ \ Θ_temp` for a
bounded `μ_Pl`-a.e. strongly measurable amplitude `B_lim : Θ → ℂ`, then `B_lim θ = 0` for
`μ_Pl`-almost every `θ ∉ Θ_temp`. -/
theorem ae_bessel_eq_zero_on_nonTempered {Θ : Type*}
    [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ] [SecondCountableTopology Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {μ_Pl : Measure Θ}
    [IsFiniteMeasureOnCompacts μ_Pl] [μ_Pl.InnerRegularCompactLTTop]
    {B_lim : Θ → ℂ} (hB_lim : AEStronglyMeasurable B_lim μ_Pl)
    {M : ℝ} (hB_lim_bdd : ∀ θ : Θ, ‖B_lim θ‖ ≤ M)
    {Θ_temp : Set Θ} (h_closed : IsClosed Θ_temp)
    (h_int_zero : ∀ Ω : Set Θ, IsCompact Ω → Ω ⊆ Set.univ \ Θ_temp →
      IsContinuitySet μ_Pl Ω → ∫ θ in Ω, ‖B_lim θ‖ ^ 2 ∂μ_Pl = 0) :
    ∀ᵐ θ ∂μ_Pl, θ ∉ Θ_temp → B_lim θ = 0 := by
  let B' : Θ → ℂ := hB_lim.mk B_lim
  have hB'_ae : B_lim =ᵐ[μ_Pl] B' := hB_lim.ae_eq_mk
  let E_pos : Set Θ := (Set.univ \ Θ_temp) ∩ (fun θ : Θ ↦ ‖B' θ‖) ⁻¹' {(0 : ℝ)}ᶜ
  have hE_meas : MeasurableSet E_pos :=
    (isOpen_univ.sdiff h_closed).measurableSet.inter
      (hB_lim.stronglyMeasurable_mk.norm.measurable (measurableSet_singleton (0 : ℝ)).compl)
  let A : ℕ → Set Θ := fun n ↦ E_pos ∩ compactCovering Θ n
  have hA_null : ∀ n : ℕ, μ_Pl (A n) = 0 := fun n ↦ by
    have hCov : IsCompact (compactCovering Θ n) := isCompact_compactCovering Θ n
    have hAn_meas : MeasurableSet (A n) := hE_meas.inter hCov.isClosed.measurableSet
    have hAn_fin : μ_Pl (A n) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_right).trans_lt hCov.measure_lt_top).ne
    rw [hAn_meas.measure_eq_iSup_isCompact_of_ne_top hAn_fin]
    refine le_antisymm (iSup₂_le fun K hKA ↦ iSup_le fun hK ↦ ?_) zero_le
    obtain ⟨Ω, hΩ_comp, _, hK_intΩ, hΩ_sub, hΩ_cont⟩ :=
      exists_compact_isContinuitySet_between μ_Pl hK (isOpen_univ.sdiff h_closed)
        (hKA.trans (Set.inter_subset_left.trans Set.inter_subset_left))
    have hK_sub_Ω : K ⊆ Ω := hK_intΩ.trans interior_subset
    have hΩ_int_on : IntegrableOn (fun θ ↦ ‖B_lim θ‖ ^ 2) Ω μ_Pl := by
      refine (integrableOn_const (C := M ^ 2) hΩ_comp.measure_lt_top.ne).mono'
        ((hB_lim.norm.pow 2).restrict) (Eventually.of_forall fun θ ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖B_lim θ‖)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB_lim_bdd θ) 2
    have hK_int_zero : ∫ θ in K, ‖B_lim θ‖ ^ 2 ∂μ_Pl = 0 :=
      le_antisymm
        ((setIntegral_mono_set hΩ_int_on (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall hK_sub_Ω)).trans_eq (h_int_zero Ω hΩ_comp hΩ_sub hΩ_cont))
        (setIntegral_nonneg hK.isClosed.measurableSet fun _ _ ↦ sq_nonneg _)
    have hae_K : (fun θ ↦ ‖B_lim θ‖ ^ 2) =ᵐ[μ_Pl.restrict K] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hΩ_int_on.mono_set hK_sub_Ω)).mp hK_int_zero
    have hfalse : ∀ᵐ _ : Θ ∂(μ_Pl.restrict K), False := by
      filter_upwards [hae_K, ae_restrict_of_ae hB'_ae,
        ae_restrict_mem hK.isClosed.measurableSet] with θ hsq hmk hθK
      change ‖B_lim θ‖ ^ 2 = 0 at hsq
      rw [hmk] at hsq
      exact (hKA hθK).1.2 (mem_singleton_iff.mpr (sq_eq_zero_iff.mp hsq))
    have hrest0 := ae_iff.mp hfalse
    simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hrest0
    exact le_of_eq hrest0
  have hE_null : μ_Pl E_pos = 0 := by
    have hunion : E_pos = ⋃ n : ℕ, A n := by
      simp only [A, ← Set.inter_iUnion, iUnion_compactCovering, Set.inter_univ]
    rw [hunion]; exact measure_iUnion_null hA_null
  have hnot_E : ∀ᵐ θ ∂μ_Pl, θ ∉ E_pos := by
    rw [ae_iff]
    have heq : {θ : Θ | ¬ θ ∉ E_pos} = E_pos := by ext θ; simp
    rwa [heq]
  filter_upwards [hB'_ae, hnot_E] with θ hmk hnot hnot_temp
  rw [hmk]
  by_contra hne
  exact hnot ⟨⟨mem_univ θ, hnot_temp⟩, fun h0 ↦ hne (norm_eq_zero.mp (mem_singleton_iff.mp h0))⟩

/-- **Generic Bessel–Whittaker Tempered Plancherel Support**: if `B_lim θ = 0` for `μ_Pl`-a.e.
`θ ∉ Θ_temp` and `B_lim` is nonzero everywhere on `Set.univ \ Θ_temp` (generic Whittaker support),
then `μ_Pl (Set.univ \ Θ_temp) = 0`. -/
theorem plancherel_nonTempered_compl_eq_zero_of_generic_bessel {Θ : Type*}
    [MeasurableSpace Θ] {μ_Pl : Measure Θ} {B_lim : Θ → ℂ} {Θ_temp : Set Θ}
    (hae_zero : ∀ᵐ θ ∂μ_Pl, θ ∉ Θ_temp → B_lim θ = 0)
    (hgeneric : ∀ θ : Θ, θ ∉ Θ_temp → B_lim θ ≠ 0) :
    μ_Pl (Set.univ \ Θ_temp) = 0 := by
  have hae_mem : ∀ᵐ θ ∂μ_Pl, θ ∈ Θ_temp := by
    filter_upwards [hae_zero] with θ h0
    by_contra hnot
    exact hgeneric θ hnot (h0 hnot)
  rw [ae_iff] at hae_mem
  have hcompl : Set.univ \ Θ_temp = {θ : Θ | θ ∉ Θ_temp} := by
    ext θ; simp only [Set.mem_sdiff, mem_univ, true_and, Set.mem_ofPred_eq]
  rwa [hcompl]

/-- **Product-Place Tempered Plancherel Support**: if `μ₁ (Set.univ \ Θ_temp₁) = 0` and
`μ₂ (Set.univ \ Θ_temp₂) = 0` with `[SFinite μ₂]`, then
`(μ₁.prod μ₂) (Set.univ \ (Θ_temp₁ ×ˢ Θ_temp₂)) = 0`. -/
theorem prod_nonTempered_compl_eq_zero {Θ₁ Θ₂ : Type*}
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] {μ₁ : Measure Θ₁} {μ₂ : Measure Θ₂} [SFinite μ₂]
    {Θ_temp₁ : Set Θ₁} {Θ_temp₂ : Set Θ₂}
    (h₁ : μ₁ (Set.univ \ Θ_temp₁) = 0) (h₂ : μ₂ (Set.univ \ Θ_temp₂) = 0) :
    (μ₁.prod μ₂) (Set.univ \ (Θ_temp₁ ×ˢ Θ_temp₂)) = 0 := by
  have hsub : Set.univ \ (Θ_temp₁ ×ˢ Θ_temp₂) ⊆
      ((Set.univ \ Θ_temp₁) ×ˢ (Set.univ : Set Θ₂)) ∪
        ((Set.univ : Set Θ₁) ×ˢ (Set.univ \ Θ_temp₂)) := by
    rintro ⟨θ₁, θ₂⟩ ⟨_, hnot⟩
    by_cases hθ₁ : θ₁ ∈ Θ_temp₁
    · exact Or.inr ⟨mem_univ θ₁, mem_univ θ₂, fun hθ₂ ↦ hnot ⟨hθ₁, hθ₂⟩⟩
    · exact Or.inl ⟨⟨mem_univ θ₁, hθ₁⟩, mem_univ θ₂⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [Measure.prod_prod, h₁, zero_mul]
  · rw [Measure.prod_prod, h₂, mul_zero]

/-- **Lossless Product-Place Tempered Integral Restriction**: under
`prod_nonTempered_compl_eq_zero`, integrating `Φ : Θ₁ × Θ₂ → E` over `Θ₁ × Θ₂` restricts without
loss to `Θ_temp₁ ×ˢ Θ_temp₂`. -/
theorem setIntegral_prod_tempered_eq_integral {Θ₁ Θ₂ E : Type*}
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ₁ : Measure Θ₁} {μ₂ : Measure Θ₂} [SFinite μ₂] {Θ_temp₁ : Set Θ₁} {Θ_temp₂ : Set Θ₂}
    (h₁ : μ₁ (Set.univ \ Θ_temp₁) = 0) (h₂ : μ₂ (Set.univ \ Θ_temp₂) = 0) (Φ : Θ₁ × Θ₂ → E) :
    (∫ p in Θ_temp₁ ×ˢ Θ_temp₂, Φ p ∂(μ₁.prod μ₂)) = ∫ p, Φ p ∂(μ₁.prod μ₂) :=
  setIntegral_tempered_eq_integral (prod_nonTempered_compl_eq_zero h₁ h₂) Φ

/-- Helper finding a compact continuity set of nonzero real measure whenever `μ Set.univ ≠ 0`. -/
private theorem exists_compact_isContinuitySet_measureReal_ne_zero {Θ : Type*}
    [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ] [SecondCountableTopology Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] (μ : Measure Θ)
    [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop] (hne : μ Set.univ ≠ 0) :
    ∃ Ω : Set Θ, IsCompact Ω ∧ IsContinuitySet μ Ω ∧ μ.real Ω ≠ 0 := by
  by_contra hnone; push Not at hnone
  have hzero : μ (Set.univ \ (∅ : Set Θ)) = 0 :=
    plancherel_nonTempered_compl_eq_zero_of_continuitySet_vanishing μ isClosed_empty
      fun Ω hΩ_c _ hΩ_cont ↦
        (measureReal_eq_zero_iff (h := hΩ_c.measure_lt_top.ne)).mp (hnone Ω hΩ_c hΩ_cont)
  rw [Set.sdiff_empty] at hzero; exact hne hzero

/-- **Multi-Place Sauvageot–Whittaker Tempered Concentration**: using `BernsteinSmoothTransfer`, if
a sequence of two-place spectral measures `ν : ℕ → Measure (Θ₁ × Θ₂)` converges on a factorizable
transform `tensor : 𝒜₁ →ₗ[ℝ] 𝒜₂ →ₗ[ℝ] 𝒜₁₂` to `μ₁.prod μ₂` and `(ν n).real (Ω₁ ×ˢ Ω₂) → 0`
whenever `Ω₁ ×ˢ Ω₂` is a compact product continuity set disjoint from `Θ_temp₁ ×ˢ Θ_temp₂`, then
`(μ₁.prod μ₂) (Set.univ \ (Θ_temp₁ ×ˢ Θ_temp₂)) = 0`. -/
theorem sauvageot_prod_nonTempered_compl_eq_zero {𝒜₁ 𝒜₂ 𝒜₁₂ Θ₁ Θ₂ : Type*}
    [AddCommGroup 𝒜₁] [Module ℝ 𝒜₁] [AddCommGroup 𝒜₂] [Module ℝ 𝒜₂]
    [AddCommGroup 𝒜₁₂] [Module ℝ 𝒜₁₂]
    [TopologicalSpace Θ₁] [T2Space Θ₁] [LocallyCompactSpace Θ₁] [SecondCountableTopology Θ₁]
    [MeasurableSpace Θ₁] [BorelSpace Θ₁]
    [TopologicalSpace Θ₂] [T2Space Θ₂] [LocallyCompactSpace Θ₂] [SecondCountableTopology Θ₂]
    [MeasurableSpace Θ₂] [BorelSpace Θ₂]
    {tensor : 𝒜₁ →ₗ[ℝ] 𝒜₂ →ₗ[ℝ] 𝒜₁₂} {transform₁ : 𝒜₁ →ₗ[ℝ] (Θ₁ → ℝ)}
    {transform₂ : 𝒜₂ →ₗ[ℝ] (Θ₂ → ℝ)} {transform₁₂ : 𝒜₁₂ →ₗ[ℝ] (Θ₁ × Θ₂ → ℝ)}
    (hfac : IsFactorizableTransform tensor transform₁ transform₂ transform₁₂)
    {μ₁ : Measure Θ₁} {μ₂ : Measure Θ₂} [SFinite μ₁] [SFinite μ₂]
    [IsFiniteMeasureOnCompacts μ₁] [μ₁.OuterRegular] [μ₁.InnerRegularCompactLTTop]
    [IsFiniteMeasureOnCompacts μ₂] [μ₂.OuterRegular] [μ₂.InnerRegularCompactLTTop]
    (hdense₁ : IsSandwichDense transform₁ μ₁) (hdense₂ : IsSandwichDense transform₂ μ₂)
    {ν : ℕ → Measure (Θ₁ × Θ₂)}
    (hint : ∀ f : 𝒜₁₂, Integrable (transform₁₂ f) (μ₁.prod μ₂) →
      ∀ᶠ n in atTop, Integrable (transform₁₂ f) (ν n))
    (htrace : ∀ f : 𝒜₁₂, Integrable (transform₁₂ f) (μ₁.prod μ₂) →
      Tendsto (fun n ↦ ∫ p, transform₁₂ f p ∂(ν n)) atTop
        (𝓝 (∫ p, transform₁₂ f p ∂(μ₁.prod μ₂))))
    {Θ_temp₁ : Set Θ₁} (h_closed₁ : IsClosed Θ_temp₁)
    {Θ_temp₂ : Set Θ₂} (h_closed₂ : IsClosed Θ_temp₂)
    (hvanish : ∀ (Ω₁ : Set Θ₁) (Ω₂ : Set Θ₂),
      IsCompact Ω₁ → IsContinuitySet μ₁ Ω₁ → IsCompact Ω₂ → IsContinuitySet μ₂ Ω₂ →
      Ω₁ ×ˢ Ω₂ ⊆ Set.univ \ (Θ_temp₁ ×ˢ Θ_temp₂) →
      Tendsto (fun n ↦ (ν n).real (Ω₁ ×ˢ Ω₂)) atTop (𝓝 0)) :
    (μ₁.prod μ₂) (Set.univ \ (Θ_temp₁ ×ˢ Θ_temp₂)) = 0 := by
  have hprod_zero : ∀ (Ω₁ : Set Θ₁) (Ω₂ : Set Θ₂),
      IsCompact Ω₁ → IsContinuitySet μ₁ Ω₁ → IsCompact Ω₂ → IsContinuitySet μ₂ Ω₂ →
      Ω₁ ×ˢ Ω₂ ⊆ Set.univ \ (Θ_temp₁ ×ˢ Θ_temp₂) → μ₁.real Ω₁ * μ₂.real Ω₂ = 0 :=
    fun Ω₁ Ω₂ hΩ₁_c hΩ₁_cont hΩ₂_c hΩ₂_cont hsub ↦ tendsto_nhds_unique
      (sauvageot_tendsto_prod_measureReal_of_isContinuitySet hfac hdense₁ hdense₂
        hΩ₁_c.isClosed.measurableSet (by rw [hΩ₁_c.isClosed.closure_eq]; exact hΩ₁_c) hΩ₁_cont
        hΩ₂_c.isClosed.measurableSet (by rw [hΩ₂_c.isClosed.closure_eq]; exact hΩ₂_c) hΩ₂_cont
        hint htrace)
      (hvanish Ω₁ Ω₂ hΩ₁_c hΩ₁_cont hΩ₂_c hΩ₂_cont hsub)
  have hsub_univ : Set.univ \ (Θ_temp₁ ×ˢ Θ_temp₂) ⊆ (Set.univ : Set Θ₁) ×ˢ Set.univ :=
    fun p _ ↦ ⟨mem_univ p.1, mem_univ p.2⟩
  by_cases hμ₂_univ : μ₂ Set.univ = 0
  · refine measure_mono_null hsub_univ (by rw [Measure.prod_prod, hμ₂_univ, mul_zero])
  · by_cases hμ₁_univ : μ₁ Set.univ = 0
    · refine measure_mono_null hsub_univ (by rw [Measure.prod_prod, hμ₁_univ, zero_mul])
    · obtain ⟨Ω₂₀, hΩ₂₀_c, hΩ₂₀_cont, hΩ₂₀_ne⟩ :=
        exists_compact_isContinuitySet_measureReal_ne_zero μ₂ hμ₂_univ
      obtain ⟨Ω₁₀, hΩ₁₀_c, hΩ₁₀_cont, hΩ₁₀_ne⟩ :=
        exists_compact_isContinuitySet_measureReal_ne_zero μ₁ hμ₁_univ
      have h₁_null : μ₁ (Set.univ \ Θ_temp₁) = 0 :=
        plancherel_nonTempered_compl_eq_zero_of_continuitySet_vanishing μ₁ h_closed₁
          fun Ω₁ hΩ₁_c hΩ₁_sub hΩ₁_cont ↦
            (measureReal_eq_zero_iff (h := hΩ₁_c.measure_lt_top.ne)).mp
              ((mul_eq_zero.mp (hprod_zero Ω₁ Ω₂₀ hΩ₁_c hΩ₁_cont hΩ₂₀_c hΩ₂₀_cont
                fun p hp ↦ ⟨mem_univ p, fun hm ↦ (hΩ₁_sub hp.1).2 hm.1⟩)).resolve_right hΩ₂₀_ne)
      have h₂_null : μ₂ (Set.univ \ Θ_temp₂) = 0 :=
        plancherel_nonTempered_compl_eq_zero_of_continuitySet_vanishing μ₂ h_closed₂
          fun Ω₂ hΩ₂_c hΩ₂_sub hΩ₂_cont ↦
            (measureReal_eq_zero_iff (h := hΩ₂_c.measure_lt_top.ne)).mp
              ((mul_eq_zero.mp (hprod_zero Ω₁₀ Ω₂ hΩ₁₀_c hΩ₁₀_cont hΩ₂_c hΩ₂_cont
                fun p hp ↦ ⟨mem_univ p, fun hm ↦ (hΩ₂_sub hp.2).2 hm.2⟩)).resolve_left hΩ₁₀_ne)
      exact prod_nonTempered_compl_eq_zero h₁_null h₂_null

end TemperedPlancherelSupportAndRestriction

/-! ### 3. Discrete Atom / Cuspidal Isolation and Non-Tempered Atom Exclusion -/

section DiscreteAtomAndCuspidalIsolation

/-- In a `T₁` topological space, every isolated singleton `{θ₀}` (`IsOpen {θ₀}`) is clopen. -/
private theorem isClopen_singleton_of_isOpen {Θ : Type*} [TopologicalSpace Θ] [T1Space Θ]
    {θ₀ : Θ} (h_open : IsOpen ({θ₀} : Set Θ)) :
    IsClopen ({θ₀} : Set Θ) :=
  ⟨isClosed_singleton, h_open⟩

/-- Every isolated singleton `{θ₀}` in a `T₁` space has empty topological frontier. -/
theorem frontier_singleton_of_isOpen {Θ : Type*} [TopologicalSpace Θ] [T1Space Θ]
    {θ₀ : Θ} (h_open : IsOpen ({θ₀} : Set Θ)) :
    frontier ({θ₀} : Set Θ) = ∅ := by
  rw [frontier, isClosed_singleton.closure_eq, h_open.interior_eq, Set.sdiff_self]

/-- **Automatic Continuity-Set Property of Isolated Atoms**: in a `T₁` space, every isolated point
`θ₀ ∈ Θ` (`IsOpen {θ₀}`) defines a `μ`-continuity set `{θ₀}` for every measure `μ`. -/
theorem isContinuitySet_singleton_of_isOpen {Θ : Type*} [TopologicalSpace Θ] [T1Space Θ]
    [MeasurableSpace Θ] (μ : Measure Θ) {θ₀ : Θ} (h_open : IsOpen ({θ₀} : Set Θ)) :
    IsContinuitySet μ ({θ₀} : Set Θ) :=
  isContinuitySet_of_isClopen μ (isClopen_singleton_of_isOpen h_open)

/-- Single-atom evaluation of the squared Bessel–Whittaker period integral:
`∫_{θ ∈ {θ₀}} ‖B θ‖² dν = ‖B θ₀‖² * ν.real {θ₀}`. -/
private theorem setIntegral_singleton_besselNormSq {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (ν : Measure Θ) (B : Θ → ℂ) (θ₀ : Θ) :
    (∫ θ in ({θ₀} : Set Θ), ‖B θ‖ ^ 2 ∂ν) = ‖B θ₀‖ ^ 2 * ν.real {θ₀} := by
  rw [integral_singleton (fun θ ↦ ‖B θ‖ ^ 2) θ₀, smul_eq_mul, mul_comm]

/-- Single-atom evaluation of `besselSpectralMeasure ν B`:
`(besselSpectralMeasure ν B).real {θ₀} = ‖B θ₀‖² * ν.real {θ₀}`. -/
theorem besselSpectralMeasure_singleton_real {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (ν : Measure Θ) {B : Θ → ℂ}
    (hB : Measurable (besselPeriodWeight B)) (θ₀ : Θ) :
    (besselSpectralMeasure ν B).real {θ₀} = ‖B θ₀‖ ^ 2 * ν.real {θ₀} := by
  rw [measureReal_besselSpectralMeasure ν hB (measurableSet_singleton θ₀),
    setIntegral_singleton_besselNormSq]

/-- **Sauvageot–Bessel Discrete / Cuspidal Atom Isolation Theorem**: if `θ₀ ∈ Θ` is an isolated
point (`IsOpen {θ₀}`) of a locally compact Hausdorff Borel unitary dual `(Θ, μ_Pl)`, then under
Sauvageot sandwich density and bounded limiting amplitude `B_lim`, the single-atom Bessel–Whittaker
spectral mass converges to `‖B_lim θ₀‖² * μ_Pl.real {θ₀}`. -/
theorem sauvageot_bessel_isolated_atom_limit {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ_Pl : Measure Θ}
    [IsFiniteMeasureOnCompacts μ_Pl] [μ_Pl.OuterRegular] [μ_Pl.InnerRegularCompactLTTop]
    (hdense : IsSandwichDense transform μ_Pl)
    {μ_spec : ℕ → Measure Θ} {B : ℕ → Θ → ℂ}
    (hB : ∀ n : ℕ, AEStronglyMeasurable (fun θ ↦ ‖B n θ‖ ^ 2) (μ_spec n))
    {B_lim : Θ → ℂ} (hB_lim : AEStronglyMeasurable B_lim μ_Pl)
    {M : ℝ} (hB_lim_bdd : ∀ θ : Θ, ‖B_lim θ‖ ≤ M)
    {I_geom : ℕ → 𝒜 → ℝ}
    (hrtf : ∀ (n : ℕ) (f : 𝒜), I_geom n f = ∫ θ, transform f θ * ‖B n θ‖ ^ 2 ∂(μ_spec n))
    (hint : ∀ f : 𝒜, Integrable (transform f) μ_Pl →
      ∀ᶠ n in atTop, Integrable (fun θ ↦ transform f θ * ‖B n θ‖ ^ 2) (μ_spec n))
    (hlim : ∀ f : 𝒜, Integrable (transform f) μ_Pl →
      Tendsto (fun n ↦ I_geom n f) atTop (𝓝 (∫ θ, transform f θ * ‖B_lim θ‖ ^ 2 ∂μ_Pl)))
    {θ₀ : Θ} (h_open : IsOpen ({θ₀} : Set Θ)) :
    Tendsto (fun n ↦ ∫ θ in ({θ₀} : Set Θ), ‖B n θ‖ ^ 2 ∂(μ_spec n)) atTop
      (𝓝 (‖B_lim θ₀‖ ^ 2 * μ_Pl.real {θ₀})) := by
  have hcl_comp : IsCompact (closure ({θ₀} : Set Θ)) := by
    rw [isClosed_singleton.closure_eq]; exact isCompact_singleton
  have h_iso := sauvageot_bessel_period_isolation_of_bounded hdense hB hB_lim hB_lim_bdd hrtf
    hint hlim (measurableSet_singleton θ₀) hcl_comp
    (isContinuitySet_singleton_of_isOpen μ_Pl h_open) (w := (1 : Θ → ℝ)) continuous_const
  have hlhs : (fun n ↦ ∫ θ in ({θ₀} : Set Θ), (1 : Θ → ℝ) θ * ‖B n θ‖ ^ 2 ∂(μ_spec n)) =
      fun n ↦ ∫ θ in ({θ₀} : Set Θ), ‖B n θ‖ ^ 2 ∂(μ_spec n) := by
    ext n; simp only [Pi.one_apply, one_mul]
  have hrhs : (∫ θ in ({θ₀} : Set Θ), (1 : Θ → ℝ) θ * ‖B_lim θ‖ ^ 2 ∂μ_Pl) =
      ‖B_lim θ₀‖ ^ 2 * μ_Pl.real {θ₀} := by
    simp only [Pi.one_apply, one_mul, setIntegral_singleton_besselNormSq]
  rwa [hlhs, hrhs] at h_iso

/-- Normalized unit-amplitude specialization of `sauvageot_bessel_isolated_atom_limit`: when
`I_geom n f → ∫ transform f dμ_Pl`, an isolated atom `IsOpen {θ₀}` satisfies
`∫_{θ ∈ {θ₀}} ‖B n θ‖² d(μ_spec n) → μ_Pl.real {θ₀}`. -/
theorem sauvageot_bessel_isolated_atom_measureReal {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ_Pl : Measure Θ}
    [IsFiniteMeasureOnCompacts μ_Pl] [μ_Pl.OuterRegular] [μ_Pl.InnerRegularCompactLTTop]
    (hdense : IsSandwichDense transform μ_Pl)
    {μ_spec : ℕ → Measure Θ} {B : ℕ → Θ → ℂ}
    (hB : ∀ n : ℕ, Measurable (besselPeriodWeight (B n)))
    {I_geom : ℕ → 𝒜 → ℝ}
    (hrtf : ∀ (n : ℕ) (f : 𝒜), I_geom n f = ∫ θ, transform f θ * ‖B n θ‖ ^ 2 ∂(μ_spec n))
    (hint : ∀ f : 𝒜, Integrable (transform f) μ_Pl →
      ∀ᶠ n in atTop, Integrable (fun θ ↦ transform f θ * ‖B n θ‖ ^ 2) (μ_spec n))
    (hlim : ∀ f : 𝒜, Integrable (transform f) μ_Pl →
      Tendsto (fun n ↦ I_geom n f) atTop (𝓝 (∫ θ, transform f θ ∂μ_Pl)))
    {θ₀ : Θ} (h_open : IsOpen ({θ₀} : Set Θ)) :
    Tendsto (fun n ↦ ∫ θ in ({θ₀} : Set Θ), ‖B n θ‖ ^ 2 ∂(μ_spec n)) atTop
      (𝓝 (μ_Pl.real {θ₀})) := by
  have hcl_comp : IsCompact (closure ({θ₀} : Set Θ)) := by
    rw [isClosed_singleton.closure_eq]; exact isCompact_singleton
  exact sauvageot_bessel_spectral_isolation hdense hB hrtf hint hlim
    (measurableSet_singleton θ₀) hcl_comp (isContinuitySet_singleton_of_isOpen μ_Pl h_open)

/-- **Temperedness of Generic Isolated Atoms**: if `θ₀ ∈ Θ` is an isolated spectral atom
(`IsOpen {θ₀}`, `0 < μ_Pl {θ₀}`) with non-vanishing limiting Bessel–Whittaker period
(`0 < ‖B_lim θ₀‖`), and asymptotic Bessel–Whittaker windows vanish on non-tempered isolated atoms,
then `θ₀ ∈ Θ_temp`. -/
theorem mem_tempered_of_isolated_atom_bessel_pos {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ_Pl : Measure Θ}
    [IsFiniteMeasureOnCompacts μ_Pl] [μ_Pl.OuterRegular] [μ_Pl.InnerRegularCompactLTTop]
    (hdense : IsSandwichDense transform μ_Pl)
    {μ_spec : ℕ → Measure Θ} {B : ℕ → Θ → ℂ}
    (hB : ∀ n : ℕ, AEStronglyMeasurable (fun θ ↦ ‖B n θ‖ ^ 2) (μ_spec n))
    {B_lim : Θ → ℂ} (hB_lim : AEStronglyMeasurable B_lim μ_Pl)
    {M : ℝ} (hB_lim_bdd : ∀ θ : Θ, ‖B_lim θ‖ ≤ M)
    {I_geom : ℕ → 𝒜 → ℝ}
    (hrtf : ∀ (n : ℕ) (f : 𝒜), I_geom n f = ∫ θ, transform f θ * ‖B n θ‖ ^ 2 ∂(μ_spec n))
    (hint : ∀ f : 𝒜, Integrable (transform f) μ_Pl →
      ∀ᶠ n in atTop, Integrable (fun θ ↦ transform f θ * ‖B n θ‖ ^ 2) (μ_spec n))
    (hlim : ∀ f : 𝒜, Integrable (transform f) μ_Pl →
      Tendsto (fun n ↦ I_geom n f) atTop (𝓝 (∫ θ, transform f θ * ‖B_lim θ‖ ^ 2 ∂μ_Pl)))
    {Θ_temp : Set Θ} {θ₀ : Θ} (h_open : IsOpen ({θ₀} : Set Θ))
    (hatom_pos : 0 < μ_Pl {θ₀}) (hbessel_pos : 0 < ‖B_lim θ₀‖)
    (hvanish : θ₀ ∉ Θ_temp →
      Tendsto (fun n ↦ ∫ θ in ({θ₀} : Set Θ), ‖B n θ‖ ^ 2 ∂(μ_spec n)) atTop (𝓝 0)) :
    θ₀ ∈ Θ_temp := by
  by_contra hnot_temp
  have heq_zero : ‖B_lim θ₀‖ ^ 2 * μ_Pl.real {θ₀} = 0 :=
    tendsto_nhds_unique (sauvageot_bessel_isolated_atom_limit hdense hB hB_lim hB_lim_bdd
      hrtf hint hlim h_open) (hvanish hnot_temp)
  have hμ_pos : 0 < μ_Pl.real {θ₀} :=
    ENNReal.toReal_pos hatom_pos.ne' isCompact_singleton.measure_lt_top.ne
  have hprod_pos : 0 < ‖B_lim θ₀‖ ^ 2 * μ_Pl.real {θ₀} := mul_pos (pow_pos hbessel_pos 2) hμ_pos
  linarith [heq_zero, hprod_pos]

/-- **General Point-Mass Temperedness Criterion** (including embedded eigenvalues without openness
of `{θ₀}`): if `B_lim θ = 0` for `μ_Pl`-almost every `θ ∉ Θ_temp`, then every spectral atom
`θ₀ ∈ Θ` with `0 < μ_Pl {θ₀}` and `B_lim θ₀ ≠ 0` lies in `Θ_temp`. -/
theorem mem_tempered_of_atom_pos_of_bessel_ne_zero {Θ : Type*} [MeasurableSpace Θ]
    {μ_Pl : Measure Θ} {B_lim : Θ → ℂ} {Θ_temp : Set Θ}
    (hae_zero : ∀ᵐ θ ∂μ_Pl, θ ∉ Θ_temp → B_lim θ = 0)
    {θ₀ : Θ} (hatom_pos : 0 < μ_Pl {θ₀}) (hbessel_ne : B_lim θ₀ ≠ 0) :
    θ₀ ∈ Θ_temp := by
  by_contra hnot_temp
  have hsub : ({θ₀} : Set Θ) ⊆ {θ : Θ | ¬ (θ ∉ Θ_temp → B_lim θ = 0)} := by
    intro θ hθ himp
    rw [mem_singleton_iff.mp hθ] at himp
    exact hbessel_ne (himp hnot_temp)
  exact hatom_pos.ne' (measure_mono_null hsub (ae_iff.mp hae_zero))

end DiscreteAtomAndCuspidalIsolation

/-! ### 4. Concrete `GL₂` Whittaker–Kuznetsov Bruhat Cell Realization -/

section GL2WhittakerKuznetsovBruhatCells

/-- For any finite commutative ring `R`, `unipotentUpperSubgroup R ≤ GL₂(R)` has cardinality
`Fintype.card R`. -/
theorem card_unipotentUpperSubgroup (R : Type*) [CommRing R] [Fintype R] :
    Fintype.card (unipotentUpperSubgroup R) = Fintype.card R :=
  (Fintype.card_congr (unipotentUpperEquiv R)).symm

/-- Over any commutative ring `R`, the long Weyl element `weylLongGL2 R ∈ GL₂(R)` is character-
compatible (`IsRelevantCell`) for all unitary characters `ψ₁, ψ₂` of `unipotentUpperSubgroup R`. -/
theorem isRelevantCell_weylLongGL2 (R : Type*) [CommRing R]
    (ψ₁ ψ₂ : unipotentUpperSubgroup R →* Circle) :
    IsRelevantCell ψ₁ ψ₂ (weylLongGL2 R) :=
  (isRegularCell_weylLongGL2 R).isRelevantCell ψ₁ ψ₂

/-- Closed-form Whittaker orbital integral evaluation along the regular long Weyl double coset
`N(R) (weylLongGL2 R) N(R)` over any finite commutative ring `R`. -/
theorem whittakerOrbitalIntegral_weylLongGL2_single {R : Type*} [CommRing R] [Fintype R]
    [DecidableEq R] (ψ₁ ψ₂ : unipotentUpperSubgroup R →* Circle)
    (u₁ u₂ : unipotentUpperSubgroup R) (c : ℂ) :
    relativeOrbitalIntegral ψ₁ ψ₂ (weylLongGL2 R)
      (Pi.single ((u₁ : Matrix.GeneralLinearGroup (Fin 2) R)⁻¹ * weylLongGL2 R * (u₂ : _)) c) =
      c * (ψ₁ u₁ : ℂ) * star (ψ₂ u₂ : ℂ) :=
  relativeOrbitalIntegral_regular_single ψ₁ ψ₂ (isRegularCell_weylLongGL2 R) u₁ u₂ c

/-- Explicit non-vanishing regular Weyl-cell Whittaker orbital integral `J_w(δ_w) = 1` on
`GL₂(R)` for every finite commutative ring `R` and all unitary characters `ψ₁, ψ₂` on `N(R)`. -/
theorem whittakerOrbitalIntegral_weylLongGL2_self {R : Type*} [CommRing R] [Fintype R]
    [DecidableEq R] (ψ₁ ψ₂ : unipotentUpperSubgroup R →* Circle) :
    relativeOrbitalIntegral ψ₁ ψ₂ (weylLongGL2 R) (Pi.single (weylLongGL2 R) 1) = 1 :=
  relativeOrbitalIntegral_regular_single_self ψ₁ ψ₂ (isRegularCell_weylLongGL2 R)

/-- **Identity-Cell Whittaker Incompatibility on `GL₂(R)`**: for distinct additive characters
`ψ₁ ≠ ψ₂` on `unipotentUpperSubgroup R`, the identity Bruhat cell `1 ∈ GL₂(R)` is irrelevant and
`relativeOrbitalIntegral ψ₁ ψ₂ 1 f = 0` for every test function `f : GL₂(R) → ℂ`. -/
theorem whittakerOrbitalIntegral_unipotent_identity_of_ne_char {R : Type*} [CommRing R]
    [Fintype R] {ψ₁ ψ₂ : unipotentUpperSubgroup R →* Circle} (hne : ψ₁ ≠ ψ₂) :
    ¬ IsRelevantCell ψ₁ ψ₂ (1 : Matrix.GeneralLinearGroup (Fin 2) R) ∧
      ∀ f : Matrix.GeneralLinearGroup (Fin 2) R → ℂ,
        relativeOrbitalIntegral ψ₁ ψ₂ (1 : Matrix.GeneralLinearGroup (Fin 2) R) f = 0 := by
  have h := not_exists_nonzero_orbital_identity_of_ne_char hne
  exact ⟨h.1, fun f ↦ Classical.byContradiction fun hne0 ↦ h.2 ⟨f, hne0⟩⟩

/-- Explicit matrix-entry characterization of membership in `unipotentUpperSubgroup R`:
`g ∈ N(R)` if and only if `g₀₀ = 1`, `g₁₀ = 0`, and `g₁₁ = 1`. -/
theorem mem_unipotentUpperSubgroup_iff {R : Type*} [CommRing R]
    {g : Matrix.GeneralLinearGroup (Fin 2) R} :
    g ∈ unipotentUpperSubgroup R ↔ g.val 0 0 = 1 ∧ g.val 1 0 = 0 ∧ g.val 1 1 = 1 := by
  refine ⟨fun ⟨_, h⟩ ↦ h ▸ ⟨rfl, rfl, rfl⟩, fun ⟨h00, h10, h11⟩ ↦
    ⟨Multiplicative.ofAdd (g.val 0 1), Units.ext (Matrix.ext fun i j ↦ ?_)⟩⟩
  fin_cases i <;> fin_cases j
  exacts [h00.symm, rfl, h10.symm, h11.symm]

/-- Upper-triangular shear matrix `[[1, x], [0, 1]] ∈ GL₂(R)`, realized directly via
`unipotentUpperHom R`. -/
def shearUpperGL2 {R : Type*} [CommRing R] (x : R) : Matrix.GeneralLinearGroup (Fin 2) R :=
  unipotentUpperHom R (Multiplicative.ofAdd x)

@[simp] private lemma shearUpperGL2_val_00 {R : Type*} [CommRing R] (x : R) :
    (shearUpperGL2 x).val 0 0 = 1 := rfl

@[simp] private lemma shearUpperGL2_val_01 {R : Type*} [CommRing R] (x : R) :
    (shearUpperGL2 x).val 0 1 = x := rfl

@[simp] private lemma shearUpperGL2_val_10 {R : Type*} [CommRing R] (x : R) :
    (shearUpperGL2 x).val 1 0 = 0 := rfl

@[simp] private lemma shearUpperGL2_val_11 {R : Type*} [CommRing R] (x : R) :
    (shearUpperGL2 x).val 1 1 = 1 := rfl

/-- The zero upper shear `[[1, 0], [0, 1]]` is the identity in `GL₂(R)`. -/
@[simp]
theorem shearUpperGL2_zero (R : Type*) [CommRing R] : shearUpperGL2 (0 : R) = 1 := by
  simp [shearUpperGL2]

/-- Upper-triangular shear matrices multiply additively: `s(x) * s(y) = s(x + y)`. -/
@[simp]
theorem shearUpperGL2_mul {R : Type*} [CommRing R] (x y : R) :
    shearUpperGL2 x * shearUpperGL2 y = shearUpperGL2 (x + y) := by
  rw [shearUpperGL2, shearUpperGL2, shearUpperGL2, ofAdd_add, map_mul]

/-- Canonical group isomorphism `Multiplicative R ≃* unipotentUpperSubgroup R` sending
`x ↦ [[1, x], [0, 1]]`. -/
def unipotentUpperMulEquiv (R : Type*) [CommRing R] :
    Multiplicative R ≃* unipotentUpperSubgroup R where
  toFun x := ⟨unipotentUpperHom R x, ⟨x, rfl⟩⟩
  invFun h := Multiplicative.ofAdd (h.1.val 0 1)
  left_inv x := ofAdd_toAdd x
  right_inv := by
    rintro ⟨_, ⟨y, rfl⟩⟩; exact Subtype.ext (congrArg (unipotentUpperHom R) (ofAdd_toAdd y))
  map_mul' x y := Subtype.ext (map_mul (unipotentUpperHom R) x y)

@[simp] private lemma coe_unipotentUpperMulEquiv {R : Type*} [CommRing R] (x : Multiplicative R) :
    ((unipotentUpperMulEquiv R x : unipotentUpperSubgroup R) :
      Matrix.GeneralLinearGroup (Fin 2) R) = shearUpperGL2 (Multiplicative.toAdd x) := by
  change unipotentUpperHom R x = unipotentUpperHom R (Multiplicative.ofAdd (Multiplicative.toAdd x))
  rw [ofAdd_toAdd]

/-- The symplectic long Weyl element `w₀ = [[0, -1], [1, 0]] ∈ GL₂(R)` of determinant `+1`. -/
def weylSymplecticGL2 (R : Type*) [CommRing R] : Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
  inv := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Diagonal Kloosterman torus element `diag(a, d) = [[a, 0], [0, d]] ∈ GL₂(R)` for `a, d ∈ Rˣ`. -/
def diagGL2 {R : Type*} [CommRing R] (a d : Rˣ) : Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (a : R) else if i = 1 ∧ j = 1 then (d : R) else 0
  inv := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then ((a⁻¹ : Rˣ) : R) else if i = 1 ∧ j = 1 then ((d⁻¹ : Rˣ) : R) else 0
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- The unit diagonal torus element `diag(1, 1)` is the identity in `GL₂(R)`. -/
@[simp]
theorem diagGL2_one (R : Type*) [CommRing R] : diagGL2 (1 : Rˣ) (1 : Rˣ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL2]

/-- A unitary character `ψ : unipotentUpperSubgroup R →* Circle` is **generic** (non-degenerate)
if `ψ [[1, x], [0, 1]] ≠ 1` for some `x ∈ R`. -/
def IsGenericUnipotentChar {R : Type*} [CommRing R]
    (ψ : unipotentUpperSubgroup R →* Circle) : Prop :=
  ∃ x : R, ψ (unipotentUpperMulEquiv R (Multiplicative.ofAdd x)) ≠ 1

/-- Canonical Jacquet–Shalika characterization (Jacquet–Shalika 1981, §1):
`IsGenericUnipotentChar ψ ↔ ψ ≠ 1`. -/
@[simp]
theorem isGenericUnipotentChar_iff_ne_one {R : Type*} [CommRing R]
    {ψ : unipotentUpperSubgroup R →* Circle} :
    IsGenericUnipotentChar ψ ↔ ψ ≠ 1 := by
  refine ⟨fun ⟨_, hx⟩ h ↦ hx (h ▸ rfl), fun hne ↦ ?_⟩
  by_contra hall
  refine hne (MonoidHom.ext fun u ↦ ?_)
  obtain ⟨mx, rfl⟩ := (unipotentUpperMulEquiv R).surjective u
  exact Classical.byContradiction fun hu ↦ hall ⟨Multiplicative.toAdd mx, by simpa using hu⟩

/-- **Symplectic Weyl Commutation Rigidity**: over every commutative ring `R`,
`[[1, x], [0, 1]] * [[0, -1], [1, 0]] = [[0, -1], [1, 0]] * [[1, y], [0, 1]] ↔ x = 0 ∧ y = 0`. -/
theorem shearUpperGL2_comm_weylSymplecticGL2_iff {R : Type*} [CommRing R] {x y : R} :
    (shearUpperGL2 x).val * (weylSymplecticGL2 R).val =
      (weylSymplecticGL2 R).val * (shearUpperGL2 y).val ↔ x = 0 ∧ y = 0 := by
  refine ⟨fun heq ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ by subst hx hy; simp⟩
  · simpa [weylSymplecticGL2, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun heq 0) 0
  · simpa [weylSymplecticGL2, Matrix.mul_apply, Fin.sum_univ_two] using
      (congrFun (congrFun heq 1) 1).symm

/-- **Kloosterman Weyl-Torus Regularity**: over any commutative ring `R` and torus units
`a, d ∈ Rˣ`, `weylSymplecticGL2 R * diagGL2 a d` defines a regular unipotent Bruhat cell. -/
theorem isRegularCell_weylSymplecticGL2_diagGL2 {R : Type*} [CommRing R] (a d : Rˣ) :
    IsRegularCell (unipotentUpperSubgroup R) (unipotentUpperSubgroup R)
      (weylSymplecticGL2 R * diagGL2 a d) := by
  rw [isRegularCell_iff]; intro h₁ h₂ hcomm
  obtain ⟨x, rfl⟩ := (unipotentUpperMulEquiv R).surjective h₁
  obtain ⟨y, rfl⟩ := (unipotentUpperMulEquiv R).surjective h₂
  have hmat := congrArg Units.val hcomm
  have hxa : Multiplicative.toAdd x * (a : R) = 0 := by
    simpa [weylSymplecticGL2, diagGL2, Matrix.mul_apply, Fin.sum_univ_two] using
      congrFun (congrFun hmat 0) 0
  have hay : (a : R) * Multiplicative.toAdd y = 0 := by
    simpa [weylSymplecticGL2, diagGL2, Matrix.mul_apply, Fin.sum_univ_two] using
      (congrFun (congrFun hmat 1) 1).symm
  have hx0 : Multiplicative.toAdd x = 0 := by
    simpa [mul_assoc, Units.mul_inv] using congrArg (· * ((a⁻¹ : Rˣ) : R)) hxa
  have hy0 : Multiplicative.toAdd y = 0 := by
    simpa [← mul_assoc, Units.inv_mul] using congrArg (((a⁻¹ : Rˣ) : R) * ·) hay
  rw [Multiplicative.toAdd.injective (hx0.trans toAdd_one.symm),
    Multiplicative.toAdd.injective (hy0.trans toAdd_one.symm)]
  exact ⟨map_one _, map_one _⟩

/-- `weylSymplecticGL2 R` is a regular unipotent Bruhat cell over every commutative ring `R`. -/
theorem isRegularCell_weylSymplecticGL2 (R : Type*) [CommRing R] :
    IsRegularCell (unipotentUpperSubgroup R) (unipotentUpperSubgroup R) (weylSymplecticGL2 R) := by
  simpa using isRegularCell_weylSymplecticGL2_diagGL2 (1 : Rˣ) (1 : Rˣ)

/-- Every Kloosterman Weyl–torus representative `w = weylSymplecticGL2 R * diagGL2 a d` over a
finite commutative ring `R` has non-vanishing Whittaker orbital integral `J_w(δ_w) = 1`. -/
theorem whittakerOrbitalIntegral_weylSymplecticGL2_diagGL2_self {R : Type*} [CommRing R]
    [Fintype R] [DecidableEq R] (ψ₁ ψ₂ : unipotentUpperSubgroup R →* Circle) (a d : Rˣ) :
    relativeOrbitalIntegral ψ₁ ψ₂ (weylSymplecticGL2 R * diagGL2 a d)
      (Pi.single (weylSymplecticGL2 R * diagGL2 a d) 1) = 1 :=
  relativeOrbitalIntegral_regular_single_self ψ₁ ψ₂ (isRegularCell_weylSymplecticGL2_diagGL2 a d)

private theorem det_two_ne_zero {F : Type*} [Field F] (g : Matrix.GeneralLinearGroup (Fin 2) F) :
    g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 ≠ 0 := by
  have hmul : g.val * g.inv = 1 := g.val_inv
  have e00 : g.val 0 0 * g.inv 0 0 + g.val 0 1 * g.inv 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul 0) 0
  have e01 : g.val 0 0 * g.inv 0 1 + g.val 0 1 * g.inv 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul 0) 1
  have e10 : g.val 1 0 * g.inv 0 0 + g.val 1 1 * g.inv 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul 1) 0
  have e11 : g.val 1 0 * g.inv 0 1 + g.val 1 1 * g.inv 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul 1) 1
  intro hzero
  have hprod : (g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0) *
      (g.inv 0 0 * g.inv 1 1 - g.inv 0 1 * g.inv 1 0) = 1 :=
    calc (g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0) *
          (g.inv 0 0 * g.inv 1 1 - g.inv 0 1 * g.inv 1 0)
        = (g.val 0 0 * g.inv 0 0 + g.val 0 1 * g.inv 1 0) *
            (g.val 1 0 * g.inv 0 1 + g.val 1 1 * g.inv 1 1) -
          (g.val 0 0 * g.inv 0 1 + g.val 0 1 * g.inv 1 1) *
            (g.val 1 0 * g.inv 0 0 + g.val 1 1 * g.inv 1 0) := by ring
      _ = 1 * 1 - 0 * 0 := by rw [e00, e11, e01, e10]
      _ = 1 := by ring
  rw [hzero, zero_mul] at hprod; exact zero_ne_one hprod

/-- **Exact Characterization of Regular Unipotent Cells in `GL₂(F)`**: over any field `F`,
`IsRegularCell (unipotentUpperSubgroup F) (unipotentUpperSubgroup F) g ↔ g.val 1 0 ≠ 0`. -/
theorem isRegularCell_unipotentUpperSubgroup_iff {F : Type*} [Field F]
    {g : Matrix.GeneralLinearGroup (Fin 2) F} :
    IsRegularCell (unipotentUpperSubgroup F) (unipotentUpperSubgroup F) g ↔ g.val 1 0 ≠ 0 := by
  rw [isRegularCell_iff]; constructor
  · intro hreg h10_zero
    have hdet := det_two_ne_zero g; rw [h10_zero, mul_zero, sub_zero] at hdet
    have hd_ne : g.val 1 1 ≠ 0 := right_ne_zero_of_mul hdet
    let h₁ := unipotentUpperMulEquiv F (Multiplicative.ofAdd (g.val 0 0 * (g.val 1 1)⁻¹))
    let h₂ := unipotentUpperMulEquiv F (Multiplicative.ofAdd (1 : F))
    have hcomm : (h₁ : Matrix.GeneralLinearGroup (Fin 2) F) * g =
        g * (h₂ : Matrix.GeneralLinearGroup (Fin 2) F) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [h₁, h₂, Matrix.mul_apply, Fin.sum_univ_two, h10_zero, mul_assoc,
          inv_mul_cancel₀ hd_ne, add_comm]
    have h01 := congrFun (congrFun
      (congrArg (fun u : unipotentUpperSubgroup F ↦ u.1.val) (hreg h₁ h₂ hcomm).2) 0) 1
    simp [h₂] at h01
  · intro h10_ne h₁ h₂ hcomm
    obtain ⟨x, rfl⟩ := (unipotentUpperMulEquiv F).surjective h₁
    obtain ⟨y, rfl⟩ := (unipotentUpperMulEquiv F).surjective h₂
    have hmat := congrArg Units.val hcomm
    have hx_mul : Multiplicative.toAdd x * g.val 1 0 = 0 := add_left_cancel
      ((by simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmat 0) 0 :
        g.val 0 0 + _ = g.val 0 0).trans (add_zero _).symm)
    have hy_mul : g.val 1 0 * Multiplicative.toAdd y = 0 := add_right_cancel
      ((by simpa [Matrix.mul_apply, Fin.sum_univ_two] using (congrFun (congrFun hmat 1) 1).symm :
        _ + g.val 1 1 = g.val 1 1).trans (zero_add _).symm)
    rw [Multiplicative.toAdd.injective
        (((mul_eq_zero.mp hx_mul).resolve_right h10_ne).trans toAdd_one.symm),
      Multiplicative.toAdd.injective
        (((mul_eq_zero.mp hy_mul).resolve_left h10_ne).trans toAdd_one.symm)]
    exact ⟨map_one _, map_one _⟩

/-- **Full Bruhat–Kloosterman Decomposition of `GL₂(F)`**: over any field `F`, every `g ∈ GL₂(F)`
lies either in `N(F) T(F)` (`g.val 1 0 = 0`) or in `N(F) w₀ T(F) N(F)` (`g.val 1 0 ≠ 0`). -/
theorem bruhat_kloosterman_decomposition_gl2 {F : Type*} [Field F]
    (g : Matrix.GeneralLinearGroup (Fin 2) F) :
    (g.val 1 0 = 0 ∧ ∃ (x : F) (a d : Fˣ), g = shearUpperGL2 x * diagGL2 a d) ∨
      (g.val 1 0 ≠ 0 ∧ ∃ (x y : F) (a d : Fˣ),
        g = shearUpperGL2 x * (weylSymplecticGL2 F * diagGL2 a d) * shearUpperGL2 y) := by
  have hdet := det_two_ne_zero g
  by_cases h10 : g.val 1 0 = 0
  · have hdet' : g.val 0 0 * g.val 1 1 ≠ 0 := by rwa [h10, mul_zero, sub_zero] at hdet
    have hd_ne : g.val 1 1 ≠ 0 := right_ne_zero_of_mul hdet'
    refine Or.inl ⟨h10, g.val 0 1 * (g.val 1 1)⁻¹,
      Units.mk0 (g.val 0 0) (left_ne_zero_of_mul hdet'), Units.mk0 (g.val 1 1) hd_ne, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagGL2, Matrix.mul_apply, h10, inv_mul_cancel_right₀ hd_ne]
  · let a : Fˣ := Units.mk0 (g.val 1 0) h10
    let x : F := g.val 0 0 * (g.val 1 0)⁻¹; let y : F := (g.val 1 0)⁻¹ * g.val 1 1
    have hd_ne : x * (a : F) * y - g.val 0 1 ≠ 0 := by
      rw [show x * (a : F) * y - g.val 0 1 =
        (g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0) * (g.val 1 0)⁻¹ by
        simp only [x, y, a, Units.val_mk0]; field_simp [h10]]
      exact mul_ne_zero hdet (inv_ne_zero h10)
    refine Or.inr ⟨h10, x, y, a, Units.mk0 (x * (a : F) * y - g.val 0 1) hd_ne, ?_⟩
    dsimp only [a, x, y]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [weylSymplecticGL2, diagGL2, Matrix.mul_apply, Fin.sum_univ_two,
        inv_mul_cancel_right₀ h10, mul_inv_cancel_left₀ h10]

/-- **Borel Center-Collapse Theorem for Kuznetsov–Whittaker Relevant Cells**: over any field `F` and
any generic character `ψ : unipotentUpperSubgroup F →* Circle` (`IsGenericUnipotentChar ψ`, i.e.
`ψ ≠ 1`), `diagGL2 a d` is `(ψ, ψ)`-relevant if and only if `a = d`. -/
theorem isRelevantCell_diagGL2_iff_eq_of_generic {F : Type*} [Field F]
    {ψ : unipotentUpperSubgroup F →* Circle} (hgen : IsGenericUnipotentChar ψ)
    (a d : Fˣ) :
    IsRelevantCell ψ ψ (diagGL2 a d) ↔ a = d := by
  rw [isRelevantCell_iff]
  constructor
  · intro hrel
    by_contra hne
    obtain ⟨x₀, hx₀⟩ := hgen
    let c : F := (a : F) * (d : F)⁻¹ - 1
    have hc_ne : c ≠ 0 := sub_ne_zero.mpr fun hc1 ↦ hne <| Units.ext <| by
      simpa [hc1] using (inv_mul_cancel_right₀ d.ne_zero (a : F)).symm
    let y : F := c⁻¹ * x₀; let x : F := y + x₀
    let h₁ := unipotentUpperMulEquiv F (Multiplicative.ofAdd x)
    let h₂ := unipotentUpperMulEquiv F (Multiplicative.ofAdd y)
    have hxd : x * (d : F) = (a : F) * y := by
      have hcy : c * y = x₀ := mul_inv_cancel_left₀ hc_ne x₀
      have hc1 : 1 + c = (a : F) * (d : F)⁻¹ := by simp [c]
      calc x * (d : F) = y * ((1 + c) * (d : F)) := by dsimp only [x]; rw [← hcy]; ring
        _ = (a : F) * y := by rw [hc1, inv_mul_cancel_right₀ d.ne_zero (a : F), mul_comm]
    have hcomm : (h₁ : Matrix.GeneralLinearGroup (Fin 2) F) * diagGL2 a d =
        diagGL2 a d * (h₂ : Matrix.GeneralLinearGroup (Fin 2) F) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h₁, h₂, diagGL2, Matrix.mul_apply, hxd]
    have hmul : h₁ = h₂ * unipotentUpperMulEquiv F (Multiplicative.ofAdd x₀) := by
      dsimp only [h₁, h₂, x]; rw [ofAdd_add, map_mul]
    have hψeq := hrel h₁ h₂ hcomm; rw [hmul, map_mul] at hψeq
    exact hx₀ (mul_left_cancel (hψeq.trans (mul_one (ψ h₂)).symm))
  · rintro rfl h₁ h₂ hcomm
    obtain ⟨x, rfl⟩ := (unipotentUpperMulEquiv F).surjective h₁
    obtain ⟨y, rfl⟩ := (unipotentUpperMulEquiv F).surjective h₂
    have hmat := congrArg Units.val hcomm
    have hxy_mul : Multiplicative.toAdd x * (a : F) = (a : F) * Multiplicative.toAdd y := by
      simpa [diagGL2, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmat 0) 1
    have hxy : Multiplicative.toAdd x = Multiplicative.toAdd y :=
      mul_right_cancel₀ a.ne_zero (hxy_mul.trans (mul_comm _ _))
    rw [Multiplicative.toAdd.injective hxy]

/-- Over a finite field `F` with a generic character `ψ` on `unipotentUpperSubgroup F`, every
off-central torus element `diagGL2 a d` (`a ≠ d`) has vanishing Whittaker orbital integral. -/
theorem whittakerOrbitalIntegral_diagGL2_eq_zero_of_ne {F : Type*} [Field F] [Fintype F]
    {ψ : unipotentUpperSubgroup F →* Circle} (hgen : IsGenericUnipotentChar ψ)
    {a d : Fˣ} (hne : a ≠ d) (f : Matrix.GeneralLinearGroup (Fin 2) F → ℂ) :
    relativeOrbitalIntegral ψ ψ (diagGL2 a d) f = 0 := by
  have hnot_rel : ¬ IsRelevantCell ψ ψ (diagGL2 a d) := by
    rwa [isRelevantCell_diagGL2_iff_eq_of_generic hgen a d]
  exact relativeOrbitalIntegral_eq_zero_of_incompatible (not_isRelevantCell_iff.mp hnot_rel) f

/-- Unconditional `ψ ≠ 1` formulation of `isRelevantCell_diagGL2_iff_eq_of_generic`. -/
theorem isRelevantCell_diagGL2_iff_eq_of_ne_one {F : Type*} [Field F]
    {ψ : unipotentUpperSubgroup F →* Circle} (hψ : ψ ≠ 1) (a d : Fˣ) :
    IsRelevantCell ψ ψ (diagGL2 a d) ↔ a = d :=
  isRelevantCell_diagGL2_iff_eq_of_generic (isGenericUnipotentChar_iff_ne_one.mpr hψ) a d

end GL2WhittakerKuznetsovBruhatCells

/-! ### 5. Concrete `GL₂(𝔽_{2^k})`, `GL₂(𝔽₃)`, and Spectral Realizations, and Sharpness -/

section ConcreteRealizationsAndSharpness

private noncomputable def charTwoLinearChar {F : Type*} [Field F] (ℓ : F →+ ZMod 2) :
    unipotentUpperSubgroup F →* Circle :=
  MonoidHom.comp
    { toFun := fun x ↦ (-1 : Circle) ^ (ℓ (Multiplicative.toAdd x)).val
      map_one' := by simp [toAdd_one]
      map_mul' := fun x y ↦ by
        have hmod : ∀ n : ℕ, (-1 : Circle) ^ (n % 2) = (-1 : Circle) ^ n := fun n ↦ by
          have hsq : (-1 : Circle) ^ 2 = 1 := by rw [sq, neg_mul_neg, one_mul]
          conv_rhs => rw [← Nat.div_add_mod n 2]; rw [pow_add, pow_mul, hsq, one_pow, one_mul]
        rw [toAdd_mul, map_add, ZMod.val_add, hmod, pow_add] }
    (unipotentUpperMulEquiv F).symm.toMonoidHom

private theorem exists_char_two_linearChar (F : Type*) [Field F] [CharP F 2] :
    ∃ ℓ : F →+ ZMod 2, IsGenericUnipotentChar (charTwoLinearChar ℓ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Module (ZMod 2) F := RingHom.toModule (ZMod.castHom dvd_rfl F)
  let b := Module.Basis.ofVectorSpace (ZMod 2) F
  have hrepr_ne : b.repr (1 : F) ≠ 0 := fun h0 ↦
    one_ne_zero (b.repr.injective (h0.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ : ∃ i, b.repr (1 : F) i ≠ 0 := by
    by_contra hall
    exact hrepr_ne (Finsupp.ext fun j ↦ Classical.byContradiction fun hj ↦ hall ⟨j, hj⟩)
  let ℓ : F →+ ZMod 2 := (b.coord i).toAddMonoidHom
  refine ⟨ℓ, isGenericUnipotentChar_iff_ne_one.mpr fun heq ↦ ?_⟩
  have hval : charTwoLinearChar ℓ (unipotentUpperMulEquiv F (Multiplicative.ofAdd (1 : F))) = 1 :=
    heq ▸ rfl
  have hℓ1 : (ℓ 1).val = 1 := by
    have := ZMod.val_lt (b.repr 1 i)
    have : (b.repr 1 i).val ≠ 0 := fun hv ↦ hi (ZMod.val_injective 2 hv)
    change (b.repr 1 i).val = 1; omega
  have happ : charTwoLinearChar ℓ (unipotentUpperMulEquiv F (Multiplicative.ofAdd (1 : F))) =
      (-1 : Circle) ^ (ℓ 1).val := by simp [charTwoLinearChar]
  rw [happ, hℓ1, pow_one] at hval
  have hcoe : ((-1 : Circle) : ℂ) = 1 := congrArg Subtype.val hval
  norm_num at hcoe

/-- Every characteristic-`2` field `F` admits a generic unitary character on `N(F)`. -/
theorem exists_isGenericUnipotentChar_of_char_two (F : Type*) [Field F] [CharP F 2] :
    ∃ ψ : unipotentUpperSubgroup F →* Circle, IsGenericUnipotentChar ψ :=
  let ⟨ℓ, h⟩ := exists_char_two_linearChar F; ⟨charTwoLinearChar ℓ, h⟩

/-- **Non-Prime Characteristic-`2` Finite Field Kloosterman–Bruhat Dichotomy**: over every finite
characteristic-`2` field `F` with `2 < Fintype.card F` (such as `𝔽₄`), there exists a generic
character `ψ` with non-trivial additive kernel and `a ≠ 1` in `Fˣ` such that `diagGL2 a 1` has
vanishing Whittaker orbital integrals while `weylSymplecticGL2 F` satisfies `J_{w₀}(δ_{w₀}) = 1`. -/
theorem exists_char_two_kloosterman_bruhat_dichotomy (F : Type*) [Field F] [CharP F 2]
    [Fintype F] [DecidableEq F] (hcard : 2 < Fintype.card F) :
    let G := Matrix.GeneralLinearGroup (Fin 2) F
    let N := unipotentUpperSubgroup F; let w₀ := weylSymplecticGL2 F
    ∃ (ψ : N →* Circle) (a : Fˣ),
      IsGenericUnipotentChar ψ ∧
      (∃ x : F, x ≠ 0 ∧ ψ (unipotentUpperMulEquiv F (Multiplicative.ofAdd x)) = 1) ∧
      diagGL2 a 1 ≠ 1 ∧ ¬ IsRegularCell N N (diagGL2 a 1) ∧ ¬ IsRelevantCell ψ ψ (diagGL2 a 1) ∧
      (∀ f : G → ℂ, relativeOrbitalIntegral ψ ψ (diagGL2 a 1) f = 0) ∧
      IsRegularCell N N w₀ ∧ relativeOrbitalIntegral ψ ψ w₀ (Pi.single w₀ 1) = 1 := by
  dsimp only
  obtain ⟨ℓ, hgen⟩ := exists_char_two_linearChar F; let ψ := charTwoLinearChar ℓ
  have hker : ∃ x : F, x ≠ 0 ∧ ψ (unipotentUpperMulEquiv F (Multiplicative.ofAdd x)) = 1 := by
    have hni : ¬ Function.Injective ℓ := fun hinj ↦ by
      have hle := Fintype.card_le_of_injective ℓ hinj; rw [ZMod.card 2] at hle; omega
    obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hni
    exact ⟨x - y, sub_ne_zero.mpr hne, by simp [ψ, charTwoLinearChar, sub_eq_zero.mpr hxy]⟩
  have : Nontrivial Fˣ := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_units]; omega)
  obtain ⟨a, ha_ne⟩ := exists_ne (1 : Fˣ)
  have ht_ne : diagGL2 a 1 ≠ 1 := fun heq ↦ ha_ne <| Units.ext <| by
    have hm : (diagGL2 a 1).val 0 0 = (1 : Matrix.GeneralLinearGroup (Fin 2) F).val 0 0 := by
      rw [heq]
    simpa [diagGL2] using hm
  have hnot_reg : ¬ IsRegularCell (unipotentUpperSubgroup F) (unipotentUpperSubgroup F)
      (diagGL2 a 1) := fun h ↦ (isRegularCell_unipotentUpperSubgroup_iff.mp h) rfl
  have hnot_rel : ¬ IsRelevantCell ψ ψ (diagGL2 a 1) :=
    mt (isRelevantCell_diagGL2_iff_eq_of_generic hgen a 1).mp ha_ne
  have hreg_w := isRegularCell_weylSymplecticGL2 F
  exact ⟨ψ, a, hgen, hker, ht_ne, hnot_reg, hnot_rel,
    fun f ↦ whittakerOrbitalIntegral_diagGL2_eq_zero_of_ne hgen ha_ne f,
    hreg_w, relativeOrbitalIntegral_regular_single_self ψ ψ hreg_w⟩

example : have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let instFin : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
    2 < @Fintype.card (GaloisField 2 2) instFin := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let instFin : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : @Fintype.card (GaloisField 2 2) instFin = 4 := by
    rw [← @Nat.card_eq_fintype_card _ instFin, GaloisField.card 2 2 (by norm_num)]; norm_num
  omega

private noncomputable def cubeRootCircle : Circle where
  val := ⟨-1 / 2, Real.sqrt 3 / 2⟩
  property := by
    change (⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_mk]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    rw [show (-1 / 2 : ℝ) * (-1 / 2) + Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 1 by nlinarith [hsq3],
      Real.sqrt_one]

private lemma cubeRootCircle_cubed : cubeRootCircle ^ 3 = 1 := by
  apply Circle.ext; rw [Circle.coe_pow, Circle.coe_one]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hz2 : (cubeRootCircle : ℂ) ^ 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
    apply Complex.ext <;> simp only [cubeRootCircle, sq, Complex.mul_re, Complex.mul_im] <;>
      nlinarith [hsq3]
  rw [show (cubeRootCircle : ℂ) ^ 3 = (cubeRootCircle : ℂ) ^ 2 * (cubeRootCircle : ℂ) by ring, hz2]
  apply Complex.ext <;>
    simp only [cubeRootCircle, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im] <;>
    nlinarith [hsq3]

/-- Order-3 generic unitary character `ψ₃ : unipotentUpperSubgroup (ZMod 3) →* Circle`. -/
noncomputable def zmod3CubeRootChar : unipotentUpperSubgroup (ZMod 3) →* Circle where
  toFun h := cubeRootCircle ^ (h.1.val 0 1).val
  map_one' := by change cubeRootCircle ^ ((0 : ZMod 3).val) = 1; rw [ZMod.val_zero, pow_zero]
  map_mul' h₁ h₂ := by
    obtain ⟨x, rfl⟩ := (unipotentUpperMulEquiv (ZMod 3)).surjective h₁
    obtain ⟨y, rfl⟩ := (unipotentUpperMulEquiv (ZMod 3)).surjective h₂
    have hmod : ∀ n : ℕ, cubeRootCircle ^ (n % 3) = cubeRootCircle ^ n := fun n ↦ by
      conv_rhs => rw [← Nat.div_add_mod n 3]; rw [pow_add, pow_mul, cubeRootCircle_cubed]; simp
    have h01_mul : (((unipotentUpperMulEquiv (ZMod 3) x *
        unipotentUpperMulEquiv (ZMod 3) y).1).val 0 1) =
        Multiplicative.toAdd x + Multiplicative.toAdd y := by
      rw [← map_mul, coe_unipotentUpperMulEquiv, toAdd_mul, shearUpperGL2_val_01]
    change cubeRootCircle ^ (((unipotentUpperMulEquiv (ZMod 3) x *
      unipotentUpperMulEquiv (ZMod 3) y).1).val 0 1).val = _
    rw [h01_mul, show ((unipotentUpperMulEquiv (ZMod 3) x).1.val 0 1) = Multiplicative.toAdd x by
      simp, show ((unipotentUpperMulEquiv (ZMod 3) y).1.val 0 1) = Multiplicative.toAdd y by simp,
      ZMod.val_add, hmod, pow_add]

/-- **Concrete `GL₂(𝔽₃)` Kloosterman–Bruhat Dichotomy**: over `𝔽₃ = ZMod 3`, `zmod3CubeRootChar`
is generic, `diag(-1, 1) ≠ 1` fails regularity and `(ψ₃, ψ₃)`-relevance with vanishing Whittaker
orbital integrals, and `w₀ = [[0, -1], [1, 0]]` is regular with `J_{w₀}(δ_{w₀}) = 1`. -/
theorem exists_gl2_f3_kloosterman_bruhat_dichotomy :
    let G := Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)
    let N := unipotentUpperSubgroup (ZMod 3); let ψ₃ := zmod3CubeRootChar
    let w₀ := weylSymplecticGL2 (ZMod 3); let t := diagGL2 (-1 : (ZMod 3)ˣ) (1 : (ZMod 3)ˣ)
    t ≠ 1 ∧ IsGenericUnipotentChar ψ₃ ∧ ¬ IsRegularCell N N t ∧ ¬ IsRelevantCell ψ₃ ψ₃ t ∧
      (∀ f : G → ℂ, relativeOrbitalIntegral ψ₃ ψ₃ t f = 0) ∧
      IsRegularCell N N w₀ ∧ relativeOrbitalIntegral ψ₃ ψ₃ w₀ (Pi.single w₀ 1) = 1 := by
  dsimp only
  let N := unipotentUpperSubgroup (ZMod 3); let ψ₃ := zmod3CubeRootChar
  let w₀ := weylSymplecticGL2 (ZMod 3); let t := diagGL2 (-1 : (ZMod 3)ˣ) (1 : (ZMod 3)ˣ)
  have hne_units : (-1 : (ZMod 3)ˣ) ≠ 1 := fun heq ↦ by
    have hval := congrArg (fun u : (ZMod 3)ˣ ↦ (u : ZMod 3).val) heq
    change (2 : ℕ) = 1 at hval; norm_num at hval
  have ht_ne_one : t ≠ 1 := fun heq ↦ hne_units <| Units.ext <| by
    have hm : t.val 0 0 = (1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)).val 0 0 := by rw [heq]
    simpa [t, diagGL2] using hm
  have hgen : IsGenericUnipotentChar ψ₃ := ⟨1, fun heq ↦ by
    have h01 : ((unipotentUpperMulEquiv (ZMod 3)
        (Multiplicative.ofAdd (1 : ZMod 3))).1.val 0 1) = 1 := by
      rw [coe_unipotentUpperMulEquiv, toAdd_ofAdd, shearUpperGL2_val_01]
    change cubeRootCircle ^ _ = 1 at heq
    rw [h01, show (1 : ZMod 3).val = 1 from rfl, pow_one] at heq
    have hre := congrArg Complex.re (congrArg Subtype.val heq)
    simp only [cubeRootCircle] at hre; norm_num at hre⟩
  have hnot_reg : ¬ IsRegularCell N N t := fun h ↦
    (isRegularCell_unipotentUpperSubgroup_iff.mp h) rfl
  have hnot_rel : ¬ IsRelevantCell ψ₃ ψ₃ t :=
    mt (isRelevantCell_diagGL2_iff_eq_of_generic hgen (-1) 1).mp hne_units
  have hreg_w : IsRegularCell N N w₀ := isRegularCell_weylSymplecticGL2 (ZMod 3)
  exact ⟨ht_ne_one, hgen, hnot_reg, hnot_rel,
    fun f ↦ whittakerOrbitalIntegral_diagGL2_eq_zero_of_ne hgen hne_units f,
    hreg_w, relativeOrbitalIntegral_regular_single_self ψ₃ ψ₃ hreg_w⟩

/-- **Concrete Realization of Tempered Plancherel Support and Isolated Atom Recovery**: along a
sequence `μ_spec n` with positive non-tempered mass `(n + 1)⁻¹ > 0`, window vanishing forces
`μ_Pl (Set.univ \ Θ_temp) = 0`, lossless restriction, and single-atom weight recovery `= 9`. -/
theorem exists_tempered_plancherel_and_cuspidal_isolation :
    let Θ_temp : Set Bool := {true}
    let μ_Pl : Measure Bool := Measure.dirac true
    ∃ (μ_spec : ℕ → Measure Bool) (B : ℕ → Bool → ℂ) (B_lim : Bool → ℂ),
      IsClosed Θ_temp ∧ IsOpen ({true} : Set Bool) ∧
      (∀ n : ℕ, 0 < (μ_spec n).real (Set.univ \ Θ_temp)) ∧
      μ_Pl (Set.univ \ Θ_temp) = 0 ∧
      (∀ Φ : Bool → ℝ, (∫ b in Θ_temp, Φ b ∂μ_Pl) = ∫ b, Φ b ∂μ_Pl) ∧
      Tendsto (fun n ↦ ∫ b in ({true} : Set Bool), ‖B n b‖ ^ 2 ∂(μ_spec n)) atTop
        (𝓝 (‖B_lim true‖ ^ 2 * μ_Pl.real {true})) ∧
      ‖B_lim true‖ ^ 2 * μ_Pl.real {true} = 9 := by
  dsimp only
  let Θ_temp : Set Bool := {true}; let μ_Pl : Measure Bool := Measure.dirac true
  let c : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let μ_spec : ℕ → Measure Bool :=
    fun n ↦ Measure.dirac true + ENNReal.ofReal (c n) • Measure.dirac false
  let B_lim : Bool → ℂ := fun b ↦ if b then (3 : ℂ) else (1 : ℂ)
  let B : ℕ → Bool → ℂ := fun _ ↦ B_lim
  have hc_pos : ∀ n : ℕ, 0 < c n := fun n ↦ by positivity
  have hc_lim : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hcompl_eq : Set.univ \ Θ_temp = ({false} : Set Bool) := by ext b; cases b <;> simp [Θ_temp]
  have hB_lim_bdd : ∀ b : Bool, ‖B_lim b‖ ≤ 3 := fun b ↦ by cases b <;> simp [B_lim]
  have hint_dirac : ∀ (g : Bool → ℝ) (b₀ : Bool), Integrable g (Measure.dirac b₀) := fun g _ ↦
    continuous_of_discreteTopology.integrable_of_hasCompactSupport (.of_compactSpace g)
  have hint : ∀ φ : CompactlySupportedContinuousMap Bool ℝ,
      Integrable (compactlySupportedToFun Bool φ) μ_Pl →
      ∀ᶠ n in atTop, Integrable (fun b ↦ compactlySupportedToFun Bool φ b * ‖B n b‖ ^ 2)
        (μ_spec n) := fun _ _ ↦ Eventually.of_forall fun _ ↦ integrable_add_measure.mpr
    ⟨hint_dirac _ true, (hint_dirac _ false).smul_measure ENNReal.ofReal_ne_top⟩
  have hlim : ∀ φ : CompactlySupportedContinuousMap Bool ℝ,
      Integrable (compactlySupportedToFun Bool φ) μ_Pl →
      Tendsto (fun n ↦ ∫ b, compactlySupportedToFun Bool φ b * ‖B n b‖ ^ 2 ∂(μ_spec n)) atTop
        (𝓝 (∫ b, compactlySupportedToFun Bool φ b * ‖B_lim b‖ ^ 2 ∂μ_Pl)) := fun φ _ ↦ by
    have hfun : (fun n ↦ ∫ b, compactlySupportedToFun Bool φ b * ‖B n b‖ ^ 2 ∂(μ_spec n)) =
        fun n ↦ (∫ b, compactlySupportedToFun Bool φ b * ‖B_lim b‖ ^ 2 ∂μ_Pl) +
          c n * (compactlySupportedToFun Bool φ false * ‖B_lim false‖ ^ 2) := funext fun n ↦ by
      dsimp only [μ_spec, B, μ_Pl]
      rw [integral_add_measure (hint_dirac _ true)
          ((hint_dirac _ false).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, ENNReal.toReal_ofReal (hc_pos n).le, smul_eq_mul]
      simp only [integral_dirac]
    rw [hfun]
    simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hc_lim.mul tendsto_const_nhds)
  have h_null : μ_Pl (Set.univ \ Θ_temp) = 0 := by
    rw [hcompl_eq, Measure.dirac_apply' true (measurableSet_singleton false)]
    exact Set.indicator_of_notMem (by simp) 1
  have h_atom_lim := sauvageot_bessel_isolated_atom_limit (isSandwichDense_compactlySupported μ_Pl)
    (fun _ ↦ continuous_of_discreteTopology.aestronglyMeasurable)
    continuous_of_discreteTopology.aestronglyMeasurable hB_lim_bdd (fun _ _ ↦ rfl) hint hlim
    (isOpen_discrete _) (θ₀ := true)
  refine ⟨μ_spec, B, B_lim, isClosed_discrete _, isOpen_discrete _, fun n ↦ ?_, h_null,
    fun Φ ↦ setIntegral_tempered_eq_integral h_null Φ, h_atom_lim, ?_⟩
  · rw [hcompl_eq]
    change 0 < (Measure.dirac true + ENNReal.ofReal (c n) • Measure.dirac false).real {false}
    rw [Measure.real, FunLike.coe_add, Pi.add_apply,
      Measure.dirac_apply' true (measurableSet_singleton false), Set.indicator_of_notMem (by simp),
      zero_add, smul_apply, Measure.dirac_apply_of_mem (mem_singleton false), smul_eq_mul,
      mul_one, ENNReal.toReal_ofReal (hc_pos n).le]
    exact hc_pos n
  · rw [show μ_Pl.real {true} = 1 by
      rw [Measure.real, Measure.dirac_apply_of_mem (mem_singleton true), ENNReal.toReal_one]]
    dsimp only [B_lim]; simp only [ite_true, Complex.norm_ofNat]; norm_num

/-- **Sharpness of Non-Vanishing Bessel–Whittaker Amplitude**: modeling non-generic residual atoms,
there exists an isolated atom `θ₀` with `0 < μ_Pl {θ₀}` whose non-tempered windows vanish
identically, yet `B_lim θ₀ = 0` allows `θ₀ ∉ Θ_temp` and `μ_Pl (Set.univ \ Θ_temp) ≠ 0`. -/
theorem not_forall_mem_tempered_without_bessel_pos :
    let Θ_temp : Set Bool := {true}
    let μ_Pl : Measure Bool := Measure.dirac true + Measure.dirac false
    let B_lim : Bool → ℂ := fun b ↦ if b then 1 else 0
    IsClosed Θ_temp ∧ IsOpen ({false} : Set Bool) ∧ 0 < μ_Pl {false} ∧ B_lim false = 0 ∧
      (∀ Ω : Set Bool, Ω ⊆ Set.univ \ Θ_temp → ∫ b in Ω, ‖B_lim b‖ ^ 2 ∂μ_Pl = 0) ∧
      false ∉ Θ_temp ∧ μ_Pl (Set.univ \ Θ_temp) ≠ 0 := by
  dsimp only
  let Θ_temp : Set Bool := {true}
  let μ_Pl : Measure Bool := Measure.dirac true + Measure.dirac false
  have hfalse_pos : 0 < μ_Pl {false} := by
    rw [FunLike.coe_add, Pi.add_apply, Measure.dirac_apply' true (measurableSet_singleton false),
      Set.indicator_of_notMem (by simp), Measure.dirac_apply_of_mem (mem_singleton false), zero_add]
    exact zero_lt_one
  have hcompl_ne : μ_Pl (Set.univ \ Θ_temp) ≠ 0 := by
    have hsub : ({false} : Set Bool) ⊆ Set.univ \ Θ_temp := fun b hb ↦ by
      rw [mem_singleton_iff.mp hb]; exact ⟨mem_univ false, by simp [Θ_temp]⟩
    exact (hfalse_pos.trans_le (measure_mono hsub)).ne'
  refine ⟨isClosed_discrete _, isOpen_discrete _, hfalse_pos, rfl, fun Ω hΩ ↦ ?_, by simp,
    hcompl_ne⟩
  exact setIntegral_eq_zero_of_forall_eq_zero fun b hb ↦ by
    cases b with | false => simp | true => exact False.elim ((hΩ hb).2 (mem_singleton true))

end ConcreteRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SauvageotPlancherel
