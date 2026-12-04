module

public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_2_2P1.QuotientHaar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Prod

import PaperLib.GroupTheory.ArithmeticLattice.Lattice
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UrysohnsLemma

/-!
# Indentation Functions, Diagonal Indentation Kernels, and Indentation Lifts

Reusable infrastructure for continuous partitions of unity (`H`-indentations) along discrete
subgroups `H` of locally compact topological groups `G`, their existence as strictly positive
functions, the induced diagonal indentation kernel `u₀^Δ`, its shearing identities, and the
diagonal indentation lift of kernels from `(G ⧸ H) × (G ⧸ H)` to `G × G`. All declarations are
proved unconditionally under standard Lean axioms.

## Main declarations

All public declarations live in `namespace MeasureTheory.DiagonalIndentation`:

* `MeasureTheory.DiagonalIndentation.IsIndentation`, `isIndentation_iff`,
  `MeasureTheory.DiagonalIndentation.IsPosIndentation`, `isPosIndentation_iff`:
  continuous nonnegative (respectively strictly positive) functions `u₀ : G → ℝ` whose left
  `H`-translates sum to `1` everywhere.
* `IsIndentation.summable`, `IsIndentation.tsum_eq_one`, `IsIndentation.le_one`,
  `IsIndentation.integrable_haar`, `IsIndentation.integral_haar_eq_one`:
  basic summability, upper-bound, and counting-Haar integral identities for `H`-indentations.
* `exists_isPosIndentation`, `exists_isIndentation`:
  existence of strictly positive `H`-indentations for any discrete subgroup `H` of a
  second-countable locally compact `T₂` topological group `G`.
* `diagIndentation`, `diagIndentation_def`, `IsIndentation.summable_diagIndentation`,
  `IsIndentation.integrable_diagIndentation_haar`, `IsIndentation.integral_diagIndentation_haar_eq`,
  `IsIndentation.continuous_diagIndentation_of_countable`,
  `IsIndentation.continuous_diagIndentation`, `IsIndentation.diagIndentation_nonneg`,
  `IsIndentation.diagIndentation_le_one`, `IsIndentation.diagIndentation_diag_pos`,
  `IsPosIndentation.diagIndentation_pos`, `diagIndentation_mul_left`, `diagIndentation_symm`:
  the diagonal indentation kernel `u₀^Δ(x, y) = ∑' h : H, u₀ (h⁻¹ * x) * u₀ (h⁻¹ * y)`, its
  continuity via Dini's theorem, positivity, diagonal `H`-invariance, and symmetry.
* `IsIndentation.hasSum_diagIndentation_fst`, `IsIndentation.hasSum_diagIndentation_snd`,
  `IsIndentation.hasSum_diagIndentation_left`, `IsIndentation.hasSum_diagIndentation_right`,
  `IsIndentation.integrable_diagIndentation_left_haar`,
  `IsIndentation.integral_diagIndentation_left_haar_eq_one`,
  `IsIndentation.integrable_diagIndentation_right_haar`,
  `IsIndentation.integral_diagIndentation_right_haar_eq_one`:
  shearing sum and counting-Haar integral identities for `diagIndentation`.
* `diagIndentationLift`, `diagIndentationLift_def`, `diagIndentationLift_apply`,
  `diagIndentationLift_complex_apply`, `diagIndentationLift_mul_left_first`,
  `diagIndentationLift_mul_left_second`, `diagIndentationLift_mul_complex`,
  `diagIndentationLift_mul_complex_ae`, `diagIndentationLift_mul_compactlySupported`,
  `diagIndentationLift_congr_ae`, `IsIndentation.measurable_diagIndentationLift`,
  `IsIndentation.aestronglyMeasurable_diagIndentationLift`,
  `IsIndentation.locallyIntegrable_diagIndentationLift`:
  the diagonal indentation lift of quotient kernels from `(G ⧸ H) × (G ⧸ H)` to `G × G`, its
  equivariance and module properties, measurability, and preservation of local integrability.
-/

public section

noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Set TopologicalSpace Topology
open scoped ENNReal NNReal Pointwise CompactlySupported

namespace MeasureTheory.DiagonalIndentation

/-! ### 1. Indentation functions and counting-Haar integration -/

/-- A continuous nonnegative function `u₀ : G → ℝ` is an `H`-indentation if its left translates by
elements of `H` form a partition of unity at every point of `G`. -/
structure IsIndentation {G : Type*} [Group G] [TopologicalSpace G]
    (H : Subgroup G) (u₀ : G → ℝ) : Prop where
  /-- Continuity of the indentation function `u₀`. -/
  continuous : Continuous u₀
  /-- Nonnegativity of `u₀`. -/
  nonneg : ∀ x, 0 ≤ u₀ x
  /-- Left `H`-translates of `u₀` sum to `1` at every point `x : G`. -/
  hasSum_one : ∀ x, HasSum (fun h : H ↦ u₀ ((h : G)⁻¹ * x)) 1

/-- Explicit characterization of `IsIndentation` in terms of its defining properties. -/
theorem isIndentation_iff {G : Type*} [Group G] [TopologicalSpace G]
    (H : Subgroup G) (u₀ : G → ℝ) :
    IsIndentation H u₀ ↔
      Continuous u₀ ∧ (∀ x, 0 ≤ u₀ x) ∧ ∀ x, HasSum (fun h : H ↦ u₀ ((h : G)⁻¹ * x)) 1 := by
  exact ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- A strictly positive `H`-indentation on a topological group `G`. -/
structure IsPosIndentation {G : Type*} [Group G] [TopologicalSpace G]
    (H : Subgroup G) (u₀ : G → ℝ) : Prop extends IsIndentation H u₀ where
  /-- Strict positivity of `u₀` everywhere on `G`. -/
  pos : ∀ x, 0 < u₀ x

/-- Explicit characterization of `IsPosIndentation` in terms of `IsIndentation` and positivity. -/
theorem isPosIndentation_iff {G : Type*} [Group G] [TopologicalSpace G]
    (H : Subgroup G) (u₀ : G → ℝ) :
    IsPosIndentation H u₀ ↔ IsIndentation H u₀ ∧ ∀ x, 0 < u₀ x := by
  exact ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

section BasicAPI

variable {G : Type*} [Group G] [TopologicalSpace G] {H : Subgroup G} {u₀ : G → ℝ}

/-- Helper converting a summable real-valued family on a discrete countable Borel group into
integrability and an integral-to-`tsum` identity for a normalized Haar measure `μH {1} = 1`. -/
private lemma integrable_and_integral_eq_tsum_of_haar_one {K : Type*} [Group K] [Countable K]
    [TopologicalSpace K] [DiscreteTopology K] [MeasurableSpace K] [BorelSpace K]
    (μK : Measure K) [IsHaarMeasure μK] (hμK : μK {(1 : K)} = 1)
    {f : K → ℝ} (hf : Summable fun k ↦ ‖f k‖) :
    Integrable f μK ∧ ∫ k : K, f k ∂μK = ∑' k : K, f k := by
  have hcount : μK = Measure.count := haarMeasure_eq_count_of_singleton_one μK hμK
  rw [hcount]
  have hint : Integrable f Measure.count := integrable_count_iff.mpr hf
  refine ⟨hint, ?_⟩
  rw [integral_countable hint]
  refine tsum_congr fun k ↦ ?_
  rw [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]

/-- For an `H`-indentation `u₀`, the series `h ↦ u₀ (h⁻¹ * x)` is summable at every `x : G`. -/
theorem IsIndentation.summable (hu₀ : IsIndentation H u₀) (x : G) :
    Summable fun h : H ↦ u₀ ((h : G)⁻¹ * x) :=
  (hu₀.hasSum_one x).summable

/-- For an `H`-indentation `u₀`, `∑' h : H, u₀ (h⁻¹ * x) = 1` at every `x : G`. -/
theorem IsIndentation.tsum_eq_one (hu₀ : IsIndentation H u₀) (x : G) :
    ∑' h : H, u₀ ((h : G)⁻¹ * x) = 1 :=
  (hu₀.hasSum_one x).tsum_eq

/-- Every `H`-indentation takes values in `[0, 1]`. -/
theorem IsIndentation.le_one (hu₀ : IsIndentation H u₀) (x : G) : u₀ x ≤ 1 := by
  have h1 : u₀ (((1 : H) : G)⁻¹ * x) ≤ ∑' h : H, u₀ ((h : G)⁻¹ * x) :=
    (hu₀.summable x).le_tsum (1 : H) fun h _ ↦ hu₀.nonneg _
  simpa [hu₀.tsum_eq_one x] using h1

/-- For a discrete countable Borel subgroup `H` with Haar measure `μH` normalized by `μH {1} = 1`,
`h ↦ u₀ (h⁻¹ * x)` is `μH`-integrable for every `H`-indentation `u₀`. -/
theorem IsIndentation.integrable_haar [Countable H] [DiscreteTopology H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [IsHaarMeasure μH]
    (hμH : μH {(1 : H)} = 1) (hu₀ : IsIndentation H u₀) (x : G) :
    Integrable (fun h : H ↦ u₀ ((h : G)⁻¹ * x)) μH := by
  refine (integrable_and_integral_eq_tsum_of_haar_one μH hμH ?_).1
  exact (hu₀.summable x).congr fun h ↦ (Real.norm_of_nonneg (hu₀.nonneg _)).symm

/-- For a discrete countable Borel subgroup `H` with Haar measure `μH` normalized by `μH {1} = 1`,
`∫ h : H, u₀ (h⁻¹ * x) ∂μH = 1` for every `H`-indentation `u₀`. -/
theorem IsIndentation.integral_haar_eq_one [Countable H] [DiscreteTopology H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [IsHaarMeasure μH]
    (hμH : μH {(1 : H)} = 1) (hu₀ : IsIndentation H u₀) (x : G) :
    ∫ h : H, u₀ ((h : G)⁻¹ * x) ∂μH = 1 := by
  have h := (integrable_and_integral_eq_tsum_of_haar_one μH hμH
    ((hu₀.summable x).congr fun h ↦ (Real.norm_of_nonneg (hu₀.nonneg _)).symm)).2
  exact h.trans (hu₀.tsum_eq_one x)

end BasicAPI

/-! ### 2. Existence of strictly positive `H`-indentations -/

section Existence

/-- Every discrete subgroup `H` of a second-countable locally compact `T₂` topological group `G`
admits a strictly positive `H`-indentation `u₀ : G → ℝ`. -/
theorem exists_isPosIndentation {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (H : Subgroup G) [DiscreteTopology H] :
    ∃ u₀ : G → ℝ, IsPosIndentation H u₀ := by
  classical
  let K : CompactExhaustion G := CompactExhaustion.choice G
  have hbump : ∀ n : ℕ, ∃ ψ : C(G, ℝ),
      EqOn ψ 1 (K n) ∧ HasCompactSupport ψ ∧ ∀ x, ψ x ∈ Icc (0 : ℝ) 1 := fun n ↦ by
    obtain ⟨ψ, hψ_one, _, hψ_cpt, hψ_icc⟩ :=
      exists_continuous_one_zero_of_isCompact (K.isCompact n) isClosed_empty (disjoint_empty (K n))
    exact ⟨ψ, hψ_one, hψ_cpt, hψ_icc⟩
  choose ψ hψ_one hψ_cpt hψ_icc using hbump
  let L : ℕ → Set G := fun n ↦ tsupport (ψ n)
  have hL_cpt : ∀ n, IsCompact (L n) := hψ_cpt
  let M : ℕ → ℕ := fun n ↦ Nat.card {h : H | (h : G) ∈ L n * (L n)⁻¹}
  let c : ℕ → ℝ := fun n ↦ ((2 : ℝ) ^ (n + 1) * ((M n : ℝ) + 1))⁻¹
  have hc_pos : ∀ n, 0 < c n := fun n ↦ by
    positivity
  have hgeom : Summable fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ (n + 1) := by
    simpa only [one_div, Function.comp_def] using
      summable_geometric_two.comp_injective Nat.succ_injective
  have hc_le : ∀ n, c n ≤ ((2 : ℝ)⁻¹) ^ (n + 1) := fun n ↦ by
    rw [inv_pow]
    refine inv_anti₀ (by positivity) ?_
    have hM1 : (1 : ℝ) ≤ (M n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (M n)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hM1 (by positivity : (0 : ℝ) ≤ 2 ^ (n + 1))
  have hcM_le : ∀ n, c n * (M n : ℝ) ≤ ((2 : ℝ)⁻¹) ^ (n + 1) := fun n ↦ by
    have hM_nonneg : (0 : ℝ) ≤ (M n : ℝ) := Nat.cast_nonneg _
    dsimp only [c]
    rw [inv_pow, mul_inv, mul_assoc]
    calc
      ((2 : ℝ) ^ (n + 1))⁻¹ * (((M n : ℝ) + 1)⁻¹ * (M n : ℝ))
        ≤ ((2 : ℝ) ^ (n + 1))⁻¹ * 1 := by
          gcongr
          rw [← div_eq_inv_mul, div_le_one (by positivity)]
          linarith
      _ = ((2 : ℝ) ^ (n + 1))⁻¹ := mul_one _
  let g : ℕ → G → ℝ := fun n x ↦ ∑' h : H, ψ n ((h : G)⁻¹ * x)
  have hg_nonneg : ∀ n x, 0 ≤ g n x := fun n x ↦
    tsum_nonneg fun h ↦ (hψ_icc n _).1
  have hg_summable : ∀ n x, Summable fun h : H ↦ ψ n ((h : G)⁻¹ * x) := fun n x ↦ by
    have hfin : {h : H | (h : G)⁻¹ * x ∈ L n}.Finite := by
      have hfin' : {h : H | (h : G) * x ∈ L n}.Finite := finite_mul_mem_of_isCompact H (hL_cpt n) x
      have hpre : {h : H | (h : G)⁻¹ * x ∈ L n} =
          (fun h : H ↦ h⁻¹) ⁻¹' {h : H | (h : G) * x ∈ L n} := by
        ext h
        simp
      rw [hpre]
      exact hfin'.preimage inv_injective.injOn
    refine summable_of_ne_finset_zero (s := hfin.toFinset) fun h hh ↦ ?_
    have hnotL : (h : G)⁻¹ * x ∉ L n := fun hmem ↦ hh (hfin.mem_toFinset.mpr hmem)
    exact image_eq_zero_of_notMem_tsupport hnotL
  have hg_le : ∀ n x, g n x ≤ (M n : ℝ) := fun n x ↦ by
    have hrew : g n x = ∑' h : H, ψ n ((h : G) * x) :=
      ((Equiv.inv H).tsum_eq (fun k : H ↦ ψ n ((k : G)⁻¹ * x))).symm.trans <|
        tsum_congr fun h ↦ by simp
    rw [hrew]
    have hfin : {h : H | (h : G) * x ∈ L n}.Finite := finite_mul_mem_of_isCompact H (hL_cpt n) x
    rw [tsum_eq_sum (s := hfin.toFinset) fun h hh ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hh (hfin.mem_toFinset.mpr hmem)]
    calc
      ∑ h ∈ hfin.toFinset, ψ n ((h : G) * x)
        ≤ ∑ _h ∈ hfin.toFinset, (1 : ℝ) := Finset.sum_le_sum fun h _ ↦ (hψ_icc n _).2
      _ = (hfin.toFinset.card : ℝ) := by simp
      _ = (Nat.card {h : H | (h : G) * x ∈ L n} : ℝ) := by
          rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset hfin.toFinset]
          simp [Set.Finite.coe_toFinset]
      _ ≤ (M n : ℝ) := Nat.cast_le.mpr (card_mul_mem_le_card_inter_mul_inv H (hL_cpt n) x)
  have hg_cont : ∀ n, Continuous (g n) := fun n ↦ by
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨N, hN_cpt, hN_nhds⟩ := exists_compact_mem_nhds x₀
    have hA_fin : {h : H | (h : G) ∈ N * (L n)⁻¹}.Finite :=
      finite_inter_mul_inv_of_isCompact H hN_cpt (hL_cpt n)
    have hloc_cont : Continuous fun x : G ↦ ∑ h ∈ hA_fin.toFinset, ψ n ((h : G)⁻¹ * x) :=
      continuous_finsetSum _ fun h _ ↦ (ψ n).continuous.comp (continuous_const_mul _)
    refine hloc_cont.continuousAt.congr (Filter.mem_of_superset hN_nhds fun x hxN ↦ ?_)
    change (∑ h ∈ hA_fin.toFinset, ψ n ((h : G)⁻¹ * x)) = g n x
    symm
    refine tsum_eq_sum fun h hh ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ hh ?_
    refine hA_fin.mem_toFinset.mpr ⟨x, hxN, ((h : G)⁻¹ * x)⁻¹, inv_mem_inv.mpr hmem, ?_⟩
    simp
  let f : G → ℝ := fun x ↦ ∑' n : ℕ, c n * ψ n x
  have hf_term_bound : ∀ n x, ‖c n * ψ n x‖ ≤ ((2 : ℝ)⁻¹) ^ (n + 1) := fun n x ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (hc_pos n).le (hψ_icc n x).1)]
    calc
      c n * ψ n x ≤ c n * 1 := mul_le_mul_of_nonneg_left (hψ_icc n x).2 (hc_pos n).le
      _ = c n := mul_one _
      _ ≤ ((2 : ℝ)⁻¹) ^ (n + 1) := hc_le n
  have hf_cont : Continuous f :=
    continuous_tsum (fun n ↦ continuous_const.mul (ψ n).continuous) hgeom hf_term_bound
  have hf_summable : ∀ x, Summable fun n : ℕ ↦ c n * ψ n x := fun x ↦
    Summable.of_norm_bounded hgeom fun n ↦ hf_term_bound n x
  have hf_pos : ∀ x, 0 < f x := fun x ↦ by
    have hx_mem : x ∈ ⋃ n, K n := by rw [K.iUnion_eq]; trivial
    obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hx_mem
    have hterm : 0 < c n₀ * ψ n₀ x := by
      rw [hψ_one n₀ hn₀, Pi.one_apply, mul_one]
      exact hc_pos n₀
    exact hterm.trans_le ((hf_summable x).le_tsum n₀ fun n _ ↦
      mul_nonneg (hc_pos n).le (hψ_icc n x).1)
  let S : G → ℝ := fun x ↦ ∑' n : ℕ, c n * g n x
  have hS_term_bound : ∀ n x, ‖c n * g n x‖ ≤ ((2 : ℝ)⁻¹) ^ (n + 1) := fun n x ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (hc_pos n).le (hg_nonneg n x))]
    exact (mul_le_mul_of_nonneg_left (hg_le n x) (hc_pos n).le).trans (hcM_le n)
  have hS_cont : Continuous S :=
    continuous_tsum (fun n ↦ continuous_const.mul (hg_cont n)) hgeom hS_term_bound
  have hS_hasSum : ∀ x, HasSum (fun h : H ↦ f ((h : G)⁻¹ * x)) (S x) := fun x ↦ by
    let a : ℕ × H → ℝ := fun p ↦ c p.1 * ψ p.1 ((p.2 : G)⁻¹ * x)
    have ha_nonneg : 0 ≤ a := fun p ↦ mul_nonneg (hc_pos p.1).le (hψ_icc p.1 _).1
    have ha_row : ∀ n, Summable fun h : H ↦ a (n, h) := fun n ↦
      (hg_summable n x).mul_left (c n)
    have ha_row_sum : ∀ n, (∑' h : H, a (n, h)) = c n * g n x := fun n ↦ by
      dsimp only [a, g]
      exact tsum_mul_left
    have ha_sum_outer : Summable fun n : ℕ ↦ ∑' h : H, a (n, h) := by
      simp_rw [ha_row_sum]
      exact Summable.of_norm_bounded hgeom fun n ↦ hS_term_bound n x
    have ha_prod : Summable a := (summable_prod_of_nonneg ha_nonneg).mpr ⟨ha_row, ha_sum_outer⟩
    have hsum_h : Summable fun h : H ↦ f ((h : G)⁻¹ * x) := ha_prod.prod_symm.prod
    have htsum_eq : (∑' h : H, f ((h : G)⁻¹ * x)) = S x := by
      have hcomm := ha_prod.tsum_comm (f := fun (n : ℕ) (h : H) ↦ a (n, h))
      calc
        (∑' h : H, f ((h : G)⁻¹ * x)) = ∑' (h : H) (n : ℕ), a (n, h) := rfl
        _ = ∑' (n : ℕ) (h : H), a (n, h) := hcomm
        _ = S x := by simp only [S, ha_row_sum]
    exact htsum_eq ▸ hsum_h.hasSum
  have hS_pos : ∀ x, 0 < S x := fun x ↦ by
    have h1 : f (((1 : H) : G)⁻¹ * x) ≤ ∑' h : H, f ((h : G)⁻¹ * x) :=
      (hS_hasSum x).summable.le_tsum (1 : H) fun h _ ↦ (hf_pos _).le
    rw [(hS_hasSum x).tsum_eq] at h1
    simp only [OneMemClass.coe_one, inv_one, one_mul] at h1
    exact (hf_pos x).trans_le h1
  have hS_inv : ∀ (h₀ : H) (x : G), S ((h₀ : G)⁻¹ * x) = S x := fun h₀ x ↦ by
    rw [← (hS_hasSum ((h₀ : G)⁻¹ * x)).tsum_eq, ← (hS_hasSum x).tsum_eq]
    have heq : ∀ h : H,
        f ((h : G)⁻¹ * ((h₀ : G)⁻¹ * x)) = f (((h₀ * h : H) : G)⁻¹ * x) := fun h ↦ by
      congr 1
      simp [mul_assoc]
    simp_rw [heq]
    exact (Equiv.mulLeft h₀).tsum_eq fun k : H ↦ f ((k : G)⁻¹ * x)
  refine ⟨fun x ↦ f x / S x, ⟨⟨hf_cont.div hS_cont fun x ↦ (hS_pos x).ne',
    fun x ↦ div_nonneg (hf_pos x).le (hS_pos x).le, fun x ↦ ?_⟩,
    fun x ↦ div_pos (hf_pos x) (hS_pos x)⟩⟩
  have hcongr : (fun h : H ↦ f ((h : G)⁻¹ * x) / S ((h : G)⁻¹ * x)) =
      fun h : H ↦ f ((h : G)⁻¹ * x) / S x :=
    funext fun h ↦ by rw [hS_inv h x]
  rw [hcongr]
  have hdiv := (hS_hasSum x).div_const (S x)
  rwa [div_self (hS_pos x).ne'] at hdiv

/-- Every discrete subgroup `H` of a second-countable locally compact `T₂` topological group `G`
admits an `H`-indentation `u₀ : G → ℝ`. -/
theorem exists_isIndentation {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (H : Subgroup G) [DiscreteTopology H] :
    ∃ u₀ : G → ℝ, IsIndentation H u₀ :=
  let ⟨u₀, hu₀⟩ := exists_isPosIndentation H
  ⟨u₀, hu₀.toIsIndentation⟩

end Existence

/-! ### 3. Diagonal indentation kernel and shearing identities -/

/-- The diagonal indentation kernel `u₀^Δ(x, y) = ∑' h : H, u₀ (h⁻¹ * x) * u₀ (h⁻¹ * y)` associated
with a subgroup `H` of a group `G` and a function `u₀ : G → ℝ`. -/
def diagIndentation {G : Type*} [Group G] (H : Subgroup G) (u₀ : G → ℝ) (p : G × G) : ℝ :=
  ∑' h : H, u₀ ((h : G)⁻¹ * p.1) * u₀ ((h : G)⁻¹ * p.2)

/-- Definitional unfolding of `MeasureTheory.DiagonalIndentation.diagIndentation`. -/
theorem diagIndentation_def {G : Type*} [Group G] (H : Subgroup G) (u₀ : G → ℝ) (p : G × G) :
    diagIndentation H u₀ p = ∑' h : H, u₀ ((h : G)⁻¹ * p.1) * u₀ ((h : G)⁻¹ * p.2) := by
  rfl

/-- Diagonal left `H`-invariance of `diagIndentation`. -/
theorem diagIndentation_mul_left {G : Type*} [Group G] (H : Subgroup G) (u₀ : G → ℝ)
    (h : H) (x y : G) :
    diagIndentation H u₀ ((h : G) * x, (h : G) * y) = diagIndentation H u₀ (x, y) := by
  rw [diagIndentation_def, diagIndentation_def]
  have heq : ∀ k : H,
      u₀ ((k : G)⁻¹ * ((h : G) * x)) * u₀ ((k : G)⁻¹ * ((h : G) * y)) =
        u₀ (((h⁻¹ * k : H) : G)⁻¹ * x) * u₀ (((h⁻¹ * k : H) : G)⁻¹ * y) := fun k ↦ by
    simp [mul_assoc]
  simp_rw [heq]
  exact (Equiv.mulLeft h⁻¹).tsum_eq fun m : H ↦ u₀ ((m : G)⁻¹ * x) * u₀ ((m : G)⁻¹ * y)

/-- Symmetry of `diagIndentation` in its two arguments. -/
theorem diagIndentation_symm {G : Type*} [Group G] (H : Subgroup G) (u₀ : G → ℝ) (x y : G) :
    diagIndentation H u₀ (x, y) = diagIndentation H u₀ (y, x) := by
  rw [diagIndentation_def, diagIndentation_def]
  exact tsum_congr fun h ↦ mul_comm _ _

section DiagIndentationAPI

variable {G : Type*} [Group G] [TopologicalSpace G] {H : Subgroup G} {u₀ : G → ℝ}

/-- Pointwise summability of the defining series of `diagIndentation H u₀` for any `H`-indentation
`u₀`. -/
theorem IsIndentation.summable_diagIndentation (hu₀ : IsIndentation H u₀) (p : G × G) :
    Summable fun h : H ↦ u₀ ((h : G)⁻¹ * p.1) * u₀ ((h : G)⁻¹ * p.2) := by
  refine Summable.of_nonneg_of_le (fun h ↦ mul_nonneg (hu₀.nonneg _) (hu₀.nonneg _))
    (fun h ↦ ?_) (hu₀.summable p.1)
  calc
    u₀ ((h : G)⁻¹ * p.1) * u₀ ((h : G)⁻¹ * p.2)
      ≤ u₀ ((h : G)⁻¹ * p.1) * 1 := mul_le_mul_of_nonneg_left (hu₀.le_one _) (hu₀.nonneg _)
    _ = u₀ ((h : G)⁻¹ * p.1) := mul_one _

/-- For a discrete countable Borel subgroup `H` with normalized Haar measure `μH {1} = 1`, the
summand `h ↦ u₀ (h⁻¹ * x) * u₀ (h⁻¹ * y)` is `μH`-integrable for every `H`-indentation `u₀`. -/
theorem IsIndentation.integrable_diagIndentation_haar [Countable H] [DiscreteTopology H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [IsHaarMeasure μH]
    (hμH : μH {(1 : H)} = 1) (hu₀ : IsIndentation H u₀) (x y : G) :
    Integrable (fun h : H ↦ u₀ ((h : G)⁻¹ * x) * u₀ ((h : G)⁻¹ * y)) μH := by
  refine (integrable_and_integral_eq_tsum_of_haar_one μH hμH ?_).1
  exact (hu₀.summable_diagIndentation (x, y)).congr fun h ↦
    (Real.norm_of_nonneg (mul_nonneg (hu₀.nonneg _) (hu₀.nonneg _))).symm

/-- For a discrete countable Borel subgroup `H` with normalized Haar measure `μH {1} = 1`, the
Haar integral of `h ↦ u₀ (h⁻¹ * x) * u₀ (h⁻¹ * y)` equals `diagIndentation H u₀ (x, y)`. -/
theorem IsIndentation.integral_diagIndentation_haar_eq [Countable H] [DiscreteTopology H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [IsHaarMeasure μH]
    (hμH : μH {(1 : H)} = 1) (hu₀ : IsIndentation H u₀) (x y : G) :
    ∫ h : H, u₀ ((h : G)⁻¹ * x) * u₀ ((h : G)⁻¹ * y) ∂μH = diagIndentation H u₀ (x, y) := by
  rw [diagIndentation_def]
  exact (integrable_and_integral_eq_tsum_of_haar_one μH hμH
    ((hu₀.summable_diagIndentation (x, y)).congr fun h ↦
      (Real.norm_of_nonneg (mul_nonneg (hu₀.nonneg _) (hu₀.nonneg _))).symm)).2

/-- Nonnegativity of `diagIndentation H u₀`. -/
theorem IsIndentation.diagIndentation_nonneg (hu₀ : IsIndentation H u₀) (p : G × G) :
    0 ≤ diagIndentation H u₀ p := by
  rw [diagIndentation_def]
  exact tsum_nonneg fun _ ↦ mul_nonneg (hu₀.nonneg _) (hu₀.nonneg _)

/-- Upper bound `diagIndentation H u₀ p ≤ 1` for any `H`-indentation `u₀`. -/
theorem IsIndentation.diagIndentation_le_one (hu₀ : IsIndentation H u₀) (p : G × G) :
    diagIndentation H u₀ p ≤ 1 := by
  rw [diagIndentation_def, ← hu₀.tsum_eq_one p.1]
  refine (hu₀.summable_diagIndentation p).tsum_le_tsum (fun h ↦ ?_) (hu₀.summable p.1)
  calc
    u₀ ((h : G)⁻¹ * p.1) * u₀ ((h : G)⁻¹ * p.2)
      ≤ u₀ ((h : G)⁻¹ * p.1) * 1 := mul_le_mul_of_nonneg_left (hu₀.le_one _) (hu₀.nonneg _)
    _ = u₀ ((h : G)⁻¹ * p.1) := mul_one _

/-- Strict positivity of `diagIndentation H u₀` along the diagonal `(x, x)` for any
`H`-indentation `u₀`. -/
theorem IsIndentation.diagIndentation_diag_pos (hu₀ : IsIndentation H u₀) (x : G) :
    0 < diagIndentation H u₀ (x, x) := by
  have hex : ∃ h : H, u₀ ((h : G)⁻¹ * x) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : (∑' h : H, u₀ ((h : G)⁻¹ * x)) = 0 := by simp [hall]
    linarith [hu₀.tsum_eq_one x]
  obtain ⟨h₀, hh₀⟩ := hex
  have hpos : 0 < u₀ ((h₀ : G)⁻¹ * x) := lt_of_le_of_ne (hu₀.nonneg _) hh₀.symm
  have hle : u₀ ((h₀ : G)⁻¹ * x) * u₀ ((h₀ : G)⁻¹ * x) ≤ diagIndentation H u₀ (x, x) :=
    (hu₀.summable_diagIndentation (x, x)).le_tsum h₀ fun _ _ ↦
      mul_nonneg (hu₀.nonneg _) (hu₀.nonneg _)
  exact (mul_pos hpos hpos).trans_le hle

/-- Strict positivity of `diagIndentation H u₀` everywhere on `G × G` for a strictly positive
`H`-indentation `u₀`. -/
theorem IsPosIndentation.diagIndentation_pos (hu₀ : IsPosIndentation H u₀) (p : G × G) :
    0 < diagIndentation H u₀ p := by
  have hle : u₀ (((1 : H) : G)⁻¹ * p.1) * u₀ (((1 : H) : G)⁻¹ * p.2) ≤
      diagIndentation H u₀ p :=
    (hu₀.toIsIndentation.summable_diagIndentation p).le_tsum (1 : H) fun _ _ ↦
      mul_nonneg (hu₀.nonneg _) (hu₀.nonneg _)
  exact (mul_pos (hu₀.pos _) (hu₀.pos _)).trans_le hle

/-- Continuity of `diagIndentation H u₀` on `G × G` for any countable subgroup `H` of a group `G`
with continuous multiplication, proved via Dini's theorem for locally uniform convergence. -/
theorem IsIndentation.continuous_diagIndentation_of_countable [ContinuousMul G] [Countable H]
    (hu₀ : IsIndentation H u₀) : Continuous (diagIndentation H u₀) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat H
  let F : ℕ → Finset H := fun n ↦ (Finset.range n).image e
  have hF_mono : Monotone F := fun m n hmn ↦
    Finset.image_subset_image (Finset.range_mono hmn)
  have hF_tendsto : Tendsto F atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup (fun h ↦ (he h).choose + 1), fun n hn h hs ↦ ?_⟩
    have hlt : (he h).choose < n :=
      (Nat.lt_succ_self _).trans_le ((Finset.le_sup (f := fun h ↦ (he h).choose + 1) hs).trans hn)
    exact Finset.mem_image.mpr ⟨(he h).choose, Finset.mem_range.mpr hlt, (he h).choose_spec⟩
  let S : ℕ → G → ℝ := fun n x ↦ ∑ h ∈ F n, u₀ ((h : G)⁻¹ * x)
  have hS_cont : ∀ n, Continuous (S n) := fun n ↦
    continuous_finsetSum _ fun h _ ↦ hu₀.continuous.comp (continuous_const_mul _)
  have hS_mono : Monotone S := fun m n hmn x ↦
    Finset.sum_le_sum_of_subset_of_nonneg (hF_mono hmn) fun _ _ _ ↦ hu₀.nonneg _
  have hS_tendsto : ∀ x, Tendsto (fun n ↦ S n x) atTop (𝓝 (1 : ℝ)) := fun x ↦
    (hu₀.hasSum_one x).comp hF_tendsto
  have hS_unif : TendstoLocallyUniformly S (fun _ ↦ (1 : ℝ)) atTop :=
    hS_mono.tendstoLocallyUniformly_of_forall_tendsto hS_cont continuous_const hS_tendsto
  let P : ℕ → G × G → ℝ := fun n p ↦
    ∑ h ∈ F n, u₀ ((h : G)⁻¹ * p.1) * u₀ ((h : G)⁻¹ * p.2)
  have hP_cont : ∀ n, Continuous (P n) := fun n ↦
    continuous_finsetSum _ fun h _ ↦
      (hu₀.continuous.comp ((continuous_const_mul _).comp continuous_fst)).mul
        (hu₀.continuous.comp ((continuous_const_mul _).comp continuous_snd))
  have hP_tail : ∀ n (p : G × G),
      dist (diagIndentation H u₀ p) (P n p) ≤ dist (1 : ℝ) (S n p.1) := fun n p ↦ by
    have hsumP := hu₀.summable_diagIndentation p
    have hsumS := hu₀.summable p.1
    have hsplitP := hsumP.sum_add_tsum_compl (s := F n)
    have hsplitS := hsumS.sum_add_tsum_compl (s := F n)
    rw [hu₀.tsum_eq_one p.1] at hsplitS
    have hdiffP : diagIndentation H u₀ p - P n p =
        ∑' h : ↥((F n : Set H)ᶜ), u₀ ((h.1 : G)⁻¹ * p.1) * u₀ ((h.1 : G)⁻¹ * p.2) := by
      rw [diagIndentation_def]
      linarith
    have hdiffS : (1 : ℝ) - S n p.1 = ∑' h : ↥((F n : Set H)ᶜ), u₀ ((h.1 : G)⁻¹ * p.1) := by
      linarith
    have hnonnegP : 0 ≤ diagIndentation H u₀ p - P n p := by
      rw [hdiffP]
      exact tsum_nonneg fun _ ↦ mul_nonneg (hu₀.nonneg _) (hu₀.nonneg _)
    have hnonnegS : 0 ≤ (1 : ℝ) - S n p.1 := by
      rw [hdiffS]
      exact tsum_nonneg fun _ ↦ hu₀.nonneg _
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg hnonnegP, abs_of_nonneg hnonnegS, hdiffP, hdiffS]
    refine (hsumP.subtype _).tsum_le_tsum (fun h ↦ ?_) (hsumS.subtype _)
    calc
      u₀ ((h.1 : G)⁻¹ * p.1) * u₀ ((h.1 : G)⁻¹ * p.2)
        ≤ u₀ ((h.1 : G)⁻¹ * p.1) * 1 := mul_le_mul_of_nonneg_left (hu₀.le_one _) (hu₀.nonneg _)
      _ = u₀ ((h.1 : G)⁻¹ * p.1) := mul_one _
  have hP_unif : TendstoLocallyUniformly P (diagIndentation H u₀) atTop := by
    rw [Metric.tendstoLocallyUniformly_iff] at hS_unif ⊢
    intro ε hε p₀
    obtain ⟨U, hU_nhds, hU_ev⟩ := hS_unif ε hε p₀.1
    refine ⟨U ×ˢ univ, prod_mem_nhds hU_nhds univ_mem, ?_⟩
    filter_upwards [hU_ev] with n hn p hp
    exact (hP_tail n p).trans_lt (hn p.1 hp.1)
  exact hP_unif.continuous (Frequently.of_forall hP_cont)

/-- Continuity of `diagIndentation H u₀` on `G × G` for a discrete subgroup `H` of a
second-countable topological group `G` with continuous multiplication. -/
theorem IsIndentation.continuous_diagIndentation [ContinuousMul G] [SecondCountableTopology G]
    [DiscreteTopology H] (hu₀ : IsIndentation H u₀) :
    Continuous (diagIndentation H u₀) := by
  have : Countable H := H.countable_of_discreteTopology
  exact hu₀.continuous_diagIndentation_of_countable

/-- Two-variable left shearing sum identity for `diagIndentation`: for every `x, y : G`,
`HasSum (fun h : H ↦ diagIndentation H u₀ (h⁻¹ * x, y)) 1`. -/
theorem IsIndentation.hasSum_diagIndentation_fst (hu₀ : IsIndentation H u₀) (x y : G) :
    HasSum (fun h : H ↦ diagIndentation H u₀ ((h : G)⁻¹ * x, y)) 1 := by
  let a : H × H → ℝ := fun p ↦
    u₀ ((p.2 : G)⁻¹ * ((p.1 : G)⁻¹ * x)) * u₀ ((p.2 : G)⁻¹ * y)
  have ha_nonneg : 0 ≤ a := fun p ↦ mul_nonneg (hu₀.nonneg _) (hu₀.nonneg _)
  have ha_col : ∀ k : H, HasSum (fun h : H ↦ a (h, k)) (u₀ ((k : G)⁻¹ * y)) := fun k ↦ by
    have hmul : HasSum (fun m : H ↦ u₀ ((m : G)⁻¹ * x) * u₀ ((k : G)⁻¹ * y))
        (1 * u₀ ((k : G)⁻¹ * y)) := (hu₀.hasSum_one x).mul_right _
    rw [one_mul] at hmul
    have hshift := (Equiv.mulRight k).hasSum_iff.mpr hmul
    refine hshift.congr_fun fun h ↦ ?_
    change u₀ ((k : G)⁻¹ * ((h : G)⁻¹ * x)) * u₀ ((k : G)⁻¹ * y) =
      u₀ (((h * k : H) : G)⁻¹ * x) * u₀ ((k : G)⁻¹ * y)
    simp [mul_assoc]
  have ha_swap_prod : Summable fun p : H × H ↦ a p.swap := by
    refine (summable_prod_of_nonneg fun p ↦ ha_nonneg p.swap).mpr
      ⟨fun k ↦ (ha_col k).summable, ?_⟩
    simp_rw [Prod.swap_prod_mk]
    have htsum : (fun k : H ↦ ∑' h : H, a (h, k)) = fun k : H ↦ u₀ ((k : G)⁻¹ * y) :=
      funext fun k ↦ (ha_col k).tsum_eq
    rw [htsum]
    exact hu₀.summable y
  have ha_prod : Summable a := ha_swap_prod.prod_symm
  have hsum_h : Summable fun h : H ↦ diagIndentation H u₀ ((h : G)⁻¹ * x, y) := ha_prod.prod
  have htsum_eq : (∑' h : H, diagIndentation H u₀ ((h : G)⁻¹ * x, y)) = 1 := by
    have hcomm := ha_prod.tsum_comm (f := fun h k ↦ a (h, k))
    have hinner : (∑' k : H, ∑' h : H, a (h, k)) = 1 := by
      simp_rw [(ha_col _).tsum_eq]
      exact hu₀.tsum_eq_one y
    exact hcomm.symm.trans hinner
  exact htsum_eq ▸ hsum_h.hasSum

/-- Two-variable right shearing sum identity for `diagIndentation`: for every `x, y : G`,
`HasSum (fun h : H ↦ diagIndentation H u₀ (x, h⁻¹ * y)) 1`. -/
theorem IsIndentation.hasSum_diagIndentation_snd (hu₀ : IsIndentation H u₀) (x y : G) :
    HasSum (fun h : H ↦ diagIndentation H u₀ (x, (h : G)⁻¹ * y)) 1 := by
  refine (hu₀.hasSum_diagIndentation_fst y x).congr_fun fun h ↦ ?_
  exact diagIndentation_symm H u₀ x ((h : G)⁻¹ * y)

/-- Left shearing sum identity along the diagonal:
`HasSum (fun h : H ↦ diagIndentation H u₀ (h⁻¹ * x, x)) 1`. -/
theorem IsIndentation.hasSum_diagIndentation_left (hu₀ : IsIndentation H u₀) (x : G) :
    HasSum (fun h : H ↦ diagIndentation H u₀ ((h : G)⁻¹ * x, x)) 1 :=
  hu₀.hasSum_diagIndentation_fst x x

/-- Right shearing sum identity along the diagonal:
`HasSum (fun h : H ↦ diagIndentation H u₀ (x, h⁻¹ * x)) 1`. -/
theorem IsIndentation.hasSum_diagIndentation_right (hu₀ : IsIndentation H u₀) (x : G) :
    HasSum (fun h : H ↦ diagIndentation H u₀ (x, (h : G)⁻¹ * x)) 1 :=
  hu₀.hasSum_diagIndentation_snd x x

/-- Haar integrability of the left-sheared diagonal indentation
`h ↦ diagIndentation H u₀ (h⁻¹ * x, x)` for a normalized Haar measure `μH {1} = 1` on a discrete
countable Borel subgroup `H`. -/
theorem IsIndentation.integrable_diagIndentation_left_haar [Countable H] [DiscreteTopology H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [IsHaarMeasure μH]
    (hμH : μH {(1 : H)} = 1) (hu₀ : IsIndentation H u₀) (x : G) :
    Integrable (fun h : H ↦ diagIndentation H u₀ ((h : G)⁻¹ * x, x)) μH := by
  refine (integrable_and_integral_eq_tsum_of_haar_one μH hμH ?_).1
  exact (hu₀.hasSum_diagIndentation_left x).summable.congr fun h ↦
    (Real.norm_of_nonneg (hu₀.diagIndentation_nonneg _)).symm

/-- Haar integral of the left-sheared diagonal indentation equals `1`. -/
theorem IsIndentation.integral_diagIndentation_left_haar_eq_one [Countable H] [DiscreteTopology H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [IsHaarMeasure μH]
    (hμH : μH {(1 : H)} = 1) (hu₀ : IsIndentation H u₀) (x : G) :
    ∫ h : H, diagIndentation H u₀ ((h : G)⁻¹ * x, x) ∂μH = 1 := by
  have h := (integrable_and_integral_eq_tsum_of_haar_one μH hμH
    ((hu₀.hasSum_diagIndentation_left x).summable.congr fun h ↦
      (Real.norm_of_nonneg (hu₀.diagIndentation_nonneg _)).symm)).2
  exact h.trans (hu₀.hasSum_diagIndentation_left x).tsum_eq

/-- Haar integrability of the right-sheared diagonal indentation
`h ↦ diagIndentation H u₀ (x, h⁻¹ * x)` for a normalized Haar measure `μH {1} = 1` on a discrete
countable Borel subgroup `H`. -/
theorem IsIndentation.integrable_diagIndentation_right_haar [Countable H] [DiscreteTopology H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [IsHaarMeasure μH]
    (hμH : μH {(1 : H)} = 1) (hu₀ : IsIndentation H u₀) (x : G) :
    Integrable (fun h : H ↦ diagIndentation H u₀ (x, (h : G)⁻¹ * x)) μH := by
  refine (integrable_and_integral_eq_tsum_of_haar_one μH hμH ?_).1
  exact (hu₀.hasSum_diagIndentation_right x).summable.congr fun h ↦
    (Real.norm_of_nonneg (hu₀.diagIndentation_nonneg _)).symm

/-- Haar integral of the right-sheared diagonal indentation equals `1`. -/
theorem IsIndentation.integral_diagIndentation_right_haar_eq_one [Countable H] [DiscreteTopology H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [IsHaarMeasure μH]
    (hμH : μH {(1 : H)} = 1) (hu₀ : IsIndentation H u₀) (x : G) :
    ∫ h : H, diagIndentation H u₀ (x, (h : G)⁻¹ * x) ∂μH = 1 := by
  have h := (integrable_and_integral_eq_tsum_of_haar_one μH hμH
    ((hu₀.hasSum_diagIndentation_right x).summable.congr fun h ↦
      (Real.norm_of_nonneg (hu₀.diagIndentation_nonneg _)).symm)).2
  exact h.trans (hu₀.hasSum_diagIndentation_right x).tsum_eq

end DiagIndentationAPI

/-! ### 4. Diagonal indentation lift of quotient kernels -/

/-- The diagonal indentation lift `Ψ^Δ_{u₀}(u)(x, y) = u₀^Δ(x, y) • u (π x, π y)` lifting a kernel
`u : (G ⧸ H) × (G ⧸ H) → E` to `G × G`. -/
def diagIndentationLift {G : Type*} [CommGroup G] (H : Subgroup G) (u₀ : G → ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : (G ⧸ H) × (G ⧸ H) → E) (p : G × G) : E :=
  diagIndentation H u₀ p • u (QuotientGroup.mk p.1, QuotientGroup.mk p.2)

/-- Definitional unfolding of `MeasureTheory.DiagonalIndentation.diagIndentationLift`. -/
theorem diagIndentationLift_def {G : Type*} [CommGroup G] (H : Subgroup G) (u₀ : G → ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : (G ⧸ H) × (G ⧸ H) → E) :
    diagIndentationLift H u₀ u =
      fun p ↦ diagIndentation H u₀ p • u (QuotientGroup.mk p.1, QuotientGroup.mk p.2) := by
  rfl

/-- Pointwise evaluation of `MeasureTheory.DiagonalIndentation.diagIndentationLift`. -/
@[simp]
theorem diagIndentationLift_apply {G : Type*} [CommGroup G] (H : Subgroup G) (u₀ : G → ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : (G ⧸ H) × (G ⧸ H) → E) (p : G × G) :
    diagIndentationLift H u₀ u p =
      diagIndentation H u₀ p • u (QuotientGroup.mk p.1, QuotientGroup.mk p.2) := by
  rfl

/-- Complex-valued evaluation of `MeasureTheory.DiagonalIndentation.diagIndentationLift`. -/
theorem diagIndentationLift_complex_apply {G : Type*} [CommGroup G] (H : Subgroup G) (u₀ : G → ℝ)
    (u : (G ⧸ H) × (G ⧸ H) → ℂ) (p : G × G) :
    diagIndentationLift H u₀ u p =
      (diagIndentation H u₀ p : ℂ) * u (QuotientGroup.mk p.1, QuotientGroup.mk p.2) := by
  simp [diagIndentationLift_apply, Complex.real_smul]

/-- Helper: left multiplication by `h⁻¹` for `h : H` fixes `QuotientGroup.mk x` on an abelian
group `G`. -/
private lemma quotientGroup_mk_inv_mul {G : Type*} [CommGroup G] {H : Subgroup G}
    (h : H) (x : G) :
    (QuotientGroup.mk ((h : G)⁻¹ * x) : G ⧸ H) = QuotientGroup.mk x := by
  rw [mul_comm, QuotientGroup.mk_mul_of_mem x (H.inv_mem h.2)]

/-- Evaluation of `diagIndentationLift` on a left-sheared diagonal point `(h⁻¹ * x, x)`. -/
theorem diagIndentationLift_mul_left_first {G : Type*} [CommGroup G] (H : Subgroup G) (u₀ : G → ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : (G ⧸ H) × (G ⧸ H) → E) (h : H) (x : G) :
    diagIndentationLift H u₀ u ((h : G)⁻¹ * x, x) =
      diagIndentation H u₀ ((h : G)⁻¹ * x, x) • u (QuotientGroup.mk x, QuotientGroup.mk x) := by
  rw [diagIndentationLift_apply, quotientGroup_mk_inv_mul]

/-- Evaluation of `diagIndentationLift` on a right-sheared diagonal point `(x, h⁻¹ * x)`. -/
theorem diagIndentationLift_mul_left_second {G : Type*} [CommGroup G] (H : Subgroup G) (u₀ : G → ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : (G ⧸ H) × (G ⧸ H) → E) (h : H) (x : G) :
    diagIndentationLift H u₀ u (x, (h : G)⁻¹ * x) =
      diagIndentation H u₀ (x, (h : G)⁻¹ * x) • u (QuotientGroup.mk x, QuotientGroup.mk x) := by
  rw [diagIndentationLift_apply, quotientGroup_mk_inv_mul]

/-- Module compatibility of `diagIndentationLift` for pointwise multiplication of complex-valued
quotient kernels. -/
theorem diagIndentationLift_mul_complex {G : Type*} [CommGroup G] (H : Subgroup G) (u₀ : G → ℝ)
    (ρ u : (G ⧸ H) × (G ⧸ H) → ℂ) (p : G × G) :
    diagIndentationLift H u₀ (fun q ↦ ρ q * u q) p =
      ρ (QuotientGroup.mk p.1, QuotientGroup.mk p.2) * diagIndentationLift H u₀ u p := by
  rw [diagIndentationLift_complex_apply, diagIndentationLift_complex_apply, mul_left_comm]

/-- Almost-everywhere module compatibility of `diagIndentationLift` for complex-valued quotient
kernels with respect to any measure on `G × G`. -/
theorem diagIndentationLift_mul_complex_ae {G : Type*} [CommGroup G] [MeasurableSpace G]
    (H : Subgroup G) (u₀ : G → ℝ) (μ : Measure (G × G)) (ρ u : (G ⧸ H) × (G ⧸ H) → ℂ) :
    diagIndentationLift H u₀ (fun q ↦ ρ q * u q) =ᵐ[μ]
      fun p ↦ ρ (QuotientGroup.mk p.1, QuotientGroup.mk p.2) * diagIndentationLift H u₀ u p :=
  Filter.Eventually.of_forall (diagIndentationLift_mul_complex H u₀ ρ u)

/-- Compactly supported continuous module compatibility of `diagIndentationLift` for
`ρ : C_c((G ⧸ H) × (G ⧸ H), ℂ)`. -/
theorem diagIndentationLift_mul_compactlySupported {G : Type*} [CommGroup G] [TopologicalSpace G]
    (H : Subgroup G) (u₀ : G → ℝ) (ρ : C_c((G ⧸ H) × (G ⧸ H), ℂ))
    (u : (G ⧸ H) × (G ⧸ H) → ℂ) (p : G × G) :
    diagIndentationLift H u₀ (fun q ↦ ρ q * u q) p =
      ρ (QuotientGroup.mk p.1, QuotientGroup.mk p.2) * diagIndentationLift H u₀ u p :=
  diagIndentationLift_mul_complex H u₀ ρ u p

/-- Measurability of `diagIndentationLift H u₀ u` for measurable `u : (G ⧸ H) × (G ⧸ H) → E`. -/
theorem IsIndentation.measurable_diagIndentationLift {G : Type*} [CommGroup G]
    [TopologicalSpace G] [ContinuousMul G] [SecondCountableTopology G] {H : Subgroup G}
    [DiscreteTopology H] [MeasurableSpace G] [BorelSpace G] {u₀ : G → ℝ}
    (hu₀ : IsIndentation H u₀) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSMul₂ ℝ E] {u : (G ⧸ H) × (G ⧸ H) → E} (hu : Measurable u) :
    Measurable (diagIndentationLift H u₀ u) := by
  rw [diagIndentationLift_def]
  have hdiag : Measurable (diagIndentation H u₀) := hu₀.continuous_diagIndentation.measurable
  have hprod : Measurable
      (Prod.map (QuotientGroup.mk : G → G ⧸ H) (QuotientGroup.mk : G → G ⧸ H)) :=
    QuotientGroup.measurable_coe.prodMap QuotientGroup.measurable_coe
  exact hdiag.smul (hu.comp hprod)

/-- Helper: pointwise upper bound on the coset sum of the indicator of a compact set `K ⊆ G`. -/
private lemma tsum_indicator_one_le_card {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {H : Subgroup G} [DiscreteTopology H]
    {K : Set G} (hK : IsCompact K) (q : G ⧸ H) :
    (∑' h : H, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((h : G) * q.out)) ≤
      ((QuotientGroup.mk : G → G ⧸ H) '' K).indicator
        (fun _ ↦ (Nat.card {h : H | (h : G) ∈ K * K⁻¹} : ℝ≥0∞)) q := by
  by_cases hq : q ∈ (QuotientGroup.mk : G → G ⧸ H) '' K
  · rw [indicator_of_mem hq]
    have hfin : {h : H | (h : G) * q.out ∈ K}.Finite := finite_mul_mem_of_isCompact H hK q.out
    have hsum_eq : (∑' h : H, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((h : G) * q.out)) =
        (Nat.card {h : H | (h : G) * q.out ∈ K} : ℝ≥0∞) := by
      have h1 : (fun h : H ↦ K.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((h : G) * q.out)) =
          {h : H | (h : G) * q.out ∈ K}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext h
        by_cases hh : (h : G) * q.out ∈ K <;> simp [hh]
      rw [h1, ← tsum_subtype {h : H | (h : G) * q.out ∈ K} (fun _ : H ↦ (1 : ℝ≥0∞))]
      have : Fintype {h : H | (h : G) * q.out ∈ K} := hfin.fintype
      simp [Nat.card_eq_fintype_card]
    rw [hsum_eq]
    exact Nat.cast_le.mpr (card_mul_mem_le_card_inter_mul_inv H hK q.out)
  · rw [indicator_of_notMem hq]
    have hzero : ∀ h : H, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((h : G) * q.out) = 0 := fun h ↦ by
      have hnot : (h : G) * q.out ∉ K := fun hmem ↦ hq ⟨(h : G) * q.out, hmem, by
        rw [mul_comm, QuotientGroup.mk_mul_of_mem q.out h.2, QuotientGroup.out_eq']⟩
      exact indicator_of_notMem hnot _
    simp_rw [hzero, tsum_zero, le_rfl]

section MeasureLift

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {H : Subgroup G} [DiscreteTopology H]
  [MeasurableSpace G] [BorelSpace G] [BorelSpace (G ⧸ H)]

/-- Helper: any quotient measure `μGH` satisfying `QuotientMeasureEqMeasurePreimage μG μGH` is a
Haar measure on `G ⧸ H`. -/
private lemma isHaarMeasure_of_quotientMeasureEqMeasurePreimage
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG) :
    IsHaarMeasure μGH := by
  have heq : μGH = fundDomainQuotientHaar (H := H) μG D :=
    ((isFundamentalDomain_op_of_commGroup hD).projection_respects_measure μGH).trans
      (fundDomainQuotientHaar_def μG D).symm
  rw [heq]
  exact isHaarMeasure_fundDomainQuotientHaar μG hD

/-- Helper: `Prod.map QuotientGroup.mk QuotientGroup.mk` is quasi-measure-preserving from
`μG.prod μG` to `μGH.prod μGH`. -/
private lemma quasiMeasurePreserving_prodMap_quotientGroup_mk
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG) :
    QuasiMeasurePreserving
      (Prod.map (QuotientGroup.mk : G → G ⧸ H) (QuotientGroup.mk : G → G ⧸ H))
      (μG.prod μG) (μGH.prod μGH) := by
  have : IsHaarMeasure μGH := isHaarMeasure_of_quotientMeasureEqMeasurePreimage μG μGH hD
  have hqmp := quasiMeasurePreserving_quotientGroup_mk μG μGH hD
  exact hqmp.prodMap hqmp

/-- Helper: one-variable Weil bound for a compactly supported indicator times a pullback from
`G ⧸ H`. -/
private lemma lintegral_indicator_mul_comp_quotientMk_le
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {K : Set G} (hK : IsCompact K) {f : G ⧸ H → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x : G, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) x * f (QuotientGroup.mk x) ∂μG) ≤
      (Nat.card {h : H | (h : G) ∈ K * K⁻¹} : ℝ≥0∞) *
        ∫⁻ q in (QuotientGroup.mk : G → G ⧸ H) '' K, f q ∂μGH := by
  have : IsClosed (H : Set G) := H.isClosed_of_discreteTopology
  let π : G → G ⧸ H := QuotientGroup.mk
  let M : ℕ := Nat.card {h : H | (h : G) ∈ K * K⁻¹}
  have hπK_cpt : IsCompact (π '' K) := hK.image QuotientGroup.continuous_mk
  have hf_x : Measurable fun x : G ↦ K.indicator (fun _ ↦ (1 : ℝ≥0∞)) x * f (π x) :=
    (measurable_const.indicator hK.measurableSet).mul (hf.comp QuotientGroup.measurable_coe)
  rw [lintegral_eq_lintegral_tsum_quotientHaar μG μGH hD hf_x]
  have htsum_eq : ∀ q : G ⧸ H,
      (∑' h : H, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((h : G) * q.out) * f (π ((h : G) * q.out))) =
        (∑' h : H, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((h : G) * q.out)) * f q := fun q ↦ by
    have hπ_out : ∀ h : H, π ((h : G) * q.out) = q := fun h ↦ by
      change QuotientGroup.mk ((h : G) * q.out) = q
      rw [mul_comm, QuotientGroup.mk_mul_of_mem q.out h.2, QuotientGroup.out_eq']
    simp_rw [hπ_out, ENNReal.tsum_mul_right]
  simp_rw [htsum_eq]
  calc
    ∫⁻ q : G ⧸ H, (∑' h : H, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((h : G) * q.out)) * f q ∂μGH
      ≤ ∫⁻ q : G ⧸ H, (π '' K).indicator (fun _ ↦ (M : ℝ≥0∞)) q * f q ∂μGH :=
          lintegral_mono fun q ↦ by gcongr; exact tsum_indicator_one_le_card hK q
    _ = ∫⁻ q : G ⧸ H, (π '' K).indicator (fun q ↦ (M : ℝ≥0∞) * f q) q ∂μGH := by
          refine lintegral_congr fun q ↦ ?_
          by_cases hq : q ∈ π '' K <;> simp [hq]
    _ = (M : ℝ≥0∞) * ∫⁻ q in π '' K, f q ∂μGH := by
          rw [lintegral_indicator hπK_cpt.measurableSet,
            lintegral_const_mul' _ _ (ENNReal.natCast_ne_top M)]

/-- `diagIndentationLift` preserves almost-everywhere equality from `μGH.prod μGH` to
`μG.prod μG`. -/
theorem diagIndentationLift_congr_ae
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    (u₀ : G → ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u₁ u₂ : (G ⧸ H) × (G ⧸ H) → E} (h : u₁ =ᵐ[μGH.prod μGH] u₂) :
    diagIndentationLift H u₀ u₁ =ᵐ[μG.prod μG] diagIndentationLift H u₀ u₂ := by
  have hcomp := (quasiMeasurePreserving_prodMap_quotientGroup_mk μG μGH hD).ae_eq_comp h
  filter_upwards [hcomp] with p hp
  simp only [diagIndentationLift_apply]
  exact congrArg (diagIndentation H u₀ p • ·) hp

/-- Almost-everywhere strong measurability of `diagIndentationLift H u₀ u` with respect to
`μG.prod μG` for any `μGH.prod μGH`-a.e. strongly measurable kernel `u`. -/
theorem IsIndentation.aestronglyMeasurable_diagIndentationLift
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {u₀ : G → ℝ} (hu₀ : IsIndentation H u₀)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : (G ⧸ H) × (G ⧸ H) → E} (hu : AEStronglyMeasurable u (μGH.prod μGH)) :
    AEStronglyMeasurable (diagIndentationLift H u₀ u) (μG.prod μG) := by
  rw [diagIndentationLift_def]
  exact hu₀.continuous_diagIndentation.aestronglyMeasurable.smul
    (hu.comp_quasiMeasurePreserving (quasiMeasurePreserving_prodMap_quotientGroup_mk μG μGH hD))

/-- The diagonal indentation lift `diagIndentationLift H u₀` maps locally integrable kernels on
`(G ⧸ H) × (G ⧸ H)` (with respect to `μGH.prod μGH`) to locally integrable kernels on `G × G`
(with respect to `μG.prod μG`). -/
theorem IsIndentation.locallyIntegrable_diagIndentationLift
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {u₀ : G → ℝ} (hu₀ : IsIndentation H u₀)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : (G ⧸ H) × (G ⧸ H) → E} (hu : LocallyIntegrable u (μGH.prod μGH)) :
    LocallyIntegrable (diagIndentationLift H u₀ u) (μG.prod μG) := by
  have : IsClosed (H : Set G) := H.isClosed_of_discreteTopology
  have : IsHaarMeasure μGH := isHaarMeasure_of_quotientMeasureEqMeasurePreimage μG μGH hD
  have hqmp := quasiMeasurePreserving_prodMap_quotientGroup_mk μG μGH hD
  have hu_meas : AEStronglyMeasurable u (μGH.prod μGH) := hu.aestronglyMeasurable
  have hlift_meas : AEStronglyMeasurable (diagIndentationLift H u₀ u) (μG.prod μG) :=
    hu₀.aestronglyMeasurable_diagIndentationLift μG μGH hD hu_meas
  let u_mk : (G ⧸ H) × (G ⧸ H) → E := hu_meas.mk u
  let g : (G ⧸ H) × (G ⧸ H) → ℝ≥0∞ := fun q ↦ ‖u_mk q‖ₑ
  have hg_meas : Measurable g := hu_meas.stronglyMeasurable_mk.eNorm
  have hae_comp : (fun p : G × G ↦ ‖u (QuotientGroup.mk p.1, QuotientGroup.mk p.2)‖ₑ) =ᵐ[μG.prod μG]
      fun p : G × G ↦ g (QuotientGroup.mk p.1, QuotientGroup.mk p.2) :=
    (hqmp.ae_eq_comp hu_meas.ae_eq_mk).mono fun p hp ↦ congrArg (‖·‖ₑ) hp
  rw [locallyIntegrable_iff]
  intro K hK
  let K₁ : Set G := Prod.fst '' K
  let K₂ : Set G := Prod.snd '' K
  have hK₁ : IsCompact K₁ := hK.image continuous_fst
  have hK₂ : IsCompact K₂ := hK.image continuous_snd
  have hK_sub : K ⊆ K₁ ×ˢ K₂ := fun p hp ↦ ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
  refine IntegrableOn.mono_set ?_ hK_sub
  refine ⟨hlift_meas.restrict, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  let π : G → G ⧸ H := QuotientGroup.mk
  let M₁ : ℕ := Nat.card {h : H | (h : G) ∈ K₁ * K₁⁻¹}
  let M₂ : ℕ := Nat.card {h : H | (h : G) ∈ K₂ * K₂⁻¹}
  have hπK₁_cpt : IsCompact (π '' K₁) := hK₁.image QuotientGroup.continuous_mk
  have hπK₂_cpt : IsCompact (π '' K₂) := hK₂.image QuotientGroup.continuous_mk
  have hstep1 : ∫⁻ p in K₁ ×ˢ K₂, ‖diagIndentationLift H u₀ u p‖ₑ ∂(μG.prod μG) ≤
      ∫⁻ p in K₁ ×ˢ K₂, g (π p.1, π p.2) ∂(μG.prod μG) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae hae_comp] with p hp
    calc
      ‖diagIndentationLift H u₀ u p‖ₑ
        = ‖diagIndentation H u₀ p‖ₑ * ‖u (π p.1, π p.2)‖ₑ := by
            rw [diagIndentationLift_apply, eNorm_smul]
      _ ≤ 1 * ‖u (π p.1, π p.2)‖ₑ := by
            gcongr
            rw [Real.eNorm_eq_ofReal (hu₀.diagIndentation_nonneg p)]
            exact ENNReal.ofReal_le_one.mpr (hu₀.diagIndentation_le_one p)
      _ = g (π p.1, π p.2) := by rw [one_mul, hp]
  let F : G × G → ℝ≥0∞ := fun p ↦
    K₁.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 *
      (K₂.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 * g (π p.1, π p.2))
  have hF_meas : Measurable F := by
    have h1 : Measurable fun p : G × G ↦ K₁.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 :=
      (measurable_const.indicator hK₁.measurableSet).comp measurable_fst
    have h2 : Measurable fun p : G × G ↦ K₂.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 :=
      (measurable_const.indicator hK₂.measurableSet).comp measurable_snd
    have h3 : Measurable fun p : G × G ↦ g (π p.1, π p.2) :=
      hg_meas.comp (QuotientGroup.measurable_coe.prodMap QuotientGroup.measurable_coe)
    exact h1.mul (h2.mul h3)
  have hF_eq : (K₁ ×ˢ K₂).indicator (fun p ↦ g (π p.1, π p.2)) = F := by
    ext ⟨x, y⟩
    by_cases hx : x ∈ K₁ <;> by_cases hy : y ∈ K₂ <;> simp [F, hx, hy]
  let h₁ : G ⧸ H → ℝ≥0∞ := fun q₁ ↦ ∫⁻ q₂ in π '' K₂, g (q₁, q₂) ∂μGH
  have hh₁_meas : Measurable h₁ := hg_meas.lintegral_prod_right'
  have houter_le : ∫⁻ p in K₁ ×ˢ K₂, g (π p.1, π p.2) ∂(μG.prod μG) ≤
      (M₂ : ℝ≥0∞) * ((M₁ : ℝ≥0∞) * ∫⁻ q in (π '' K₁) ×ˢ (π '' K₂), g q ∂(μGH.prod μGH)) := by
    rw [← lintegral_indicator (hK₁.measurableSet.prod hK₂.measurableSet), hF_eq,
      lintegral_prod F hF_meas.aemeasurable]
    calc
      ∫⁻ x : G, (∫⁻ y : G, F (x, y) ∂μG) ∂μG
        = ∫⁻ x : G, K₁.indicator (fun _ ↦ (1 : ℝ≥0∞)) x *
            (∫⁻ y : G, K₂.indicator (fun _ ↦ (1 : ℝ≥0∞)) y * g (π x, π y) ∂μG) ∂μG := by
            refine lintegral_congr fun x ↦ ?_
            have hmy : Measurable fun y : G ↦ K₂.indicator (fun _ ↦ (1 : ℝ≥0∞)) y * g (π x, π y) :=
              (measurable_const.indicator hK₂.measurableSet).mul
                (hg_meas.comp (measurable_const.prodMk QuotientGroup.measurable_coe))
            exact lintegral_const_mul (K₁.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) hmy
      _ ≤ ∫⁻ x : G, K₁.indicator (fun _ ↦ (1 : ℝ≥0∞)) x * ((M₂ : ℝ≥0∞) * h₁ (π x)) ∂μG :=
            lintegral_mono fun x ↦ by
              gcongr
              exact lintegral_indicator_mul_comp_quotientMk_le μG μGH hD hK₂
                (hg_meas.comp (measurable_const.prodMk measurable_id))
      _ = (M₂ : ℝ≥0∞) * ∫⁻ x : G, K₁.indicator (fun _ ↦ (1 : ℝ≥0∞)) x * h₁ (π x) ∂μG := by
            rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top M₂)]
            refine lintegral_congr fun x ↦ ?_
            ring
      _ ≤ (M₂ : ℝ≥0∞) * ((M₁ : ℝ≥0∞) * ∫⁻ q₁ in π '' K₁, h₁ q₁ ∂μGH) := by
            gcongr
            exact lintegral_indicator_mul_comp_quotientMk_le μG μGH hD hK₁ hh₁_meas
      _ = (M₂ : ℝ≥0∞) * ((M₁ : ℝ≥0∞) *
            ∫⁻ q in (π '' K₁) ×ˢ (π '' K₂), g q ∂(μGH.prod μGH)) := by
            congr 2
            rw [← Measure.prod_restrict, lintegral_prod g hg_meas.aemeasurable]
  have hfin_quot : ∫⁻ q in (π '' K₁) ×ˢ (π '' K₂), g q ∂(μGH.prod μGH) < ∞ := by
    have hint_q : IntegrableOn u ((π '' K₁) ×ˢ (π '' K₂)) (μGH.prod μGH) :=
      hu.integrableOn_isCompact (hπK₁_cpt.prod hπK₂_cpt)
    have hcongr_q : ∫⁻ q in (π '' K₁) ×ˢ (π '' K₂), g q ∂(μGH.prod μGH) =
        ∫⁻ q in (π '' K₁) ×ˢ (π '' K₂), ‖u q‖ₑ ∂(μGH.prod μGH) :=
      lintegral_congr_ae <| (ae_restrict_of_ae hu_meas.ae_eq_mk.symm).mono fun q hq ↦
        congrArg (‖·‖ₑ) hq
    rw [hcongr_q]
    exact hasFiniteIntegral_iff_eNorm.mp hint_q.hasFiniteIntegral
  exact (hstep1.trans houter_le).trans_lt
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top M₂)
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top M₁) hfin_quot))

end MeasureLift

end MeasureTheory.DiagonalIndentation
