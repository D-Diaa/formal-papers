module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
public import TauCeti.Analysis.Convex.L1Ball
import PaperLib.NumberTheory.GeometryOfNumbers.LatticeCounting
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Analysis.Convex.Gauge.Rescale
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Logarithmic Successive-Minima Slopes and Asymptotic Convex-Body Volume Growth

Let `E` be a finite-dimensional real normed space, `L ⊆ E` a full discrete `ℤ`-lattice, and
`K : ConvexBody E` an origin-symmetric convex body with `0 ∈ interior (K : Set E)`. In the
Gillet–Soulé and Bost geometry-of-numbers dictionary for Hermitian Euclidean vector bundles over
`Spec ℤ`, the *logarithmic successive minima*

`ν_i(L, K) = arakelovLogMin L K i = -Real.log (ZLattice.successiveMin L K i)`

serve as the archimedean analogues of the Harder–Narasimhan slopes of an algebraic vector bundle
over a smooth projective curve: the first logarithmic minimum `ν_0(L, K)` corresponds to the
maximal slope `μ_max`, the sum `arakelovLogMinSum L K = ∑ i, ν_i(L, K)` corresponds to the
Arakelov degree, the normalized average `arakelovLogMinAvg L K` corresponds to the bundle slope,
and `Real.log ((L ∩ Real.exp t • K).ncard)` measures the arithmetic `h^0` of small global sections
of norm at most `Real.exp t`.

This module develops the structural calculus of `arakelovLogMin`, the two-sided Gillet–Soulé
comparison with `-Real.log (ZLattice.covolume L μ) + Real.log (μ K).toReal` via Minkowski's second
theorem, Gillet–Soulé's first-minimum slope lower bound, the non-asymptotic Harder–Narasimhan
positive-part counting sandwich and `O_r(1)` exponential-dilation asymptotic via Henk's theorem,
the unconditional asymptotic slope limit `t⁻¹ log #(L ∩ exp t • K) → finrank ℝ E`, and concrete
planar sharpness witnesses on `ℤ² ⊂ Fin 2 → ℝ` attaining both ends of Minkowski's log-slope
sandwich with exact equality.

## Main declarations

- `ZLattice.arakelovLogMin`, `ZLattice.arakelovLogMinSum`, `ZLattice.arakelovLogMinAvg`,
  `ZLattice.arakelovLogMinGap`: logarithmic successive minima, total log-minima degree, average
  log-minima slope, and pairwise slope gaps.
- `ZLattice.arakelovLogMin_antitone`, `ZLattice.arakelovLogMin_le_of_le`,
  `ZLattice.arakelovLogMin_smul_body`, `ZLattice.arakelovLogMin_smul_lattice`,
  `ZLattice.arakelovLogMinGap_smul_body`, `ZLattice.arakelovLogMinAvg_le_first`,
  `ZLattice.arakelovLogMin_last_le_avg`, `ZLattice.arakelovLogMin_le_iff_finrank_exp_smul`:
  antitonicity, dilation shift laws, slope-gap invariance, extremal-vs-average slope bounds, and
  rank-jump thresholds.
- `ZLattice.arakelovLogMinSum_ge_neg_log_covolume`,
  `ZLattice.arakelovLogMinSum_le_neg_log_covolume_add_log_factorial`,
  `ZLattice.arakelovLogMinSum_minkowski_bounds`, `ZLattice.arakelovLogMinAvg_minkowski_bounds`,
  `ZLattice.arakelovLogMin_first_ge_slope_sub_log_two`: two-sided Minkowski second theorem
  log-slope sandwich and Gillet–Soulé's first-minimum slope lower bound.
- `ZLattice.arakelovLogMin_log_ncard_exp_smul_pos_part_bounds`,
  `ZLattice.arakelovLogMin_log_ncard_exp_smul_bounds_of_ge`,
  `ZLattice.arakelovLogMin_abs_log_ncard_exp_smul_sub_le`,
  `ZLattice.arakelovLogMin_abs_log_ncard_exp_smul_covolume_le`,
  `ZLattice.arakelovLogMin_tendsto_log_ncard_exp_smul_div_atTop`: Harder–Narasimhan positive-part
  lattice-point counting formula, explicit `O_r(1)` exponential dilation error bounds, and
  unconditional asymptotic rank limit as `t → +∞`.
- `ZLattice.arakelovLogMinStdLattice2`, `ZLattice.arakelovLogMinStdBox2`,
  `ZLattice.arakelovLogMinStdCross2`, `ZLattice.arakelovLogMinSum_stdBox2_attains_minkowski_lower`,
  `ZLattice.arakelovLogMin_first_stdBox2_attains_lower`,
  `ZLattice.arakelovLogMinSum_stdCross2_attains_minkowski_upper`: planar `ℤ²` witnesses proving
  sharpness of both the `-r log 2` lower constant and the `-r log 2 + log (r!)` upper constant.
-/

@[expose] public section

open Filter MeasureTheory Module Set Submodule
open scoped Pointwise Topology

namespace ZLattice

/-! ### 1. Logarithmic Successive Minima, Degree, Average Slope, and Dilation Calculus -/

section DefinitionsAndStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Gillet–Soulé logarithmic successive minima**: for a `ℤ`-submodule `L ⊆ E` and a convex body
`K : ConvexBody E`, the `i`-th logarithmic minimum is `-Real.log (ZLattice.successiveMin L K i)`,
the archimedean analogue of the `(i + 1)`-st Harder–Narasimhan slope. -/
noncomputable def arakelovLogMin (L : Submodule ℤ E) (K : ConvexBody E)
    (i : Fin (finrank ℝ E)) : ℝ :=
  -Real.log (ZLattice.successiveMin L K i)

/-- **Total logarithmic-minima degree**: the sum of the logarithmic successive minima across all
`finrank ℝ E` indices. -/
noncomputable def arakelovLogMinSum (L : Submodule ℤ E) (K : ConvexBody E) : ℝ :=
  ∑ i : Fin (finrank ℝ E), arakelovLogMin L K i

/-- **Average logarithmic-minima slope**: the total logarithmic-minima degree normalized by the
ambient real dimension `finrank ℝ E`. -/
noncomputable def arakelovLogMinAvg (L : Submodule ℤ E) (K : ConvexBody E) : ℝ :=
  arakelovLogMinSum L K / (finrank ℝ E : ℝ)

/-- **Pairwise logarithmic-minima slope gap**: the difference
`arakelovLogMin L K i - arakelovLogMin L K j` between two logarithmic successive minima. -/
noncomputable def arakelovLogMinGap (L : Submodule ℤ E) (K : ConvexBody E)
    (i j : Fin (finrank ℝ E)) : ℝ :=
  arakelovLogMin L K i - arakelovLogMin L K j

/-- Definitional unfolding of `ZLattice.arakelovLogMin`. -/
theorem arakelovLogMin_def (L : Submodule ℤ E) (K : ConvexBody E) (i : Fin (finrank ℝ E)) :
    arakelovLogMin L K i = -Real.log (ZLattice.successiveMin L K i) :=
  rfl

/-- Definitional unfolding of `ZLattice.arakelovLogMinSum`. -/
theorem arakelovLogMinSum_def (L : Submodule ℤ E) (K : ConvexBody E) :
    arakelovLogMinSum L K = ∑ i : Fin (finrank ℝ E), arakelovLogMin L K i :=
  rfl

/-- Definitional unfolding of `ZLattice.arakelovLogMinAvg`. -/
theorem arakelovLogMinAvg_def (L : Submodule ℤ E) (K : ConvexBody E) :
    arakelovLogMinAvg L K = arakelovLogMinSum L K / (finrank ℝ E : ℝ) :=
  rfl

/-- Definitional unfolding of `ZLattice.arakelovLogMinGap`. -/
theorem arakelovLogMinGap_def (L : Submodule ℤ E) (K : ConvexBody E)
    (i j : Fin (finrank ℝ E)) :
    arakelovLogMinGap L K i j = arakelovLogMin L K i - arakelovLogMin L K j :=
  rfl

/-- Every diagonal logarithmic-minima slope gap vanishes. -/
@[simp]
theorem arakelovLogMinGap_self (L : Submodule ℤ E) (K : ConvexBody E)
    (i : Fin (finrank ℝ E)) :
    arakelovLogMinGap L K i i = 0 :=
  sub_self _

/-- Adding the `j`-th logarithmic minimum to the `(i, j)` slope gap recovers the `i`-th
logarithmic minimum. -/
@[simp]
theorem arakelovLogMinGap_add_right (L : Submodule ℤ E) (K : ConvexBody E)
    (i j : Fin (finrank ℝ E)) :
    arakelovLogMinGap L K i j + arakelovLogMin L K j = arakelovLogMin L K i :=
  sub_add_cancel _ _

/-- Skew-symmetry of the pairwise logarithmic-minima slope gap. -/
theorem arakelovLogMinGap_antisymm (L : Submodule ℤ E) (K : ConvexBody E)
    (i j : Fin (finrank ℝ E)) :
    arakelovLogMinGap L K j i = -arakelovLogMinGap L K i j := by
  rw [arakelovLogMinGap, arakelovLogMinGap, neg_sub]

/-- Additive cocycle identity for consecutive or arbitrary logarithmic-minima slope gaps. -/
theorem arakelovLogMinGap_add_cocycle (L : Submodule ℤ E) (K : ConvexBody E)
    (i j k : Fin (finrank ℝ E)) :
    arakelovLogMinGap L K i j + arakelovLogMinGap L K j k = arakelovLogMinGap L K i k := by
  rw [arakelovLogMinGap, arakelovLogMinGap, arakelovLogMinGap]
  ring

/-- On a zero-dimensional ambient space, the total logarithmic-minima degree vanishes. -/
@[simp]
theorem arakelovLogMinSum_of_subsingleton [Subsingleton E] (L : Submodule ℤ E)
    (K : ConvexBody E) :
    arakelovLogMinSum L K = 0 := by
  rw [arakelovLogMinSum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h0 : finrank ℝ E = 0 := finrank_zero_of_subsingleton
  have hi_lt : (i : ℕ) < finrank ℝ E := i.isLt
  omega

/-- On a zero-dimensional ambient space, the average logarithmic-minima slope vanishes. -/
@[simp]
theorem arakelovLogMinAvg_of_subsingleton [Subsingleton E] (L : Submodule ℤ E)
    (K : ConvexBody E) :
    arakelovLogMinAvg L K = 0 := by
  rw [arakelovLogMinAvg, arakelovLogMinSum_of_subsingleton, zero_div]

/-- Exponentiating `-arakelovLogMin L K i` recovers the `i`-th successive minimum whenever `L` is a
full discrete lattice and `0 ∈ interior K`. -/
theorem arakelovLogMin_exp_neg (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (i : Fin (finrank ℝ E)) :
    Real.exp (-arakelovLogMin L K i) = successiveMin L K i := by
  rw [arakelovLogMin, neg_neg]
  exact Real.exp_log (successiveMin_pos L hK i)

/-- **Product-to-sum identity**: for a full discrete lattice `L` and convex body `K` with
`0 ∈ interior K`, `arakelovLogMinSum L K` equals `-Real.log (∏ i, successiveMin L K i)`. -/
theorem arakelovLogMinSum_eq_neg_log_prod (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) :
    arakelovLogMinSum L K = -Real.log (∏ i : Fin (finrank ℝ E), successiveMin L K i) := by
  rw [arakelovLogMinSum, Real.log_prod (fun i _ ↦ (successiveMin_pos L hK i).ne'),
    ← Finset.sum_neg_distrib]
  rfl

/-- Exponentiating `-arakelovLogMinSum L K` recovers the full product of the successive minima. -/
theorem arakelovLogMinSum_exp_neg (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) :
    Real.exp (-arakelovLogMinSum L K) = ∏ i : Fin (finrank ℝ E), successiveMin L K i := by
  rw [arakelovLogMinSum_eq_neg_log_prod L hK, neg_neg]
  exact Real.exp_log (Finset.prod_pos fun i _ ↦ successiveMin_pos L hK i)

/-- **Antitonicity of logarithmic successive minima**: because `successiveMin L K` is positive and
monotone, `arakelovLogMin L K` is antitone (`ν_0 ≥ ν_1 ≥ ⋯ ≥ ν_{r - 1}`), matching the descending
order of Harder–Narasimhan slopes. -/
theorem arakelovLogMin_antitone (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) :
    Antitone (arakelovLogMin L K) := by
  intro i j hij
  rw [arakelovLogMin, arakelovLogMin, neg_le_neg_iff]
  exact Real.log_le_log (successiveMin_pos L hK i) (monotone_successiveMin L hK hij)

/-- Pointwise form of antitonicity: `i ≤ j → arakelovLogMin L K j ≤ arakelovLogMin L K i`. -/
theorem arakelovLogMin_le_of_le (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    {i j : Fin (finrank ℝ E)} (hij : i ≤ j) :
    arakelovLogMin L K j ≤ arakelovLogMin L K i :=
  arakelovLogMin_antitone L hK hij

/-- For `i ≤ j`, the logarithmic-minima slope gap `arakelovLogMinGap L K i j` is nonnegative. -/
theorem arakelovLogMinGap_nonneg (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    {i j : Fin (finrank ℝ E)} (hij : i ≤ j) :
    0 ≤ arakelovLogMinGap L K i j :=
  sub_nonneg.2 (arakelovLogMin_antitone L hK hij)

/-- Logarithmic-ratio formula for the slope gap:
`arakelovLogMinGap L K i j = Real.log (successiveMin L K j / successiveMin L K i)`. -/
theorem arakelovLogMinGap_eq_log_div (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (i j : Fin (finrank ℝ E)) :
    arakelovLogMinGap L K i j =
      Real.log (successiveMin L K j / successiveMin L K i) := by
  rw [arakelovLogMinGap, arakelovLogMin, arakelovLogMin,
    Real.log_div (successiveMin_pos L hK j).ne' (successiveMin_pos L hK i).ne']
  ring

/-- **Monotonicity in the convex body**: enlarging the unit body `K ≤ K'` (decreasing the gauge
norm) increases every logarithmic successive minimum. -/
theorem arakelovLogMin_mono_body (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K K' : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (hKK' : K ≤ K')
    (i : Fin (finrank ℝ E)) :
    arakelovLogMin L K i ≤ arakelovLogMin L K' i := by
  have hK' : (0 : E) ∈ interior (K' : Set E) :=
    interior_mono (SetLike.coe_subset_coe.2 hKK') hK
  rw [arakelovLogMin, arakelovLogMin, neg_le_neg_iff]
  exact Real.log_le_log (successiveMin_pos L hK' i) (successiveMin_antitone_body L hK hKK' i)

/-- **Monotonicity in the lattice**: enlarging a full discrete lattice `L ≤ M` inside a discrete
`ℤ`-submodule `M` increases every logarithmic successive minimum. -/
theorem arakelovLogMin_mono_lattice {L M : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    [DiscreteTopology M] {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (hLM : L ≤ M)
    (i : Fin (finrank ℝ E)) :
    arakelovLogMin L K i ≤ arakelovLogMin M K i := by
  have hM : IsZLattice ℝ M :=
    ⟨eq_top_iff.2 (IsZLattice.span_top (K := ℝ) (L := L) ▸ span_mono hLM)⟩
  rw [arakelovLogMin, arakelovLogMin, neg_le_neg_iff]
  exact Real.log_le_log (successiveMin_pos M hK i) (successiveMin_antitone_lattice L hK hLM i)

/-- **Transport along an injective continuous linear map**: pushing both `L` and `K` forward along
an injective continuous linear map preserves every logarithmic minimum. -/
theorem arakelovLogMin_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Submodule ℤ E) (K : ConvexBody E) {f : E →L[ℝ] F} (hf : Function.Injective f)
    {i : Fin (finrank ℝ E)} {j : Fin (finrank ℝ F)} (hij : (i : ℕ) = j) :
    arakelovLogMin (L.map ((f : E →ₗ[ℝ] F).restrictScalars ℤ)) (K.map f) j =
      arakelovLogMin L K i := by
  rw [arakelovLogMin, arakelovLogMin, successiveMin_map L K hf hij]

/-- **Invariance under continuous linear equivalences**: pulling back both `L` and `K` along a
continuous linear equivalence `e : F ≃L[ℝ] E` preserves every logarithmic minimum. -/
theorem arakelovLogMin_comap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Submodule ℤ E) (K : ConvexBody E) (e : F ≃L[ℝ] E)
    {i : Fin (finrank ℝ E)} {j : Fin (finrank ℝ F)} (hij : (i : ℕ) = j) :
    arakelovLogMin (ZLattice.comap ℝ L e.toLinearMap) (K.map (e.symm : E →L[ℝ] F)) j =
      arakelovLogMin L K i := by
  rw [arakelovLogMin, arakelovLogMin, successiveMin_comap L K e hij]

/-- **Body dilation shift law**: dilating the convex body `K` by `c > 0` shifts every logarithmic
successive minimum upward by `Real.log c` (the Arakelov analogue of twisting a Hermitian vector
bundle by a metrized trivial line bundle of norm `c⁻¹`). -/
theorem arakelovLogMin_smul_body (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) {c : ℝ} (hc : 0 < c)
    (i : Fin (finrank ℝ E)) :
    arakelovLogMin L (c • K) i = arakelovLogMin L K i + Real.log c := by
  rw [arakelovLogMin, successiveMin_smul L K hc i,
    Real.log_div (successiveMin_pos L hK i).ne' hc.ne', arakelovLogMin]
  ring

/-- **Total degree dilation shift law**: dilating `K` by `c > 0` shifts `arakelovLogMinSum` by
`(finrank ℝ E : ℝ) * Real.log c`. -/
theorem arakelovLogMinSum_smul_body (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) {c : ℝ} (hc : 0 < c) :
    arakelovLogMinSum L (c • K) =
      arakelovLogMinSum L K + (finrank ℝ E : ℝ) * Real.log c := by
  rw [arakelovLogMinSum, arakelovLogMinSum]
  have hcongr : ∑ i : Fin (finrank ℝ E), arakelovLogMin L (c • K) i =
      ∑ i : Fin (finrank ℝ E), (arakelovLogMin L K i + Real.log c) :=
    Finset.sum_congr rfl fun i _ ↦ arakelovLogMin_smul_body L hK hc i
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- **Average slope dilation shift law**: in positive rank, dilating `K` by `c > 0` shifts the
average logarithmic-minima slope `arakelovLogMinAvg` by `Real.log c`. -/
theorem arakelovLogMinAvg_smul_body (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (hn : 0 < finrank ℝ E)
    {c : ℝ} (hc : 0 < c) :
    arakelovLogMinAvg L (c • K) = arakelovLogMinAvg L K + Real.log c := by
  have hne : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [arakelovLogMinAvg, arakelovLogMinSum_smul_body L hK hc, add_div,
    mul_div_cancel_left₀ _ hne, ← arakelovLogMinAvg]

/-- **Slope-gap dilation invariance**: pairwise logarithmic-minima slope gaps are invariant under
all positive dilations of the convex body `K`. -/
theorem arakelovLogMinGap_smul_body (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) {c : ℝ} (hc : 0 < c)
    (i j : Fin (finrank ℝ E)) :
    arakelovLogMinGap L (c • K) i j = arakelovLogMinGap L K i j := by
  rw [arakelovLogMinGap, arakelovLogMin_smul_body L hK hc i,
    arakelovLogMin_smul_body L hK hc j, arakelovLogMinGap]
  ring

/-- **Lattice scaling shift law**: scaling the lattice `L` by `c > 0` via `(c • id)` shifts every
logarithmic successive minimum downward by `Real.log c`. -/
theorem arakelovLogMin_smul_lattice (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) {c : ℝ} (hc : 0 < c)
    (i : Fin (finrank ℝ E)) :
    arakelovLogMin (L.map (((c • LinearMap.id : E →ₗ[ℝ] E)).restrictScalars ℤ)) K i =
      arakelovLogMin L K i - Real.log c := by
  let f : E →L[ℝ] E := c • ContinuousLinearMap.id ℝ E
  have hf_inj : Function.Injective f := fun _ _ hxy ↦ smul_right_injective E hc.ne' hxy
  have hf_coe : (f : E →ₗ[ℝ] E) = c • LinearMap.id := rfl
  have hK_map : (c⁻¹ • K).map f = K := by
    apply ConvexBody.ext
    ext x
    simp only [ConvexBody.coe_map, ConvexBody.coe_smul, Set.mem_image,
      Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc.ne'), inv_inv, f,
      smul_apply, ContinuousLinearMap.id_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨c⁻¹ • x, by rwa [smul_inv_smul₀ hc.ne'], smul_inv_smul₀ hc.ne' x⟩
  have hmap := arakelovLogMin_map L (c⁻¹ • K) hf_inj (rfl : (i : ℕ) = i)
  rw [hK_map, hf_coe] at hmap
  rw [hmap, arakelovLogMin_smul_body L hK (inv_pos.2 hc) i, Real.log_inv, sub_eq_add_neg]

/-- **Maximal slope dominates average slope**: for `0 < finrank ℝ E`, the average logarithmic
minimum `arakelovLogMinAvg L K` is bounded above by the first logarithmic minimum
`arakelovLogMin L K ⟨0, hn⟩`. -/
theorem arakelovLogMinAvg_le_first (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (hn : 0 < finrank ℝ E) :
    arakelovLogMinAvg L K ≤ arakelovLogMin L K ⟨0, hn⟩ := by
  have hr_pos : (0 : ℝ) < (finrank ℝ E : ℝ) := Nat.cast_pos.2 hn
  rw [arakelovLogMinAvg, div_le_iff₀ hr_pos, arakelovLogMinSum]
  calc ∑ i : Fin (finrank ℝ E), arakelovLogMin L K i
      ≤ ∑ _i : Fin (finrank ℝ E), arakelovLogMin L K ⟨0, hn⟩ :=
        Finset.sum_le_sum fun i _ ↦
          arakelovLogMin_antitone L hK (Fin.mk_le_mk.2 (Nat.zero_le i.val))
    _ = arakelovLogMin L K ⟨0, hn⟩ * (finrank ℝ E : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- **Minimal slope is bounded by average slope**: for `0 < finrank ℝ E`, the last logarithmic
minimum `arakelovLogMin L K ⟨finrank ℝ E - 1, _⟩` is bounded above by `arakelovLogMinAvg L K`. -/
theorem arakelovLogMin_last_le_avg (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (hn : 0 < finrank ℝ E) :
    arakelovLogMin L K ⟨finrank ℝ E - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ arakelovLogMinAvg L K := by
  have hr_pos : (0 : ℝ) < (finrank ℝ E : ℝ) := Nat.cast_pos.2 hn
  rw [arakelovLogMinAvg, le_div_iff₀ hr_pos, arakelovLogMinSum]
  calc arakelovLogMin L K ⟨finrank ℝ E - 1, Nat.sub_lt hn zero_lt_one⟩ * (finrank ℝ E : ℝ)
      = ∑ _i : Fin (finrank ℝ E),
          arakelovLogMin L K ⟨finrank ℝ E - 1, Nat.sub_lt hn zero_lt_one⟩ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i : Fin (finrank ℝ E), arakelovLogMin L K i :=
        Finset.sum_le_sum fun i _ ↦
          arakelovLogMin_antitone L hK (Fin.mk_le_mk.2 (Nat.le_sub_one_of_lt i.isLt))

/-- The excess of the first logarithmic minimum over the average slope is bounded by the total
spread `arakelovLogMinGap L K ⟨0, hn⟩ ⟨finrank ℝ E - 1, _⟩`. -/
theorem arakelovLogMin_first_sub_avg_le_gap (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    (hn : 0 < finrank ℝ E) :
    arakelovLogMin L K ⟨0, hn⟩ - arakelovLogMinAvg L K ≤
      arakelovLogMinGap L K ⟨0, hn⟩ ⟨finrank ℝ E - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  rw [arakelovLogMinGap]
  exact sub_le_sub_left (arakelovLogMin_last_le_avg L hK hn) _

/-- **Exponential rank-threshold characterization**: `-t ≤ arakelovLogMin L K i` holds if and only
if the lattice vectors in `Real.exp t • K` span an `ℝ`-subspace of dimension at least `i + 1`. -/
theorem arakelovLogMin_le_iff_finrank_exp_smul (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    (i : Fin (finrank ℝ E)) (t : ℝ) :
    -t ≤ arakelovLogMin L K i ↔
      (i : ℕ) + 1 ≤ finrank ℝ (span ℝ ((L : Set E) ∩ Real.exp t • (K : Set E))) := by
  rw [arakelovLogMin, neg_le_neg_iff, Real.log_le_iff_le_exp (successiveMin_pos L hK i),
    successiveMin_le_iff_finrank L hK (Real.exp_pos t).le]

/-- **Small-section positivity criterion**: in positive rank, `0 ≤ arakelovLogMin L K ⟨0, hn⟩`
holds if and only if `L` contains a nonzero lattice vector in `K`. -/
theorem arakelovLogMin_first_nonneg_iff_exists_ne_zero_mem (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hn : 0 < finrank ℝ E) :
    0 ≤ arakelovLogMin L K ⟨0, hn⟩ ↔ ∃ x ∈ L, x ≠ 0 ∧ x ∈ (K : Set E) := by
  rw [arakelovLogMin, Left.nonneg_neg_iff,
    Real.log_nonpos_iff (successiveMin_nonneg L K ⟨0, hn⟩),
    successiveMin_zero_le_iff L hK hn zero_le_one]
  simp only [one_smul]

end DefinitionsAndStructure

/-! ### 2. Two-Sided Minkowski Second Theorem Log-Slope Sandwich -/

section MinkowskiSlopeSandwich

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma measure_toReal_pos_of_zero_mem_interior (μ : Measure E) [μ.IsAddHaarMeasure]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) :
    0 < (μ K).toReal := by
  have h_open_pos : 0 < μ (interior (K : Set E)) := isOpen_interior.measure_pos μ ⟨0, hK⟩
  have h_pos : 0 < μ (K : Set E) := h_open_pos.trans_le (measure_mono interior_subset)
  exact ENNReal.toReal_pos h_pos.ne' K.isCompact.measure_lt_top.ne

/-- **Minkowski second theorem log-slope lower bound** (Gillet–Soulé 1991): for any additive Haar
measure `μ` on `E`, full discrete `ℤ`-lattice `L ⊆ E`, and origin-symmetric convex body `K` with
`0 ∈ interior K`,
`-Real.log (ZLattice.covolume L μ) + Real.log (μ K).toReal - (finrank ℝ E : ℝ) * Real.log 2 ≤
arakelovLogMinSum L K`. -/
theorem arakelovLogMinSum_ge_neg_log_covolume (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (hsymm : ∀ x ∈ K, -x ∈ K) :
    -Real.log (ZLattice.covolume L μ) + Real.log (μ K).toReal -
        (finrank ℝ E : ℝ) * Real.log 2 ≤
      arakelovLogMinSum L K := by
  have hprod_pos : 0 < ∏ i : Fin (finrank ℝ E), successiveMin L K i :=
    Finset.prod_pos fun i _ ↦ successiveMin_pos L hK i
  have hvol_pos : 0 < (μ K).toReal := measure_toReal_pos_of_zero_mem_interior μ hK
  have hcov_pos : 0 < ZLattice.covolume L μ := ZLattice.covolume_pos L μ
  have hmink : (∏ i, successiveMin L K i) * (μ K).toReal ≤
      (2 : ℝ) ^ finrank ℝ E * ZLattice.covolume L μ := by
    rw [← measureReal_def]
    exact prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume L μ hsymm
  have hlog := Real.log_le_log (mul_pos hprod_pos hvol_pos) hmink
  rw [Real.log_mul hprod_pos.ne' hvol_pos.ne',
    Real.log_mul (pow_ne_zero _ two_ne_zero) hcov_pos.ne', Real.log_pow] at hlog
  rw [arakelovLogMinSum_eq_neg_log_prod L hK]
  linarith

/-- **Minkowski second theorem log-slope upper bound** (Gillet–Soulé 1991): for any additive Haar
measure `μ` on `E`, full discrete `ℤ`-lattice `L ⊆ E`, and origin-symmetric convex body `K` with
`0 ∈ interior K`,
`arakelovLogMinSum L K ≤ -Real.log (ZLattice.covolume L μ) + Real.log (μ K).toReal -
(finrank ℝ E : ℝ) * Real.log 2 + Real.log (Nat.factorial (finrank ℝ E))`. -/
theorem arakelovLogMinSum_le_neg_log_covolume_add_log_factorial (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (hsymm : ∀ x ∈ K, -x ∈ K) :
    arakelovLogMinSum L K ≤
      -Real.log (ZLattice.covolume L μ) + Real.log (μ K).toReal -
        (finrank ℝ E : ℝ) * Real.log 2 + Real.log (Nat.factorial (finrank ℝ E)) := by
  have hprod_pos : 0 < ∏ i : Fin (finrank ℝ E), successiveMin L K i :=
    Finset.prod_pos fun i _ ↦ successiveMin_pos L hK i
  have hvol_pos : 0 < (μ K).toReal := measure_toReal_pos_of_zero_mem_interior μ hK
  have hcov_pos : 0 < ZLattice.covolume L μ := ZLattice.covolume_pos L μ
  have hfac_pos : (0 : ℝ) < (Nat.factorial (finrank ℝ E) : ℝ) :=
    Nat.cast_pos.2 (Nat.factorial_pos _)
  have htwo_pos : (0 : ℝ) < (2 : ℝ) ^ finrank ℝ E := pow_pos zero_lt_two _
  have hmink : (2 : ℝ) ^ finrank ℝ E / (Nat.factorial (finrank ℝ E) : ℝ) *
        ZLattice.covolume L μ ≤
      (∏ i, successiveMin L K i) * (μ K).toReal := by
    rw [← measureReal_def]
    exact two_pow_div_factorial_mul_covolume_le_prod_successiveMin_mul_measureReal L μ hK hsymm
  have hlog := Real.log_le_log (mul_pos (div_pos htwo_pos hfac_pos) hcov_pos) hmink
  rw [Real.log_mul (div_pos htwo_pos hfac_pos).ne' hcov_pos.ne',
    Real.log_div htwo_pos.ne' hfac_pos.ne', Real.log_pow,
    Real.log_mul hprod_pos.ne' hvol_pos.ne'] at hlog
  rw [arakelovLogMinSum_eq_neg_log_prod L hK]
  linarith

/-- **Two-sided Gillet–Soulé / Minkowski log-slope sandwich** comparing `arakelovLogMinSum L K`
with `-Real.log (ZLattice.covolume L μ) + Real.log (μ K).toReal` up to the sharp dimensional
constants `-r log 2` and `-r log 2 + log (r!)`. -/
theorem arakelovLogMinSum_minkowski_bounds (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (hsymm : ∀ x ∈ K, -x ∈ K) :
    -Real.log (ZLattice.covolume L μ) + Real.log (μ K).toReal -
        (finrank ℝ E : ℝ) * Real.log 2 ≤ arakelovLogMinSum L K ∧
    arakelovLogMinSum L K ≤
      -Real.log (ZLattice.covolume L μ) + Real.log (μ K).toReal -
        (finrank ℝ E : ℝ) * Real.log 2 + Real.log (Nat.factorial (finrank ℝ E)) :=
  ⟨arakelovLogMinSum_ge_neg_log_covolume L μ hK hsymm,
    arakelovLogMinSum_le_neg_log_covolume_add_log_factorial L μ hK hsymm⟩

/-- **Normalized average-slope Minkowski sandwich** in positive dimension `0 < finrank ℝ E`. -/
theorem arakelovLogMinAvg_minkowski_bounds (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (hsymm : ∀ x ∈ K, -x ∈ K)
    (hn : 0 < finrank ℝ E) :
    (-Real.log (ZLattice.covolume L μ) + Real.log (μ K).toReal) / (finrank ℝ E : ℝ) -
        Real.log 2 ≤ arakelovLogMinAvg L K ∧
    arakelovLogMinAvg L K ≤
      (-Real.log (ZLattice.covolume L μ) + Real.log (μ K).toReal) / (finrank ℝ E : ℝ) -
        Real.log 2 + Real.log (Nat.factorial (finrank ℝ E)) / (finrank ℝ E : ℝ) := by
  have hr_pos : (0 : ℝ) < (finrank ℝ E : ℝ) := Nat.cast_pos.2 hn
  have hr_ne : (finrank ℝ E : ℝ) ≠ 0 := hr_pos.ne'
  obtain ⟨hlo, hhi⟩ := arakelovLogMinSum_minkowski_bounds L μ hK hsymm
  rw [arakelovLogMinAvg]
  constructor
  · have hdiv := div_le_div_of_nonneg_right hlo hr_pos.le
    rwa [sub_div, mul_div_cancel_left₀ _ hr_ne] at hdiv
  · have hdiv := div_le_div_of_nonneg_right hhi hr_pos.le
    rwa [add_div, sub_div, mul_div_cancel_left₀ _ hr_ne] at hdiv

/-- **Gillet–Soulé's first-minimum slope lower bound**: for `0 < finrank ℝ E`, the top logarithmic
minimum `arakelovLogMin L K ⟨0, hn⟩` exceeds the normalized covolume slope minus `Real.log 2`:
`(-Real.log (ZLattice.covolume L μ) + Real.log (μ K).toReal) / (finrank ℝ E : ℝ) - Real.log 2 ≤
arakelovLogMin L K ⟨0, hn⟩`. -/
theorem arakelovLogMin_first_ge_slope_sub_log_two (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (hsymm : ∀ x ∈ K, -x ∈ K)
    (hn : 0 < finrank ℝ E) :
    (-Real.log (ZLattice.covolume L μ) + Real.log (μ K).toReal) / (finrank ℝ E : ℝ) -
        Real.log 2 ≤
      arakelovLogMin L K ⟨0, hn⟩ :=
  (arakelovLogMinAvg_minkowski_bounds L μ hK hsymm hn).1.trans
    (arakelovLogMinAvg_le_first L hK hn)

/-- **Arakelov Minkowski existence corollary**: whenever the normalized covolume slope is at least
`Real.log 2`, Gillet–Soulé's first-minimum bound forces `0 ≤ arakelovLogMin L K ⟨0, hn⟩` and hence
produces a nonzero lattice vector in `K`. -/
theorem arakelovLogMin_exists_ne_zero_mem_of_covolume_slope_ge (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (hsymm : ∀ x ∈ K, -x ∈ K)
    (hn : 0 < finrank ℝ E)
    (hslope : Real.log 2 ≤
      (-Real.log (ZLattice.covolume L μ) + Real.log (μ K).toReal) / (finrank ℝ E : ℝ)) :
    ∃ x ∈ L, x ≠ 0 ∧ x ∈ (K : Set E) := by
  rw [← arakelovLogMin_first_nonneg_iff_exists_ne_zero_mem L hK hn]
  have h1 := arakelovLogMin_first_ge_slope_sub_log_two L μ hK hsymm hn
  linarith

end MinkowskiSlopeSandwich

/-! ### 3. Asymptotic Exponential Dilation Growth via Henk's Sandwich -/

section ExponentialDilationGrowth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma max_one_exp_div_successiveMin_eq {L : Submodule ℤ E} [DiscreteTopology L]
    [IsZLattice ℝ L] {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    (t : ℝ) (i : Fin (finrank ℝ E)) :
    max 1 (Real.exp t / successiveMin L K i) =
      Real.exp (max 0 (t + arakelovLogMin L K i)) := by
  have hmono : Monotone Real.exp := fun _ _ hab ↦ Real.exp_le_exp.2 hab
  rw [hmono.map_max, Real.exp_zero, arakelovLogMin, ← sub_eq_add_neg, Real.exp_sub,
    Real.exp_log (successiveMin_pos L hK i)]

private lemma log_prod_max_one_exp_div_successiveMin {L : Submodule ℤ E} [DiscreteTopology L]
    [IsZLattice ℝ L] {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (t : ℝ) :
    Real.log (∏ i : Fin (finrank ℝ E), max 1 (Real.exp t / successiveMin L K i)) =
      ∑ i : Fin (finrank ℝ E), max 0 (t + arakelovLogMin L K i) := by
  have hcongr : (∏ i : Fin (finrank ℝ E), max 1 (Real.exp t / successiveMin L K i)) =
      ∏ i : Fin (finrank ℝ E), Real.exp (max 0 (t + arakelovLogMin L K i)) :=
    Finset.prod_congr rfl fun i _ ↦ max_one_exp_div_successiveMin_eq hK t i
  rw [hcongr, Real.log_prod (fun i _ ↦ (Real.exp_pos _).ne')]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Real.log_exp _

/-- **Gillet–Soulé Harder–Narasimhan positive-part lattice count** (valid for ALL `t : ℝ`):
for a full discrete `ℤ`-lattice `L ⊆ E` and an origin-symmetric convex body `K` with
`0 ∈ interior K`, `Real.log (((L : Set E) ∩ Real.exp t • K).ncard)` agrees with the positive-part
slope sum `∑ i, max 0 (t + arakelovLogMin L K i)` up to explicit dimensional constants. -/
theorem arakelovLogMin_log_ncard_exp_smul_pos_part_bounds (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hsymm : ∀ x ∈ K, -x ∈ K) (t : ℝ) :
    -(finrank ℝ E : ℝ) * Real.log (max 1 (finrank ℝ E : ℝ)) +
        ∑ i : Fin (finrank ℝ E), max 0 (t + arakelovLogMin L K i) ≤
      Real.log (((L : Set E) ∩ Real.exp t • (K : Set E)).ncard : ℝ) ∧
    Real.log (((L : Set E) ∩ Real.exp t • (K : Set E)).ncard : ℝ) ≤
      (finrank ℝ E : ℝ) * Real.log (2 * (1 + (finrank ℝ E : ℝ) ^ 2)) +
        ∑ i : Fin (finrank ℝ E), max 0 (t + arakelovLogMin L K i) := by
  have hlo_raw := prod_max_one_div_successiveMin_le_ncard_smul_inter L hK hsymm (Real.exp_pos t)
  have hhi_raw := ncard_smul_inter_le_prod_max_one_div_successiveMin L hK hsymm (Real.exp_pos t)
  have hmax_pos : 0 < max 1 (finrank ℝ E : ℝ) := lt_max_of_lt_left zero_lt_one
  have hzpow_pos : 0 < (max 1 (finrank ℝ E : ℝ)) ^ (-(finrank ℝ E : ℤ)) :=
    zpow_pos hmax_pos _
  have hprod_pos : 0 < ∏ i : Fin (finrank ℝ E), max 1 (Real.exp t / successiveMin L K i) :=
    Finset.prod_pos fun _ _ ↦ lt_max_of_lt_left zero_lt_one
  have hlhs_pos : 0 < (max 1 (finrank ℝ E : ℝ)) ^ (-(finrank ℝ E : ℤ)) *
      ∏ i : Fin (finrank ℝ E), max 1 (Real.exp t / successiveMin L K i) :=
    mul_pos hzpow_pos hprod_pos
  have hncard_pos : 0 < (((L : Set E) ∩ Real.exp t • (K : Set E)).ncard : ℝ) :=
    hlhs_pos.trans_le hlo_raw
  have hbase_pos : (0 : ℝ) < 2 * (1 + (finrank ℝ E : ℝ) ^ 2) := by positivity
  have hpow_pos : (0 : ℝ) < (2 * (1 + (finrank ℝ E : ℝ) ^ 2)) ^ finrank ℝ E :=
    pow_pos hbase_pos _
  constructor
  · have hlog := Real.log_le_log hlhs_pos hlo_raw
    rw [Real.log_mul hzpow_pos.ne' hprod_pos.ne', Real.log_zpow, Int.cast_neg, Int.cast_natCast,
      log_prod_max_one_exp_div_successiveMin hK t] at hlog
    exact hlog
  · have hlog := Real.log_le_log hncard_pos hhi_raw
    rw [Real.log_mul hpow_pos.ne' hprod_pos.ne', Real.log_pow,
      log_prod_max_one_exp_div_successiveMin hK t] at hlog
    exact hlog

/-- **Explicit two-sided `O_r(1)` exponential dilation bounds above the minimal slope threshold**:
for `0 < finrank ℝ E` and `t ≥ -arakelovLogMin L K ⟨finrank ℝ E - 1, _⟩`, all Harder–Narasimhan
summands are active (`0 ≤ t + ν_i`), so `Real.log (((L : Set E) ∩ Real.exp t • K).ncard)` equals
`(finrank ℝ E : ℝ) * t + arakelovLogMinSum L K` up to `[-r log r, +r log (2(1 + r^2))]`. -/
theorem arakelovLogMin_log_ncard_exp_smul_bounds_of_ge (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hsymm : ∀ x ∈ K, -x ∈ K) (hn : 0 < finrank ℝ E)
    {t : ℝ} (ht : -arakelovLogMin L K ⟨finrank ℝ E - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ t) :
    (finrank ℝ E : ℝ) * t + arakelovLogMinSum L K -
        (finrank ℝ E : ℝ) * Real.log (finrank ℝ E : ℝ) ≤
      Real.log (((L : Set E) ∩ Real.exp t • (K : Set E)).ncard : ℝ) ∧
    Real.log (((L : Set E) ∩ Real.exp t • (K : Set E)).ncard : ℝ) ≤
      (finrank ℝ E : ℝ) * t + arakelovLogMinSum L K +
        (finrank ℝ E : ℝ) * Real.log (2 * (1 + (finrank ℝ E : ℝ) ^ 2)) := by
  obtain ⟨hlo, hhi⟩ := arakelovLogMin_log_ncard_exp_smul_pos_part_bounds L hK hsymm t
  have h1r : (1 : ℝ) ≤ (finrank ℝ E : ℝ) := by exact_mod_cast hn
  have hmax_r : max 1 (finrank ℝ E : ℝ) = (finrank ℝ E : ℝ) := max_eq_right h1r
  have hsum : ∑ i : Fin (finrank ℝ E), max 0 (t + arakelovLogMin L K i) =
      (finrank ℝ E : ℝ) * t + arakelovLogMinSum L K := by
    have hcongr : ∑ i : Fin (finrank ℝ E), max 0 (t + arakelovLogMin L K i) =
        ∑ i : Fin (finrank ℝ E), (t + arakelovLogMin L K i) := by
      refine Finset.sum_congr rfl fun i _ ↦ max_eq_right ?_
      have hlast_le : arakelovLogMin L K ⟨finrank ℝ E - 1, Nat.sub_lt hn zero_lt_one⟩ ≤
          arakelovLogMin L K i :=
        arakelovLogMin_antitone L hK (Fin.mk_le_mk.2 (Nat.le_sub_one_of_lt i.isLt))
      linarith
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, arakelovLogMinSum]
  rw [hmax_r, hsum] at hlo
  rw [hsum] at hhi
  exact ⟨by linarith, by linarith⟩

/-- **Symmetric `O_r(1)` exponential dilation error bound**: for `0 < finrank ℝ E` and every
`t ≥ -arakelovLogMin L K ⟨finrank ℝ E - 1, _⟩`,
`|Real.log (((L : Set E) ∩ Real.exp t • K).ncard) - ((finrank ℝ E : ℝ) * t + arakelovLogMinSum L K)|
≤ (finrank ℝ E : ℝ) * Real.log (2 * (1 + (finrank ℝ E : ℝ) ^ 2))`. -/
theorem arakelovLogMin_abs_log_ncard_exp_smul_sub_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hsymm : ∀ x ∈ K, -x ∈ K) (hn : 0 < finrank ℝ E)
    {t : ℝ} (ht : -arakelovLogMin L K ⟨finrank ℝ E - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ t) :
    |Real.log (((L : Set E) ∩ Real.exp t • (K : Set E)).ncard : ℝ) -
        ((finrank ℝ E : ℝ) * t + arakelovLogMinSum L K)| ≤
      (finrank ℝ E : ℝ) * Real.log (2 * (1 + (finrank ℝ E : ℝ) ^ 2)) := by
  obtain ⟨hlo, hhi⟩ := arakelovLogMin_log_ncard_exp_smul_bounds_of_ge L hK hsymm hn ht
  have hr_pos : (0 : ℝ) < (finrank ℝ E : ℝ) := Nat.cast_pos.2 hn
  have h1r : (1 : ℝ) ≤ (finrank ℝ E : ℝ) := by exact_mod_cast hn
  have hr_le : (finrank ℝ E : ℝ) ≤ 2 * (1 + (finrank ℝ E : ℝ) ^ 2) := by nlinarith
  have hlog_le : Real.log (finrank ℝ E : ℝ) ≤ Real.log (2 * (1 + (finrank ℝ E : ℝ) ^ 2)) :=
    Real.log_le_log hr_pos hr_le
  have hmul_le : (finrank ℝ E : ℝ) * Real.log (finrank ℝ E : ℝ) ≤
      (finrank ℝ E : ℝ) * Real.log (2 * (1 + (finrank ℝ E : ℝ) ^ 2)) :=
    mul_le_mul_of_nonneg_left hlog_le hr_pos.le
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Arithmetic Riemann–Roch exponential dilation estimate**: combining Henk's counting bound with
Minkowski's second theorem compares `Real.log (((L : Set E) ∩ Real.exp t • K).ncard)` directly to
`(finrank ℝ E : ℝ) * t - Real.log (ZLattice.covolume L μ) + Real.log (μ K).toReal -
(finrank ℝ E : ℝ) * Real.log 2` for all `t ≥ -arakelovLogMin L K ⟨finrank ℝ E - 1, _⟩`. -/
theorem arakelovLogMin_abs_log_ncard_exp_smul_covolume_le [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure] {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hsymm : ∀ x ∈ K, -x ∈ K) (hn : 0 < finrank ℝ E)
    {t : ℝ} (ht : -arakelovLogMin L K ⟨finrank ℝ E - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ t) :
    |Real.log (((L : Set E) ∩ Real.exp t • (K : Set E)).ncard : ℝ) -
        ((finrank ℝ E : ℝ) * t - Real.log (ZLattice.covolume L μ) + Real.log (μ K).toReal -
          (finrank ℝ E : ℝ) * Real.log 2)| ≤
      (finrank ℝ E : ℝ) * Real.log (2 * (1 + (finrank ℝ E : ℝ) ^ 2)) +
        Real.log (Nat.factorial (finrank ℝ E)) := by
  have habs := arakelovLogMin_abs_log_ncard_exp_smul_sub_le L hK hsymm hn ht
  obtain ⟨hmlo, hmhi⟩ := arakelovLogMinSum_minkowski_bounds L μ hK hsymm
  have hfac_nn : 0 ≤ Real.log (Nat.factorial (finrank ℝ E) : ℝ) :=
    Real.log_natCast_nonneg _
  rw [abs_le] at habs ⊢
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

/-- **Unconditional asymptotic exponential dilation slope limit**: for any full discrete
`ℤ`-lattice `L ⊆ E` and origin-symmetric convex body `K : ConvexBody E` with `0 ∈ interior K`
(including in dimension `0`),
`Tendsto (fun t : ℝ ↦ Real.log (((L : Set E) ∩ Real.exp t • (K : Set E)).ncard : ℝ) / t) atTop
(𝓝 (finrank ℝ E : ℝ))`. -/
theorem arakelovLogMin_tendsto_log_ncard_exp_smul_div_atTop (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hsymm : ∀ x ∈ K, -x ∈ K) :
    Tendsto
      (fun t : ℝ ↦ Real.log (((L : Set E) ∩ Real.exp t • (K : Set E)).ncard : ℝ) / t)
      atTop (𝓝 (finrank ℝ E : ℝ)) := by
  have := ConvexBody.finiteDimensional_of_zero_mem_interior hK
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with hd0 | hn
  · have hsub : Subsingleton E := Module.finrank_zero_iff.1 hd0
    have hconst : (fun t : ℝ ↦
        Real.log (((L : Set E) ∩ Real.exp t • (K : Set E)).ncard : ℝ) / t) =
        fun _ : ℝ ↦ (0 : ℝ) := by
      ext t
      have hset : (L : Set E) ∩ Real.exp t • (K : Set E) = ({0} : Set E) := by
        ext x
        simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
        refine ⟨fun _ ↦ Subsingleton.elim x 0, ?_⟩
        rintro rfl
        exact ⟨L.zero_mem, 0, interior_subset hK, smul_zero _⟩
      rw [hset, Set.ncard_singleton, Nat.cast_one, Real.log_one, zero_div]
    rw [hd0, Nat.cast_zero, hconst]
    exact tendsto_const_nhds
  · set r : ℝ := (finrank ℝ E : ℝ)
    set S : ℝ := arakelovLogMinSum L K
    set C : ℝ := r * Real.log (2 * (1 + r ^ 2))
    set T₀ : ℝ := max 1 (-arakelovLogMin L K ⟨finrank ℝ E - 1, Nat.sub_lt hn zero_lt_one⟩)
    let rem : ℝ → ℝ := fun t ↦
      Real.log (((L : Set E) ∩ Real.exp t • (K : Set E)).ncard : ℝ) - r * t
    have hrem_lo : ∀ᶠ t in atTop, S - C ≤ rem t := by
      filter_upwards [eventually_ge_atTop T₀] with t ht
      have ht_min : -arakelovLogMin L K ⟨finrank ℝ E - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ t :=
        (le_max_right _ _).trans ht
      have habs := arakelovLogMin_abs_log_ncard_exp_smul_sub_le L hK hsymm hn ht_min
      rw [abs_le] at habs
      dsimp only [rem, r, S, C]
      linarith [habs.1]
    have hrem_hi : ∀ᶠ t in atTop, rem t ≤ S + C := by
      filter_upwards [eventually_ge_atTop T₀] with t ht
      have ht_min : -arakelovLogMin L K ⟨finrank ℝ E - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ t :=
        (le_max_right _ _).trans ht
      have habs := arakelovLogMin_abs_log_ncard_exp_smul_sub_le L hK hsymm hn ht_min
      rw [abs_le] at habs
      dsimp only [rem, r, S, C]
      linarith [habs.2]
    have hdiv_zero : Tendsto (fun t : ℝ ↦ rem t / t) atTop (𝓝 0) :=
      tendsto_bdd_div_atTop_nhds_zero hrem_lo hrem_hi tendsto_id
    have hadd : Tendsto (fun t : ℝ ↦ r + rem t / t) atTop (𝓝 r) := by
      simpa only [add_zero] using tendsto_const_nhds.add hdiv_zero
    refine hadd.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [rem]
    field_simp [ht.ne']
    ring

end ExponentialDilationGrowth

/-! ### 4. Concrete Planar Witnesses and Sharpness on `ℤ² ⊂ Fin 2 → ℝ` -/

section PlanarSharpnessWitnesses

/-- The standard planar integer lattice `ℤ² = span ℤ (range (Pi.basisFun ℝ (Fin 2)))` in
`Fin 2 → ℝ`. -/
noncomputable abbrev arakelovLogMinStdLattice2 : Submodule ℤ (Fin 2 → ℝ) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))

/-- The standard planar sup-norm unit square `[-1, 1]²` in `Fin 2 → ℝ`, packaged as a
`ConvexBody`. -/
noncomputable def arakelovLogMinStdBox2 : ConvexBody (Fin 2 → ℝ) where
  carrier := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1
  convex' := convex_pi fun _ _ ↦ convex_Icc (-1 : ℝ) 1
  isCompact' := isCompact_univ_pi fun _ ↦ isCompact_Icc
  nonempty' := ⟨0, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩

/-- The standard planar `ℓ¹` cross-polytope `{x : Fin 2 → ℝ | |x 0| + |x 1| ≤ 1}`, packaged as a
`ConvexBody`. -/
noncomputable def arakelovLogMinStdCross2 : ConvexBody (Fin 2 → ℝ) where
  carrier := TauCeti.l1Ball (Fin 2)
  convex' := TauCeti.convex_l1Ball (Fin 2)
  isCompact' := TauCeti.isCompact_l1Ball (Fin 2)
  nonempty' := ⟨0, interior_subset (TauCeti.zero_mem_interior_l1Ball (Fin 2))⟩

/-- Carrier identity for `arakelovLogMinStdBox2`. -/
@[simp]
theorem arakelovLogMinStdBox2_coe_eq_pi_Icc :
    (arakelovLogMinStdBox2 : Set (Fin 2 → ℝ)) =
      Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1 :=
  rfl

/-- Carrier identity for `arakelovLogMinStdCross2`. -/
@[simp]
theorem arakelovLogMinStdCross2_coe_eq_l1Ball :
    (arakelovLogMinStdCross2 : Set (Fin 2 → ℝ)) = TauCeti.l1Ball (Fin 2) :=
  rfl

private lemma zero_mem_interior_stdBox2 :
    (0 : Fin 2 → ℝ) ∈ interior (arakelovLogMinStdBox2 : Set (Fin 2 → ℝ)) := by
  rw [arakelovLogMinStdBox2_coe_eq_pi_Icc, mem_interior]
  refine ⟨Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (-1 : ℝ) 1,
    Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Icc_self,
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo,
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩

private lemma zero_mem_interior_stdCross2 :
    (0 : Fin 2 → ℝ) ∈ interior (arakelovLogMinStdCross2 : Set (Fin 2 → ℝ)) := by
  rw [arakelovLogMinStdCross2_coe_eq_l1Ball]
  exact TauCeti.zero_mem_interior_l1Ball (Fin 2)

/-- The covolume of `ℤ² ⊂ Fin 2 → ℝ` with respect to product Lebesgue measure is `1`. -/
@[simp]
theorem arakelovLogMinStdLattice2_covolume :
    ZLattice.covolume arakelovLogMinStdLattice2 volume = 1 := by
  let e := Pi.basisFun ℝ (Fin 2)
  rw [ZLattice.covolume_eq_measure_fundamentalDomain arakelovLogMinStdLattice2 volume
      (ZSpan.isAddFundamentalDomain e volume),
    ZSpan.volume_real_fundamentalDomain, ← Pi.basisFun_det_apply, Basis.det_self, abs_one]

/-- The Lebesgue volume of `[-1, 1]² ⊂ Fin 2 → ℝ` is `4`. -/
theorem arakelovLogMinStdBox2_volume_toReal :
    (volume (arakelovLogMinStdBox2 : Set (Fin 2 → ℝ))).toReal = 4 := by
  rw [arakelovLogMinStdBox2_coe_eq_pi_Icc, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc, Fin.prod_univ_two]
  norm_num

/-- The Lebesgue volume of the planar cross-polytope `{|x 0| + |x 1| ≤ 1}` is `2`. -/
theorem arakelovLogMinStdCross2_volume_toReal :
    (volume (arakelovLogMinStdCross2 : Set (Fin 2 → ℝ))).toReal = 2 := by
  rw [arakelovLogMinStdCross2_coe_eq_l1Ball, TauCeti.volume_l1Ball, Fintype.card_fin]
  have hval : ((2 : ℝ) ^ 2 / (Nat.factorial 2 : ℝ)) = 2 := by
    rw [Nat.factorial_two]
    norm_num
  rw [hval, ENNReal.toReal_ofReal (by norm_num)]

private lemma one_le_norm_of_mem_stdLattice2_ne_zero {v : Fin 2 → ℝ}
    (hvL : v ∈ arakelovLogMinStdLattice2) (hv0 : v ≠ 0) :
    ∃ k : Fin 2, (1 : ℝ) ≤ |v k| := by
  have hne : ∃ k : Fin 2, v k ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (funext h)
  obtain ⟨k, hvk⟩ := hne
  obtain ⟨z, hzk⟩ := ((Pi.basisFun ℝ (Fin 2)).mem_span_iff_repr_mem ℤ v).1 hvL k
  have hvk_eq : v k = (z : ℝ) := by simpa using hzk.symm
  have hz0 : z ≠ 0 := by
    intro hz
    apply hvk
    rw [hvk_eq, hz, Int.cast_zero]
  have h1z : (1 : ℤ) ≤ |z| := Int.one_le_abs hz0
  refine ⟨k, ?_⟩
  rw [hvk_eq, ← Int.cast_abs]
  exact_mod_cast h1z

private lemma successiveMin_stdBox2_eq_one (i : Fin (finrank ℝ (Fin 2 → ℝ))) :
    successiveMin arakelovLogMinStdLattice2 arakelovLogMinStdBox2 i = 1 := by
  have hdim : finrank ℝ (Fin 2 → ℝ) = 2 := finrank_fin_fun ℝ
  have hi_lt : (i : ℕ) < finrank ℝ (Fin 2 → ℝ) := i.isLt
  have hi2 : (i : ℕ) + 1 ≤ 2 := by omega
  let e := Pi.basisFun ℝ (Fin 2)
  let v : Fin ((i : ℕ) + 1) → (Fin 2 → ℝ) := fun j ↦ e (Fin.castLE hi2 j)
  have hv_ind : LinearIndependent ℝ v :=
    e.linearIndependent.comp _ (Fin.castLE_injective hi2)
  have hv_memL : ∀ j, v j ∈ arakelovLogMinStdLattice2 := fun j ↦
    subset_span (Set.mem_range_self (Fin.castLE hi2 j))
  have hv_memK : ∀ j, v j ∈ (1 : ℝ) • (arakelovLogMinStdBox2 : Set (Fin 2 → ℝ)) := by
    intro j
    rw [one_smul, arakelovLogMinStdBox2_coe_eq_pi_Icc]
    intro k _
    dsimp only [v, e]
    rw [Pi.basisFun_apply]
    by_cases hkj : k = Fin.castLE hi2 j
    · rw [hkj, Pi.single_eq_same]
      exact ⟨by norm_num, by norm_num⟩
    · rw [Pi.single_eq_of_ne hkj]
      exact ⟨by norm_num, by norm_num⟩
  have hle1 : successiveMin arakelovLogMinStdLattice2 arakelovLogMinStdBox2 i ≤ 1 :=
    successiveMin_le zero_le_one hv_ind hv_memL hv_memK
  have hge1 : 1 ≤ successiveMin arakelovLogMinStdLattice2 arakelovLogMinStdBox2 i := by
    obtain ⟨w, hw_ind, hwLK⟩ := (successiveMin_le_iff arakelovLogMinStdLattice2
      zero_mem_interior_stdBox2 (successiveMin_nonneg _ _ i)).1 le_rfl
    obtain ⟨k, hk1⟩ := one_le_norm_of_mem_stdLattice2_ne_zero (hwLK 0).1 (hw_ind.ne_zero 0)
    obtain ⟨u, huK, hu_eq⟩ := Set.mem_smul_set.1 (hwLK 0).2
    have huk : |u k| ≤ 1 := abs_le.2 (huK k (Set.mem_univ k))
    have hlam_nn : 0 ≤ successiveMin arakelovLogMinStdLattice2 arakelovLogMinStdBox2 i :=
      successiveMin_nonneg _ _ i
    have hwk : |w 0 k| ≤ successiveMin arakelovLogMinStdLattice2 arakelovLogMinStdBox2 i := by
      have hwk_eq : w 0 k =
          successiveMin arakelovLogMinStdLattice2 arakelovLogMinStdBox2 i * u k := by
        simpa [Pi.smul_apply, smul_eq_mul] using (congrFun hu_eq k).symm
      rw [hwk_eq, abs_mul, abs_of_nonneg hlam_nn]
      exact mul_le_of_le_one_right hlam_nn huk
    exact hk1.trans hwk
  exact le_antisymm hle1 hge1

private lemma successiveMin_stdCross2_eq_one (i : Fin (finrank ℝ (Fin 2 → ℝ))) :
    successiveMin arakelovLogMinStdLattice2 arakelovLogMinStdCross2 i = 1 := by
  have hdim : finrank ℝ (Fin 2 → ℝ) = 2 := finrank_fin_fun ℝ
  have hi_lt : (i : ℕ) < finrank ℝ (Fin 2 → ℝ) := i.isLt
  have hi2 : (i : ℕ) + 1 ≤ 2 := by omega
  let e := Pi.basisFun ℝ (Fin 2)
  let v : Fin ((i : ℕ) + 1) → (Fin 2 → ℝ) := fun j ↦ e (Fin.castLE hi2 j)
  have hv_ind : LinearIndependent ℝ v :=
    e.linearIndependent.comp _ (Fin.castLE_injective hi2)
  have hv_memL : ∀ j, v j ∈ arakelovLogMinStdLattice2 := fun j ↦
    subset_span (Set.mem_range_self (Fin.castLE hi2 j))
  have hv_memC : ∀ j, v j ∈ (1 : ℝ) • (arakelovLogMinStdCross2 : Set (Fin 2 → ℝ)) := by
    intro j
    rw [one_smul, arakelovLogMinStdCross2_coe_eq_l1Ball, TauCeti.mem_l1Ball]
    dsimp only [v, e]
    rw [Pi.basisFun_apply, Finset.sum_eq_single (Fin.castLE hi2 j)]
    · rw [Pi.single_eq_same, abs_one]
    · intro k _ hkj
      rw [Pi.single_eq_of_ne hkj, abs_zero]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  have hle1 : successiveMin arakelovLogMinStdLattice2 arakelovLogMinStdCross2 i ≤ 1 :=
    successiveMin_le zero_le_one hv_ind hv_memL hv_memC
  have hge1 : 1 ≤ successiveMin arakelovLogMinStdLattice2 arakelovLogMinStdCross2 i := by
    obtain ⟨w, hw_ind, hwLC⟩ := (successiveMin_le_iff arakelovLogMinStdLattice2
      zero_mem_interior_stdCross2 (successiveMin_nonneg _ _ i)).1 le_rfl
    obtain ⟨k, hk1⟩ := one_le_norm_of_mem_stdLattice2_ne_zero (hwLC 0).1 (hw_ind.ne_zero 0)
    obtain ⟨u, huC, hu_eq⟩ := Set.mem_smul_set.1 (hwLC 0).2
    rw [arakelovLogMinStdCross2_coe_eq_l1Ball] at huC
    have hu_sum : ∑ m : Fin 2, |u m| ≤ 1 := (TauCeti.mem_l1Ball (Fin 2) u).1 huC
    have huk : |u k| ≤ 1 :=
      (Finset.single_le_sum (fun m _ ↦ abs_nonneg (u m)) (Finset.mem_univ k)).trans hu_sum
    have hlam_nn : 0 ≤ successiveMin arakelovLogMinStdLattice2 arakelovLogMinStdCross2 i :=
      successiveMin_nonneg _ _ i
    have hwk : |w 0 k| ≤ successiveMin arakelovLogMinStdLattice2 arakelovLogMinStdCross2 i := by
      have hwk_eq : w 0 k =
          successiveMin arakelovLogMinStdLattice2 arakelovLogMinStdCross2 i * u k := by
        simpa [Pi.smul_apply, smul_eq_mul] using (congrFun hu_eq k).symm
      rw [hwk_eq, abs_mul, abs_of_nonneg hlam_nn]
      exact mul_le_of_le_one_right hlam_nn huk
    exact hk1.trans hwk
  exact le_antisymm hle1 hge1

/-- On `(ℤ², [-1, 1]²)`, both logarithmic successive minima vanish (`ν_0 = ν_1 = 0`). -/
@[simp]
theorem arakelovLogMin_stdBox2_eq_zero (i : Fin (finrank ℝ (Fin 2 → ℝ))) :
    arakelovLogMin arakelovLogMinStdLattice2 arakelovLogMinStdBox2 i = 0 := by
  rw [arakelovLogMin, successiveMin_stdBox2_eq_one i, Real.log_one, neg_zero]

/-- On `(ℤ², [-1, 1]²)`, the total logarithmic-minima degree vanishes. -/
@[simp]
theorem arakelovLogMinSum_stdBox2_eq_zero :
    arakelovLogMinSum arakelovLogMinStdLattice2 arakelovLogMinStdBox2 = 0 := by
  simp only [arakelovLogMinSum, arakelovLogMin_stdBox2_eq_zero, Finset.sum_const_zero]

/-- On `(ℤ², [-1, 1]²)`, the average logarithmic-minima slope vanishes. -/
@[simp]
theorem arakelovLogMinAvg_stdBox2_eq_zero :
    arakelovLogMinAvg arakelovLogMinStdLattice2 arakelovLogMinStdBox2 = 0 := by
  rw [arakelovLogMinAvg, arakelovLogMinSum_stdBox2_eq_zero, zero_div]

/-- On `(ℤ², [-1, 1]²)`, every pairwise logarithmic-minima slope gap vanishes (semistability). -/
@[simp]
theorem arakelovLogMinGap_stdBox2_eq_zero (i j : Fin (finrank ℝ (Fin 2 → ℝ))) :
    arakelovLogMinGap arakelovLogMinStdLattice2 arakelovLogMinStdBox2 i j = 0 := by
  rw [arakelovLogMinGap, arakelovLogMin_stdBox2_eq_zero, arakelovLogMin_stdBox2_eq_zero, sub_self]

/-- **Sharpness of Minkowski's lower log-slope bound**: on `ℤ² ⊂ Fin 2 → ℝ` with `[-1, 1]²`,
`-Real.log covol + Real.log vol - 2 * Real.log 2 = 0 + Real.log 4 - 2 * Real.log 2 = 0` equals
`arakelovLogMinSum` with **exact equality**, proving that the `-r * Real.log 2` constant in
`arakelovLogMinSum_ge_neg_log_covolume` cannot be improved. -/
theorem arakelovLogMinSum_stdBox2_attains_minkowski_lower :
    arakelovLogMinSum arakelovLogMinStdLattice2 arakelovLogMinStdBox2 =
      -Real.log (ZLattice.covolume arakelovLogMinStdLattice2 volume) +
        Real.log (volume (arakelovLogMinStdBox2 : Set (Fin 2 → ℝ))).toReal -
        (finrank ℝ (Fin 2 → ℝ) : ℝ) * Real.log 2 := by
  have hlog4 : Real.log (4 : ℝ) = (2 : ℝ) * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow, Nat.cast_ofNat]
  rw [arakelovLogMinSum_stdBox2_eq_zero, arakelovLogMinStdLattice2_covolume,
    arakelovLogMinStdBox2_volume_toReal, finrank_fin_fun, Nat.cast_ofNat, Real.log_one, hlog4]
  ring

/-- **Sharpness of Gillet–Soulé's first-minimum lower bound**: on `(ℤ², [-1, 1]²)`, the top
logarithmic minimum `arakelovLogMin = 0` attains `(-Real.log covol + Real.log vol) / 2 - Real.log 2`
with exact equality. -/
theorem arakelovLogMin_first_stdBox2_attains_lower :
    arakelovLogMin arakelovLogMinStdLattice2 arakelovLogMinStdBox2 ⟨0, finrank_pos⟩ =
      (-Real.log (ZLattice.covolume arakelovLogMinStdLattice2 volume) +
          Real.log (volume (arakelovLogMinStdBox2 : Set (Fin 2 → ℝ))).toReal) /
        (finrank ℝ (Fin 2 → ℝ) : ℝ) - Real.log 2 := by
  have hlog4 : Real.log (4 : ℝ) = (2 : ℝ) * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow, Nat.cast_ofNat]
  rw [arakelovLogMin_stdBox2_eq_zero, arakelovLogMinStdLattice2_covolume,
    arakelovLogMinStdBox2_volume_toReal, finrank_fin_fun, Nat.cast_ofNat, Real.log_one, hlog4]
  ring

/-- On `(ℤ², {|x 0| + |x 1| ≤ 1})`, both logarithmic successive minima vanish (`ν_0 = ν_1 = 0`). -/
@[simp]
theorem arakelovLogMin_stdCross2_eq_zero (i : Fin (finrank ℝ (Fin 2 → ℝ))) :
    arakelovLogMin arakelovLogMinStdLattice2 arakelovLogMinStdCross2 i = 0 := by
  rw [arakelovLogMin, successiveMin_stdCross2_eq_one i, Real.log_one, neg_zero]

/-- **Sharpness of Minkowski's upper log-slope bound**: on `ℤ² ⊂ Fin 2 → ℝ` with the planar
cross-polytope `{|x 0| + |x 1| ≤ 1}`, `-Real.log covol + Real.log vol - 2 * Real.log 2 +
Real.log (2!) = 0 + Real.log 2 - 2 * Real.log 2 + Real.log 2 = 0` equals `arakelovLogMinSum` with
**exact equality**, proving that the `+ Real.log (r!)` term in
`arakelovLogMinSum_le_neg_log_covolume_add_log_factorial` cannot be improved. -/
theorem arakelovLogMinSum_stdCross2_attains_minkowski_upper :
    arakelovLogMinSum arakelovLogMinStdLattice2 arakelovLogMinStdCross2 =
      -Real.log (ZLattice.covolume arakelovLogMinStdLattice2 volume) +
        Real.log (volume (arakelovLogMinStdCross2 : Set (Fin 2 → ℝ))).toReal -
        (finrank ℝ (Fin 2 → ℝ) : ℝ) * Real.log 2 +
        Real.log (Nat.factorial (finrank ℝ (Fin 2 → ℝ))) := by
  have hsum0 : arakelovLogMinSum arakelovLogMinStdLattice2 arakelovLogMinStdCross2 = 0 := by
    simp only [arakelovLogMinSum, arakelovLogMin_stdCross2_eq_zero, Finset.sum_const_zero]
  rw [hsum0, arakelovLogMinStdLattice2_covolume, arakelovLogMinStdCross2_volume_toReal,
    finrank_fin_fun, Nat.factorial_two, Nat.cast_ofNat, Real.log_one]
  ring

end PlanarSharpnessWitnesses

end ZLattice
