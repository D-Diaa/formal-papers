module

public import PaperLib.Analysis.MetricGraph.IntrinsicCechWinding
public import PaperLib.Analysis.MetricGraph.MetricTree
public import PaperLib.Analysis.MetricGraph.OppositeMultiplicity

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Intrinsic Čech Death Filtration, Quarter-Length Persistence Diagram, and Exact $d_{\mathrm{IC}}$

Constructs the degree-$1$ intrinsic Čech persistence diagram
$\mathrm{Dg}_1 \mathrm{IC}_{\mathcal{G}} \in \mathcal{D}_1$ of a walk-preconnected metric
multigraph with finite bounded-edge set directly from the kernel filtration of the dyadic
edge-subdivision homomorphisms
$\Psi_r : Z_1(\mathcal{G}; \mathbb{F}_2) \to H_1(\check{C}_r(\mathcal{G}); \mathbb{F}_2)$
($r > 0$), proves the Gasparovic--Gommel--Purvine--Sazdanovic--Wang--Wang--Ziegelmeier
quarter-length theorem, specializes to canonical metric graphs, and establishes the exact
zero-padded sorted-difference formula for the intrinsic Čech distance $d_{\mathrm{IC}}$.

## Main declarations

- **Thresholds, filtration, pairing, diagram, distance**: `intrinsicCechThresholdSet`,
  `intrinsicCechThresholds`, `ker_intrinsicCechSubdivMap_mono`,
  `ker_intrinsicCechSubdivMap_eq_span_basis`,
  `ker_intrinsicCechSubdivMap_eq_span_shortestLoopBasis`,
  `finrank_ker_intrinsicCechSubdivMap_eq`, `finrank_ker_intrinsicCechSubdivMap_eq_card_filter`,
  `intrinsicCechFiltration`, `stepMultiplicity_intrinsicCechFiltration`,
  `intrinsicCechDeathPairing`, `intrinsicCechDiagram`, `intrinsicCechDist`,
  `intrinsicCechDist_self`, `intrinsicCechDist_comm`, `intrinsicCechDist_nonneg`,
  `intrinsicCechDist_triangle`, `intrinsicCechDist_eq_zero_iff`.
- **Quarter-length theorem & invariance**: `intrinsicCechDiagram_eq_ofFamily_shortestLoopLengths`,
  `intrinsicCechDiagram_eq_ofFamily_halfShortestLoopLengths`,
  `offDiagMultiset_intrinsicCechDiagram`, `count_offDiagMultiset_intrinsicCechDiagram`,
  `card_offDiag_intrinsicCechDiagram_eq_finrank`,
  `card_offDiag_intrinsicCechDiagram_eq_bettiNumber`, `intrinsicCechDiagram_eq_empty_iff`,
  `intrinsicCechDiagram_of_isMetricTree`, `intrinsicCechDist_of_isMetricTree`,
  `CombIso.intrinsicCechDiagram_eq`, `CombIso.intrinsicCechDist_eq_zero`.
- **Canonical specializations**: `intrinsicCechDiagram_trivialTree`,
  `intrinsicCechDiagram_segmentGraph`, `intrinsicCechDiagram_bouquetGraph`,
  `intrinsicCechDiagram_cycleGraph`, `intrinsicCechDiagram_cycleGraph_ne_empty`.
- **Left zero-padding & exact $d_{\mathrm{IC}}$**: `leftZeroPadFin`, `monotone_leftZeroPadFin`,
  `ofFamily_yAxisPoint_leftZeroPadFin`, `intrinsicCechDiagram_eq_ofFamily_leftZeroPadFin`,
  `intrinsicCechDiagram_eq_ofFamily_leftZeroPadFin_half`,
  `intrinsicCechDist_eq_half_seqSupDist_of_le`, `intrinsicCechDist_eq_half_seqSupDist`,
  `intrinsicCechDist_eq_half_seqSupDist_max`, `intrinsicCechDist_eq_quarter_seqSupDist_of_le`,
  `intrinsicCechDist_eq_quarter_seqSupDist`, `intrinsicCechDist_eq_quarter_seqSupDist_max`.
- **Nontrivial witnesses**: `intrinsicCechDist_cycleGraph_four_eight`,
  `intrinsicCechDist_segmentGraph_one_two`, `intrinsicCechDist_cycleGraph_four_segmentGraph_one`,
  `intrinsicCechDist_cycleGraph_eight_bouquetGraph_four_twelve`.
-/

@[expose] public section

namespace MetricGraph

open AlgebraicTopology PlanarDiagramSpace Submodule

/-! ### 1. Intrinsic Čech Death Thresholds, Filtration, Pairing, and Diagram -/

section ThresholdsAndFiltration
variable {V BEdge Ray : Type*} [Fintype BEdge] (G : MetricGraph V BEdge Ray)

/-- Finite set $\{\ell(z) / 4 : z \in Z_1(\mathcal{G}; \mathbb{F}_2) \setminus \{0\}\}$ of
distinct positive quarter-length death thresholds of `G`. -/
noncomputable def intrinsicCechThresholdSet : Finset ℝ := by
  classical
  exact (Finset.univ.filter fun z : G.cycleSpace ↦ z ≠ 0).image
    (fun z : G.cycleSpace ↦ G.chainLength z.1 / 4)

lemma intrinsicCechThresholdSet_def [DecidableEq ℝ] [Fintype G.cycleSpace]
    [DecidablePred fun z : G.cycleSpace ↦ z ≠ 0] :
    G.intrinsicCechThresholdSet =
      (Finset.univ.filter fun z : G.cycleSpace ↦ z ≠ 0).image
        (fun z : G.cycleSpace ↦ G.chainLength z.1 / 4) := by
  classical ext r; simp [intrinsicCechThresholdSet]

@[simp, grind =] lemma mem_intrinsicCechThresholdSet_iff {r : ℝ} :
    r ∈ G.intrinsicCechThresholdSet ↔
      ∃ z : G.cycleSpace, z ≠ 0 ∧ G.chainLength z.1 / 4 = r := by
  classical simp [intrinsicCechThresholdSet]

/-- Every threshold in `G.intrinsicCechThresholdSet` is strictly positive. -/
theorem pos_of_mem_intrinsicCechThresholdSet {r : ℝ} (hr : r ∈ G.intrinsicCechThresholdSet) :
    0 < r := by
  obtain ⟨z, hz, rfl⟩ := G.mem_intrinsicCechThresholdSet_iff.mp hr
  exact div_pos (G.chainLength_pos_of_ne_zero fun h ↦ hz (Subtype.ext h)) (by norm_num)

/-- Every shortest loop quarter-length `G.shortestLoopLengths i / 4` belongs to
`G.intrinsicCechThresholdSet`. -/
theorem shortestLoopLengths_div_four_mem_intrinsicCechThresholdSet
    (i : Fin (Module.finrank (ZMod 2) G.cycleSpace)) :
    G.shortestLoopLengths i / 4 ∈ G.intrinsicCechThresholdSet :=
  G.mem_intrinsicCechThresholdSet_iff.mpr ⟨G.shortestLoopBasis i, G.shortestLoopBasis.ne_zero i,
    by rw [G.shortestLoopLengths_def, G.basisLengths_def]⟩

/-- `G.intrinsicCechThresholdSet` is empty iff `G.cycleSpace = ⊥`. -/
theorem intrinsicCechThresholdSet_eq_empty_iff :
    G.intrinsicCechThresholdSet = ∅ ↔ G.cycleSpace = ⊥ := by
  refine ⟨fun hempty ↦ eq_bot_iff.mpr fun c hc ↦ by_contra fun hc0 ↦ ?_, fun hbot ↦ ?_⟩
  · have hz : (⟨c, hc⟩ : G.cycleSpace) ≠ 0 := fun h ↦ hc0 (congrArg Subtype.val h)
    exact Finset.notMem_empty _
      (hempty ▸ G.mem_intrinsicCechThresholdSet_iff.mpr ⟨⟨c, hc⟩, hz, rfl⟩)
  · rw [Finset.eq_empty_iff_forall_notMem]; intro r hr
    obtain ⟨z, hz, _⟩ := G.mem_intrinsicCechThresholdSet_iff.mp hr
    exact hz (Subtype.ext ((Submodule.mem_bot (ZMod 2)).mp (hbot ▸ z.2)))

/-- Strictly increasing enumeration $0 < r_0 < \dots < r_{m-1}$ of the distinct quarter-length
thresholds in `G.intrinsicCechThresholdSet`. -/
noncomputable def intrinsicCechThresholds : Fin G.intrinsicCechThresholdSet.card ↪o ℝ :=
  G.intrinsicCechThresholdSet.orderEmbOfFin rfl

lemma intrinsicCechThresholds_def :
    G.intrinsicCechThresholds = G.intrinsicCechThresholdSet.orderEmbOfFin rfl := rfl

/-- `G.intrinsicCechThresholds` is strictly monotone. -/
theorem strictMono_intrinsicCechThresholds : StrictMono G.intrinsicCechThresholds :=
  G.intrinsicCechThresholds.strictMono

/-- Every enumerated threshold belongs to `G.intrinsicCechThresholdSet`. -/
theorem intrinsicCechThresholds_mem (k : Fin G.intrinsicCechThresholdSet.card) :
    G.intrinsicCechThresholds k ∈ G.intrinsicCechThresholdSet :=
  Finset.orderEmbOfFin_mem G.intrinsicCechThresholdSet rfl k

/-- Every enumerated threshold `G.intrinsicCechThresholds k` is strictly positive. -/
theorem intrinsicCechThresholds_pos (k : Fin G.intrinsicCechThresholdSet.card) :
    0 < G.intrinsicCechThresholds k :=
  G.pos_of_mem_intrinsicCechThresholdSet (G.intrinsicCechThresholds_mem k)

/-- The range of `G.intrinsicCechThresholds` equals `G.intrinsicCechThresholdSet`. -/
theorem range_intrinsicCechThresholds :
    Set.range G.intrinsicCechThresholds = (G.intrinsicCechThresholdSet : Set ℝ) :=
  Finset.range_orderEmbOfFin G.intrinsicCechThresholdSet rfl

/-- Every element of `G.intrinsicCechThresholdSet` is hit by some `G.intrinsicCechThresholds k`. -/
theorem exists_intrinsicCechThresholds_eq {r : ℝ} (hr : r ∈ G.intrinsicCechThresholdSet) :
    ∃ k : Fin G.intrinsicCechThresholdSet.card, G.intrinsicCechThresholds k = r := by
  have hmem : r ∈ Set.range G.intrinsicCechThresholds := by
    rw [G.range_intrinsicCechThresholds]; exact hr
  exact hmem

section Preconnected
variable [Fact G.IsPreconnected]

/-- Monotonicity of `ker (G.intrinsicCechSubdivMap r hr)` directly from scale-inclusion naturality
$i_*^{r_1, r_2} \circ \Psi_{r_1} = \Psi_{r_2}$. -/
theorem ker_intrinsicCechSubdivMap_mono {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) :
    LinearMap.ker (G.intrinsicCechSubdivMap r₁ hr₁) ≤
      LinearMap.ker (G.intrinsicCechSubdivMap r₂ (hr₁.trans_le hr₁₂)) := fun z hz ↦ by
  rw [LinearMap.mem_ker] at hz ⊢
  have hnat := DFunLike.congr_fun
    (G.intrinsicCechH1Map_comp_intrinsicCechSubdivMap hr₁ hr₁₂) z
  rw [← hnat, LinearMap.comp_apply, hz, map_zero]

/-- For any shortest loop system `b` of `G` and any `r > 0`,
$\ker(\Psi_r) = \mathrm{span}_{\mathbb{F}_2}\{b_i : \ell(b_i) \le 4 r\}$. -/
theorem ker_intrinsicCechSubdivMap_eq_span_basis
    {b : Module.Basis (Fin (Module.finrank (ZMod 2) G.cycleSpace)) (ZMod 2) G.cycleSpace}
    (hb : G.IsShortestLoopSystem b) (r : ℝ) (hr : 0 < r) :
    LinearMap.ker (G.intrinsicCechSubdivMap r hr) =
      Submodule.span (ZMod 2) (b '' {i | G.chainLength (b i).1 ≤ 4 * r}) :=
  (G.ker_intrinsicCechSubdivMap_eq r hr).trans (span_le_threshold_eq hb (4 * r))

/-- Canonical shortest-loop-basis form of the quarter-length kernel identity. -/
theorem ker_intrinsicCechSubdivMap_eq_span_shortestLoopBasis (r : ℝ) (hr : 0 < r) :
    LinearMap.ker (G.intrinsicCechSubdivMap r hr) =
      Submodule.span (ZMod 2) (G.shortestLoopBasis '' {i | G.shortestLoopLengths i ≤ 4 * r}) := by
  simpa only [G.shortestLoopLengths_def, G.basisLengths_def] using
    G.ker_intrinsicCechSubdivMap_eq_span_basis G.shortestLoopBasis_spec r hr

/-- Dimension of $\ker(\Psi_r)$ equals the number of shortest loop lengths satisfying
$L_i / 4 \le r$. -/
theorem finrank_ker_intrinsicCechSubdivMap_eq (r : ℝ) (hr : 0 < r) :
    Module.finrank (ZMod 2) (LinearMap.ker (G.intrinsicCechSubdivMap r hr)) =
      Nat.card {i : Fin (Module.finrank (ZMod 2) G.cycleSpace) //
        G.shortestLoopLengths i / 4 ≤ r} := by
  rw [G.ker_intrinsicCechSubdivMap_eq r hr, G.finrank_span_le_threshold_eq (4 * r)]
  exact Nat.card_congr
    { toFun := fun ⟨i, hi⟩ ↦ ⟨i, (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr (by linarith)⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨i, by linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hi]⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Filtered `Finset.card` form of `finrank_ker_intrinsicCechSubdivMap_eq`. -/
theorem finrank_ker_intrinsicCechSubdivMap_eq_card_filter (r : ℝ) (hr : 0 < r)
    [DecidablePred fun i ↦ G.shortestLoopLengths i / 4 ≤ r] :
    Module.finrank (ZMod 2) (LinearMap.ker (G.intrinsicCechSubdivMap r hr)) =
      (Finset.univ.filter fun i ↦ G.shortestLoopLengths i / 4 ≤ r).card := by
  rw [G.finrank_ker_intrinsicCechSubdivMap_eq r hr, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The intrinsic Čech death filtration $F_{\mathrm{IC}}$ inside `G.cycleSpace`:
$F_{\mathrm{IC}}(0) = \bot$ and $F_{\mathrm{IC}}(k + 1) = \ker(\Psi_{r_k})$ along the strictly
increasing quarter-length thresholds $0 < r_0 < \dots < r_{m-1}$. -/
noncomputable def intrinsicCechFiltration :
    Submodule.FiniteFiltration (ZMod 2) G.cycleSpace G.intrinsicCechThresholdSet.card where
  toOrderHom :=
    { toFun := Fin.cases ⊥ fun k ↦
        LinearMap.ker (G.intrinsicCechSubdivMap (G.intrinsicCechThresholds k)
          (G.intrinsicCechThresholds_pos k))
      monotone' := fun a b ↦
        Fin.cases (fun _ ↦ bot_le)
          (fun i ↦ Fin.cases (fun hab ↦ False.elim (Nat.not_succ_le_zero i.val hab))
            (fun j hab ↦ G.ker_intrinsicCechSubdivMap_mono (G.intrinsicCechThresholds_pos i)
              (G.intrinsicCechThresholds.monotone (Fin.succ_le_succ_iff.mp hab))) b) a }
  bot_eq := rfl
  top_eq := by
    rcases Nat.eq_zero_or_pos G.intrinsicCechThresholdSet.card with hcard | hpos
    · have hbot : G.cycleSpace = ⊥ :=
        G.intrinsicCechThresholdSet_eq_empty_iff.mp (Finset.card_eq_zero.mp hcard)
      rw [show Fin.last G.intrinsicCechThresholdSet.card = 0 from Fin.ext hcard]
      change (⊥ : Submodule (ZMod 2) G.cycleSpace) = ⊤
      exact eq_top_iff.mpr fun z _ ↦ (Submodule.mem_bot (ZMod 2)).mpr
        (Subtype.ext ((Submodule.mem_bot (ZMod 2)).mp (hbot ▸ z.2)))
    · let kmax : Fin G.intrinsicCechThresholdSet.card :=
        ⟨G.intrinsicCechThresholdSet.card - 1, Nat.sub_lt hpos Nat.one_pos⟩
      rw [show Fin.last G.intrinsicCechThresholdSet.card = kmax.succ from
        Fin.ext (by dsimp [kmax]; omega)]
      change LinearMap.ker (G.intrinsicCechSubdivMap (G.intrinsicCechThresholds kmax)
        (G.intrinsicCechThresholds_pos kmax)) = ⊤
      rw [G.ker_intrinsicCechSubdivMap_eq, eq_top_iff]; intro z _
      by_cases hz : z = 0
      · exact hz.symm ▸ Submodule.zero_mem _
      · obtain ⟨k, hk⟩ := G.exists_intrinsicCechThresholds_eq
          (G.mem_intrinsicCechThresholdSet_iff.mpr ⟨z, hz, rfl⟩)
        have hrle : G.chainLength z.1 / 4 ≤ G.intrinsicCechThresholds kmax :=
          hk ▸ G.intrinsicCechThresholds.monotone (by change k.val ≤ _ - 1; omega)
        exact Submodule.subset_span
          (show G.chainLength z.1 ≤ 4 * G.intrinsicCechThresholds kmax by linarith)

lemma intrinsicCechFiltration_zero : G.intrinsicCechFiltration 0 = ⊥ := rfl

@[simp, grind =] lemma intrinsicCechFiltration_succ (k : Fin G.intrinsicCechThresholdSet.card) :
    G.intrinsicCechFiltration k.succ =
      LinearMap.ker (G.intrinsicCechSubdivMap (G.intrinsicCechThresholds k)
        (G.intrinsicCechThresholds_pos k)) := rfl

lemma intrinsicCechFiltration_def (k : Fin (G.intrinsicCechThresholdSet.card + 1)) :
    G.intrinsicCechFiltration k =
      Fin.cases (⊥ : Submodule (ZMod 2) G.cycleSpace) (fun j ↦
        LinearMap.ker (G.intrinsicCechSubdivMap (G.intrinsicCechThresholds j)
          (G.intrinsicCechThresholds_pos j))) k := rfl

private theorem finrank_intrinsicCechFiltration_castSucc
    (k : Fin G.intrinsicCechThresholdSet.card)
    [DecidablePred fun i ↦ G.shortestLoopLengths i / 4 < G.intrinsicCechThresholds k] :
    Module.finrank (ZMod 2) (G.intrinsicCechFiltration k.castSucc) =
      (Finset.univ.filter fun i ↦
        G.shortestLoopLengths i / 4 < G.intrinsicCechThresholds k).card := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · rw [show k.castSucc = 0 from Fin.ext hk0, G.intrinsicCechFiltration_zero, finrank_bot]
    symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; push Not
    obtain ⟨p, hp⟩ := G.exists_intrinsicCechThresholds_eq
      (G.shortestLoopLengths_div_four_mem_intrinsicCechThresholdSet i)
    exact hp ▸ G.intrinsicCechThresholds.monotone (by change k.val ≤ p.val; omega)
  · let prev : Fin G.intrinsicCechThresholdSet.card := ⟨k.val - 1, by omega⟩
    rw [show k.castSucc = prev.succ from Fin.ext (by change k.val = (k.val - 1) + 1; omega),
      G.intrinsicCechFiltration_succ prev, G.finrank_ker_intrinsicCechSubdivMap_eq_card_filter]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨p, hp⟩ := G.exists_intrinsicCechThresholds_eq
      (G.shortestLoopLengths_div_four_mem_intrinsicCechThresholdSet i)
    rw [← hp, G.intrinsicCechThresholds.le_iff_le, G.intrinsicCechThresholds.lt_iff_lt]
    change p.val ≤ k.val - 1 ↔ p.val < k.val; omega

/-- At each threshold step $k$, the multiplicity $\mu_{F_{\mathrm{IC}}}(k)$ equals the number of
shortest loop lengths satisfying $L_i / 4 = r_k$. -/
theorem stepMultiplicity_intrinsicCechFiltration (k : Fin G.intrinsicCechThresholdSet.card)
    [DecidablePred fun i ↦ G.shortestLoopLengths i / 4 = G.intrinsicCechThresholds k] :
    G.intrinsicCechFiltration.stepMultiplicity k =
      (Finset.univ.filter fun i ↦
        G.shortestLoopLengths i / 4 = G.intrinsicCechThresholds k).card := by
  classical
  rw [FiniteFiltration.stepMultiplicity_def, G.intrinsicCechFiltration_succ k,
    G.finrank_ker_intrinsicCechSubdivMap_eq_card_filter,
    G.finrank_intrinsicCechFiltration_castSucc k]
  let sLT := Finset.univ.filter fun i ↦ G.shortestLoopLengths i / 4 < G.intrinsicCechThresholds k
  let sEQ := Finset.univ.filter fun i ↦ G.shortestLoopLengths i / 4 = G.intrinsicCechThresholds k
  have hcard : sLT.card + sEQ.card = (Finset.univ.filter fun i ↦
      G.shortestLoopLengths i / 4 ≤ G.intrinsicCechThresholds k).card := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ hlt heq ↦ hlt.ne heq)]
    congr 1; ext i; simp [le_iff_lt_or_eq]
  have hconv1 : sEQ.card = (Finset.univ.filter fun i ↦
      G.shortestLoopLengths i / 4 = G.intrinsicCechThresholds k).card :=
    congrArg Finset.card (by ext i; simp [sEQ])
  have hconv2 : (Finset.univ.filter fun i ↦
      G.shortestLoopLengths i / 4 < G.intrinsicCechThresholds k).card = sLT.card :=
    congrArg Finset.card (by ext i; simp [sLT])
  omega

/-- Death-indexed elder-rule pairing associated to the intrinsic Čech death filtration
$F_{\mathrm{IC}}$: all cycles are born at $0$ and die at the threshold $r_k$ where they enter
$\ker(\Psi_{r_k})$. -/
noncomputable def intrinsicCechDeathPairing :
    Submodule.DeathElderPairing (ZMod 2) G.cycleSpace G.intrinsicCechThresholdSet.card where
  filtration := G.intrinsicCechFiltration
  stepThreshold := G.intrinsicCechThresholds.toOrderHom
  partnerThreshold _ := 0
  partner_le_stepThreshold s := (G.intrinsicCechThresholds_pos s.1).le

lemma intrinsicCechDeathPairing_def :
    G.intrinsicCechDeathPairing =
      ⟨G.intrinsicCechFiltration, G.intrinsicCechThresholds.toOrderHom, fun _ ↦ 0,
        fun s ↦ (G.intrinsicCechThresholds_pos s.1).le⟩ := rfl

@[simp, grind =] lemma intrinsicCechDeathPairing_filtration :
    G.intrinsicCechDeathPairing.filtration = G.intrinsicCechFiltration := rfl

@[simp, grind =] lemma intrinsicCechDeathPairing_stepThreshold :
    G.intrinsicCechDeathPairing.stepThreshold = G.intrinsicCechThresholds.toOrderHom := rfl

@[simp, grind =] lemma intrinsicCechDeathPairing_partnerThreshold
    (s : G.intrinsicCechFiltration.StepSlot) :
    G.intrinsicCechDeathPairing.partnerThreshold s = 0 := rfl

@[simp, grind =] lemma pointFamily_intrinsicCechDeathPairing
    (s : G.intrinsicCechFiltration.StepSlot) :
    G.intrinsicCechDeathPairing.pointFamily s = (0, G.intrinsicCechThresholds s.1) := rfl

/-- The degree-$1$ intrinsic Čech persistence diagram
$\mathrm{Dg}_1 \mathrm{IC}_{\mathcal{G}} \in \mathcal{D}_1$, defined directly from the death
filtration `intrinsicCechFiltration` ($F_{\mathrm{IC}}(0) = \bot$,
$F_{\mathrm{IC}}(k + 1) = \ker \Psi_{r_k}$) with births $0$ and deaths $r_k$. -/
noncomputable def intrinsicCechDiagram : PlanarDiagramSpace :=
  PlanarDiagramSpace.ofFamily G.intrinsicCechDeathPairing.pointFamily

lemma intrinsicCechDiagram_def :
    G.intrinsicCechDiagram =
      PlanarDiagramSpace.ofFamily G.intrinsicCechDeathPairing.pointFamily := rfl
end Preconnected
end ThresholdsAndFiltration

/-! ### 2. Intrinsic Čech Distance and Pseudometric Laws -/

section IntrinsicCechDist
variable {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ V₃ BEdge₃ Ray₃ : Type*}
  [Fintype BEdge₁] [Fintype BEdge₂] [Fintype BEdge₃]

/-- Intrinsic Čech distance
$d_{\mathrm{IC}}(\mathcal{G}_1, \mathcal{G}_2) :=
d_B(\mathrm{Dg}_1 \mathrm{IC}_{\mathcal{G}_1}, \mathrm{Dg}_1 \mathrm{IC}_{\mathcal{G}_2})$
between walk-preconnected metric multigraphs with finite bounded-edge sets. -/
noncomputable def intrinsicCechDist
    (G₁ : MetricGraph V₁ BEdge₁ Ray₁) (G₂ : MetricGraph V₂ BEdge₂ Ray₂)
    [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected] : ℝ :=
  dist G₁.intrinsicCechDiagram G₂.intrinsicCechDiagram

lemma intrinsicCechDist_def (G₁ : MetricGraph V₁ BEdge₁ Ray₁) (G₂ : MetricGraph V₂ BEdge₂ Ray₂)
    [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected] :
    intrinsicCechDist G₁ G₂ = dist G₁.intrinsicCechDiagram G₂.intrinsicCechDiagram := rfl

@[simp, grind =] theorem intrinsicCechDist_self (G : MetricGraph V₁ BEdge₁ Ray₁)
    [Fact G.IsPreconnected] : intrinsicCechDist G G = 0 := dist_self _

theorem intrinsicCechDist_comm (G₁ : MetricGraph V₁ BEdge₁ Ray₁) (G₂ : MetricGraph V₂ BEdge₂ Ray₂)
    [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected] :
    intrinsicCechDist G₁ G₂ = intrinsicCechDist G₂ G₁ := dist_comm _ _

theorem intrinsicCechDist_nonneg (G₁ : MetricGraph V₁ BEdge₁ Ray₁)
    (G₂ : MetricGraph V₂ BEdge₂ Ray₂) [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected] :
    0 ≤ intrinsicCechDist G₁ G₂ := dist_nonneg

theorem intrinsicCechDist_triangle (G₁ : MetricGraph V₁ BEdge₁ Ray₁)
    (G₂ : MetricGraph V₂ BEdge₂ Ray₂) (G₃ : MetricGraph V₃ BEdge₃ Ray₃)
    [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected] [Fact G₃.IsPreconnected] :
    intrinsicCechDist G₁ G₃ ≤ intrinsicCechDist G₁ G₂ + intrinsicCechDist G₂ G₃ :=
  dist_triangle _ _ _

@[grind =] theorem intrinsicCechDist_eq_zero_iff (G₁ : MetricGraph V₁ BEdge₁ Ray₁)
    (G₂ : MetricGraph V₂ BEdge₂ Ray₂) [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected] :
    intrinsicCechDist G₁ G₂ = 0 ↔ G₁.intrinsicCechDiagram = G₂.intrinsicCechDiagram :=
  dist_eq_zero
end IntrinsicCechDist

/-! ### 3. Quarter-Length Theorem (Gasparovic et al.) -/

section QuarterLengthTheorem
variable {V BEdge Ray : Type*} [Fintype BEdge] (G : MetricGraph V BEdge Ray)
  [Fact G.IsPreconnected]

private lemma count_map_univ {α : Type*} [Fintype α] [DecidableEq (ℝ × ℝ)]
    (f : α → ℝ × ℝ) (p : ℝ × ℝ) [DecidablePred fun a ↦ f a = p] :
    Multiset.count p (Finset.univ.val.map f) = (Finset.univ.filter fun a ↦ f a = p).card := by
  rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val]; congr 1; ext a; simp [eq_comm]

private lemma card_filter_eq_zero_of_forall_ne {α : Type*} [Fintype α]
    {f : α → ℝ × ℝ} {p : ℝ × ℝ} [DecidablePred fun a ↦ f a = p] (h : ∀ a : α, f a ≠ p) :
    (Finset.univ.filter fun a ↦ f a = p).card = 0 :=
  Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ ↦ h a)

private lemma card_filter_stepSlot_eq (k : Fin G.intrinsicCechThresholdSet.card)
    [DecidablePred fun s : G.intrinsicCechFiltration.StepSlot ↦
      G.intrinsicCechDeathPairing.pointFamily s = (0, G.intrinsicCechThresholds k)] :
    (Finset.univ.filter fun s : G.intrinsicCechFiltration.StepSlot ↦
        G.intrinsicCechDeathPairing.pointFamily s = (0, G.intrinsicCechThresholds k)).card =
      G.intrinsicCechFiltration.stepMultiplicity k := by
  let emb : Fin (G.intrinsicCechFiltration.stepMultiplicity k) ↪
      G.intrinsicCechFiltration.StepSlot := ⟨fun r ↦ ⟨k, r⟩, fun _ _ h ↦ by cases h; rfl⟩
  have hset : (Finset.univ.filter fun s : G.intrinsicCechFiltration.StepSlot ↦
      G.intrinsicCechDeathPairing.pointFamily s = (0, G.intrinsicCechThresholds k)) =
      Finset.univ.map emb := by
    ext ⟨j, r⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      pointFamily_intrinsicCechDeathPairing, Prod.mk.injEq, emb]
    refine ⟨fun h ↦ ?_, fun ⟨_, hr'⟩ ↦ by cases congrArg Sigma.fst hr'; rfl⟩
    have hjk : j = k := G.intrinsicCechThresholds.injective h
    subst hjk; exact ⟨r, rfl⟩
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- **Quarter-Length Theorem (Gasparovic--Gommel--Purvine--Sazdanovic--Wang--Wang--Ziegelmeier)**:
the intrinsic Čech persistence diagram $\mathrm{Dg}_1 \mathrm{IC}_{\mathcal{G}}$ equals
$\{(0, L_i / 4)\}_{i=0}^{\beta_1 - 1}$ where $L_i$ are the canonical sorted shortest loop
lengths. -/
theorem intrinsicCechDiagram_eq_ofFamily_shortestLoopLengths :
    G.intrinsicCechDiagram =
      PlanarDiagramSpace.ofFamily
        (fun i : Fin (Module.finrank (ZMod 2) G.cycleSpace) ↦
          (0, G.shortestLoopLengths i / 4)) := by
  classical
  apply PlanarDiagramSpace.offDiagMultiset_injective
  rw [G.intrinsicCechDiagram_def, PlanarDiagramSpace.offDiagMultiset_ofFamily,
    PlanarDiagramSpace.offDiagMultiset_ofFamily, AlgebraicTopology.offDiagMultiset_def,
    AlgebraicTopology.offDiagMultiset_def]
  have hfiltL : (Finset.univ.val.map G.intrinsicCechDeathPairing.pointFamily).filter
      (fun p : ℝ × ℝ ↦ p.1 ≠ p.2) =
      Finset.univ.val.map G.intrinsicCechDeathPairing.pointFamily :=
    Multiset.filter_eq_self.mpr fun p hp ↦ by
      obtain ⟨s, _, rfl⟩ := Multiset.mem_map.mp hp
      exact ne_of_lt (G.intrinsicCechThresholds_pos s.1)
  have hfiltR : (Finset.univ.val.map fun i : Fin (Module.finrank (ZMod 2) G.cycleSpace) ↦
      (0, G.shortestLoopLengths i / 4)).filter (fun p : ℝ × ℝ ↦ p.1 ≠ p.2) =
      Finset.univ.val.map fun i ↦ (0, G.shortestLoopLengths i / 4) :=
    Multiset.filter_eq_self.mpr fun p hp ↦ by
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hp
      exact ne_of_lt (div_pos (G.shortestLoopLengths_pos i) (by norm_num))
  rw [hfiltL, hfiltR, Multiset.ext]
  rintro ⟨b, d⟩
  rw [count_map_univ, count_map_univ]
  by_cases hb : b = 0
  · subst hb
    by_cases hd : d ∈ G.intrinsicCechThresholdSet
    · obtain ⟨k, rfl⟩ := G.exists_intrinsicCechThresholds_eq hd
      trans G.intrinsicCechFiltration.stepMultiplicity k
      · refine Eq.trans ?_ (G.card_filter_stepSlot_eq k)
        exact Finset.card_bij (fun s _ ↦ s)
          (fun _ hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩)
          (fun _ _ _ _ h ↦ h)
          (fun s hs ↦ ⟨s, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩, rfl⟩)
      · refine (G.stepMultiplicity_intrinsicCechFiltration k).trans ?_
        exact Finset.card_bij (fun i _ ↦ i) (fun _ hi ↦ by simpa using hi)
          (fun _ _ _ _ h ↦ h) (fun i hi ↦ ⟨i, by simpa using hi, rfl⟩)
    · exact (card_filter_eq_zero_of_forall_ne fun s h ↦ by
          have := (Prod.mk.inj h).2; exact hd (this ▸ G.intrinsicCechThresholds_mem s.1)).trans
        (card_filter_eq_zero_of_forall_ne fun i h ↦ by
          have := (Prod.mk.inj h).2
          exact hd (this ▸ G.shortestLoopLengths_div_four_mem_intrinsicCechThresholdSet i)).symm
  · exact (card_filter_eq_zero_of_forall_ne fun _ h ↦ hb (Prod.mk.inj h).1.symm).trans
      (card_filter_eq_zero_of_forall_ne fun _ h ↦ hb (Prod.mk.inj h).1.symm).symm

/-- Half-shortest-loop-length form of the quarter-length theorem:
$\mathrm{Dg}_1 \mathrm{IC}_{\mathcal{G}} = \{(0, s_i(\mathcal{G}) / 2)\}_{i=0}^{\beta_1 - 1}$. -/
theorem intrinsicCechDiagram_eq_ofFamily_halfShortestLoopLengths :
    G.intrinsicCechDiagram =
      PlanarDiagramSpace.ofFamily
        (fun i : Fin (Module.finrank (ZMod 2) G.cycleSpace) ↦
          (0, G.halfShortestLoopLengths i / 2)) := by
  rw [G.intrinsicCechDiagram_eq_ofFamily_shortestLoopLengths]
  congr 1; funext i; congr 1; rw [G.halfShortestLoopLengths_def]; ring

/-- Explicit off-diagonal multiset of `G.intrinsicCechDiagram`. -/
theorem offDiagMultiset_intrinsicCechDiagram :
    PlanarDiagramSpace.offDiagMultiset G.intrinsicCechDiagram =
      Finset.univ.val.map fun i : Fin (Module.finrank (ZMod 2) G.cycleSpace) ↦
        (0, G.shortestLoopLengths i / 4) := by
  classical
  rw [G.intrinsicCechDiagram_eq_ofFamily_shortestLoopLengths,
    PlanarDiagramSpace.offDiagMultiset_ofFamily, AlgebraicTopology.offDiagMultiset_def]
  exact Multiset.filter_eq_self.mpr fun p hp ↦ by
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hp
    exact ne_of_lt (div_pos (G.shortestLoopLengths_pos i) (by norm_num))

/-- Exact multiplicity of `(b, d)` in `offDiagMultiset G.intrinsicCechDiagram`. -/
theorem count_offDiagMultiset_intrinsicCechDiagram [DecidableEq (ℝ × ℝ)] (b d : ℝ)
    [DecidablePred fun i ↦ G.shortestLoopLengths i / 4 = d] :
    Multiset.count (b, d) (PlanarDiagramSpace.offDiagMultiset G.intrinsicCechDiagram) =
      if b = 0 then (Finset.univ.filter fun i ↦ G.shortestLoopLengths i / 4 = d).card else 0 := by
  classical
  rw [G.offDiagMultiset_intrinsicCechDiagram, count_map_univ]
  split_ifs with hb
  · subst hb; congr 1; ext i; simp
  · exact card_filter_eq_zero_of_forall_ne fun _ h ↦ hb (Prod.mk.inj h).1.symm

/-- Total off-diagonal point count of `G.intrinsicCechDiagram` equals
$\dim_{\mathbb{F}_2} Z_1(\mathcal{G}; \mathbb{F}_2)$. -/
theorem card_offDiag_intrinsicCechDiagram_eq_finrank :
    Multiset.card (PlanarDiagramSpace.offDiagMultiset G.intrinsicCechDiagram) =
      Module.finrank (ZMod 2) G.cycleSpace := by
  rw [G.offDiagMultiset_intrinsicCechDiagram, Multiset.card_map, Finset.card_val, Finset.card_univ,
    Fintype.card_fin]

/-- On a connected finite-vertex, finite-edge graph, the off-diagonal point count of
`G.intrinsicCechDiagram` equals `G.bettiNumber`. -/
theorem card_offDiag_intrinsicCechDiagram_eq_bettiNumber [Fintype V] (hG : G.IsConnected) :
    Multiset.card (PlanarDiagramSpace.offDiagMultiset G.intrinsicCechDiagram) = G.bettiNumber := by
  rw [G.card_offDiag_intrinsicCechDiagram_eq_finrank, G.finrank_cycleSpace_eq_bettiNumber hG]

/-- `G.intrinsicCechDiagram` is empty if and only if `G.cycleSpace = ⊥`. -/
theorem intrinsicCechDiagram_eq_empty_iff :
    G.intrinsicCechDiagram = PlanarDiagramSpace.empty ↔ G.cycleSpace = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← PlanarDiagramSpace.offDiagMultiset_injective.eq_iff,
    PlanarDiagramSpace.offDiagMultiset_empty, ← Multiset.card_eq_zero,
    G.card_offDiag_intrinsicCechDiagram_eq_finrank, Submodule.finrank_eq_zero]

/-- Every finite metric tree has empty intrinsic Čech persistence diagram. -/
theorem intrinsicCechDiagram_of_isMetricTree (hT : G.IsMetricTree) :
    G.intrinsicCechDiagram = PlanarDiagramSpace.empty :=
  G.intrinsicCechDiagram_eq_empty_iff.mpr hT.cycleSpace_eq_bot
end QuarterLengthTheorem

section InvarianceAndTrees
variable {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*} [Fintype BEdge₁] [Fintype BEdge₂]
  {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂}
  [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]

/-- Any two finite metric trees have zero intrinsic Čech distance. -/
theorem intrinsicCechDist_of_isMetricTree (hT₁ : G₁.IsMetricTree) (hT₂ : G₂.IsMetricTree) :
    intrinsicCechDist G₁ G₂ = 0 := by
  rw [intrinsicCechDist_def, G₁.intrinsicCechDiagram_of_isMetricTree hT₁,
    G₂.intrinsicCechDiagram_of_isMetricTree hT₂, dist_self]

/-- Combinatorial metric-graph isomorphisms preserve `intrinsicCechDiagram`. -/
theorem CombIso.intrinsicCechDiagram_eq (φ : G₁.CombIso G₂) :
    G₂.intrinsicCechDiagram = G₁.intrinsicCechDiagram := by
  rw [G₁.intrinsicCechDiagram_eq_ofFamily_shortestLoopLengths,
    G₂.intrinsicCechDiagram_eq_ofFamily_shortestLoopLengths]
  symm
  refine (congrArg PlanarDiagramSpace.ofFamily ?_).trans
    (PlanarDiagramSpace.ofFamily_comp_equiv _ (finCongr φ.finrank_cycleSpace_eq))
  funext i; simp only [Function.comp_apply, finCongr_apply, φ.shortestLoopLengths_eq]

/-- Combinatorially isomorphic metric graphs have zero intrinsic Čech distance. -/
theorem CombIso.intrinsicCechDist_eq_zero (φ : G₁.CombIso G₂) :
    intrinsicCechDist G₁ G₂ = 0 := by
  rw [intrinsicCechDist_eq_zero_iff, φ.intrinsicCechDiagram_eq]
end InvarianceAndTrees

/-! ### 4. Canonical Graph Specializations -/

section CanonicalSpecializations

/-- The trivial one-vertex metric tree has empty intrinsic Čech diagram. -/
@[simp, grind =] theorem intrinsicCechDiagram_trivialTree :
    trivialTree.intrinsicCechDiagram = PlanarDiagramSpace.empty :=
  trivialTree.intrinsicCechDiagram_of_isMetricTree isMetricTree_trivialTree

/-- Every single-segment metric graph `segmentGraph L hL` has empty intrinsic Čech diagram. -/
@[simp, grind =] theorem intrinsicCechDiagram_segmentGraph (L : ℝ) (hL : 0 < L) :
    (segmentGraph L hL).intrinsicCechDiagram = PlanarDiagramSpace.empty :=
  (segmentGraph L hL).intrinsicCechDiagram_of_isMetricTree (isMetricTree_segmentGraph L hL)

private lemma finrank_cycleSpace_bouquetGraph_aux (m : ℕ) (ℓ : Fin m → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    Module.finrank (ZMod 2) (bouquetGraph m ℓ hℓ).cycleSpace = m := by
  rw [(bouquetGraph m ℓ hℓ).finrank_cycleSpace_eq_bettiNumber (isConnected_bouquetGraph m ℓ hℓ),
    bettiNumber_def, Fintype.card_fin, Fintype.card_punit]; omega

private lemma shortestLoopLengths_bouquetGraph_aux (m : ℕ) (ℓ : Fin m → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (i : Fin (Module.finrank (ZMod 2) (bouquetGraph m ℓ hℓ).cycleSpace)) :
    (bouquetGraph m ℓ hℓ).shortestLoopLengths i =
      ℓ (Tuple.sort ℓ (Fin.cast (finrank_cycleSpace_bouquetGraph_aux m ℓ hℓ) i)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let G := bouquetGraph m ℓ hℓ
  let hdim : Module.finrank (ZMod 2) G.cycleSpace = m :=
    finrank_cycleSpace_bouquetGraph_aux m ℓ hℓ
  let σ : Equiv.Perm (Fin m) := Tuple.sort ℓ
  let v : Fin m → G.cycleSpace := fun k ↦
    ⟨singleChain (σ k), (G.mem_cycleSpace_iff _).mpr (G.edgeBoundary_singleChain_of_loop rfl)⟩
  have hli : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]; intro g hg k
    have hval : ∑ x : Fin m, g x * singleChain (σ x) (σ k) = 0 := by
      simpa [Finset.sum_apply, smul_eq_mul, v] using congrFun (congrArg Subtype.val hg) (σ k)
    rw [Finset.sum_eq_single k] at hval
    · simpa [singleChain_self] using hval
    · intro j _ hjk; rw [singleChain_of_ne (fun h ↦ hjk (σ.injective h.symm)), mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ k) h
  let b : Module.Basis (Fin (Module.finrank (ZMod 2) G.cycleSpace)) (ZMod 2) G.cycleSpace :=
    (basisOfLinearIndependentOfCardEqFinrank' v hli
      (by rw [Fintype.card_fin, hdim])).reindex (finCongr hdim.symm)
  have hb_apply : ∀ j, b j = v (Fin.cast hdim j) := fun j ↦ by
    rw [Module.Basis.reindex_apply]
    exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' v hli
      (by rw [Fintype.card_fin, hdim])) (Fin.cast hdim j)
  have hb_len : ∀ j, G.basisLengths b j = ℓ (σ (Fin.cast hdim j)) := fun j ↦ by
    rw [basisLengths_def, hb_apply j]
    exact (G.chainLength_singleChain (σ (Fin.cast hdim j))).trans (bouquetGraph_edgeLen m ℓ hℓ _)
  have hb_short : G.IsShortestLoopSystem b := (G.isShortestLoopSystem_iff_greedy b).mpr
    ⟨fun _ _ hj ↦ by rw [hb_len, hb_len]; exact Tuple.monotone_sort ℓ hj,
     fun k z hz ↦ by
      have hex : ∃ j, k ≤ j ∧ z.1 (σ (Fin.cast hdim j)) ≠ 0 := by
        by_contra hno; push Not at hno; apply hz
        have hdecomp : z = ∑ j, z.1 (σ (Fin.cast hdim j)) • b j := by
          ext e
          rw [show (∑ j, z.1 (σ (Fin.cast hdim j)) • b j).1 e =
              ∑ j, z.1 (σ (Fin.cast hdim j)) * singleChain (σ (Fin.cast hdim j)) e by
                simp [Finset.sum_apply, smul_eq_mul, hb_apply, v]]
          let j₀ : Fin (Module.finrank (ZMod 2) G.cycleSpace) := Fin.cast hdim.symm (σ.symm e)
          rw [Finset.sum_eq_single j₀]
          · rw [show Fin.cast hdim j₀ = σ.symm e by simp [j₀], Equiv.apply_symm_apply,
              singleChain_self, mul_one]
          · intro j _ hne
            rw [singleChain_of_ne fun h ↦ hne <| Fin.ext <| by
              simpa [j₀] using (congrArg Fin.val (σ.symm_apply_eq.mpr h)).symm, mul_zero]
          · exact fun h ↦ absurd (Finset.mem_univ j₀) h
        rw [hdecomp]; refine Submodule.sum_mem _ fun j _ ↦ ?_
        by_cases hjk : j < k
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hjk, rfl⟩)
        · rw [hno j (not_lt.mp hjk), zero_smul]; exact Submodule.zero_mem _
      obtain ⟨j, hkj, hzj⟩ := hex
      have h1 : G.chainLength (b k).1 = ℓ (σ (Fin.cast hdim k)) := hb_len k
      have h2 : ℓ (σ (Fin.cast hdim k)) ≤ ℓ (σ (Fin.cast hdim j)) :=
        Tuple.monotone_sort ℓ (by change k.val ≤ j.val; exact hkj)
      have h3 : ℓ (σ (Fin.cast hdim j)) ≤ G.chainLength z.1 := by
        rw [G.chainLength_def, ← bouquetGraph_edgeLen m ℓ hℓ (σ (Fin.cast hdim j))]
        exact Finset.single_le_sum (fun e _ ↦ G.edgeLen_nonneg e) (mem_chainSupport_iff.mpr hzj)
      linarith⟩
  exact (congrFun (shortestLoopLengths_eq_of_isShortestLoopSystem hb_short) i).trans (hb_len i)

/-- The intrinsic Čech persistence diagram of the $m$-loop bouquet graph $\mathcal{B}_m(\ell)$
equals `ofFamily (fun i : Fin m ↦ (0, ℓ i / 4))`. -/
theorem intrinsicCechDiagram_bouquetGraph (m : ℕ) (ℓ : Fin m → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    (bouquetGraph m ℓ hℓ).intrinsicCechDiagram =
      PlanarDiagramSpace.ofFamily (fun i : Fin m ↦ (0, ℓ i / 4)) := by
  rw [(bouquetGraph m ℓ hℓ).intrinsicCechDiagram_eq_ofFamily_shortestLoopLengths]
  let e : Fin (Module.finrank (ZMod 2) (bouquetGraph m ℓ hℓ).cycleSpace) ≃ Fin m :=
    (finCongr (finrank_cycleSpace_bouquetGraph_aux m ℓ hℓ)).trans (Tuple.sort ℓ)
  refine (congrArg PlanarDiagramSpace.ofFamily ?_).trans
    (PlanarDiagramSpace.ofFamily_comp_equiv (fun j : Fin m ↦ (0, ℓ j / 4)) e)
  funext i; simp only [Function.comp_apply, Equiv.trans_apply, finCongr_apply, e]
  rw [shortestLoopLengths_bouquetGraph_aux]

/-- The intrinsic Čech persistence diagram of `cycleGraph L hL` equals
`ofFamily (fun _ : Fin 1 ↦ (0, L / 4))`. -/
theorem intrinsicCechDiagram_cycleGraph (L : ℝ) (hL : 0 < L) :
    (cycleGraph L hL).intrinsicCechDiagram =
      PlanarDiagramSpace.ofFamily (fun _ : Fin 1 ↦ (0, L / 4)) :=
  intrinsicCechDiagram_bouquetGraph 1 (fun _ ↦ L) (fun _ ↦ hL)

/-- The intrinsic Čech persistence diagram of `cycleGraph L hL` is nonempty. -/
theorem intrinsicCechDiagram_cycleGraph_ne_empty (L : ℝ) (hL : 0 < L) :
    (cycleGraph L hL).intrinsicCechDiagram ≠ PlanarDiagramSpace.empty := by
  intro h
  have hcard := congrArg (fun D ↦ Multiset.card (PlanarDiagramSpace.offDiagMultiset D)) h
  rw [(cycleGraph L hL).card_offDiag_intrinsicCechDiagram_eq_finrank,
    cycleGraph_def, finrank_cycleSpace_bouquetGraph_aux,
    PlanarDiagramSpace.offDiagMultiset_empty, Multiset.card_zero] at hcard
  exact Nat.one_ne_zero hcard
end CanonicalSpecializations

/-! ### 5. Left Zero-Padding and Exact $d_{\mathrm{IC}}$ Formula -/

section LeftZeroPad

/-- Left zero-padding of a length-$m$ real sequence `a : Fin m → ℝ` to length `n ≥ m`: inserts
`n - m` leading zeros at indices `i < n - m` and shifts `a` to indices `n - m ≤ i`. -/
def leftZeroPadFin {m n : ℕ} (hmn : m ≤ n) (a : Fin m → ℝ) (i : Fin n) : ℝ :=
  if _ : i.val < n - m then 0 else a ⟨i.val - (n - m), by omega⟩

lemma leftZeroPadFin_def {m n : ℕ} (hmn : m ≤ n) (a : Fin m → ℝ) (i : Fin n) :
    leftZeroPadFin hmn a i =
      if _ : i.val < n - m then 0 else a ⟨i.val - (n - m), by omega⟩ := rfl

@[simp, grind =] lemma leftZeroPadFin_of_lt {m n : ℕ} (hmn : m ≤ n) (a : Fin m → ℝ)
    {i : Fin n} (hi : i.val < n - m) : leftZeroPadFin hmn a i = 0 := by
  rw [leftZeroPadFin_def, dite_eq_left hi]

@[simp, grind =] lemma leftZeroPadFin_of_ge {m n : ℕ} (hmn : m ≤ n) (a : Fin m → ℝ)
    {i : Fin n} (hi : n - m ≤ i.val) :
    leftZeroPadFin hmn a i = a ⟨i.val - (n - m), by omega⟩ := by
  rw [leftZeroPadFin_def, dite_eq_right (not_lt.mpr hi)]

@[simp, grind =] lemma leftZeroPadFin_self {m : ℕ} (a : Fin m → ℝ) :
    leftZeroPadFin (le_refl m) a = a := by
  funext i; rw [leftZeroPadFin_of_ge (le_refl m) a (by omega)]; congr 1; apply Fin.ext; simp

lemma leftZeroPadFin_nonneg {m n : ℕ} (hmn : m ≤ n) {a : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j)
    (i : Fin n) : 0 ≤ leftZeroPadFin hmn a i := by
  by_cases hi : i.val < n - m
  · rw [leftZeroPadFin_of_lt hmn a hi]
  · rw [leftZeroPadFin_of_ge hmn a (not_lt.mp hi)]; exact ha _

/-- Left zero-padding preserves monotonicity of nonnegative sequences. -/
theorem monotone_leftZeroPadFin {m n : ℕ} (hmn : m ≤ n) {a : Fin m → ℝ}
    (ha : Monotone a) (ha0 : ∀ j, 0 ≤ a j) : Monotone (leftZeroPadFin hmn a) := by
  intro i j hij; have hijv : i.val ≤ j.val := hij
  by_cases hi : i.val < n - m
  · rw [leftZeroPadFin_of_lt hmn a hi]; exact leftZeroPadFin_nonneg hmn ha0 j
  · have hige : n - m ≤ i.val := not_lt.mp hi
    rw [leftZeroPadFin_of_ge hmn a hige, leftZeroPadFin_of_ge hmn a (hige.trans hijv)]
    exact ha (by change i.val - (n - m) ≤ j.val - (n - m); omega)

lemma leftZeroPadFin_div {m n : ℕ} (hmn : m ≤ n) (a : Fin m → ℝ) (c : ℝ) (i : Fin n) :
    leftZeroPadFin hmn (fun j ↦ a j / c) i = leftZeroPadFin hmn a i / c := by
  by_cases hi : i.val < n - m
  · rw [leftZeroPadFin_of_lt hmn _ hi, leftZeroPadFin_of_lt hmn _ hi, zero_div]
  · rw [leftZeroPadFin_of_ge hmn _ (not_lt.mp hi), leftZeroPadFin_of_ge hmn _ (not_lt.mp hi)]

/-- Left zero-padding a finite real sequence does not change its $y$-axis persistence diagram in
`PlanarDiagramSpace`. -/
theorem ofFamily_yAxisPoint_leftZeroPadFin {m n : ℕ} (hmn : m ≤ n) (a : Fin m → ℝ) :
    PlanarDiagramSpace.ofFamily (yAxisPoint ∘ leftZeroPadFin hmn a) =
      PlanarDiagramSpace.ofFamily (yAxisPoint ∘ a) := by
  let e : Fin (n - m) ⊕ Fin m ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hmn))
  have hcomp : (yAxisPoint ∘ leftZeroPadFin hmn a) ∘ e =
      Sum.elim (fun _ : Fin (n - m) ↦ yAxisPoint 0) (yAxisPoint ∘ a) := by
    funext x; rcases x with k | j
    · simp only [Function.comp_apply, Sum.elim_inl, Equiv.trans_apply, finCongr_apply, e]
      rw [leftZeroPadFin_of_lt hmn a (by simp [finSumFinEquiv_apply_left])]
    · simp only [Function.comp_apply, Sum.elim_inr, Equiv.trans_apply, finCongr_apply, e]
      have hval : (Fin.cast (Nat.sub_add_cancel hmn) (finSumFinEquiv (Sum.inr j))).val =
          (n - m) + j.val := by simp [finSumFinEquiv_apply_right]
      rw [leftZeroPadFin_of_ge hmn a (by omega)]
      congr 2; apply Fin.ext; dsimp only; omega
  rw [← PlanarDiagramSpace.ofFamily_comp_equiv (yAxisPoint ∘ leftZeroPadFin hmn a) e, hcomp,
    PlanarDiagramSpace.ofFamily_eq_ofFamily_iff,
    planarBottleneckDist_sumElim_yAxisPoint_zero_left, planarBottleneckDist_self]

private lemma seqSupDist_div_pos {ι : Type*} [Fintype ι] (a b : ι → ℝ) {c : ℝ} (hc : 0 < c) :
    seqSupDist (fun i ↦ a i / c) (fun i ↦ b i / c) = seqSupDist a b / c := by
  refine le_antisymm ?_ ?_
  · rw [seqSupDist_le_iff]
    refine ⟨div_nonneg (seqSupDist_nonneg a b) hc.le, fun i ↦ ?_⟩
    rw [← sub_div, abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right (abs_sub_le_seqSupDist a b i) hc.le
  · rw [div_le_iff₀ hc, seqSupDist_le_iff]
    refine ⟨mul_nonneg (seqSupDist_nonneg _ _) hc.le, fun i ↦ ?_⟩
    have hi := abs_sub_le_seqSupDist (fun j ↦ a j / c) (fun j ↦ b j / c) i
    rwa [← sub_div, abs_div, abs_of_pos hc, div_le_iff₀ hc] at hi
end LeftZeroPad

section ExactDistFormula

/-- Left zero-padded quarter-length representation of `G.intrinsicCechDiagram` at any target
dimension `n ≥ Module.finrank (ZMod 2) G.cycleSpace`. -/
theorem intrinsicCechDiagram_eq_ofFamily_leftZeroPadFin {V BEdge Ray : Type*} [Fintype BEdge]
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    {n : ℕ} (hn : Module.finrank (ZMod 2) G.cycleSpace ≤ n) :
    G.intrinsicCechDiagram =
      PlanarDiagramSpace.ofFamily
        (fun i : Fin n ↦ (0, leftZeroPadFin hn G.shortestLoopLengths i / 4)) := by
  have hL : (fun i : Fin (Module.finrank (ZMod 2) G.cycleSpace) ↦
        (0, G.shortestLoopLengths i / 4)) =
      yAxisPoint ∘ (fun i ↦ G.shortestLoopLengths i / 4) := funext fun _ ↦ (yAxisPoint_def _).symm
  have hR : (fun i : Fin n ↦ (0, leftZeroPadFin hn G.shortestLoopLengths i / 4)) =
      yAxisPoint ∘ leftZeroPadFin hn (fun i ↦ G.shortestLoopLengths i / 4) :=
    funext fun i ↦ by simp only [Function.comp_apply, yAxisPoint_def, leftZeroPadFin_div]
  rw [G.intrinsicCechDiagram_eq_ofFamily_shortestLoopLengths, hL, hR,
    ofFamily_yAxisPoint_leftZeroPadFin hn]

/-- Left zero-padded half-length representation of `G.intrinsicCechDiagram` at any target
dimension `n ≥ Module.finrank (ZMod 2) G.cycleSpace`. -/
theorem intrinsicCechDiagram_eq_ofFamily_leftZeroPadFin_half {V BEdge Ray : Type*} [Fintype BEdge]
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    {n : ℕ} (hn : Module.finrank (ZMod 2) G.cycleSpace ≤ n) :
    G.intrinsicCechDiagram =
      PlanarDiagramSpace.ofFamily
        (fun i : Fin n ↦ (0, leftZeroPadFin hn G.halfShortestLoopLengths i / 2)) := by
  rw [G.intrinsicCechDiagram_eq_ofFamily_leftZeroPadFin hn]
  congr 1; funext i; congr 1
  have : leftZeroPadFin hn G.halfShortestLoopLengths i =
      leftZeroPadFin hn G.shortestLoopLengths i / 2 := leftZeroPadFin_div hn _ 2 i
  rw [this]; ring

variable {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*} [Fintype BEdge₁] [Fintype BEdge₂]
  (G₁ : MetricGraph V₁ BEdge₁ Ray₁) (G₂ : MetricGraph V₂ BEdge₂ Ray₂)
  [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]

/-- General zero-padded quarter-length formula for $d_{\mathrm{IC}}$ at any common target
dimension `N ≥ max (β₁ G₁) (β₁ G₂)`. -/
theorem intrinsicCechDist_eq_quarter_seqSupDist_of_le {N : ℕ}
    (hm : Module.finrank (ZMod 2) G₁.cycleSpace ≤ N)
    (hn : Module.finrank (ZMod 2) G₂.cycleSpace ≤ N) :
    intrinsicCechDist G₁ G₂ =
      seqSupDist
        (leftZeroPadFin hm G₁.shortestLoopLengths)
        (leftZeroPadFin hn G₂.shortestLoopLengths) / 4 := by
  rw [intrinsicCechDist_def,
    G₁.intrinsicCechDiagram_eq_ofFamily_leftZeroPadFin hm,
    G₂.intrinsicCechDiagram_eq_ofFamily_leftZeroPadFin hn, PlanarDiagramSpace.dist_ofFamily]
  have h1 : (fun i : Fin N ↦ (0, leftZeroPadFin hm G₁.shortestLoopLengths i / 4)) =
      yAxisPoint ∘ (fun i : Fin N ↦ leftZeroPadFin hm G₁.shortestLoopLengths i / 4) :=
    funext fun _ ↦ (yAxisPoint_def _).symm
  have h2 : (fun i : Fin N ↦ (0, leftZeroPadFin hn G₂.shortestLoopLengths i / 4)) =
      yAxisPoint ∘ (fun i : Fin N ↦ leftZeroPadFin hn G₂.shortestLoopLengths i / 4) :=
    funext fun _ ↦ (yAxisPoint_def _).symm
  rw [h1, h2, planarBottleneckDist_yAxisPoint_eq_seqSupDist
    (fun _ _ hij ↦ div_le_div_of_nonneg_right
      (monotone_leftZeroPadFin hm G₁.monotone_shortestLoopLengths
        (fun k ↦ (G₁.shortestLoopLengths_pos k).le) hij) (by norm_num))
    (fun _ _ hij ↦ div_le_div_of_nonneg_right
      (monotone_leftZeroPadFin hn G₂.monotone_shortestLoopLengths
        (fun k ↦ (G₂.shortestLoopLengths_pos k).le) hij) (by norm_num))
    (fun i ↦ div_nonneg (leftZeroPadFin_nonneg hm
      (fun k ↦ (G₁.shortestLoopLengths_pos k).le) i) (by norm_num))
    (fun i ↦ div_nonneg (leftZeroPadFin_nonneg hn
      (fun k ↦ (G₂.shortestLoopLengths_pos k).le) i) (by norm_num))]
  exact seqSupDist_div_pos _ _ (by norm_num)

/-- General zero-padded half-length formula for $d_{\mathrm{IC}}$ at any common target
dimension `N ≥ max (β₁ G₁) (β₁ G₂)`. -/
theorem intrinsicCechDist_eq_half_seqSupDist_of_le {N : ℕ}
    (hm : Module.finrank (ZMod 2) G₁.cycleSpace ≤ N)
    (hn : Module.finrank (ZMod 2) G₂.cycleSpace ≤ N) :
    intrinsicCechDist G₁ G₂ =
      seqSupDist
        (leftZeroPadFin hm G₁.halfShortestLoopLengths)
        (leftZeroPadFin hn G₂.halfShortestLoopLengths) / 2 := by
  have h1 : leftZeroPadFin hm G₁.halfShortestLoopLengths =
      fun i ↦ leftZeroPadFin hm G₁.shortestLoopLengths i / 2 :=
    funext fun i ↦ leftZeroPadFin_div hm G₁.shortestLoopLengths 2 i
  have h2 : leftZeroPadFin hn G₂.halfShortestLoopLengths =
      fun i ↦ leftZeroPadFin hn G₂.shortestLoopLengths i / 2 :=
    funext fun i ↦ leftZeroPadFin_div hn G₂.shortestLoopLengths 2 i
  rw [intrinsicCechDist_eq_quarter_seqSupDist_of_le G₁ G₂ hm hn, h1, h2,
    seqSupDist_div_pos _ _ (by norm_num)]
  ring

/-- Exact zero-padded half-loop formula for $d_{\mathrm{IC}}(\mathcal{G}_1, \mathcal{G}_2)$ when
$\dim_{\mathbb{F}_2} Z_1(\mathcal{G}_1; \mathbb{F}_2) \le
\dim_{\mathbb{F}_2} Z_1(\mathcal{G}_2; \mathbb{F}_2)$. -/
theorem intrinsicCechDist_eq_half_seqSupDist
    (hmn : Module.finrank (ZMod 2) G₁.cycleSpace ≤ Module.finrank (ZMod 2) G₂.cycleSpace) :
    intrinsicCechDist G₁ G₂ =
      seqSupDist (leftZeroPadFin hmn G₁.halfShortestLoopLengths)
        G₂.halfShortestLoopLengths / 2 := by
  simpa only [leftZeroPadFin_self] using
    intrinsicCechDist_eq_half_seqSupDist_of_le G₁ G₂ hmn le_rfl

/-- Symmetric `max`-dimension half-loop formula for $d_{\mathrm{IC}}(\mathcal{G}_1, \mathcal{G}_2)$,
valid for arbitrary Betti numbers (including `0`). -/
theorem intrinsicCechDist_eq_half_seqSupDist_max :
    intrinsicCechDist G₁ G₂ =
      seqSupDist
        (leftZeroPadFin (le_max_left (Module.finrank (ZMod 2) G₁.cycleSpace)
          (Module.finrank (ZMod 2) G₂.cycleSpace)) G₁.halfShortestLoopLengths)
        (leftZeroPadFin (le_max_right (Module.finrank (ZMod 2) G₁.cycleSpace)
          (Module.finrank (ZMod 2) G₂.cycleSpace)) G₂.halfShortestLoopLengths) / 2 :=
  intrinsicCechDist_eq_half_seqSupDist_of_le G₁ G₂ (le_max_left _ _) (le_max_right _ _)

/-- Exact zero-padded quarter-loop formula for $d_{\mathrm{IC}}(\mathcal{G}_1, \mathcal{G}_2)$ when
$\dim_{\mathbb{F}_2} Z_1(\mathcal{G}_1; \mathbb{F}_2) \le
\dim_{\mathbb{F}_2} Z_1(\mathcal{G}_2; \mathbb{F}_2)$. -/
theorem intrinsicCechDist_eq_quarter_seqSupDist
    (hmn : Module.finrank (ZMod 2) G₁.cycleSpace ≤ Module.finrank (ZMod 2) G₂.cycleSpace) :
    intrinsicCechDist G₁ G₂ =
      seqSupDist (leftZeroPadFin hmn G₁.shortestLoopLengths) G₂.shortestLoopLengths / 4 := by
  simpa only [leftZeroPadFin_self] using
    intrinsicCechDist_eq_quarter_seqSupDist_of_le G₁ G₂ hmn le_rfl

/-- Symmetric `max`-dimension quarter-loop formula for
$d_{\mathrm{IC}}(\mathcal{G}_1, \mathcal{G}_2)$, valid for arbitrary Betti numbers. -/
theorem intrinsicCechDist_eq_quarter_seqSupDist_max :
    intrinsicCechDist G₁ G₂ =
      seqSupDist
        (leftZeroPadFin (le_max_left (Module.finrank (ZMod 2) G₁.cycleSpace)
          (Module.finrank (ZMod 2) G₂.cycleSpace)) G₁.shortestLoopLengths)
        (leftZeroPadFin (le_max_right (Module.finrank (ZMod 2) G₁.cycleSpace)
          (Module.finrank (ZMod 2) G₂.cycleSpace)) G₂.shortestLoopLengths) / 4 :=
  intrinsicCechDist_eq_quarter_seqSupDist_of_le G₁ G₂ (le_max_left _ _) (le_max_right _ _)
end ExactDistFormula

/-! ### 6. Nontrivial Witnesses -/

section Witnesses

/-- Nontrivial separation witness: `cycleGraph 4` and `cycleGraph 8` have exact intrinsic Čech
distance `1`. -/
theorem intrinsicCechDist_cycleGraph_four_eight :
    intrinsicCechDist (cycleGraph 4 (by norm_num)) (cycleGraph 8 (by norm_num)) = 1 := by
  rw [intrinsicCechDist_def,
    intrinsicCechDiagram_cycleGraph 4 (by norm_num),
    intrinsicCechDiagram_cycleGraph 8 (by norm_num), PlanarDiagramSpace.dist_ofFamily]
  have h1 : (fun _ : Fin 1 ↦ (0, (4 : ℝ) / 4)) = yAxisPoint ∘ fun _ : Fin 1 ↦ (1 : ℝ) :=
    funext fun _ ↦ by simp only [Function.comp_apply, yAxisPoint_def]; norm_num
  have h2 : (fun _ : Fin 1 ↦ (0, (8 : ℝ) / 4)) = yAxisPoint ∘ fun _ : Fin 1 ↦ (2 : ℝ) :=
    funext fun _ ↦ by simp only [Function.comp_apply, yAxisPoint_def]; norm_num
  rw [h1, h2, planarBottleneckDist_yAxisPoint_eq_seqSupDist
    (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num),
    seqSupDist_of_nonempty, Finset.sup'_const]
  norm_num

/-- Nontrivial zero-distance witness on non-isometric metric trees: `segmentGraph 1` and
`segmentGraph 2` both have nontrivial point spaces and intrinsic Čech distance `0`. -/
theorem intrinsicCechDist_segmentGraph_one_two :
    Nontrivial (segmentGraph 1 (by norm_num)).Point ∧
    Nontrivial (segmentGraph 2 (by norm_num)).Point ∧
    intrinsicCechDist (segmentGraph 1 (by norm_num)) (segmentGraph 2 (by norm_num)) = 0 :=
  ⟨⟨⟨.vertex false, .vertex true, fun h ↦ by cases h⟩⟩,
   ⟨⟨.vertex false, .vertex true, fun h ↦ by cases h⟩⟩,
   intrinsicCechDist_of_isMetricTree (isMetricTree_segmentGraph 1 (by norm_num))
     (isMetricTree_segmentGraph 2 (by norm_num))⟩

/-- Nontrivial cycle-vs-tree separation witness: `cycleGraph 4` and `segmentGraph 1` have
intrinsic Čech distance `1`. -/
theorem intrinsicCechDist_cycleGraph_four_segmentGraph_one :
    intrinsicCechDist (cycleGraph 4 (by norm_num)) (segmentGraph 1 (by norm_num)) = 1 := by
  rw [intrinsicCechDist_comm, intrinsicCechDist_def,
    intrinsicCechDiagram_segmentGraph 1 (by norm_num),
    intrinsicCechDiagram_cycleGraph 4 (by norm_num)]
  have hempty : PlanarDiagramSpace.empty =
      PlanarDiagramSpace.ofFamily (yAxisPoint ∘ leftZeroPadFin (Nat.zero_le 1)
        (isEmptyElim : Fin 0 → ℝ)) := by
    rw [ofFamily_yAxisPoint_leftZeroPadFin (Nat.zero_le 1),
      PlanarDiagramSpace.ofFamily_of_isEmpty]
  have hcyc : (fun _ : Fin 1 ↦ (0, (4 : ℝ) / 4)) = yAxisPoint ∘ fun _ : Fin 1 ↦ (1 : ℝ) :=
    funext fun _ ↦ by simp only [Function.comp_apply, yAxisPoint_def]; norm_num
  rw [hempty, hcyc, PlanarDiagramSpace.dist_ofFamily,
    planarBottleneckDist_yAxisPoint_eq_seqSupDist
      (monotone_leftZeroPadFin (Nat.zero_le 1) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i))
      (fun _ _ _ ↦ le_rfl)
      (leftZeroPadFin_nonneg (Nat.zero_le 1) (fun i ↦ Fin.elim0 i)) (fun _ ↦ by norm_num),
    seqSupDist_of_nonempty]
  have hval : (fun i : Fin 1 ↦
      |leftZeroPadFin (Nat.zero_le 1) (isEmptyElim : Fin 0 → ℝ) i - 1|) = fun _ ↦ (1 : ℝ) := by
    funext i; fin_cases i; dsimp only
    rw [leftZeroPadFin_of_lt (Nat.zero_le 1) _ (by decide)]; norm_num
  rw [hval, Finset.sup'_const]

/-- Nontrivial zero-padding witness with distinct Betti numbers `1 < 2`: `cycleGraph 8` (loop
length `8`, quarter-length `2`, left-padded to `[0, 2]`) and `bouquetGraph 2 ![4, 12]` (loop
lengths `4, 12`, quarter-lengths `[1, 3]`) have exact intrinsic Čech distance `1`. -/
theorem intrinsicCechDist_cycleGraph_eight_bouquetGraph_four_twelve :
    intrinsicCechDist (cycleGraph 8 (by norm_num))
      (bouquetGraph 2 ![4, 12] (fun i ↦ by fin_cases i <;> norm_num)) = 1 := by
  have hpos : ∀ i : Fin 2, 0 < (![4, 12] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  rw [intrinsicCechDist_def,
    intrinsicCechDiagram_cycleGraph 8 (by norm_num),
    intrinsicCechDiagram_bouquetGraph 2 ![4, 12] hpos]
  have h1 : PlanarDiagramSpace.ofFamily (fun _ : Fin 1 ↦ (0, (8 : ℝ) / 4)) =
      PlanarDiagramSpace.ofFamily
        (yAxisPoint ∘ leftZeroPadFin (by decide : 1 ≤ 2) (fun _ : Fin 1 ↦ (2 : ℝ))) := by
    rw [ofFamily_yAxisPoint_leftZeroPadFin (by decide : 1 ≤ 2)]
    congr 1; funext _; simp only [Function.comp_apply, yAxisPoint_def]; norm_num
  have h2 : (fun i : Fin 2 ↦ (0, (![4, 12] : Fin 2 → ℝ) i / 4)) =
      yAxisPoint ∘ (![1, 3] : Fin 2 → ℝ) := by
    funext i; fin_cases i <;> (simp only [Function.comp_apply, yAxisPoint_def]; norm_num)
  rw [h1, h2, PlanarDiagramSpace.dist_ofFamily,
    planarBottleneckDist_yAxisPoint_eq_seqSupDist
      (monotone_leftZeroPadFin (by decide : 1 ≤ 2) (fun _ _ _ ↦ le_rfl) (fun _ ↦ by norm_num))
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (leftZeroPadFin_nonneg (by decide : 1 ≤ 2) (fun _ ↦ by norm_num))
      (fun i ↦ by fin_cases i <;> norm_num),
    seqSupDist_of_nonempty]
  have hconst : (fun i : Fin 2 ↦
      |leftZeroPadFin (by decide : 1 ≤ 2) (fun _ : Fin 1 ↦ (2 : ℝ)) i -
        (![1, 3] : Fin 2 → ℝ) i|) = fun _ ↦ (1 : ℝ) := by
    funext i; fin_cases i <;> dsimp only
    · rw [leftZeroPadFin_of_lt (by decide : 1 ≤ 2) _ (by decide)]; norm_num
    · rw [leftZeroPadFin_of_ge (by decide : 1 ≤ 2) _ (by decide)]; norm_num
  rw [hconst, Finset.sup'_const]
end Witnesses

end MetricGraph
