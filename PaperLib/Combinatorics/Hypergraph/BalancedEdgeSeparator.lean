module

public import PaperLib.Combinatorics.Hypergraph.Component
public import PaperLib.Combinatorics.Hypergraph.Cut
public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Probability.Concentration.VarianceSensitiveBernoulli

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases

/-!
# Balanced Edge Separators in Bounded-Degree Hypergraphs

This module develops the theory of balanced edge separators in finite hypergraphs and
multi-hypergraphs under standard Lean axioms. For an edge-indexed finite multi-hypergraph
`H : MultiHypergraph V E` with `m = #H.edges` hyperedges, a subset `R ⊆ H.edges` is a *balanced
edge separator* (`PaperLib.MultiHypergraph.IsBalancedEdgeSeparator`) if every connected component
`C` of `H.deleteEdges R` is incident to at most `m / 2` remaining hyperedges
(`2 * |E_{H \ R}(C)| ≤ m`).

Using degree-preserving block padding to `r`-uniformity and variance-sensitive `Bernoulli(p)`
bounded-differences concentration at `p = 2^{-1/r}`, we prove that for every `r ≥ 2`, every
hypergraph of rank at most `r` and maximum vertex degree at most `k` admits a balanced edge
separator `R` of cardinality at most
$$\left(\frac{1}{2} - \varepsilon_r\right) m + C_r k \sqrt{m}, \qquad
  \varepsilon_r = \bigl(1 - 2^{-1/r}\bigr)^r \ge \frac{1}{(2 r)^r},$$
where `C_r = 8 √r + 5` depends only on `r` (Koucký–Rödl–Talebanfard 2021). The savings fraction
`ε_r` is independent of the vertex degree `k`.

## Main definitions

* `PaperLib.edgeSeparatorSavings`: the hypergraph separator savings constant
  `ε_r = (1 - 2^{-1/r}) ^ r`.
* `PaperLib.edgeSeparatorErrorConst`: the explicit second-order error constant `8 * √r + 5`.
* `PaperLib.MultiHypergraph.incidentEdgesOn`: hyperedges of `H` meeting a vertex subset `S`.
* `PaperLib.MultiHypergraph.IsBalancedEdgeSeparator`: balanced edge separator predicate on
  `MultiHypergraph V E`.
* `PaperLib.Hypergraph.IsBalancedEdgeSeparator`: balanced edge separator predicate on set-based
  `Hypergraph V`.

## Main results

* `PaperLib.two_rpow_neg_le_one_sub_half`,
  `PaperLib.inv_two_mul_pow_le_edgeSeparatorSavings`,
  `PaperLib.edgeSeparatorSavings_pos`,
  `PaperLib.edgeSeparatorSavings_lt_quarter`,
  `PaperLib.one_sub_two_rpow_neg_inv_le_third`: analytic bounds on `2^{-1/r}` and `ε_r`.
* `PaperLib.MultiHypergraph.isBalancedEdgeSeparator_of_bipartition`: constructing a balanced edge
  separator by trimming the two sides of a vertex cut `H.cutEdges S`.
* `PaperLib.MultiHypergraph.bernoulliProd_goodSeparatorCut_ge`: random `Bernoulli(2^{-1/r})`
  vertex sampling yields a balanced-cut witness with probability at least `3 / 4`.
* `PaperLib.MultiHypergraph.exists_isBalancedEdgeSeparator_card_le`: quantitative balanced edge
  separator theorem on `MultiHypergraph V E` for all `r ≥ 2`, `k`, and `m`.
* `PaperLib.Hypergraph.exists_isBalancedEdgeSeparator_ncard_le`,
  `PaperLib.UniformHypergraph.exists_isBalancedEdgeSeparator_card_le`,
  `PaperLib.SimpleGraph.exists_isBalancedEdgeSeparator_card_le`: specializations to `Hypergraph V`,
  `TauCeti.UniformHypergraph r V`, and `SimpleGraph V`.

## References

* M. Koucký, V. Rödl, N. Talebanfard, *A Separator Theorem for Hypergraphs and a CSP-SAT
  Algorithm*, Logical Methods in Computer Science **17** (4:17) (2021),
  `doi:10.46298/lmcs-17(4:17)2021`.
* N. Alon, J.-H. Kim, J. Spencer, *Nearly perfect matchings in regular simple hypergraphs*,
  Israel Journal of Mathematics **100** (1997), 171–187, `doi:10.1007/BF02773639`, `MR1469109`.
-/

public section

open scoped BigOperators Finset _root_.Hypergraph
open PaperLib.ProbabilityTheory.VarianceSensitiveBernoulli

namespace PaperLib

/-! ### Analytic properties of the hypergraph separator savings constant `ε_r` -/

/-- The hypergraph balanced edge-separator savings parameter
`ε_r = (1 - 2^{-1/r}) ^ r` for real `r`. -/
@[expose]
noncomputable def edgeSeparatorSavings (r : ℝ) : ℝ :=
  (1 - (2 : ℝ) ^ (-(1 / r))) ^ r

/-- Explicit universal second-order constant `C_r = 8 √r + 5` in the quantitative hypergraph
balanced edge-separator bound `(1 / 2 - ε_r) m + C_r k √m`. -/
@[expose]
noncomputable def edgeSeparatorErrorConst (r : ℕ) : ℝ :=
  8 * Real.sqrt r + 5

/-- `edgeSeparatorErrorConst r` is strictly positive for every `r : ℕ`. -/
theorem edgeSeparatorErrorConst_pos (r : ℕ) : 0 < edgeSeparatorErrorConst r := by
  unfold edgeSeparatorErrorConst; positivity

/-- Lower bound `8 √r + 4 ≤ edgeSeparatorErrorConst r` for trimming and small-instance estimates. -/
theorem eight_mul_sqrt_add_four_le_edgeSeparatorErrorConst (r : ℕ) :
    8 * Real.sqrt r + 4 ≤ edgeSeparatorErrorConst r := by
  unfold edgeSeparatorErrorConst; linarith

/-- On integer arguments `(r : ℝ)`, `edgeSeparatorSavings` agrees with `(1 - 2^{-1/r}) ^ r`. -/
theorem edgeSeparatorSavings_natCast (r : ℕ) :
    edgeSeparatorSavings (r : ℝ) = (1 - (2 : ℝ) ^ (-(1 / (r : ℝ)))) ^ r := by
  unfold edgeSeparatorSavings
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · exact Real.rpow_natCast (1 - (2 : ℝ) ^ (-(1 / (r : ℝ)))) r

/-- At `r = 1`, `edgeSeparatorSavings 1 = 1 / 2`. -/
theorem edgeSeparatorSavings_one : edgeSeparatorSavings 1 = 1 / 2 := by
  have h := edgeSeparatorSavings_natCast 1
  have hpow : (2 : ℝ) ^ (-(1 / (1 : ℝ))) = 1 / 2 := by
    rw [div_one, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_one]; norm_num
  norm_num [hpow] at h
  exact h

/-- Convexity inequality `2^{-x} ≤ 1 - x / 2` for every `x ∈ [0, 1]`. -/
theorem two_rpow_neg_le_one_sub_half {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    (2 : ℝ) ^ (-x) ≤ 1 - x / 2 := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-Real.log 2))
    (sub_nonneg.mpr hx₁) hx₀ (sub_add_cancel 1 x)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hconv
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have harg : Real.log 2 * -x = x * -Real.log 2 := by ring
  rw [harg]
  linarith

/-- For every real `r ≥ 1`, `1 / (2 * r) ≤ 1 - 2^{-1/r}`. -/
theorem inv_two_mul_le_one_sub_two_rpow {r : ℝ} (hr : 1 ≤ r) :
    1 / (2 * r) ≤ 1 - (2 : ℝ) ^ (-(1 / r)) := by
  have hx₀ : 0 ≤ 1 / r := by positivity
  have hx₁ : 1 / r ≤ 1 := div_le_one_of_le₀ hr (by positivity)
  have h := two_rpow_neg_le_one_sub_half hx₀ hx₁
  have hhalf : (1 / r) / 2 = 1 / (2 * r) := by ring
  linarith

/-- For every integer `r ≥ 1`, `1 / (2 * r) ^ r ≤ edgeSeparatorSavings r`. -/
theorem inv_two_mul_pow_le_edgeSeparatorSavings {r : ℕ} (hr : 1 ≤ r) :
    1 / (2 * (r : ℝ)) ^ r ≤ edgeSeparatorSavings (r : ℝ) := by
  rw [edgeSeparatorSavings_natCast, one_div, ← inv_pow, ← one_div]
  have hrR : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
  exact pow_le_pow_left₀ (by positivity) (inv_two_mul_le_one_sub_two_rpow hrR) r

/-- For every real `r ≥ 1`, `0 < edgeSeparatorSavings r`. -/
theorem edgeSeparatorSavings_pos_of_one_le {r : ℝ} (hr : 1 ≤ r) :
    0 < edgeSeparatorSavings r := by
  unfold edgeSeparatorSavings
  have hbase : 0 < 1 - (2 : ℝ) ^ (-(1 / r)) := by
    have h := inv_two_mul_le_one_sub_two_rpow hr
    have hpos : 0 < 1 / (2 * r) := by positivity
    linarith
  exact Real.rpow_pos_of_pos hbase r

/-- For every integer `r ≥ 1`, `0 < edgeSeparatorSavings r`. -/
theorem edgeSeparatorSavings_pos {r : ℕ} (hr : 1 ≤ r) :
    0 < edgeSeparatorSavings (r : ℝ) :=
  edgeSeparatorSavings_pos_of_one_le (Nat.one_le_cast.mpr hr)

/-- For every integer `r ≥ 2`, `1 - 2^{-1/r} ≤ 1 / 3`. -/
theorem one_sub_two_rpow_neg_inv_le_third {r : ℕ} (hr : 2 ≤ r) :
    1 - (2 : ℝ) ^ (-(1 / (r : ℝ))) ≤ 1 / 3 := by
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hexp : -(1 / 2 : ℝ) ≤ -(1 / (r : ℝ)) :=
    neg_le_neg (one_div_le_one_div_of_le (by norm_num) hrR)
  have hmono : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / (r : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have h23 : (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hsq : ((2 / 3 : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp2 : -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 := by norm_num
      rw [hexp2, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_one]
      norm_num
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  linarith

/-- For every integer `r ≥ 2`, `edgeSeparatorSavings r < 1 / 4`. -/
theorem edgeSeparatorSavings_lt_quarter {r : ℕ} (hr : 2 ≤ r) :
    edgeSeparatorSavings (r : ℝ) < 1 / 4 := by
  rw [edgeSeparatorSavings_natCast]
  have h13 := one_sub_two_rpow_neg_inv_le_third hr
  have hpos : 0 ≤ 1 - (2 : ℝ) ^ (-(1 / (r : ℝ))) := by
    have h := inv_two_mul_le_one_sub_two_rpow (r := (r : ℝ)) (by exact_mod_cast (by omega : 1 ≤ r))
    have : (0 : ℝ) < 1 / (2 * r) := by positivity
    linarith
  calc (1 - (2 : ℝ) ^ (-(1 / (r : ℝ)))) ^ r
      ≤ (1 / 3 : ℝ) ^ r := pow_le_pow_left₀ hpos h13 r
    _ ≤ (1 / 3 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
    _ < 1 / 4 := by norm_num

/-! ### Balanced edge separators on `MultiHypergraph V E` -/

namespace MultiHypergraph

section DefsAndAPI

variable {V E : Type*}

/-- The finite set of hyperedges of `H` incident to at least one vertex of `S : Finset V`. -/
noncomputable def incidentEdgesOn (H : _root_.MultiHypergraph V E) (S : Finset V) : Finset E :=
  @Finset.filter E (fun e ↦ ∃ v ∈ H.inc e, v ∈ S) (Classical.decPred _) H.edges

/-- Membership characterization of `incidentEdgesOn H S`. -/
@[grind =]
theorem mem_incidentEdgesOn_iff {H : _root_.MultiHypergraph V E} {S : Finset V} {e : E} :
    e ∈ incidentEdgesOn H S ↔ e ∈ H.edges ∧ ∃ v ∈ H.inc e, v ∈ S :=
  @Finset.mem_filter E _ (Classical.decPred _) H.edges e

/-- Every hyperedge in `incidentEdgesOn H S` belongs to `H.edges`. -/
theorem incidentEdgesOn_subset_edges (H : _root_.MultiHypergraph V E) (S : Finset V) :
    incidentEdgesOn H S ⊆ H.edges :=
  @Finset.filter_subset E _ (Classical.decPred _) H.edges

/-- Monotonicity of `incidentEdgesOn H S` in the vertex set `S`. -/
theorem incidentEdgesOn_mono {H : _root_.MultiHypergraph V E} {S T : Finset V} (hST : S ⊆ T) :
    incidentEdgesOn H S ⊆ incidentEdgesOn H T := fun _ he ↦ by
  rcases mem_incidentEdgesOn_iff.mp he with ⟨heE, v, hv, hvS⟩
  exact mem_incidentEdgesOn_iff.mpr ⟨heE, v, hv, hST hvS⟩

/-- On any connected component `C ∈ H.components`, a hyperedge `e` meets `C` if and only if `e`
is nonempty and wholly contained in `C` (`e ∈ (H.induce C).edges ∧ (H.inc e).Nonempty`). -/
theorem mem_incidentEdgesOn_iff_mem_induce_of_mem_components {H : _root_.MultiHypergraph V E}
    {C : Finset V} (hC : C ∈ H.components) {e : E} :
    e ∈ incidentEdgesOn H C ↔ e ∈ (H.induce C).edges ∧ (H.inc e).Nonempty := by
  rw [mem_incidentEdgesOn_iff, _root_.MultiHypergraph.mem_induce_edges_iff]
  constructor
  · rintro ⟨he, v, hv, hvC⟩
    have hcomp : H.componentOf v = C := H.componentOf_eq_of_mem_components hC hvC
    refine ⟨⟨he, ?_⟩, ⟨v, hv⟩⟩
    rw [← hcomp]
    exact H.inc_subset_componentOf he hv
  · rintro ⟨⟨he, hsub⟩, v, hv⟩
    exact ⟨he, v, hv, hsub hv⟩

/-- Distinct connected components of `H` have disjoint sets of incident hyperedges. -/
theorem disjoint_incidentEdgesOn_of_mem_components {H : _root_.MultiHypergraph V E}
    {C₁ C₂ : Finset V} (hC₁ : C₁ ∈ H.components) (hC₂ : C₂ ∈ H.components) (hne : C₁ ≠ C₂) :
    Disjoint (incidentEdgesOn H C₁) (incidentEdgesOn H C₂) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  rcases (mem_incidentEdgesOn_iff_mem_induce_of_mem_components hC₁).mp he₁ with ⟨h1, v, hv⟩
  rcases (mem_incidentEdgesOn_iff_mem_induce_of_mem_components hC₂).mp he₂ with ⟨h2, _⟩
  have hv₁ : v ∈ C₁ := (_root_.MultiHypergraph.mem_induce_edges_iff.mp h1).2 hv
  have hv₂ : v ∈ C₂ := (_root_.MultiHypergraph.mem_induce_edges_iff.mp h2).2 hv
  exact Finset.disjoint_left.mp (H.pairwiseDisjoint_components hC₁ hC₂ hne) hv₁ hv₂

/-- A subset `R ⊆ H.edges` is a *balanced edge separator* of `H` if every connected component `C`
of `H.deleteEdges R` is incident to at most `#H.edges / 2` hyperedges of `H.deleteEdges R`
(`2 * #(incidentEdgesOn (H.deleteEdges R) C) ≤ #H.edges`). -/
@[expose]
def IsBalancedEdgeSeparator (H : _root_.MultiHypergraph V E) (R : Finset E) : Prop :=
  R ⊆ H.edges ∧
    ∀ C ∈ (H.deleteEdges R).components,
      2 * #(incidentEdgesOn (H.deleteEdges R) C) ≤ #H.edges

/-- Equivalence of the natural-multiplication, natural-division, and real-division formulations of
`IsBalancedEdgeSeparator`. -/
theorem isBalancedEdgeSeparator_iff_div {H : _root_.MultiHypergraph V E} {R : Finset E} :
    IsBalancedEdgeSeparator H R ↔
      R ⊆ H.edges ∧
        ∀ C ∈ (H.deleteEdges R).components,
          #(incidentEdgesOn (H.deleteEdges R) C) ≤ #H.edges / 2 := by
  refine and_congr_right' (forall₂_congr fun C _ ↦ ?_)
  rw [Nat.le_div_iff_mul_le zero_lt_two, mul_comm]

/-- Equivalence of `IsBalancedEdgeSeparator` with the real-valued half-edge bound `≤ |E| / 2`. -/
theorem isBalancedEdgeSeparator_iff_real_le {H : _root_.MultiHypergraph V E} {R : Finset E} :
    IsBalancedEdgeSeparator H R ↔
      R ⊆ H.edges ∧
        ∀ C ∈ (H.deleteEdges R).components,
          (#(incidentEdgesOn (H.deleteEdges R) C) : ℝ) ≤ (#H.edges : ℝ) / 2 := by
  refine and_congr_right' (forall₂_congr fun C _ ↦ ?_)
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
  exact_mod_cast Iff.rfl

/-- Removing all hyperedges `H.edges` trivially yields a balanced edge separator. -/
theorem isBalancedEdgeSeparator_edges (H : _root_.MultiHypergraph V E) :
    IsBalancedEdgeSeparator H H.edges := by
  refine ⟨Finset.Subset.refl _, fun C _ ↦ ?_⟩
  have hemp : incidentEdgesOn (H.deleteEdges H.edges) C = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rcases mem_incidentEdgesOn_iff.mp he with ⟨he', _⟩
    rw [_root_.MultiHypergraph.mem_deleteEdges_edges_iff] at he'
    exact he'.2 he'.1
  simp [hemp]

/-- Any subset `R ⊆ H.edges` of size at least `#H.edges / 2` (`#H.edges ≤ 2 * #R`) is trivially a
balanced edge separator. -/
theorem isBalancedEdgeSeparator_of_card_ge_half {H : _root_.MultiHypergraph V E} {R : Finset E}
    (hR : R ⊆ H.edges) (hcard : #H.edges ≤ 2 * #R) :
    IsBalancedEdgeSeparator H R := by
  classical
  refine ⟨hR, fun C _ ↦ ?_⟩
  have hsub : incidentEdgesOn (H.deleteEdges R) C ⊆ H.edges \ R := by
    intro e he
    have he' := incidentEdgesOn_subset_edges (H.deleteEdges R) C he
    rwa [_root_.MultiHypergraph.deleteEdges_edges_eq_sdiff] at he'
  have hle : #(incidentEdgesOn (H.deleteEdges R) C) ≤ #H.edges - #R := by
    calc #(incidentEdgesOn (H.deleteEdges R) C) ≤ #(H.edges \ R) := Finset.card_le_card hsub
      _ = #H.edges - #R := Finset.card_sdiff_of_subset hR
  omega

/-- Enlarging a balanced edge separator within `H.edges` preserves `IsBalancedEdgeSeparator`. -/
theorem IsBalancedEdgeSeparator.mono {H : _root_.MultiHypergraph V E} {R₁ R₂ : Finset E}
    (hsep : IsBalancedEdgeSeparator H R₁) (hR₁₂ : R₁ ⊆ R₂) (hR₂ : R₂ ⊆ H.edges) :
    IsBalancedEdgeSeparator H R₂ := by
  refine ⟨hR₂, fun C₂ hC₂ ↦ ?_⟩
  obtain ⟨u, hu⟩ := (H.deleteEdges R₂).nonempty_of_mem_components hC₂
  have huV : u ∈ H.verts := by
    have := (H.deleteEdges R₂).subset_verts_of_mem_components hC₂ hu
    rwa [_root_.MultiHypergraph.deleteEdges_verts] at this
  have hC₂_eq : C₂ = (H.deleteEdges R₂).componentOf u :=
    ((H.deleteEdges R₂).componentOf_eq_of_mem_components hC₂ hu).symm
  have hsub_hg : (H.deleteEdges R₂).IsSubhypergraph (H.deleteEdges R₁) := by
    refine ⟨by simp, fun e he ↦ ?_, fun e he ↦ ?_⟩
    · rw [_root_.MultiHypergraph.mem_deleteEdges_edges_iff] at he ⊢
      exact ⟨he.1, fun h ↦ he.2 (hR₁₂ h)⟩
    · have he₁ : e ∈ (H.deleteEdges R₁).edges := by
        rw [_root_.MultiHypergraph.mem_deleteEdges_edges_iff] at he ⊢
        exact ⟨he.1, fun h ↦ he.2 (hR₁₂ h)⟩
      rw [_root_.MultiHypergraph.deleteEdges_inc_of_mem_edges he,
        _root_.MultiHypergraph.deleteEdges_inc_of_mem_edges he₁]
  let C₁ : Finset V := (H.deleteEdges R₁).componentOf u
  have hC₁ : C₁ ∈ (H.deleteEdges R₁).components :=
    _root_.MultiHypergraph.mem_components_iff.mpr
      ⟨u, by rwa [_root_.MultiHypergraph.deleteEdges_verts], rfl⟩
  have hC_sub : C₂ ⊆ C₁ := by
    rw [hC₂_eq]
    intro v hv
    rw [_root_.MultiHypergraph.mem_componentOf_iff] at hv ⊢
    exact hv.of_isSubhypergraph hsub_hg
  have hinc_sub :
      incidentEdgesOn (H.deleteEdges R₂) C₂ ⊆ incidentEdgesOn (H.deleteEdges R₁) C₁ := by
    intro e he
    rcases mem_incidentEdgesOn_iff.mp he with ⟨he₂, v, hv, hvC₂⟩
    have he₁ : e ∈ (H.deleteEdges R₁).edges := hsub_hg.2.1 he₂
    rw [_root_.MultiHypergraph.deleteEdges_inc_of_mem_edges he₂] at hv
    exact mem_incidentEdgesOn_iff.mpr
      ⟨he₁, v, by rwa [_root_.MultiHypergraph.deleteEdges_inc_of_mem_edges he₁], hC_sub hvC₂⟩
  exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hinc_sub)).trans (hsep.2 C₁ hC₁)

/-- Constructing a balanced edge separator from a vertex bipartition `(S, H.verts \ S)`: if
removing `W₁ ⊆ E(S)` and `W₂ ⊆ E(H.verts \ S)` leaves at most `#H.edges / 2` hyperedges on each
side, then `H.cutEdges S ∪ W₁ ∪ W₂` is a balanced edge separator of `H`. -/
theorem isBalancedEdgeSeparator_of_bipartition [DecidableEq V] [DecidableEq E]
    {H : _root_.MultiHypergraph V E} (S : Finset V) {W₁ W₂ : Finset E}
    (hW₁ : W₁ ⊆ (H.induce S).edges) (hW₂ : W₂ ⊆ (H.induce (H.verts \ S)).edges)
    (hS₁ : 2 * #((H.induce S).edges \ W₁) ≤ #H.edges)
    (hS₂ : 2 * #((H.induce (H.verts \ S)).edges \ W₂) ≤ #H.edges) :
    IsBalancedEdgeSeparator H (H.cutEdges S ∪ W₁ ∪ W₂) := by
  set R : Finset E := H.cutEdges S ∪ W₁ ∪ W₂
  have hR_sub : R ⊆ H.edges := by
    refine Finset.union_subset (Finset.union_subset (H.cutEdges_subset_edges S) ?_) ?_
    · exact hW₁.trans fun _ h ↦ (_root_.MultiHypergraph.mem_induce_edges_iff.mp h).1
    · exact hW₂.trans fun _ h ↦ (_root_.MultiHypergraph.mem_induce_edges_iff.mp h).1
  refine ⟨hR_sub, fun C hC ↦ ?_⟩
  have hadj_same {u v : V} (hadj : (H.deleteEdges R).Adj u v) : u ∈ S ↔ v ∈ S := by
    rcases ((H.deleteEdges R).adj_def u v).mp hadj with ⟨e, he, hu, hv⟩
    rw [_root_.MultiHypergraph.deleteEdges_inc_of_mem_edges he] at hu hv
    rw [_root_.MultiHypergraph.mem_deleteEdges_edges_iff] at he
    constructor
    · intro huS
      by_contra hvS
      have hcut : e ∈ H.cutEdges S :=
        _root_.MultiHypergraph.mem_cutEdges_iff.mpr ⟨he.1, ⟨u, hu, huS⟩, ⟨v, hv, hvS⟩⟩
      exact he.2 (Finset.mem_union_left _ (Finset.mem_union_left _ hcut))
    · intro hvS
      by_contra huS
      have hcut : e ∈ H.cutEdges S :=
        _root_.MultiHypergraph.mem_cutEdges_iff.mpr ⟨he.1, ⟨v, hv, hvS⟩, ⟨u, hu, huS⟩⟩
      exact he.2 (Finset.mem_union_left _ (Finset.mem_union_left _ hcut))
  have hreach_same {u v : V} (hr : (H.deleteEdges R).VertReachable u v) : u ∈ S ↔ v ∈ S := by
    rcases ((H.deleteEdges R).vertReachable_def u v).mp hr with ⟨_, hv_mem, hrt⟩
    clear hr hv_mem
    induction hrt with
    | refl => exact Iff.rfl
    | @tail b c _ hbc ih => exact ih.trans (hadj_same hbc)
  obtain ⟨u₀, hu₀⟩ := (H.deleteEdges R).nonempty_of_mem_components hC
  have hC_eq : C = (H.deleteEdges R).componentOf u₀ :=
    ((H.deleteEdges R).componentOf_eq_of_mem_components hC hu₀).symm
  by_cases hu₀S : u₀ ∈ S
  · have hC_sub : C ⊆ S := fun v hv ↦ by
      rw [hC_eq, _root_.MultiHypergraph.mem_componentOf_iff] at hv
      exact (hreach_same hv).mp hu₀S
    have hinc_sub : incidentEdgesOn (H.deleteEdges R) C ⊆ (H.induce S).edges \ W₁ := by
      intro e he
      rcases (mem_incidentEdgesOn_iff_mem_induce_of_mem_components hC).mp he with ⟨hind, _⟩
      rcases _root_.MultiHypergraph.mem_induce_edges_iff.mp hind with ⟨heR, hincC⟩
      rw [_root_.MultiHypergraph.deleteEdges_inc_of_mem_edges heR] at hincC
      rcases _root_.MultiHypergraph.mem_deleteEdges_edges_iff.mp heR with ⟨heE, henotR⟩
      exact Finset.mem_sdiff.mpr
        ⟨_root_.MultiHypergraph.mem_induce_edges_iff.mpr ⟨heE, hincC.trans hC_sub⟩,
          fun hw₁ ↦ henotR (Finset.mem_union_left _ (Finset.mem_union_right _ hw₁))⟩
    exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hinc_sub)).trans hS₁
  · have hC_sub : C ⊆ H.verts \ S := fun v hv ↦ by
      have hvV : v ∈ H.verts := by
        have := (H.deleteEdges R).subset_verts_of_mem_components hC hv
        rwa [_root_.MultiHypergraph.deleteEdges_verts] at this
      rw [hC_eq, _root_.MultiHypergraph.mem_componentOf_iff] at hv
      exact Finset.mem_sdiff.mpr ⟨hvV, fun hvS ↦ hu₀S ((hreach_same hv).mpr hvS)⟩
    have hinc_sub : incidentEdgesOn (H.deleteEdges R) C ⊆ (H.induce (H.verts \ S)).edges \ W₂ := by
      intro e he
      rcases (mem_incidentEdgesOn_iff_mem_induce_of_mem_components hC).mp he with ⟨hind, _⟩
      rcases _root_.MultiHypergraph.mem_induce_edges_iff.mp hind with ⟨heR, hincC⟩
      rw [_root_.MultiHypergraph.deleteEdges_inc_of_mem_edges heR] at hincC
      rcases _root_.MultiHypergraph.mem_deleteEdges_edges_iff.mp heR with ⟨heE, henotR⟩
      exact Finset.mem_sdiff.mpr
        ⟨_root_.MultiHypergraph.mem_induce_edges_iff.mpr ⟨heE, hincC.trans hC_sub⟩,
          fun hw₂ ↦ henotR (Finset.mem_union_right _ hw₂)⟩
    exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hinc_sub)).trans hS₂

/-- Three-way partition identity for hyperedges of nonempty rank across `(S, H.verts \ S)`:
`#E(S) + #E(H.verts \ S) + #E(S, Sᶜ) = #H.edges`. -/
theorem card_induce_add_card_induce_sdiff_add_card_cutEdges [DecidableEq V]
    {H : _root_.MultiHypergraph V E} (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty) (S : Finset V) :
    #(H.induce S).edges + #(H.induce (H.verts \ S)).edges + #(H.cutEdges S) = #H.edges := by
  classical
  have hd₁₂ : Disjoint (H.induce S).edges (H.induce (H.verts \ S)).edges := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases _root_.MultiHypergraph.mem_induce_edges_iff.mp he₁ with ⟨he, hsub₁⟩
    rcases _root_.MultiHypergraph.mem_induce_edges_iff.mp he₂ with ⟨_, hsub₂⟩
    obtain ⟨v, hv⟩ := hne e he
    exact (Finset.mem_sdiff.mp (hsub₂ hv)).2 (hsub₁ hv)
  have hd₁₃ : Disjoint (H.induce S).edges (H.cutEdges S) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₃
    rcases _root_.MultiHypergraph.mem_induce_edges_iff.mp he₁ with ⟨_, hsub₁⟩
    rcases _root_.MultiHypergraph.mem_cutEdges_iff.mp he₃ with ⟨_, _, v, hv, hvnot⟩
    exact hvnot (hsub₁ hv)
  have hd₂₃ : Disjoint (H.induce (H.verts \ S)).edges (H.cutEdges S) := by
    rw [Finset.disjoint_left]
    intro e he₂ he₃
    rcases _root_.MultiHypergraph.mem_induce_edges_iff.mp he₂ with ⟨_, hsub₂⟩
    rcases _root_.MultiHypergraph.mem_cutEdges_iff.mp he₃ with ⟨_, ⟨u, hu, huS⟩, _⟩
    exact (Finset.mem_sdiff.mp (hsub₂ hu)).2 huS
  have hunion : (H.induce S).edges ∪ (H.induce (H.verts \ S)).edges ∪ H.cutEdges S = H.edges := by
    ext e
    simp only [Finset.mem_union, _root_.MultiHypergraph.mem_induce_edges_iff,
      _root_.MultiHypergraph.mem_cutEdges_iff]
    refine ⟨fun h ↦ by rcases h with (⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩ <;> exact he, fun he ↦ ?_⟩
    by_cases hsubS : H.inc e ⊆ S
    · exact Or.inl (Or.inl ⟨he, hsubS⟩)
    · rw [Finset.not_subset] at hsubS
      obtain ⟨v, hv, hvnot⟩ := hsubS
      by_cases hexS : ∃ u ∈ H.inc e, u ∈ S
      · exact Or.inr ⟨he, hexS, ⟨v, hv, hvnot⟩⟩
      · push Not at hexS
        refine Or.inl (Or.inr ⟨he, fun u hu ↦ Finset.mem_sdiff.mpr
          ⟨H.inc_subset_verts he hu, hexS u hu⟩⟩)
  rw [← Finset.card_union_of_disjoint hd₁₂,
    ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd₁₃, hd₂₃⟩), hunion]

end DefsAndAPI

/-! ### Probabilistic separator construction on `r`-uniform multi-hypergraphs -/

section UniformSeparator

variable {V E : Type*}

/-- Subset of `H.verts` selected by a Boolean vector `x : H.verts → Bool`. -/
noncomputable def sampledVerts (H : _root_.MultiHypergraph V E) (x : H.verts → Bool) : Finset V :=
  (H.verts.attach.filter fun v ↦ x v = true).map ⟨Subtype.val, Subtype.val_injective⟩

/-- Membership characterization of `sampledVerts H x`. -/
theorem mem_sampledVerts_iff {H : _root_.MultiHypergraph V E} {x : H.verts → Bool} {v : V} :
    v ∈ sampledVerts H x ↔ ∃ hv : v ∈ H.verts, x ⟨v, hv⟩ = true := by
  simp [sampledVerts]

/-- Every vertex in `sampledVerts H x` belongs to `H.verts`. -/
theorem sampledVerts_subset_verts (H : _root_.MultiHypergraph V E) (x : H.verts → Bool) :
    sampledVerts H x ⊆ H.verts := fun _ hv ↦ (mem_sampledVerts_iff.mp hv).1

/-- A Boolean sample `x : H.verts → Bool` is a *good separator cut* at parameter `(r, k)` if both
`#(H.induce (sampledVerts H x)).edges` and `#(H.cutEdges (sampledVerts H x))` deviate from their
expected values by at most `2 * √r * k * √(#H.edges)`. -/
abbrev IsGoodSeparatorCut (H : _root_.MultiHypergraph V E) (r k : ℕ) (x : H.verts → Bool) :
    Prop :=
  let m : ℝ := #H.edges
  let Δ : ℝ := 2 * Real.sqrt r * (k : ℝ) * Real.sqrt m
  |(#(H.induce (sampledVerts H x)).edges : ℝ) - m / 2| ≤ Δ ∧
    |(#(H.cutEdges (sampledVerts H x)) : ℝ) - (1 / 2 - edgeSeparatorSavings (r : ℝ)) * m| ≤ Δ

/-- From any `IsGoodSeparatorCut H r k x` on an `r`-uniform multi-hypergraph (`r ≥ 2`, `k ≥ 1`,
`1 ≤ #H.edges`), deterministic trimming produces a balanced edge separator `R` of size at most
`(1 / 2 - ε_r) #H.edges + edgeSeparatorErrorConst r * k * √(#H.edges)`. -/
theorem exists_isBalancedEdgeSeparator_of_isGoodSeparatorCut
    {H : _root_.MultiHypergraph V E} {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hm_pos : 1 ≤ #H.edges) (hunif : H.IsUniform r) {x : H.verts → Bool}
    (hgood : IsGoodSeparatorCut H r k x) :
    ∃ R : Finset E, IsBalancedEdgeSeparator H R ∧
      (#R : ℝ) ≤ (1 / 2 - edgeSeparatorSavings (r : ℝ)) * (#H.edges : ℝ) +
        edgeSeparatorErrorConst r * (k : ℝ) * Real.sqrt (#H.edges : ℝ) := by
  classical
  set S : Finset V := sampledVerts H x
  set m : ℕ := #H.edges
  set Δ : ℝ := 2 * Real.sqrt r * (k : ℝ) * Real.sqrt (m : ℝ)
  have hne : ∀ e ∈ H.edges, (H.inc e).Nonempty := fun e he ↦
    Finset.card_pos.mp (by rw [hunif e he]; omega)
  have hpart := card_induce_add_card_induce_sdiff_add_card_cutEdges (H := H) hne S
  rcases hgood with ⟨hf₁, hf₂⟩
  have hf₁_up : (#(H.induce S).edges : ℝ) ≤ (m : ℝ) / 2 + Δ := by
    linarith [(abs_sub_le_iff.mp hf₁).1]
  have hf₁_low : (m : ℝ) / 2 - Δ ≤ (#(H.induce S).edges : ℝ) := by
    linarith [(abs_sub_le_iff.mp hf₁).2]
  have hf₂_up : (#(H.cutEdges S) : ℝ) ≤ (1 / 2 - edgeSeparatorSavings (r : ℝ)) * (m : ℝ) + Δ := by
    linarith [(abs_sub_le_iff.mp hf₂).1]
  have hf₂_low : (1 / 2 - edgeSeparatorSavings (r : ℝ)) * (m : ℝ) - Δ ≤ (#(H.cutEdges S) : ℝ) := by
    linarith [(abs_sub_le_iff.mp hf₂).2]
  have hε_lt : edgeSeparatorSavings (r : ℝ) < 1 / 4 := edgeSeparatorSavings_lt_quarter hr
  have hf₃_up : (#(H.induce (H.verts \ S)).edges : ℝ) ≤ (m : ℝ) / 2 + 2 * Δ := by
    have hpartR : (#(H.induce S).edges : ℝ) + (#(H.induce (H.verts \ S)).edges : ℝ) +
        (#(H.cutEdges S) : ℝ) = (m : ℝ) := by exact_mod_cast hpart
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  obtain ⟨W₁, hW₁_sub, hW₁_card⟩ :=
    Finset.exists_subset_card_eq (s := (H.induce S).edges) (n := #(H.induce S).edges - m / 2)
      (Nat.sub_le _ _)
  obtain ⟨W₂, hW₂_sub, hW₂_card⟩ :=
    Finset.exists_subset_card_eq (s := (H.induce (H.verts \ S)).edges)
      (n := #(H.induce (H.verts \ S)).edges - m / 2) (Nat.sub_le _ _)
  have hrem₁ : 2 * #((H.induce S).edges \ W₁) ≤ m := by
    rw [Finset.card_sdiff_of_subset hW₁_sub, hW₁_card]
    omega
  have hrem₂ : 2 * #((H.induce (H.verts \ S)).edges \ W₂) ≤ m := by
    rw [Finset.card_sdiff_of_subset hW₂_sub, hW₂_card]
    omega
  refine ⟨H.cutEdges S ∪ W₁ ∪ W₂,
    isBalancedEdgeSeparator_of_bipartition S hW₁_sub hW₂_sub hrem₁ hrem₂, ?_⟩
  have hcard_union : #(H.cutEdges S ∪ W₁ ∪ W₂) ≤ #(H.cutEdges S) + #W₁ + #W₂ :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hhalf_ge : ((m : ℝ) - 1) / 2 ≤ ((m / 2 : ℕ) : ℝ) := by
    have hdiv : m - 1 ≤ 2 * (m / 2) := by omega
    have hdivR : (m : ℝ) - 1 ≤ 2 * ((m / 2 : ℕ) : ℝ) := by
      have : ((m - 1 : ℕ) : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast hdiv
      rwa [Nat.cast_sub hm_pos, Nat.cast_one] at this
    linarith
  have hW₁_le : (#W₁ : ℝ) ≤ Δ + 1 / 2 := by
    rw [hW₁_card]
    by_cases hle : #(H.induce S).edges ≤ m / 2
    · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]
      have hΔ : 0 ≤ Δ := by positivity
      linarith
    · rw [Nat.cast_sub (le_of_not_ge hle)]
      linarith
  have hW₂_le : (#W₂ : ℝ) ≤ 2 * Δ + 1 / 2 := by
    rw [hW₂_card]
    by_cases hle : #(H.induce (H.verts \ S)).edges ≤ m / 2
    · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]
      have hΔ : 0 ≤ Δ := by positivity
      linarith
    · rw [Nat.cast_sub (le_of_not_ge hle)]
      linarith
  have h1_le_ksqrt : (1 : ℝ) ≤ (k : ℝ) * Real.sqrt (m : ℝ) := by
    have hkR : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have hmR : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg m), one_pow]
      exact Nat.one_le_cast.mpr hm_pos
    nlinarith
  calc (#(H.cutEdges S ∪ W₁ ∪ W₂) : ℝ)
      ≤ (#(H.cutEdges S) : ℝ) + (#W₁ : ℝ) + (#W₂ : ℝ) := by exact_mod_cast hcard_union
    _ ≤ ((1 / 2 - edgeSeparatorSavings (r : ℝ)) * (m : ℝ) + Δ) + (Δ + 1 / 2) + (2 * Δ + 1 / 2) := by
        linarith
    _ = (1 / 2 - edgeSeparatorSavings (r : ℝ)) * (m : ℝ) + 4 * Δ + 1 := by ring
    _ ≤ (1 / 2 - edgeSeparatorSavings (r : ℝ)) * (m : ℝ) +
          edgeSeparatorErrorConst r * (k : ℝ) * Real.sqrt (m : ℝ) := by
        unfold edgeSeparatorErrorConst
        dsimp only [Δ]
        nlinarith [Real.sqrt_nonneg r, Real.sqrt_nonneg (m : ℝ)]

private lemma four_mul_exp_neg_four_le_quarter : 4 * Real.exp (-4) ≤ 1 / 4 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have h16 : (16 : ℝ) ≤ Real.exp 4 := by
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
      _ = Real.exp ((4 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 4).symm
      _ = Real.exp 4 := by norm_num
  have hexp4_pos : 0 < Real.exp 4 := Real.exp_pos 4
  rw [Real.exp_neg]
  have hinv : (Real.exp 4)⁻¹ ≤ 1 / 16 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h16
  linarith

/-- On an `r`-uniform multi-hypergraph (`r ≥ 2`, `k ≥ 1`, `#H.verts ≤ r * #H.edges`) in the
non-trivial regime `4 < (#H.verts : ℝ) * p * (1 - p)` (`p = 2^{-1/r}`), random `Bernoulli(p)`
vertex sampling produces an `IsGoodSeparatorCut H r k` with probability at least
`1 - 4 * exp(-4) ≥ 3 / 4`. -/
theorem bernoulliProd_goodSeparatorCut_ge [DecidableEq V] {H : _root_.MultiHypergraph V E} {r k : ℕ}
    (hr : 2 ≤ r) (hk : 1 ≤ k) (hunif : H.IsUniform r) (hdeg : ∀ v : V, H.degree v ≤ k)
    (hverts : #H.verts ≤ r * #H.edges)
    (hlarge : 4 < (#H.verts : ℝ) * (2 : ℝ) ^ (-(1 / (r : ℝ))) *
      (1 - (2 : ℝ) ^ (-(1 / (r : ℝ))))) :
    3 / 4 ≤ ∑ x : H.verts → Bool with IsGoodSeparatorCut H r k x,
      bernoulliProdWeight ((2 : ℝ) ^ (-(1 / (r : ℝ)))) x := by
  classical
  set p : ℝ := (2 : ℝ) ^ (-(1 / (r : ℝ)))
  set m : ℕ := #H.edges
  set n : ℕ := #H.verts
  have hr_pos : 0 < r := by omega
  have hrR_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  have hp₀ : 0 ≤ p := by dsimp only [p]; positivity
  have hp₁ : p ≤ 1 := by
    dsimp only [p]
    calc (2 : ℝ) ^ (-(1 / (r : ℝ))) ≤ (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_nonpos.mpr (by positivity))
      _ = 1 := Real.rpow_zero 2
  have hp_pow : p ^ r = 1 / 2 := by
    dsimp only [p]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : -(1 / (r : ℝ)) * (r : ℝ) = -1 := by field_simp [hrR_pos.ne']
    rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_one]
    norm_num
  have h1p_pow : (1 - p) ^ r = edgeSeparatorSavings (r : ℝ) :=
    (edgeSeparatorSavings_natCast r).symm
  let f₁ : (H.verts → Bool) → ℝ := fun x ↦ (#(H.induce (sampledVerts H x)).edges : ℝ)
  let f₂ : (H.verts → Bool) → ℝ := fun x ↦ (#(H.cutEdges (sampledVerts H x)) : ℝ)
  let f₃ : (H.verts → Bool) → ℝ := fun x ↦ (#(H.induce (H.verts \ sampledVerts H x)).edges : ℝ)
  -- Step 1: Expectations of `f₁`, `f₃`, and `f₂`.
  have hedge_true (e : E) (he : e ∈ H.edges) :
      bernoulliProdExpect p (fun x : H.verts → Bool ↦
        if H.inc e ⊆ sampledVerts H x then (1 : ℝ) else 0) = 1 / 2 := by
    let T : Finset H.verts := H.verts.attach.filter fun v ↦ (v : V) ∈ H.inc e
    have hT_card : #T = r := by
      have hbij : T.map ⟨Subtype.val, Subtype.val_injective⟩ = H.inc e := by
        ext v
        simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.coeFn_mk, Subtype.exists]
        exact ⟨fun ⟨_, _, h, rfl⟩ ↦ h, fun hv ↦ ⟨v, H.inc_subset_verts he hv, hv, rfl⟩⟩
      rw [← hunif e he, ← hbij, Finset.card_map]
    have hfn :
        (fun x : H.verts → Bool ↦ if H.inc e ⊆ sampledVerts H x then (1 : ℝ) else 0) =
        (fun x : H.verts → Bool ↦ if ∀ v ∈ T, x v = true then (1 : ℝ) else 0) := by
      ext x
      refine if_ctx_congr ⟨fun h v hv ↦ ?_, fun h u hu ↦ ?_⟩ (fun _ ↦ rfl) (fun _ ↦ rfl)
      · rw [Finset.mem_filter] at hv
        rcases mem_sampledVerts_iff.mp (h hv.2) with ⟨_, hxv⟩
        exact hxv
      · exact mem_sampledVerts_iff.mpr
          ⟨H.inc_subset_verts he hu, h ⟨u, H.inc_subset_verts he hu⟩
            (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hu⟩)⟩
    rw [hfn, bernoulliProdExpect_all_true, hT_card, hp_pow]
  have hedge_false (e : E) (he : e ∈ H.edges) :
      bernoulliProdExpect p (fun x : H.verts → Bool ↦
        if H.inc e ⊆ H.verts \ sampledVerts H x then (1 : ℝ) else 0) =
      edgeSeparatorSavings (r : ℝ) := by
    let T : Finset H.verts := H.verts.attach.filter fun v ↦ (v : V) ∈ H.inc e
    have hT_card : #T = r := by
      have hbij : T.map ⟨Subtype.val, Subtype.val_injective⟩ = H.inc e := by
        ext v
        simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.coeFn_mk, Subtype.exists]
        exact ⟨fun ⟨_, _, h, rfl⟩ ↦ h, fun hv ↦ ⟨v, H.inc_subset_verts he hv, hv, rfl⟩⟩
      rw [← hunif e he, ← hbij, Finset.card_map]
    have hfn :
        (fun x : H.verts → Bool ↦ if H.inc e ⊆ H.verts \ sampledVerts H x then (1 : ℝ) else 0) =
        (fun x : H.verts → Bool ↦ if ∀ v ∈ T, x v = false then (1 : ℝ) else 0) := by
      ext x
      refine if_ctx_congr ⟨fun h v hv ↦ ?_, fun h u hu ↦ ?_⟩ (fun _ ↦ rfl) (fun _ ↦ rfl)
      · rw [Finset.mem_filter] at hv
        have hnot := (Finset.mem_sdiff.mp (h hv.2)).2
        rw [mem_sampledVerts_iff] at hnot
        push Not at hnot
        exact Bool.eq_false_iff.mpr (hnot v.2)
      · refine Finset.mem_sdiff.mpr ⟨H.inc_subset_verts he hu, fun hs ↦ ?_⟩
        rcases mem_sampledVerts_iff.mp hs with ⟨huV, hxu⟩
        have hxf := h ⟨u, huV⟩ (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hu⟩)
        exact Bool.false_ne_true (hxf.symm.trans hxu)
    rw [hfn, bernoulliProdExpect_all_false, hT_card, h1p_pow]
  have hmean₁ : bernoulliProdExpect p f₁ = (m : ℝ) / 2 := by
    have hf₁_sum : f₁ = fun x : H.verts → Bool ↦
        ∑ e ∈ H.edges, if H.inc e ⊆ sampledVerts H x then (1 : ℝ) else 0 := by
      ext x
      dsimp only [f₁]
      rw [_root_.MultiHypergraph.induce_edges,
        Subsingleton.elim (Classical.decPred _) inferInstance, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> simp
    rw [hf₁_sum, bernoulliProdExpect_sum, Finset.sum_congr rfl hedge_true, Finset.sum_const,
      nsmul_eq_mul]
    dsimp only [m]
    ring
  have hmean₃ : bernoulliProdExpect p f₃ = edgeSeparatorSavings (r : ℝ) * (m : ℝ) := by
    have hf₃_sum : f₃ = fun x : H.verts → Bool ↦
        ∑ e ∈ H.edges, if H.inc e ⊆ H.verts \ sampledVerts H x then (1 : ℝ) else 0 := by
      ext x
      dsimp only [f₃]
      rw [_root_.MultiHypergraph.induce_edges,
        Subsingleton.elim (Classical.decPred _) inferInstance, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> simp
    rw [hf₃_sum, bernoulliProdExpect_sum, Finset.sum_congr rfl hedge_false, Finset.sum_const,
      nsmul_eq_mul, mul_comm]
  have hmean₂ : bernoulliProdExpect p f₂ = (1 / 2 - edgeSeparatorSavings (r : ℝ)) * (m : ℝ) := by
    have hne : ∀ e ∈ H.edges, (H.inc e).Nonempty := fun e he ↦
      Finset.card_pos.mp (by rw [hunif e he]; omega)
    have hf₂_eq : f₂ = fun x ↦ (m : ℝ) - f₁ x - f₃ x := by
      ext x
      have hpart := card_induce_add_card_induce_sdiff_add_card_cutEdges (H := H) hne
        (sampledVerts H x)
      have hpartR : f₁ x + f₃ x + f₂ x = (m : ℝ) := by
        dsimp only [f₁, f₂, f₃, m]
        exact_mod_cast hpart
      linarith
    rw [hf₂_eq, bernoulliProdExpect_sub, bernoulliProdExpect_sub, bernoulliProdExpect_const,
      hmean₁, hmean₃]
    ring
  -- Step 2: Single-coordinate bit-flip bounded differences `≤ k` for `f₁` and `f₂`.
  have hflip_indicator {P : Finset V → E → Prop} [∀ S, DecidablePred (P S)]
      (hP : ∀ (S₁ S₂ : Finset V) (e : E), e ∈ H.edges →
        (∀ u ∈ H.inc e, u ∈ S₁ ↔ u ∈ S₂) → (P S₁ e ↔ P S₂ e)) :
      HasFlipBoundedDiff (fun x : H.verts → Bool ↦
        (#(H.edges.filter (P (sampledVerts H x))) : ℝ)) (k : ℝ) := by
    intro x i
    set x' := Function.update x i (!x i)
    have hagrees (e : E) (he : e ∈ H.edges) (hnot : e ∉ H.incEdges (i : V)) :
        P (sampledVerts H x) e ↔ P (sampledVerts H x') e := by
      refine hP _ _ e he fun u hu ↦ ?_
      have huV : u ∈ H.verts := H.inc_subset_verts he hu
      have hne : (⟨u, huV⟩ : H.verts) ≠ i := by
        intro heq
        apply hnot
        rw [_root_.MultiHypergraph.mem_incEdges_iff]
        exact ⟨he, by simpa [← heq] using hu⟩
      rw [mem_sampledVerts_iff, mem_sampledVerts_iff]
      exact ⟨fun ⟨hv, hx⟩ ↦ ⟨hv, by
          dsimp only [x']
          rwa [Function.update_of_ne (show (⟨u, hv⟩ : H.verts) ≠ i from hne)]⟩,
        fun ⟨hv, hx⟩ ↦ ⟨hv, by
          dsimp only [x'] at hx
          rwa [Function.update_of_ne (show (⟨u, hv⟩ : H.verts) ≠ i from hne)] at hx⟩⟩
    let A := H.edges.filter (P (sampledVerts H x))
    let B := H.edges.filter (P (sampledVerts H x'))
    have hsubAB : A \ B ⊆ H.incEdges (i : V) := by
      intro e he
      simp only [A, B, Finset.mem_sdiff, Finset.mem_filter] at he
      by_contra hnot
      exact he.2 ⟨he.1.1, (hagrees e he.1.1 hnot).mp he.1.2⟩
    have hsubBA : B \ A ⊆ H.incEdges (i : V) := by
      intro e he
      simp only [A, B, Finset.mem_sdiff, Finset.mem_filter] at he
      by_contra hnot
      exact he.2 ⟨he.1.1, (hagrees e he.1.1 hnot).mpr he.1.2⟩
    have hdeg_i : #(H.incEdges (i : V)) ≤ k :=
      hdeg (i : V)
    have hle1 : #A ≤ #B + k := by
      calc #A ≤ #(A \ B) + #B := by
            have := Finset.card_sdiff_add_card_inter A B
            have := Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := B))
            omega
        _ ≤ #(H.incEdges (i : V)) + #B := Nat.add_le_add_right (Finset.card_le_card hsubAB) _
        _ ≤ k + #B := Nat.add_le_add_right hdeg_i _
        _ = #B + k := Nat.add_comm _ _
    have hle2 : #B ≤ #A + k := by
      calc #B ≤ #(B \ A) + #A := by
            have := Finset.card_sdiff_add_card_inter B A
            have := Finset.card_le_card (Finset.inter_subset_right (s₁ := B) (s₂ := A))
            omega
        _ ≤ #(H.incEdges (i : V)) + #A := Nat.add_le_add_right (Finset.card_le_card hsubBA) _
        _ ≤ k + #A := Nat.add_le_add_right hdeg_i _
        _ = #A + k := Nat.add_comm _ _
    change |(#A : ℝ) - (#B : ℝ)| ≤ (k : ℝ)
    have hle1R : (#A : ℝ) ≤ (#B : ℝ) + (k : ℝ) := by exact_mod_cast hle1
    have hle2R : (#B : ℝ) ≤ (#A : ℝ) + (k : ℝ) := by exact_mod_cast hle2
    rw [abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩
  have hf₁_bdd : HasFlipBoundedDiff f₁ (k : ℝ) := by
    have h := hflip_indicator (P := fun S e ↦ H.inc e ⊆ S) fun S₁ S₂ e _ hiff ↦
      ⟨fun h1 u hu ↦ (hiff u hu).mp (h1 hu), fun h2 u hu ↦ (hiff u hu).mpr (h2 hu)⟩
    convert h using 1
    ext x
    dsimp only [f₁]
    rw [_root_.MultiHypergraph.induce_edges,
      Subsingleton.elim (Classical.decPred _) inferInstance]
  have hf₂_bdd : HasFlipBoundedDiff f₂ (k : ℝ) := by
    have h := hflip_indicator
      (P := fun S e ↦ (∃ u ∈ H.inc e, u ∈ S) ∧ ∃ v ∈ H.inc e, v ∉ S)
      fun S₁ S₂ e _ hiff ↦ by
        refine and_congr ⟨fun ⟨u, hu, huS⟩ ↦ ⟨u, hu, (hiff u hu).mp huS⟩,
          fun ⟨u, hu, huS⟩ ↦ ⟨u, hu, (hiff u hu).mpr huS⟩⟩
          ⟨fun ⟨v, hv, hvS⟩ ↦ ⟨v, hv, fun h ↦ hvS ((hiff v hv).mpr h)⟩,
          fun ⟨v, hv, hvS⟩ ↦ ⟨v, hv, fun h ↦ hvS ((hiff v hv).mp h)⟩⟩
    convert h using 1
    ext x
    dsimp only [f₂]
    rw [_root_.MultiHypergraph.cutEdges_def,
      Subsingleton.elim (Classical.decPred _) inferInstance]
  -- Step 3: Apply `bernoulliProd_abs_sub_ge_le` at `α = 4` and union bound.
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hcard_verts : Fintype.card H.verts = n := Fintype.card_coe H.verts
  have hα_lt : (4 : ℝ) <
      2 * Real.sqrt ((Fintype.card H.verts : ℝ) * (k : ℝ) ^ 2 * p * (1 - p)) / (k : ℝ) := by
    rw [hcard_verts, lt_div_iff₀ hk_pos]
    have hsq_lt : (4 * (k : ℝ)) ^ 2 <
        (2 * Real.sqrt ((n : ℝ) * (k : ℝ) ^ 2 * p * (1 - p))) ^ 2 := by
      have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [hlarge, sq_pos_of_pos hk_pos]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  have htail₁ :=
    bernoulliProd_abs_sub_ge_le hp₀ hp₁ hk_pos hf₁_bdd (by norm_num : (0 : ℝ) < 4) hα_lt
  have htail₂ :=
    bernoulliProd_abs_sub_ge_le hp₀ hp₁ hk_pos hf₂_bdd (by norm_num : (0 : ℝ) < 4) hα_lt
  rw [hmean₁] at htail₁
  rw [hmean₂] at htail₂
  have h4σ_le :
      4 * Real.sqrt ((Fintype.card H.verts : ℝ) * (k : ℝ) ^ 2 * p * (1 - p)) ≤
        2 * Real.sqrt r * (k : ℝ) * Real.sqrt (m : ℝ) := by
    rw [hcard_verts]
    have hp1p_quarter : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have hn_le : (n : ℝ) ≤ (r : ℝ) * (m : ℝ) := by exact_mod_cast hverts
    have hsq_le :
        (4 * Real.sqrt ((n : ℝ) * (k : ℝ) ^ 2 * p * (1 - p))) ^ 2 ≤
          (2 * Real.sqrt r * (k : ℝ) * Real.sqrt (m : ℝ)) ^ 2 := by
      have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hrhs_sq :
          (2 * Real.sqrt r * (k : ℝ) * Real.sqrt (m : ℝ)) ^ 2 =
            4 * (r : ℝ) * (k : ℝ) ^ 2 * (m : ℝ) := by
        calc (2 * Real.sqrt r * (k : ℝ) * Real.sqrt (m : ℝ)) ^ 2
            = 4 * (Real.sqrt r) ^ 2 * (k : ℝ) ^ 2 * (Real.sqrt (m : ℝ)) ^ 2 := by ring
          _ = 4 * (r : ℝ) * (k : ℝ) ^ 2 * (m : ℝ) := by
              rw [Real.sq_sqrt (Nat.cast_nonneg r), Real.sq_sqrt (Nat.cast_nonneg m)]
      rw [hrhs_sq]
      have hnp : (n : ℝ) * (p * (1 - p)) ≤ ((r : ℝ) * (m : ℝ)) * (1 / 4) :=
        mul_le_mul hn_le hp1p_quarter (by positivity) (by positivity)
      nlinarith [sq_nonneg (k : ℝ)]
    exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
  set σ : ℝ := Real.sqrt ((Fintype.card H.verts : ℝ) * (k : ℝ) ^ 2 * p * (1 - p))
  let bad₁ : Finset (H.verts → Bool) :=
    Finset.univ.filter fun x ↦ 4 * σ ≤ |f₁ x - (m : ℝ) / 2|
  let bad₂ : Finset (H.verts → Bool) :=
    Finset.univ.filter fun x ↦ 4 * σ ≤ |f₂ x - (1 / 2 - edgeSeparatorSavings (r : ℝ)) * (m : ℝ)|
  let good : Finset (H.verts → Bool) :=
    Finset.univ.filter fun x ↦ IsGoodSeparatorCut H r k x
  have hcompl_sub : Finset.univ \ good ⊆ bad₁ ∪ bad₂ := by
    intro x hx
    simp only [good, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
      IsGoodSeparatorCut, not_and_or, not_le] at hx
    simp only [bad₁, bad₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with h1 | h2
    · exact Or.inl (h4σ_le.trans h1.le)
    · exact Or.inr (h4σ_le.trans h2.le)
  have hbad_mass :
      ∑ x ∈ Finset.univ \ good, bernoulliProdWeight p x ≤ 4 * Real.exp (-(4 : ℝ) ^ 2 / 4) := by
    calc ∑ x ∈ Finset.univ \ good, bernoulliProdWeight p x
        ≤ ∑ x ∈ bad₁ ∪ bad₂, bernoulliProdWeight p x :=
          Finset.sum_le_sum_of_subset_of_nonneg hcompl_sub fun x _ _ ↦
            bernoulliProdWeight_nonneg hp₀ hp₁ x
      _ ≤ (∑ x ∈ bad₁, bernoulliProdWeight p x) + ∑ x ∈ bad₂, bernoulliProdWeight p x := by
          have hu := Finset.sum_union_inter (s₁ := bad₁) (s₂ := bad₂) (f := bernoulliProdWeight p)
          have hi := Finset.sum_nonneg (s := bad₁ ∩ bad₂) fun x _ ↦
            bernoulliProdWeight_nonneg hp₀ hp₁ x
          linarith
      _ ≤ 2 * Real.exp (-(4 : ℝ) ^ 2 / 4) + 2 * Real.exp (-(4 : ℝ) ^ 2 / 4) :=
          add_le_add htail₁ htail₂
      _ = 4 * Real.exp (-(4 : ℝ) ^ 2 / 4) := by ring
  have hexp_simp : -(4 : ℝ) ^ 2 / 4 = -4 := by norm_num
  rw [hexp_simp] at hbad_mass
  have hpart_prob :
      (∑ x ∈ good, bernoulliProdWeight p x) + ∑ x ∈ Finset.univ \ good, bernoulliProdWeight p x =
        1 := by
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ good), add_sub_cancel, sum_bernoulliProdWeight]
  linarith [four_mul_exp_neg_four_le_quarter]

/-- Quantitative balanced edge separator theorem for `r`-uniform multi-hypergraphs without
isolated-vertex bloat (`#H.verts ≤ r * #H.edges`). -/
theorem exists_isBalancedEdgeSeparator_card_le_of_isUniform
    {H : _root_.MultiHypergraph V E} {r k : ℕ} (hr : 2 ≤ r) (hunif : H.IsUniform r)
    (hdeg : ∀ v : V, H.degree v ≤ k) (hverts : #H.verts ≤ r * #H.edges) :
    ∃ R : Finset E, IsBalancedEdgeSeparator H R ∧
      (#R : ℝ) ≤ (1 / 2 - edgeSeparatorSavings (r : ℝ)) * (#H.edges : ℝ) +
        edgeSeparatorErrorConst r * (k : ℝ) * Real.sqrt (#H.edges : ℝ) := by
  classical
  set m : ℕ := #H.edges
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · refine ⟨H.edges, isBalancedEdgeSeparator_edges H, ?_⟩
    simp [m, hm0]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · -- If `k = 0`, every vertex has degree `0`, forcing `m = 0` since `r ≥ 2`.
    obtain ⟨e, he⟩ := Finset.card_pos.mp hm_pos
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hunif e he]; omega)
    have hdeg_v : H.degree v ≤ 0 := hdeg v
    have hpos_v : 0 < H.degree v := by
      rw [H.degree_def]
      exact Finset.card_pos.mpr ⟨e, H.mem_incEdges_iff.mpr ⟨he, hv⟩⟩
    omega
  set p : ℝ := (2 : ℝ) ^ (-(1 / (r : ℝ)))
  by_cases hlarge : 4 < (#H.verts : ℝ) * p * (1 - p)
  · have hmass := bernoulliProd_goodSeparatorCut_ge hr hk_pos hunif hdeg hverts hlarge
    have hne : (Finset.univ.filter fun x : H.verts →
      Bool ↦ IsGoodSeparatorCut H r k x).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hmass
      norm_num at hmass
    obtain ⟨x, hx⟩ := hne
    exact exists_isBalancedEdgeSeparator_of_isGoodSeparatorCut hr hk_pos hm_pos hunif
      (Finset.mem_filter.mp hx).2
  · -- Small-`n` base case: `(#H.verts : ℝ) * p * (1 - p) ≤ 4` implies `m ≤ 16 k`, so `R = H.edges`
    -- already satisfies `(#R : ℝ) ≤ (1 / 2 - ε_r) m + C_r k √m`.
    push Not at hlarge
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    have h1p_ge : 1 / (2 * (r : ℝ)) ≤ 1 - p := inv_two_mul_le_one_sub_two_rpow hr1
    have hp_ge : (1 / 2 : ℝ) ≤ p := by
      dsimp only [p]
      calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by
            rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_one]; norm_num
        _ ≤ (2 : ℝ) ^ (-(1 / (r : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (neg_le_neg (div_le_one_of_le₀ hr1 (by positivity)))
    have hp1p_ge : 1 / (4 * (r : ℝ)) ≤ p * (1 - p) := by
      calc 1 / (4 * (r : ℝ)) = (1 / 2) * (1 / (2 * (r : ℝ))) := by ring
        _ ≤ p * (1 - p) := mul_le_mul hp_ge h1p_ge (by positivity) (by positivity)
    have hn_le : (#H.verts : ℝ) ≤ 16 * (r : ℝ) := by
      have hmul : (#H.verts : ℝ) * (1 / (4 * (r : ℝ))) ≤ 4 :=
        (mul_le_mul_of_nonneg_left hp1p_ge (Nat.cast_nonneg _)).trans
          (by linarith [hlarge] : (#H.verts : ℝ) * (p * (1 - p)) ≤ 4)
      have hr_pos : (0 : ℝ) < 4 * (r : ℝ) := by positivity
      rw [mul_one_div, div_le_iff₀ hr_pos] at hmul
      linarith
    have hhandshake : r * m ≤ #H.verts * k := by
      have hsum_inc : ∑ e ∈ H.edges, #(H.inc e) = r * m := by
        rw [Finset.sum_congr rfl fun e he ↦ hunif e he, Finset.sum_const, smul_eq_mul, mul_comm]
      have hsum_deg : ∑ v ∈ H.verts, H.degree v = ∑ e ∈ H.edges, #(H.inc e) :=
        H.sum_degree_eq_sum_card_inc
      rw [← hsum_inc, ← hsum_deg]
      calc ∑ v ∈ H.verts, H.degree v ≤ ∑ _v ∈ H.verts, k :=
            Finset.sum_le_sum fun v _ ↦ hdeg v
        _ = #H.verts * k := by simp
    have hm_le_16k : (m : ℝ) ≤ 16 * (k : ℝ) := by
      have hr_pos : (0 : ℝ) < r := by positivity
      have hrm : (r : ℝ) * (m : ℝ) ≤ (#H.verts : ℝ) * (k : ℝ) := by exact_mod_cast hhandshake
      have hrm2 : (r : ℝ) * (m : ℝ) ≤ 16 * (r : ℝ) * (k : ℝ) :=
        hrm.trans (mul_le_mul_of_nonneg_right hn_le (Nat.cast_nonneg k))
      nlinarith
    have hsqrt_m : Real.sqrt (m : ℝ) ≤ 4 * (k : ℝ) := by
      have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk_pos
      have hm_le_sq : (m : ℝ) ≤ (4 * (k : ℝ)) ^ 2 := by nlinarith
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hm_le_sq⟩
    have hm_le_4ksqrt : (m : ℝ) ≤ 4 * (k : ℝ) * Real.sqrt (m : ℝ) := by
      calc (m : ℝ) = Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
            (Real.mul_self_sqrt (Nat.cast_nonneg m)).symm
        _ ≤ (4 * (k : ℝ)) * Real.sqrt (m : ℝ) :=
            mul_le_mul_of_nonneg_right hsqrt_m (Real.sqrt_nonneg _)
        _ = 4 * (k : ℝ) * Real.sqrt (m : ℝ) := by ring
    refine ⟨H.edges, isBalancedEdgeSeparator_edges H, ?_⟩
    have hε_lt : edgeSeparatorSavings (r : ℝ) < 1 / 4 := edgeSeparatorSavings_lt_quarter hr
    unfold edgeSeparatorErrorConst
    have hsqrt_r : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
    have hksqrt_nonneg : 0 ≤ (k : ℝ) * Real.sqrt (m : ℝ) := by positivity
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

end UniformSeparator

/-! ### Degree-preserving block padding from rank `≤ r` to `r`-uniformity -/

section GeneralRank

variable {V E : Type*}

private lemma card_fin_filter_lt {r d : ℕ} (hd : d ≤ r) :
    #(Finset.univ.filter fun j : Fin r ↦ j.1 < d) = d := by
  let f : Fin d ↪ Fin r := ⟨fun i ↦ ⟨i.1, i.2.trans_le hd⟩, fun i₁ i₂ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have heq : (Finset.univ.filter fun j : Fin r ↦ j.1 < d) = Finset.univ.map f := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
  rw [heq, Finset.card_map, Finset.card_fin]

/-- Degree-preserving `r`-uniform block-padded multi-hypergraph `padToUniform H r k` on
`V ⊕ (ℕ × Fin r)`, partitioning hyperedges into blocks of size `k` and removing isolated
vertices. -/
noncomputable def padToUniform (H : _root_.MultiHypergraph V E) (r k : ℕ) :
    _root_.MultiHypergraph (V ⊕ (ℕ × Fin r)) E :=
  let idxOf (e : E) : ℕ :=
    @dite _ (e ∈ H.edges) (Classical.dec _) (fun he ↦ (H.edges.equivFin ⟨e, he⟩).1) (fun _ ↦ 0)
  let padInc (e : E) : Finset (V ⊕ (ℕ × Fin r)) :=
    @ite _ (e ∈ H.edges) (Classical.dec _)
      (Finset.disjUnion
        ((H.inc e).map ⟨Sum.inl, Sum.inl_injective⟩)
        (((Finset.univ : Finset (Fin r)).filter fun j : Fin r ↦ j.1 < r - #(H.inc e)).map
          ⟨fun j ↦ Sum.inr (idxOf e / k, j),
            fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩)
        (by
          rw [Finset.disjoint_left]
          intro w hw₁ hw₂
          rcases Finset.mem_map.mp hw₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_map.mp hw₂ with ⟨_, _, h⟩
          cases h))
      ∅
  { verts := @Finset.biUnion E (V ⊕ (ℕ × Fin r)) (Classical.decEq _) H.edges padInc
    edges := H.edges
    inc := padInc
    inc_subset_verts := by
      classical
      intro e he
      rw [Subsingleton.elim (Classical.decEq _) inferInstance]
      exact Finset.subset_biUnion_of_mem padInc he
    inc_eq_empty_of_notMem := fun _ he ↦ ite_eq_right he }

/-- Block padding preserves the edge-index set `H.edges`. -/
@[simp]
theorem padToUniform_edges (H : _root_.MultiHypergraph V E) (r k : ℕ) :
    (padToUniform H r k).edges = H.edges := by rfl

/-- An original vertex `Sum.inl v` lies in `(padToUniform H r k).inc e` iff `v ∈ H.inc e`. -/
theorem mem_inl_padToUniform_inc_iff {H : _root_.MultiHypergraph V E} {r k : ℕ} {e : E} {v : V} :
    Sum.inl v ∈ (padToUniform H r k).inc e ↔ v ∈ H.inc e := by
  dsimp only [padToUniform]
  by_cases he : e ∈ H.edges
  · rw [ite_eq_left he, Finset.mem_disjUnion]; simp
  · rw [ite_eq_right he, H.inc_eq_empty_of_notMem he]; simp

/-- When all hyperedges of `H` have cardinality at most `r`, `padToUniform H r k` is `r`-uniform. -/
theorem isUniform_padToUniform {H : _root_.MultiHypergraph V E} {r k : ℕ}
    (hrank : ∀ e ∈ H.edges, #(H.inc e) ≤ r) :
    (padToUniform H r k).IsUniform r := by
  intro e he
  rw [padToUniform_edges] at he
  dsimp only [padToUniform]
  rw [ite_eq_left he, Finset.card_disjUnion, Finset.card_map, Finset.card_map,
    card_fin_filter_lt (Nat.sub_le r _)]
  have hle := hrank e he
  omega

/-- The non-isolated vertex set of `padToUniform H r k` has cardinality at most `r * #H.edges`. -/
theorem card_verts_padToUniform_le {H : _root_.MultiHypergraph V E} {r k : ℕ}
    (hrank : ∀ e ∈ H.edges, #(H.inc e) ≤ r) :
    #(padToUniform H r k).verts ≤ r * #H.edges := by
  classical
  have hunif := isUniform_padToUniform (k := k) hrank
  change #(@Finset.biUnion E (V ⊕ (ℕ × Fin r)) (Classical.decEq _) H.edges
    (padToUniform H r k).inc) ≤ r * #H.edges
  rw [Subsingleton.elim (Classical.decEq _) inferInstance]
  calc #(H.edges.biUnion (padToUniform H r k).inc)
      ≤ ∑ e ∈ H.edges, #((padToUniform H r k).inc e) := Finset.card_biUnion_le
    _ = ∑ _e ∈ H.edges, r := Finset.sum_congr rfl fun e he ↦ hunif e he
    _ = r * #H.edges := by simp [mul_comm]

/-- Block padding into blocks of size `k ≥ 1` preserves the vertex-degree bound `≤ k`. -/
theorem degree_padToUniform_le {H : _root_.MultiHypergraph V E} {r k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v : V, H.degree v ≤ k) (w : V ⊕ ℕ × Fin r) :
    (padToUniform H r k).degree w ≤ k := by
  classical
  rcases w with v | ⟨b, j⟩
  · have heq : (padToUniform H r k).incEdges (Sum.inl v) = H.incEdges v := by
      ext e
      rw [_root_.MultiHypergraph.mem_incEdges_iff, _root_.MultiHypergraph.mem_incEdges_iff,
        padToUniform_edges, mem_inl_padToUniform_inc_iff]
    rw [_root_.MultiHypergraph.degree_def, heq, ← _root_.MultiHypergraph.degree_def]
    exact hdeg v
  · rw [_root_.MultiHypergraph.degree_def]
    let eIdx : H.edges ≃ Fin #H.edges := H.edges.equivFin
    let φ : E → ℕ := fun e ↦ if he : e ∈ H.edges then (eIdx ⟨e, he⟩).1 % k else 0
    have hmaps : Set.MapsTo φ ↑((padToUniform H r k).incEdges (Sum.inr (b,
      j))) ↑(Finset.range k) := by
      intro e he
      rw [Finset.mem_coe, _root_.MultiHypergraph.mem_incEdges_iff, padToUniform_edges] at he
      rw [Finset.mem_coe, Finset.mem_range]
      dsimp only [φ]
      rw [dite_eq_left he.1]
      exact Nat.mod_lt _ hk
    have hinj : Set.InjOn φ ↑((padToUniform H r k).incEdges (Sum.inr (b, j))) := by
      intro e₁ he₁ e₂ he₂ hφ
      rw [Finset.mem_coe, _root_.MultiHypergraph.mem_incEdges_iff, padToUniform_edges] at he₁ he₂
      have hdiv (e : E) (he : e ∈ H.edges)
          (hinc : Sum.inr (b, j) ∈ (padToUniform H r k).inc e) :
          (eIdx ⟨e, he⟩).1 / k = b := by
        dsimp only [padToUniform] at hinc
        rw [ite_eq_left he, Finset.mem_disjUnion] at hinc
        rcases hinc with h1 | h2
        · rcases Finset.mem_map.mp h1 with ⟨_, _, h⟩; cases h
        · rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩
          have hval := (Prod.mk.inj (Sum.inr.inj h)).1
          rwa [dite_eq_left he] at hval
      have hd₁ := hdiv e₁ he₁.1 he₁.2
      have hd₂ := hdiv e₂ he₂.1 he₂.2
      dsimp only [φ] at hφ
      rw [dite_eq_left he₁.1, dite_eq_left he₂.1] at hφ
      have hidx_eq : (eIdx ⟨e₁, he₁.1⟩).1 = (eIdx ⟨e₂, he₂.1⟩).1 := by
        have h1 := Nat.div_add_mod (eIdx ⟨e₁, he₁.1⟩).1 k
        have h2 := Nat.div_add_mod (eIdx ⟨e₂, he₂.1⟩).1 k
        rw [hd₁] at h1
        rw [hd₂] at h2
        omega
      have hsub_eq : (⟨e₁, he₁.1⟩ : H.edges) = ⟨e₂, he₂.1⟩ :=
        eIdx.injective (Fin.ext hidx_eq)
      exact Subtype.mk.inj hsub_eq
    calc #((padToUniform H r k).incEdges (Sum.inr (b, j)))
        ≤ #(Finset.range k) := Finset.card_le_card_of_injOn φ hmaps hinj
      _ = k := Finset.card_range k

/-- Every balanced edge separator `R` of `padToUniform H r k` is also a balanced edge separator of
`H`. -/
theorem isBalancedEdgeSeparator_of_padToUniform {H : _root_.MultiHypergraph V E} {r k : ℕ}
    {R : Finset E} (hsep : IsBalancedEdgeSeparator (padToUniform H r k) R) :
    IsBalancedEdgeSeparator H R := by
  set Hp := padToUniform H r k
  refine ⟨hsep.1, fun C hC ↦ ?_⟩
  by_cases hemp : incidentEdgesOn (H.deleteEdges R) C = ∅
  · simp [hemp]
  · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    rcases mem_incidentEdgesOn_iff.mp he₀ with ⟨he₀R, u₀, hu₀inc, hu₀C⟩
    rw [_root_.MultiHypergraph.deleteEdges_inc_of_mem_edges he₀R] at hu₀inc
    have he₀HpR : e₀ ∈ (Hp.deleteEdges R).edges := by
      rw [_root_.MultiHypergraph.mem_deleteEdges_edges_iff] at he₀R ⊢
      exact he₀R
    have hu₀HpV : Sum.inl u₀ ∈ (Hp.deleteEdges R).verts := by
      rw [_root_.MultiHypergraph.deleteEdges_verts]
      exact Hp.mem_verts_of_mem_inc (mem_inl_padToUniform_inc_iff.mpr hu₀inc)
    let Cp : Finset (V ⊕ (ℕ × Fin r)) := (Hp.deleteEdges R).componentOf (Sum.inl u₀)
    have hCp : Cp ∈ (Hp.deleteEdges R).components :=
      _root_.MultiHypergraph.mem_components_iff.mpr ⟨Sum.inl u₀, hu₀HpV, rfl⟩
    have hadj_lift {x y : V} (hadj : (H.deleteEdges R).Adj x y) :
        (Hp.deleteEdges R).VertReachable (Sum.inl x) (Sum.inl y) := by
      rcases ((H.deleteEdges R).adj_def x y).mp hadj with ⟨e, heR, hx, hy⟩
      rw [_root_.MultiHypergraph.deleteEdges_inc_of_mem_edges heR] at hx hy
      have heHpR : e ∈ (Hp.deleteEdges R).edges := by
        rw [_root_.MultiHypergraph.mem_deleteEdges_edges_iff] at heR ⊢
        exact heR
      refine _root_.MultiHypergraph.VertReachable.of_mem_inc heHpR ?_ ?_
      · rw [_root_.MultiHypergraph.deleteEdges_inc_of_mem_edges heHpR]
        exact mem_inl_padToUniform_inc_iff.mpr hx
      · rw [_root_.MultiHypergraph.deleteEdges_inc_of_mem_edges heHpR]
        exact mem_inl_padToUniform_inc_iff.mpr hy
    have hC_eq : C = (H.deleteEdges R).componentOf u₀ :=
      ((H.deleteEdges R).componentOf_eq_of_mem_components hC hu₀C).symm
    have hlift_mem {v : V} (hvC : v ∈ C) : Sum.inl v ∈ Cp := by
      rw [hC_eq, _root_.MultiHypergraph.mem_componentOf_iff] at hvC
      rcases ((H.deleteEdges R).vertReachable_def u₀ v).mp hvC with ⟨_, _, hrt⟩
      rw [_root_.MultiHypergraph.mem_componentOf_iff]
      have hgen : ∀ a b : V, Relation.ReflTransGen (H.deleteEdges R).Adj a b →
          Sum.inl a ∈ (Hp.deleteEdges R).verts →
          (Hp.deleteEdges R).VertReachable (Sum.inl a) (Sum.inl b) := by
        intro a b hab
        induction hab with
        | refl => exact fun ha ↦ _root_.MultiHypergraph.VertReachable.refl ha
        | @tail w z _ hwz ih =>
          intro ha
          exact (ih ha).trans (hadj_lift hwz)
      exact hgen u₀ v hrt hu₀HpV
    have hinc_sub :
        incidentEdgesOn (H.deleteEdges R) C ⊆ incidentEdgesOn (Hp.deleteEdges R) Cp := by
      intro e he
      rcases mem_incidentEdgesOn_iff.mp he with ⟨heR, v, hv, hvC⟩
      rw [_root_.MultiHypergraph.deleteEdges_inc_of_mem_edges heR] at hv
      have heHpR : e ∈ (Hp.deleteEdges R).edges := by
        rw [_root_.MultiHypergraph.mem_deleteEdges_edges_iff] at heR ⊢
        exact heR
      refine mem_incidentEdgesOn_iff.mpr ⟨heHpR, Sum.inl v, ?_, hlift_mem hvC⟩
      rw [_root_.MultiHypergraph.deleteEdges_inc_of_mem_edges heHpR]
      exact mem_inl_padToUniform_inc_iff.mpr hv
    exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hinc_sub)).trans (hsep.2 Cp hCp)

/-- **Quantitative Hypergraph Balanced Edge-Separator Theorem** (Koucký–Rödl–Talebanfard 2021):
for every `r ≥ 2`, `k : ℕ`, and finite multi-hypergraph `H : MultiHypergraph V E` with hyperedge
rank at most `r` (`∀ e ∈ H.edges, #(H.inc e) ≤ r`) and vertex degree at most `k`, there exists a
balanced edge separator `R ⊆ H.edges` of size
`(#R : ℝ) ≤ (1 / 2 - edgeSeparatorSavings r) * #H.edges +
  edgeSeparatorErrorConst r * k * √(#H.edges)`. -/
theorem exists_isBalancedEdgeSeparator_card_le {H : _root_.MultiHypergraph V E} {r k : ℕ}
    (hr : 2 ≤ r) (hrank : ∀ e ∈ H.edges, #(H.inc e) ≤ r) (hdeg : ∀ v : V, H.degree v ≤ k) :
    ∃ R : Finset E, IsBalancedEdgeSeparator H R ∧
      (#R : ℝ) ≤ (1 / 2 - edgeSeparatorSavings (r : ℝ)) * (#H.edges : ℝ) +
        edgeSeparatorErrorConst r * (k : ℝ) * Real.sqrt (#H.edges : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- When `k = 0`, every hyperedge is empty, so `R = ∅` is a balanced edge separator of size `0`.
    refine ⟨∅, ⟨Finset.empty_subset _, fun C _ ↦ ?_⟩, ?_⟩
    · have hemp : incidentEdgesOn (H.deleteEdges ∅) C = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        rcases mem_incidentEdgesOn_iff.mp he with ⟨he', v, hv, _⟩
        rw [_root_.MultiHypergraph.deleteEdges_empty] at hv he'
        have hdeg_v : H.degree v ≤ 0 := hdeg v
        have hpos_v : 0 < H.degree v := by
          rw [H.degree_def]
          exact Finset.card_pos.mpr ⟨e, H.mem_incEdges_iff.mpr ⟨he', hv⟩⟩
        omega
      rw [hemp]; simp
    · simp only [Finset.card_empty, CharP.cast_eq_zero, mul_zero, zero_mul, add_zero]
      have hε : edgeSeparatorSavings (r : ℝ) < 1 / 4 := edgeSeparatorSavings_lt_quarter hr
      nlinarith [(Nat.cast_nonneg #H.edges : (0 : ℝ) ≤ #H.edges)]
  · obtain ⟨R, hsep, hcard⟩ := exists_isBalancedEdgeSeparator_card_le_of_isUniform
      (H := padToUniform H r k) hr (isUniform_padToUniform hrank)
      (degree_padToUniform_le hk hdeg) (card_verts_padToUniform_le hrank)
    exact ⟨R, isBalancedEdgeSeparator_of_padToUniform hsep, by simpa using hcard⟩

end GeneralRank

end MultiHypergraph

/-! ### Specializations to `Hypergraph V`, `TauCeti.UniformHypergraph r V`, and `SimpleGraph V` -/

namespace Hypergraph

section SetHypergraph

variable {V : Type*}

/-- A subset `R ⊆ E(H)` is a *balanced edge separator* of a set-based `H : Hypergraph V` if every
connected component `C` of `H.spanningSub (E(H) \ R)` meets at most `H.size / 2` hyperedges of
`E(H) \ R`. -/
@[expose]
def IsBalancedEdgeSeparator (H : _root_.Hypergraph V) (R : Set (Set V)) : Prop :=
  R ⊆ E(H) ∧
    ∀ C ∈ (H.spanningSub (E(H) \ R)).components,
      2 * {e ∈ E(H) \ R | (e ∩ C).Nonempty}.ncard ≤ H.size

/-- Convert a finite-vertex `H : Hypergraph V` into an edge-indexed `MultiHypergraph V (Set V)`. -/
noncomputable def toMultiHypergraph (H : _root_.Hypergraph V) (hV : V(H).Finite) :
    _root_.MultiHypergraph V (Set V) where
  verts := hV.toFinset
  edges := (H.finite_edgeSet_of_finite_vertexSet hV).toFinset
  inc e := @dite _ (e ∈ E(H)) (Classical.dec _)
    (fun he ↦ (H.finite_of_mem_edgeSet hV he).toFinset) (fun _ ↦ ∅)
  inc_subset_verts e he := by
    rw [Set.Finite.mem_toFinset] at he
    rw [dite_eq_left he]
    intro v hv
    rw [Set.Finite.mem_toFinset] at hv ⊢
    exact H.mem_vertexSet_of_mem_edgeSet he hv
  inc_eq_empty_of_notMem e he := by
    rw [Set.Finite.mem_toFinset] at he
    exact dite_eq_right he

/-- Quantitative balanced edge-separator theorem for set-based finite `Hypergraph V`. -/
theorem exists_isBalancedEdgeSeparator_ncard_le {H : _root_.Hypergraph V} (hV : V(H).Finite)
    {r k : ℕ} (hr : 2 ≤ r) (hrank : ∀ e ∈ E(H), e.ncard ≤ r) (hdeg : H.maxDegree ≤ k) :
    ∃ R : Set (Set V), IsBalancedEdgeSeparator H R ∧
      (R.ncard : ℝ) ≤ (1 / 2 - edgeSeparatorSavings (r : ℝ)) * (H.size : ℝ) +
        edgeSeparatorErrorConst r * (k : ℝ) * Real.sqrt (H.size : ℝ) := by
  classical
  let Hm := toMultiHypergraph H hV
  have hE_fin : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have hHm_edges : #Hm.edges = H.size := by
    change #hE_fin.toFinset = E(H).ncard
    exact (Set.ncard_eq_toFinset_card E(H) hE_fin).symm
  have hHm_inc (e : Set V) (he : e ∈ E(H)) : Hm.inc e =
    (H.finite_of_mem_edgeSet hV he).toFinset := by
    change @dite _ (e ∈ E(H)) _ _ _ = _
    exact dite_eq_left he
  have hHm_rank : ∀ e ∈ Hm.edges, #(Hm.inc e) ≤ r := fun e he ↦ by
    have heE : e ∈ E(H) := hE_fin.mem_toFinset.mp he
    rw [hHm_inc e heE, ← Set.ncard_eq_toFinset_card e (H.finite_of_mem_edgeSet hV heE)]
    exact hrank e heE
  have hHm_deg : ∀ v : V, Hm.degree v ≤ k := by
    intro v
    by_cases hv : v ∈ V(H)
    · have hinc_eq : (Hm.incEdges v : Set (Set V)) = H.incEdges v := by
        ext e
        simp only [Finset.mem_coe, _root_.MultiHypergraph.mem_incEdges_iff,
          _root_.Hypergraph.mem_incEdges_iff, Hm, toMultiHypergraph, Set.Finite.mem_toFinset]
        refine and_congr_right fun he ↦ ?_
        rw [dite_eq_left he, Set.Finite.mem_toFinset]
      have hdeg_eq : Hm.degree v = H.degree v := by
        rw [_root_.Hypergraph.degree_def, ← hinc_eq, Set.ncard_coe_finset, Hm.degree_def]
      rw [hdeg_eq]
      exact (H.degree_le_maxDegree hV hv).trans hdeg
    · refine Nat.le_trans (le_of_eq ?_) (Nat.zero_le k)
      exact Hm.degree_eq_zero_of_notMem fun hmem ↦ hv (hV.mem_toFinset.mp hmem)
  obtain ⟨Rf, hsep, hcard⟩ := MultiHypergraph.exists_isBalancedEdgeSeparator_card_le hr
    hHm_rank hHm_deg
  refine ⟨(Rf : Set (Set V)), ⟨?_, ?_⟩, ?_⟩
  · intro e he
    have he_edges : e ∈ Hm.edges := hsep.1 he
    exact hE_fin.mem_toFinset.mp he_edges
  · intro C hC
    rcases _root_.Hypergraph.mem_components_iff.mp hC with ⟨u, hu, rfl⟩
    rw [H.spanningSub_vertexSet] at hu
    have hadj_iff (x y : V) :
        (H.spanningSub (E(H) \ ↑Rf)).Adj x y ↔ (Hm.deleteEdges Rf).Adj x y := by
      rw [((Hm.deleteEdges Rf).adj_def x y)]
      constructor
      · rintro ⟨e, he, hx, hy⟩
        rw [H.spanningSub_edgeSet] at he
        have heS : e ∈ E(H) \ (Rf : Set (Set V)) := he.1
        have heR : e ∈ (Hm.deleteEdges Rf).edges := by
          rw [_root_.MultiHypergraph.mem_deleteEdges_edges_iff]
          exact ⟨hE_fin.mem_toFinset.mpr heS.1, heS.2⟩
        refine ⟨e, heR, ?_, ?_⟩
        · rw [_root_.MultiHypergraph.deleteEdges_inc_of_mem_edges heR, hHm_inc e heS.1,
            Set.Finite.mem_toFinset]
          exact hx
        · rw [_root_.MultiHypergraph.deleteEdges_inc_of_mem_edges heR, hHm_inc e heS.1,
            Set.Finite.mem_toFinset]
          exact hy
      · rintro ⟨e, heR, hx, hy⟩
        rw [_root_.MultiHypergraph.deleteEdges_inc_of_mem_edges heR] at hx hy
        rcases _root_.MultiHypergraph.mem_deleteEdges_edges_iff.mp heR with ⟨heM, henot⟩
        have heE : e ∈ E(H) := hE_fin.mem_toFinset.mp heM
        rw [hHm_inc e heE, Set.Finite.mem_toFinset] at hx hy
        refine ⟨e, ?_, hx, hy⟩
        rw [H.spanningSub_edgeSet]
        exact ⟨⟨heE, henot⟩, heE⟩
    have hcomp_coe :
        (((Hm.deleteEdges Rf).componentOf u : Finset V) : Set V) =
          (H.spanningSub (E(H) \ ↑Rf)).componentOf u := by
      ext v
      simp only [Finset.mem_coe, _root_.MultiHypergraph.mem_componentOf_iff,
        _root_.Hypergraph.mem_componentOf_iff, _root_.MultiHypergraph.vertReachable_def,
        _root_.Hypergraph.vertReachable_def, _root_.MultiHypergraph.deleteEdges_verts,
        H.spanningSub_vertexSet]
      have hmV (w : V) : w ∈ Hm.verts ↔ w ∈ V(H) := hV.mem_toFinset
      rw [hmV u, hmV v]
      refine and_congr_right fun _ ↦ and_congr_right fun hv_tmp ↦ ?_
      clear hv_tmp
      constructor
      · intro hr; induction hr with
        | refl => exact .refl
        | tail _ hbc ih => exact ih.tail ((hadj_iff _ _).mpr hbc)
      · intro hr; induction hr with
        | refl => exact .refl
        | tail _ hbc ih => exact ih.tail ((hadj_iff _ _).mp hbc)
    let Cm : Finset V := (Hm.deleteEdges Rf).componentOf u
    have hCm : Cm ∈ (Hm.deleteEdges Rf).components :=
      _root_.MultiHypergraph.mem_components_iff.mpr
        ⟨u, by rw [_root_.MultiHypergraph.deleteEdges_verts]; exact hV.mem_toFinset.mpr hu, rfl⟩
    have hinc_eq :
        ((MultiHypergraph.incidentEdgesOn (Hm.deleteEdges Rf) Cm : Finset (Set V)) : Set (Set V)) =
          {e ∈ E(H) \ ↑Rf | (e ∩ (H.spanningSub (E(H) \ ↑Rf)).componentOf u).Nonempty} := by
      ext e
      simp only [Finset.mem_coe, MultiHypergraph.mem_incidentEdgesOn_iff,
        _root_.MultiHypergraph.mem_deleteEdges_edges_iff, Set.mem_ofPred_eq, Set.mem_sdiff,
          ← hcomp_coe]
      constructor
      · rintro ⟨⟨heM, henot⟩, v, hv, hvC⟩
        have heE : e ∈ E(H) := hE_fin.mem_toFinset.mp heM
        have heR : e ∈ (Hm.deleteEdges Rf).edges :=
          _root_.MultiHypergraph.mem_deleteEdges_edges_iff.mpr ⟨heM, henot⟩
        rw [_root_.MultiHypergraph.deleteEdges_inc_of_mem_edges heR, hHm_inc e heE,
          Set.Finite.mem_toFinset] at hv
        exact ⟨⟨heE, henot⟩, v, hv, hvC⟩
      · rintro ⟨⟨heE, henot⟩, v, hv, hvC⟩
        have heM : e ∈ Hm.edges := hE_fin.mem_toFinset.mpr heE
        have heR : e ∈ (Hm.deleteEdges Rf).edges :=
          _root_.MultiHypergraph.mem_deleteEdges_edges_iff.mpr ⟨heM, henot⟩
        refine ⟨⟨heM, henot⟩, v, ?_, hvC⟩
        rw [_root_.MultiHypergraph.deleteEdges_inc_of_mem_edges heR, hHm_inc e heE,
          Set.Finite.mem_toFinset]
        exact hv
    rw [← hinc_eq, Set.ncard_coe_finset, ← hHm_edges]
    exact hsep.2 Cm hCm
  · rw [Set.ncard_coe_finset, ← hHm_edges]
    exact hcard

end SetHypergraph

end Hypergraph

namespace UniformHypergraph

/-- Spanning multi-hypergraph view of `H : TauCeti.UniformHypergraph r V` on a finite vertex type
`[Fintype V]`, retaining the full vertex set `Finset.univ` and hyperedge set `H.edges`. -/
noncomputable def spanningMultiHypergraph {r : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph r V) : _root_.MultiHypergraph V (Finset V) where
  verts := Finset.univ
  edges := H.edges
  inc e := @ite _ (e ∈ H.edges) (Classical.dec _) e ∅
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem e he := by
    classical
    rw [Subsingleton.elim (Classical.dec _) inferInstance, ite_eq_right he]

/-- The vertex set of `spanningMultiHypergraph H` is `Finset.univ`. -/
@[simp]
theorem spanningMultiHypergraph_verts {r : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph r V) : (spanningMultiHypergraph H).verts = Finset.univ := by rfl

/-- The hyperedge set of `spanningMultiHypergraph H` is `H.edges`. -/
@[simp]
theorem spanningMultiHypergraph_edges {r : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph r V) : (spanningMultiHypergraph H).edges = H.edges := by rfl

/-- Incidence of `e ∈ H.edges` in `spanningMultiHypergraph H` equals `e`. -/
theorem spanningMultiHypergraph_inc_of_mem {r : ℕ} {V : Type*} [Fintype V]
    {H : TauCeti.UniformHypergraph r V} {e : Finset V} (he : e ∈ H.edges) :
    (spanningMultiHypergraph H).inc e = e := by
  classical
  change @ite _ (e ∈ H.edges) (Classical.dec _) e ∅ = e
  rw [Subsingleton.elim (Classical.dec _) inferInstance, ite_eq_left he]

/-- `spanningMultiHypergraph H` is `r`-uniform. -/
theorem isUniform_spanningMultiHypergraph {r : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph r V) : (spanningMultiHypergraph H).IsUniform r := fun e he ↦ by
  rw [spanningMultiHypergraph_inc_of_mem he]; exact H.edge_card e he

/-- Vertex degree in `spanningMultiHypergraph H` agrees with `H.degree`. -/
theorem degree_spanningMultiHypergraph {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (v : V) :
    (spanningMultiHypergraph H).degree v = H.degree v := by
  rw [_root_.MultiHypergraph.degree_def, TauCeti.UniformHypergraph.degree_def]
  congr 1; ext e
  rw [_root_.MultiHypergraph.mem_incEdges_iff, TauCeti.UniformHypergraph.mem_incEdges_iff]
  exact ⟨fun ⟨he, hv⟩ ↦ ⟨he, by rwa [spanningMultiHypergraph_inc_of_mem he] at hv⟩,
    fun ⟨he, hv⟩ ↦ ⟨he, by rwa [spanningMultiHypergraph_inc_of_mem he]⟩⟩

/-- Quantitative balanced edge-separator theorem for `TauCeti.UniformHypergraph r V`. -/
theorem exists_isBalancedEdgeSeparator_card_le {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hr : 2 ≤ r) (H : TauCeti.UniformHypergraph r V) (hdeg : ∀ v : V, H.degree v ≤ k) :
    ∃ R : Finset (Finset V),
      MultiHypergraph.IsBalancedEdgeSeparator (spanningMultiHypergraph H) R ∧
        (#R : ℝ) ≤ (1 / 2 - edgeSeparatorSavings (r : ℝ)) * (#H.edges : ℝ) +
          edgeSeparatorErrorConst r * (k : ℝ) * Real.sqrt (#H.edges : ℝ) := by
  have hrank : ∀ e ∈ (spanningMultiHypergraph H).edges, #((spanningMultiHypergraph H).inc e) ≤ r :=
    fun e he ↦ (isUniform_spanningMultiHypergraph H e he).le
  have hmax : ∀ v : V, (spanningMultiHypergraph H).degree v ≤ k := fun v ↦
    (degree_spanningMultiHypergraph H v).trans_le (hdeg v)
  simpa only [spanningMultiHypergraph_edges] using
    MultiHypergraph.exists_isBalancedEdgeSeparator_card_le hr hrank hmax

end UniformHypergraph

namespace SimpleGraph

/-- Quantitative balanced edge-separator theorem for finite `SimpleGraph V` (`r = 2`, savings
`ε₂ = (1 - 1 / √2) ^ 2`). -/
theorem exists_isBalancedEdgeSeparator_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hdeg : ∀ v : V, G.degree v ≤ k) :
    ∃ R : Finset (Sym2 V),
      MultiHypergraph.IsBalancedEdgeSeparator G.toMultiHypergraph R ∧
        (#R : ℝ) ≤ (1 / 2 - edgeSeparatorSavings 2) * (#G.edgeFinset : ℝ) +
          edgeSeparatorErrorConst 2 * (k : ℝ) * Real.sqrt (#G.edgeFinset : ℝ) := by
  have hrank : ∀ e ∈ G.toMultiHypergraph.edges, #(G.toMultiHypergraph.inc e) ≤ 2 :=
    fun e he ↦ (G.isUniform_toMultiHypergraph e he).le
  have hmax : ∀ v : V, G.toMultiHypergraph.degree v ≤ k := by
    intro v
    refine (?_ : _ = G.degree v).trans_le (hdeg v)
    rw [_root_.MultiHypergraph.degree_def, ← G.card_incidenceFinset_eq_degree v]
    congr 1; ext e
    rw [_root_.MultiHypergraph.mem_incEdges_iff, _root_.SimpleGraph.toMultiHypergraph_edges,
      G.mem_incidenceFinset, G.mem_edgeFinset]
    exact ⟨fun ⟨he, hv⟩ ↦ ⟨he, by
        rwa [G.toMultiHypergraph_inc_of_mem (G.mem_edgeFinset.mpr he), Sym2.mem_toFinset] at hv⟩,
      fun ⟨he, hv⟩ ↦ ⟨he, by
        rwa [G.toMultiHypergraph_inc_of_mem (G.mem_edgeFinset.mpr he), Sym2.mem_toFinset]⟩⟩
  have hsav : edgeSeparatorSavings 2 = edgeSeparatorSavings ((2 : ℕ) : ℝ) := by
    rw [Nat.cast_two]
  rw [hsav]
  simpa only [_root_.SimpleGraph.toMultiHypergraph_edges] using
    MultiHypergraph.exists_isBalancedEdgeSeparator_card_le (r := 2) (by decide) hrank hmax

end SimpleGraph

/-! ### Non-vacuity check -/

-- Non-vacuity witness on the 2-edge path `P₃` on `Fin 3` (`0 ↦ {0, 1}`, `1 ↦ {1, 2}`): `{0}` is a
-- balanced edge separator of size `1`, whereas `∅` is not (`P₃` is connected with `2` edges).
example :
    let H : _root_.MultiHypergraph (Fin 3) (Fin 2) :=
      ⟨Finset.univ, Finset.univ, fun e ↦ if e = 0 then {0, 1} else {1, 2},
       fun _ _ _ _ ↦ Finset.mem_univ _, fun _ he ↦ False.elim (he (Finset.mem_univ _))⟩
    MultiHypergraph.IsBalancedEdgeSeparator H {0} ∧
      ¬ MultiHypergraph.IsBalancedEdgeSeparator H ∅ := by
  dsimp only
  set H : _root_.MultiHypergraph (Fin 3) (Fin 2) :=
    ⟨Finset.univ, Finset.univ, fun e ↦ if e = 0 then {0, 1} else {1, 2},
     fun _ _ _ _ ↦ Finset.mem_univ _, fun _ he ↦ False.elim (he (Finset.mem_univ _))⟩
  refine ⟨MultiHypergraph.isBalancedEdgeSeparator_of_card_ge_half (Finset.subset_univ _)
    (by decide), fun hsep ↦ ?_⟩
  have h1 : (1 : Fin 3) ∈ (H.deleteEdges ∅).verts := by simp [H]
  let C : Finset (Fin 3) := (H.deleteEdges ∅).componentOf 1
  have hC : C ∈ (H.deleteEdges ∅).components :=
    _root_.MultiHypergraph.mem_components_iff.mpr ⟨1, h1, rfl⟩
  have h1C : (1 : Fin 3) ∈ C := (H.deleteEdges ∅).mem_componentOf_self h1
  have hall : MultiHypergraph.incidentEdgesOn (H.deleteEdges ∅) C = Finset.univ := by
    ext e
    simp only [MultiHypergraph.mem_incidentEdgesOn_iff, _root_.MultiHypergraph.deleteEdges_empty,
      Finset.mem_univ, iff_true]
    refine ⟨Finset.mem_univ e, 1, ?_, h1C⟩
    fin_cases e <;> simp [H]
  have hbound := hsep.2 C hC
  rw [hall] at hbound; simp [H] at hbound

end PaperLib
