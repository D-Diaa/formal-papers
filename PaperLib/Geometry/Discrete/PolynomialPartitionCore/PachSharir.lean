module

public import PaperLib.Geometry.Discrete.PolynomialPartitionCore.HamSandwich
public import PaperLib.Geometry.RealAlgebraic.VarietyComponents
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Nullstellensatz

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection
import PaperLib.Geometry.RealAlgebraic.MilnorThom
import PaperLib.Geometry.RealAlgebraic.Dimension
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components

/-!
# Pach–Sharir Incidence Theorem for Irreducible Real Algebraic Plane Curves

Develops self-contained point–curve incidence counting and algebraic plane-curve predicates in
`PlanarIncidence.PolynomialPartitionCore`, proves Bézout `K_{d^2+1, 2}`-freeness and direct/dual
Kővári–Sós–Turán bounds, derives the real curve cell-crossing bound from the Barone–Basu
lower-dimensional component theorem, and proves the Pach–Sharir `O_{d, M}(|P|^{2/3} |𝒞|^{2/3} +
|P| + |𝒞|)` incidence theorem unconditionally under standard Lean axioms for irreducible real
algebraic plane curves.

## Main declarations

- **Carriers and basic incidence API**:
  `PaperLib.PlanarIncidence.PolynomialPartitionCore.curvePointIncidences`,
  `PaperLib.PlanarIncidence.PolynomialPartitionCore.HasBipartiteSubgraph`,
  `PaperLib.PlanarIncidence.PolynomialPartitionCore.IsIrredAlgebraicPlaneCurve`,
  `PaperLib.PlanarIncidence.PolynomialPartitionCore.IsAlgebraicPlaneCurve`, and their `_def`,
  `_iff`, monotonicity, subadditivity, and base-case lemmas.
- **Bézout and Kővári–Sós–Turán bounds**:
  `PaperLib.PlanarIncidence.PolynomialPartitionCore.curvePointIncidences_le_kovari_sos_turan`,
  `PaperLib.PlanarIncidence.PolynomialPartitionCore.not_hasBipartiteSubgraph_of_irred_curves`,
  `PaperLib.PlanarIncidence.PolynomialPartitionCore.curvePointIncidences_dual_kovari_sos_turan`.
- **Real curve cell-crossing bound**:
  `ncard_connectedComponents_planeCurve_inter_ne_zero_le` (in
  `PaperLib.PlanarIncidence.PolynomialPartitionCore`).
- **Pach–Sharir theorem (standard Lean axioms)**:
  `PaperLib.PlanarIncidence.PolynomialPartitionCore.pach_sharir_real_irr_curve_incidences_core`.
-/

public section

namespace PaperLib.PlanarIncidence.PolynomialPartitionCore

/-! ### 1. Incidence Counting and Algebraic Plane-Curve Carriers -/

section IncidenceCarriers

/-- Number of point–curve incidences `|{(p, C) ∈ P ×ˢ 𝒞 | p ∈ C}|`. -/
noncomputable def curvePointIncidences {α : Type*} (P : Finset α) (𝒞 : Finset (Set α)) : ℕ :=
  let _ := Classical.decPred fun pc : α × Set α ↦ pc.1 ∈ pc.2
  ((P ×ˢ 𝒞).filter fun pc ↦ pc.1 ∈ pc.2).card

/-- Definitional expansion of `curvePointIncidences` under any `DecidablePred` instance. -/
theorem curvePointIncidences_def {α : Type*} (P : Finset α) (𝒞 : Finset (Set α))
    [DecidablePred fun pc : α × Set α ↦ pc.1 ∈ pc.2] :
    curvePointIncidences P 𝒞 = ((P ×ˢ 𝒞).filter fun pc ↦ pc.1 ∈ pc.2).card := by
  unfold curvePointIncidences; congr 1; ext pc; simp

@[simp, grind =]
theorem curvePointIncidences_empty_left {α : Type*} (𝒞 : Finset (Set α)) :
    curvePointIncidences (∅ : Finset α) 𝒞 = 0 := by
  classical simp [curvePointIncidences_def]

@[simp, grind =]
theorem curvePointIncidences_empty_right {α : Type*} (P : Finset α) :
    curvePointIncidences P (∅ : Finset (Set α)) = 0 := by
  classical simp [curvePointIncidences_def]

/-- Fiber-sum expansion of `curvePointIncidences` over points `p ∈ P`. -/
theorem curvePointIncidences_eq_sum_points {α : Type*} (P : Finset α) (𝒞 : Finset (Set α))
    [∀ p : α, DecidablePred fun C : Set α ↦ p ∈ C] :
    curvePointIncidences P 𝒞 = ∑ p ∈ P, (𝒞.filter fun C ↦ p ∈ C).card := by
  classical
  rw [curvePointIncidences_def, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Finset.card_filter]

/-- Fiber-sum expansion of `curvePointIncidences` over curves `C ∈ 𝒞`. -/
theorem curvePointIncidences_eq_sum_curves {α : Type*} (P : Finset α) (𝒞 : Finset (Set α))
    [∀ C : Set α, DecidablePred fun p : α ↦ p ∈ C] :
    curvePointIncidences P 𝒞 = ∑ C ∈ 𝒞, (P.filter fun p ↦ p ∈ C).card := by
  classical
  rw [curvePointIncidences_def, Finset.card_filter, Finset.sum_product_right]
  exact Finset.sum_congr rfl fun C _ ↦ by rw [Finset.card_filter]

@[simp, grind =]
theorem curvePointIncidences_singleton_left {α : Type*} (p : α) (𝒞 : Finset (Set α))
    [DecidablePred fun C : Set α ↦ p ∈ C] :
    curvePointIncidences {p} 𝒞 = (𝒞.filter fun C ↦ p ∈ C).card := by
  classical rw [curvePointIncidences_eq_sum_points, Finset.sum_singleton]; congr 1; ext C; simp

@[simp, grind =]
theorem curvePointIncidences_singleton_right {α : Type*} (P : Finset α) (C : Set α)
    [DecidablePred fun p : α ↦ p ∈ C] :
    curvePointIncidences P {C} = (P.filter fun p ↦ p ∈ C).card := by
  classical rw [curvePointIncidences_eq_sum_curves, Finset.sum_singleton]; congr 1; ext p; simp

/-- Monotonicity of `curvePointIncidences` in both arguments. -/
theorem curvePointIncidences_mono {α : Type*} {P₁ P₂ : Finset α} {𝒞₁ 𝒞₂ : Finset (Set α)}
    (hP : P₁ ⊆ P₂) (h𝒞 : 𝒞₁ ⊆ 𝒞₂) :
    curvePointIncidences P₁ 𝒞₁ ≤ curvePointIncidences P₂ 𝒞₂ := by
  classical
  rw [curvePointIncidences_def, curvePointIncidences_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hP h𝒞))

/-- Subadditivity of `curvePointIncidences` under point-set unions. -/
theorem curvePointIncidences_union_left_le {α : Type*} [DecidableEq α] (P₁ P₂ : Finset α)
    (𝒞 : Finset (Set α)) :
    curvePointIncidences (P₁ ∪ P₂) 𝒞 ≤ curvePointIncidences P₁ 𝒞 + curvePointIncidences P₂ 𝒞 := by
  classical
  rw [curvePointIncidences_eq_sum_curves, curvePointIncidences_eq_sum_curves,
    curvePointIncidences_eq_sum_curves, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun C _ ↦ by rw [Finset.filter_union]; exact Finset.card_union_le _ _

/-- Subadditivity of `curvePointIncidences` under curve-family unions. -/
theorem curvePointIncidences_union_right_le {α : Type*} [DecidableEq (Set α)] (P : Finset α)
    (𝒞₁ 𝒞₂ : Finset (Set α)) :
    curvePointIncidences P (𝒞₁ ∪ 𝒞₂) ≤ curvePointIncidences P 𝒞₁ + curvePointIncidences P 𝒞₂ := by
  classical
  rw [curvePointIncidences_eq_sum_points, curvePointIncidences_eq_sum_points,
    curvePointIncidences_eq_sum_points, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ ↦ by rw [Finset.filter_union]; exact Finset.card_union_le _ _

/-- Trivial product upper bound `I(P, 𝒞) ≤ |P| · |𝒞|`. -/
theorem curvePointIncidences_le_card_mul_card {α : Type*} (P : Finset α) (𝒞 : Finset (Set α)) :
    curvePointIncidences P 𝒞 ≤ P.card * 𝒞.card := by
  classical rw [curvePointIncidences_def, ← Finset.card_product]; exact Finset.card_filter_le _ _

/-- Existence of a complete bipartite incidence subgraph `K_{s, t}` in `P × 𝒞`. -/
@[expose]
def HasBipartiteSubgraph {α : Type*} (P : Finset α) (𝒞 : Finset (Set α)) (s t : ℕ) : Prop :=
  ∃ (A : Finset α) (B : Finset (Set α)),
    A ⊆ P ∧ B ⊆ 𝒞 ∧ A.card = s ∧ B.card = t ∧ ∀ p ∈ A, ∀ C ∈ B, p ∈ C

/-- Definitional expansion of `HasBipartiteSubgraph`. -/
theorem hasBipartiteSubgraph_def {α : Type*} (P : Finset α) (𝒞 : Finset (Set α)) (s t : ℕ) :
    HasBipartiteSubgraph P 𝒞 s t ↔
      ∃ (A : Finset α) (B : Finset (Set α)),
        A ⊆ P ∧ B ⊆ 𝒞 ∧ A.card = s ∧ B.card = t ∧ ∀ p ∈ A, ∀ C ∈ B, p ∈ C :=
  Iff.rfl

theorem hasBipartiteSubgraph_iff {α : Type*} {P : Finset α} {𝒞 : Finset (Set α)} {s t : ℕ} :
    HasBipartiteSubgraph P 𝒞 s t ↔
      ∃ (A : Finset α) (B : Finset (Set α)),
        A ⊆ P ∧ B ⊆ 𝒞 ∧ A.card = s ∧ B.card = t ∧ ∀ p ∈ A, ∀ C ∈ B, p ∈ C :=
  Iff.rfl

/-- Upward set monotonicity of `HasBipartiteSubgraph`. -/
theorem HasBipartiteSubgraph.mono {α : Type*} {P₁ P₂ : Finset α} {𝒞₁ 𝒞₂ : Finset (Set α)}
    {s t : ℕ} (h : HasBipartiteSubgraph P₁ 𝒞₁ s t) (hP : P₁ ⊆ P₂) (h𝒞 : 𝒞₁ ⊆ 𝒞₂) :
    HasBipartiteSubgraph P₂ 𝒞₂ s t := by
  rcases h with ⟨A, B, hAP, hB𝒞, hAs, hBt, hinc⟩
  exact ⟨A, B, hAP.trans hP, hB𝒞.trans h𝒞, hAs, hBt, hinc⟩

/-- Downward parameter monotonicity of `HasBipartiteSubgraph`. -/
theorem HasBipartiteSubgraph.mono_params {α : Type*} {P : Finset α} {𝒞 : Finset (Set α)}
    {s₁ s₂ t₁ t₂ : ℕ} (h : HasBipartiteSubgraph P 𝒞 s₂ t₂) (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂) :
    HasBipartiteSubgraph P 𝒞 s₁ t₁ := by
  rcases h with ⟨A, B, hAP, hB𝒞, hAs, hBt, hinc⟩
  obtain ⟨A', hA'A, hA's⟩ := Finset.exists_subset_card_eq (hAs ▸ hs)
  obtain ⟨B', hB'B, hB't⟩ := Finset.exists_subset_card_eq (hBt ▸ ht)
  exact ⟨A', B', hA'A.trans hAP, hB'B.trans hB𝒞, hA's, hB't,
    fun p hp C hC ↦ hinc p (hA'A hp) C (hB'B hC)⟩

/-- Predicate asserting that `C ⊆ K²` is the affine zero locus of an irreducible bivariate
polynomial of total degree at most `d`. -/
@[expose]
def IsIrredAlgebraicPlaneCurve (K : Type*) [Field K] (d : ℕ) (C : Set (Fin 2 → K)) : Prop :=
  ∃ g : MvPolynomial (Fin 2) K,
    Irreducible g ∧ g.totalDegree ≤ d ∧ C = MvPolynomial.zeroLocus K (Ideal.span {g})

/-- Definitional expansion of `IsIrredAlgebraicPlaneCurve`. -/
theorem isIrredAlgebraicPlaneCurve_def (K : Type*) [Field K] (d : ℕ) (C : Set (Fin 2 → K)) :
    IsIrredAlgebraicPlaneCurve K d C ↔
      ∃ g : MvPolynomial (Fin 2) K,
        Irreducible g ∧ g.totalDegree ≤ d ∧ C = MvPolynomial.zeroLocus K (Ideal.span {g}) :=
  Iff.rfl

theorem isIrredAlgebraicPlaneCurve_iff {K : Type*} [Field K] {d : ℕ} {C : Set (Fin 2 → K)} :
    IsIrredAlgebraicPlaneCurve K d C ↔
      ∃ g : MvPolynomial (Fin 2) K,
        Irreducible g ∧ g.totalDegree ≤ d ∧ C = MvPolynomial.zeroLocus K (Ideal.span {g}) :=
  Iff.rfl

/-- Degree monotonicity of `IsIrredAlgebraicPlaneCurve`. -/
theorem IsIrredAlgebraicPlaneCurve.mono_deg {K : Type*} [Field K] {d₁ d₂ : ℕ}
    {C : Set (Fin 2 → K)} (h : IsIrredAlgebraicPlaneCurve K d₁ C) (hd : d₁ ≤ d₂) :
    IsIrredAlgebraicPlaneCurve K d₂ C := by
  rcases h with ⟨g, hgirr, hgdeg, rfl⟩; exact ⟨g, hgirr, hgdeg.trans hd, rfl⟩

/-- Predicate asserting that `C ⊆ K²` is the affine zero locus of a non-constant bivariate
polynomial of total degree at most `d`. -/
@[expose]
def IsAlgebraicPlaneCurve (K : Type*) [Field K] (d : ℕ) (C : Set (Fin 2 → K)) : Prop :=
  ∃ g : MvPolynomial (Fin 2) K,
    g ∉ Set.range MvPolynomial.C ∧ g.totalDegree ≤ d ∧
      C = MvPolynomial.zeroLocus K (Ideal.span {g})

/-- Definitional expansion of `IsAlgebraicPlaneCurve`. -/
theorem isAlgebraicPlaneCurve_def (K : Type*) [Field K] (d : ℕ) (C : Set (Fin 2 → K)) :
    IsAlgebraicPlaneCurve K d C ↔
      ∃ g : MvPolynomial (Fin 2) K,
        g ∉ Set.range MvPolynomial.C ∧ g.totalDegree ≤ d ∧
          C = MvPolynomial.zeroLocus K (Ideal.span {g}) :=
  Iff.rfl

theorem isAlgebraicPlaneCurve_iff {K : Type*} [Field K] {d : ℕ} {C : Set (Fin 2 → K)} :
    IsAlgebraicPlaneCurve K d C ↔
      ∃ g : MvPolynomial (Fin 2) K,
        g ∉ Set.range MvPolynomial.C ∧ g.totalDegree ≤ d ∧
          C = MvPolynomial.zeroLocus K (Ideal.span {g}) :=
  Iff.rfl

/-- Degree monotonicity of `IsAlgebraicPlaneCurve`. -/
theorem IsAlgebraicPlaneCurve.mono_deg {K : Type*} [Field K] {d₁ d₂ : ℕ} {C : Set (Fin 2 → K)}
    (h : IsAlgebraicPlaneCurve K d₁ C) (hd : d₁ ≤ d₂) :
    IsAlgebraicPlaneCurve K d₂ C := by
  rcases h with ⟨g, hgnonconst, hgdeg, rfl⟩; exact ⟨g, hgnonconst, hgdeg.trans hd, rfl⟩

/-- Every irreducible plane curve of degree at most `d` is a non-constant plane curve of degree at
most `d`. -/
theorem IsIrredAlgebraicPlaneCurve.isAlgebraicPlaneCurve {K : Type*} [Field K] {d : ℕ}
    {C : Set (Fin 2 → K)} (h : IsIrredAlgebraicPlaneCurve K d C) :
    IsAlgebraicPlaneCurve K d C := by
  rcases h with ⟨g, hgirr, hgdeg, rfl⟩
  refine ⟨g, ?_, hgdeg, rfl⟩
  rintro ⟨c, rfl⟩
  rcases eq_or_ne c 0 with rfl | hc
  · exact hgirr.ne_zero (map_zero _)
  · exact hgirr.not_isUnit ((IsUnit.mk0 c hc).map MvPolynomial.C)

private lemma mem_zeroLocus_span_singleton {K : Type*} [Field K] (g : MvPolynomial (Fin 2) K)
    (x : Fin 2 → K) :
    x ∈ MvPolynomial.zeroLocus K (Ideal.span {g}) ↔ MvPolynomial.eval x g = 0 := by
  rw [MvPolynomial.zeroLocus_span]; simp [MvPolynomial.aeval_eq_eval]

/-- No subset of `K²` is a non-constant plane curve of degree `≤ 0`. -/
theorem not_isAlgebraicPlaneCurve_zero (K : Type*) [Field K] (C : Set (Fin 2 → K)) :
    ¬ IsAlgebraicPlaneCurve K 0 C := by
  rintro ⟨g, hgC, hdeg, -⟩
  exact hgC ⟨g.coeff 0,
    (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg)).symm⟩

/-- Base case `d = 0`: any family of plane curves of degree `≤ 0` has zero incidences. -/
theorem curvePointIncidences_eq_zero_of_deg_zero {K : Type*} [Field K] (P : Finset (Fin 2 → K))
    (𝒞 : Finset (Set (Fin 2 → K))) (h𝒞 : ∀ γ ∈ 𝒞, IsAlgebraicPlaneCurve K 0 γ) :
    curvePointIncidences P 𝒞 = 0 := by
  have h𝒞_empty : 𝒞 = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun γ hγ ↦ not_isAlgebraicPlaneCurve_zero K γ (h𝒞 γ hγ)
  rw [h𝒞_empty, curvePointIncidences_empty_right]

/-- Base case `M ≤ 1`: if `(P, 𝒞)` avoids `K_{2, M}` with `M ≤ 1`, then `I(P, 𝒞) ≤ |𝒞|`. -/
theorem curvePointIncidences_le_card_curves_of_le_one {α : Type*} (P : Finset α)
    (𝒞 : Finset (Set α)) {M : ℕ} (hM : M ≤ 1) (hfree : ¬ HasBipartiteSubgraph P 𝒞 2 M) :
    curvePointIncidences P 𝒞 ≤ 𝒞.card := by
  classical
  rcases (show M = 0 ∨ M = 1 by omega) with rfl | rfl
  · have hP_le : P.card ≤ 1 := by
      by_contra hlt
      obtain ⟨A, hAP, hA2⟩ := Finset.exists_subset_card_eq (show 2 ≤ P.card by omega)
      exact hfree ⟨A, ∅, hAP, Finset.empty_subset _, hA2, Finset.card_empty, by simp⟩
    exact (curvePointIncidences_le_card_mul_card P 𝒞).trans (by nlinarith)
  · rw [curvePointIncidences_eq_sum_curves]
    calc
      ∑ C ∈ 𝒞, (P.filter fun p ↦ p ∈ C).card ≤ ∑ _C ∈ 𝒞, 1 := by
        refine Finset.sum_le_sum fun C hC ↦ ?_
        by_contra hgt
        obtain ⟨A, hAF, hA2⟩ := Finset.exists_subset_card_eq
          (show 2 ≤ (P.filter fun p ↦ p ∈ C).card by omega)
        refine hfree ⟨A, {C}, hAF.trans (Finset.filter_subset _ _),
          Finset.singleton_subset_iff.mpr hC, hA2, Finset.card_singleton C, fun p hp C' hC' ↦ ?_⟩
        rw [Finset.mem_singleton.mp hC']; exact (Finset.mem_filter.mp (hAF hp)).2
      _ = 𝒞.card := by simp

end IncidenceCarriers

/-! ### 2. Bézout `K_{d^2+1, 2}`-Freeness and Direct/Dual Kővári–Sós–Turán Bounds -/

section KovariSosTuran

private lemma bipartite_incidences_kst_aux {α β : Type*} (U : Finset α) (V : Finset β)
    (R : α → β → Prop) [DecidablePred fun uv : α × β ↦ R uv.1 uv.2]
    {k : ℕ} (hpair : ∀ vw ∈ V.offDiag,
      let _ := Classical.decPred fun u : α ↦ R u vw.1 ∧ R u vw.2
      (U.filter fun u ↦ R u vw.1 ∧ R u vw.2).card ≤ k) :
    (((U ×ˢ V).filter fun uv ↦ R uv.1 uv.2).card : ℝ) ≤
      Real.sqrt (k : ℝ) * (V.card : ℝ) * (U.card : ℝ) ^ (1 / 2 : ℝ) + (U.card : ℝ) := by
  classical
  let deg : α → ℕ := fun u ↦ (V.filter fun v ↦ R u v).card
  set S : ℕ := ∑ u ∈ U, (deg u - 1)
  have hI_le : ((U ×ˢ V).filter fun uv ↦ R uv.1 uv.2).card ≤ S + U.card := by
    rw [Finset.card_filter, Finset.sum_product]
    dsimp only
    calc
      _ = ∑ u ∈ U, deg u :=
        Finset.sum_congr rfl fun u _ ↦ by
          dsimp only [deg]
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          split_ifs <;> rfl
      _ ≤ ∑ u ∈ U, ((deg u - 1) + 1) := Finset.sum_le_sum fun u _ ↦ by omega
      _ = S + U.card := by rw [Finset.sum_add_distrib]; simp [S]
  have hcs : S ^ 2 ≤ U.card * ∑ u ∈ U, deg u * (deg u - 1) := by
    calc
      S ^ 2 ≤ U.card * ∑ u ∈ U, (deg u - 1) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ U.card * ∑ u ∈ U, deg u * (deg u - 1) :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum fun u _ ↦ by
          rw [sq]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have hpair_eq : ∑ u ∈ U, deg u * (deg u - 1) =
      ∑ vw ∈ V.offDiag, (U.filter fun u ↦ R u vw.1 ∧ R u vw.2).card := by
    have hU (u : α) : deg u * (deg u - 1) =
        (V.offDiag.filter fun vw ↦ R u vw.1 ∧ R u vw.2).card := by
      have hcard : deg u * (deg u - 1) = ((V.filter fun v ↦ R u v).offDiag).card := by
        rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
      rw [hcard]; congr 1; ext ⟨v, w⟩; simp only [Finset.mem_offDiag, Finset.mem_filter]; tauto
    simp_rw [hU, Finset.card_filter]; rw [Finset.sum_comm]
  have hsum_le : ∑ u ∈ U, deg u * (deg u - 1) ≤ k * V.card ^ 2 := by
    rw [hpair_eq]
    calc
      ∑ vw ∈ V.offDiag, (U.filter fun u ↦ R u vw.1 ∧ R u vw.2).card
        ≤ ∑ _vw ∈ V.offDiag, k := Finset.sum_le_sum fun vw hvw ↦ by
          convert hpair vw hvw
      _ = V.offDiag.card * k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ V.card ^ 2 * k :=
        Nat.mul_le_mul_right _ (by rw [Finset.offDiag_card, sq]; exact Nat.sub_le _ _)
      _ = k * V.card ^ 2 := Nat.mul_comm _ _
  have hS_sq_real : (S : ℝ) ^ 2 ≤ (k : ℝ) * (V.card : ℝ) ^ 2 * (U.card : ℝ) := by
    exact_mod_cast (hcs.trans (Nat.mul_le_mul_left _ hsum_le)).trans_eq (by ring)
  have hS_real : (S : ℝ) ≤ Real.sqrt (k : ℝ) * (V.card : ℝ) * (U.card : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      (S : ℝ) = Real.sqrt ((S : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg S)).symm
      _ ≤ Real.sqrt ((k : ℝ) * (V.card : ℝ) ^ 2 * (U.card : ℝ)) := Real.sqrt_le_sqrt hS_sq_real
      _ = Real.sqrt ((k : ℝ) * (V.card : ℝ) ^ 2) * Real.sqrt (U.card : ℝ) :=
        Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg _)) _
      _ = Real.sqrt (k : ℝ) * Real.sqrt ((V.card : ℝ) ^ 2) * Real.sqrt (U.card : ℝ) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg k)]
      _ = Real.sqrt (k : ℝ) * (V.card : ℝ) * (U.card : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_sq (Nat.cast_nonneg V.card), ← Real.sqrt_eq_rpow (U.card : ℝ)]
  have hI_real : (((U ×ˢ V).filter fun uv ↦ R uv.1 uv.2).card : ℝ) ≤ (S : ℝ) + (U.card : ℝ) := by
    exact_mod_cast hI_le
  linarith

/-- **Kővári–Sós–Turán `K_{2, M}` incidence bound.** For any finite point set `P`, finite curve
family `𝒞`, and `M ≥ 1` with `¬ HasBipartiteSubgraph P 𝒞 2 M`,
`I(P, 𝒞) ≤ √(M - 1) · |P| · |𝒞|^{1/2} + |𝒞|`. -/
theorem curvePointIncidences_le_kovari_sos_turan {α : Type*} (P : Finset α)
    (𝒞 : Finset (Set α)) {M : ℕ} (hM : 1 ≤ M) (hfree : ¬ HasBipartiteSubgraph P 𝒞 2 M) :
    (curvePointIncidences P 𝒞 : ℝ) ≤
      Real.sqrt (M - 1 : ℝ) * (P.card : ℝ) * (𝒞.card : ℝ) ^ (1 / 2 : ℝ) + (𝒞.card : ℝ) := by
  classical
  have hpair : ∀ pq ∈ P.offDiag, (𝒞.filter fun C ↦ pq.1 ∈ C ∧ pq.2 ∈ C).card ≤ M - 1 := by
    intro ⟨p, q⟩ hpq
    rw [Finset.mem_offDiag] at hpq
    rcases hpq with ⟨hpP, hqP, hpq_ne⟩
    dsimp only; by_contra hgt
    have _ := hM
    obtain ⟨B, hBF, hBM⟩ := Finset.exists_subset_card_eq
      (show M ≤ (𝒞.filter fun C ↦ p ∈ C ∧ q ∈ C).card by omega)
    refine hfree ⟨{p, q}, B, ?_, hBF.trans (Finset.filter_subset _ _),
      Finset.card_pair hpq_ne, hBM, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hpP
      · rw [Finset.mem_singleton.mp hx']; exact hqP
    · intro x hx C hCB
      have hmem := (Finset.mem_filter.mp (hBF hCB)).2
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hmem.1
      · rw [Finset.mem_singleton.mp hx']; exact hmem.2
  have hkst := bipartite_incidences_kst_aux 𝒞 P (fun C p ↦ p ∈ C) fun pq hpq ↦ by
    convert hpair pq hpq
  have hswap : ((𝒞 ×ˢ P).filter fun cp ↦ cp.2 ∈ cp.1).card = curvePointIncidences P 𝒞 := by
    rw [curvePointIncidences_def, Finset.card_filter, Finset.card_filter, Finset.sum_product,
      Finset.sum_product_right]
  have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hM
  rwa [hswap, hcast] at hkst

/-- **Bézout `K_{d^2+1, 2}`-freeness for irreducible algebraic plane curves.** Over any field `K`,
two distinct irreducible plane curves of degree at most `d` intersect in at most `d ^ 2` points. -/
theorem not_hasBipartiteSubgraph_of_irred_curves {K : Type*} [Field K] (d : ℕ)
    (P : Finset (Fin 2 → K)) (𝒞 : Finset (Set (Fin 2 → K)))
    (h𝒞 : ∀ γ ∈ 𝒞, IsIrredAlgebraicPlaneCurve K d γ) :
    ¬ HasBipartiteSubgraph P 𝒞 (d ^ 2 + 1) 2 := by
  rintro ⟨A, B, -, hB𝒞, hAcard, hBcard, hinc⟩
  obtain ⟨γ₁, γ₂, hγ_ne, rfl⟩ := Finset.card_eq_two.mp hBcard
  obtain ⟨g₁, hg₁_irr, hg₁_deg, hγ₁_eq⟩ := h𝒞 γ₁ (hB𝒞 (by simp))
  obtain ⟨g₂, hg₂_irr, hg₂_deg, hγ₂_eq⟩ := h𝒞 γ₂ (hB𝒞 (by simp))
  have hrel : IsRelPrime g₁ g₂ := by
    intro w hw₁ hw₂; by_contra hwnu
    have hassoc₁ : Associated w g₁ := by
      rcases hw₁ with ⟨u₁, hu₁⟩
      exact hu₁ ▸ associated_mul_unit_right w u₁
        ((hg₁_irr.isUnit_or_isUnit hu₁).resolve_left hwnu)
    have hassoc₂ : Associated w g₂ := by
      rcases hw₂ with ⟨u₂, hu₂⟩
      exact hu₂ ▸ associated_mul_unit_right w u₂
        ((hg₂_irr.isUnit_or_isUnit hu₂).resolve_left hwnu)
    have hspan : Ideal.span ({g₁} : Set (MvPolynomial (Fin 2) K)) = Ideal.span {g₂} :=
      Ideal.span_singleton_eq_span_singleton.mpr (hassoc₁.symm.trans hassoc₂)
    exact hγ_ne (by rw [hγ₁_eq, hγ₂_eq, hspan])
  have hfin := MvPolynomial.IsRelPrime.finite_commonAffineZeros K hrel
  have hnatCard := MvPolynomial.IsRelPrime.natCard_commonAffineZeros_le K hrel
  have hsub : (A : Set (Fin 2 → K)) ⊆ {x : Fin 2 → K |
      MvPolynomial.aeval x g₁ = 0 ∧ MvPolynomial.aeval x g₂ = 0} := fun x hxA ↦ by
    have hx₁ : x ∈ γ₁ := hinc x hxA γ₁ (by simp)
    have hx₂ : x ∈ γ₂ := hinc x hxA γ₂ (by simp)
    rw [hγ₁_eq, mem_zeroLocus_span_singleton] at hx₁
    rw [hγ₂_eq, mem_zeroLocus_span_singleton] at hx₂
    exact ⟨by simpa [MvPolynomial.aeval_eq_eval] using hx₁,
      by simpa [MvPolynomial.aeval_eq_eval] using hx₂⟩
  have hA_le : A.card ≤ d ^ 2 := by
    have hncard := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset, Set.ncard_def] at hncard
    exact hncard.trans (hnatCard.trans (by rw [sq]; exact Nat.mul_le_mul hg₁_deg hg₂_deg))
  omega

/-- **Dual Kővári–Sós–Turán bound for irreducible algebraic plane curves.** Over any field `K`,
for any finite point set `P` and finite family `𝒞` of irreducible plane curves of degree `≤ d`,
`I(P, 𝒞) ≤ d · |𝒞| · |P|^{1/2} + |P|`. -/
theorem curvePointIncidences_dual_kovari_sos_turan {K : Type*} [Field K] (d : ℕ)
    (P : Finset (Fin 2 → K)) (𝒞 : Finset (Set (Fin 2 → K)))
    (h𝒞 : ∀ γ ∈ 𝒞, IsIrredAlgebraicPlaneCurve K d γ) :
    (curvePointIncidences P 𝒞 : ℝ) ≤
      (d : ℝ) * (𝒞.card : ℝ) * (P.card : ℝ) ^ (1 / 2 : ℝ) + (P.card : ℝ) := by
  classical
  have hfree := not_hasBipartiteSubgraph_of_irred_curves d P 𝒞 h𝒞
  have hpair : ∀ γpair ∈ 𝒞.offDiag,
      (P.filter fun p ↦ p ∈ γpair.1 ∧ p ∈ γpair.2).card ≤ d ^ 2 := by
    intro ⟨γ₁, γ₂⟩ hγ
    rw [Finset.mem_offDiag] at hγ
    rcases hγ with ⟨hγ₁, hγ₂, hγ_ne⟩
    dsimp only; by_contra hgt
    obtain ⟨A, hAF, hAcard⟩ := Finset.exists_subset_card_eq
      (show d ^ 2 + 1 ≤ (P.filter fun p ↦ p ∈ γ₁ ∧ p ∈ γ₂).card by omega)
    refine hfree ⟨A, {γ₁, γ₂}, hAF.trans (Finset.filter_subset _ _), ?_, hAcard,
      Finset.card_pair hγ_ne, ?_⟩
    · intro γ hγ'
      rcases Finset.mem_insert.mp hγ' with rfl | hγ''
      · exact hγ₁
      · rw [Finset.mem_singleton.mp hγ'']; exact hγ₂
    · intro p hp γ hγ'
      have hmem := (Finset.mem_filter.mp (hAF hp)).2
      rcases Finset.mem_insert.mp hγ' with rfl | hγ''
      · exact hmem.1
      · rw [Finset.mem_singleton.mp hγ'']; exact hmem.2
  have hkst := bipartite_incidences_kst_aux P 𝒞 (fun p γ ↦ p ∈ γ) fun γp hγp ↦ by
    convert hpair γp hγp
  rw [← curvePointIncidences_def] at hkst
  have hsqrt : Real.sqrt ((d ^ 2 : ℕ) : ℝ) = (d : ℝ) := by
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg d)]
  rwa [hsqrt] at hkst

end KovariSosTuran

/-! ### 3. Real Plane-Curve Cell-Crossing Bound -/

section CellCrossing

private lemma finite_connectedComponents_of_isSemialgebraic {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS : TauCeti.IsSemialgebraic S) : Finite (ConnectedComponents S) := by
  let j : ConnectedComponents S → Set (Fin d → ℝ) :=
    fun C ↦ connectedComponentIn S (Quotient.out C).1
  have hj : Function.Injective j := fun C D hCD ↦ by
    have h := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
      (Quotient.out C).2 (Quotient.out D).2).mpr hCD
    exact (Quotient.out_eq' C).symm.trans (h.trans (Quotient.out_eq' D))
  exact (Set.finite_range_iff hj).mp <| hS.finite_image_connectedComponentIn.subset <| by
    rintro _ ⟨C, rfl⟩; exact ⟨(Quotient.out C).1, (Quotient.out C).2, rfl⟩

private lemma interior_affineZeroLocus_singleton_eq_empty {g : MvPolynomial (Fin 2) ℝ}
    (hg : g ≠ 0) : interior (TauCeti.affineZeroLocus (fun _ : Fin 1 ↦ g)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x₀ hx₀
  obtain ⟨U, hUV, hU_open, hx₀U⟩ := mem_interior.mp hx₀
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀U
  let s : Fin 2 → Set ℝ := fun i ↦ Set.Ioo (x₀ i - r) (x₀ i + r)
  have hs_inf : ∀ i : Fin 2, (s i).Infinite := fun i ↦ Set.Ioo_infinite (by linarith)
  have hzero : ∀ x ∈ Set.pi Set.univ s, MvPolynomial.eval x g = MvPolynomial.eval x 0 := by
    intro x hx
    have hdist : dist x x₀ < r := (dist_pi_lt_iff hr_pos).mpr fun i ↦ by
      have hi := hx i (Set.mem_univ i)
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    simpa using (TauCeti.mem_affineZeroLocus.mp (hUV (hball hdist))) 0
  exact hg (MvPolynomial.funext_set s hs_inf hzero)

/-- **Real algebraic curve cell-crossing bound.** For `1 ≤ D`, any irreducible real algebraic
plane curve `γ` of degree `≤ d`, and any polynomial `Q : MvPolynomial (Fin 2) ℝ` of degree `≤ D`,
at most `2 * PaperLib.MvPolynomial.varietyPosComponentConst 2 d * D` connected components of
`{y | eval y Q ≠ 0}` meet `γ`. -/
theorem ncard_connectedComponents_planeCurve_inter_ne_zero_le
    {d D : ℕ} (hD : 1 ≤ D) {γ : Set (Fin 2 → ℝ)} (hγ : IsIrredAlgebraicPlaneCurve ℝ d γ)
    (Q : MvPolynomial (Fin 2) ℝ) (hQ : Q.totalDegree ≤ D) :
    ({c : ConnectedComponents {y : Fin 2 → ℝ | MvPolynomial.eval y Q ≠ 0} |
      ∃ y ∈ γ, ∃ hy : MvPolynomial.eval y Q ≠ 0,
        ConnectedComponents.mk ⟨y, hy⟩ = c}).ncard ≤
      2 * PaperLib.MvPolynomial.varietyPosComponentConst 2 d * D := by
  obtain ⟨g, hg_irr, hg_deg, rfl⟩ := hγ
  let f : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ g
  have hV_eq : MvPolynomial.zeroLocus ℝ (Ideal.span {g}) = TauCeti.affineZeroLocus f := by
    ext x; rw [mem_zeroLocus_span_singleton, TauCeti.mem_affineZeroLocus]
    exact ⟨fun hx _ ↦ hx, fun hx ↦ hx 0⟩
  have hV_sa : TauCeti.IsSemialgebraic (TauCeti.affineZeroLocus f) := by
    have heq : TauCeti.affineZeroLocus f = {x : Fin 2 → ℝ | MvPolynomial.eval x g = 0} := by
      ext x; rw [TauCeti.mem_affineZeroLocus]; exact ⟨fun hx ↦ hx 0, fun hx _ ↦ hx⟩
    rw [heq]; exact TauCeti.isSemialgebraic_eval_eq_zero g
  have hV_dim : TauCeti.semialgebraicDim (TauCeti.affineZeroLocus f) ≤ ((1 : ℕ) : WithBot ℕ∞) := by
    rcases (TauCeti.affineZeroLocus f).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, TauCeti.semialgebraicDim_empty]; exact bot_le
    · obtain ⟨k, _, hdim_k⟩ := TauCeti.exists_natCast_eq_semialgebraicDim hne
      have hk_ne : k ≠ 2 := fun hk_eq ↦ by
        subst hk_eq
        have hint := hV_sa.semialgebraicDim_eq_natCast_iff_interior_nonempty.mp hdim_k
        rw [interior_affineZeroLocus_singleton_eq_empty hg_irr.ne_zero] at hint
        exact Set.not_nonempty_empty hint
      rw [hdim_k]; exact_mod_cast (by omega : k ≤ 1)
  have hcard_ne := PaperLib.MvPolynomial.card_connectedComponents_affineZeroLocus_inter_ne_zero_le
    (d := 2) (r := 1) (e := d) (k := 1) (by omega) f (fun _ ↦ hg_deg) hV_dim hD Q hQ
  simp only [pow_one] at hcard_ne
  let S_ne : Set (Fin 2 → ℝ) :=
    TauCeti.affineZeroLocus f ∩ {x : Fin 2 → ℝ | MvPolynomial.eval x Q ≠ 0}
  have hfin_Sne : Finite (ConnectedComponents ↥S_ne) :=
    finite_connectedComponents_of_isSemialgebraic
      (hV_sa.inter (TauCeti.isSemialgebraic_eval_ne_zero Q))
  let φ_base : ↥S_ne → ConnectedComponents {y : Fin 2 → ℝ | MvPolynomial.eval y Q ≠ 0} :=
    fun x ↦ ConnectedComponents.mk ⟨x.1, x.2.2⟩
  have hφ_cont : Continuous φ_base :=
    ConnectedComponents.continuous_coe.comp (Continuous.subtype_mk continuous_subtype_val _)
  let φ : ConnectedComponents ↥S_ne →
      ConnectedComponents {y : Fin 2 → ℝ | MvPolynomial.eval y Q ≠ 0} :=
    hφ_cont.connectedComponentsLift
  have hsub_range :
      {c : ConnectedComponents {y : Fin 2 → ℝ | MvPolynomial.eval y Q ≠ 0} |
        ∃ y ∈ MvPolynomial.zeroLocus ℝ (Ideal.span {g}), ∃ hy : MvPolynomial.eval y Q ≠ 0,
          ConnectedComponents.mk ⟨y, hy⟩ = c} ⊆ Set.range φ := by
    intro c ⟨y, hyV, hyQ, hmk⟩
    rw [hV_eq] at hyV
    refine ⟨ConnectedComponents.mk ⟨y, hyV, hyQ⟩, ?_⟩
    simpa [φ, φ_base, Continuous.connectedComponentsLift_apply_coe] using hmk
  calc
    ({c : ConnectedComponents {y : Fin 2 → ℝ | MvPolynomial.eval y Q ≠ 0} |
        ∃ y ∈ MvPolynomial.zeroLocus ℝ (Ideal.span {g}), ∃ hy : MvPolynomial.eval y Q ≠ 0,
          ConnectedComponents.mk ⟨y, hy⟩ = c}).ncard
      ≤ (Set.range φ).ncard := Set.ncard_le_ncard hsub_range (Set.finite_range φ)
    _ = (φ '' Set.univ).ncard := by rw [Set.image_univ]
    _ ≤ (Set.univ : Set (ConnectedComponents ↥S_ne)).ncard := Set.ncard_image_le Set.finite_univ
    _ = Nat.card (ConnectedComponents ↥S_ne) := Set.ncard_univ _
    _ ≤ 2 * PaperLib.MvPolynomial.varietyPosComponentConst 2 d * D := hcard_ne

end CellCrossing

/-! ### 4. Pach–Sharir Theorem for Irreducible Real Plane Curves -/

section PachSharirIrreducible

private lemma rpow_two_thirds_pow_three {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (2 / 3 : ℝ)) ^ 3 = x ^ 2 := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num

private lemma rpow_one_half_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hx]

private lemma mul_sqrt_le_two_thirds_of_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ^ 2 ≤ b) : a * b ^ (1 / 2 : ℝ) ≤ a ^ (2 / 3 : ℝ) * b ^ (2 / 3 : ℝ) := by
  refine le_of_pow_le_pow_left₀ (by norm_num : (6 : ℕ) ≠ 0) (by positivity) ?_
  calc
    (a * b ^ (1 / 2 : ℝ)) ^ 6 = a ^ 6 * ((b ^ (1 / 2 : ℝ)) ^ 2) ^ 3 := by ring
    _ = a ^ 4 * a ^ 2 * b ^ 3 := by rw [rpow_one_half_sq hb]; ring
    _ ≤ a ^ 4 * b * b ^ 3 := by gcongr
    _ = (a ^ (2 / 3 : ℝ) * b ^ (2 / 3 : ℝ)) ^ 6 := by
      rw [mul_pow, show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, pow_mul,
        rpow_two_thirds_pow_three ha, rpow_two_thirds_pow_three hb]; ring

private lemma cell_scaling_ineq {m n D : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hD : 0 < D)
    (hD_lb : m ^ 2 ≤ 8 * D ^ 3 * n) :
    (m / D ^ 2) * (D ^ 3 * n) ^ (1 / 2 : ℝ) ≤ 2 * (m ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ)) := by
  refine le_of_pow_le_pow_left₀ (by norm_num : (6 : ℕ) ≠ 0) (by positivity) ?_
  have hsq : ((m / D ^ 2) * (D ^ 3 * n) ^ (1 / 2 : ℝ)) ^ 2 = m ^ 2 * n / D := by
    rw [mul_pow, rpow_one_half_sq (by positivity), div_pow]; field_simp [hD.ne']
  have hlhs : ((m / D ^ 2) * (D ^ 3 * n) ^ (1 / 2 : ℝ)) ^ 6 = m ^ 6 * n ^ 3 / D ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, hsq, div_pow]; ring
  have hrhs : (2 * (m ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ))) ^ 6 = 64 * (m ^ 4 * n ^ 4) := by
    rw [mul_pow, show (2 : ℝ) ^ 6 = 64 by norm_num, mul_pow,
      show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, pow_mul,
      rpow_two_thirds_pow_three hm, rpow_two_thirds_pow_three hn]; ring
  rw [hlhs, hrhs, div_le_iff₀ (by positivity)]
  calc
    m ^ 6 * n ^ 3 = m ^ 4 * m ^ 2 * n ^ 3 := by ring
    _ ≤ m ^ 4 * (8 * D ^ 3 * n) * n ^ 3 := by gcongr
    _ = 8 * (m ^ 4 * n ^ 4) * D ^ 3 := by ring
    _ ≤ 64 * (m ^ 4 * n ^ 4) * D ^ 3 := by
      nlinarith [pow_nonneg hD.le 3, mul_nonneg (pow_nonneg hm 4) (pow_nonneg hn 4)]

private lemma alg_comp_scaling_ineq {m n D : ℝ} (hm : 0 ≤ m) (hn : 0 < n) (hD : 0 ≤ D)
    (hm_le : m ≤ n ^ 2) (hD_cubed : D ^ 3 * n ≤ m ^ 2) :
    D * m ^ (1 / 2 : ℝ) ≤ m ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ) := by
  refine le_of_pow_le_pow_left₀ (by norm_num : (6 : ℕ) ≠ 0) (by positivity) ?_
  refine le_of_mul_le_mul_right ?_ (pow_pos hn 2)
  have hlhs : (D * m ^ (1 / 2 : ℝ)) ^ 6 * n ^ 2 =
    (D ^ 3 * n) ^ 2 * ((m ^ (1 / 2 : ℝ)) ^ 2) ^ 3 := by
    ring
  have hrhs : (m ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ)) ^ 6 * n ^ 2 = m ^ 4 * n ^ 6 := by
    rw [mul_pow, show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, pow_mul,
      rpow_two_thirds_pow_three hm, rpow_two_thirds_pow_three hn.le]; ring
  rw [hlhs, rpow_one_half_sq hm, hrhs]
  calc
    (D ^ 3 * n) ^ 2 * m ^ 3 ≤ (m ^ 2) ^ 2 * m ^ 3 := by gcongr
    _ = m ^ 4 * m ^ 3 := by ring
    _ ≤ m ^ 4 * (n ^ 2) ^ 3 := by gcongr
    _ = m ^ 4 * n ^ 6 := by ring

private lemma totalDegree_multiset_prod {K : Type*} [Field K]
    {m : Multiset (MvPolynomial (Fin 2) K)} (hm : ∀ u ∈ m, u ≠ 0) :
    m.prod.totalDegree = (m.map MvPolynomial.totalDegree).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha0 : a ≠ 0 := hm a (Multiset.mem_cons_self a s)
    have hs0 : ∀ u ∈ s, u ≠ 0 := fun u hu ↦ hm u (Multiset.mem_cons_of_mem hu)
    have hsprod0 : s.prod ≠ 0 := fun h0 ↦ hs0 0 (Multiset.prod_eq_zero_iff.mp h0) rfl
    rw [Multiset.prod_cons, MvPolynomial.totalDegree_mul_of_isDomain ha0 hsprod0,
      Multiset.map_cons, Multiset.sum_cons, ih hs0]

private lemma totalDegree_eq_of_associated {K : Type*} [Field K]
    {f g : MvPolynomial (Fin 2) K} (h : Associated f g) :
    f.totalDegree = g.totalDegree := by
  rcases eq_or_ne f 0 with rfl | hf0
  · obtain ⟨u, hu⟩ := h; rw [zero_mul] at hu; subst hu; rfl
  · obtain ⟨u, rfl⟩ := h
    have hu0 : (u : MvPolynomial (Fin 2) K) ≠ 0 := u.ne_zero
    rw [MvPolynomial.totalDegree_mul_of_isDomain hf0 hu0,
      (MvPolynomial.isUnit_iff_totalDegree_eq_zero hu0).mp u.isUnit, add_zero]

private lemma prime_dvd_multiset_prod {α : Type*} [CommMonoidWithZero α] {p : α}
    (hp : Prime p) : ∀ {m : Multiset α}, p ∣ m.prod → ∃ u ∈ m, p ∣ u := by
  intro m hm
  induction m using Multiset.induction_on with
  | empty => exact (hp.not_dvd_one (by simpa using hm)).elim
  | @cons a s ih =>
    rw [Multiset.prod_cons] at hm
    rcases hp.dvd_or_dvd hm with ha | hs
    · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
    · obtain ⟨u, hu, hpu⟩ := ih hs
      exact ⟨u, Multiset.mem_cons_of_mem hu, hpu⟩

private lemma card_dvd_poly_curves_le_deg {D : ℕ}
    {𝒞_comp : Finset (Set (Fin 2 → ℝ))}
    {Q : MvPolynomial (Fin 2) ℝ} (hQ_ne : Q ≠ 0) (hQ_deg : Q.totalDegree ≤ D)
    (g_of : Set (Fin 2 → ℝ) → MvPolynomial (Fin 2) ℝ)
    (hg_spec : ∀ γ ∈ 𝒞_comp, Irreducible (g_of γ) ∧
      γ = MvPolynomial.zeroLocus ℝ (Ideal.span {g_of γ}) ∧ g_of γ ∣ Q) :
    𝒞_comp.card ≤ D := by
  classical
  let fac : Multiset (MvPolynomial (Fin 2) ℝ) := UniqueFactorizationMonoid.factors Q
  have hassoc : Associated fac.prod Q := UniqueFactorizationMonoid.factors_prod hQ_ne
  have hu_irr_ne : ∀ u ∈ fac, Irreducible u ∧ u ≠ 0 ∧ 1 ≤ u.totalDegree := fun u hu ↦ by
    have hirr := UniqueFactorizationMonoid.irreducible_of_factor u hu
    refine ⟨hirr, hirr.ne_zero, ?_⟩
    by_contra h0
    exact hirr.not_isUnit
      ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hirr.ne_zero).mpr (by omega))
  have hsum_deg : (fac.map MvPolynomial.totalDegree).sum ≤ D := by
    rw [← totalDegree_multiset_prod fun u hu ↦ (hu_irr_ne u hu).2.1]
    exact (totalDegree_eq_of_associated hassoc).trans_le hQ_deg
  have hfac_card : fac.card ≤ D := by
    calc
      fac.card = (fac.map fun _ ↦ 1).sum := by simp
      _ ≤ (fac.map MvPolynomial.totalDegree).sum :=
        Multiset.sum_map_le_sum_map _ _ fun u hu ↦ (hu_irr_ne u hu).2.2
      _ ≤ D := hsum_deg
  have hex_fac : ∀ γ ∈ 𝒞_comp, ∃ u ∈ fac.toFinset, Associated (g_of γ) u := fun γ hγ ↦ by
    obtain ⟨hgirr, -, hgdvd⟩ := hg_spec γ hγ
    have hgprime : Prime (g_of γ) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hgirr
    obtain ⟨u, hu_fac, hgu⟩ := prime_dvd_multiset_prod hgprime (dvd_trans hgdvd hassoc.symm.dvd)
    rcases hgu with ⟨v, hv⟩
    exact ⟨u, Multiset.mem_toFinset.mpr hu_fac,
      hv ▸ associated_mul_unit_right (g_of γ) v
        (((hu_irr_ne u hu_fac).1.isUnit_or_isUnit hv).resolve_left hgirr.not_isUnit)⟩
  let u_of : Set (Fin 2 → ℝ) → MvPolynomial (Fin 2) ℝ := fun γ ↦
    if h : γ ∈ 𝒞_comp then (hex_fac γ h).choose else 0
  have hu_mem : ∀ γ ∈ 𝒞_comp, u_of γ ∈ fac.toFinset ∧ Associated (g_of γ) (u_of γ) :=
    fun γ hγ ↦ by simp only [u_of, hγ, ↓reduceDIte]; exact (hex_fac γ hγ).choose_spec
  have hu_inj : Set.InjOn u_of (𝒞_comp : Set (Set (Fin 2 → ℝ))) := fun γ₁ hγ₁ γ₂ hγ₂ heq ↦ by
    have ha12 : Associated (g_of γ₁) (g_of γ₂) :=
      (hu_mem γ₁ hγ₁).2.trans (heq ▸ (hu_mem γ₂ hγ₂).2.symm)
    rw [(hg_spec γ₁ hγ₁).2.1, (hg_spec γ₂ hγ₂).2.1,
      Ideal.span_singleton_eq_span_singleton.mpr ha12]
  exact (Finset.card_le_card_of_injOn u_of (fun γ hγ ↦ (hu_mem γ hγ).1) hu_inj).trans
    ((Multiset.toFinset_card_le fac).trans hfac_card)

private lemma pach_sharir_middle_cell_bound {d M D : ℕ} (hD : 1 ≤ D) (hM : 2 ≤ M)
    {C₁ : ℝ} (hC₁ : 1 ≤ C₁)
    (P : Finset (Fin 2 → ℝ)) (𝒞 : Finset (Set (Fin 2 → ℝ)))
    (h𝒞 : ∀ γ ∈ 𝒞, IsIrredAlgebraicPlaneCurve ℝ d γ)
    (hfree : ¬ HasBipartiteSubgraph P 𝒞 2 M)
    (Q : MvPolynomial (Fin 2) ℝ) (hQ_deg : Q.totalDegree ≤ D)
    (hcomp_card : Nat.card (ConnectedComponents {y : Fin 2 → ℝ | MvPolynomial.eval y Q ≠ 0}) ≤
      2 * 3 ^ 2 * D ^ 2)
    (hcell_pt : ∀ c : ConnectedComponents {y : Fin 2 → ℝ | MvPolynomial.eval y Q ≠ 0},
      let _ := Classical.decPred fun p : Fin 2 → ℝ ↦
        ∃ hp : MvPolynomial.eval p Q ≠ 0, ConnectedComponents.mk ⟨p, hp⟩ = c
      ((P.filter fun p ↦ ∃ hp : MvPolynomial.eval p Q ≠ 0,
        ConnectedComponents.mk ⟨p, hp⟩ = c).card : ℝ) ≤ C₁ * (P.card : ℝ) / (D : ℝ) ^ 2)
    (hD_lb : (P.card : ℝ) ^ 2 ≤ 8 * (D : ℝ) ^ 3 * (𝒞.card : ℝ))
    (hD_ub : (D : ℝ) * (𝒞.card : ℝ) ≤
      (P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ)) :
    (curvePointIncidences (P.filter fun p ↦ MvPolynomial.eval p Q ≠ 0) 𝒞 : ℝ) ≤
      (2 * Real.sqrt ((M : ℝ) - 1) * C₁ *
          Real.sqrt (18 * ((2 * PaperLib.MvPolynomial.varietyPosComponentConst 2 d : ℕ) : ℝ)) +
        ((2 * PaperLib.MvPolynomial.varietyPosComponentConst 2 d : ℕ) : ℝ)) *
        ((P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ)) := by
  classical
  let U := {y : Fin 2 → ℝ | MvPolynomial.eval y Q ≠ 0}
  have _ : Finite (ConnectedComponents U) :=
    PaperLib.MvPolynomial.finite_connectedComponents_eval_ne_zero Q
  let _ : Fintype (ConnectedComponents U) := Fintype.ofFinite (ConnectedComponents U)
  let P_cell := P.filter fun p ↦ MvPolynomial.eval p Q ≠ 0
  let P_c : ConnectedComponents U → Finset (Fin 2 → ℝ) := fun c ↦
    P.filter fun p ↦ ∃ hp : MvPolynomial.eval p Q ≠ 0, ConnectedComponents.mk ⟨p, hp⟩ = c
  let 𝒞_c : ConnectedComponents U → Finset (Set (Fin 2 → ℝ)) := fun c ↦
    𝒞.filter fun γ ↦ ∃ y ∈ γ, ∃ hy : MvPolynomial.eval y Q ≠ 0,
      ConnectedComponents.mk ⟨y, hy⟩ = c
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ConnectedComponents U)) P_c := by
    intro c₁ _ c₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨_, _, hc₁⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨_, _, hc₂⟩ := Finset.mem_filter.mp hp₂
    exact hne (hc₁.symm.trans hc₂)
  have hbi : (Finset.univ : Finset (ConnectedComponents U)).biUnion P_c = P_cell := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, P_c, P_cell, Finset.mem_filter]
    exact ⟨fun ⟨_, hpP, hpQ, _⟩ ↦ ⟨hpP, hpQ⟩, fun ⟨hpP, hpQ⟩ ↦
      ⟨ConnectedComponents.mk ⟨p, hpQ⟩, hpP, hpQ, rfl⟩⟩
  have hinc_eq : curvePointIncidences P_cell 𝒞 =
      ∑ c : ConnectedComponents U, curvePointIncidences (P_c c) (𝒞_c c) := by
    rw [curvePointIncidences_eq_sum_points P_cell 𝒞, ← hbi, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [curvePointIncidences_eq_sum_points (P_c c) (𝒞_c c)]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    congr 1; ext γ; simp only [Finset.mem_filter, 𝒞_c]
    exact ⟨fun ⟨hγ𝒞, hpγ⟩ ↦ let ⟨_, hpQ, hc⟩ := Finset.mem_filter.mp hp
      ⟨⟨hγ𝒞, ⟨p, hpγ, hpQ, hc⟩⟩, hpγ⟩, fun ⟨⟨hγ𝒞, _⟩, hpγ⟩ ↦ ⟨hγ𝒞, hpγ⟩⟩
  let K_c : ℕ := 2 * PaperLib.MvPolynomial.varietyPosComponentConst 2 d
  have hk_curves : ∀ γ ∈ 𝒞, (Finset.univ.filter fun c : ConnectedComponents U ↦ γ ∈ 𝒞_c c).card ≤
      K_c * D := fun γ hγ ↦ by
    have hncard := ncard_connectedComponents_planeCurve_inter_ne_zero_le hD (h𝒞 γ hγ) Q hQ_deg
    have hset : (Finset.univ.filter fun c : ConnectedComponents U ↦ γ ∈ 𝒞_c c :
        Set (ConnectedComponents U)) = {c : ConnectedComponents U | ∃ y ∈ γ,
          ∃ hy : MvPolynomial.eval y Q ≠ 0, ConnectedComponents.mk ⟨y, hy⟩ = c} := by
      ext c; simp [𝒞_c, hγ]
    rwa [← Set.ncard_coe_finset, hset]
  have hsum_𝒞c : ∑ c : ConnectedComponents U, (𝒞_c c).card ≤ K_c * D * 𝒞.card := by
    have hswap : ∑ c : ConnectedComponents U, (𝒞_c c).card =
        ∑ γ ∈ 𝒞, (Finset.univ.filter fun c : ConnectedComponents U ↦ γ ∈ 𝒞_c c).card := by
      conv_lhs => arg 2; ext c; rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      rw [Finset.card_filter]; exact Finset.sum_congr rfl fun c _ ↦ by simp [𝒞_c, hγ]
    rw [hswap]
    exact (Finset.sum_le_sum hk_curves).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul]; ring)
  have hsum_𝒞c_real : (∑ c : ConnectedComponents U, ((𝒞_c c).card : ℝ)) ≤
      (K_c : ℝ) * (D : ℝ) * (𝒞.card : ℝ) := by exact_mod_cast hsum_𝒞c
  have hcard_U_real : ((Fintype.card (ConnectedComponents U) : ℕ) : ℝ) ≤ 18 * (D : ℝ) ^ 2 := by
    exact_mod_cast (show Fintype.card (ConnectedComponents U) ≤ 18 * D ^ 2 by
      rw [← Nat.card_eq_fintype_card]; exact hcomp_card.trans (by ring_nf; exact le_rfl))
  have hsqrt_sum : (∑ c : ConnectedComponents U, ((𝒞_c c).card : ℝ) ^ (1 / 2 : ℝ)) ≤
      Real.sqrt (18 * (K_c : ℝ)) * ((D : ℝ) ^ 3 * (𝒞.card : ℝ)) ^ (1 / 2 : ℝ) := by
    have hcs_sq : (∑ c : ConnectedComponents U, ((𝒞_c c).card : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤
        18 * (K_c : ℝ) * ((D : ℝ) ^ 3 * (𝒞.card : ℝ)) := by
      calc
        (∑ c : ConnectedComponents U, ((𝒞_c c).card : ℝ) ^ (1 / 2 : ℝ)) ^ 2
          ≤ ((Finset.univ : Finset (ConnectedComponents U)).card : ℝ) *
              ∑ c : ConnectedComponents U, (((𝒞_c c).card : ℝ) ^ (1 / 2 : ℝ)) ^ 2 :=
            sq_sum_le_card_mul_sum_sq
        _ = (Fintype.card (ConnectedComponents U) : ℝ) *
              ∑ c : ConnectedComponents U, ((𝒞_c c).card : ℝ) := by
            simp only [Finset.card_univ]; congr 1
            exact Finset.sum_congr rfl fun c _ ↦ rpow_one_half_sq (Nat.cast_nonneg _)
        _ ≤ (18 * (D : ℝ) ^ 2) * ((K_c : ℝ) * (D : ℝ) * (𝒞.card : ℝ)) :=
            mul_le_mul hcard_U_real hsum_𝒞c_real (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
              (by positivity)
        _ = 18 * (K_c : ℝ) * ((D : ℝ) ^ 3 * (𝒞.card : ℝ)) := by ring
    calc
      ∑ c : ConnectedComponents U, ((𝒞_c c).card : ℝ) ^ (1 / 2 : ℝ)
        = Real.sqrt ((∑ c : ConnectedComponents U, ((𝒞_c c).card : ℝ) ^ (1 / 2 : ℝ)) ^ 2) :=
          (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦
            Real.rpow_nonneg (Nat.cast_nonneg _) _)).symm
      _ ≤ Real.sqrt (18 * (K_c : ℝ) * ((D : ℝ) ^ 3 * (𝒞.card : ℝ))) := Real.sqrt_le_sqrt hcs_sq
      _ = Real.sqrt (18 * (K_c : ℝ)) * Real.sqrt ((D : ℝ) ^ 3 * (𝒞.card : ℝ)) :=
          Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (18 * (K_c : ℝ)) * ((D : ℝ) ^ 3 * (𝒞.card : ℝ)) ^ (1 / 2 : ℝ) := by
          congr 1; rw [Real.sqrt_eq_rpow]
  have hcell_kst : ∀ c : ConnectedComponents U,
      (curvePointIncidences (P_c c) (𝒞_c c) : ℝ) ≤
        Real.sqrt ((M : ℝ) - 1) * (C₁ * (P.card : ℝ) / (D : ℝ) ^ 2) *
          ((𝒞_c c).card : ℝ) ^ (1 / 2 : ℝ) + ((𝒞_c c).card : ℝ) := fun c ↦ by
    have hkst := curvePointIncidences_le_kovari_sos_turan (P_c c) (𝒞_c c) (by omega)
      fun h ↦ hfree (h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hPc_real : ((P_c c).card : ℝ) ≤ C₁ * (P.card : ℝ) / (D : ℝ) ^ 2 := by
      simpa [P_c] using hcell_pt c
    have hmul : Real.sqrt ((M : ℝ) - 1) * ((P_c c).card : ℝ) * ((𝒞_c c).card : ℝ) ^ (1 / 2 : ℝ) ≤
        Real.sqrt ((M : ℝ) - 1) * (C₁ * (P.card : ℝ) / (D : ℝ) ^ 2) *
          ((𝒞_c c).card : ℝ) ^ (1 / 2 : ℝ) := by
      have : (0 : ℝ) ≤ Real.sqrt ((M : ℝ) - 1) := Real.sqrt_nonneg _
      have : (0 : ℝ) ≤ ((𝒞_c c).card : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      gcongr
    linarith
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hscale := cell_scaling_ineq (Nat.cast_nonneg P.card) (Nat.cast_nonneg 𝒞.card) hD_pos hD_lb
  have hsum_cells : (curvePointIncidences P_cell 𝒞 : ℝ) ≤
      Real.sqrt ((M : ℝ) - 1) * (C₁ * (P.card : ℝ) / (D : ℝ) ^ 2) *
        (∑ c : ConnectedComponents U, ((𝒞_c c).card : ℝ) ^ (1 / 2 : ℝ)) +
        ∑ c : ConnectedComponents U, ((𝒞_c c).card : ℝ) := by
    rw [hinc_eq, Nat.cast_sum]
    calc
      ∑ c : ConnectedComponents U, (curvePointIncidences (P_c c) (𝒞_c c) : ℝ)
        ≤ ∑ c : ConnectedComponents U,
            (Real.sqrt ((M : ℝ) - 1) * (C₁ * (P.card : ℝ) / (D : ℝ) ^ 2) *
              ((𝒞_c c).card : ℝ) ^ (1 / 2 : ℝ) + ((𝒞_c c).card : ℝ)) :=
          Finset.sum_le_sum fun c _ ↦ hcell_kst c
      _ = Real.sqrt ((M : ℝ) - 1) * (C₁ * (P.card : ℝ) / (D : ℝ) ^ 2) *
            (∑ c : ConnectedComponents U, ((𝒞_c c).card : ℝ) ^ (1 / 2 : ℝ)) +
            ∑ c : ConnectedComponents U, ((𝒞_c c).card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hterm1 : Real.sqrt ((M : ℝ) - 1) * (C₁ * (P.card : ℝ) / (D : ℝ) ^ 2) *
        (∑ c : ConnectedComponents U, ((𝒞_c c).card : ℝ) ^ (1 / 2 : ℝ)) ≤
      2 * Real.sqrt ((M : ℝ) - 1) * C₁ * Real.sqrt (18 * (K_c : ℝ)) *
        ((P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ)) := by
    have hC₁_nn : 0 ≤ C₁ := by linarith
    calc
      Real.sqrt ((M : ℝ) - 1) * (C₁ * (P.card : ℝ) / (D : ℝ) ^ 2) *
          (∑ c : ConnectedComponents U, ((𝒞_c c).card : ℝ) ^ (1 / 2 : ℝ))
        ≤ Real.sqrt ((M : ℝ) - 1) * (C₁ * (P.card : ℝ) / (D : ℝ) ^ 2) *
            (Real.sqrt (18 * (K_c : ℝ)) * ((D : ℝ) ^ 3 * (𝒞.card : ℝ)) ^ (1 / 2 : ℝ)) := by
          gcongr
      _ = (Real.sqrt ((M : ℝ) - 1) * C₁ * Real.sqrt (18 * (K_c : ℝ))) *
            (((P.card : ℝ) / (D : ℝ) ^ 2) * ((D : ℝ) ^ 3 * (𝒞.card : ℝ)) ^ (1 / 2 : ℝ)) := by ring
      _ ≤ (Real.sqrt ((M : ℝ) - 1) * C₁ * Real.sqrt (18 * (K_c : ℝ))) *
            (2 * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ))) := by gcongr
      _ = 2 * Real.sqrt ((M : ℝ) - 1) * C₁ * Real.sqrt (18 * (K_c : ℝ)) *
            ((P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ)) := by ring
  have hterm2 : ∑ c : ConnectedComponents U, ((𝒞_c c).card : ℝ) ≤
      (K_c : ℝ) * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ)) :=
    hsum_𝒞c_real.trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hD_ub (Nat.cast_nonneg _))
  linarith

private lemma pach_sharir_middle_alg_bound {d D : ℕ}
    (P P_alg : Finset (Fin 2 → ℝ)) (hP_alg : P_alg.card ≤ P.card)
    (𝒞 : Finset (Set (Fin 2 → ℝ)))
    (h𝒞 : ∀ γ ∈ 𝒞, IsIrredAlgebraicPlaneCurve ℝ d γ)
    {Q : MvPolynomial (Fin 2) ℝ} (hQ_ne : Q ≠ 0) (hQ_deg : Q.totalDegree ≤ D)
    (hP_alg_zero : ∀ p ∈ P_alg, MvPolynomial.eval p Q = 0)
    (hP_le_𝒞sq : (P.card : ℝ) ≤ (𝒞.card : ℝ) ^ 2) (h𝒞_pos : 1 ≤ 𝒞.card)
    (hD_ub : (D : ℝ) * (𝒞.card : ℝ) ≤ (P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ))
    (hD_cubed : (D : ℝ) ^ 3 * (𝒞.card : ℝ) ≤ (P.card : ℝ) ^ 2) :
    (curvePointIncidences P_alg 𝒞 : ℝ) ≤
      2 * (d : ℝ) * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ)) + (P.card : ℝ) := by
  classical
  let g_of : Set (Fin 2 → ℝ) → MvPolynomial (Fin 2) ℝ := fun γ ↦
    if h : IsIrredAlgebraicPlaneCurve ℝ d γ then h.choose else 0
  have hg_of_spec : ∀ γ ∈ 𝒞, Irreducible (g_of γ) ∧ (g_of γ).totalDegree ≤ d ∧
      γ = MvPolynomial.zeroLocus ℝ (Ideal.span {g_of γ}) := fun γ hγ ↦ by
    have h := h𝒞 γ hγ; simp only [g_of, h, ↓reduceDIte]; exact h.choose_spec
  let 𝒞_comp := 𝒞.filter fun γ ↦ g_of γ ∣ Q
  let 𝒞_trans := 𝒞.filter fun γ ↦ ¬ (g_of γ ∣ Q)
  have h𝒞_union : 𝒞 = 𝒞_comp ∪ 𝒞_trans := by
    ext γ; simp only [𝒞_comp, 𝒞_trans, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ if hdvd : g_of γ ∣ Q then Or.inl ⟨h, hdvd⟩ else Or.inr ⟨h, hdvd⟩,
      fun h ↦ h.elim And.left And.left⟩
  have hsplit : curvePointIncidences P_alg 𝒞 ≤
      curvePointIncidences P_alg 𝒞_comp + curvePointIncidences P_alg 𝒞_trans := by
    rw [h𝒞_union]; exact curvePointIncidences_union_right_le P_alg 𝒞_comp 𝒞_trans
  have hcomp_card : 𝒞_comp.card ≤ D :=
    card_dvd_poly_curves_le_deg hQ_ne hQ_deg g_of fun γ hγ ↦
      let ⟨hγ𝒞, hgdvd⟩ := Finset.mem_filter.mp hγ
      ⟨(hg_of_spec γ hγ𝒞).1, (hg_of_spec γ hγ𝒞).2.2, hgdvd⟩
  have hcomp_dual := curvePointIncidences_dual_kovari_sos_turan d P_alg 𝒞_comp
    (fun γ hγ ↦ h𝒞 γ (Finset.mem_filter.mp hγ).1)
  have hDm_le := alg_comp_scaling_ineq (Nat.cast_nonneg P.card)
    (by exact_mod_cast h𝒞_pos : (0 : ℝ) < 𝒞.card) (Nat.cast_nonneg D) hP_le_𝒞sq hD_cubed
  have hcomp_bound : (curvePointIncidences P_alg 𝒞_comp : ℝ) ≤
      (d : ℝ) * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ)) + (P.card : ℝ) := by
    have h1 : (𝒞_comp.card : ℝ) ≤ (D : ℝ) := by exact_mod_cast hcomp_card
    have h2 : (P_alg.card : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hP_alg
    have h2_rpow : (P_alg.card : ℝ) ^ (1 / 2 : ℝ) ≤ (P.card : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) h2 (by norm_num)
    have h3a : (d : ℝ) * (𝒞_comp.card : ℝ) * (P_alg.card : ℝ) ^ (1 / 2 : ℝ) ≤
        (d : ℝ) * (D : ℝ) * (P.card : ℝ) ^ (1 / 2 : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)) h2_rpow
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (mul_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg D))
    have h4 : (d : ℝ) * (D : ℝ) * (P.card : ℝ) ^ (1 / 2 : ℝ) ≤
        (d : ℝ) * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hDm_le (Nat.cast_nonneg d)
    linarith
  have htrans_nat : curvePointIncidences P_alg 𝒞_trans ≤ d * D * 𝒞.card := by
    rw [curvePointIncidences_eq_sum_curves]
    have hgamma : ∀ γ ∈ 𝒞_trans, (P_alg.filter fun p ↦ p ∈ γ).card ≤ d * D := fun γ hγ ↦ by
      obtain ⟨hγ𝒞, hndvd⟩ := Finset.mem_filter.mp hγ
      obtain ⟨hgirr, hgdeg, hγeq⟩ := hg_of_spec γ hγ𝒞
      have hrel : IsRelPrime (g_of γ) Q := fun w hw₁ hw₂ ↦ by
        by_contra hwnu
        rcases hw₁ with ⟨u, hu⟩
        have hassoc : Associated w (g_of γ) :=
          hu ▸ associated_mul_unit_right w u ((hgirr.isUnit_or_isUnit hu).resolve_left hwnu)
        exact hndvd (hassoc.symm.dvd.trans hw₂)
      have hfin := MvPolynomial.IsRelPrime.finite_commonAffineZeros ℝ hrel
      have hnat := MvPolynomial.IsRelPrime.natCard_commonAffineZeros_le ℝ hrel
      have hsub : ((P_alg.filter fun p ↦ p ∈ γ : Finset (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) ⊆
          {x : Fin 2 → ℝ | MvPolynomial.aeval x (g_of γ) = 0 ∧ MvPolynomial.aeval x Q = 0} := by
        intro x hx; obtain ⟨hxP, hxγ⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
        rw [hγeq, mem_zeroLocus_span_singleton] at hxγ
        exact ⟨by rw [MvPolynomial.aeval_eq_eval]; exact hxγ,
          by rw [MvPolynomial.aeval_eq_eval]; exact hP_alg_zero x hxP⟩
      have hncard := Set.ncard_le_ncard hsub hfin
      rw [Set.ncard_coe_finset, Set.ncard_def] at hncard
      exact hncard.trans (hnat.trans (Nat.mul_le_mul hgdeg hQ_deg))
    calc
      ∑ γ ∈ 𝒞_trans, (P_alg.filter fun p ↦ p ∈ γ).card
        ≤ ∑ _γ ∈ 𝒞_trans, d * D := Finset.sum_le_sum hgamma
      _ = 𝒞_trans.card * (d * D) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 𝒞.card * (d * D) := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ = d * D * 𝒞.card := by ring
  have htrans_bound : (curvePointIncidences P_alg 𝒞_trans : ℝ) ≤
      (d : ℝ) * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ)) := by
    have h1 : (curvePointIncidences P_alg 𝒞_trans : ℝ) ≤ (d : ℝ) * ((D : ℝ) * (𝒞.card : ℝ)) := by
      have hcast : (curvePointIncidences P_alg 𝒞_trans : ℝ) ≤ ((d * D * 𝒞.card : ℕ) : ℝ) := by
        exact_mod_cast htrans_nat
      simpa [Nat.cast_mul, mul_assoc] using hcast
    exact h1.trans (mul_le_mul_of_nonneg_left hD_ub (Nat.cast_nonneg d))
  have hsplit_real : (curvePointIncidences P_alg 𝒞 : ℝ) ≤
      (curvePointIncidences P_alg 𝒞_comp : ℝ) + (curvePointIncidences P_alg 𝒞_trans : ℝ) := by
    exact_mod_cast hsplit
  linarith

/-- **Pach–Sharir theorem for irreducible real algebraic plane curves.** For every degree bound
`d : ℕ` and multiplicity bound `M : ℕ`, there exists `C > 0` such that every finite point set
`P ⊆ ℝ²` and finite family `𝒞` of irreducible real plane curves of degree at most `d` avoiding
`K_{2, M}` satisfies `I(P, 𝒞) ≤ C · (|P|^{2/3} |𝒞|^{2/3} + |P| + |𝒞|)`. -/
theorem pach_sharir_real_irr_curve_incidences_core (d M : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Finset (Fin 2 → ℝ)) (𝒞 : Finset (Set (Fin 2 → ℝ))),
        (∀ γ ∈ 𝒞, IsIrredAlgebraicPlaneCurve ℝ d γ) →
        ¬ HasBipartiteSubgraph P 𝒞 2 M →
        (curvePointIncidences P 𝒞 : ℝ) ≤
          C * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) +
            (P.card : ℝ) + (𝒞.card : ℝ)) := by
  by_cases hd0 : d = 0
  · subst hd0; refine ⟨1, one_pos, fun P 𝒞 h𝒞 _ ↦ ?_⟩
    rw [curvePointIncidences_eq_zero_of_deg_zero P 𝒞
      (fun γ hγ ↦ (h𝒞 γ hγ).isAlgebraicPlaneCurve), Nat.cast_zero]; positivity
  by_cases hM1 : M ≤ 1
  · refine ⟨1, one_pos, fun P 𝒞 _ hfree ↦ ?_⟩
    have hle : (curvePointIncidences P 𝒞 : ℝ) ≤ (𝒞.card : ℝ) := by
      exact_mod_cast curvePointIncidences_le_card_curves_of_le_one P 𝒞 hM1 hfree
    have : 0 ≤ (P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) + (P.card : ℝ) := by
      positivity
    linarith
  have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
  have hM : 2 ≤ M := by omega
  obtain ⟨C₁, hC₁, hpart⟩ := guth_point_polynomial_partitioning 2
  let K_c : ℕ := 2 * PaperLib.MvPolynomial.varietyPosComponentConst 2 d
  let C : ℝ := 2 * Real.sqrt ((M : ℝ) - 1) * C₁ * Real.sqrt (18 * (K_c : ℝ)) +
    (K_c : ℝ) + 2 * (d : ℝ) + Real.sqrt ((M : ℝ) - 1) + 1
  have hC_ge1 : 1 ≤ C := by
    have : 0 ≤ 2 * Real.sqrt ((M : ℝ) - 1) * C₁ * Real.sqrt (18 * (K_c : ℝ)) +
        (K_c : ℝ) + 2 * (d : ℝ) + Real.sqrt ((M : ℝ) - 1) := by positivity
    linarith
  refine ⟨C, by linarith, fun P 𝒞 h𝒞 hfree ↦ ?_⟩
  have hrpow_nn : 0 ≤ (P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) := by positivity
  by_cases hP0 : P.card = 0
  · rw [Finset.card_eq_zero.mp hP0, curvePointIncidences_empty_left, Nat.cast_zero]; positivity
  by_cases h𝒞0 : 𝒞.card = 0
  · rw [Finset.card_eq_zero.mp h𝒞0, curvePointIncidences_empty_right, Nat.cast_zero]; positivity
  have h𝒞_pos : 1 ≤ 𝒞.card := Nat.pos_of_ne_zero h𝒞0
  by_cases hsq₁ : P.card ^ 2 ≤ 𝒞.card
  · have hkst := curvePointIncidences_le_kovari_sos_turan P 𝒞 (by omega) hfree
    have hmul := mul_sqrt_le_two_thirds_of_sq_le (Nat.cast_nonneg P.card)
      (Nat.cast_nonneg 𝒞.card) (by exact_mod_cast hsq₁)
    have hterm1 : Real.sqrt ((M : ℝ) - 1) * (P.card : ℝ) * (𝒞.card : ℝ) ^ (1 / 2 : ℝ) ≤
        Real.sqrt ((M : ℝ) - 1) * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmul (Real.sqrt_nonneg _)
    have hle_sum : (curvePointIncidences P 𝒞 : ℝ) ≤ (Real.sqrt ((M : ℝ) - 1) + 1) *
        ((P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) + (P.card : ℝ) +
          (𝒞.card : ℝ)) := by
      have hP_nn : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg P.card
      have h_extra : (0 : ℝ) ≤ Real.sqrt ((M : ℝ) - 1) * ((P.card : ℝ) + (𝒞.card : ℝ)) :=
        mul_nonneg (Real.sqrt_nonneg _) (by positivity)
      linarith
    have hcoeff : Real.sqrt ((M : ℝ) - 1) + 1 ≤ C := by
      have : 0 ≤ 2 * Real.sqrt ((M : ℝ) - 1) * C₁ * Real.sqrt (18 * (K_c : ℝ)) +
          (K_c : ℝ) + 2 * (d : ℝ) := by positivity
      linarith
    exact hle_sum.trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))
  by_cases hsq₂ : 𝒞.card ^ 2 ≤ P.card
  · have hdual := curvePointIncidences_dual_kovari_sos_turan d P 𝒞 h𝒞
    have hmul := mul_sqrt_le_two_thirds_of_sq_le (Nat.cast_nonneg 𝒞.card)
      (Nat.cast_nonneg P.card) (by exact_mod_cast hsq₂)
    have hterm1 : (d : ℝ) * (𝒞.card : ℝ) * (P.card : ℝ) ^ (1 / 2 : ℝ) ≤
        (d : ℝ) * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hmul.trans_eq (mul_comm _ _))
        (Nat.cast_nonneg d)
    have hle_sum : (curvePointIncidences P 𝒞 : ℝ) ≤ ((d : ℝ) + 1) *
        ((P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) + (P.card : ℝ) +
          (𝒞.card : ℝ)) := by
      have h_extra : (0 : ℝ) ≤ (d : ℝ) * ((P.card : ℝ) + (𝒞.card : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg d) (by positivity)
      linarith
    have hcoeff : (d : ℝ) + 1 ≤ C := by
      have : 0 ≤ 2 * Real.sqrt ((M : ℝ) - 1) * C₁ * Real.sqrt (18 * (K_c : ℝ)) +
          (K_c : ℝ) + (d : ℝ) + Real.sqrt ((M : ℝ) - 1) := by positivity
      linarith
    exact hle_sum.trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))
  have h𝒞_lt : (𝒞.card : ℝ) < (P.card : ℝ) ^ 2 := by exact_mod_cast (not_le.mp hsq₁)
  have hP_lt : (P.card : ℝ) < (𝒞.card : ℝ) ^ 2 := by exact_mod_cast (not_le.mp hsq₂)
  let r_ratio : ℝ := (P.card : ℝ) ^ 2 / (𝒞.card : ℝ)
  have h𝒞_pos_r : (0 : ℝ) < (𝒞.card : ℝ) := by exact_mod_cast h𝒞_pos
  have hr_gt1 : 1 < r_ratio := (one_lt_div h𝒞_pos_r).mpr h𝒞_lt
  let D : ℕ := Nat.floor (r_ratio ^ (1 / 3 : ℝ))
  have hD_r_ge1 : 1 ≤ r_ratio ^ (1 / 3 : ℝ) := Real.one_le_rpow hr_gt1.le (by norm_num)
  have hD : 1 ≤ D := Nat.le_floor (by exact_mod_cast hD_r_ge1)
  have hD_le_r : (D : ℝ) ≤ r_ratio ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hr_lt_D1 : r_ratio ^ (1 / 3 : ℝ) < (D : ℝ) + 1 := Nat.lt_floor_add_one _
  have hD_cubed : (D : ℝ) ^ 3 * (𝒞.card : ℝ) ≤ (P.card : ℝ) ^ 2 := by
    have hD3 : (D : ℝ) ^ 3 ≤ r_ratio :=
      (pow_le_pow_left₀ (Nat.cast_nonneg D) hD_le_r 3).trans_eq
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num)
    rwa [← le_div_iff₀ h𝒞_pos_r]
  have hD_ub : (D : ℝ) * (𝒞.card : ℝ) ≤
      (P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by positivity) ?_
    calc
      ((D : ℝ) * (𝒞.card : ℝ)) ^ 3 = ((D : ℝ) ^ 3 * (𝒞.card : ℝ)) * (𝒞.card : ℝ) ^ 2 := by ring
      _ ≤ (P.card : ℝ) ^ 2 * (𝒞.card : ℝ) ^ 2 := by gcongr
      _ = ((P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by
        rw [mul_pow, rpow_two_thirds_pow_three (Nat.cast_nonneg _),
          rpow_two_thirds_pow_three (Nat.cast_nonneg _)]
  have hD_lb : (P.card : ℝ) ^ 2 ≤ 8 * (D : ℝ) ^ 3 * (𝒞.card : ℝ) := by
    have h1D : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have hr_le_8D3 : r_ratio ≤ 8 * (D : ℝ) ^ 3 := by
      calc
        r_ratio = (r_ratio ^ (1 / 3 : ℝ)) ^ 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (2 * (D : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
        _ = 8 * (D : ℝ) ^ 3 := by ring
    rwa [div_le_iff₀ h𝒞_pos_r] at hr_le_8D3
  obtain ⟨Q, hQ_ne, hQ_deg, hcomp_card, hcell_pt⟩ := hpart P D hD
  classical
  let P_cell := P.filter fun p ↦ MvPolynomial.eval p Q ≠ 0
  let P_alg := P.filter fun p ↦ MvPolynomial.eval p Q = 0
  have hP_union : P = P_cell ∪ P_alg := by
    ext p; simp only [P_cell, P_alg, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hp ↦ if h0 : MvPolynomial.eval p Q = 0 then Or.inr ⟨hp, h0⟩ else Or.inl ⟨hp, h0⟩,
      fun h ↦ h.elim And.left And.left⟩
  have hsplit_P : curvePointIncidences P 𝒞 ≤
      curvePointIncidences P_cell 𝒞 + curvePointIncidences P_alg 𝒞 := by
    rw [hP_union]; exact curvePointIncidences_union_left_le P_cell P_alg 𝒞
  have hcell_bound := pach_sharir_middle_cell_bound hD hM hC₁ P 𝒞 h𝒞 hfree Q hQ_deg
    hcomp_card hcell_pt hD_lb hD_ub
  have halg_bound := pach_sharir_middle_alg_bound P P_alg
    (Finset.card_le_card (Finset.filter_subset _ _)) 𝒞 h𝒞 hQ_ne hQ_deg
    (fun _ hp ↦ (Finset.mem_filter.mp hp).2) hP_lt.le h𝒞_pos hD_ub hD_cubed
  have hsplit_real : (curvePointIncidences P 𝒞 : ℝ) ≤
      (curvePointIncidences P_cell 𝒞 : ℝ) + (curvePointIncidences P_alg 𝒞 : ℝ) := by
    exact_mod_cast hsplit_P
  have hcoeff_cell :
      2 * Real.sqrt ((M : ℝ) - 1) * C₁ * Real.sqrt (18 * (K_c : ℝ)) + (K_c : ℝ) + 2 * (d : ℝ) ≤
        C := by
    have : (0 : ℝ) ≤ Real.sqrt ((M : ℝ) - 1) + 1 := by positivity
    linarith
  have hprod_le :
      (2 * Real.sqrt ((M : ℝ) - 1) * C₁ * Real.sqrt (18 * (K_c : ℝ)) + (K_c : ℝ) +
          2 * (d : ℝ)) * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ)) ≤
        C * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_right hcoeff_cell hrpow_nn
  have hP1 : (P.card : ℝ) ≤ C * (P.card : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) hC_ge1
  have hC_nn : (0 : ℝ) ≤ C * (𝒞.card : ℝ) :=
    mul_nonneg (by linarith) (Nat.cast_nonneg _)
  linarith

end PachSharirIrreducible

end PaperLib.PlanarIncidence.PolynomialPartitionCore
