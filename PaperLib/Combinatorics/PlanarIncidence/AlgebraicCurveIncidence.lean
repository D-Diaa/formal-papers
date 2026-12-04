module

public import PaperLib.Meta.Megatheorem
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Nullstellensatz

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection
import PaperLib.Combinatorics.SimpleGraph.PlanarIncidence.PachSharirReal
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Point–Curve Incidences on Algebraic Plane Curves

Develops the combinatorial and algebro-geometric framework for incidences between finite point sets
and finite families of affine algebraic plane curves of bounded degree, establishing unconditional
Bézout, Kővári–Sós–Turán, Elekes, and Pach–Sharir real plane-curve bounds under standard Lean
axioms alongside the published Sheffer–Szabó–Zahl complex plane-curve pillar and their
heavy/light and real-point reductions to general (possibly reducible) plane curves.

## Main declarations

- **Bipartite incidence and plane-curve carriers**: `PlanarIncidence.curveIncidences`,
  `PlanarIncidence.curveIncidences_def`, `PlanarIncidence.curveIncidences_empty_left`,
  `PlanarIncidence.curveIncidences_empty_right`, `PlanarIncidence.curveIncidences_singleton_left`,
  `PlanarIncidence.curveIncidences_singleton_right`,
  `PlanarIncidence.curveIncidences_eq_sum_points`,
  `PlanarIncidence.curveIncidences_eq_sum_curves`, `PlanarIncidence.curveIncidences_mono`,
  `PlanarIncidence.curveIncidences_union_left_le`,
  `PlanarIncidence.curveIncidences_union_right_le`,
  `PlanarIncidence.curveIncidences_le_card_mul_card`,
  `PlanarIncidence.HasCompleteBipartiteIncidences`,
  `PlanarIncidence.hasCompleteBipartiteIncidences_def`,
  `PlanarIncidence.hasCompleteBipartiteIncidences_iff`,
  `PlanarIncidence.HasCompleteBipartiteIncidences.mono`,
  `PlanarIncidence.HasCompleteBipartiteIncidences.mono_params`,
  `PlanarIncidence.IsIrreduciblePlaneCurveDegLe`,
  `PlanarIncidence.isIrreduciblePlaneCurveDegLe_def`,
  `PlanarIncidence.isIrreduciblePlaneCurveDegLe_iff`,
  `PlanarIncidence.IsIrreduciblePlaneCurveDegLe.mono_deg`,
  `PlanarIncidence.IsPlaneCurveDegLe`, `PlanarIncidence.isPlaneCurveDegLe_def`,
  `PlanarIncidence.isPlaneCurveDegLe_iff`, `PlanarIncidence.IsPlaneCurveDegLe.mono_deg`,
  `PlanarIncidence.IsIrreduciblePlaneCurveDegLe.isPlaneCurveDegLe`.
- **Unmarked theorems under standard Lean axioms**:
  `PlanarIncidence.not_isPlaneCurveDegLe_zero`,
  `PlanarIncidence.curveIncidences_eq_zero_of_deg_zero`,
  `PlanarIncidence.curveIncidences_le_card_curves_of_le_one`,
  `PlanarIncidence.not_hasCompleteBipartiteIncidences_of_irreducible_curves`,
  `PlanarIncidence.curveIncidences_le_kovari_sos_turan`,
  `PlanarIncidence.exists_reducible_deg_two_quadratic_incidences_without_K2M_free`,
  `PlanarIncidence.exists_elekes_line_incidences_lower_bound`,
  `PlanarIncidence.pach_sharir_real_irr_curve_incidences`,
  `PlanarIncidence.pach_sharir_real_curve_incidences`,
  `PlanarIncidence.pach_sharir_real_pts_complex_curve_incidences`.
- **Published external incidence pillar (`megatheorem`)**:
  `PlanarIncidence.sheffer_szabo_zahl_complex_irr_curve_incidences`.
- **General complex plane-curve corollary (`@[megatheorem_corollary]`)**:
  `PlanarIncidence.sheffer_szabo_zahl_complex_curve_incidences`.
-/

public section

namespace PlanarIncidence

/-! ### 1. Universe-Polymorphic Incidence Counting and Algebraic Plane-Curve Carriers -/

section IncidenceAPI

/-- Number of incidences `|{(p, C) ∈ P ×ˢ 𝒞 | p ∈ C}|` between a finite point set `P` and a finite
family `𝒞` of subsets of `α`. -/
noncomputable def curveIncidences {α : Type*} (P : Finset α) (𝒞 : Finset (Set α)) : ℕ :=
  let _ := Classical.decPred fun pc : α × Set α ↦ pc.1 ∈ pc.2
  ((P ×ˢ 𝒞).filter fun pc ↦ pc.1 ∈ pc.2).card

/-- Definitional expansion of `PlanarIncidence.curveIncidences` under any `DecidablePred` instance
on membership pairs. -/
theorem curveIncidences_def {α : Type*} (P : Finset α) (𝒞 : Finset (Set α))
    [DecidablePred fun pc : α × Set α ↦ pc.1 ∈ pc.2] :
    curveIncidences P 𝒞 = ((P ×ˢ 𝒞).filter fun pc ↦ pc.1 ∈ pc.2).card := by
  unfold curveIncidences
  congr 1
  ext pc
  simp

@[simp, grind =]
theorem curveIncidences_empty_left {α : Type*} (𝒞 : Finset (Set α)) :
    curveIncidences (∅ : Finset α) 𝒞 = 0 := by
  classical simp [curveIncidences_def]

@[simp, grind =]
theorem curveIncidences_empty_right {α : Type*} (P : Finset α) :
    curveIncidences P (∅ : Finset (Set α)) = 0 := by
  classical simp [curveIncidences_def]

/-- Fiber-sum expansion of `curveIncidences` summing point degrees over `p ∈ P`. -/
theorem curveIncidences_eq_sum_points {α : Type*} (P : Finset α) (𝒞 : Finset (Set α))
    [∀ p : α, DecidablePred fun C : Set α ↦ p ∈ C] :
    curveIncidences P 𝒞 = ∑ p ∈ P, (𝒞.filter fun C ↦ p ∈ C).card := by
  classical
  rw [curveIncidences_def, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Finset.card_filter]

/-- Fiber-sum expansion of `curveIncidences` summing curve sizes over `C ∈ 𝒞`. -/
theorem curveIncidences_eq_sum_curves {α : Type*} (P : Finset α) (𝒞 : Finset (Set α))
    [∀ C : Set α, DecidablePred fun p : α ↦ p ∈ C] :
    curveIncidences P 𝒞 = ∑ C ∈ 𝒞, (P.filter fun p ↦ p ∈ C).card := by
  classical
  rw [curveIncidences_def, Finset.card_filter, Finset.sum_product_right]
  exact Finset.sum_congr rfl fun C _ ↦ by rw [Finset.card_filter]

@[simp, grind =]
theorem curveIncidences_singleton_left {α : Type*} (p : α) (𝒞 : Finset (Set α))
    [DecidablePred fun C : Set α ↦ p ∈ C] :
    curveIncidences {p} 𝒞 = (𝒞.filter fun C ↦ p ∈ C).card := by
  classical
  rw [curveIncidences_eq_sum_points, Finset.sum_singleton]
  congr 1; ext C; simp

@[simp, grind =]
theorem curveIncidences_singleton_right {α : Type*} (P : Finset α) (C : Set α)
    [DecidablePred fun p : α ↦ p ∈ C] :
    curveIncidences P {C} = (P.filter fun p ↦ p ∈ C).card := by
  classical
  rw [curveIncidences_eq_sum_curves, Finset.sum_singleton]
  congr 1; ext p; simp

/-- Monotonicity of `curveIncidences` in both finite arguments. -/
theorem curveIncidences_mono {α : Type*} {P₁ P₂ : Finset α} {𝒞₁ 𝒞₂ : Finset (Set α)}
    (hP : P₁ ⊆ P₂) (h𝒞 : 𝒞₁ ⊆ 𝒞₂) :
    curveIncidences P₁ 𝒞₁ ≤ curveIncidences P₂ 𝒞₂ := by
  classical
  rw [curveIncidences_def, curveIncidences_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hP h𝒞))

/-- Subadditivity of `curveIncidences` under finite unions on the point side. -/
theorem curveIncidences_union_left_le {α : Type*} [DecidableEq α] (P₁ P₂ : Finset α)
    (𝒞 : Finset (Set α)) :
    curveIncidences (P₁ ∪ P₂) 𝒞 ≤ curveIncidences P₁ 𝒞 + curveIncidences P₂ 𝒞 := by
  classical
  rw [curveIncidences_eq_sum_curves, curveIncidences_eq_sum_curves,
    curveIncidences_eq_sum_curves, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun C _ ↦ by rw [Finset.filter_union]; exact Finset.card_union_le _ _

/-- Subadditivity of `curveIncidences` under finite unions on the curve side. -/
theorem curveIncidences_union_right_le {α : Type*} [DecidableEq (Set α)] (P : Finset α)
    (𝒞₁ 𝒞₂ : Finset (Set α)) :
    curveIncidences P (𝒞₁ ∪ 𝒞₂) ≤ curveIncidences P 𝒞₁ + curveIncidences P 𝒞₂ := by
  classical
  rw [curveIncidences_eq_sum_points, curveIncidences_eq_sum_points,
    curveIncidences_eq_sum_points, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ ↦ by rw [Finset.filter_union]; exact Finset.card_union_le _ _

/-- Trivial product upper bound `I(P, 𝒞) ≤ |P| · |𝒞|`. -/
theorem curveIncidences_le_card_mul_card {α : Type*} (P : Finset α) (𝒞 : Finset (Set α)) :
    curveIncidences P 𝒞 ≤ P.card * 𝒞.card := by
  classical
  rw [curveIncidences_def, ← Finset.card_product]
  exact Finset.card_filter_le _ _

/-- Existence of a complete bipartite incidence configuration `K_{s, t}` in `P × 𝒞`: there exist
subsets `A ⊆ P` of cardinality `s` and `B ⊆ 𝒞` of cardinality `t` with `p ∈ C` for all `p ∈ A`
and `C ∈ B`. -/
def HasCompleteBipartiteIncidences {α : Type*} (P : Finset α) (𝒞 : Finset (Set α))
    (s t : ℕ) : Prop :=
  ∃ (A : Finset α) (B : Finset (Set α)),
    A ⊆ P ∧ B ⊆ 𝒞 ∧ A.card = s ∧ B.card = t ∧ ∀ p ∈ A, ∀ C ∈ B, p ∈ C

/-- Definitional expansion of `PlanarIncidence.HasCompleteBipartiteIncidences`. -/
theorem hasCompleteBipartiteIncidences_def {α : Type*} (P : Finset α) (𝒞 : Finset (Set α))
    (s t : ℕ) :
    HasCompleteBipartiteIncidences P 𝒞 s t ↔
      ∃ (A : Finset α) (B : Finset (Set α)),
        A ⊆ P ∧ B ⊆ 𝒞 ∧ A.card = s ∧ B.card = t ∧ ∀ p ∈ A, ∀ C ∈ B, p ∈ C :=
  Iff.rfl

@[simp, grind =]
theorem hasCompleteBipartiteIncidences_iff {α : Type*} {P : Finset α} {𝒞 : Finset (Set α)}
    {s t : ℕ} :
    HasCompleteBipartiteIncidences P 𝒞 s t ↔
      ∃ (A : Finset α) (B : Finset (Set α)),
        A ⊆ P ∧ B ⊆ 𝒞 ∧ A.card = s ∧ B.card = t ∧ ∀ p ∈ A, ∀ C ∈ B, p ∈ C :=
  Iff.rfl

/-- Upward set monotonicity of `HasCompleteBipartiteIncidences`. -/
theorem HasCompleteBipartiteIncidences.mono {α : Type*} {P₁ P₂ : Finset α}
    {𝒞₁ 𝒞₂ : Finset (Set α)} {s t : ℕ} (h : HasCompleteBipartiteIncidences P₁ 𝒞₁ s t)
    (hP : P₁ ⊆ P₂) (h𝒞 : 𝒞₁ ⊆ 𝒞₂) :
    HasCompleteBipartiteIncidences P₂ 𝒞₂ s t := by
  rcases h with ⟨A, B, hAP, hB𝒞, hAs, hBt, hinc⟩
  exact ⟨A, B, hAP.trans hP, hB𝒞.trans h𝒞, hAs, hBt, hinc⟩

/-- Downward parameter monotonicity of `HasCompleteBipartiteIncidences`: a `K_{s₂, t₂}`
subconfiguration contains a `K_{s₁, t₁}` subconfiguration whenever `s₁ ≤ s₂` and `t₁ ≤ t₂`. -/
theorem HasCompleteBipartiteIncidences.mono_params {α : Type*} {P : Finset α}
    {𝒞 : Finset (Set α)} {s₁ s₂ t₁ t₂ : ℕ}
    (h : HasCompleteBipartiteIncidences P 𝒞 s₂ t₂) (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂) :
    HasCompleteBipartiteIncidences P 𝒞 s₁ t₁ := by
  rcases h with ⟨A, B, hAP, hB𝒞, hAs, hBt, hinc⟩
  obtain ⟨A', hA'A, hA's⟩ := Finset.exists_subset_card_eq (hAs ▸ hs)
  obtain ⟨B', hB'B, hB't⟩ := Finset.exists_subset_card_eq (hBt ▸ ht)
  exact ⟨A', B', hA'A.trans hAP, hB'B.trans hB𝒞, hA's, hB't,
    fun p hp C hC ↦ hinc p (hA'A hp) C (hB'B hC)⟩

/-- Predicate asserting that `C ⊆ K²` is the affine zero locus of an irreducible bivariate
polynomial `g ∈ K[X₀, X₁]` of total degree at most `d`. -/
def IsIrreduciblePlaneCurveDegLe (K : Type*) [Field K] (d : ℕ) (C : Set (Fin 2 → K)) : Prop :=
  ∃ g : MvPolynomial (Fin 2) K,
    Irreducible g ∧ g.totalDegree ≤ d ∧ C = MvPolynomial.zeroLocus K (Ideal.span {g})

/-- Definitional expansion of `PlanarIncidence.IsIrreduciblePlaneCurveDegLe`. -/
theorem isIrreduciblePlaneCurveDegLe_def (K : Type*) [Field K] (d : ℕ) (C : Set (Fin 2 → K)) :
    IsIrreduciblePlaneCurveDegLe K d C ↔
      ∃ g : MvPolynomial (Fin 2) K,
        Irreducible g ∧ g.totalDegree ≤ d ∧ C = MvPolynomial.zeroLocus K (Ideal.span {g}) :=
  Iff.rfl

@[simp, grind =]
theorem isIrreduciblePlaneCurveDegLe_iff {K : Type*} [Field K] {d : ℕ} {C : Set (Fin 2 → K)} :
    IsIrreduciblePlaneCurveDegLe K d C ↔
      ∃ g : MvPolynomial (Fin 2) K,
        Irreducible g ∧ g.totalDegree ≤ d ∧ C = MvPolynomial.zeroLocus K (Ideal.span {g}) :=
  Iff.rfl

/-- Degree monotonicity for `IsIrreduciblePlaneCurveDegLe`. -/
theorem IsIrreduciblePlaneCurveDegLe.mono_deg {K : Type*} [Field K] {d₁ d₂ : ℕ}
    {C : Set (Fin 2 → K)} (h : IsIrreduciblePlaneCurveDegLe K d₁ C) (hd : d₁ ≤ d₂) :
    IsIrreduciblePlaneCurveDegLe K d₂ C := by
  rcases h with ⟨g, hgirr, hgdeg, rfl⟩
  exact ⟨g, hgirr, hgdeg.trans hd, rfl⟩

/-- Predicate asserting that `C ⊆ K²` is the affine zero locus of a non-constant bivariate
polynomial `g ∈ K[X₀, X₁] \ K` of total degree at most `d`. -/
def IsPlaneCurveDegLe (K : Type*) [Field K] (d : ℕ) (C : Set (Fin 2 → K)) : Prop :=
  ∃ g : MvPolynomial (Fin 2) K,
    g ∉ Set.range MvPolynomial.C ∧ g.totalDegree ≤ d ∧
      C = MvPolynomial.zeroLocus K (Ideal.span {g})

/-- Definitional expansion of `PlanarIncidence.IsPlaneCurveDegLe`. -/
theorem isPlaneCurveDegLe_def (K : Type*) [Field K] (d : ℕ) (C : Set (Fin 2 → K)) :
    IsPlaneCurveDegLe K d C ↔
      ∃ g : MvPolynomial (Fin 2) K,
        g ∉ Set.range MvPolynomial.C ∧ g.totalDegree ≤ d ∧
          C = MvPolynomial.zeroLocus K (Ideal.span {g}) :=
  Iff.rfl

@[simp, grind =]
theorem isPlaneCurveDegLe_iff {K : Type*} [Field K] {d : ℕ} {C : Set (Fin 2 → K)} :
    IsPlaneCurveDegLe K d C ↔
      ∃ g : MvPolynomial (Fin 2) K,
        g ∉ Set.range MvPolynomial.C ∧ g.totalDegree ≤ d ∧
          C = MvPolynomial.zeroLocus K (Ideal.span {g}) :=
  Iff.rfl

/-- Degree monotonicity for `IsPlaneCurveDegLe`. -/
theorem IsPlaneCurveDegLe.mono_deg {K : Type*} [Field K] {d₁ d₂ : ℕ} {C : Set (Fin 2 → K)}
    (h : IsPlaneCurveDegLe K d₁ C) (hd : d₁ ≤ d₂) :
    IsPlaneCurveDegLe K d₂ C := by
  rcases h with ⟨g, hgnonconst, hgdeg, rfl⟩
  exact ⟨g, hgnonconst, hgdeg.trans hd, rfl⟩

/-- Every irreducible plane curve of degree at most `d` is in particular a non-constant plane
curve of degree at most `d`. -/
theorem IsIrreduciblePlaneCurveDegLe.isPlaneCurveDegLe {K : Type*} [Field K] {d : ℕ}
    {C : Set (Fin 2 → K)} (h : IsIrreduciblePlaneCurveDegLe K d C) :
    IsPlaneCurveDegLe K d C := by
  rcases h with ⟨g, hgirr, hgdeg, rfl⟩
  refine ⟨g, ?_, hgdeg, rfl⟩
  rintro ⟨c, rfl⟩
  rcases eq_or_ne c 0 with rfl | hc
  · exact hgirr.ne_zero (map_zero _)
  · exact hgirr.not_isUnit ((IsUnit.mk0 c hc).map MvPolynomial.C)

end IncidenceAPI

/-! ### 2. Unmarked Theorems Under Standard Lean Axioms: Bézout, KST, and Sharpness -/

section StandardAxiomResults

private lemma mem_zeroLocus_span_singleton {K : Type*} [Field K] (g : MvPolynomial (Fin 2) K)
    (x : Fin 2 → K) :
    x ∈ MvPolynomial.zeroLocus K (Ideal.span {g}) ↔ MvPolynomial.eval x g = 0 := by
  rw [MvPolynomial.zeroLocus_span]
  simp [MvPolynomial.aeval_eq_eval]

/-- No subset of `K²` is a non-constant plane curve of degree `≤ 0`. -/
theorem not_isPlaneCurveDegLe_zero (K : Type*) [Field K] (C : Set (Fin 2 → K)) :
    ¬ IsPlaneCurveDegLe K 0 C := by
  rintro ⟨g, hgC, hdeg, -⟩
  exact hgC ⟨g.coeff 0,
    (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg)).symm⟩

/-- Base case `d = 0`: any finite family of plane curves of degree `≤ 0` is empty and has zero
incidences with every finite point set. -/
theorem curveIncidences_eq_zero_of_deg_zero {K : Type*} [Field K] (P : Finset (Fin 2 → K))
    (𝒞 : Finset (Set (Fin 2 → K))) (h𝒞 : ∀ γ ∈ 𝒞, IsPlaneCurveDegLe K 0 γ) :
    curveIncidences P 𝒞 = 0 := by
  have h𝒞_empty : 𝒞 = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun γ hγ ↦ not_isPlaneCurveDegLe_zero K γ (h𝒞 γ hγ)
  rw [h𝒞_empty, curveIncidences_empty_right]

/-- Base case `M ≤ 1`: if `(P, 𝒞)` avoids `K_{2, M}` with `M ≤ 1`, then `I(P, 𝒞) ≤ |𝒞|`. -/
theorem curveIncidences_le_card_curves_of_le_one {α : Type*} (P : Finset α) (𝒞 : Finset (Set α))
    {M : ℕ} (hM : M ≤ 1) (hfree : ¬ HasCompleteBipartiteIncidences P 𝒞 2 M) :
    curveIncidences P 𝒞 ≤ 𝒞.card := by
  classical
  rcases (show M = 0 ∨ M = 1 by omega) with rfl | rfl
  · have hP_le : P.card ≤ 1 := by
      by_contra hlt
      obtain ⟨A, hAP, hA2⟩ := Finset.exists_subset_card_eq (show 2 ≤ P.card by omega)
      exact hfree ⟨A, ∅, hAP, Finset.empty_subset _, hA2, Finset.card_empty, by simp⟩
    exact (curveIncidences_le_card_mul_card P 𝒞).trans (by nlinarith)
  · rw [curveIncidences_eq_sum_curves]
    calc
      ∑ C ∈ 𝒞, (P.filter fun p ↦ p ∈ C).card ≤ ∑ _C ∈ 𝒞, 1 := by
        refine Finset.sum_le_sum fun C hC ↦ ?_
        by_contra hgt
        obtain ⟨A, hAF, hA2⟩ := Finset.exists_subset_card_eq
          (show 2 ≤ (P.filter fun p ↦ p ∈ C).card by omega)
        refine hfree ⟨A, {C}, hAF.trans (Finset.filter_subset _ _),
          Finset.singleton_subset_iff.mpr hC, hA2, Finset.card_singleton C, ?_⟩
        intro p hp C' hC'
        rw [Finset.mem_singleton.mp hC']
        exact (Finset.mem_filter.mp (hAF hp)).2
      _ = 𝒞.card := by simp

/-- **Bézout automatic `K_{d²+1, 2}`-freeness for irreducible plane curves.** Over any field `K`,
if every curve in `𝒞` is defined by an irreducible polynomial of degree at most `d`, then no two
distinct curves in `𝒞` can share `d² + 1` points of `P`. -/
theorem not_hasCompleteBipartiteIncidences_of_irreducible_curves {K : Type*} [Field K]
    (d : ℕ) (P : Finset (Fin 2 → K)) (𝒞 : Finset (Set (Fin 2 → K)))
    (h𝒞 : ∀ γ ∈ 𝒞, IsIrreduciblePlaneCurveDegLe K d γ) :
    ¬ HasCompleteBipartiteIncidences P 𝒞 (d ^ 2 + 1) 2 := by
  rintro ⟨A, B, -, hB𝒞, hAcard, hBcard, hinc⟩
  obtain ⟨γ₁, γ₂, hγ_ne, rfl⟩ := Finset.card_eq_two.mp hBcard
  obtain ⟨g₁, hg₁_irr, hg₁_deg, hγ₁_eq⟩ := h𝒞 γ₁ (hB𝒞 (by simp))
  obtain ⟨g₂, hg₂_irr, hg₂_deg, hγ₂_eq⟩ := h𝒞 γ₂ (hB𝒞 (by simp))
  have hrel : IsRelPrime g₁ g₂ := by
    intro w hw₁ hw₂
    by_contra hwnu
    have hassoc₁ : Associated w g₁ := by
      rcases hw₁ with ⟨u₁, rfl⟩
      exact associated_mul_unit_right w u₁ ((hg₁_irr.isUnit_or_isUnit rfl).resolve_left hwnu)
    have hassoc₂ : Associated w g₂ := by
      rcases hw₂ with ⟨u₂, rfl⟩
      exact associated_mul_unit_right w u₂ ((hg₂_irr.isUnit_or_isUnit rfl).resolve_left hwnu)
    have hspan : Ideal.span ({g₁} : Set (MvPolynomial (Fin 2) K)) = Ideal.span {g₂} :=
      Ideal.span_singleton_eq_span_singleton.mpr (hassoc₁.symm.trans hassoc₂)
    exact hγ_ne (by rw [hγ₁_eq, hγ₂_eq, hspan])
  have hfin := MvPolynomial.IsRelPrime.finite_commonAffineZeros K hrel
  have hnatCard := MvPolynomial.IsRelPrime.natCard_commonAffineZeros_le K hrel
  have hsub : (A : Set (Fin 2 → K)) ⊆ {x : Fin 2 → K |
      MvPolynomial.aeval x g₁ = 0 ∧ MvPolynomial.aeval x g₂ = 0} := by
    intro x hxA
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

/-- **Kővári–Sós–Turán `K_{2, M}` incidence bound.** For any finite point set `P : Finset α`,
finite set family `𝒞 : Finset (Set α)`, and integer `M ≥ 1`, if `(P, 𝒞)` contains no `K_{2, M}`,
then `I(P, 𝒞) ≤ √(M - 1) · |P| · |𝒞|^{1/2} + |𝒞|`. -/
theorem curveIncidences_le_kovari_sos_turan {α : Type*} (P : Finset α) (𝒞 : Finset (Set α))
    {M : ℕ} (hM : 1 ≤ M) (hfree : ¬ HasCompleteBipartiteIncidences P 𝒞 2 M) :
    (curveIncidences P 𝒞 : ℝ) ≤
      Real.sqrt (M - 1 : ℝ) * (P.card : ℝ) * (𝒞.card : ℝ) ^ (1 / 2 : ℝ) + (𝒞.card : ℝ) := by
  classical
  let deg : Set α → ℕ := fun C ↦ (P.filter fun p ↦ p ∈ C).card
  set S : ℕ := ∑ C ∈ 𝒞, (deg C - 1)
  have hI_le : curveIncidences P 𝒞 ≤ S + 𝒞.card := by
    rw [curveIncidences_eq_sum_curves]
    calc
      ∑ C ∈ 𝒞, deg C ≤ ∑ C ∈ 𝒞, ((deg C - 1) + 1) :=
        Finset.sum_le_sum fun C _ ↦ by omega
      _ = S + 𝒞.card := by rw [Finset.sum_add_distrib]; simp [S]
  have hcs : S ^ 2 ≤ 𝒞.card * ∑ C ∈ 𝒞, deg C * (deg C - 1) := by
    calc
      S ^ 2 ≤ 𝒞.card * ∑ C ∈ 𝒞, (deg C - 1) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ 𝒞.card * ∑ C ∈ 𝒞, deg C * (deg C - 1) :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum fun C _ ↦ by
          rw [sq]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have hpair_eq : ∑ C ∈ 𝒞, deg C * (deg C - 1) =
      ∑ pq ∈ P.offDiag, (𝒞.filter fun C ↦ pq.1 ∈ C ∧ pq.2 ∈ C).card := by
    have hC (C : Set α) : deg C * (deg C - 1) =
        (P.offDiag.filter fun pq ↦ pq.1 ∈ C ∧ pq.2 ∈ C).card := by
      have hcard : deg C * (deg C - 1) = ((P.filter fun p ↦ p ∈ C).offDiag).card := by
        rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
      rw [hcard]
      congr 1; ext ⟨p, q⟩
      simp only [Finset.mem_offDiag, Finset.mem_filter]
      tauto
    simp_rw [hC, Finset.card_filter]
    rw [Finset.sum_comm]
  have hpair_bound : ∀ pq ∈ P.offDiag, (𝒞.filter fun C ↦ pq.1 ∈ C ∧ pq.2 ∈ C).card ≤ M - 1 := by
    intro ⟨p, q⟩ hpq
    rw [Finset.mem_offDiag] at hpq
    rcases hpq with ⟨hpP, hqP, hpq_ne⟩
    dsimp only
    by_contra hgt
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
  have hsum_le : ∑ C ∈ 𝒞, deg C * (deg C - 1) ≤ (M - 1) * P.card ^ 2 := by
    rw [hpair_eq]
    calc
      ∑ pq ∈ P.offDiag, (𝒞.filter fun C ↦ pq.1 ∈ C ∧ pq.2 ∈ C).card
        ≤ ∑ _pq ∈ P.offDiag, (M - 1) := Finset.sum_le_sum hpair_bound
      _ = P.offDiag.card * (M - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ P.card ^ 2 * (M - 1) :=
        Nat.mul_le_mul_right _ (by rw [Finset.offDiag_card, sq]; exact Nat.sub_le _ _)
      _ = (M - 1) * P.card ^ 2 := Nat.mul_comm _ _
  have hS_sq_nat : S ^ 2 ≤ (M - 1) * P.card ^ 2 * 𝒞.card := by
    calc
      S ^ 2 ≤ 𝒞.card * ∑ C ∈ 𝒞, deg C * (deg C - 1) := hcs
      _ ≤ 𝒞.card * ((M - 1) * P.card ^ 2) := Nat.mul_le_mul_left _ hsum_le
      _ = (M - 1) * P.card ^ 2 * 𝒞.card := by ring
  have hS_sq_real : (S : ℝ) ^ 2 ≤ ((M : ℝ) - 1) * (P.card : ℝ) ^ 2 * (𝒞.card : ℝ) := by
    have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hM
    have h1 : (S : ℝ) ^ 2 ≤ ((M - 1 : ℕ) : ℝ) * (P.card : ℝ) ^ 2 * (𝒞.card : ℝ) := by
      exact_mod_cast hS_sq_nat
    rwa [hcast] at h1
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hM)
  have hS_real :
      (S : ℝ) ≤ Real.sqrt ((M : ℝ) - 1) * (P.card : ℝ) * (𝒞.card : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      (S : ℝ) = Real.sqrt ((S : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg S)).symm
      _ ≤ Real.sqrt (((M : ℝ) - 1) * (P.card : ℝ) ^ 2 * (𝒞.card : ℝ)) :=
        Real.sqrt_le_sqrt hS_sq_real
      _ = Real.sqrt (((M : ℝ) - 1) * (P.card : ℝ) ^ 2) * Real.sqrt (𝒞.card : ℝ) :=
        Real.sqrt_mul (mul_nonneg hM_nn (sq_nonneg _)) _
      _ = Real.sqrt ((M : ℝ) - 1) * Real.sqrt ((P.card : ℝ) ^ 2) * Real.sqrt (𝒞.card : ℝ) := by
        rw [Real.sqrt_mul hM_nn]
      _ = Real.sqrt ((M : ℝ) - 1) * (P.card : ℝ) * (𝒞.card : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_sq (Nat.cast_nonneg P.card), ← Real.sqrt_eq_rpow (𝒞.card : ℝ)]
  have hI_real : (curveIncidences P 𝒞 : ℝ) ≤ (S : ℝ) + (𝒞.card : ℝ) := by exact_mod_cast hI_le
  linarith

/-- **Sharpness of `K_{2, M}`-freeness for reducible plane curves.** For every `N ≥ 1`, there exist
`N` points on the vertical axis `x₀ = 0` in `ℝ²` and `N` distinct degree-`2` reducible plane curves
`Z(X₀ (X₁ - j))` realizing all `N²` incidences. -/
theorem exists_reducible_deg_two_quadratic_incidences_without_K2M_free {N : ℕ} (hN : 1 ≤ N) :
    ∃ (P : Finset (Fin 2 → ℝ)) (𝒞 : Finset (Set (Fin 2 → ℝ))),
      P.card = N ∧ 𝒞.card = N ∧
        (∀ γ ∈ 𝒞, IsPlaneCurveDegLe ℝ 2 γ) ∧
        curveIncidences P 𝒞 = N ^ 2 := by
  classical
  let pt : ℕ → (Fin 2 → ℝ) := fun i ↦ ![0, (i : ℝ)]
  let poly : ℕ → MvPolynomial (Fin 2) ℝ :=
    fun j ↦ MvPolynomial.X 0 * (MvPolynomial.X 1 - MvPolynomial.C (j : ℝ))
  let curve : ℕ → Set (Fin 2 → ℝ) := fun j ↦ MvPolynomial.zeroLocus ℝ (Ideal.span {poly j})
  have hpt_inj : Function.Injective pt := fun i₁ i₂ h ↦
    Nat.cast_injective (R := ℝ) (by simpa [pt] using congrFun h 1)
  have hmem_curve (j : ℕ) (x : Fin 2 → ℝ) : x ∈ curve j ↔ x 0 = 0 ∨ x 1 = (j : ℝ) := by
    rw [ mem_zeroLocus_span_singleton]
    simp [poly, sub_eq_zero]
  have hcurve_inj : Function.Injective curve := fun j₁ j₂ h ↦ by
    have hj₁ : ![1, (j₁ : ℝ)] ∈ curve j₁ := (hmem_curve j₁ _).mpr (Or.inr rfl)
    rw [h, hmem_curve] at hj₁
    rcases hj₁ with h10 | heq
    · norm_num at h10
    · exact Nat.cast_injective (R := ℝ) (by simpa using heq)
  let P : Finset (Fin 2 → ℝ) := (Finset.range N).image pt
  let 𝒞 : Finset (Set (Fin 2 → ℝ)) := (Finset.range N).image curve
  have hP_card : P.card = N := by
    rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_range]
  have h𝒞_card : 𝒞.card = N := by
    rw [Finset.card_image_of_injective _ hcurve_inj, Finset.card_range]
  refine ⟨P, 𝒞, hP_card, h𝒞_card, ?_, ?_⟩
  · intro γ hγ
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hγ
    refine ⟨poly j, ?_, ?_, rfl⟩
    · rintro ⟨c, hc⟩
      have h0 : MvPolynomial.eval ![0, 0] (poly j) = c := by
        simpa using congrArg (MvPolynomial.eval ![0, 0]) hc.symm
      have h1 : MvPolynomial.eval ![1, (j : ℝ) + 1] (poly j) = c := by
        simpa using congrArg (MvPolynomial.eval ![1, (j : ℝ) + 1]) hc.symm
      simp [poly] at h0 h1
      linarith
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hX0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
        rw [MvPolynomial.totalDegree_X]
      have hX1 : (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C (j : ℝ)).totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · rw [MvPolynomial.totalDegree_X]
        · rw [MvPolynomial.totalDegree_C]; omega
      omega
  · have _ := hN
    rw [curveIncidences_def]
    have hall : ((P ×ˢ 𝒞).filter fun pc ↦ pc.1 ∈ pc.2) = P ×ˢ 𝒞 := by
      refine Finset.filter_true_of_mem fun ⟨p, γ⟩ hpγ ↦ ?_
      obtain ⟨hp, hγ⟩ := Finset.mem_product.mp hpγ
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hγ
      exact (hmem_curve j (pt i)).mpr (Or.inl rfl)
    rw [hall, Finset.card_product, hP_card, h𝒞_card, sq]

private lemma irreducible_of_totalDegree_eq_one {K : Type*} [Field K]
    {g : MvPolynomial (Fin 2) K} (hg : g.totalDegree = 1) : Irreducible g := by
  have hg0 : g ≠ 0 := fun h0 ↦ by simp [h0] at hg
  refine ⟨fun hu ↦ by
    have := (MvPolynomial.isUnit_iff_totalDegree_eq_zero hg0).mp hu
    omega, fun u v huv ↦ ?_⟩
  have hu0 : u ≠ 0 := left_ne_zero_of_mul (huv ▸ hg0)
  have hv0 : v ≠ 0 := right_ne_zero_of_mul (huv ▸ hg0)
  have hsum : u.totalDegree + v.totalDegree = 1 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain hu0 hv0, ← huv, hg]
  rcases (show u.totalDegree = 0 ∨ v.totalDegree = 0 by omega) with hu_deg | hv_deg
  · exact Or.inl ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hu0).mpr hu_deg)
  · exact Or.inr ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hv0).mpr hv_deg)

/-- **Elekes grid lower bound showing tightness of the `(2/3, 2/3)` exponents.** For every `k ≥ 1`,
there exist `2 k³` points in `ℝ²` and `k³` distinct irreducible affine lines (`d = 1`, hence
`K_{2, 2}`-free) realizing `k⁴` incidences, so
`I(P, 𝒞) ≥ (1 / 2) · |P|^{2/3} · |𝒞|^{2/3}`. -/
theorem exists_elekes_line_incidences_lower_bound {k : ℕ} (hk : 1 ≤ k) :
    ∃ (P : Finset (Fin 2 → ℝ)) (𝒞 : Finset (Set (Fin 2 → ℝ))),
      P.card = 2 * k ^ 3 ∧ 𝒞.card = k ^ 3 ∧
        (∀ γ ∈ 𝒞, IsIrreduciblePlaneCurveDegLe ℝ 1 γ) ∧
        ¬ HasCompleteBipartiteIncidences P 𝒞 2 2 ∧
        k ^ 4 ≤ curveIncidences P 𝒞 ∧
        (1 / 2 : ℝ) * (P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) ≤
          (curveIncidences P 𝒞 : ℝ) := by
  classical
  let pt : ℕ × ℕ → (Fin 2 → ℝ) := fun xy ↦ ![(xy.1 : ℝ), (xy.2 : ℝ)]
  let linePoly : ℕ × ℕ → MvPolynomial (Fin 2) ℝ := fun ab ↦
    MvPolynomial.X 1 - MvPolynomial.C (ab.1 : ℝ) * MvPolynomial.X 0 - MvPolynomial.C (ab.2 : ℝ)
  let lineSet : ℕ × ℕ → Set (Fin 2 → ℝ) :=
    fun ab ↦ MvPolynomial.zeroLocus ℝ (Ideal.span {linePoly ab})
  have hpt_inj : Function.Injective pt := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h ↦ by
    have hx : x₁ = x₂ := Nat.cast_injective (R := ℝ) (by simpa [pt] using congrFun h 0)
    have hy : y₁ = y₂ := Nat.cast_injective (R := ℝ) (by simpa [pt] using congrFun h 1)
    subst hx hy; rfl
  have hmem_line (ab : ℕ × ℕ) (v : Fin 2 → ℝ) :
      v ∈ lineSet ab ↔ v 1 = (ab.1 : ℝ) * v 0 + (ab.2 : ℝ) := by
    rw [mem_zeroLocus_span_singleton]
    simp only [linePoly, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
    constructor <;> intro h <;> linarith
  have hline_inj : Function.Injective lineSet := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    have hb : b₁ = b₂ := by
      have h0 : ![0, (b₁ : ℝ)] ∈ lineSet (a₁, b₁) := (hmem_line _ _).mpr (by simp)
      rw [h, hmem_line] at h0
      exact Nat.cast_injective (R := ℝ) (by simpa using h0)
    subst hb
    have ha : a₁ = a₂ := by
      have h1 : ![1, (a₁ : ℝ) + (b₁ : ℝ)] ∈ lineSet (a₁, b₁) := (hmem_line _ _).mpr (by simp)
      rw [h, hmem_line] at h1
      exact Nat.cast_injective (R := ℝ) (by
        have h1' : (a₁ : ℝ) + (b₁ : ℝ) = (a₂ : ℝ) * 1 + (b₁ : ℝ) := by simpa using h1
        linarith)
    subst ha; rfl
  let P : Finset (Fin 2 → ℝ) := (Finset.range k ×ˢ Finset.range (2 * k ^ 2)).image pt
  let 𝒞 : Finset (Set (Fin 2 → ℝ)) := (Finset.range k ×ˢ Finset.range (k ^ 2)).image lineSet
  have hP_card : P.card = 2 * k ^ 3 := by
    rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_product, Finset.card_range,
      Finset.card_range]
    ring
  have h𝒞_card : 𝒞.card = k ^ 3 := by
    rw [Finset.card_image_of_injective _ hline_inj, Finset.card_product, Finset.card_range,
      Finset.card_range]
    ring
  have h𝒞_irr : ∀ γ ∈ 𝒞, IsIrreduciblePlaneCurveDegLe ℝ 1 γ := by
    intro γ hγ
    obtain ⟨ab, -, rfl⟩ := Finset.mem_image.mp hγ
    have hdeg_le : (linePoly ab).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · rw [MvPolynomial.totalDegree_X]
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
      · rw [MvPolynomial.totalDegree_C]; omega
    have hdeg_eq : (linePoly ab).totalDegree = 1 := by
      refine le_antisymm hdeg_le ?_
      by_contra hlt
      have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
        (show (linePoly ab).totalDegree = 0 by omega)
      have h0 := congrArg (MvPolynomial.eval ![0, 0]) hc
      have h1 := congrArg (MvPolynomial.eval ![0, 1]) hc
      simp [linePoly] at h0 h1
      linarith
    exact ⟨linePoly ab, irreducible_of_totalDegree_eq_one hdeg_eq, hdeg_le, rfl⟩
  have hfree : ¬ HasCompleteBipartiteIncidences P 𝒞 2 2 := by
    simpa using not_hasCompleteBipartiteIncidences_of_irreducible_curves 1 P 𝒞 h𝒞_irr
  have hinc_lb : k ^ 4 ≤ curveIncidences P 𝒞 := by
    rw [curveIncidences_eq_sum_curves]
    have hline_pts (ab : ℕ × ℕ) (hab : ab ∈ Finset.range k ×ˢ Finset.range (k ^ 2)) :
        k ≤ (P.filter fun p ↦ p ∈ lineSet ab).card := by
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      rw [Finset.mem_range] at ha hb
      let φ : ℕ → (Fin 2 → ℝ) := fun x ↦ pt (x, ab.1 * x + ab.2)
      have hφ_inj : Function.Injective φ := fun x₁ x₂ h ↦
        congrArg Prod.fst (hpt_inj h)
      have hφ_sub : (Finset.range k).image φ ⊆ P.filter fun p ↦ p ∈ lineSet ab := by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        rw [Finset.mem_range] at hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(x, ab.1 * x + ab.2),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx, Finset.mem_range.mpr ?_⟩, rfl⟩, ?_⟩
        · have hax : ab.1 * x < k ^ 2 := by
            rw [sq]; exact Nat.mul_lt_mul'' ha hx
          omega
        · rw [hmem_line]
          simp [φ, pt]
      calc
        k = ((Finset.range k).image φ).card := by
          rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_range]
        _ ≤ (P.filter fun p ↦ p ∈ lineSet ab).card := Finset.card_le_card hφ_sub
    calc
      k ^ 4 = 𝒞.card * k := by rw [h𝒞_card]; ring
      _ = ∑ _γ ∈ 𝒞, k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ γ ∈ 𝒞, (P.filter fun p ↦ p ∈ γ).card := by
        refine Finset.sum_le_sum fun γ hγ ↦ ?_
        obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hγ
        exact hline_pts ab hab
  have hrpow_cube : (((k : ℝ) ^ (3 : ℕ)) ^ (2 / 3 : ℝ)) = (k : ℝ) ^ (2 : ℕ) := by
    have hexp : ((3 : ℕ) : ℝ) * (2 / 3 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [← Real.rpow_natCast (k : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg k), hexp,
      Real.rpow_natCast]
  have hP_rpow : (P.card : ℝ) ^ (2 / 3 : ℝ) = (2 : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ 2 := by
    rw [hP_card, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity), hrpow_cube]
  have h𝒞_rpow : (𝒞.card : ℝ) ^ (2 / 3 : ℝ) = (k : ℝ) ^ 2 := by
    rw [h𝒞_card, Nat.cast_pow, hrpow_cube]
  have htwo_le : (1 / 2 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 1 := by
    have hle : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at hle
    linarith
  have hreal_lb :
      (1 / 2 : ℝ) * (P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) ≤
        (curveIncidences P 𝒞 : ℝ) := by
    have _ := hk
    rw [hP_rpow, h𝒞_rpow]
    calc
      (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ) ^ 2) * (k : ℝ) ^ 2
        = ((1 / 2 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ)) * (k : ℝ) ^ 4 := by ring
      _ ≤ 1 * (k : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right htwo_le (by positivity)
      _ = ((k ^ 4 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (curveIncidences P 𝒞 : ℝ) := by exact_mod_cast hinc_lb
  exact ⟨P, 𝒞, hP_card, h𝒞_card, h𝒞_irr, hfree, hinc_lb, hreal_lb⟩

end StandardAxiomResults

/-! ### 3. Published External Incidence Pillars (`megatheorem`) -/

section Megatheorems

/-- **Pach–Sharir real algebraic plane-curve incidence theorem.** For every degree bound `d : ℕ`
and multiplicity bound `M : ℕ`, there exists `C > 0` such that every finite point set
`P ⊆ ℝ²` and finite family `𝒞` of irreducible real algebraic plane curves of degree at most `d`
whose incidence graph contains no `K_{2, M}` satisfies
`I(P, 𝒞) ≤ C · (|P|^{2/3} |𝒞|^{2/3} + |P| + |𝒞|)`.

Published reference: J. Pach and M. Sharir, "Repeated angles in the plane and related problems,"
*J. Combin. Theory Ser. A* 59 (1992), 12–22; J. Pach and M. Sharir, "On the number of incidences
between points and curves," *Combin. Probab. Comput.* (1998). -/
theorem pach_sharir_real_irr_curve_incidences (d M : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Finset (Fin 2 → ℝ)) (𝒞 : Finset (Set (Fin 2 → ℝ))),
        (∀ γ ∈ 𝒞, IsIrreduciblePlaneCurveDegLe ℝ d γ) →
        ¬ HasCompleteBipartiteIncidences P 𝒞 2 M →
        (curveIncidences P 𝒞 : ℝ) ≤
          C * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) +
            (P.card : ℝ) + (𝒞.card : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    PaperLib.PlanarIncidence.pach_sharir_real_irr_curve_incidences_proof d M
  refine ⟨C, hC_pos, fun P 𝒞 h𝒞 hfree ↦ ?_⟩
  let _ := Classical.decPred fun pc : (Fin 2 → ℝ) × Set (Fin 2 → ℝ) ↦ pc.1 ∈ pc.2
  rw [curveIncidences_def]
  exact hC P 𝒞 (fun γ hγ ↦ isIrreduciblePlaneCurveDegLe_iff.mp (h𝒞 γ hγ))
    (fun h ↦ hfree (hasCompleteBipartiteIncidences_iff.mpr h))

/-- **Sheffer–Szabó–Zahl complex algebraic plane-curve incidence theorem.** For every degree bound
`d : ℕ`, multiplicity bound `M : ℕ`, and `ε > 0`, there exists `C > 0` such that every finite
point set `P ⊆ ℂ²` and finite family `𝒞` of irreducible complex algebraic plane curves of degree
at most `d` whose incidence graph contains no `K_{2, M}` satisfies
`I(P, 𝒞) ≤ C · (|P|^{2/3 + ε} |𝒞|^{2/3} + |P| + |𝒞|)`.

Published reference: A. Sheffer, E. Szabó, and J. Zahl, "Point-curve incidences in the complex
plane," *Combinatorica* (2018). -/
megatheorem sheffer_szabo_zahl_complex_irr_curve_incidences
    (d M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Finset (Fin 2 → ℂ)) (𝒞 : Finset (Set (Fin 2 → ℂ))),
        (∀ γ ∈ 𝒞, IsIrreduciblePlaneCurveDegLe ℂ d γ) →
        ¬ HasCompleteBipartiteIncidences P 𝒞 2 M →
        (curveIncidences P 𝒞 : ℝ) ≤
          C * ((P.card : ℝ) ^ (2 / 3 + ε) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) +
            (P.card : ℝ) + (𝒞.card : ℝ))

end Megatheorems

/-! ### 4. Heavy/Light Component Reduction and Real-Point Corollaries -/

section Corollaries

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
  · obtain ⟨u, hu⟩ := h
    rw [zero_mul] at hu; subst hu; rfl
  · obtain ⟨u, rfl⟩ := h
    have hu0 : (u : MvPolynomial (Fin 2) K) ≠ 0 := u.ne_zero
    rw [MvPolynomial.totalDegree_mul_of_isDomain hf0 hu0,
      (MvPolynomial.isUnit_iff_totalDegree_eq_zero hu0).mp u.isUnit, add_zero]

private lemma exists_irreducible_components_of_isPlaneCurveDegLe {K : Type*} [Field K] {d : ℕ}
    {C : Set (Fin 2 → K)} (hC : IsPlaneCurveDegLe K d C) :
    ∃ comp : Finset (Set (Fin 2 → K)),
      comp.card ≤ d ∧
        (∀ γ ∈ comp, γ ⊆ C ∧ IsIrreduciblePlaneCurveDegLe K d γ) ∧
        ∀ x ∈ C, ∃ γ ∈ comp, x ∈ γ := by
  classical
  rcases hC with ⟨g, hnonconst, hdeg_le, hC_eq⟩
  have hg0 : g ≠ 0 := fun h0 ↦ hnonconst ⟨0, by simpa using h0.symm⟩
  let fac : Multiset (MvPolynomial (Fin 2) K) := UniqueFactorizationMonoid.factors g
  let comp : Finset (Set (Fin 2 → K)) :=
    fac.toFinset.image fun u ↦ MvPolynomial.zeroLocus K (Ideal.span {u})
  have hassoc : Associated fac.prod g := UniqueFactorizationMonoid.factors_prod hg0
  have hprod_deg : fac.prod.totalDegree ≤ d :=
    (totalDegree_eq_of_associated hassoc).trans_le hdeg_le
  have hu_irr_ne (u : MvPolynomial (Fin 2) K) (hu : u ∈ fac) :
      Irreducible u ∧ u ≠ 0 ∧ 1 ≤ u.totalDegree := by
    have hirr := UniqueFactorizationMonoid.irreducible_of_factor u hu
    refine ⟨hirr, hirr.ne_zero, ?_⟩
    by_contra h0
    exact hirr.not_isUnit
      ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hirr.ne_zero).mpr (by omega))
  have hsum_deg : (fac.map MvPolynomial.totalDegree).sum ≤ d := by
    rwa [← totalDegree_multiset_prod fun u hu ↦ (hu_irr_ne u hu).2.1]
  have hcard_fac : fac.card ≤ d := by
    calc
      fac.card = (fac.map fun _ ↦ 1).sum := by simp
      _ ≤ (fac.map MvPolynomial.totalDegree).sum :=
        Multiset.sum_map_le_sum_map _ _ fun u hu ↦ (hu_irr_ne u hu).2.2
      _ ≤ d := hsum_deg
  refine ⟨comp, Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans hcard_fac), ?_, ?_⟩
  · intro γ hγ
    obtain ⟨u, hu_fin, rfl⟩ := Finset.mem_image.mp hγ
    have hu := Multiset.mem_toFinset.mp hu_fin
    have hu_dvd : u ∣ g := dvd_trans (Multiset.dvd_prod hu) hassoc.dvd
    refine ⟨fun x hx ↦ ?_, ⟨u, (hu_irr_ne u hu).1,
      (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hu)).trans hsum_deg, rfl⟩⟩
    rw [mem_zeroLocus_span_singleton] at hx
    rw [hC_eq, mem_zeroLocus_span_singleton]
    rcases hu_dvd with ⟨q, hq⟩
    rw [hq, map_mul, hx, zero_mul]
  · intro x hxC
    rw [hC_eq, mem_zeroLocus_span_singleton] at hxC
    obtain ⟨v, hv⟩ := hassoc
    have hprod_eval : MvPolynomial.eval x fac.prod = 0 := by
      have hev := congrArg (MvPolynomial.eval x) hv
      rw [hxC, map_mul] at hev
      exact (mul_eq_zero.mp hev).resolve_right (v.isUnit.map (MvPolynomial.eval x)).ne_zero
    rw [map_multiset_prod] at hprod_eval
    obtain ⟨u, hu, huy⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod_eval)
    exact ⟨MvPolynomial.zeroLocus K (Ideal.span {u}),
      Finset.mem_image.mpr ⟨u, Multiset.mem_toFinset.mpr hu, rfl⟩,
      (mem_zeroLocus_span_singleton u x).mpr huy⟩

private lemma exists_heavy_irreducible_reduction {K : Type*} [Field K] {d M : ℕ}
    (hd : 1 ≤ d) (hM : 2 ≤ M) (P : Finset (Fin 2 → K)) (𝒞 : Finset (Set (Fin 2 → K)))
    (h𝒞 : ∀ C ∈ 𝒞, IsPlaneCurveDegLe K d C)
    (hfree : ¬ HasCompleteBipartiteIncidences P 𝒞 2 M) :
    ∃ Γ : Finset (Set (Fin 2 → K)),
      (∀ γ ∈ Γ, IsIrreduciblePlaneCurveDegLe K d γ) ∧
        Γ.card ≤ d * 𝒞.card ∧
        ¬ HasCompleteBipartiteIncidences P Γ 2 (d * M + 1) ∧
        curveIncidences P 𝒞 ≤ d * 𝒞.card + (M - 1) * curveIncidences P Γ := by
  classical
  have _ := hd
  let comp : Set (Fin 2 → K) → Finset (Set (Fin 2 → K)) := fun C ↦
    if h : IsPlaneCurveDegLe K d C then
      (exists_irreducible_components_of_isPlaneCurveDegLe h).choose
    else ∅
  have hcomp {C : Set (Fin 2 → K)} (hC : C ∈ 𝒞) :
      (comp C).card ≤ d ∧
        (∀ γ ∈ comp C, γ ⊆ C ∧ IsIrreduciblePlaneCurveDegLe K d γ) ∧
        ∀ x ∈ C, ∃ γ ∈ comp C, x ∈ γ := by
    have h := h𝒞 C hC
    simp only [comp, h, ↓reduceDIte]
    exact (exists_irreducible_components_of_isPlaneCurveDegLe h).choose_spec
  let Γ : Finset (Set (Fin 2 → K)) :=
    (𝒞.biUnion comp).filter fun γ ↦ 2 ≤ (P.filter fun p ↦ p ∈ γ).card
  have hΓ_irr : ∀ γ ∈ Γ, IsIrreduciblePlaneCurveDegLe K d γ := by
    intro γ hγ
    obtain ⟨C, hC, hγC⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hγ).1
    exact ((hcomp hC).2.1 γ hγC).2
  have hΓ_card : Γ.card ≤ d * 𝒞.card := by
    calc
      Γ.card ≤ (𝒞.biUnion comp).card := Finset.card_filter_le _ _
      _ ≤ ∑ C ∈ 𝒞, (comp C).card := Finset.card_biUnion_le
      _ ≤ ∑ _C ∈ 𝒞, d := Finset.sum_le_sum fun C hC ↦ (hcomp hC).1
      _ = d * 𝒞.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hparent_card (γ : Set (Fin 2 → K)) (hγ : γ ∈ Γ) :
      (𝒞.filter fun C ↦ γ ∈ comp C).card ≤ M - 1 := by
    obtain ⟨A, hAF, hA2⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hγ).2
    by_contra hgt
    obtain ⟨B, hBF, hBM⟩ := Finset.exists_subset_card_eq
      (show M ≤ (𝒞.filter fun C ↦ γ ∈ comp C).card by omega)
    refine hfree ⟨A, B, hAF.trans (Finset.filter_subset _ _),
      hBF.trans (Finset.filter_subset _ _), hA2, hBM, fun p hp C hCB ↦ ?_⟩
    obtain ⟨hC𝒞, hγ_comp⟩ := Finset.mem_filter.mp (hBF hCB)
    exact ((hcomp hC𝒞).2.1 γ hγ_comp).1 (Finset.mem_filter.mp (hAF hp)).2
  have hΓ_free : ¬ HasCompleteBipartiteIncidences P Γ 2 (d * M + 1) := by
    rintro ⟨A, B, hAP, hBΓ, hA2, hBcard, hinc⟩
    let par : Set (Fin 2 → K) → Set (Fin 2 → K) := fun γ ↦
      if h : ∃ C ∈ 𝒞, γ ∈ comp C then h.choose else ∅
    have hpar_spec {γ : Set (Fin 2 → K)} (hγ : γ ∈ B) :
        par γ ∈ 𝒞 ∧ γ ∈ comp (par γ) := by
      have hex : ∃ C ∈ 𝒞, γ ∈ comp C := Finset.mem_biUnion.mp (Finset.mem_filter.mp (hBΓ hγ)).1
      simp only [par, hex, ↓reduceDIte]
      exact hex.choose_spec
    let 𝒞' : Finset (Set (Fin 2 → K)) := B.image par
    have h𝒞'_sub : 𝒞' ⊆ 𝒞 := fun C hC ↦ by
      obtain ⟨γ, hγB, rfl⟩ := Finset.mem_image.mp hC
      exact (hpar_spec hγB).1
    have h𝒞'_card : 𝒞'.card ≤ M - 1 := by
      by_contra hgt
      obtain ⟨B₀, hB₀, hB₀M⟩ := Finset.exists_subset_card_eq (show M ≤ 𝒞'.card by omega)
      refine hfree ⟨A, B₀, hAP, hB₀.trans h𝒞'_sub, hA2, hB₀M, fun p hp C hCB₀ ↦ ?_⟩
      obtain ⟨γ, hγB, rfl⟩ := Finset.mem_image.mp (hB₀ hCB₀)
      exact ((hcomp (hpar_spec hγB).1).2.1 γ (hpar_spec hγB).2).1 (hinc p hp γ hγB)
    have hB_sub : B ⊆ 𝒞'.biUnion comp := fun γ hγB ↦
      Finset.mem_biUnion.mpr ⟨par γ, Finset.mem_image_of_mem par hγB, (hpar_spec hγB).2⟩
    have hB_le : B.card ≤ d * (M - 1) := by
      calc
        B.card ≤ (𝒞'.biUnion comp).card := Finset.card_le_card hB_sub
        _ ≤ ∑ C ∈ 𝒞', (comp C).card := Finset.card_biUnion_le
        _ ≤ ∑ _C ∈ 𝒞', d := Finset.sum_le_sum fun C hC ↦ (hcomp (h𝒞'_sub hC)).1
        _ = 𝒞'.card * d := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (M - 1) * d := Nat.mul_le_mul_right d h𝒞'_card
        _ = d * (M - 1) := Nat.mul_comm _ _
    have _ := hM
    have : d * (M - 1) < d * M + 1 :=
      (Nat.mul_le_mul_left d (Nat.sub_le M 1)).trans_lt (Nat.lt_succ_self _)
    omega
  have hinc_bound : curveIncidences P 𝒞 ≤ d * 𝒞.card + (M - 1) * curveIncidences P Γ := by
    have hC_split (C : Set (Fin 2 → K)) (hC : C ∈ 𝒞) :
        (P.filter fun p ↦ p ∈ C).card ≤
          d + ∑ γ ∈ Γ.filter (fun γ ↦ γ ∈ comp C), (P.filter fun p ↦ p ∈ γ).card := by
      have hsub_bi : P.filter (fun p ↦ p ∈ C) ⊆
          (comp C).biUnion fun γ ↦ P.filter fun p ↦ p ∈ γ := fun p hp ↦ by
        obtain ⟨hpP, hpC⟩ := Finset.mem_filter.mp hp
        obtain ⟨γ, hγ_comp, hpγ⟩ := (hcomp hC).2.2 p hpC
        exact Finset.mem_biUnion.mpr ⟨γ, hγ_comp, Finset.mem_filter.mpr ⟨hpP, hpγ⟩⟩
      let light := (comp C).filter fun γ ↦ (P.filter fun p ↦ p ∈ γ).card ≤ 1
      let heavy := (comp C).filter fun γ ↦ 2 ≤ (P.filter fun p ↦ p ∈ γ).card
      have hpart : comp C = light ∪ heavy := by
        ext γ
        simp only [light, heavy, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h ↦ if hle : (P.filter fun p ↦ p ∈ γ).card ≤ 1 then Or.inl ⟨h, hle⟩
          else Or.inr ⟨h, by omega⟩, fun h ↦ h.elim And.left And.left⟩
      have hdisj : Disjoint light heavy := by
        rw [Finset.disjoint_filter]; intro γ _ h1 h2; omega
      have hheavy_eq : heavy = Γ.filter fun γ ↦ γ ∈ comp C := by
        ext γ; simp only [heavy, Γ, Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨fun ⟨hγC, h2⟩ ↦ ⟨⟨⟨C, hC, hγC⟩, h2⟩, hγC⟩, fun ⟨⟨_, h2⟩, hγC⟩ ↦ ⟨hγC, h2⟩⟩
      have hlight_le : ∑ γ ∈ light, (P.filter fun p ↦ p ∈ γ).card ≤ d :=
        (Finset.sum_le_sum fun _ hγ ↦ (Finset.mem_filter.mp hγ).2).trans
          (by simp only [Finset.sum_const, smul_eq_mul, mul_one]; exact
            (Finset.card_filter_le _ _).trans (hcomp hC).1)
      calc
        (P.filter fun p ↦ p ∈ C).card
          ≤ ((comp C).biUnion fun γ ↦ P.filter fun p ↦ p ∈ γ).card := Finset.card_le_card hsub_bi
        _ ≤ ∑ γ ∈ comp C, (P.filter fun p ↦ p ∈ γ).card := Finset.card_biUnion_le
        _ = (∑ γ ∈ light, (P.filter fun p ↦ p ∈ γ).card) +
              ∑ γ ∈ heavy, (P.filter fun p ↦ p ∈ γ).card := by rw [hpart, Finset.sum_union hdisj]
        _ ≤ d + ∑ γ ∈ Γ.filter (fun γ ↦ γ ∈ comp C), (P.filter fun p ↦ p ∈ γ).card := by
            rw [← hheavy_eq]; exact Nat.add_le_add_right hlight_le _
    rw [curveIncidences_eq_sum_curves, curveIncidences_eq_sum_curves]
    have hswap : ∑ C ∈ 𝒞, ∑ γ ∈ Γ.filter (fun γ ↦ γ ∈ comp C), (P.filter fun p ↦ p ∈ γ).card =
        ∑ γ ∈ Γ, (𝒞.filter fun C ↦ γ ∈ comp C).card * (P.filter fun p ↦ p ∈ γ).card := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    calc
      ∑ C ∈ 𝒞, (P.filter fun p ↦ p ∈ C).card
        ≤ ∑ C ∈ 𝒞, (d + ∑ γ ∈ Γ.filter (fun γ ↦ γ ∈ comp C), (P.filter fun p ↦ p ∈ γ).card) :=
          Finset.sum_le_sum hC_split
      _ = d * 𝒞.card +
            ∑ γ ∈ Γ, (𝒞.filter fun C ↦ γ ∈ comp C).card * (P.filter fun p ↦ p ∈ γ).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm, hswap]
      _ ≤ d * 𝒞.card + ∑ γ ∈ Γ, (M - 1) * (P.filter fun p ↦ p ∈ γ).card :=
          Nat.add_le_add_left
            (Finset.sum_le_sum fun γ hγ ↦ Nat.mul_le_mul_right _ (hparent_card γ hγ)) _
      _ = d * 𝒞.card + (M - 1) * ∑ γ ∈ Γ, (P.filter fun p ↦ p ∈ γ).card := by rw [Finset.mul_sum]
  exact ⟨Γ, hΓ_irr, hΓ_card, hΓ_free, hinc_bound⟩

private lemma combine_heavy_rpow_bound {p_exp : ℝ} {d M m n I I_Γ : ℕ} {C₀ : ℝ}
    (hC₀ : 0 < C₀) (hm_rpow_nn : 0 ≤ (m : ℝ) ^ p_exp)
    (hΓ_card_le : ∀ {k : ℕ}, k ≤ d * n → (k : ℝ) ^ (2 / 3 : ℝ) ≤
      (d : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ))
    {k : ℕ} (hk : k ≤ d * n)
    (hI_le : I ≤ d * n + (M - 1) * I_Γ)
    (hIΓ : (I_Γ : ℝ) ≤ C₀ * ((m : ℝ) ^ p_exp * (k : ℝ) ^ (2 / 3 : ℝ) + (m : ℝ) + (k : ℝ))) :
    (I : ℝ) ≤ ((d : ℝ) + (M : ℝ) * C₀ * ((d : ℝ) ^ (2 / 3 : ℝ) + (d : ℝ) + 1)) *
      ((m : ℝ) ^ p_exp * (n : ℝ) ^ (2 / 3 : ℝ) + (m : ℝ) + (n : ℝ)) := by
  have hk_rpow := hΓ_card_le hk
  have hk_real : (k : ℝ) ≤ (d : ℝ) * (n : ℝ) := by exact_mod_cast hk
  have hd_rpow_nn : 0 ≤ (d : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg d) _
  have hn_rpow_nn : 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hd_nn : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hM_nn : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  have hprod_nn : 0 ≤ (m : ℝ) ^ p_exp * (n : ℝ) ^ (2 / 3 : ℝ) := mul_nonneg hm_rpow_nn hn_rpow_nn
  have hIΓ' : (I_Γ : ℝ) ≤ C₀ * ((d : ℝ) ^ (2 / 3 : ℝ) + (d : ℝ) + 1) *
      ((m : ℝ) ^ p_exp * (n : ℝ) ^ (2 / 3 : ℝ) + (m : ℝ) + (n : ℝ)) := by
    have hterm1 : (m : ℝ) ^ p_exp * (k : ℝ) ^ (2 / 3 : ℝ) ≤
        (d : ℝ) ^ (2 / 3 : ℝ) * ((m : ℝ) ^ p_exp * (n : ℝ) ^ (2 / 3 : ℝ)) := by
      calc
        (m : ℝ) ^ p_exp * (k : ℝ) ^ (2 / 3 : ℝ)
          ≤ (m : ℝ) ^ p_exp * ((d : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hk_rpow hm_rpow_nn
        _ = (d : ℝ) ^ (2 / 3 : ℝ) * ((m : ℝ) ^ p_exp * (n : ℝ) ^ (2 / 3 : ℝ)) := by ring
    have hinner : (m : ℝ) ^ p_exp * (k : ℝ) ^ (2 / 3 : ℝ) + (m : ℝ) + (k : ℝ) ≤
        ((d : ℝ) ^ (2 / 3 : ℝ) + (d : ℝ) + 1) *
          ((m : ℝ) ^ p_exp * (n : ℝ) ^ (2 / 3 : ℝ) + (m : ℝ) + (n : ℝ)) := by
      nlinarith
    exact hIΓ.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hinner hC₀.le)
  have hM_le : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
  have hI_cast : (I : ℝ) ≤ (d : ℝ) * (n : ℝ) + ((M - 1 : ℕ) : ℝ) * (I_Γ : ℝ) := by
    exact_mod_cast hI_le
  have hIΓ_nn : 0 ≤ (I_Γ : ℝ) := Nat.cast_nonneg I_Γ
  have hM_mul : ((M - 1 : ℕ) : ℝ) * (I_Γ : ℝ) ≤ (M : ℝ) * (I_Γ : ℝ) :=
    mul_le_mul_of_nonneg_right hM_le hIΓ_nn
  have hM_IΓ : (M : ℝ) * (I_Γ : ℝ) ≤
      (M : ℝ) * C₀ * ((d : ℝ) ^ (2 / 3 : ℝ) + (d : ℝ) + 1) *
        ((m : ℝ) ^ p_exp * (n : ℝ) ^ (2 / 3 : ℝ) + (m : ℝ) + (n : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hIΓ' hM_nn
    linarith
  have hdn_le : (d : ℝ) * (n : ℝ) ≤
      (d : ℝ) * ((m : ℝ) ^ p_exp * (n : ℝ) ^ (2 / 3 : ℝ) + (m : ℝ) + (n : ℝ)) := by
    nlinarith
  linarith

private lemma nat_rpow_two_thirds_le_mul {d n k : ℕ} (hk : k ≤ d * n) :
    (k : ℝ) ^ (2 / 3 : ℝ) ≤ (d : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
  have hk_real : (k : ℝ) ≤ (d : ℝ) * (n : ℝ) := by exact_mod_cast hk
  calc
    (k : ℝ) ^ (2 / 3 : ℝ) ≤ ((d : ℝ) * (n : ℝ)) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg k) hk_real (by norm_num)
    _ = (d : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) :=
      Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg n)

/-- **Sheffer–Szabó–Zahl incidence bound for general (possibly reducible) complex plane curves.**
For every degree bound `d : ℕ`, multiplicity bound `M : ℕ`, and `ε > 0`, there exists `C > 0`
such that every finite point set `P ⊆ ℂ²` and finite family `𝒞` of non-constant complex plane
curves of degree at most `d` avoiding `K_{2, M}` satisfies
`I(P, 𝒞) ≤ C · (|P|^{2/3 + ε} |𝒞|^{2/3} + |P| + |𝒞|)`. -/
@[megatheorem_corollary]
theorem sheffer_szabo_zahl_complex_curve_incidences (d M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Finset (Fin 2 → ℂ)) (𝒞 : Finset (Set (Fin 2 → ℂ))),
        (∀ C_γ ∈ 𝒞, IsPlaneCurveDegLe ℂ d C_γ) →
        ¬ HasCompleteBipartiteIncidences P 𝒞 2 M →
        (curveIncidences P 𝒞 : ℝ) ≤
          C * ((P.card : ℝ) ^ (2 / 3 + ε) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) +
            (P.card : ℝ) + (𝒞.card : ℝ)) := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨1, one_pos, fun P 𝒞 h𝒞 _ ↦ ?_⟩
    rw [curveIncidences_eq_zero_of_deg_zero P 𝒞 h𝒞, Nat.cast_zero]
    positivity
  by_cases hM1 : M ≤ 1
  · refine ⟨1, one_pos, fun P 𝒞 _ hfree ↦ ?_⟩
    have hle : (curveIncidences P 𝒞 : ℝ) ≤ (𝒞.card : ℝ) := by
      exact_mod_cast curveIncidences_le_card_curves_of_le_one P 𝒞 hM1 hfree
    have hnn : 0 ≤ (P.card : ℝ) ^ (2 / 3 + ε) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) + (P.card : ℝ) := by
      positivity
    linarith
  have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
  have hM : 2 ≤ M := by omega
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    sheffer_szabo_zahl_complex_irr_curve_incidences d (d * M + 1) hε
  refine ⟨(d : ℝ) + (M : ℝ) * C₀ * ((d : ℝ) ^ (2 / 3 : ℝ) + (d : ℝ) + 1), by positivity,
    fun P 𝒞 h𝒞 hfree ↦ ?_⟩
  obtain ⟨Γ, hΓ_irr, hΓ_card, hΓ_free, hinc⟩ :=
    exists_heavy_irreducible_reduction hd hM P 𝒞 h𝒞 hfree
  exact combine_heavy_rpow_bound hC₀_pos (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    nat_rpow_two_thirds_le_mul hΓ_card hinc (hC₀ P Γ hΓ_irr hΓ_free)

/-- **Pach–Sharir incidence bound for general (possibly reducible) real plane curves.**
For every degree bound `d : ℕ` and multiplicity bound `M : ℕ`, there exists `C > 0` such that
every finite point set `P ⊆ ℝ²` and finite family `𝒞` of non-constant real plane curves of degree
at most `d` avoiding `K_{2, M}` satisfies
`I(P, 𝒞) ≤ C · (|P|^{2/3} |𝒞|^{2/3} + |P| + |𝒞|)`. -/
theorem pach_sharir_real_curve_incidences (d M : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Finset (Fin 2 → ℝ)) (𝒞 : Finset (Set (Fin 2 → ℝ))),
        (∀ C_γ ∈ 𝒞, IsPlaneCurveDegLe ℝ d C_γ) →
        ¬ HasCompleteBipartiteIncidences P 𝒞 2 M →
        (curveIncidences P 𝒞 : ℝ) ≤
          C * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) +
            (P.card : ℝ) + (𝒞.card : ℝ)) := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨1, one_pos, fun P 𝒞 h𝒞 _ ↦ ?_⟩
    rw [curveIncidences_eq_zero_of_deg_zero P 𝒞 h𝒞, Nat.cast_zero]
    positivity
  by_cases hM1 : M ≤ 1
  · refine ⟨1, one_pos, fun P 𝒞 _ hfree ↦ ?_⟩
    have hle : (curveIncidences P 𝒞 : ℝ) ≤ (𝒞.card : ℝ) := by
      exact_mod_cast curveIncidences_le_card_curves_of_le_one P 𝒞 hM1 hfree
    have hnn : 0 ≤ (P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) + (P.card : ℝ) := by
      positivity
    linarith
  have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
  have hM : 2 ≤ M := by omega
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    pach_sharir_real_irr_curve_incidences d (d * M + 1)
  refine ⟨(d : ℝ) + (M : ℝ) * C₀ * ((d : ℝ) ^ (2 / 3 : ℝ) + (d : ℝ) + 1), by positivity,
    fun P 𝒞 h𝒞 hfree ↦ ?_⟩
  obtain ⟨Γ, hΓ_irr, hΓ_card, hΓ_free, hinc⟩ :=
    exists_heavy_irreducible_reduction hd hM P 𝒞 h𝒞 hfree
  exact combine_heavy_rpow_bound hC₀_pos (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    nat_rpow_two_thirds_le_mul hΓ_card hinc (hC₀ P Γ hΓ_irr hΓ_free)

private lemma real_trace_isIrreduciblePlaneCurveDegLe_of_many_real_pts {d : ℕ}
    {P : Finset (Fin 2 → ℂ)} (hP_real : ∀ p ∈ P, ∀ i : Fin 2, (p i).im = 0)
    {γ : Set (Fin 2 → ℂ)} (hγ : IsIrreduciblePlaneCurveDegLe ℂ d γ)
    [DecidablePred (· ∈ γ)]
    (hlarge : d ^ 2 + 1 ≤ (P.filter fun p ↦ p ∈ γ).card) :
    IsIrreduciblePlaneCurveDegLe ℝ d {x : Fin 2 → ℝ | (fun i ↦ (x i : ℂ)) ∈ γ} := by
  classical
  obtain ⟨g, hg_irr, hg_deg, hγ_eq⟩ := hγ
  let g_re : MvPolynomial (Fin 2) ℝ :=
    ∑ s ∈ g.support, MvPolynomial.monomial s (g.coeff s).re
  let g_im : MvPolynomial (Fin 2) ℝ :=
    ∑ s ∈ g.support, MvPolynomial.monomial s (g.coeff s).im
  have hg_re_deg : g_re.totalDegree ≤ d := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
    exact (MvPolynomial.totalDegree_monomial_le s (g.coeff s).re).trans
      ((MvPolynomial.le_totalDegree hs).trans hg_deg)
  have hg_im_deg : g_im.totalDegree ≤ d := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
    exact (MvPolynomial.totalDegree_monomial_le s (g.coeff s).im).trans
      ((MvPolynomial.le_totalDegree hs).trans hg_deg)
  have hg_decomp : g = g_re.map (algebraMap ℝ ℂ) +
      MvPolynomial.C Complex.I * g_im.map (algebraMap ℝ ℂ) := by
    rw [show g_re.map (algebraMap ℝ ℂ) + MvPolynomial.C Complex.I * g_im.map (algebraMap ℝ ℂ) =
        ∑ s ∈ g.support, MvPolynomial.monomial s (g.coeff s) from ?_]
    · exact g.as_sum
    · simp only [g_re, g_im, map_sum, MvPolynomial.map_monomial, Finset.mul_sum,
        MvPolynomial.C_mul_monomial, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← map_add]
      congr 1
      change ((g.coeff s).re : ℂ) + Complex.I * ((g.coeff s).im : ℂ) = g.coeff s
      rw [mul_comm, Complex.re_add_im]
  have heval_map_real (q : MvPolynomial (Fin 2) ℝ) (x : Fin 2 → ℝ) :
      MvPolynomial.eval (fun i ↦ (x i : ℂ)) (q.map (algebraMap ℝ ℂ)) =
        ((MvPolynomial.eval x q : ℝ) : ℂ) := by
    rw [MvPolynomial.eval_map]
    change MvPolynomial.eval₂ (algebraMap ℝ ℂ) (fun i ↦ algebraMap ℝ ℂ (x i)) q =
      algebraMap ℝ ℂ (MvPolynomial.eval₂ (RingHom.id ℝ) x q)
    simpa using (MvPolynomial.hom_eval₂ q (RingHom.id ℝ) (algebraMap ℝ ℂ) x).symm
  have heval_iff (x : Fin 2 → ℝ) :
      MvPolynomial.eval (fun i ↦ (x i : ℂ)) g = 0 ↔
        MvPolynomial.eval x g_re = 0 ∧ MvPolynomial.eval x g_im = 0 := by
    have hsplit : MvPolynomial.eval (fun i ↦ (x i : ℂ)) g =
        ((MvPolynomial.eval x g_re : ℝ) : ℂ) +
          Complex.I * ((MvPolynomial.eval x g_im : ℝ) : ℂ) := by
      conv_lhs => rw [hg_decomp]
      rw [map_add, map_mul, MvPolynomial.eval_C, heval_map_real, heval_map_real]
    rw [hsplit]
    constructor
    · intro h0
      exact ⟨by simpa using congrArg Complex.re h0, by simpa using congrArg Complex.im h0⟩
    · rintro ⟨hre, him⟩
      simp [hre, him]
  have hnot_rel : ¬ IsRelPrime g_re g_im := by
    intro hrel
    let π : (Fin 2 → ℂ) → (Fin 2 → ℝ) := fun p i ↦ (p i).re
    have hπ_inj : Set.InjOn π (P.filter fun p ↦ p ∈ γ) := by
      intro p₁ hp₁ p₂ hp₂ hpq
      have hp₁P := (Finset.mem_filter.mp hp₁).1
      have hp₂P := (Finset.mem_filter.mp hp₂).1
      ext i
      exact Complex.ext (congrFun hpq i) (by rw [hP_real p₁ hp₁P i, hP_real p₂ hp₂P i])
    have hfin := MvPolynomial.IsRelPrime.finite_commonAffineZeros ℝ hrel
    have hnatCard := MvPolynomial.IsRelPrime.natCard_commonAffineZeros_le ℝ hrel
    let S := (P.filter fun p ↦ p ∈ γ).image π
    have hS_sub : (S : Set (Fin 2 → ℝ)) ⊆
        {x : Fin 2 → ℝ | MvPolynomial.aeval x g_re = 0 ∧ MvPolynomial.aeval x g_im = 0} := by
      intro x hxS
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxS
      obtain ⟨hpP, hpγ⟩ := Finset.mem_filter.mp hp
      have hp_eq : (fun i ↦ ((π p i : ℝ) : ℂ)) = p := by
        ext i; exact Complex.ext (by simp [π]) (by simp [hP_real p hpP i])
      rw [← hp_eq, hγ_eq, mem_zeroLocus_span_singleton] at hpγ
      have ⟨hre0, him0⟩ := (heval_iff (π p)).mp hpγ
      exact ⟨by simpa [MvPolynomial.aeval_eq_eval] using hre0,
        by simpa [MvPolynomial.aeval_eq_eval] using him0⟩
    have hS_card : S.card = (P.filter fun p ↦ p ∈ γ).card := Finset.card_image_of_injOn hπ_inj
    have hS_le : S.card ≤ d ^ 2 := by
      have hncard := Set.ncard_le_ncard hS_sub hfin
      rw [Set.ncard_coe_finset, Set.ncard_def] at hncard
      exact hncard.trans (hnatCard.trans (by rw [sq]; exact Nat.mul_le_mul hg_re_deg hg_im_deg))
    omega
  have hex_nu : ∃ d₀ : MvPolynomial (Fin 2) ℝ, d₀ ∣ g_re ∧ d₀ ∣ g_im ∧ ¬ IsUnit d₀ := by
    by_contra! hall
    exact hnot_rel fun d₀ h1 h2 ↦ hall d₀ h1 h2
  obtain ⟨d₀, hd₀_re, hd₀_im, hd₀_nu⟩ := hex_nu
  have hd₀_ne : d₀ ≠ 0 := by
    rintro rfl
    have hre0 : g_re = 0 := zero_dvd_iff.mp hd₀_re
    have him0 : g_im = 0 := zero_dvd_iff.mp hd₀_im
    exact hg_irr.ne_zero (by simp [hg_decomp, hre0, him0])
  obtain ⟨h, hh_irr, hhd₀⟩ := WfDvdMonoid.exists_irreducible_factor hd₀_nu hd₀_ne
  have hh_re : h ∣ g_re := dvd_trans hhd₀ hd₀_re
  have hh_im : h ∣ g_im := dvd_trans hhd₀ hd₀_im
  have hh_deg : h.totalDegree ≤ d := by
    rcases eq_or_ne g_re 0 with hre0 | hre_ne
    · have him_ne : g_im ≠ 0 := fun him0 ↦ hg_irr.ne_zero (by simp [hg_decomp, hre0, him0])
      rcases hh_im with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ him_ne)
      have := hq ▸ MvPolynomial.totalDegree_mul_of_isDomain hh_irr.ne_zero hq_ne
      omega
    · rcases hh_re with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hre_ne)
      have := hq ▸ MvPolynomial.totalDegree_mul_of_isDomain hh_irr.ne_zero hq_ne
      omega
  let hC : MvPolynomial (Fin 2) ℂ := h.map (algebraMap ℝ ℂ)
  have hhC_ne : hC ≠ 0 := fun h0 ↦
    hh_irr.ne_zero (MvPolynomial.map_injective _ (algebraMap ℝ ℂ).injective (by simpa using h0))
  have hh_deg_pos : 1 ≤ h.totalDegree := by
    by_contra h0
    exact hh_irr.not_isUnit
      ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hh_irr.ne_zero).mpr (by omega))
  have hhC_nu : ¬ IsUnit hC := by
    rw [MvPolynomial.isUnit_iff_totalDegree_eq_zero hhC_ne]
    have hsupp : hC.support = h.support :=
      MvPolynomial.support_map_of_injective h (algebraMap ℝ ℂ).injective
    have hdeg_eq : hC.totalDegree = h.totalDegree := by
      simp only [MvPolynomial.totalDegree, hsupp]
    omega
  have hhC_dvd_g : hC ∣ g := by
    rw [hg_decomp]
    exact dvd_add (map_dvd (MvPolynomial.map (algebraMap ℝ ℂ)) hh_re)
      (dvd_mul_of_dvd_right (map_dvd (MvPolynomial.map (algebraMap ℝ ℂ)) hh_im) _)
  have hassoc_hg : Associated hC g := by
    rcases hhC_dvd_g with ⟨u, rfl⟩
    exact associated_mul_unit_right hC u ((hg_irr.isUnit_or_isUnit rfl).resolve_left hhC_nu)
  refine ⟨h, hh_irr, hh_deg, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, hγ_eq, mem_zeroLocus_span_singleton]
  obtain ⟨u, hu⟩ := hassoc_hg
  constructor
  · intro hg0
    have hmul0 : MvPolynomial.eval (fun i ↦ (x i : ℂ)) hC *
        MvPolynomial.eval (fun i ↦ (x i : ℂ)) (u : MvPolynomial (Fin 2) ℂ) = 0 := by
      rw [← map_mul, hu, hg0]
    have hu_ne : MvPolynomial.eval (fun i ↦ (x i : ℂ)) (u : MvPolynomial (Fin 2) ℂ) ≠ 0 :=
      (u.isUnit.map (MvPolynomial.eval _)).ne_zero
    have hhC0 := (mul_eq_zero.mp hmul0).resolve_right hu_ne
    rw [heval_map_real] at hhC0
    exact Complex.ofReal_eq_zero.mp hhC0
  · intro hh0
    rw [← hu, map_mul, heval_map_real, hh0]
    simp

private lemma exists_real_irr_reduction_of_complex_irr_curves {d M_Γ : ℕ}
    {P : Finset (Fin 2 → ℂ)} (hP_real : ∀ p ∈ P, ∀ i : Fin 2, (p i).im = 0)
    {Γ : Finset (Set (Fin 2 → ℂ))} (hΓ_irr : ∀ γ ∈ Γ, IsIrreduciblePlaneCurveDegLe ℂ d γ)
    (hΓ_free : ¬ HasCompleteBipartiteIncidences P Γ 2 M_Γ) :
    ∃ (P_R : Finset (Fin 2 → ℝ)) (Γ_R : Finset (Set (Fin 2 → ℝ))),
      P_R.card = P.card ∧
        Γ_R.card ≤ Γ.card ∧
        (∀ γR ∈ Γ_R, IsIrreduciblePlaneCurveDegLe ℝ d γR) ∧
        ¬ HasCompleteBipartiteIncidences P_R Γ_R 2 M_Γ ∧
        curveIncidences P Γ ≤ d ^ 2 * Γ.card + curveIncidences P_R Γ_R := by
  classical
  let Γ_small := Γ.filter fun γ ↦ (P.filter fun p ↦ p ∈ γ).card ≤ d ^ 2
  let Γ_large := Γ.filter fun γ ↦ d ^ 2 + 1 ≤ (P.filter fun p ↦ p ∈ γ).card
  have hΓ_union : Γ = Γ_small ∪ Γ_large := by
    ext γ
    simp only [Γ_small, Γ_large, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ if hle : (P.filter fun p ↦ p ∈ γ).card ≤ d ^ 2 then Or.inl ⟨h, hle⟩
      else Or.inr ⟨h, by omega⟩, fun h ↦ h.elim And.left And.left⟩
  have hΓ_split : curveIncidences P Γ ≤ d ^ 2 * Γ.card + curveIncidences P Γ_large := by
    have hsmall_le : curveIncidences P Γ_small ≤ d ^ 2 * Γ.card := by
      rw [curveIncidences_eq_sum_curves]
      calc
        ∑ γ ∈ Γ_small, (P.filter fun p ↦ p ∈ γ).card
          ≤ ∑ _γ ∈ Γ_small, d ^ 2 := Finset.sum_le_sum fun _ hγ ↦ (Finset.mem_filter.mp hγ).2
        _ = Γ_small.card * d ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ Γ.card * d ^ 2 := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
        _ = d ^ 2 * Γ.card := Nat.mul_comm _ _
    calc
      curveIncidences P Γ = curveIncidences P (Γ_small ∪ Γ_large) := by rw [← hΓ_union]
      _ ≤ curveIncidences P Γ_small + curveIncidences P Γ_large :=
        curveIncidences_union_right_le P Γ_small Γ_large
      _ ≤ d ^ 2 * Γ.card + curveIncidences P Γ_large := Nat.add_le_add_right hsmall_le _
  let ι : (Fin 2 → ℝ) → (Fin 2 → ℂ) := fun x i ↦ (x i : ℂ)
  let π : (Fin 2 → ℂ) → (Fin 2 → ℝ) := fun p i ↦ (p i).re
  let τ : Set (Fin 2 → ℂ) → Set (Fin 2 → ℝ) := fun γ ↦ {x : Fin 2 → ℝ | ι x ∈ γ}
  have hιπ {p : Fin 2 → ℂ} (hp : p ∈ P) : ι (π p) = p := by
    ext i; exact Complex.ext (by simp [ι, π]) (by simp [ι, hP_real p hp i])
  have hπ_inj : Set.InjOn π P := fun _ hp₁ _ hp₂ h ↦ by rw [← hιπ hp₁, ← hιπ hp₂, h]
  have hτ_inj : Set.InjOn τ Γ_large := by
    intro γ₁ hγ₁ γ₂ hγ₂ hτ_eq
    by_contra hne
    obtain ⟨A, hAF, hAcard⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hγ₁).2
    refine not_hasCompleteBipartiteIncidences_of_irreducible_curves d P Γ hΓ_irr
      ⟨A, {γ₁, γ₂}, hAF.trans (Finset.filter_subset _ _), ?_, hAcard, Finset.card_pair hne, ?_⟩
    · intro γ hγ
      rcases Finset.mem_insert.mp hγ with rfl | hγ'
      · exact (Finset.mem_filter.mp hγ₁).1
      · rw [Finset.mem_singleton.mp hγ']; exact (Finset.mem_filter.mp hγ₂).1
    · intro p hp γ hγ
      obtain ⟨hpP, hpγ₁⟩ := Finset.mem_filter.mp (hAF hp)
      rcases Finset.mem_insert.mp hγ with rfl | hγ'
      · exact hpγ₁
      · rw [Finset.mem_singleton.mp hγ']
        have hmem_τ : π p ∈ τ γ₁ := by simpa [τ, hιπ hpP] using hpγ₁
        rw [hτ_eq] at hmem_τ
        simpa [τ, hιπ hpP] using hmem_τ
  let P_R : Finset (Fin 2 → ℝ) := P.image π
  let Γ_R : Finset (Set (Fin 2 → ℝ)) := Γ_large.image τ
  have hΓR_irr : ∀ γR ∈ Γ_R, IsIrreduciblePlaneCurveDegLe ℝ d γR := fun γR hγR ↦ by
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hγR
    exact real_trace_isIrreduciblePlaneCurveDegLe_of_many_real_pts hP_real
      (hΓ_irr γ (Finset.mem_filter.mp hγ).1) (Finset.mem_filter.mp hγ).2
  have hΓR_free : ¬ HasCompleteBipartiteIncidences P_R Γ_R 2 M_Γ := by
    rintro ⟨AR, BR, hAR, hBR, hAR2, hBR_card, hincR⟩
    let A := P.filter fun p ↦ π p ∈ AR
    let B := Γ_large.filter fun γ ↦ τ γ ∈ BR
    have hA_img : A.image π = AR := by
      ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hp).2
      · obtain ⟨p, hpP, hpx⟩ := Finset.mem_image.mp (hAR hx)
        exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpP, hpx.symm ▸ hx⟩, hpx⟩
    have hB_img : B.image τ = BR := by
      ext γR; refine ⟨fun hγR ↦ ?_, fun hγR ↦ ?_⟩
      · obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hγR; exact (Finset.mem_filter.mp hγ).2
      · obtain ⟨γ, hγ, hγeq⟩ := Finset.mem_image.mp (hBR hγR)
        exact Finset.mem_image.mpr ⟨γ, Finset.mem_filter.mpr ⟨hγ, hγeq.symm ▸ hγR⟩, hγeq⟩
    have hA_card : A.card = 2 := by
      rw [← Finset.card_image_of_injOn (hπ_inj.mono (Finset.filter_subset _ _)), hA_img, hAR2]
    have hB_card : B.card = M_Γ := by
      rw [← Finset.card_image_of_injOn (hτ_inj.mono (Finset.filter_subset _ _)), hB_img, hBR_card]
    refine hΓ_free ⟨A, B, Finset.filter_subset _ _,
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), hA_card, hB_card,
      fun p hp γ hγ ↦ ?_⟩
    have hmem := hincR (π p) (Finset.mem_filter.mp hp).2 (τ γ) (Finset.mem_filter.mp hγ).2
    simpa [τ, hιπ (Finset.mem_filter.mp hp).1] using hmem
  have hinc_eq : curveIncidences P Γ_large = curveIncidences P_R Γ_R := by
    rw [curveIncidences_eq_sum_curves, curveIncidences_eq_sum_curves,
      Finset.sum_image (fun _ h₁ _ h₂ h ↦ hτ_inj h₁ h₂ h)]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have himg : (P.filter fun p ↦ p ∈ γ).image π = P_R.filter fun x ↦ x ∈ τ γ := by
      ext x; simp only [P_R, τ, Finset.mem_image, Finset.mem_filter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨p, ⟨hpP, hpγ⟩, rfl⟩
        exact ⟨⟨p, hpP, rfl⟩, by simpa [hιπ hpP] using hpγ⟩
      · rintro ⟨⟨p, hpP, rfl⟩, hx⟩
        exact ⟨p, ⟨hpP, by simpa [hιπ hpP] using hx⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injOn (hπ_inj.mono (Finset.filter_subset _ _))]
  exact ⟨P_R, Γ_R, Finset.card_image_of_injOn hπ_inj,
    (Finset.card_image_of_injOn hτ_inj).trans_le (Finset.card_filter_le _ _),
    hΓR_irr, hΓR_free, hinc_eq ▸ hΓ_split⟩

/-- **Pach–Sharir `O(|P|^{2/3} |𝒞|^{2/3} + |P| + |𝒞|)` incidence bound for real point sets on
general complex plane curves.** Eliminates the `+ ε` exponent when all points of `P ⊆ ℂ²` have
zero imaginary part, even when the curves in `𝒞` are defined over `ℂ` and possibly reducible. -/
theorem pach_sharir_real_pts_complex_curve_incidences (d M : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Finset (Fin 2 → ℂ)) (𝒞 : Finset (Set (Fin 2 → ℂ))),
        (∀ p ∈ P, ∀ i : Fin 2, (p i).im = 0) →
        (∀ C_γ ∈ 𝒞, IsPlaneCurveDegLe ℂ d C_γ) →
        ¬ HasCompleteBipartiteIncidences P 𝒞 2 M →
        (curveIncidences P 𝒞 : ℝ) ≤
          C * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) +
            (P.card : ℝ) + (𝒞.card : ℝ)) := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨1, one_pos, fun P 𝒞 _ h𝒞 _ ↦ ?_⟩
    rw [curveIncidences_eq_zero_of_deg_zero P 𝒞 h𝒞, Nat.cast_zero]
    positivity
  by_cases hM1 : M ≤ 1
  · refine ⟨1, one_pos, fun P 𝒞 _ _ hfree ↦ ?_⟩
    have hle : (curveIncidences P 𝒞 : ℝ) ≤ (𝒞.card : ℝ) := by
      exact_mod_cast curveIncidences_le_card_curves_of_le_one P 𝒞 hM1 hfree
    have hnn : 0 ≤ (P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) + (P.card : ℝ) := by
      positivity
    linarith
  have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
  have hM : 2 ≤ M := by omega
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := pach_sharir_real_irr_curve_incidences d (d * M + 1)
  refine ⟨(d : ℝ) + (M : ℝ) * (d : ℝ) ^ 3 +
      (M : ℝ) * C₀ * ((d : ℝ) ^ (2 / 3 : ℝ) + (d : ℝ) + 1), by positivity,
    fun P 𝒞 hP_real h𝒞 hfree ↦ ?_⟩
  obtain ⟨Γ, hΓ_irr, hΓ_card, hΓ_free, hinc_𝒞⟩ :=
    exists_heavy_irreducible_reduction hd hM P 𝒞 h𝒞 hfree
  obtain ⟨P_R, Γ_R, hPR_card, hΓR_le_Γ, hΓR_irr, hΓR_free, hΓ_split⟩ :=
    exists_real_irr_reduction_of_complex_irr_curves hP_real hΓ_irr hΓ_free
  have hΓR_card : Γ_R.card ≤ d * 𝒞.card := hΓR_le_Γ.trans hΓ_card
  have hPS := hC₀ P_R Γ_R hΓR_irr hΓR_free
  rw [hPR_card] at hPS
  have hP_rpow_nn : 0 ≤ (P.card : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h𝒞_rpow_nn : 0 ≤ (𝒞.card : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hlarge_bound :=
    combine_heavy_rpow_bound (M := M) (I := d * 𝒞.card + (M - 1) * curveIncidences P_R Γ_R)
      hC₀_pos hP_rpow_nn nat_rpow_two_thirds_le_mul hΓR_card le_rfl hPS
  have hsmall_nat : d ^ 2 * Γ.card ≤ d ^ 3 * 𝒞.card :=
    (Nat.mul_le_mul_left (d ^ 2) hΓ_card).trans_eq (by ring)
  have htot_nat : curveIncidences P 𝒞 ≤
      (M - 1) * (d ^ 3 * 𝒞.card) + (d * 𝒞.card + (M - 1) * curveIncidences P_R Γ_R) := by
    calc
      curveIncidences P 𝒞 ≤ d * 𝒞.card + (M - 1) * curveIncidences P Γ := hinc_𝒞
      _ ≤ d * 𝒞.card + (M - 1) * (d ^ 3 * 𝒞.card + curveIncidences P_R Γ_R) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _
          (hΓ_split.trans (Nat.add_le_add_right hsmall_nat _))) _
      _ = (M - 1) * (d ^ 3 * 𝒞.card) + (d * 𝒞.card + (M - 1) * curveIncidences P_R Γ_R) := by
        ring
  have htot_real : (curveIncidences P 𝒞 : ℝ) ≤
      (M : ℝ) * (d : ℝ) ^ 3 * (𝒞.card : ℝ) +
        ((d * 𝒞.card + (M - 1) * curveIncidences P_R Γ_R : ℕ) : ℝ) := by
    have h1 : (curveIncidences P 𝒞 : ℝ) ≤
        ((M - 1 : ℕ) : ℝ) * ((d ^ 3 * 𝒞.card : ℕ) : ℝ) +
          ((d * 𝒞.card + (M - 1) * curveIncidences P_R Γ_R : ℕ) : ℝ) := by
      exact_mod_cast htot_nat
    have hM_le : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
    have hmul : ((M - 1 : ℕ) : ℝ) * ((d ^ 3 * 𝒞.card : ℕ) : ℝ) ≤
        (M : ℝ) * (d : ℝ) ^ 3 * (𝒞.card : ℝ) :=
      (mul_le_mul_of_nonneg_right hM_le (Nat.cast_nonneg _)).trans_eq (by push_cast; ring)
    linarith
  have hextra_nn : 0 ≤ (P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) + (P.card : ℝ) :=
    add_nonneg (mul_nonneg hP_rpow_nn h𝒞_rpow_nn) (Nat.cast_nonneg _)
  have hsmall_real : (M : ℝ) * (d : ℝ) ^ 3 * (𝒞.card : ℝ) ≤
      ((M : ℝ) * (d : ℝ) ^ 3) *
        ((P.card : ℝ) ^ (2 / 3 : ℝ) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) +
          (P.card : ℝ) + (𝒞.card : ℝ)) := by
    have hMd_nn : 0 ≤ (M : ℝ) * (d : ℝ) ^ 3 :=
      mul_nonneg (Nat.cast_nonneg M) (pow_nonneg (Nat.cast_nonneg d) 3)
    nlinarith
  linarith

end Corollaries

end PlanarIncidence
