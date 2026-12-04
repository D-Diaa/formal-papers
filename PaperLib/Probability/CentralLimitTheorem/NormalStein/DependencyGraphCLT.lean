module

public import PaperLib.Combinatorics.SimpleGraph.RandomGraph
public import PaperLib.Probability.CentralLimitTheorem.NormalStein.ZeroBiasCouplings
public import PaperLib.Probability.Concentration.MDependent
public import PaperLib.Probability.Independence.DependencyGraph
public import PaperLib.Probability.SteinMethod.LocalDependence
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.Probability.SteinMethod.ZeroBias.Wasserstein
import PaperLib.Statistics.Dependence.Correlation
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Local Dependency Graph Normal `W₁` Approximation and Quantitative CLT Corollaries

Chen–Shao / Baldi–Rinott local dependency graph normal `1`-Wasserstein approximation for sums of
centered random variables `W = ∑ i ∈ V, X i` (`E[X i] = 0`, `Var(W) = 1`) whose dependency graph
`G : SimpleGraph V` has closed neighborhood sizes bounded by `D` (i.e., `∀ i, (N_G[i]).card ≤ D`):
1. Explicit Chen–Shao / Baldi–Rinott `O(D² ∑ E|X_i|³ + D^{3/2} √(∑ E[X_i⁴]))` `1`-Wasserstein
   normal approximation bound (`w1_stdNormal_of_dependencyGraph_fourthMoment` and
   `w1_stdNormal_of_dependencyGraph`).
2. `O(n^{-1/2})` i.i.d. finite-third-moment `1`-Wasserstein central limit theorem
   (`w1_stdNormal_iid_thirdMoment_rate`).
3. Quantitative `m₀`-dependent finite-sequence `1`-Wasserstein central limit theorem
   (`w1_stdNormal_mDependent_rate`) and explicit `1`-dependent moving-sum witness
   (`exists_mDependent_normalApprox_witness`).
4. Explicit Erdős–Rényi `G(n, p)` triangle-count local dependency graph and `1`-Wasserstein
   normal approximation witness (`exists_triangleCount_normalApprox_witness`).

## Main declarations

* `ProbabilityTheory.NormalStein.dependencyNeighborhood`: closed neighborhood
  `insert i (G.neighborFinset i)` in a finite simple graph `G`.
* `ProbabilityTheory.NormalStein.IsDependencyGraph`: dependency graph predicate (`X_i` is
  independent of `{X_j : j ∉ N_G[i]}`).
* `ProbabilityTheory.NormalStein.w1_stdNormal_of_dependencyGraph_fourthMoment`,
  `ProbabilityTheory.NormalStein.w1_stdNormal_of_dependencyGraph`: Chen–Shao / Baldi–Rinott
  `O(D² ∑ E|X_i|³ + D^{3/2} √(∑ E[X_i⁴]))` `W₁` normal approximation theorem.
* `ProbabilityTheory.NormalStein.w1_stdNormal_iid_thirdMoment_rate`: `O(n^{-1/2})` i.i.d.
  finite-third-moment `W₁` Berry–Esseen CLT.
* `ProbabilityTheory.NormalStein.w1_stdNormal_mDependent_rate`,
  `ProbabilityTheory.NormalStein.exists_mDependent_normalApprox_witness`: `m₀`-dependent `W₁` CLT
  and non-vacuity witness.
* `ProbabilityTheory.NormalStein.exists_isDependencyGraph_witness`,
  `ProbabilityTheory.NormalStein.not_isDependencyGraph_witness`,
  `ProbabilityTheory.NormalStein.exists_triangleCount_normalApprox_witness`: positive, negative,
  and Erdős–Rényi `G(n, p)` triangle-count normal approximation witnesses.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set SimpleGraph
open scoped BigOperators ContDiff ENNReal NNReal Topology

namespace ProbabilityTheory

namespace NormalStein

/-! ### 1. Dependency Graphs and Closed Neighborhoods -/

section DependencyGraphDefs

variable {V Ω : Type*} [MeasurableSpace Ω]

/-- Closed dependency neighborhood `N_G[i] := insert i (G.neighborFinset i)` of `i : V` in a
simple graph `G`. -/
def dependencyNeighborhood (G : SimpleGraph V) [DecidableEq V] [Fintype V]
    [DecidableRel G.Adj] (i : V) : Finset V :=
  insert i (G.neighborFinset i)

/-- Definitional unfolding of `ProbabilityTheory.NormalStein.dependencyNeighborhood`. -/
lemma dependencyNeighborhood_def (G : SimpleGraph V) [DecidableEq V] [Fintype V]
    [DecidableRel G.Adj] (i : V) :
    dependencyNeighborhood G i = insert i (G.neighborFinset i) := rfl

/-- Membership characterization for `dependencyNeighborhood G i`. -/
@[simp, grind =]
theorem dependencyNeighborhood_mem_iff (G : SimpleGraph V) [DecidableEq V] [Fintype V]
    [DecidableRel G.Adj] (i j : V) :
    j ∈ dependencyNeighborhood G i ↔ j = i ∨ G.Adj i j := by
  simp [dependencyNeighborhood]

/-- Every vertex `i` belongs to its own closed neighborhood `dependencyNeighborhood G i`. -/
theorem dependencyNeighborhood_self (G : SimpleGraph V) [DecidableEq V] [Fintype V]
    [DecidableRel G.Adj] (i : V) :
    i ∈ dependencyNeighborhood G i :=
  Finset.mem_insert_self i _

/-- Cardinality bound `(dependencyNeighborhood G i).card ≤ G.degree i + 1`. -/
theorem dependencyNeighborhood_card_le (G : SimpleGraph V) [DecidableEq V] [Fintype V]
    [DecidableRel G.Adj] (i : V) :
    (dependencyNeighborhood G i).card ≤ G.degree i + 1 := by
  rw [dependencyNeighborhood_def, ← G.card_neighborFinset_eq_degree]
  exact Finset.card_insert_le i (G.neighborFinset i)

/-- A simple graph `G` on a vertex set `V` is a dependency graph for `X : V → Ω → ℝ` under `P` if
every `X i` is measurable and, for every disjoint pair of finite subsets `A, B ⊆ V` with no edges
between `A` and `B`, the restricted families `(X a)_{a ∈ A}` and `(X b)_{b ∈ B}` are independent
under `P`. -/
abbrev IsDependencyGraph (G : SimpleGraph V) (P : Measure Ω) (X : V → Ω → ℝ) : Prop :=
  ProbabilityTheory.IsStrongDependencyGraph G X P

/-- Definitional unfolding of `ProbabilityTheory.NormalStein.IsDependencyGraph`. -/
lemma isDependencyGraph_def (G : SimpleGraph V) (P : Measure Ω) (X : V → Ω → ℝ) :
    IsDependencyGraph G P X =
      ((∀ v, Measurable (X v)) ∧
        ∀ A B : Finset V, Disjoint A B → (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) →
          IndepFun (fun x (a : A) ↦ X a.1 x) (fun x (b : B) ↦ X b.1 x) P) :=
  ProbabilityTheory.isStrongDependencyGraph_def G X P

/-- Logical equivalence characterizing `IsDependencyGraph G P X`. -/
theorem isDependencyGraph_iff {G : SimpleGraph V} {P : Measure Ω} {X : V → Ω → ℝ} :
    IsDependencyGraph G P X ↔
      (∀ v, Measurable (X v)) ∧
        ∀ A B : Finset V, Disjoint A B → (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) →
          IndepFun (fun x (a : A) ↦ X a.1 x) (fun x (b : B) ↦ X b.1 x) P :=
  ProbabilityTheory.isStrongDependencyGraph_iff

/-- Every `IsDependencyGraph G P X` induces local-dependence neighborhoods
`A i := dependencyNeighborhood G i` (`ProbabilityTheory.IsLocalDependencyNeighborhood`). -/
theorem IsDependencyGraph.isLocalDependencyNeighborhood [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Measure Ω} {X : V → Ω → ℝ}
    (h : IsDependencyGraph G P X) :
    ProbabilityTheory.IsLocalDependencyNeighborhood P X (dependencyNeighborhood G) := by
  rw [ProbabilityTheory.isLocalDependencyNeighborhood_iff_compl]
  refine ⟨h.measurable, fun i ↦ ?_⟩
  let A : Finset V := {i}
  let B : Finset V := (dependencyNeighborhood G i)ᶜ
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun a ha hb ↦ by
    rw [Finset.mem_singleton] at ha
    rw [ha] at hb
    exact (Finset.mem_compl.mp hb) (dependencyNeighborhood_self G i)
  have hadj : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := fun a ha b hb hadj_ab ↦ by
    rw [Finset.mem_singleton] at ha
    rw [ha] at hadj_ab
    exact (Finset.mem_compl.mp hb) ((dependencyNeighborhood_mem_iff G i b).mpr (Or.inr hadj_ab))
  have hind := h.indepFun_finset hAB hadj
  let φ₁ : (A → ℝ) → ℝ := fun f ↦ f ⟨i, Finset.mem_singleton_self i⟩
  have hφ₁ : Measurable φ₁ := measurable_pi_apply _
  let φ₂ : (B → ℝ) → ℝ := fun f ↦ ∑ b : B, f b
  have hφ₂ : Measurable φ₂ := Finset.measurable_sum Finset.univ fun _ _ ↦ measurable_pi_apply _
  refine (hind.comp hφ₁ hφ₂).congr (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun x ↦ ?_)
  dsimp only [Function.comp_apply, φ₂]
  exact Finset.sum_attach B (fun b ↦ X b x)

end DependencyGraphDefs

/-! ### 2. Chen–Shao / Baldi–Rinott Local Dependency Graph `W₁` Normal Approximation -/

section DependencyGraphBound

private lemma integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun u ↦ ∑ i ∈ s, f i u) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have h1 : Integrable (fun u ↦ f a u + ∑ i ∈ t, f i u) P :=
      (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    refine h1.congr (ae_of_all _ fun u ↦ ?_)
    simp [Finset.sum_insert ha]

private lemma abs_sum_sq_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    |∑ i ∈ s, f i| ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, |f i| ^ 2 := by
  have h : (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := sq_sum_le_card_mul_sum_sq
  simp_rw [sq_abs]
  exact h

private lemma integral_abs_mul_neighborhood_sq_le {Ω V : Type*} [MeasurableSpace Ω] [DecidableEq V]
    [Fintype V] [Nonempty V] {P : Measure Ω} {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : V → Ω → ℝ} {D : ℝ}
    (hD : ∀ i : V, ((dependencyNeighborhood G i).card : ℝ) ≤ D)
    (h3 : ∀ i : V, MemLp (X i) 3 P) (hmeas : ∀ i : V, Measurable (X i)) :
    ∑ i : V, ∫ x, |X i x * (∑ j ∈ dependencyNeighborhood G i, X j x) ^ 2| ∂P ≤
      D ^ 2 * ∑ i : V, ∫ x, |X i x| ^ 3 ∂P := by
  let N : V → Finset V := dependencyNeighborhood G
  have hD_nn : 0 ≤ D := (Nat.cast_nonneg _).trans (hD (Classical.arbitrary V))
  have hX3_int : ∀ i : V, Integrable (fun x ↦ |X i x| ^ 3) P := fun i ↦ by
    simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat] using
      (h3 i).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
  have hpt : ∀ (i : V) (x : Ω),
      |X i x * (∑ j ∈ N i, X j x) ^ 2| ≤
        D * ∑ j ∈ N i, ((1 / 3 : ℝ) * |X i x| ^ 3 + (2 / 3 : ℝ) * |X j x| ^ 3) := by
    intro i x
    have hsq1 : |∑ j ∈ N i, X j x| ^ 2 ≤ ((N i).card : ℝ) * ∑ j ∈ N i, |X j x| ^ 2 :=
      abs_sum_sq_le_card_mul_sum_sq (N i) (fun j ↦ X j x)
    have hsq2 : (∑ j ∈ N i, X j x) ^ 2 ≤ D * ∑ j ∈ N i, |X j x| ^ 2 := by
      rw [← sq_abs]
      exact hsq1.trans (mul_le_mul_of_nonneg_right (hD i)
        (Finset.sum_nonneg fun j _ ↦ sq_nonneg |X j x|))
    rw [abs_mul, abs_of_nonneg (sq_nonneg (∑ j ∈ N i, X j x))]
    calc |X i x| * (∑ j ∈ N i, X j x) ^ 2
        ≤ |X i x| * (D * ∑ j ∈ N i, |X j x| ^ 2) :=
          mul_le_mul_of_nonneg_left hsq2 (abs_nonneg _)
      _ = D * ∑ j ∈ N i, |X i x| * |X j x| ^ 2 := by
          rw [← mul_assoc, mul_comm |X i x| D, mul_assoc, Finset.mul_sum]
      _ ≤ D * ∑ j ∈ N i, ((1 / 3 : ℝ) * |X i x| ^ 3 + (2 / 3 : ℝ) * |X j x| ^ 3) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hD_nn
          have ha : 0 ≤ |X i x| := abs_nonneg _
          have hb : 0 ≤ |X j x| := abs_nonneg _
          have hfac : (1 / 3 : ℝ) * |X i x| ^ 3 + (2 / 3 : ℝ) * |X j x| ^ 3 -
              |X i x| * |X j x| ^ 2 =
              (1 / 3 : ℝ) * (|X i x| - |X j x|) ^ 2 * (|X i x| + 2 * |X j x|) := by ring
          linarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 3)
            (sq_nonneg (|X i x| - |X j x|))) (by linarith : 0 ≤ |X i x| + 2 * |X j x|)]
  have hmem_symm : ∀ i j : V, j ∈ N i ↔ i ∈ N j := fun i j ↦ by
    simp only [N, dependencyNeighborhood_mem_iff]
    exact ⟨fun h ↦ h.elim (fun hji ↦ Or.inl hji.symm) (fun hij ↦ Or.inr hij.symm),
      fun h ↦ h.elim (fun hij ↦ Or.inl hij.symm) (fun hji ↦ Or.inr hji.symm)⟩
  have hterm_le : ∀ i : V,
      ∫ x, |X i x * (∑ j ∈ N i, X j x) ^ 2| ∂P ≤
        D * ∑ j ∈ N i, ((1 / 3 : ℝ) * (∫ x, |X i x| ^ 3 ∂P) +
          (2 / 3 : ℝ) * (∫ x, |X j x| ^ 3 ∂P)) := fun i ↦ by
    have hint_j : ∀ j ∈ N i,
        Integrable (fun x ↦ (1 / 3 : ℝ) * |X i x| ^ 3 + (2 / 3 : ℝ) * |X j x| ^ 3) P :=
      fun j _ ↦ ((hX3_int i).const_mul (1 / 3 : ℝ)).add ((hX3_int j).const_mul (2 / 3 : ℝ))
    have hR_int : Integrable (fun x ↦
        D * ∑ j ∈ N i, ((1 / 3 : ℝ) * |X i x| ^ 3 + (2 / 3 : ℝ) * |X j x| ^ 3)) P :=
      (integrable_sum_finset (N i) hint_j).const_mul D
    have hL_int : Integrable (fun x ↦ |X i x * (∑ j ∈ N i, X j x) ^ 2|) P := by
      refine Integrable.mono' hR_int
        ((hmeas i).mul ((Finset.measurable_sum (N i) fun j _ ↦
          hmeas j).pow_const 2)).norm.aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact hpt i x
    refine (integral_mono hL_int hR_int (hpt i)).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum (N i) hint_j]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_add ((hX3_int i).const_mul _) ((hX3_int j).const_mul _),
      integral_const_mul, integral_const_mul]
  calc ∑ i : V, ∫ x, |X i x * (∑ j ∈ N i, X j x) ^ 2| ∂P
      ≤ ∑ i : V, D * ∑ j ∈ N i, ((1 / 3 : ℝ) * (∫ x, |X i x| ^ 3 ∂P) +
          (2 / 3 : ℝ) * (∫ x, |X j x| ^ 3 ∂P)) := Finset.sum_le_sum fun i _ ↦ hterm_le i
    _ = D * ((1 / 3 : ℝ) * (∑ i : V, ((N i).card : ℝ) * ∫ x, |X i x| ^ 3 ∂P) +
          (2 / 3 : ℝ) * (∑ j : V, ((N j).card : ℝ) * ∫ x, |X j x| ^ 3 ∂P)) := by
        rw [← Finset.mul_sum]
        congr 1
        simp_rw [Finset.sum_add_distrib]
        congr 1
        · simp_rw [Finset.sum_const, nsmul_eq_mul]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        · simp_rw [← Finset.mul_sum]
          congr 1
          let f : V → V → ℝ := fun i j ↦ if j ∈ N i then ∫ x, |X j x| ^ 3 ∂P else 0
          have hL : (∑ i : V, ∑ j ∈ N i, ∫ x, |X j x| ^ 3 ∂P) = ∑ i : V, ∑ j : V, f i j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by ext j; simp) fun j _ ↦ rfl
          have hR : (∑ j : V, ((N j).card : ℝ) * ∫ x, |X j x| ^ 3 ∂P) =
              ∑ j : V, ∑ i : V, f i j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hcard : (N j).card = (Finset.univ.filter fun i : V ↦ j ∈ N i).card := by
              congr 1; ext i; simp [hmem_symm i j]
            rw [hcard, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_filter]
          rw [hL, hR, Finset.sum_comm]
    _ ≤ D * ((1 / 3 : ℝ) * (∑ i : V, D * ∫ x, |X i x| ^ 3 ∂P) +
          (2 / 3 : ℝ) * (∑ j : V, D * ∫ x, |X j x| ^ 3 ∂P)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hD i)
              (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3)) (by positivity))
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (hD j)
              (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3)) (by positivity))) hD_nn
    _ = D ^ 2 * ∑ i : V, ∫ x, |X i x| ^ 3 ∂P := by
        simp_rw [← Finset.mul_sum]; ring

private def depEdgeSet {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (V × V) :=
  Finset.univ.filter fun p : V × V ↦ p.2 ∈ dependencyNeighborhood G p.1

private lemma mem_dependencyNeighborhood_symm {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) :
    b ∈ dependencyNeighborhood G a ↔ a ∈ dependencyNeighborhood G b := by
  simp only [dependencyNeighborhood_mem_iff]
  exact ⟨fun h ↦ h.elim (fun hba ↦ Or.inl hba.symm) (fun hab ↦ Or.inr hab.symm),
    fun h ↦ h.elim (fun hab ↦ Or.inl hab.symm) (fun hba ↦ Or.inr hba.symm)⟩

private abbrev depPairAdj {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p q : V × V) : Prop :=
  q.1 ∈ dependencyNeighborhood G p.1 ∨ q.1 ∈ dependencyNeighborhood G p.2 ∨
    q.2 ∈ dependencyNeighborhood G p.1 ∨ q.2 ∈ dependencyNeighborhood G p.2

private lemma depPairAdj_symm {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p q : V × V) : depPairAdj G p q ↔ depPairAdj G q p := by
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl ((mem_dependencyNeighborhood_symm G _ _).mp h)
    · exact Or.inr (Or.inr (Or.inl ((mem_dependencyNeighborhood_symm G _ _).mp h)))
    · exact Or.inr (Or.inl ((mem_dependencyNeighborhood_symm G _ _).mp h))
    · exact Or.inr (Or.inr (Or.inr ((mem_dependencyNeighborhood_symm G _ _).mp h)))
  · rintro (h | h | h | h)
    · exact Or.inl ((mem_dependencyNeighborhood_symm G _ _).mp h)
    · exact Or.inr (Or.inr (Or.inl ((mem_dependencyNeighborhood_symm G _ _).mp h)))
    · exact Or.inr (Or.inl ((mem_dependencyNeighborhood_symm G _ _).mp h))
    · exact Or.inr (Or.inr (Or.inr ((mem_dependencyNeighborhood_symm G _ _).mp h)))

private lemma depEdgeSet_filter_card_le {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℝ} (hD_nn : 0 ≤ D)
    (hD : ∀ i : V, ((dependencyNeighborhood G i).card : ℝ) ≤ D) (p : V × V) :
    (((depEdgeSet G).filter fun q : V × V ↦ depPairAdj G p q).card : ℝ) ≤ 4 * D ^ 2 := by
  classical
  have hcard_fst : ∀ v : V,
      (((depEdgeSet G).filter fun q : V × V ↦ q.1 ∈ dependencyNeighborhood G v).card : ℝ) ≤
        D ^ 2 := by
    intro v
    have hsub : (depEdgeSet G).filter (fun q : V × V ↦ q.1 ∈ dependencyNeighborhood G v) ⊆
        (dependencyNeighborhood G v).biUnion fun a ↦
          (dependencyNeighborhood G a).map ⟨fun b ↦ (a, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
      intro q hq
      simp only [Finset.mem_filter, depEdgeSet, Finset.mem_univ, true_and] at hq
      exact Finset.mem_biUnion.mpr ⟨q.1, hq.2, Finset.mem_map.mpr ⟨q.2, hq.1, rfl⟩⟩
    have hle : ((depEdgeSet G).filter fun q : V × V ↦ q.1 ∈ dependencyNeighborhood G v).card ≤
        ∑ a ∈ dependencyNeighborhood G v, (dependencyNeighborhood G a).card :=
      (Finset.card_le_card hsub).trans
        (Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl fun _ _ ↦ Finset.card_map _))
    have hleR : (((depEdgeSet G).filter fun q : V × V ↦
        q.1 ∈ dependencyNeighborhood G v).card : ℝ) ≤
        ∑ a ∈ dependencyNeighborhood G v, ((dependencyNeighborhood G a).card : ℝ) := by
      exact_mod_cast hle
    calc (((depEdgeSet G).filter fun q : V × V ↦ q.1 ∈ dependencyNeighborhood G v).card : ℝ)
        ≤ ∑ a ∈ dependencyNeighborhood G v, ((dependencyNeighborhood G a).card : ℝ) := hleR
      _ ≤ ∑ _a ∈ dependencyNeighborhood G v, D := Finset.sum_le_sum fun a _ ↦ hD a
      _ = ((dependencyNeighborhood G v).card : ℝ) * D := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D * D := mul_le_mul_of_nonneg_right (hD v) hD_nn
      _ = D ^ 2 := (sq D).symm
  have hcard_snd : ∀ v : V,
      (((depEdgeSet G).filter fun q : V × V ↦ q.2 ∈ dependencyNeighborhood G v).card : ℝ) ≤
        D ^ 2 := by
    intro v
    have hsub : (depEdgeSet G).filter (fun q : V × V ↦ q.2 ∈ dependencyNeighborhood G v) ⊆
        (dependencyNeighborhood G v).biUnion fun b ↦
          (dependencyNeighborhood G b).map ⟨fun a ↦ (a, b), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
      intro q hq
      simp only [Finset.mem_filter, depEdgeSet, Finset.mem_univ, true_and] at hq
      exact Finset.mem_biUnion.mpr ⟨q.2, hq.2, Finset.mem_map.mpr
        ⟨q.1, (mem_dependencyNeighborhood_symm G q.1 q.2).mp hq.1, rfl⟩⟩
    have hle : ((depEdgeSet G).filter fun q : V × V ↦ q.2 ∈ dependencyNeighborhood G v).card ≤
        ∑ b ∈ dependencyNeighborhood G v, (dependencyNeighborhood G b).card :=
      (Finset.card_le_card hsub).trans
        (Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl fun _ _ ↦ Finset.card_map _))
    have hleR : (((depEdgeSet G).filter fun q : V × V ↦
        q.2 ∈ dependencyNeighborhood G v).card : ℝ) ≤
        ∑ b ∈ dependencyNeighborhood G v, ((dependencyNeighborhood G b).card : ℝ) := by
      exact_mod_cast hle
    calc (((depEdgeSet G).filter fun q : V × V ↦ q.2 ∈ dependencyNeighborhood G v).card : ℝ)
        ≤ ∑ b ∈ dependencyNeighborhood G v, ((dependencyNeighborhood G b).card : ℝ) := hleR
      _ ≤ ∑ _b ∈ dependencyNeighborhood G v, D := Finset.sum_le_sum fun b _ ↦ hD b
      _ = ((dependencyNeighborhood G v).card : ℝ) * D := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D * D := mul_le_mul_of_nonneg_right (hD v) hD_nn
      _ = D ^ 2 := (sq D).symm
  let U1 := (depEdgeSet G).filter fun q : V × V ↦ q.1 ∈ dependencyNeighborhood G p.1
  let U2 := (depEdgeSet G).filter fun q : V × V ↦ q.1 ∈ dependencyNeighborhood G p.2
  let U3 := (depEdgeSet G).filter fun q : V × V ↦ q.2 ∈ dependencyNeighborhood G p.1
  let U4 := (depEdgeSet G).filter fun q : V × V ↦ q.2 ∈ dependencyNeighborhood G p.2
  have hsub : (depEdgeSet G).filter (fun q : V × V ↦ depPairAdj G p q) ⊆ U1 ∪ U2 ∪ U3 ∪ U4 := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqE, hdep_q⟩
    simp only [U1, U2, U3, U4, Finset.mem_union, Finset.mem_filter]
    rcases hdep_q with h1 | h2 | h3 | h4
    · exact Or.inl (Or.inl (Or.inl ⟨hqE, h1⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hqE, h2⟩))
    · exact Or.inl (Or.inr ⟨hqE, h3⟩)
    · exact Or.inr ⟨hqE, h4⟩
  have hle_nat : ((depEdgeSet G).filter fun q : V × V ↦ depPairAdj G p q).card ≤
      U1.card + U2.card + U3.card + U4.card := by
    calc ((depEdgeSet G).filter fun q : V × V ↦ depPairAdj G p q).card
        ≤ (U1 ∪ U2 ∪ U3 ∪ U4).card := Finset.card_le_card hsub
      _ ≤ (U1 ∪ U2 ∪ U3).card + U4.card := Finset.card_union_le _ _
      _ ≤ ((U1 ∪ U2).card + U3.card) + U4.card := by gcongr; exact Finset.card_union_le _ _
      _ ≤ ((U1.card + U2.card) + U3.card) + U4.card := by gcongr; exact Finset.card_union_le _ _
  have hle_real : (((depEdgeSet G).filter fun q : V × V ↦ depPairAdj G p q).card : ℝ) ≤
      (U1.card : ℝ) + (U2.card : ℝ) + (U3.card : ℝ) + (U4.card : ℝ) := by exact_mod_cast hle_nat
  linarith [hcard_fst p.1, hcard_fst p.2, hcard_snd p.1, hcard_snd p.2]

private lemma cov_pair_prod_eq_zero {Ω V : Type*} [MeasurableSpace Ω] [DecidableEq V] [Fintype V]
    {P : Measure Ω} {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : V → Ω → ℝ} (hdep : IsDependencyGraph G P X)
    {p q : V × V} (hZ2p : MemLp (fun u ↦ X p.1 u * X p.2 u) 2 P)
    (hZ2q : MemLp (fun u ↦ X q.1 u * X q.2 u) 2 P) (hndep : ¬ depPairAdj G p q) :
    cov[fun u ↦ X p.1 u * X p.2 u, fun u ↦ X q.1 u * X q.2 u; P] = 0 := by
  let A : Finset V := {p.1, p.2}
  let B : Finset V := {q.1, q.2}
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun a ha hb ↦ by
    simp only [A, B, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with h | h
    · exact hndep (Or.inl (h ▸ dependencyNeighborhood_self G _))
    · exact hndep (Or.inr (Or.inr (Or.inl (h ▸ dependencyNeighborhood_self G _))))
    · exact hndep (Or.inr (Or.inl (h ▸ dependencyNeighborhood_self G _)))
    · exact hndep (Or.inr (Or.inr (Or.inr (h ▸ dependencyNeighborhood_self G _))))
  have hadj : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := fun a ha b hb hadj_ab ↦ by
    simp only [A, B, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hndep (Or.inl ((dependencyNeighborhood_mem_iff G _ _).mpr (Or.inr hadj_ab)))
    · exact hndep
        (Or.inr (Or.inr (Or.inl ((dependencyNeighborhood_mem_iff G _ _).mpr (Or.inr hadj_ab)))))
    · exact hndep (Or.inr (Or.inl ((dependencyNeighborhood_mem_iff G _ _).mpr (Or.inr hadj_ab))))
    · exact hndep
        (Or.inr (Or.inr (Or.inr ((dependencyNeighborhood_mem_iff G _ _).mpr (Or.inr hadj_ab)))))
  have hind := hdep.indepFun_finset hdisj hadj
  let φ₁ : (A → ℝ) → ℝ := fun f ↦
    f ⟨p.1, Finset.mem_insert_self _ _⟩ *
      f ⟨p.2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hφ₁ : Measurable φ₁ := (measurable_pi_apply _).mul (measurable_pi_apply _)
  let φ₂ : (B → ℝ) → ℝ := fun f ↦
    f ⟨q.1, Finset.mem_insert_self _ _⟩ *
      f ⟨q.2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hφ₂ : Measurable φ₂ := (measurable_pi_apply _).mul (measurable_pi_apply _)
  exact (hind.comp hφ₁ hφ₂).covariance_eq_zero hZ2p hZ2q

private lemma variance_sum_neighborhood_prod_le {Ω V : Type*} [MeasurableSpace Ω] [DecidableEq V]
    [Fintype V] [Nonempty V] {P : Measure Ω} [IsProbabilityMeasure P] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : V → Ω → ℝ} {D : ℝ}
    (hD : ∀ i : V, ((dependencyNeighborhood G i).card : ℝ) ≤ D)
    (hdep : IsDependencyGraph G P X) (h4 : ∀ i : V, MemLp (X i) 4 P) :
    variance (fun u ↦ ∑ i : V, X i u * (∑ j ∈ dependencyNeighborhood G i, X j u)) P ≤
      4 * D ^ 3 * ∑ i : V, ∫ u, X i u ^ 4 ∂P := by
  classical
  have hD_nn : 0 ≤ D := (Nat.cast_nonneg _).trans (hD (Classical.arbitrary V))
  have hX4_int : ∀ i : V, Integrable (fun u ↦ X i u ^ 4) P := fun i ↦ by
    simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat, abs_pow,
      sq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul] using
      (h4 i).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
  have hX4_nonneg : ∀ i : V, 0 ≤ ∫ u, X i u ^ 4 ∂P := fun i ↦
    integral_nonneg fun u ↦ by positivity
  let Z : depEdgeSet G → Ω → ℝ := fun p u ↦ X p.1.1 u * X p.1.2 u
  have hZ_meas : ∀ p : depEdgeSet G, Measurable (Z p) := fun p ↦
    (hdep.measurable p.1.1).mul (hdep.measurable p.1.2)
  have hZ2 : ∀ p : depEdgeSet G, MemLp (Z p) 2 P := fun p ↦ by
    refine (memLp_two_iff_integrable_sq_norm (hZ_meas p).aestronglyMeasurable).mpr ?_
    refine (((hX4_int p.1.1).add (hX4_int p.1.2)).const_mul (1 / 2 : ℝ)).mono'
      ((hZ_meas p).norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    simp only [Real.norm_eq_abs, sq_abs, Pi.add_apply, Z]
    have h1 : (X p.1.1 u * X p.1.2 u) ^ 2 ≤ (1 / 2 : ℝ) * (X p.1.1 u ^ 4 + X p.1.2 u ^ 4) := by
      nlinarith [sq_nonneg (X p.1.1 u ^ 2 - X p.1.2 u ^ 2)]
    rwa [abs_of_nonneg (sq_nonneg _)]
  have hsum_eq : (fun u ↦ ∑ i : V, X i u * (∑ j ∈ dependencyNeighborhood G i, X j u)) =
      ∑ p : depEdgeSet G, Z p := by
    ext u
    simp only [Finset.sum_apply, Z]
    have h1 : (∑ i : V, X i u * ∑ j ∈ dependencyNeighborhood G i, X j u) =
        ∑ p : V × V, if p.2 ∈ dependencyNeighborhood G p.1 then X p.1 u * X p.2 u else 0 := by
      simp_rw [Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext j; simp) fun j _ ↦ rfl
    rw [h1, ← Finset.sum_filter]
    exact (Finset.sum_coe_sort (depEdgeSet G) (fun p : V × V ↦ X p.1 u * X p.2 u)).symm
  let S : depEdgeSet G → Finset (depEdgeSet G) :=
    fun p ↦ Finset.univ.filter fun q ↦ depPairAdj G p.1 q.1
  have hS_symm : ∀ p q : depEdgeSet G, q ∈ S p ↔ p ∈ S q := fun p q ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact depPairAdj_symm G p.1 q.1
  have hS_card : ∀ p : depEdgeSet G, ((S p).card : ℝ) ≤ 4 * D ^ 2 := fun p ↦ by
    have hcard_eq : (S p).card =
        ((depEdgeSet G).filter fun q : V × V ↦ depPairAdj G p.1 q).card := by
      rw [← Finset.card_image_of_injective (S p) Subtype.val_injective]
      congr 1
      ext q
      simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
      exact ⟨fun ⟨a, ha, hadj, hqa⟩ ↦ hqa ▸ ⟨ha, hadj⟩, fun ⟨hq, hadj⟩ ↦ ⟨q, hq, hadj, rfl⟩⟩
    rw [hcard_eq]
    exact depEdgeSet_filter_card_le G hD_nn hD p.1
  have hvar_diag : variance (fun u ↦ ∑ i : V, X i u * (∑ j ∈ dependencyNeighborhood G i, X j u)) P ≤
      ∑ p : depEdgeSet G, ((S p).card : ℝ) * variance (Z p) P := by
    rw [hsum_eq, variance_sum hZ2]
    have hsplit : ∀ p : depEdgeSet G,
        (∑ q : depEdgeSet G, cov[Z p, Z q; P]) = ∑ q ∈ S p, cov[Z p, Z q; P] := by
      intro p
      symm
      refine Finset.sum_subset (Finset.subset_univ (S p)) fun q _ hq ↦ ?_
      have hndep : ¬ depPairAdj G p.1 q.1 :=
        fun h ↦ hq (Finset.mem_filter.mpr ⟨Finset.mem_univ q, h⟩)
      exact cov_pair_prod_eq_zero hdep (hZ2 p) (hZ2 q) hndep
    simp_rw [hsplit]
    have hcs : ∀ p q : depEdgeSet G, cov[Z p, Z q; P] ≤
        (1 / 2 : ℝ) * (variance (Z p) P + variance (Z q) P) := fun p q ↦ by
      have h1 := (ProbabilityTheory.abs_covariance_le_sqrt_variance_mul (hZ2 p) (hZ2 q)).trans'
        (le_abs_self _)
      have h2 := sq_nonneg (√(variance (Z p) P) - √(variance (Z q) P))
      have h3 : 2 * (√(variance (Z p) P) * √(variance (Z q) P)) ≤
          variance (Z p) P + variance (Z q) P := by
        nlinarith [sq_sqrt (variance_nonneg (Z p) P), sq_sqrt (variance_nonneg (Z q) P)]
      linarith
    calc ∑ p : depEdgeSet G, ∑ q ∈ S p, cov[Z p, Z q; P]
        ≤ ∑ p : depEdgeSet G, ∑ q ∈ S p, (1 / 2 : ℝ) * (variance (Z p) P + variance (Z q) P) :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hcs p q
      _ = ∑ p : depEdgeSet G, ((S p).card : ℝ) * variance (Z p) P := by
          have hdist : (∑ p : depEdgeSet G, ∑ q ∈ S p,
              (1 / 2 : ℝ) * (variance (Z p) P + variance (Z q) P)) =
              (1 / 2 : ℝ) * (∑ p : depEdgeSet G, ((S p).card : ℝ) * variance (Z p) P) +
              (1 / 2 : ℝ) * (∑ p : depEdgeSet G, ∑ q ∈ S p, variance (Z q) P) := by
            simp_rw [← Finset.mul_sum]
            rw [← mul_add, ← Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          let f : depEdgeSet G → depEdgeSet G → ℝ :=
            fun p q ↦ if q ∈ S p then variance (Z q) P else 0
          have hcomm : (∑ p : depEdgeSet G, ∑ q ∈ S p, variance (Z q) P) =
              ∑ q : depEdgeSet G, ((S q).card : ℝ) * variance (Z q) P := by
            have hL : (∑ p : depEdgeSet G, ∑ q ∈ S p, variance (Z q) P) =
                ∑ p : depEdgeSet G, ∑ q : depEdgeSet G, f p q := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr (by ext q; simp) fun q _ ↦ rfl
            have hR : (∑ q : depEdgeSet G, ((S q).card : ℝ) * variance (Z q) P) =
                ∑ q : depEdgeSet G, ∑ p : depEdgeSet G, f p q := by
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              have hcard : (S q).card = (Finset.univ.filter fun p : depEdgeSet G ↦ q ∈ S p).card :=
                by congr 1; ext p; simp [hS_symm p q]
              rw [hcard, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_filter]
            rw [hL, hR, Finset.sum_comm]
          rw [hdist, hcomm]
          ring
  have hvarZ_le : ∀ p : depEdgeSet G, variance (Z p) P ≤
      (1 / 2 : ℝ) * (∫ u, X p.1.1 u ^ 4 ∂P + ∫ u, X p.1.2 u ^ 4 ∂P) := fun p ↦ by
    have hvar_le_sq : variance (Z p) P ≤ ∫ u, Z p u ^ 2 ∂P := by
      rw [variance_eq_sub (hZ2 p)]
      dsimp only [Pi.pow_apply]
      linarith [sq_nonneg (∫ u, Z p u ∂P)]
    have hZsq_int : Integrable (fun u ↦ Z p u ^ 2) P := by
      simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat, sq_abs] using
        (hZ2 p).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
    have hZsq_le : ∫ u, Z p u ^ 2 ∂P ≤
        (1 / 2 : ℝ) * (∫ u, X p.1.1 u ^ 4 ∂P + ∫ u, X p.1.2 u ^ 4 ∂P) := by
      rw [← integral_add (hX4_int p.1.1) (hX4_int p.1.2), ← integral_const_mul]
      refine integral_mono hZsq_int (((hX4_int p.1.1).add (hX4_int p.1.2)).const_mul _) fun u ↦ ?_
      dsimp only [Z]
      nlinarith [sq_nonneg (X p.1.1 u ^ 2 - X p.1.2 u ^ 2)]
    linarith
  have hsum_varZ : ∑ p : depEdgeSet G, variance (Z p) P ≤ D * ∑ i : V, ∫ u, X i u ^ 4 ∂P := by
    have hsum_EN : (∑ p : depEdgeSet G,
        (1 / 2 : ℝ) * (∫ u, X p.1.1 u ^ 4 ∂P + ∫ u, X p.1.2 u ^ 4 ∂P)) =
        ∑ i : V, ((dependencyNeighborhood G i).card : ℝ) * ∫ u, X i u ^ 4 ∂P := by
      have h1 : (∑ p : depEdgeSet G,
          (1 / 2 : ℝ) * (∫ u, X p.1.1 u ^ 4 ∂P + ∫ u, X p.1.2 u ^ 4 ∂P)) =
          ∑ p ∈ depEdgeSet G, (1 / 2 : ℝ) * (∫ u, X p.1 u ^ 4 ∂P + ∫ u, X p.2 u ^ 4 ∂P) :=
        Finset.sum_coe_sort (depEdgeSet G) (fun p : V × V ↦
          (1 / 2 : ℝ) * (∫ u, X p.1 u ^ 4 ∂P + ∫ u, X p.2 u ^ 4 ∂P))
      rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib]
      have hfst : (∑ p ∈ depEdgeSet G, ∫ u, X p.1 u ^ 4 ∂P) =
          ∑ i : V, ((dependencyNeighborhood G i).card : ℝ) * ∫ u, X i u ^ 4 ∂P := by
        rw [depEdgeSet, Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_filter]
        have hfilt : (Finset.univ.filter fun j : V ↦ j ∈ dependencyNeighborhood G i) =
            dependencyNeighborhood G i := by ext j; simp
        rw [hfilt]
        dsimp only
        rw [Finset.sum_const, nsmul_eq_mul]
      have hsnd : (∑ p ∈ depEdgeSet G, ∫ u, X p.2 u ^ 4 ∂P) =
          ∑ j : V, ((dependencyNeighborhood G j).card : ℝ) * ∫ u, X j u ^ 4 ∂P := by
        rw [depEdgeSet, Finset.sum_filter, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_filter]
        have hfilt : (Finset.univ.filter fun i : V ↦ j ∈ dependencyNeighborhood G i) =
            dependencyNeighborhood G j := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact mem_dependencyNeighborhood_symm G i j
        rw [hfilt]
        dsimp only
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hfst, hsnd]
      ring
    calc ∑ p : depEdgeSet G, variance (Z p) P
        ≤ ∑ p : depEdgeSet G, (1 / 2 : ℝ) * (∫ u, X p.1.1 u ^ 4 ∂P + ∫ u, X p.1.2 u ^ 4 ∂P) :=
          Finset.sum_le_sum fun p _ ↦ hvarZ_le p
      _ = ∑ i : V, ((dependencyNeighborhood G i).card : ℝ) * ∫ u, X i u ^ 4 ∂P := hsum_EN
      _ ≤ ∑ i : V, D * ∫ u, X i u ^ 4 ∂P :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hD i) (hX4_nonneg i)
      _ = D * ∑ i : V, ∫ u, X i u ^ 4 ∂P := (Finset.mul_sum _ _ _).symm
  calc variance (fun u ↦ ∑ i : V, X i u * (∑ j ∈ dependencyNeighborhood G i, X j u)) P
      ≤ ∑ p : depEdgeSet G, ((S p).card : ℝ) * variance (Z p) P := hvar_diag
    _ ≤ ∑ p : depEdgeSet G, (4 * D ^ 2) * variance (Z p) P :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right (hS_card p) (variance_nonneg _ _)
    _ = (4 * D ^ 2) * ∑ p : depEdgeSet G, variance (Z p) P := (Finset.mul_sum _ _ _).symm
    _ ≤ (4 * D ^ 2) * (D * ∑ i : V, ∫ u, X i u ^ 4 ∂P) :=
        mul_le_mul_of_nonneg_left hsum_varZ (by positivity)
    _ = 4 * D ^ 3 * ∑ i : V, ∫ u, X i u ^ 4 ∂P := by ring

/-- **Chen–Shao / Baldi–Rinott Local Dependency Graph `W₁` Normal Approximation Theorem
(Fourth-Moment Form)**: let `(X i)_{i : V}` be centered random variables (`E[X i] = 0`,
`MemLp (X i) 4 P`) on a finite dependency graph `G : SimpleGraph V` (`IsDependencyGraph G P X`)
whose closed neighborhood sizes satisfy `(dependencyNeighborhood G i).card ≤ D`, and suppose
`W := ∑ i, X i` has unit variance `∫ u, W u ^ 2 ∂P = 1`. Then
`W₁(P.map W, N(0, 1)) ≤ 2 * √(2 / π) * D^{3/2} * √(∑ i, ∫ u, X i u ^ 4 ∂P) +
D² * ∑ i, ∫ u, |X i u| ^ 3 ∂P`. -/
theorem w1_stdNormal_of_dependencyGraph_fourthMoment {Ω V : Type*} [MeasurableSpace Ω]
    [DecidableEq V]
    [Fintype V] {P : Measure Ω} [IsProbabilityMeasure P] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : V → Ω → ℝ} {D : ℝ} (hdep : IsDependencyGraph G P X)
    (hD : ∀ i : V, ((dependencyNeighborhood G i).card : ℝ) ≤ D)
    (h4 : ∀ i : V, MemLp (X i) 4 P) (hm : ∀ i : V, ∫ u, X i u ∂P = 0)
    (hvar : ∫ u, (∑ i, X i u) ^ 2 ∂P = 1) :
    TauCeti.wassersteinEDist 1 (P.map (fun u ↦ ∑ i, X i u)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (2 * sqrt (2 / π) * D ^ ((3 : ℝ) / 2) * √(∑ i : V, ∫ u, X i u ^ 4 ∂P) +
        D ^ 2 * ∑ i : V, ∫ u, |X i u| ^ 3 ∂P) := by
  by_cases hV : IsEmpty V
  · exfalso
    have hvar0 : ∫ u, (∑ i : V, X i u) ^ 2 ∂P = 0 := by simp
    linarith
  have : Nonempty V := not_isEmpty_iff.mp hV
  have hD_nn : 0 ≤ D := (Nat.cast_nonneg _).trans (hD (Classical.arbitrary V))
  have hLD := hdep.isLocalDependencyNeighborhood
  have hbase := ProbabilityTheory.wassersteinEDist_one_localDependence_variance_le hLD h4 hm hvar
  refine hbase.trans (ENNReal.ofReal_le_ofReal ?_)
  have hvar_le := variance_sum_neighborhood_prod_le hD hdep h4
  have hsqrt_D3 : √(D ^ 3) = D ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast D 3, ← Real.rpow_mul hD_nn]
    norm_num
  have hsqrt_le : √(variance (fun u ↦ ∑ i, X i u * localDepNeighborhoodSum
      (dependencyNeighborhood G) X i u) P) ≤
      2 * D ^ ((3 : ℝ) / 2) * √(∑ i : V, ∫ u, X i u ^ 4 ∂P) := by
    have hvar_eq : variance (fun u ↦ ∑ i, X i u * localDepNeighborhoodSum
        (dependencyNeighborhood G) X i u) P =
        variance (fun u ↦ ∑ i : V, X i u * (∑ j ∈ dependencyNeighborhood G i, X j u)) P := rfl
    rw [hvar_eq]
    calc √(variance (fun u ↦ ∑ i : V, X i u * (∑ j ∈ dependencyNeighborhood G i, X j u)) P)
        ≤ √(4 * D ^ 3 * ∑ i : V, ∫ u, X i u ^ 4 ∂P) := sqrt_le_sqrt hvar_le
      _ = √4 * √(D ^ 3) * √(∑ i : V, ∫ u, X i u ^ 4 ∂P) := by
          rw [sqrt_mul (by positivity), sqrt_mul (by norm_num)]
      _ = 2 * D ^ ((3 : ℝ) / 2) * √(∑ i : V, ∫ u, X i u ^ 4 ∂P) := by
          rw [show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
            hsqrt_D3]
  have hcube_le := integral_abs_mul_neighborhood_sq_le hD
    (fun i ↦ (h4 i).mono_exponent (by norm_num)) hdep.measurable
  have hcube_eq : (∑ i : V, ∫ u, |X i u * localDepNeighborhoodSum
      (dependencyNeighborhood G) X i u ^ 2| ∂P) =
      ∑ i : V, ∫ u, |X i u * (∑ j ∈ dependencyNeighborhood G i, X j u) ^ 2| ∂P := rfl
  rw [hcube_eq]
  nlinarith [sqrt_nonneg (2 / π)]

/-- **Chen–Shao / Baldi–Rinott Local Dependency Graph `W₁` Normal Approximation Theorem
(Bounded-Summand Form)**: for uniformly bounded centered random variables `|X i u| ≤ B` on a
finite dependency graph `G : SimpleGraph V` with closed neighborhood sizes `≤ D` and unit total
variance, `W₁(Law(∑ i, X i), N(0, 1)) ≤ 2 * √(2 / π) * D^{3/2} * √(|V| * B⁴) + D² * |V| * B³`. -/
theorem w1_stdNormal_of_dependencyGraph {Ω V : Type*} [MeasurableSpace Ω] [DecidableEq V]
    [Fintype V] {P : Measure Ω} [IsProbabilityMeasure P] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : V → Ω → ℝ} {D B : ℝ} (hdep : IsDependencyGraph G P X)
    (hD : ∀ i : V, ((dependencyNeighborhood G i).card : ℝ) ≤ D)
    (hbdd : ∀ (i : V) (u : Ω), |X i u| ≤ B)
    (hm : ∀ i : V, ∫ u, X i u ∂P = 0) (hvar : ∫ u, (∑ i, X i u) ^ 2 ∂P = 1) :
    TauCeti.wassersteinEDist 1 (P.map (fun u ↦ ∑ i, X i u)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (2 * sqrt (2 / π) * D ^ ((3 : ℝ) / 2) * √((Fintype.card V : ℝ) * B ^ 4) +
        D ^ 2 * (Fintype.card V : ℝ) * B ^ 3) := by
  have h4 : ∀ i : V, MemLp (X i) 4 P := fun i ↦
    MemLp.of_bound (hdep.measurable i).aestronglyMeasurable B
      (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hbdd i u)
  refine (w1_stdNormal_of_dependencyGraph_fourthMoment hdep hD h4 hm hvar).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hsum4 : ∑ i : V, ∫ u, X i u ^ 4 ∂P ≤ (Fintype.card V : ℝ) * B ^ 4 := by
    calc ∑ i : V, ∫ u, X i u ^ 4 ∂P
        ≤ ∑ _i : V, B ^ 4 := Finset.sum_le_sum fun i _ ↦ by
          have hint4 : Integrable (fun u ↦ X i u ^ 4) P := by
            simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat, abs_pow,
              show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs] using
              (h4 i).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
          refine (integral_mono hint4 (integrable_const (B ^ 4)) fun u ↦ ?_).trans_eq
            (by simp [probReal_univ])
          rw [← Even.pow_abs (by decide : Even 4) (X i u)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbdd i u) 4
      _ = (Fintype.card V : ℝ) * B ^ 4 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum3 : ∑ i : V, ∫ u, |X i u| ^ 3 ∂P ≤ (Fintype.card V : ℝ) * B ^ 3 := by
    calc ∑ i : V, ∫ u, |X i u| ^ 3 ∂P
        ≤ ∑ _i : V, B ^ 3 := Finset.sum_le_sum fun i _ ↦ by
          have hint3 : Integrable (fun u ↦ |X i u| ^ 3) P := by
            simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat] using
              ((h4 i).mono_exponent (by norm_num : (3 : ℝ≥0∞) ≤ 4)).integrable_norm_rpow
                (by norm_num) ENNReal.ofNat_ne_top
          refine (integral_mono hint3 (integrable_const (B ^ 3)) fun u ↦
            pow_le_pow_left₀ (abs_nonneg _) (hbdd i u) 3).trans_eq (by simp [probReal_univ])
      _ = (Fintype.card V : ℝ) * B ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hD_nn : 0 ≤ D := by
    by_cases hV : IsEmpty V
    · exfalso
      have hvar0 : ∫ u, (∑ i : V, X i u) ^ 2 ∂P = 0 := by simp
      linarith
    have : Nonempty V := not_isEmpty_iff.mp hV
    exact (Nat.cast_nonneg _).trans (hD (Classical.arbitrary V))
  have h1 : 2 * sqrt (2 / π) * D ^ ((3 : ℝ) / 2) * √(∑ i : V, ∫ u, X i u ^ 4 ∂P) ≤
      2 * sqrt (2 / π) * D ^ ((3 : ℝ) / 2) * √((Fintype.card V : ℝ) * B ^ 4) :=
    mul_le_mul_of_nonneg_left (sqrt_le_sqrt hsum4)
      (mul_nonneg (mul_nonneg zero_le_two (sqrt_nonneg _)) (Real.rpow_nonneg hD_nn _))
  have h2 : D ^ 2 * ∑ i : V, ∫ u, |X i u| ^ 3 ∂P ≤ D ^ 2 * (Fintype.card V : ℝ) * B ^ 3 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum3 (sq_nonneg D)
  linarith

end DependencyGraphBound

/-! ### 3. Quantitative i.i.d., `m`-Dependent, and Random-Graph Normal Approximation Corollaries -/

section CLTCorollaries

/-- **`O(n^{-1/2})` i.i.d. Finite-Third-Moment `W₁` Central Limit Theorem**: if `(X i)_{i : Fin n}`
(`n ≠ 0`) are mutually independent centered random variables with common law `μ`, positive variance
`σ₀² = ∫ x, x ^ 2 ∂μ` (`σ₀ > 0`), and finite third absolute moment `∫ x, |x| ^ 3 ∂μ`, then
`W₁(Law((∑ i, X i) / (σ₀ * √n)), N(0, 1)) ≤ 3 * (∫ |x|^3 ∂μ) / (σ₀ ^ 3 * √n)`. -/
theorem w1_stdNormal_iid_thirdMoment_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} (hn : n ≠ 0)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P)
    (hm : ∫ x, x ∂μ = 0) (h3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    {σ₀ : ℝ} (hσ₀_pos : 0 < σ₀) (hσ₀_sq : σ₀ ^ 2 = ∫ x, x ^ 2 ∂μ) :
    TauCeti.wassersteinEDist 1
        (P.map (fun u ↦ (∑ i, X i u) / (σ₀ * sqrt n))) (gaussianReal 0 1) ≤
      ENNReal.ofReal (3 * (∫ x, |x| ^ 3 ∂μ) / (σ₀ ^ 3 * sqrt n)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  simpa only [Fintype.card_fin] using
    ProbabilityTheory.wassersteinEDist_one_iid_sum_div_gaussianReal_le
      hindep hX hm h3 hσ₀_pos hσ₀_sq

/-- **Quantitative `m₀`-Dependent `W₁` Normal Approximation Theorem**: if `(X i)_{i : Fin n}` is a
centered `m₀`-dependent finite sequence (`ProbabilityTheory.IsMDependent P m₀ X`) of measurable
random variables bounded by `|X i u| ≤ B` with unit total variance `∫ u, (∑ i, X i u) ^ 2 ∂P = 1`,
then the band graph `G` with adjacency `|i - j| ≤ m₀` is a dependency graph with closed
neighborhood size `≤ 2 * m₀ + 1`, yielding
`W₁(Law(∑ i, X i), N(0, 1)) ≤ 2 * √(2 / π) * (2 * m₀ + 1)^{3/2} * √(n * B⁴) +
(2 * m₀ + 1)² * n * B³`. -/
theorem w1_stdNormal_mDependent_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m₀ n : ℕ} {X : Fin n → Ω → ℝ}
    (hmdep : ProbabilityTheory.IsMDependent P m₀ X) (hmeas : ∀ i, Measurable (X i))
    {B : ℝ} (hbdd : ∀ (i : Fin n) (u : Ω), |X i u| ≤ B)
    (hm : ∀ i : Fin n, ∫ u, X i u ∂P = 0) (hvar : ∫ u, (∑ i, X i u) ^ 2 ∂P = 1) :
    TauCeti.wassersteinEDist 1 (P.map (fun u ↦ ∑ i, X i u)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (2 * sqrt (2 / π) * (2 * (m₀ : ℝ) + 1) ^ ((3 : ℝ) / 2) *
          √((n : ℝ) * B ^ 4) +
        (2 * (m₀ : ℝ) + 1) ^ 2 * (n : ℝ) * B ^ 3) := by
  let G : SimpleGraph (Fin n) :=
    { Adj := fun i j ↦ i ≠ j ∧ ((i : ℤ) - (j : ℤ)).natAbs ≤ m₀
      symm := ⟨fun i j ⟨hne, hle⟩ ↦ ⟨hne.symm, by
        rw [← Int.natAbs_neg]; convert hle using 2; ring⟩⟩
      loopless := ⟨fun i ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hdep : IsDependencyGraph G P X := by
    rw [isDependencyGraph_iff]
    refine ⟨hmeas, fun A B hAB hadj ↦ ?_⟩
    refine hmdep.indepFun_finset fun i hi j hj ↦ ?_
    by_contra! hle
    exact hadj i hi j hj ⟨fun hij ↦ Finset.disjoint_left.mp hAB hi (hij ▸ hj), hle⟩
  have hD : ∀ i : Fin n, ((dependencyNeighborhood G i).card : ℝ) ≤ 2 * (m₀ : ℝ) + 1 := by
    intro i
    let S : Finset ℤ := Finset.Icc (-(m₀ : ℤ)) (m₀ : ℤ)
    let f : Fin n → ℤ := fun j ↦ (j.1 : ℤ) - (i.1 : ℤ)
    have hmaps : ∀ j ∈ dependencyNeighborhood G i, f j ∈ S := by
      intro j hj
      rw [dependencyNeighborhood_mem_iff] at hj
      have hdist : ((j.1 : ℤ) - (i.1 : ℤ)).natAbs ≤ m₀ := by
        rcases hj with rfl | ⟨_, hle⟩
        · simp
        · rw [← Int.natAbs_neg]; convert hle using 2; ring
      have hle_int : ((j.1 : ℤ) - (i.1 : ℤ)).natAbs ≤ (m₀ : ℤ) := by exact_mod_cast hdist
      have habs : |(j.1 : ℤ) - (i.1 : ℤ)| ≤ (m₀ : ℤ) := by
        rw [Int.abs_eq_natAbs]
        exact hle_int
      exact Finset.mem_Icc.mpr ⟨neg_le_of_abs_le habs, le_of_abs_le habs⟩
    have hinj : Set.InjOn f (dependencyNeighborhood G i : Set (Fin n)) := by
      intro a _ b _ hab
      dsimp only [f] at hab
      exact Fin.ext (by omega)
    have hcard_le : (dependencyNeighborhood G i).card ≤ S.card :=
      Finset.card_le_card_of_injOn f hmaps hinj
    have hScard : (S.card : ℝ) = 2 * (m₀ : ℝ) + 1 := by
      simp only [S, Int.card_Icc]
      have h1 : (m₀ : ℤ) + 1 - -(m₀ : ℤ) = ((2 * m₀ + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, Int.toNat_natCast]; push_cast; ring
    have h1 : ((dependencyNeighborhood G i).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard_le
    exact h1.trans_eq hScard
  simpa only [Fintype.card_fin] using
    w1_stdNormal_of_dependencyGraph hdep hD hbdd hm hvar

end CLTCorollaries

/-! ### 4. Non-Vacuity, `m`-Dependent Moving-Sum, and Erdős–Rényi Triangle-Count Witnesses -/

section Witnesses

private def fairCoinMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false

private lemma isProbabilityMeasure_fairCoinMeasure : IsProbabilityMeasure fairCoinMeasure := ⟨by
  dsimp only [fairCoinMeasure]
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, ← one_div]
  exact ENNReal.add_halves 1⟩

/-- Positive non-vacuity witness for `IsDependencyGraph`: independent coin flips on `Fin 2`
admit the empty graph `⊥` as a dependency graph. -/
theorem exists_isDependencyGraph_witness :
    ∃ (V Ω : Type) (_ : MeasurableSpace Ω) (_ : DecidableEq V) (_ : Fintype V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : V → Ω → ℝ), @IsDependencyGraph V Ω _ G P X := by
  have : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  let P : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ fairCoinMeasure)
  let X : Fin 2 → (Fin 2 → Bool) → ℝ := fun i u ↦ if u i then 1 else -1
  have hind : iIndepFun X P :=
    (iIndepFun_pi (μ := fun _ : Fin 2 ↦ fairCoinMeasure) (X := fun _ ↦ id)
      fun _ ↦ aemeasurable_id).comp
      (fun _ b ↦ if b then (1 : ℝ) else -1) (fun _ ↦ measurable_of_finite _)
  refine ⟨Fin 2, Fin 2 → Bool, inferInstance, inferInstance, inferInstance, ⊥, inferInstance,
    P, inferInstance, X, ?_⟩
  exact ProbabilityTheory.isStrongDependencyGraph_bot_iff.mpr
    ⟨fun i ↦ measurable_of_finite (X i), hind⟩

/-- Negative non-vacuity witness for `IsDependencyGraph`: identical Rademacher variables `X 0 = X 1`
under fair coin flips fail `IsDependencyGraph ⊥ P X` because non-adjacent vertices `0 ≠ 1` are
dependent. -/
theorem not_isDependencyGraph_witness :
    ∃ (V Ω : Type) (_ : MeasurableSpace Ω) (_ : DecidableEq V) (_ : Fintype V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : V → Ω → ℝ), ¬ @IsDependencyGraph V Ω _ G P X := by
  have : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  let P : Measure Bool := fairCoinMeasure
  let X : Fin 2 → Bool → ℝ := fun _ b ↦ if b then 1 else -1
  refine ⟨Fin 2, Bool, inferInstance, inferInstance, inferInstance, ⊥, inferInstance,
    P, inferInstance, X, fun hdep ↦ ?_⟩
  have hind : IndepFun (X 0) (X 1) P :=
    hdep.indepFun (by simp : ¬ (⊥ : SimpleGraph (Fin 2)).Adj 0 1) (by decide)
  have hmul : ∫ b, X 0 b * X 1 b ∂P = (∫ b, X 0 b ∂P) * ∫ b, X 1 b ∂P :=
    ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind
      (measurable_of_finite (X 0)).aestronglyMeasurable
      (measurable_of_finite (X 1)).aestronglyMeasurable
  have hL : ∫ b, X 0 b * X 1 b ∂P = 1 := by
    rw [integral_fintype Integrable.of_finite]
    simp [P, fairCoinMeasure, X, measureReal_def]
    norm_num
  have hR : ∫ b, X 0 b ∂P = 0 := by
    rw [integral_fintype Integrable.of_finite]
    simp [P, fairCoinMeasure, X, measureReal_def]
  rw [hL, hR, zero_mul] at hmul
  norm_num at hmul

/-- Concrete `1`-dependent moving-sum Rademacher witness achieving quantitative `O(n^{-1/2})` `W₁`
normal approximation via `w1_stdNormal_mDependent_rate` (for `n ≥ 1`, using `2`-block moving sums
`X_i = (Z_i + Z_{i+1}) / √(4n - 2)` on `n + 1` i.i.d. Rademacher variables). -/
theorem exists_mDependent_normalApprox_witness (n : ℕ) [NeZero n] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Fin n → Ω → ℝ),
      ProbabilityTheory.IsMDependent P 1 X ∧
        (2 ≤ n → ¬ ProbabilityTheory.IsMDependent P 0 X) ∧
        (∀ i, ∫ u, X i u ∂P = 0) ∧
        (∫ u, (∑ i, X i u) ^ 2 ∂P = 1) ∧
        (∀ i u, |X i u| ≤ 2 / √(4 * n - 2)) ∧
        TauCeti.wassersteinEDist 1 (P.map (fun u ↦ ∑ i, X i u)) (gaussianReal 0 1) ≤
          ENNReal.ofReal (2 * sqrt (2 / π) * (3 : ℝ) ^ ((3 : ℝ) / 2) *
              √((n : ℝ) * (2 / √(4 * n - 2)) ^ 4) +
            9 * (n : ℝ) * (2 / √(4 * n - 2)) ^ 3) := by
  have : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  let P : Measure (Fin (n + 1) → Bool) := Measure.pi (fun _ : Fin (n + 1) ↦ fairCoinMeasure)
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hsgn_mean : ∫ b, sgn b ∂fairCoinMeasure = 0 := by
    rw [integral_fintype Integrable.of_finite]
    simp [fairCoinMeasure, sgn, measureReal_def]
  have hsgn_sq : ∫ b, sgn b ^ 2 ∂fairCoinMeasure = 1 := by
    rw [integral_fintype Integrable.of_finite]
    simp [fairCoinMeasure, sgn, measureReal_def]
    norm_num
  let Z : Fin (n + 1) → (Fin (n + 1) → Bool) → ℝ := fun k u ↦ sgn (u k)
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦ measurable_of_finite (Z k)
  have hZ_indep : iIndepFun Z P :=
    (iIndepFun_pi (μ := fun _ : Fin (n + 1) ↦ fairCoinMeasure) (X := fun _ ↦ id)
      fun _ ↦ aemeasurable_id).comp
      (fun _ ↦ sgn) (fun _ ↦ measurable_of_finite sgn)
  have hZ_mean : ∀ k, ∫ u, Z k u ∂P = 0 := fun k ↦ by
    have hmp := (MeasureTheory.measurePreserving_eval (fun _ : Fin (n + 1) ↦ fairCoinMeasure)
      k).map_eq
    have hi := hsgn_mean
    rwa [← hmp, integral_map (measurable_pi_apply k).aemeasurable
      (measurable_of_finite sgn).aestronglyMeasurable] at hi
  have hZ_sq : ∀ k, ∫ u, Z k u ^ 2 ∂P = 1 := fun k ↦ by
    have hmp := (MeasureTheory.measurePreserving_eval (fun _ : Fin (n + 1) ↦ fairCoinMeasure)
      k).map_eq
    have hi := hsgn_sq
    rwa [← hmp, integral_map (measurable_pi_apply k).aemeasurable
      ((measurable_of_finite sgn).pow_const 2).aestronglyMeasurable] at hi
  have hZ_abs : ∀ k u, |Z k u| = 1 := fun k u ↦ by dsimp only [Z, sgn]; cases u k <;> norm_num
  have hZ_cov : ∀ j k : Fin (n + 1), j ≠ k → ∫ u, Z j u * Z k u ∂P = 0 := fun j k hjk ↦ by
    rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral (hZ_indep.indepFun hjk)
      (hZ_meas j).aestronglyMeasurable (hZ_meas k).aestronglyMeasurable,
      hZ_mean j, zero_mul]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hdenom_pos : 0 < (4 : ℝ) * n - 2 := by
    linarith [show (1 : ℝ) ≤ n by exact_mod_cast NeZero.pos n]
  set σ : ℝ := √(4 * n - 2)
  have hσ_pos : 0 < σ := sqrt_pos.mpr hdenom_pos
  have hσ_sq : σ ^ 2 = 4 * n - 2 := sq_sqrt hdenom_pos.le
  let X : Fin n → (Fin (n + 1) → Bool) → ℝ :=
    fun i u ↦ (Z ⟨i.1, Nat.lt_succ_of_lt i.2⟩ u + Z ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ u) / σ
  have hmdep : ProbabilityTheory.IsMDependent P 1 X := by
    rw [ProbabilityTheory.isMDependent_iff]
    intro A B hsep
    let supp : Fin n → Finset (Fin (n + 1)) := fun i ↦
      {⟨i.1, Nat.lt_succ_of_lt i.2⟩, ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩}
    let SA : Finset (Fin (n + 1)) := A.biUnion supp
    let SB : Finset (Fin (n + 1)) := B.biUnion supp
    have hdisj : Disjoint SA SB := by
      rw [Finset.disjoint_left]
      intro k hkA hkB
      rcases Finset.mem_biUnion.mp hkA with ⟨i, hi, hki⟩
      rcases Finset.mem_biUnion.mp hkB with ⟨j, hj, hkj⟩
      have hgt := hsep i hi j hj
      simp only [supp, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hki hkj
      omega
    have hind_S : IndepFun (fun u (k : SA) ↦ Z k.1 u) (fun u (k : SB) ↦ Z k.1 u) P :=
      hZ_indep.indepFun_finset SA SB hdisj hZ_meas
    let φA : (SA → ℝ) → (A → ℝ) := fun f i ↦
      (f ⟨⟨i.1.1, Nat.lt_succ_of_lt i.1.2⟩,
          Finset.mem_biUnion.mpr ⟨i.1, i.2, Finset.mem_insert_self _ _⟩⟩ +
        f ⟨⟨i.1.1 + 1, Nat.succ_lt_succ i.1.2⟩,
          Finset.mem_biUnion.mpr ⟨i.1, i.2,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩) / σ
    let φB : (SB → ℝ) → (B → ℝ) := fun f j ↦
      (f ⟨⟨j.1.1, Nat.lt_succ_of_lt j.1.2⟩,
          Finset.mem_biUnion.mpr ⟨j.1, j.2, Finset.mem_insert_self _ _⟩⟩ +
        f ⟨⟨j.1.1 + 1, Nat.succ_lt_succ j.1.2⟩,
          Finset.mem_biUnion.mpr ⟨j.1, j.2,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩) / σ
    have hφA : Measurable φA := measurable_pi_iff.mpr fun _ ↦ by dsimp only [φA]; fun_prop
    have hφB : Measurable φB := measurable_pi_iff.mpr fun _ ↦ by dsimp only [φB]; fun_prop
    exact hind_S.comp hφA hφB
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ measurable_of_finite (X i)
  have hX_mean : ∀ i, ∫ u, X i u ∂P = 0 := fun i ↦ by
    dsimp only [X]
    rw [integral_div, integral_add (Integrable.of_finite) (Integrable.of_finite),
      hZ_mean _, hZ_mean _, add_zero, zero_div]
  have hX_bdd : ∀ i u, |X i u| ≤ 2 / σ := fun i u ↦ by
    dsimp only [X]
    rw [abs_div, abs_of_pos hσ_pos]
    have h1 := hZ_abs ⟨i.1, Nat.lt_succ_of_lt i.2⟩ u
    have h2 := hZ_abs ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ u
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) hσ_pos.le
  have hvar : ∫ u, (∑ i, X i u) ^ 2 ∂P = 1 := by
    have hsum_eq : ∀ u, (∑ i : Fin n, X i u) =
        (Z ⟨0, Nat.zero_lt_succ n⟩ u +
          2 * ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ 0 < k.1 ∧ k.1 < n), Z k u +
          Z ⟨n, Nat.lt_succ_self n⟩ u) / σ := by
      intro u
      rw [← Finset.sum_div]
      congr 1
      have hsplit : (∑ i : Fin n, (Z ⟨i.1, Nat.lt_succ_of_lt i.2⟩ u +
          Z ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ u)) =
          (∑ i : Fin n, Z ⟨i.1, Nat.lt_succ_of_lt i.2⟩ u) +
          ∑ i : Fin n, Z ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ u := Finset.sum_add_distrib
      rw [hsplit]
      have hsum1 : (∑ i : Fin n, Z ⟨i.1, Nat.lt_succ_of_lt i.2⟩ u) =
          Z ⟨0, Nat.zero_lt_succ n⟩ u +
            ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ 0 < k.1 ∧ k.1 < n), Z k u := by
        have hcast : (∑ i : Fin n, Z ⟨i.1, Nat.lt_succ_of_lt i.2⟩ u) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ k.1 < n), Z k u := by
          refine Finset.sum_bij (fun (i : Fin n) _ ↦ (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)))
            (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
            (fun a b _ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hcast]
        let k0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
        have hk0 : k0 ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ k.1 < n) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, NeZero.pos n⟩
        rw [← Finset.add_sum_erase _ _ hk0]
        congr 1
        refine Finset.sum_congr (by
          ext k
          have hk0_val : k0.1 = 0 := rfl
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
            Fin.ext_iff, hk0_val]
          omega) fun _ _ ↦ rfl
      have hsum2 : (∑ i : Fin n, Z ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ u) =
          (∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ 0 < k.1 ∧ k.1 < n), Z k u) +
            Z ⟨n, Nat.lt_succ_self n⟩ u := by
        have hcast : (∑ i : Fin n, Z ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ u) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ 0 < k.1), Z k u := by
          refine Finset.sum_bij
            (fun (i : Fin n) _ ↦ (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (n + 1)))
            (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos i.1⟩)
            (fun a b _ _ h ↦ Fin.ext (Nat.succ.inj (Fin.mk.inj h)))
            (fun k hk ↦ ⟨⟨k.1 - 1, by
              have hpos := (Finset.mem_filter.mp hk).2
              omega⟩, Finset.mem_univ _, Fin.ext (by
                have hpos := (Finset.mem_filter.mp hk).2
                change k.1 - 1 + 1 = k.1
                omega)⟩)
            (fun _ _ ↦ rfl)
        rw [hcast]
        let kn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
        have hkn : kn ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ 0 < k.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, NeZero.pos n⟩
        rw [← Finset.sum_erase_add _ _ hkn]
        congr 1
        refine Finset.sum_congr (by
          ext k
          have hkn_val : kn.1 = n := rfl
          have hk_lt := k.2
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
            Fin.ext_iff, hkn_val]
          omega) fun _ _ ↦ rfl
      rw [hsum1, hsum2]; ring
    let c : Fin (n + 1) → ℝ := fun k ↦ if k.1 = 0 ∨ k.1 = n then 1 else 2
    let k0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    let kn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    have hk0n : k0 ≠ kn := fun h ↦ NeZero.ne n (Fin.mk.inj h).symm
    have hsub_erase : (Finset.univ.erase k0).erase kn =
        Finset.univ.filter (fun k : Fin (n + 1) ↦ 0 < k.1 ∧ k.1 < n) := by
      ext k
      rcases k with ⟨m, hm⟩
      simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_filter, true_and, and_true, ne_eq]
      constructor
      · rintro ⟨hkn, hk0⟩
        exact ⟨Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h),
          lt_of_le_of_ne (Nat.le_of_lt_succ hm) fun h ↦ hkn (Fin.ext h)⟩
      · rintro ⟨h0, hn⟩
        exact ⟨fun h ↦ hn.ne (congrArg Fin.val h), fun h ↦ h0.ne' (congrArg Fin.val h)⟩
    have hlin : ∀ u, (∑ i : Fin n, X i u) = (∑ k : Fin (n + 1), c k * Z k u) / σ := by
      intro u
      rw [hsum_eq u]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk0n.symm, Finset.mem_univ kn⟩)]
      have hc0 : c k0 = 1 := by simp [c, k0]
      have hcn : c kn = 1 := by simp [c, kn]
      rw [hc0, hcn, one_mul, one_mul]
      have hmid : (∑ k ∈ (Finset.univ.erase k0).erase kn, c k * Z k u) =
          2 * ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ 0 < k.1 ∧ k.1 < n), Z k u := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr hsub_erase fun k hk ↦ ?_
        have hfilt := (Finset.mem_filter.mp hk).2
        have hc2 : c k = 2 := by
          simp only [c, show ¬ (k.1 = 0 ∨ k.1 = n) by omega, ↓reduceIte]
        rw [hc2]
      rw [hmid]; ring
    simp_rw [hlin, div_pow, integral_div]
    have hsq_exp : ∫ u, (∑ k : Fin (n + 1), c k * Z k u) ^ 2 ∂P = ∑ k : Fin (n + 1), c k ^ 2 := by
      have hexp : ∀ u, (∑ k : Fin (n + 1), c k * Z k u) ^ 2 =
          ∑ j : Fin (n + 1), ∑ k : Fin (n + 1), (c j * c k) * (Z j u * Z k u) := by
        intro u; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      simp_rw [hexp]
      rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
      have hterm : ∀ k : Fin (n + 1),
          ∫ u, (c j * c k) * (Z j u * Z k u) ∂P = if k = j then c j ^ 2 else 0 := by
        intro k
        rw [integral_const_mul]
        by_cases hkj : k = j
        · subst hkj; simp [← sq, hZ_sq k]
        · simp [hkj, hZ_cov j k (Ne.symm hkj)]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
      simp
    have hsum_c : (∑ k : Fin (n + 1), c k ^ 2) = 4 * n - 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk0n.symm, Finset.mem_univ kn⟩)]
      have hc0 : c k0 ^ 2 = 1 := by simp [c, k0]
      have hcn : c kn ^ 2 = 1 := by simp [c, kn]
      rw [hc0, hcn]
      have hmid : (∑ k ∈ (Finset.univ.erase k0).erase kn, c k ^ 2) = 4 * ((n : ℝ) - 1) := by
        rw [hsub_erase]
        have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ 0 < k.1 ∧ k.1 < n),
            c k ^ 2 = 4 := fun k hk ↦ by
          have h1 := (Finset.mem_filter.mp hk).2
          have hc2 : c k = 2 := by
            simp only [c, show ¬ (k.1 = 0 ∨ k.1 = n) by omega, ↓reduceIte]
          rw [hc2]; norm_num
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.filter (fun k : Fin (n + 1) ↦ 0 < k.1 ∧ k.1 < n)).card =
            n - 1 := by
          have hbij : (Finset.univ.filter (fun k : Fin (n + 1) ↦ 0 < k.1 ∧ k.1 < n)).card =
              (Finset.Ioo 0 n).card := by
            refine Finset.card_bij (fun (k : Fin (n + 1)) _ ↦ k.1)
              (fun k hk ↦ Finset.mem_Ioo.mpr (Finset.mem_filter.mp hk).2)
              (fun a b _ _ h ↦ Fin.ext h)
              (fun m hm ↦ ⟨⟨m, Nat.lt_succ_of_lt (Finset.mem_Ioo.mp hm).2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ioo.mp hm⟩, rfl⟩)
          rw [hbij, Nat.card_Ioo]
          omega
        rw [hcard, Nat.cast_sub (NeZero.pos n), Nat.cast_one]; ring
      rw [hmid]; ring
    rw [hsq_exp, hsum_c, hσ_sq, div_self hdenom_pos.ne']
  have hnot0 : 2 ≤ n → ¬ ProbabilityTheory.IsMDependent P 0 X := by
    intro hn2 h0
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hind01 : IndepFun (X i₀) (X i₁) P := by
      have hsep : ∀ a ∈ ({i₀} : Finset (Fin n)), ∀ b ∈ ({i₁} : Finset (Fin n)),
          0 < ((a.1 : ℤ) - (b.1 : ℤ)).natAbs := by
        intro a ha b hb
        rw [Finset.mem_singleton] at ha hb
        subst ha; subst hb
        dsimp only [i₀, i₁]; norm_num
      exact (h0.indepFun_finset hsep).comp
        (measurable_pi_apply ⟨i₀, Finset.mem_singleton_self i₀⟩)
        (measurable_pi_apply ⟨i₁, Finset.mem_singleton_self i₁⟩)
    have hcov0 : ∫ u, X i₀ u * X i₁ u ∂P = 0 := by
      rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind01
        (hX_meas i₀).aestronglyMeasurable (hX_meas i₁).aestronglyMeasurable,
        hX_mean i₀, zero_mul]
    let k0 : Fin (n + 1) := ⟨0, by omega⟩
    let k1 : Fin (n + 1) := ⟨1, by omega⟩
    let k2 : Fin (n + 1) := ⟨2, by omega⟩
    have hprod : ∀ u, X i₀ u * X i₁ u =
        (Z k0 u * Z k1 u + Z k0 u * Z k2 u + Z k1 u ^ 2 + Z k1 u * Z k2 u) / σ ^ 2 := fun u ↦ by
      dsimp only [X, i₀, i₁, k0, k1, k2]; ring
    have hcov_pos : ∫ u, X i₀ u * X i₁ u ∂P = 1 / σ ^ 2 := by
      simp_rw [hprod]
      rw [integral_div,
        integral_add Integrable.of_finite Integrable.of_finite,
        integral_add Integrable.of_finite Integrable.of_finite,
        integral_add Integrable.of_finite Integrable.of_finite,
        hZ_cov k0 k1 (fun h ↦ by simpa [k0, k1] using congrArg Fin.val h),
        hZ_cov k0 k2 (fun h ↦ by simpa [k0, k2] using congrArg Fin.val h),
        hZ_sq k1,
        hZ_cov k1 k2 (fun h ↦ by simpa [k1, k2] using congrArg Fin.val h)]
      ring
    have hpos : 0 < 1 / σ ^ 2 := by positivity
    linarith
  have hbound := w1_stdNormal_mDependent_rate hmdep hX_meas hX_bdd hX_mean hvar
  refine ⟨(Fin (n + 1) → Bool), inferInstance, P, inferInstance, X,
    hmdep, hnot0, hX_mean, hvar, hX_bdd, ?_⟩
  refine hbound.trans_eq ?_
  congr 1
  simp only [Nat.cast_one]
  rw [show (2 : ℝ) * 1 + 1 = 3 by norm_num]
  ring

/-- Concrete **Erdős–Rényi `G(n, p)` Triangle-Count Local Dependency Graph & `W₁` Normal
Approximation Witness**: for `n ≥ 3` and `p ∈ (0, 1)`, the centered standardized indicators
`X_S = (1_{H.IsClique S} - p^3) / σ` of the `n.choose 3` triangles `S ⊆ Fin n` (`|S| = 3`) under
`ProbabilityTheory.erdosRenyiMeasure (Fin n) p` admit the explicit edge-sharing graph on triangles
as a dependency graph (`IsDependencyGraph`) whose closed neighborhoods have cardinality `≤ 3 * n`,
yielding an explicit `1`-Wasserstein normal approximation bound for the standardized triangle count
`∑ v, X v` with uniform summand bound `1 / σ`. -/
theorem exists_triangleCount_normalApprox_witness (n : ℕ) (hn : 3 ≤ n)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    let V : Type := {S : Finset (Fin n) // S.card = 3}
    let P : Measure (SimpleGraph (Fin n)) := ProbabilityTheory.erdosRenyiMeasure (Fin n) p
    let indGraph : V → SimpleGraph (Fin n) → ℝ := fun S H ↦ by
      classical exact if H.IsClique (S.1 : Set (Fin n)) then 1 else 0
    let Ysum : SimpleGraph (Fin n) → ℝ := fun H ↦ ∑ S : V, (indGraph S H - (p : ℝ) ^ 3)
    let σ : ℝ := √(∫ H, Ysum H ^ 2 ∂P)
    let X : V → SimpleGraph (Fin n) → ℝ := fun S H ↦ (indGraph S H - (p : ℝ) ^ 3) / σ
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      (∀ S T : V, G.Adj S T ↔ S ≠ T ∧ ∃ e : Sym2 (Fin n),
        ¬ e.IsDiag ∧ (∀ u ∈ e, u ∈ S.1) ∧ (∀ u ∈ e, u ∈ T.1)) ∧
      IsDependencyGraph G P X ∧
      (∀ v : V, ((dependencyNeighborhood G v).card : ℝ) ≤ 3 * (n : ℝ)) ∧
      0 < σ ∧
      (∀ (v : V) (H : SimpleGraph (Fin n)), |X v H| ≤ 1 / σ) ∧
      (∀ v : V, ∫ H, X v H ∂P = 0) ∧
      (∫ H, (∑ v : V, X v H) ^ 2 ∂P = 1) ∧
      TauCeti.wassersteinEDist 1 (P.map (fun H ↦ ∑ v : V, X v H)) (gaussianReal 0 1) ≤
        ENNReal.ofReal (2 * sqrt (2 / π) * (3 * (n : ℝ)) ^ ((3 : ℝ) / 2) *
          √((Fintype.card V : ℝ) * (1 / σ) ^ 4) +
          (3 * (n : ℝ)) ^ 2 * (Fintype.card V : ℝ) * (1 / σ) ^ 3) := by
  classical
  intro V P indGraph Ysum σ X
  let E : Type := {e : Sym2 (Fin n) // ¬ e.IsDiag}
  let μE : Measure (E → Bool) := ProbabilityTheory.bernoulliHomMeasure E p
  let triEdges : V → Finset E := fun S ↦
    Finset.univ.filter fun e : E ↦ ∀ u ∈ e.1, u ∈ S.1
  let G : SimpleGraph V :=
    { Adj := fun S T ↦ S ≠ T ∧ ¬ Disjoint (triEdges S) (triEdges T)
      symm := ⟨fun S T ⟨hne, hnd⟩ ↦ ⟨hne.symm, fun hdisj ↦ hnd hdisj.symm⟩⟩
      loopless := ⟨fun S ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hmem_triEdges : ∀ (S : V) (e : E), e ∈ triEdges S ↔ ∀ u ∈ e.1, u ∈ S.1 := by
    intro S e; simp [triEdges]
  have hG_adj_iff : ∀ S T : V, G.Adj S T ↔ S ≠ T ∧ ∃ e : Sym2 (Fin n),
      ¬ e.IsDiag ∧ (∀ u ∈ e, u ∈ S.1) ∧ (∀ u ∈ e, u ∈ T.1) := fun S T ↦ by
    constructor
    · rintro ⟨hne, hnd⟩
      obtain ⟨⟨e, he_nd⟩, heS, heT⟩ := Finset.not_disjoint_iff.mp hnd
      exact ⟨hne, e, he_nd, (hmem_triEdges S _).mp heS, (hmem_triEdges T _).mp heT⟩
    · rintro ⟨hne, e, he_nd, heS, heT⟩
      exact ⟨hne, Finset.not_disjoint_iff.mpr
        ⟨⟨e, he_nd⟩, (hmem_triEdges S _).mpr heS, (hmem_triEdges T _).mpr heT⟩⟩
  have hcard_triEdges : ∀ S : V, (triEdges S).card = 3 := by
    intro S
    let ι : {e : Sym2 S.1 // ¬ e.IsDiag} → E := fun e ↦
      ⟨e.1.map Subtype.val, by
        rcases e with ⟨e, he_nd⟩
        obtain ⟨⟨u, v⟩, rfl⟩ := Quot.exists_rep e
        change ¬ (Sym2.map Subtype.val s(u, v)).IsDiag
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
        rw [Sym2.mk_isDiag_iff] at he_nd
        exact Subtype.ext_iff.not.mp he_nd⟩
    have hbij : Fintype.card {e : Sym2 S.1 // ¬ e.IsDiag} = (triEdges S).card := by
      refine Finset.card_bij
        (fun e _ ↦ ι e)
        (fun e _ ↦ (hmem_triEdges S (ι e)).mpr fun x hx ↦ by
          rcases e with ⟨e, _⟩
          obtain ⟨⟨u, v⟩, rfl⟩ := Quot.exists_rep e
          change x ∈ Sym2.map Subtype.val s(u, v) at hx
          rw [Sym2.map_mk] at hx
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> exact Subtype.prop _)
        (fun e₁ _ e₂ _ h ↦ Subtype.ext <|
          Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
        (fun e he ↦ by
          rcases e with ⟨e, he_nd⟩
          obtain ⟨⟨u, v⟩, rfl⟩ := Quot.exists_rep e
          have hmem := (hmem_triEdges S ⟨s(u, v), he_nd⟩).mp he
          have hu : u ∈ S.1 := hmem u (Sym2.mem_mk_left u v)
          have hv : v ∈ S.1 := hmem v (Sym2.mem_mk_right u v)
          refine ⟨⟨s(⟨u, hu⟩, ⟨v, hv⟩), by
            rw [Sym2.mk_isDiag_iff] at he_nd ⊢
            exact fun h ↦ he_nd (congrArg Subtype.val h)⟩,
            Finset.mem_univ _, Subtype.ext rfl⟩)
    rw [← hbij, Sym2.card_subtype_not_diag, Fintype.card_coe, S.2]; decide
  have hnhd_card : ∀ S : V, ((dependencyNeighborhood G S).card : ℝ) ≤ 3 * (n : ℝ) := by
    intro S
    have hsub : dependencyNeighborhood G S ⊆
        (triEdges S).biUnion fun e ↦ Finset.univ.filter fun T : V ↦ e ∈ triEdges T := by
      intro T hT
      rw [dependencyNeighborhood_mem_iff] at hT
      rcases hT with hST | ⟨_, hnd⟩
      · obtain ⟨e, he⟩ := (Finset.card_pos (s := triEdges S)).mp
          (by rw [hcard_triEdges S]; norm_num)
        rw [hST]
        exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
      · obtain ⟨e, heS, heT⟩ := Finset.not_disjoint_iff.mp hnd
        exact Finset.mem_biUnion.mpr ⟨e, heS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heT⟩⟩
    have hedge_tri : ∀ e : E, (Finset.univ.filter fun T : V ↦ e ∈ triEdges T).card ≤ n := by
      intro ⟨e, he_nd⟩
      obtain ⟨⟨u, v⟩, rfl⟩ := Quot.exists_rep e
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he_nd
      have hex_third : ∀ T : V, ⟨s(u, v), he_nd⟩ ∈ triEdges T →
          ∃ w : Fin n, w ≠ u ∧ w ≠ v ∧ T.1 = {u, v, w} := by
        intro T hT
        rw [hmem_triEdges] at hT
        have huT : u ∈ T.1 := hT u (Sym2.mem_mk_left u v)
        have hvT : v ∈ T.1 := hT v (Sym2.mem_mk_right u v)
        have hcard1 : ((T.1.erase u).erase v).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hvT⟩),
            Finset.card_erase_of_mem huT, T.2]
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
        have hwu : w ≠ u := fun h ↦ by
          have h1 : w ∈ ({w} : Finset (Fin n)) := Finset.mem_singleton_self w
          rw [← hw] at h1
          exact Finset.notMem_erase u _ (h ▸ Finset.mem_of_mem_erase h1)
        have hwv : w ≠ v := fun h ↦ by
          have h1 : w ∈ ({w} : Finset (Fin n)) := Finset.mem_singleton_self w
          rw [← hw] at h1
          exact Finset.notMem_erase v _ (h ▸ h1)
        refine ⟨w, hwu, hwv, ?_⟩
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          by_cases hxu : x = u
          · exact Or.inl hxu
          · by_cases hxv : x = v
            · exact Or.inr (Or.inl hxv)
            · have hx_mem : x ∈ (T.1.erase u).erase v :=
                Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, hx⟩⟩
              rw [hw, Finset.mem_singleton] at hx_mem
              exact Or.inr (Or.inr hx_mem)
        · rintro (rfl | rfl | hxw)
          · exact huT
          · exact hvT
          · subst hxw
            have hw_mem : x ∈ (T.1.erase u).erase v := by
              rw [hw]; exact Finset.mem_singleton_self x
            exact Finset.erase_subset u T.1 (Finset.erase_subset v (T.1.erase u) hw_mem)
      let ψ : V → Fin n := fun T ↦
        if hT : ⟨s(u, v), he_nd⟩ ∈ triEdges T then Classical.choose (hex_third T hT) else ⟨0,
          by omega⟩
      have hinj : Set.InjOn ψ (Finset.univ.filter fun T : V ↦ ⟨s(u, v), he_nd⟩ ∈ triEdges T) := by
        intro T₁ hT₁ T₂ hT₂ hψ
        have h1 := (Finset.mem_filter.mp hT₁).2
        have h2 := (Finset.mem_filter.mp hT₂).2
        simp only [ψ, h1, h2, ↓reduceDIte] at hψ
        obtain ⟨_, _, hT1_eq⟩ := Classical.choose_spec (hex_third T₁ h1)
        obtain ⟨_, _, hT2_eq⟩ := Classical.choose_spec (hex_third T₂ h2)
        exact Subtype.ext (hT1_eq.trans (hψ ▸ hT2_eq.symm))
      exact (Finset.card_le_card_of_injOn ψ (fun _ _ ↦ Finset.mem_univ _) hinj).trans_eq
        (Finset.card_fin n)
    have hcard_le : (dependencyNeighborhood G S).card ≤ 3 * n := by
      calc (dependencyNeighborhood G S).card
          ≤ ((triEdges S).biUnion fun e ↦ Finset.univ.filter fun T : V ↦ e ∈ triEdges T).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ e ∈ triEdges S, (Finset.univ.filter fun T : V ↦ e ∈ triEdges T).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ triEdges S, n := Finset.sum_le_sum fun e _ ↦ hedge_tri e
        _ = (triEdges S).card * n := by rw [Finset.sum_const, smul_eq_mul]
        _ = 3 * n := by rw [hcard_triEdges S]
    exact_mod_cast hcard_le
  have hclique_iff : ∀ (S : V) (u : E → Bool),
      (SimpleGraph.edgeBoolEquiv (Fin n) u).IsClique (S.1 : Set (Fin n)) ↔
        ∀ e ∈ triEdges S, u e = true := by
    intro S u
    constructor
    · intro hcl ⟨e, he_nd⟩ he
      rw [hmem_triEdges] at he
      obtain ⟨⟨a, b⟩, rfl⟩ := Quot.exists_rep e
      have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp he_nd
      have hadj := hcl (he a (Sym2.mem_mk_left a b)) (he b (Sym2.mem_mk_right a b)) hab
      exact ((SimpleGraph.edgeBoolEquiv_adj (Fin n) u a b).mp hadj).2
    · intro hall a ha b hb hab
      have he : (⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩ : E) ∈ triEdges S :=
        (hmem_triEdges S _).mpr fun x hx ↦ by
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
      exact (SimpleGraph.edgeBoolEquiv_adj (Fin n) u a b).mpr ⟨hab, hall _ he⟩
  have hindep_edges : iIndepFun (fun e (u : E → Bool) ↦ u e) μE :=
    ProbabilityTheory.iIndepFun_eval_bernoulliProdMeasure (fun _ ↦ p)
  have hmeas_edges : ∀ e : E, Measurable (fun u : E → Bool ↦ u e) := fun e ↦ measurable_pi_apply e
  have : MeasurableSingletonClass (SimpleGraph (Fin n)) :=
    { measurableSet_singleton := fun H ↦ by
        have htop : (inferInstance : MeasurableSpace (SimpleGraph (Fin n))) = ⊤ :=
          SimpleGraph.measurableSpace_simpleGraph_eq_top (Fin n)
        change @MeasurableSet _ (inferInstance : MeasurableSpace (SimpleGraph (Fin n))) {H}
        rw [htop]
        trivial }
  have hmean_ind : ∀ S : V, ∫ H, indGraph S H ∂P = (p : ℝ) ^ 3 := fun S ↦ by
    have hind_eq : indGraph S =
        ({H : SimpleGraph (Fin n) | H.IsClique (S.1 : Set (Fin n))}).indicator 1 := by
      ext H
      simp [indGraph, Set.indicator]
    have hint_eq : ∫ H, indGraph S H ∂P =
        P.real {H : SimpleGraph (Fin n) | H.IsClique (S.1 : Set (Fin n))} := by
      rw [hind_eq, integral_indicator_one (MeasurableSet.of_discrete)]
    rw [hint_eq, ProbabilityTheory.erdosRenyiMeasure_real_isClique (Fin n) p S.1, S.2]
    norm_num
  have hbot_pos : 0 < P.real {(⊥ : SimpleGraph (Fin n))} := by
    rw [ProbabilityTheory.erdosRenyiMeasure_real_apply]
    let u₀ : E → Bool := fun _ ↦ false
    have hpre : (SimpleGraph.edgeBoolEquiv (Fin n)) ⁻¹' {(⊥ : SimpleGraph (Fin n))} = {u₀} := by
      ext u
      simp only [Set.mem_preimage, Set.mem_singleton_iff,
        (Equiv.eq_symm_apply (SimpleGraph.edgeBoolEquiv (Fin n))).symm]
      have hsym : (SimpleGraph.edgeBoolEquiv (Fin n)).symm ⊥ = u₀ := by
        ext e
        have hnot : ¬ (SimpleGraph.edgeBoolEquiv (Fin n)).symm ⊥ e = true := by
          rw [SimpleGraph.edgeBoolEquiv_symm_apply_eq_true]
          simp
        cases hval : (SimpleGraph.edgeBoolEquiv (Fin n)).symm ⊥ e <;> simp_all [u₀]
      rw [hsym]
    rw [hpre, ProbabilityTheory.bernoulliHomMeasure_def,
      ProbabilityTheory.bernoulliProdMeasure_real_singleton]
    refine Finset.prod_pos fun _ _ ↦ ?_
    simp only [u₀, Bool.false_eq_true, ↓reduceIte]
    linarith
  have hV_nonempty : Nonempty V := by
    let S₀ : Finset (Fin n) := (Finset.range 3).attach.map
      ⟨fun k ↦ ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩,
        fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩
    have hcard_S₀ : S₀.card = 3 := by simp [S₀]
    exact ⟨⟨S₀, hcard_S₀⟩⟩
  have hYbot_ne : Ysum ⊥ ≠ 0 := by
    have hterm : ∀ S : V, indGraph S ⊥ - (p : ℝ) ^ 3 = -(p : ℝ) ^ 3 := fun S ↦ by
      have hnot : ¬ (⊥ : SimpleGraph (Fin n)).IsClique (S.1 : Set (Fin n)) := by
        intro hcl
        obtain ⟨u, v, hu, hv, huv⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < S.1.card)
        exact hcl (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) huv
      simp [indGraph, hnot]
    simp only [Ysum, hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hp_pow_pos : 0 < (p : ℝ) ^ 3 := pow_pos hp0 3
    nlinarith
  have hvar_pos : 0 < ∫ H, Ysum H ^ 2 ∂P := by
    rw [integral_fintype Integrable.of_finite]
    have hsingle : 0 < P.real {⊥} * Ysum ⊥ ^ 2 := mul_pos hbot_pos (sq_pos_of_ne_zero hYbot_ne)
    have hle : P.real {⊥} * Ysum ⊥ ^ 2 ≤ ∑ H : SimpleGraph (Fin n), P.real {H} * Ysum H ^ 2 :=
      Finset.single_le_sum (f := fun H ↦ P.real {H} * Ysum H ^ 2)
        (fun H _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _)) (Finset.mem_univ ⊥)
    have hsum_eq : (∑ H : SimpleGraph (Fin n), P.real {H} * Ysum H ^ 2) =
        ∑ H : SimpleGraph (Fin n), P.real {H} • Ysum H ^ 2 :=
      Finset.sum_congr rfl fun H _ ↦ (smul_eq_mul _ _).symm
    linarith
  have hσ_pos : 0 < σ := sqrt_pos.mpr hvar_pos
  have hσ_sq : σ ^ 2 = ∫ H, Ysum H ^ 2 ∂P := sq_sqrt hvar_pos.le
  have hX_dep : IsDependencyGraph G P X := by
    let invEq := (SimpleGraph.edgeBoolMeasurableEquiv (Fin n)).symm
    have hmp_inv : MeasurePreserving invEq P μE :=
      (MeasurePreserving.symm (SimpleGraph.edgeBoolMeasurableEquiv (Fin n))
        ⟨(SimpleGraph.edgeBoolMeasurableEquiv (Fin n)).measurable, rfl⟩)
    let Y_G : E → SimpleGraph (Fin n) → Bool := fun e H ↦ invEq H e
    have hYG_meas : ∀ e : E, Measurable (Y_G e) := fun e ↦ measurable_of_finite _
    have hYG_indep : iIndepFun Y_G P := by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hindep_edges ⊢
      intro s sets hsets
      have hpre : (⋂ i ∈ s, Y_G i ⁻¹' sets i) =
          invEq ⁻¹' (⋂ i ∈ s, (fun u : E → Bool ↦ u i) ⁻¹' sets i) := by
        ext H
        simp [Y_G]
      have hmeas_inter : MeasurableSet (⋂ i ∈ s, (fun u : E → Bool ↦ u i) ⁻¹' sets i) :=
        MeasurableSet.biInter s.countable_toSet fun i hi ↦ (hmeas_edges i) (hsets i hi)
      rw [hpre, hmp_inv.measure_preimage hmeas_inter.nullMeasurableSet, hindep_edges s hsets]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hpre_i : Y_G i ⁻¹' sets i = invEq ⁻¹' ((fun u : E → Bool ↦ u i) ⁻¹' sets i) := rfl
      rw [hpre_i, hmp_inv.measure_preimage ((hmeas_edges i) (hsets i hi)).nullMeasurableSet]
    let φ : ∀ S : V, (∀ _ : triEdges S, Bool) → ℝ := fun S f ↦
      ((if ∀ e : triEdges S, f e = true then (1 : ℝ) else 0) - (p : ℝ) ^ 3) / σ
    refine ProbabilityTheory.isStrongDependencyGraph_blockFactor hYG_meas hYG_indep triEdges φ
      (fun S ↦ measurable_of_finite (φ S)) (fun S H ↦ ?_) G
      (fun S T hne hnd ↦ ⟨hne, hnd⟩)
    dsimp only [X, indGraph, φ, Y_G, invEq]
    have hiff : H.IsClique (S.1 : Set (Fin n)) ↔
        ∀ e : triEdges S, (SimpleGraph.edgeBoolMeasurableEquiv (Fin n)).symm H e.1 = true := by
      have hH_eq : H = SimpleGraph.edgeBoolEquiv (Fin n)
          ((SimpleGraph.edgeBoolMeasurableEquiv (Fin n)).symm H) := by
        rw [SimpleGraph.edgeBoolMeasurableEquiv_symm_apply, Equiv.apply_symm_apply]
      conv_lhs => rw [hH_eq]
      simp only [hclique_iff, Subtype.forall]
    simp [hiff]
  have hX_bdd : ∀ (S : V) (H : SimpleGraph (Fin n)), |X S H| ≤ 1 / σ := fun S H ↦ by
    dsimp only [X, indGraph]
    rw [abs_div, abs_of_pos hσ_pos]
    refine div_le_div_of_nonneg_right ?_ hσ_pos.le
    have hp3_nn : 0 ≤ (p : ℝ) ^ 3 := pow_nonneg hp0.le 3
    have hp3_le : (p : ℝ) ^ 3 ≤ 1 := pow_le_one₀ hp0.le hp1.le
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hX_mean : ∀ S : V, ∫ H, X S H ∂P = 0 := fun S ↦ by
    dsimp only [X]
    rw [integral_div, integral_sub Integrable.of_finite (integrable_const _),
      hmean_ind S, integral_const, probReal_univ, one_smul, sub_self, zero_div]
  have hX_var : ∫ H, (∑ S : V, X S H) ^ 2 ∂P = 1 := by
    have hsum : ∀ H, (∑ S : V, X S H) = Ysum H / σ := fun H ↦ by
      dsimp only [X, Ysum]
      exact (Finset.sum_div Finset.univ (fun S ↦ indGraph S H - (p : ℝ) ^ 3) σ).symm
    simp_rw [hsum, div_pow, integral_div, hσ_sq, div_self hvar_pos.ne']
  have hw := w1_stdNormal_of_dependencyGraph hX_dep hnhd_card hX_bdd hX_mean hX_var
  exact ⟨G, inferInstance, hG_adj_iff, hX_dep, hnhd_card, hσ_pos, hX_bdd, hX_mean, hX_var, hw⟩

end Witnesses

end NormalStein

end ProbabilityTheory
