module

public import PaperLib.Geometry.Metric.ConicalBicombing.Basic
public import PaperLib.MeasureTheory.OptimalTransport.ArensEells

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Empirical Pushforward and Basso's 1-Lipschitz Barycenter Theorem

This module constructs the $1$-Lipschitz empirical pushforward operator
`Metric.ConicalBicombing.empPushforward` on finitely supported probability measures equipped with
the $1$-Wasserstein metric, proves the pair-energy decay bound under binomial concentration, and
gives an elementary proof under standard Lean axioms of Basso's theorem that every complete metric
space admitting a
conical geodesic bicombing admits a $1$-Lipschitz barycenter landing in the closed $\sigma$-convex
hull of the support, with corollaries for complete Busemann and Hadamard ($\mathrm{CAT}(0)$)
spaces.

## Main declarations

- `Metric.ConicalBicombing.empPushforward`,
  `Metric.ConicalBicombing.lipschitzWith_one_empPushforward`: the empirical pushforward operator
  on `OptimalTransport.FiniteProbMeasure X` and its $1$-Lipschitz bound.
- `Metric.ConicalBicombing.conicalBarycenter`,
  `Metric.ConicalBicombing.lipschitzWith_one_conicalBarycenter`,
  `Metric.ConicalBicombing.conicalBarycenter_dirac`,
  `Metric.ConicalBicombing.conicalBarycenter_mem_closedConvexHull`: Basso's $1$-Lipschitz
  barycenter map and its properties.
- `Metric.ConicalBicombing.exists_isLipschitzBarycenter`,
  `Metric.IsBusemannSpace.exists_isLipschitzBarycenter`,
  `TauCeti.IsCATZeroSpace.exists_isLipschitzBarycenter`: existence of $1$-Lipschitz barycenters
  for complete spaces with a conical bicombing, complete Busemann spaces, and Hadamard spaces.
-/

public section
noncomputable section

open Filter Finset Set
open scoped BigOperators NNReal Topology

namespace Metric
namespace ConicalBicombing

/-! ### 1. Empirical Pushforward Operator and Pair-Energy Decay -/

section EmpiricalMeasureHelpers
variable {X : Type*}

private lemma single_finset_sum {Y α : Type*} (a : Y) (s : Finset α) (u : α → ℝ) :
    ∑ k ∈ s, Finsupp.single a (u k) = Finsupp.single a (∑ k ∈ s, u k) :=
  (map_sum (Finsupp.singleAddHom a) u s).symm

private def measureOfFintype [DecidableEq X] {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : ι, w i = 1) (p : ι → X) :
    OptimalTransport.FiniteProbMeasure X where
  toFun := ∑ i : ι, Finsupp.single (p i) (w i)
  nonneg x := by
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun i _ ↦ by
      rw [Finsupp.single_apply]; split_ifs; exacts [hw0 i, le_rfl]
  sum_eq_one := by
    change (∑ i : ι, Finsupp.single (p i) (w i)).sum (fun _ u ↦ u) = 1
    rw [← Finsupp.sum_finsetSum_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    simpa [Finsupp.sum_single_index] using hw1

private lemma exists_of_mem_support_measureOfFintype [DecidableEq X] {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : ι, w i = 1) (p : ι → X) {x : X}
    (hx : x ∈ (measureOfFintype w hw0 hw1 p).support) : ∃ i : ι, p i = x ∧ 0 < w i := by
  rw [OptimalTransport.FiniteProbMeasure.mem_support_iff] at hx
  change (∑ i : ι, Finsupp.single (p i) (w i)) x ≠ 0 at hx
  rw [Finsupp.finsetSum_apply] at hx; by_contra h; push Not at h
  exact hx (Finset.sum_eq_zero fun i _ ↦ by
    rw [Finsupp.single_apply]; split_ifs with hp
    · exact le_antisymm (h i hp) (hw0 i)
    · rfl)

private lemma card_support_measureOfFintype_le [DecidableEq X] {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : ι, w i = 1) (p : ι → X) :
    (measureOfFintype w hw0 hw1 p).support.card ≤ Fintype.card ι := by
  refine (Finset.card_le_card (t := Finset.univ.image p) fun x hx ↦ ?_).trans
    (Finset.card_image_le.trans_eq Finset.card_univ)
  obtain ⟨i, rfl, -⟩ := exists_of_mem_support_measureOfFintype w hw0 hw1 p hx
  exact Finset.mem_image_of_mem p (Finset.mem_univ i)

private lemma integral_measureOfFintype [DecidableEq X] {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : ι, w i = 1) (p : ι → X) (f : X → ℝ) :
    (measureOfFintype w hw0 hw1 p).integral f = ∑ i : ι, w i * f (p i) := by
  rw [OptimalTransport.FiniteProbMeasure.integral_def]
  let h : X → ℝ → ℝ := fun x u ↦ u * f x
  change (∑ i : ι, Finsupp.single (p i) (w i)).sum h = ∑ i : ι, h (p i) (w i)
  rw [← Finsupp.sum_finsetSum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  exact Finset.sum_congr rfl fun i _ ↦ Finsupp.sum_single_index (zero_mul _)

private lemma measureOfFintype_dirac [DecidableEq X] (x : X) :
    measureOfFintype (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
      (by simp : ∑ _ : Unit, (1 : ℝ) = 1) (fun _ ↦ x) =
      OptimalTransport.FiniteProbMeasure.dirac x := by
  ext y; simp [measureOfFintype]

private lemma measureOfFintype_support [DecidableEq X]
    (μ : OptimalTransport.FiniteProbMeasure X) :
    measureOfFintype (fun a : μ.support ↦ μ.toFun a.1) (fun a ↦ μ.nonneg a.1)
      (by rw [Finset.univ_eq_attach, Finset.sum_attach]; exact μ.sum_support_eq_one)
      Subtype.val = μ := by
  ext x
  change (∑ a : μ.support, Finsupp.single a.1 (μ.toFun a.1)) x = μ.toFun x
  rw [Finsupp.finsetSum_apply, Finset.univ_eq_attach,
    Finset.sum_attach μ.support (fun y ↦ Finsupp.single y (μ.toFun y) x)]
  by_cases hx : x ∈ μ.support
  · rw [Finset.sum_eq_single x (fun y _ hy ↦ Finsupp.single_eq_of_ne hy.symm)
      (fun h ↦ absurd hx h), Finsupp.single_eq_same]
  · rw [Finset.sum_eq_zero fun y hy ↦ Finsupp.single_eq_of_ne (by rintro rfl; exact hx hy),
      (Finsupp.notMem_support_iff.1 hx).symm]

private def prodWeight (μ : OptimalTransport.FiniteProbMeasure X) (n : ℕ)
    (f : Fin n → μ.support) : ℝ := ∏ i : Fin n, μ.toFun (f i).1

private lemma prodWeight_nonneg (μ : OptimalTransport.FiniteProbMeasure X) (n : ℕ)
    (f : Fin n → μ.support) : 0 ≤ prodWeight μ n f :=
  Finset.prod_nonneg fun i _ ↦ μ.nonneg (f i).1

private lemma sum_prodWeight_eq_one (μ : OptimalTransport.FiniteProbMeasure X) (n : ℕ) :
    ∑ f : Fin n → μ.support, prodWeight μ n f = 1 := by
  let : DecidableEq X := Classical.typeDecidableEq X
  have h1 : (∑ a : μ.support, μ.toFun a.1) = 1 := by
    rw [Finset.univ_eq_attach, Finset.sum_attach μ.support (fun x ↦ μ.toFun x),
      μ.sum_support_eq_one]
  simpa [prodWeight] using (Fintype.sum_pow (fun a : μ.support ↦ μ.toFun a.1) n).symm.trans
    (by rw [h1, one_pow])

end EmpiricalMeasureHelpers

section EmpiricalPushforward
variable {X : Type*} [MetricSpace X]

private lemma dist_measureOfFintype_le [DecidableEq X] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : ι, w i = 1) (p : ι → X)
    (v : κ → ℝ) (hv0 : ∀ j, 0 ≤ v j) (hv1 : ∑ j : κ, v j = 1) (q : κ → X)
    (c : ι → κ → ℝ) (hc0 : ∀ i j, 0 ≤ c i j)
    (hcf : ∀ i, ∑ j : κ, c i j = w i) (hcs : ∀ j, ∑ i : ι, c i j = v j) :
    dist (measureOfFintype w hw0 hw1 p) (measureOfFintype v hv0 hv1 q) ≤
      ∑ i : ι, ∑ j : κ, c i j * dist (p i) (q j) := by
  let π : X × X →₀ ℝ := ∑ i : ι, ∑ j : κ, Finsupp.single (p i, q j) (c i j)
  have hπ : OptimalTransport.FiniteProbMeasure.IsCoupling
      (measureOfFintype w hw0 hw1 p) (measureOfFintype v hv0 hv1 q) π := by
    rw [OptimalTransport.FiniteProbMeasure.isCoupling_iff]
    refine ⟨fun pair ↦ ?_, ?_, ?_⟩
    · simp only [π, Finsupp.finsetSum_apply]
      refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
      rw [Finsupp.single_apply]; split_ifs; exacts [hc0 i j, le_rfl]
    · simp only [π, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (single_finset_sum (p i) Finset.univ (c i)).trans (by rw [hcf i])
    · simp only [π, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact (single_finset_sum (q j) Finset.univ (fun i ↦ c i j)).trans (by rw [hcs j])
  refine (OptimalTransport.FiniteProbMeasure.dist_le_of_coupling hπ).trans_eq ?_
  let h : X × X → ℝ → ℝ := fun pair u ↦ u * dist pair.1 pair.2
  change π.sum h = ∑ i : ι, ∑ j : κ, c i j * dist (p i) (q j)
  rw [← Finsupp.sum_finsetSum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finsupp.sum_finsetSum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  exact Finset.sum_congr rfl fun j _ ↦ Finsupp.sum_single_index (zero_mul _)

private lemma eq_measureOfFintype_of_map [DecidableEq X] {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {w : ι → ℝ} {hw0 : ∀ i, 0 ≤ w i} {hw1 : ∑ i : ι, w i = 1} {p : ι → X}
    {v : κ → ℝ} {hv0 : ∀ j, 0 ≤ v j} {hv1 : ∑ j : κ, v j = 1} {q : κ → X}
    (φ : ι → κ) (hpq : ∀ i, q (φ i) = p i)
    (hv_eq : ∀ j, ∑ i : ι, (if φ i = j then w i else 0) = v j) :
    measureOfFintype w hw0 hw1 p = measureOfFintype v hv0 hv1 q := by
  refine dist_eq_zero.1 (le_antisymm ?_ dist_nonneg)
  refine (dist_measureOfFintype_le w hw0 hw1 p v hv0 hv1 q
    (fun i j ↦ if φ i = j then w i else 0) (fun i j ↦ by split_ifs; exacts [hw0 i, le_rfl])
    (fun i ↦ by simp) hv_eq).trans_eq ?_
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with h
  · subst h; rw [hpq i, dist_self, mul_zero]
  · rw [zero_mul]

/-- Pushforward of the `n`-fold empirical product measure `μ^{⊗ n}` under `σ.tupleMean n hn`. -/
def empPushforward (σ : ConicalBicombing X) (n : ℕ) (hn : 1 ≤ n)
    (μ : OptimalTransport.FiniteProbMeasure X) : OptimalTransport.FiniteProbMeasure X :=
  let : DecidableEq X := Classical.typeDecidableEq X
  measureOfFintype (prodWeight μ n) (prodWeight_nonneg μ n) (sum_prodWeight_eq_one μ n)
    fun f ↦ σ.tupleMean n hn (fun i ↦ (f i).1)

@[simp] theorem empPushforward_dirac (σ : ConicalBicombing X) [CompleteSpace X]
    (n : ℕ) (hn : 1 ≤ n) (x : X) :
    σ.empPushforward n hn (OptimalTransport.FiniteProbMeasure.dirac x) =
      OptimalTransport.FiniteProbMeasure.dirac x := by
  let : DecidableEq X := Classical.typeDecidableEq X
  rw [empPushforward]
  refine (eq_measureOfFintype_of_map (fun _ ↦ Unit.unit) (fun f ↦ ?_) (fun _ ↦ ?_)).trans
    (measureOfFintype_dirac x)
  · have hf : (fun i : Fin n ↦ (f i).1) = fun _ ↦ x := funext fun i ↦ by
      simpa only [OptimalTransport.FiniteProbMeasure.support_dirac, Finset.mem_singleton] using
        (f i).2
    rw [hf, σ.tupleMean_const hn x]
  · simpa using sum_prodWeight_eq_one (OptimalTransport.FiniteProbMeasure.dirac x) n

/-- The support of the `n`-th empirical pushforward `empPushforward n hn μ` is contained in the
closed `σ`-convex hull of `μ.support`. -/
theorem support_empPushforward_subset (σ : ConicalBicombing X) [CompleteSpace X]
    (n : ℕ) (hn : 1 ≤ n) (μ : OptimalTransport.FiniteProbMeasure X) :
    ((σ.empPushforward n hn μ).support : Set X) ⊆ σ.closedConvexHull (μ.support : Set X) := by
  let : DecidableEq X := Classical.typeDecidableEq X
  intro x hx; rw [empPushforward] at hx
  obtain ⟨f, rfl, -⟩ := exists_of_mem_support_measureOfFintype (prodWeight μ n)
    (prodWeight_nonneg μ n) (sum_prodWeight_eq_one μ n) _ hx
  exact σ.tupleMean_mem_closedConvexHull hn fun i ↦ Finset.mem_coe.2 (f i).2

/-- The support size of `empPushforward n hn μ` is at most `μ.support.card ^ n`. -/
theorem card_support_empPushforward_le (σ : ConicalBicombing X)
    (n : ℕ) (hn : 1 ≤ n) (μ : OptimalTransport.FiniteProbMeasure X) :
    (σ.empPushforward n hn μ).support.card ≤ μ.support.card ^ n := by
  let : DecidableEq X := Classical.typeDecidableEq X
  refine (card_support_measureOfFintype_le (prodWeight μ n) (prodWeight_nonneg μ n)
    (sum_prodWeight_eq_one μ n) _).trans_eq ?_
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]

private lemma prod_univ_sum {α : Type*} [Fintype α] :
    ∀ (m : ℕ) (g : Fin m → α → ℝ),
      (∏ i : Fin m, ∑ a : α, g i a) = ∑ h : Fin m → α, ∏ i : Fin m, g i (h i)
  | 0, _ => by simp
  | m + 1, g => by
    rw [Fin.prod_univ_succ, prod_univ_sum m (fun i ↦ g i.succ), Finset.sum_mul,
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) ↦ α))]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, Fintype.sum_prod_type, Finset.mul_sum]

private lemma sum_pi_eq_prod_sum {α β : Type*} [Fintype α] [DecidableEq β]
    (n : ℕ) (u : Fin n → α → ℝ) (φ : Fin n → α → β) (f : Fin n → β) :
    (∑ h : Fin n → α, if (fun i ↦ φ i (h i)) = f then ∏ i : Fin n, u i (h i) else 0) =
      ∏ i : Fin n, ∑ a : α, if φ i a = f i then u i a else 0 := by
  have hrew : (∑ h : Fin n → α, if (fun i ↦ φ i (h i)) = f then ∏ i : Fin n, u i (h i) else 0) =
      ∑ h : Fin n → α, ∏ i : Fin n, if φ i (h i) = f i then u i (h i) else 0 := by
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    by_cases hf : (fun i ↦ φ i (h i)) = f
    · rw [ite_eq_left hf]
      exact (Finset.prod_congr rfl fun i _ ↦ ite_eq_left (congrFun hf i)).symm
    · rw [ite_eq_right hf]
      obtain ⟨i₀, hi₀⟩ : ∃ i, φ i (h i) ≠ f i := by
        by_contra hall; push Not at hall; exact hf (funext hall)
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)).symm
  exact hrew.trans (prod_univ_sum n (fun i a ↦ if φ i a = f i then u i a else 0)).symm

private lemma sum_pi_mul_coord {β : Type*} [Fintype β] (w : β → ℝ) (hw1 : ∑ b : β, w b = 1)
    (k : ℕ) (i : Fin (k + 1)) (φ : β → ℝ) :
    (∑ f : Fin (k + 1) → β, (∏ j : Fin (k + 1), w (f j)) * φ (f i)) = ∑ b : β, w b * φ b := by
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (k + 1) ↦ β) i)]
  simp only [Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same,
    Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_succAbove]
  calc (∑ p : β × (Fin k → β), w p.1 * (∏ j : Fin k, w (p.2 j)) * φ p.1)
      = (∑ b : β, w b * φ b) * ∑ g : Fin k → β, ∏ j : Fin k, w (g j) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ ↦ by ring
    _ = ∑ b : β, w b * φ b := by rw [← Fintype.sum_pow w k, hw1, one_pow, mul_one]

private lemma sum_pi_mul_coord_pair {β : Type*} [Fintype β] (w : β → ℝ)
    (hw1 : ∑ b : β, w b = 1) (k : ℕ) {i j : Fin (k + 1)} (hij : j ≠ i) (φ₁ φ₂ : β → ℝ) :
    (∑ f : Fin (k + 1) → β, (∏ l : Fin (k + 1), w (f l)) * (φ₁ (f i) * φ₂ (f j))) =
      (∑ b : β, w b * φ₁ b) * (∑ b : β, w b * φ₂ b) := by
  rcases k with _ | k'
  · exact absurd (Fin.ext (by omega : j.1 = i.1)) hij
  · obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij
    rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (k' + 2) ↦ β) i), ← hj']
    simp only [Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same,
      Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_succAbove]
    calc (∑ p : β × (Fin (k' + 1) → β),
            w p.1 * (∏ l : Fin (k' + 1), w (p.2 l)) * (φ₁ p.1 * φ₂ (p.2 j')))
        = ∑ b : β, (w b * φ₁ b) *
            ∑ g : Fin (k' + 1) → β, (∏ l : Fin (k' + 1), w (g l)) * φ₂ (g j') := by
            rw [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun b _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ ↦ by ring
      _ = (∑ b : β, w b * φ₁ b) * (∑ b : β, w b * φ₂ b) := by
            simp_rw [sum_pi_mul_coord w hw1 k' j' φ₂, ← Finset.sum_mul]

/-- The empirical pushforward `empPushforward σ n hn` is `1`-Lipschitz in the $1$-Wasserstein
metric. -/
theorem lipschitzWith_one_empPushforward (σ : ConicalBicombing X) [CompleteSpace X]
    (n : ℕ) (hn : 1 ≤ n) : LipschitzWith 1 (σ.empPushforward n hn) := by
  let : DecidableEq X := Classical.typeDecidableEq X
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  refine LipschitzWith.of_dist_le_mul fun μ ν ↦ ?_
  rw [NNReal.coe_one, one_mul, OptimalTransport.FiniteProbMeasure.dist_def,
    OptimalTransport.FiniteProbMeasure.wassersteinDist_def]
  refine le_csInf ⟨_, OptimalTransport.FiniteProbMeasure.prodCoupling μ ν,
    OptimalTransport.FiniteProbMeasure.isCoupling_prodCoupling μ ν, rfl⟩ fun _ ⟨π, hπ, hr⟩ ↦ ?_
  rw [← hr]; have hπ_cpl := (OptimalTransport.FiniteProbMeasure.isCoupling_iff μ ν π).1 hπ
  have mapDomain_fst (x : X) :
      π.mapDomain Prod.fst x = ∑ z ∈ π.support, if z.1 = x then π z else 0 := by
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]; simp only [Finsupp.single_apply]
  have mapDomain_snd (y : X) :
      π.mapDomain Prod.snd y = ∑ z ∈ π.support, if z.2 = y then π z else 0 := by
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]; simp only [Finsupp.single_apply]
  let W : (Fin (k + 1) → π.support) → ℝ := fun h ↦ ∏ i : Fin (k + 1), π (h i).1
  have hW0 : ∀ h, 0 ≤ W h := fun h ↦ Finset.prod_nonneg fun i _ ↦ hπ_cpl.1 (h i).1
  have hπ_sum1 : (∑ z : π.support, π z.1) = 1 := by
    rw [Finset.univ_eq_attach, Finset.sum_attach π.support (fun z ↦ π z)]
    simpa [Finsupp.sum, mul_one] using hπ.sum_fst (fun _ ↦ (1 : ℝ))
  have hW1 : ∑ h : Fin (k + 1) → π.support, W h = 1 := by
    simpa [W] using (Fintype.sum_pow (fun z : π.support ↦ π z.1) (k + 1)).symm.trans
      (by rw [hπ_sum1, one_pow])
  have hmem1 (z : π.support) : z.1.1 ∈ μ.support := by
    rw [OptimalTransport.FiniteProbMeasure.mem_support_iff, ← hπ_cpl.2.1, mapDomain_fst]
    have hle := Finset.single_le_sum (f := fun p ↦ if p.1 = z.1.1 then π p else 0)
      (fun p _ ↦ by split_ifs; exacts [hπ_cpl.1 p, le_rfl]) z.2
    simp only [↓reduceIte] at hle
    exact ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne (hπ_cpl.1 z.1)
      (Ne.symm (Finsupp.mem_support_iff.1 z.2))) hle)
  have hmem2 (z : π.support) : z.1.2 ∈ ν.support := by
    rw [OptimalTransport.FiniteProbMeasure.mem_support_iff, ← hπ_cpl.2.2, mapDomain_snd]
    have hle := Finset.single_le_sum (f := fun p ↦ if p.2 = z.1.2 then π p else 0)
      (fun p _ ↦ by split_ifs; exacts [hπ_cpl.1 p, le_rfl]) z.2
    simp only [↓reduceIte] at hle
    exact ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne (hπ_cpl.1 z.1)
      (Ne.symm (Finsupp.mem_support_iff.1 z.2))) hle)
  let p1 : (Fin (k + 1) → π.support) → X := fun h ↦ σ.tupleMean (k + 1) hn (fun i ↦ (h i).1.1)
  let p2 : (Fin (k + 1) → π.support) → X := fun h ↦ σ.tupleMean (k + 1) hn (fun i ↦ (h i).1.2)
  have heq1 : measureOfFintype W hW0 hW1 p1 = σ.empPushforward (k + 1) hn μ := by
    rw [empPushforward]
    refine eq_measureOfFintype_of_map (hv0 := prodWeight_nonneg μ (k + 1))
      (hv1 := sum_prodWeight_eq_one μ (k + 1))
      (fun h i ↦ (⟨(h i).1.1, hmem1 (h i)⟩ : μ.support)) (fun _ ↦ rfl) fun f ↦ ?_
    have hsum := sum_pi_eq_prod_sum (k + 1) (fun _ z ↦ π z.1)
      (fun _ z ↦ (⟨z.1.1, hmem1 z⟩ : μ.support)) f
    refine hsum.trans (Finset.prod_congr rfl fun i _ ↦ ?_)
    rw [← hπ_cpl.2.1, mapDomain_fst]
    have hsub (z : π.support) :
        ((⟨z.1.1, hmem1 z⟩ : μ.support) = f i) = (z.1.1 = (f i).1) := propext Subtype.ext_iff
    simp_rw [hsub]; exact Finset.sum_attach π.support fun z ↦ if z.1 = (f i).1 then π z else 0
  have heq2 : measureOfFintype W hW0 hW1 p2 = σ.empPushforward (k + 1) hn ν := by
    rw [empPushforward]
    refine eq_measureOfFintype_of_map (hv0 := prodWeight_nonneg ν (k + 1))
      (hv1 := sum_prodWeight_eq_one ν (k + 1))
      (fun h i ↦ (⟨(h i).1.2, hmem2 (h i)⟩ : ν.support)) (fun _ ↦ rfl) fun g ↦ ?_
    have hsum := sum_pi_eq_prod_sum (k + 1) (fun _ z ↦ π z.1)
      (fun _ z ↦ (⟨z.1.2, hmem2 z⟩ : ν.support)) g
    refine hsum.trans (Finset.prod_congr rfl fun i _ ↦ ?_)
    rw [← hπ_cpl.2.2, mapDomain_snd]
    have hsub (z : π.support) :
        ((⟨z.1.2, hmem2 z⟩ : ν.support) = g i) = (z.1.2 = (g i).1) := propext Subtype.ext_iff
    simp_rw [hsub]; exact Finset.sum_attach π.support fun z ↦ if z.2 = (g i).1 then π z else 0
  rw [← heq1, ← heq2]
  have hdiag : dist (measureOfFintype W hW0 hW1 p1) (measureOfFintype W hW0 hW1 p2) ≤
      ∑ h : Fin (k + 1) → π.support, W h * dist (p1 h) (p2 h) :=
    (dist_measureOfFintype_le W hW0 hW1 p1 W hW0 hW1 p2
      (fun h₁ h₂ ↦ if h₁ = h₂ then W h₁ else 0) (fun h₁ h₂ ↦ by split_ifs; exacts [hW0 h₁, le_rfl])
      (fun h₁ ↦ by simp) (fun h₂ ↦ by simp)).trans_eq
      (Finset.sum_congr rfl fun h₁ _ ↦ by simp)
  refine hdiag.trans ((Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (σ.dist_tupleMean_le hn _ _) (hW0 h)).trans_eq ?_)
  have hk0 : ((k : ℝ) + 1) ≠ 0 := by positivity
  calc (∑ h : Fin (k + 1) → π.support,
          W h * ((1 / ((k + 1 : ℕ) : ℝ)) * ∑ i : Fin (k + 1), dist (h i).1.1 (h i).1.2))
      = ∑ i : Fin (k + 1), (1 / ((k : ℝ) + 1)) *
          ∑ h : Fin (k + 1) → π.support, W h * dist (h i).1.1 (h i).1.2 := by
          trans ∑ h : Fin (k + 1) → π.support, ∑ i : Fin (k + 1),
              (1 / ((k : ℝ) + 1)) * (W h * dist (h i).1.1 (h i).1.2)
          · refine Finset.sum_congr rfl fun h _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
          · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ _ : Fin (k + 1), (1 / ((k : ℝ) + 1)) * ∑ z : π.support, π z.1 * dist z.1.1 z.1.2 :=
          Finset.sum_congr rfl fun i _ ↦ congrArg _
            (sum_pi_mul_coord (fun z : π.support ↦ π z.1) hπ_sum1 k i
              (fun z ↦ dist z.1.1 z.1.2))
    _ = π.sum (fun pair w ↦ w * dist pair.1 pair.2) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
            Nat.cast_add, Nat.cast_one, mul_one_div_cancel hk0, one_mul, Finset.univ_eq_attach,
            Finset.sum_attach π.support (fun z ↦ π z * dist z.1 z.2), Finsupp.sum]

private def pairEnergy (μ : OptimalTransport.FiniteProbMeasure X) : ℝ :=
  μ.integral (fun x ↦ μ.integral (fun y ↦ dist x y))

private lemma pairEnergy_nonneg (μ : OptimalTransport.FiniteProbMeasure X) : 0 ≤ pairEnergy μ := by
  simp only [pairEnergy, OptimalTransport.FiniteProbMeasure.integral_def, Finsupp.sum]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (μ.nonneg x)
    (Finset.sum_nonneg fun y _ ↦ mul_nonneg (μ.nonneg y) dist_nonneg)

private lemma exists_mem_support_dist_dirac_le_pairEnergy
    (μ : OptimalTransport.FiniteProbMeasure X) :
    ∃ x ∈ μ.support, dist μ (OptimalTransport.FiniteProbMeasure.dirac x) ≤ pairEnergy μ := by
  let : DecidableEq X := Classical.typeDecidableEq X
  have hpoint (x : X) :
      dist μ (OptimalTransport.FiniteProbMeasure.dirac x) ≤ μ.integral (fun y ↦ dist x y) := by
    conv_lhs => arg 1; rw [← measureOfFintype_support μ]
    conv_lhs => arg 2; rw [← measureOfFintype_dirac x]
    refine (dist_measureOfFintype_le (fun a : μ.support ↦ μ.toFun a.1) (fun a ↦ μ.nonneg a.1)
      (by rw [Finset.univ_eq_attach, Finset.sum_attach]; exact μ.sum_support_eq_one) Subtype.val
      (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) (by simp : ∑ _ : Unit, (1 : ℝ) = 1)
      (fun _ ↦ x) (fun a (_ : Unit) ↦ μ.toFun a.1) (fun a _ ↦ μ.nonneg a.1)
      (fun _ ↦ by simp) (fun _ ↦ by simp [Finset.univ_eq_attach, Finset.sum_attach])).trans_eq ?_
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    rw [OptimalTransport.FiniteProbMeasure.integral_def, Finsupp.sum,
      Finset.univ_eq_attach, Finset.sum_attach μ.support (fun y ↦ μ.toFun y * dist y x)]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [dist_comm]
  by_contra h; push Not at h
  obtain ⟨x₀, hx₀⟩ := μ.support_nonempty
  have hx₀_pos : 0 < μ.toFun x₀ := lt_of_le_of_ne (μ.nonneg x₀)
    (Ne.symm ((OptimalTransport.FiniteProbMeasure.mem_support_iff μ x₀).1 hx₀))
  have hlt : pairEnergy μ < pairEnergy μ := calc
    pairEnergy μ = ∑ x ∈ μ.support, μ.toFun x * pairEnergy μ := by
      rw [← Finset.sum_mul, μ.sum_support_eq_one, one_mul]
    _ < ∑ x ∈ μ.support, μ.toFun x * dist μ (OptimalTransport.FiniteProbMeasure.dirac x) :=
      Finset.sum_lt_sum (fun x hx ↦ mul_le_mul_of_nonneg_left (h x hx).le (μ.nonneg x))
        ⟨x₀, hx₀, mul_lt_mul_of_pos_left (h x₀ hx₀) hx₀_pos⟩
    _ ≤ ∑ x ∈ μ.support, μ.toFun x * μ.integral (fun y ↦ dist x y) :=
      Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpoint x) (μ.nonneg x)
    _ = pairEnergy μ := rfl
  exact lt_irrefl _ hlt

private lemma dist_self_empPushforward_le_pairEnergy (σ : ConicalBicombing X) [CompleteSpace X]
    (n : ℕ) (hn : 1 ≤ n) (μ : OptimalTransport.FiniteProbMeasure X) :
    dist μ (σ.empPushforward n hn μ) ≤ pairEnergy μ := by
  let : DecidableEq X := Classical.typeDecidableEq X
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let w : μ.support → ℝ := fun a ↦ μ.toFun a.1
  have hw0 : ∀ a, 0 ≤ w a := fun a ↦ μ.nonneg a.1
  have hw1 : ∑ a : μ.support, w a = 1 := by
    rw [Finset.univ_eq_attach, Finset.sum_attach]; exact μ.sum_support_eq_one
  conv_lhs => arg 1; rw [← measureOfFintype_support μ]
  refine (dist_measureOfFintype_le w hw0 hw1 Subtype.val (prodWeight μ (k + 1))
    (prodWeight_nonneg μ (k + 1)) (sum_prodWeight_eq_one μ (k + 1))
    (fun f ↦ σ.tupleMean (k + 1) hn (fun i ↦ (f i).1))
    (fun a f ↦ w a * prodWeight μ (k + 1) f)
    (fun a f ↦ mul_nonneg (hw0 a) (prodWeight_nonneg μ (k + 1) f))
    (fun a ↦ by rw [← Finset.mul_sum, sum_prodWeight_eq_one, mul_one])
    (fun f ↦ by rw [← Finset.sum_mul, hw1, one_mul])).trans ?_
  have hmean_dist (a : μ.support) (f : Fin (k + 1) → μ.support) :
      dist a.1 (σ.tupleMean (k + 1) hn (fun i ↦ (f i).1)) ≤
        (1 / ((k + 1 : ℕ) : ℝ)) * ∑ i : Fin (k + 1), dist a.1 (f i).1 := by
    simpa only [σ.tupleMean_const hn a.1] using
      σ.dist_tupleMean_le hn (fun _ ↦ a.1) (fun i ↦ (f i).1)
  refine (Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦
    Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hmean_dist a f)
        (mul_nonneg (hw0 a) (prodWeight_nonneg μ (k + 1) f))).trans_eq ?_
  have hinner (a : μ.support) :
      (∑ f : Fin (k + 1) → μ.support,
        w a * prodWeight μ (k + 1) f *
          ((1 / ((k + 1 : ℕ) : ℝ)) * ∑ i : Fin (k + 1), dist a.1 (f i).1)) =
        (1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1),
          w a * ∑ b : μ.support, w b * dist a.1 b.1 := by
    have hswap : (∑ f : Fin (k + 1) → μ.support,
          w a * prodWeight μ (k + 1) f *
            ((1 / ((k + 1 : ℕ) : ℝ)) * ∑ i : Fin (k + 1), dist a.1 (f i).1)) =
        ∑ f : Fin (k + 1) → μ.support, ∑ i : Fin (k + 1),
          (1 / ((k + 1 : ℕ) : ℝ)) * (w a * (prodWeight μ (k + 1) f * dist a.1 (f i).1)) := by
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hswap, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hcoord := sum_pi_mul_coord w hw1 k i (fun b ↦ dist a.1 b.1)
    change _ = (1 / ((k : ℝ) + 1)) * (w a * ∑ b : μ.support, w b * dist a.1 b.1)
    rw [← hcoord]; simp only [prodWeight, w]; push_cast; ring
  have hk0 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have houter : (∑ a : μ.support, ∑ f : Fin (k + 1) → μ.support,
        w a * prodWeight μ (k + 1) f *
          ((1 / ((k + 1 : ℕ) : ℝ)) * ∑ i : Fin (k + 1), dist a.1 (f i).1)) =
      ∑ a : μ.support, w a * ∑ b : μ.support, w b * dist a.1 b.1 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hinner a, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      ← mul_assoc, ← mul_assoc, one_div_mul_cancel hk0, one_mul]
  rw [houter]
  simp only [pairEnergy, OptimalTransport.FiniteProbMeasure.integral_def, Finsupp.sum, w]
  have hinner_supp (a : μ.support) :
      (∑ b : μ.support, μ.toFun b.1 * dist a.1 b.1) =
        ∑ y ∈ μ.support, μ.toFun y * dist a.1 y := by
    rw [Finset.univ_eq_attach, Finset.sum_attach μ.support (fun y ↦ μ.toFun y * dist a.1 y)]
  simp_rw [hinner_supp]
  rw [Finset.univ_eq_attach, Finset.sum_attach μ.support (fun x ↦ μ.toFun x *
    ∑ y ∈ μ.support, μ.toFun y * dist x y)]
  rfl

private lemma mem_biUnion_insert_cases {α β : Type*} [DecidableEq α] [DecidableEq β]
    {a : α} {s : Finset α} {F : α → Finset β} {x : β}
    (hx : x ∈ (insert a s).biUnion F) : x ∈ F a ∨ x ∈ s.biUnion F := by
  obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.1 hx
  rcases Finset.mem_insert.1 hb with rfl | hbs
  · exact Or.inl hxb
  · exact Or.inr (Finset.mem_biUnion.2 ⟨b, hbs, hxb⟩)

private def insertBiUnionEquiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    {a : α} {s : Finset α} {F G : α → Finset β}
    (hdF : Disjoint (F a) (s.biUnion F)) (hdG : Disjoint (G a) (s.biUnion G))
    (ea : F a ≃ G a) (es : s.biUnion F ≃ s.biUnion G) :
    (insert a s).biUnion F ≃ (insert a s).biUnion G where
  toFun x := if hx : x.1 ∈ F a then ⟨(ea ⟨x.1, hx⟩).1,
      Finset.mem_biUnion.2 ⟨a, Finset.mem_insert_self a s, (ea _).2⟩⟩
    else let hx' := (mem_biUnion_insert_cases x.2).resolve_left hx
      ⟨(es ⟨x.1, hx'⟩).1, let ⟨b, hbs, hxb⟩ := Finset.mem_biUnion.1 (es _).2
        Finset.mem_biUnion.2 ⟨b, Finset.mem_insert_of_mem hbs, hxb⟩⟩
  invFun y := if hy : y.1 ∈ G a then ⟨(ea.symm ⟨y.1, hy⟩).1,
      Finset.mem_biUnion.2 ⟨a, Finset.mem_insert_self a s, (ea.symm _).2⟩⟩
    else let hy' := (mem_biUnion_insert_cases y.2).resolve_left hy
      ⟨(es.symm ⟨y.1, hy'⟩).1, let ⟨b, hbs, hyb⟩ := Finset.mem_biUnion.1 (es.symm _).2
        Finset.mem_biUnion.2 ⟨b, Finset.mem_insert_of_mem hbs, hyb⟩⟩
  left_inv x := by
    ext; by_cases hx : x.1 ∈ F a
    · have hG : (ea ⟨x.1, hx⟩).1 ∈ G a := (ea _).2
      simp only [dite_eq_left hx, dite_eq_left hG]
      exact congrArg Subtype.val (ea.symm_apply_apply _)
    · have hx' := (mem_biUnion_insert_cases x.2).resolve_left hx
      have hG : (es ⟨x.1, hx'⟩).1 ∉ G a := fun h ↦ Finset.disjoint_left.1 hdG h (es _).2
      simp only [dite_eq_right hx, dite_eq_right hG]
      exact congrArg Subtype.val (es.symm_apply_apply _)
  right_inv y := by
    ext; by_cases hy : y.1 ∈ G a
    · have hF : (ea.symm ⟨y.1, hy⟩).1 ∈ F a := (ea.symm _).2
      simp only [dite_eq_left hy, dite_eq_left hF]
      exact congrArg Subtype.val (ea.apply_symm_apply _)
    · have hy' := (mem_biUnion_insert_cases y.2).resolve_left hy
      have hF : (es.symm ⟨y.1, hy'⟩).1 ∉ F a := fun h ↦ Finset.disjoint_left.1 hdF h (es.symm _).2
      simp only [dite_eq_right hy, dite_eq_right hF]
      exact congrArg Subtype.val (es.apply_symm_apply _)

private lemma exists_perm_card_eq_ge {α : Type*} [Fintype α] [DecidableEq α]
    {N : ℕ} (f g : Fin N → α) :
    ∃ π : Equiv.Perm (Fin N),
      (∑ a : α, min ((Finset.univ.filter fun i ↦ f i = a).card)
        ((Finset.univ.filter fun i ↦ g i = a).card)) ≤
        (Finset.univ.filter fun i ↦ g (π i) = f i).card := by
  let F : α → Finset (Fin N) := fun a ↦ Finset.univ.filter fun i ↦ f i = a
  let G : α → Finset (Fin N) := fun a ↦ Finset.univ.filter fun i ↦ g i = a
  let m : α → ℕ := fun a ↦ min (F a).card (G a).card
  have hF : ∀ a : α, ∃ F' : Finset (Fin N), F' ⊆ F a ∧ F'.card = m a :=
    fun a ↦ Finset.exists_subset_card_eq (min_le_left _ _)
  have hG : ∀ a : α, ∃ G' : Finset (Fin N), G' ⊆ G a ∧ G'.card = m a :=
    fun a ↦ Finset.exists_subset_card_eq (min_le_right _ _)
  let F' : α → Finset (Fin N) := fun a ↦ (hF a).choose
  let G' : α → Finset (Fin N) := fun a ↦ (hG a).choose
  have hF'_sub (a : α) : F' a ⊆ F a := (hF a).choose_spec.1
  have hF'_card (a : α) : (F' a).card = m a := (hF a).choose_spec.2
  have hG'_sub (a : α) : G' a ⊆ G a := (hG a).choose_spec.1
  have hG'_card (a : α) : (G' a).card = m a := (hG a).choose_spec.2
  have hF'_disj : PairwiseDisjoint (Finset.univ : Finset α) F' := fun a _ b _ hab ↦
    Finset.disjoint_left.2 fun i hi₁ hi₂ ↦
      hab ((Finset.mem_filter.1 (hF'_sub a hi₁)).2.symm.trans
        (Finset.mem_filter.1 (hF'_sub b hi₂)).2)
  have hG'_disj : PairwiseDisjoint (Finset.univ : Finset α) G' := fun a _ b _ hab ↦
    Finset.disjoint_left.2 fun i hi₁ hi₂ ↦
      hab ((Finset.mem_filter.1 (hG'_sub a hi₁)).2.symm.trans
        (Finset.mem_filter.1 (hG'_sub b hi₂)).2)
  have hbi : ∀ s : Finset α, PairwiseDisjoint (s : Set α) F' →
      PairwiseDisjoint (s : Set α) G' →
      ∃ e : (s.biUnion F' : Finset (Fin N)) ≃ (s.biUnion G' : Finset (Fin N)),
        ∀ a ∈ s, ∀ x : s.biUnion F', x.1 ∈ F' a → (e x).1 ∈ G' a := by
    intro s hsF hsG; induction s using Finset.induction_on with
    | empty =>
      exact ⟨⟨fun x ↦ False.elim (by simpa using x.2), fun y ↦ False.elim (by simpa using y.2),
        fun x ↦ False.elim (by simpa using x.2), fun y ↦ False.elim (by simpa using y.2)⟩,
        fun _ ha ↦ absurd ha (Finset.notMem_empty _)⟩
    | insert a s ha ih =>
      obtain ⟨es, hes⟩ := ih (hsF.subset (Finset.subset_insert a s))
        (hsG.subset (Finset.subset_insert a s))
      let ea := Finset.equivOfCardEq ((hF'_card a).trans (hG'_card a).symm)
      have hdF : Disjoint (F' a) (s.biUnion F') :=
        (Finset.disjoint_biUnion_right (s := F' a) (t := s) (f := F')).2 fun b hb ↦
          hsF (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) (fun h ↦ ha (h ▸ hb))
      have hdG : Disjoint (G' a) (s.biUnion G') :=
        (Finset.disjoint_biUnion_right (s := G' a) (t := s) (f := G')).2 fun b hb ↦
          hsG (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) (fun h ↦ ha (h ▸ hb))
      refine ⟨insertBiUnionEquiv hdF hdG ea es, fun b hb x hxb ↦ ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hbs
      · simp only [insertBiUnionEquiv, Equiv.coe_fn_mk, dite_eq_left hxb, (ea _).2]
      · have hna : x.1 ∉ F' a := fun h ↦ Finset.disjoint_left.1 hdF h
          (Finset.mem_biUnion.2 ⟨b, hbs, hxb⟩)
        simp only [insertBiUnionEquiv, Equiv.coe_fn_mk, dite_eq_right hna]
        exact hes b hbs ⟨x.1, Finset.mem_biUnion.2 ⟨b, hbs, hxb⟩⟩ hxb
  obtain ⟨eST, heST⟩ := hbi Finset.univ hF'_disj hG'_disj
  let S : Finset (Fin N) := Finset.univ.biUnion F'
  let T : Finset (Fin N) := Finset.univ.biUnion G'
  have hS_card : S.card = ∑ a : α, m a :=
    (Finset.card_biUnion hF'_disj).trans (Finset.sum_congr rfl fun a _ ↦ hF'_card a)
  have hT_card : T.card = ∑ a : α, m a :=
    (Finset.card_biUnion hG'_disj).trans (Finset.sum_congr rfl fun a _ ↦ hG'_card a)
  have eComp : (Finset.univ \ S : Finset (Fin N)) ≃ (Finset.univ \ T : Finset (Fin N)) :=
    Finset.equivOfCardEq (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_sdiff_of_subset (Finset.subset_univ T), hS_card, hT_card])
  let π : Equiv.Perm (Fin N) :=
    { toFun := fun i ↦ if hi : i ∈ S then (eST ⟨i, hi⟩).1 else
        (eComp ⟨i, Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩⟩).1
      invFun := fun j ↦ if hj : j ∈ T then (eST.symm ⟨j, hj⟩).1 else
        (eComp.symm ⟨j, Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hj⟩⟩).1
      left_inv := fun i ↦ by
        by_cases hi : i ∈ S
        · have hj : (eST ⟨i, hi⟩).1 ∈ T := (eST ⟨i, hi⟩).2
          dsimp only; rw [dite_eq_left hi, dite_eq_left hj]
          exact congrArg Subtype.val (eST.symm_apply_apply _)
        · have hj : (eComp ⟨i, Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩⟩).1 ∉ T :=
            (Finset.mem_sdiff.1 (eComp ⟨i, _⟩).2).2
          dsimp only; rw [dite_eq_right hi, dite_eq_right hj]
          exact congrArg Subtype.val (eComp.symm_apply_apply _)
      right_inv := fun j ↦ by
        by_cases hj : j ∈ T
        · have hi : (eST.symm ⟨j, hj⟩).1 ∈ S := (eST.symm ⟨j, hj⟩).2
          dsimp only; rw [dite_eq_left hj, dite_eq_left hi]
          exact congrArg Subtype.val (eST.apply_symm_apply _)
        · have hi : (eComp.symm ⟨j, Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hj⟩⟩).1 ∉ S :=
            (Finset.mem_sdiff.1 (eComp.symm ⟨j, _⟩).2).2
          dsimp only; rw [dite_eq_right hj, dite_eq_right hi]
          exact congrArg Subtype.val (eComp.apply_symm_apply _) }
  refine ⟨π, ?_⟩; rw [← hS_card]
  refine Finset.card_le_card fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩
  simp only [π, Equiv.coe_fn_mk, dite_eq_left hi]
  obtain ⟨a, _, haF⟩ := Finset.mem_biUnion.1 hi
  exact ((Finset.mem_filter.1 (hG'_sub a (heST a (Finset.mem_univ a) ⟨i, hi⟩ haF))).2).trans
    (Finset.mem_filter.1 (hF'_sub a haF)).2.symm

private lemma binomial_abs_sub_le {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : α, w a = 1) (k : ℕ) (a₀ : α) :
    (∑ f : Fin (k + 1) → α, (∏ l : Fin (k + 1), w (f l)) *
        |((Finset.univ.filter fun i ↦ f i = a₀).card : ℝ) - ((k : ℝ) + 1) * w a₀|) ≤
      Real.sqrt ((k : ℝ) + 1) / 2 := by
  let cnt : (Fin (k + 1) → α) → ℕ := fun f ↦ (Finset.univ.filter fun i ↦ f i = a₀).card
  let W : (Fin (k + 1) → α) → ℝ := fun f ↦ ∏ l : Fin (k + 1), w (f l)
  have hW0 : ∀ f, 0 ≤ W f := fun f ↦ Finset.prod_nonneg fun i _ ↦ hw0 (f i)
  have hW1 : ∑ f : Fin (k + 1) → α, W f = 1 :=
    (Fintype.sum_pow w (k + 1)).symm.trans (by rw [hw1, one_pow])
  let ψ : α → ℝ := fun b ↦ (if b = a₀ then (1 : ℝ) else 0) - w a₀
  have hcnt (f : Fin (k + 1) → α) :
      (∑ i : Fin (k + 1), ψ (f i)) = (cnt f : ℝ) - ((k : ℝ) + 1) * w a₀ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    congr 1
    rw [← Finset.sum_filter (s := (Finset.univ : Finset (Fin (k + 1)))) (p := fun i ↦ f i = a₀)
      (f := fun _ ↦ (1 : ℝ)), Finset.sum_const, nsmul_eq_mul, mul_one]
  have hmean : (∑ b : α, w b * ψ b) = 0 := by
    calc (∑ b : α, w b * ψ b)
        = ∑ b : α, ((if b = a₀ then w b else 0) - w b * w a₀) :=
            Finset.sum_congr rfl fun b _ ↦ by
              by_cases h : b = a₀
              · simp [ψ, h]; ring
              · simp [ψ, h]
      _ = (∑ b : α, if b = a₀ then w b else 0) - (∑ b : α, w b) * w a₀ := by
            rw [Finset.sum_sub_distrib, Finset.sum_mul]
      _ = 0 := by simp [Finset.sum_ite_eq', hw1]
  have hvar : (∑ b : α, w b * (ψ b * ψ b)) = w a₀ * (1 - w a₀) := by
    calc (∑ b : α, w b * (ψ b * ψ b))
        = ∑ b : α, ((if b = a₀ then w b * ψ b else 0) - w a₀ * (w b * ψ b)) :=
            Finset.sum_congr rfl fun b _ ↦ by by_cases h : b = a₀ <;> simp [ψ, h] <;> ring
      _ = (∑ b : α, if b = a₀ then w b * ψ b else 0) - w a₀ * ∑ b : α, w b * ψ b := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = w a₀ * (1 - w a₀) := by
            rw [hmean, mul_zero, sub_zero, Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte, ψ]
  have hm2 : (∑ f : Fin (k + 1) → α, W f * ((cnt f : ℝ) - ((k : ℝ) + 1) * w a₀) ^ 2) =
      ((k : ℝ) + 1) * (w a₀ * (1 - w a₀)) := by
    have hinner : ∀ i : Fin (k + 1),
        (∑ j : Fin (k + 1), ∑ f : Fin (k + 1) → α, (∏ l : Fin (k + 1), w (f l)) *
          (ψ (f i) * ψ (f j))) = w a₀ * (1 - w a₀) := fun i ↦ by
      rw [Finset.sum_eq_single i]
      · exact (sum_pi_mul_coord w hw1 k i (fun b ↦ ψ b * ψ b)).trans hvar
      · intro j _ hij; rw [sum_pi_mul_coord_pair w hw1 k hij ψ ψ, hmean, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [show (∑ f : Fin (k + 1) → α, W f * ((cnt f : ℝ) - ((k : ℝ) + 1) * w a₀) ^ 2) =
        ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), ∑ f : Fin (k + 1) → α,
          (∏ l : Fin (k + 1), w (f l)) * (ψ (f i) * ψ (f j)) by
      simp_rw [W, ← hcnt, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm]
    simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hquarter : w a₀ * (1 - w a₀) ≤ 1 / 4 := by nlinarith [sq_nonneg (w a₀ - 1 / 2)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun f : Fin (k + 1) → α ↦ Real.sqrt (W f))
    (fun f : Fin (k + 1) → α ↦ Real.sqrt (W f) * |(cnt f : ℝ) - ((k : ℝ) + 1) * w a₀|)
  have h1 : (∑ f : Fin (k + 1) → α,
      Real.sqrt (W f) * (Real.sqrt (W f) * |(cnt f : ℝ) - ((k : ℝ) + 1) * w a₀|)) =
      ∑ f : Fin (k + 1) → α, W f * |(cnt f : ℝ) - ((k : ℝ) + 1) * w a₀| :=
    Finset.sum_congr rfl fun f _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hW0 f)]
  have h2 : (∑ f : Fin (k + 1) → α, Real.sqrt (W f) ^ 2) = 1 :=
    (Finset.sum_congr rfl fun f _ ↦ Real.sq_sqrt (hW0 f)).trans hW1
  have h3 : (∑ f : Fin (k + 1) → α,
      (Real.sqrt (W f) * |(cnt f : ℝ) - ((k : ℝ) + 1) * w a₀|) ^ 2) =
      ((k : ℝ) + 1) * (w a₀ * (1 - w a₀)) := by
    have hmul : ∀ f : Fin (k + 1) → α,
        (Real.sqrt (W f) * |(cnt f : ℝ) - ((k : ℝ) + 1) * w a₀|) ^ 2 =
          W f * ((cnt f : ℝ) - ((k : ℝ) + 1) * w a₀) ^ 2 := fun f ↦ by
      rw [mul_pow, Real.sq_sqrt (hW0 f), sq_abs]
    simp_rw [hmul]; exact hm2
  rw [h1, h2, h3, one_mul] at hcs
  have hroot : Real.sqrt (((k : ℝ) + 1) / 4) = Real.sqrt ((k : ℝ) + 1) / 2 := by
    rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact (Real.le_sqrt_of_sq_le (hcs.trans (by nlinarith))).trans_eq hroot

private lemma pairEnergy_empPushforward_le (σ : ConicalBicombing X) [CompleteSpace X]
    (k : ℕ) (μ : OptimalTransport.FiniteProbMeasure X) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ x ∈ μ.support, ∀ y ∈ μ.support, dist x y ≤ D) :
    pairEnergy (σ.empPushforward (k + 1) (by omega) μ) ≤
      D * (μ.support.card : ℝ) / Real.sqrt (k + 1 : ℝ) := by
  let : DecidableEq X := Classical.typeDecidableEq X
  let hn : 1 ≤ k + 1 := by omega
  let α := μ.support; let w : α → ℝ := fun a ↦ μ.toFun a.1
  have hw0 : ∀ a, 0 ≤ w a := fun a ↦ μ.nonneg a.1
  have hw1 : ∑ a : α, w a = 1 := by
    rw [Finset.univ_eq_attach, Finset.sum_attach]; exact μ.sum_support_eq_one
  let W : (Fin (k + 1) → α) → ℝ := prodWeight μ (k + 1)
  have hW0 : ∀ f, 0 ≤ W f := prodWeight_nonneg μ (k + 1)
  have hW1 : ∑ f : Fin (k + 1) → α, W f = 1 := sum_prodWeight_eq_one μ (k + 1)
  let M : (Fin (k + 1) → α) → X := fun f ↦ σ.tupleMean (k + 1) hn (fun i ↦ (f i).1)
  have hPE : pairEnergy (σ.empPushforward (k + 1) hn μ) =
      ∑ f : Fin (k + 1) → α, ∑ g : Fin (k + 1) → α, W f * W g * dist (M f) (M g) := by
    change pairEnergy (measureOfFintype W hW0 hW1 M) = _
    rw [pairEnergy, integral_measureOfFintype]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [integral_measureOfFintype, Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ ↦ by ring
  let cnt : α → (Fin (k + 1) → α) → ℕ :=
    fun a f ↦ (Finset.univ.filter fun i ↦ f i = a).card
  have hpt : ∀ f g : Fin (k + 1) → α, dist (M f) (M g) ≤ (D / ((k : ℝ) + 1)) *
      ∑ a : α, (|(cnt a f : ℝ) - ((k : ℝ) + 1) * w a| +
        |(cnt a g : ℝ) - ((k : ℝ) + 1) * w a|) := by
    intro f g; obtain ⟨π, hπ⟩ := exists_perm_card_eq_ge f g
    let hit : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ g (π i) = f i
    have hmean_eq : M g = M (g ∘ π) := (σ.tupleMean_perm hn (fun i ↦ (g i).1) π).symm
    have hdist1 : dist (M f) (M g) ≤
        (D / ((k : ℝ) + 1)) * (((k : ℝ) + 1) - (hit.card : ℝ)) := by
      rw [hmean_eq]
      refine (σ.dist_tupleMean_le hn (fun i ↦ (f i).1) (fun i ↦ ((g ∘ π) i).1)).trans ?_
      have hcoord : ∀ i : Fin (k + 1),
          dist (f i).1 ((g ∘ π) i).1 ≤ if i ∈ hit then (0 : ℝ) else D := fun i ↦ by
        by_cases hi : i ∈ hit
        · simp only [hi, ↓reduceIte, Function.comp_apply, (Finset.mem_filter.1 hi).2, dist_self,
            le_rfl]
        · simp only [hi, ↓reduceIte]; exact hD (f i).1 (f i).2 ((g ∘ π) i).1 ((g ∘ π) i).2
      have hif : (∑ i : Fin (k + 1), if i ∈ hit then (0 : ℝ) else D) =
          (((k : ℝ) + 1) - (hit.card : ℝ)) * D := by
        calc (∑ i : Fin (k + 1), if i ∈ hit then (0 : ℝ) else D)
            = ∑ i : Fin (k + 1), (D - if i ∈ hit then D else 0) :=
                Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ hit <;> simp [hi]
          _ = ((k : ℝ) + 1) * D - (∑ i : Fin (k + 1), if i ∈ hit then D else 0) := by
                rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
                  Nat.cast_add, Nat.cast_one]
          _ = (((k : ℝ) + 1) - (hit.card : ℝ)) * D := by
                have hs : (∑ i : Fin (k + 1), if i ∈ hit then D else 0) = (hit.card : ℝ) * D := by
                  rw [← Finset.sum_filter (s := (Finset.univ : Finset (Fin (k + 1))))
                    (p := fun i ↦ i ∈ hit) (f := fun _ ↦ D)]
                  simp [Finset.sum_const, nsmul_eq_mul]
                rw [hs]; ring
      rw [Nat.cast_add, Nat.cast_one]
      exact (mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq hif) (by positivity)).trans_eq (by ring)
    have hcnt_sum : (∑ a : α, (cnt a f : ℝ)) = (k : ℝ) + 1 := by
      have hnat : ∑ a : α, cnt a f = k + 1 := by
        simpa [cnt, Finset.card_fin] using Finset.sum_card_fiberwise_eq_card_filter
          (s := Finset.univ) (t := Finset.univ) f
      exact_mod_cast hnat
    have hmin_sum : (∑ a : α, min (cnt a f : ℝ) (cnt a g : ℝ)) ≤ (hit.card : ℝ) := by
      have hcast : ((∑ a : α, min (cnt a f) (cnt a g) : ℕ) : ℝ) =
          ∑ a : α, min (cnt a f : ℝ) (cnt a g : ℝ) := by
        rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun a _ ↦ Nat.cast_min _ _
      rw [← hcast]; exact_mod_cast hπ
    have hcomb : ((k : ℝ) + 1) - (hit.card : ℝ) ≤
        ∑ a : α, (|(cnt a f : ℝ) - ((k : ℝ) + 1) * w a| +
          |(cnt a g : ℝ) - ((k : ℝ) + 1) * w a|) := by
      calc ((k : ℝ) + 1) - (hit.card : ℝ)
          ≤ (∑ a : α, (cnt a f : ℝ)) - ∑ a : α, min (cnt a f : ℝ) (cnt a g : ℝ) := by linarith
        _ = ∑ a : α, ((cnt a f : ℝ) - min (cnt a f : ℝ) (cnt a g : ℝ)) := by
              rw [Finset.sum_sub_distrib]
        _ ≤ ∑ a : α, (|(cnt a f : ℝ) - ((k : ℝ) + 1) * w a| +
              |(cnt a g : ℝ) - ((k : ℝ) + 1) * w a|) := by
              refine Finset.sum_le_sum fun a _ ↦ ?_
              rcases le_total (cnt a f : ℝ) (cnt a g : ℝ) with hfg | hfg
              · rw [min_eq_left hfg, sub_self]; exact add_nonneg (abs_nonneg _) (abs_nonneg _)
              · rw [min_eq_right hfg]
                calc (cnt a f : ℝ) - (cnt a g : ℝ)
                    = ((cnt a f : ℝ) - ((k : ℝ) + 1) * w a) +
                        (((k : ℝ) + 1) * w a - (cnt a g : ℝ)) := by ring
                  _ ≤ |(cnt a f : ℝ) - ((k : ℝ) + 1) * w a| +
                        |(cnt a g : ℝ) - ((k : ℝ) + 1) * w a| :=
                      add_le_add (le_abs_self _) (by rw [abs_sub_comm]; exact le_abs_self _)
    exact hdist1.trans (mul_le_mul_of_nonneg_left hcomb (by positivity))
  have hsum_fg (a : α) :
      (∑ f : Fin (k + 1) → α, ∑ g : Fin (k + 1) → α,
          W f * W g * (|(cnt a f : ℝ) - ((k : ℝ) + 1) * w a| +
            |(cnt a g : ℝ) - ((k : ℝ) + 1) * w a|)) ≤ Real.sqrt ((k : ℝ) + 1) := by
    have hsplit : ∀ f g : Fin (k + 1) → α,
        W f * W g * (|(cnt a f : ℝ) - ((k : ℝ) + 1) * w a| +
          |(cnt a g : ℝ) - ((k : ℝ) + 1) * w a|) =
          W f * W g * |(cnt a f : ℝ) - ((k : ℝ) + 1) * w a| +
          W f * W g * |(cnt a g : ℝ) - ((k : ℝ) + 1) * w a| := fun _ _ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hA : (∑ f : Fin (k + 1) → α, ∑ g : Fin (k + 1) → α,
        W f * W g * |(cnt a f : ℝ) - ((k : ℝ) + 1) * w a|) =
        ∑ f : Fin (k + 1) → α, W f * |(cnt a f : ℝ) - ((k : ℝ) + 1) * w a| :=
      Finset.sum_congr rfl fun f _ ↦ by
        rw [show (∑ g : Fin (k + 1) → α, W f * W g * |(cnt a f : ℝ) - ((k : ℝ) + 1) * w a|) =
            W f * |(cnt a f : ℝ) - ((k : ℝ) + 1) * w a| * ∑ g : Fin (k + 1) → α, W g by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ ↦ by ring, hW1, mul_one]
    have hB : (∑ f : Fin (k + 1) → α, ∑ g : Fin (k + 1) → α,
        W f * W g * |(cnt a g : ℝ) - ((k : ℝ) + 1) * w a|) =
        ∑ g : Fin (k + 1) → α, W g * |(cnt a g : ℝ) - ((k : ℝ) + 1) * w a| := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun g _ ↦ by
        rw [show (∑ f : Fin (k + 1) → α, W f * W g * |(cnt a g : ℝ) - ((k : ℝ) + 1) * w a|) =
            (∑ f : Fin (k + 1) → α, W f) * (W g * |(cnt a g : ℝ) - ((k : ℝ) + 1) * w a|) by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ ↦ by ring, hW1, one_mul]
    have hsingle : (∑ f : Fin (k + 1) → α, W f * |(cnt a f : ℝ) - ((k : ℝ) + 1) * w a|) ≤
        Real.sqrt ((k : ℝ) + 1) / 2 := binomial_abs_sub_le w hw0 hw1 k a
    linarith
  rw [hPE]
  let err (a : α) (f : Fin (k + 1) → α) : ℝ := |(cnt a f : ℝ) - ((k : ℝ) + 1) * w a|
  calc (∑ f : Fin (k + 1) → α, ∑ g : Fin (k + 1) → α, W f * W g * dist (M f) (M g))
      ≤ ∑ f : Fin (k + 1) → α, ∑ g : Fin (k + 1) → α,
          (D / ((k : ℝ) + 1)) * ∑ a : α, W f * W g * (err a f + err a g) := by
          refine Finset.sum_le_sum fun f _ ↦ Finset.sum_le_sum fun g _ ↦ ?_
          rw [← Finset.mul_sum, mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hpt f g) (mul_nonneg (hW0 f) (hW0 g))
    _ = (D / ((k : ℝ) + 1)) * ∑ a : α,
          ∑ f : Fin (k + 1) → α, ∑ g : Fin (k + 1) → α, W f * W g * (err a f + err a g) := by
          trans ∑ f : Fin (k + 1) → α, ∑ a : α,
              ∑ g : Fin (k + 1) → α, (D / ((k : ℝ) + 1)) * (W f * W g * (err a f + err a g))
          · refine Finset.sum_congr rfl fun f _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun g _ ↦ Finset.mul_sum _ _ _
          · rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun f _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ (D / ((k : ℝ) + 1)) * ((μ.support.card : ℝ) * Real.sqrt ((k : ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa [Finset.sum_const, nsmul_eq_mul, α, err] using
            Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hsum_fg a
    _ = D * (μ.support.card : ℝ) / Real.sqrt ((k : ℝ) + 1) := by
          have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hsne : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 hkpos).ne'
          rw [eq_div_iff hsne]
          calc (D / ((k : ℝ) + 1)) * ((μ.support.card : ℝ) * Real.sqrt ((k : ℝ) + 1)) *
                  Real.sqrt ((k : ℝ) + 1)
              = D * (μ.support.card : ℝ) *
                  ((Real.sqrt ((k : ℝ) + 1)) ^ 2 / ((k : ℝ) + 1)) := by ring
            _ = D * (μ.support.card : ℝ) := by
                  rw [Real.sq_sqrt hkpos.le, div_self hkpos.ne', mul_one]

end EmpiricalPushforward

/-! ### 2. Basso's 1-Lipschitz Barycenter Theorem on $\mathcal{P}_{\mathrm{fin}}(X)$ -/

section BarycenterTheorem

private def baryExpAndArity : ℕ → ℕ × ℕ
  | 0 => (1, 4 ^ 2)
  | k + 1 =>
    let prev := baryExpAndArity k
    let eNext := prev.1 * prev.2
    (eNext, 4 ^ ((k + 2) * eNext + (k + 2)))

private def baryExp (k : ℕ) : ℕ := (baryExpAndArity k).1

private def baryArity (k : ℕ) : ℕ := (baryExpAndArity k).2

private lemma baryArity_eq (k : ℕ) : baryArity k = 4 ^ ((k + 1) * baryExp k + (k + 1)) := by
  cases k <;> rfl

private lemma one_le_baryArity (k : ℕ) : 1 ≤ baryArity k := by
  rw [baryArity_eq]; exact Nat.one_le_pow _ _ (by omega)

section MetricSpace
variable {X : Type*} [MetricSpace X]

private def supportDiam (μ : OptimalTransport.FiniteProbMeasure X) : ℝ :=
  μ.support.sup' μ.support_nonempty fun x ↦
    μ.support.sup' μ.support_nonempty fun y ↦ dist x y

private lemma supportDiam_nonneg (μ : OptimalTransport.FiniteProbMeasure X) :
    0 ≤ supportDiam μ := by
  obtain ⟨x₀, hx₀⟩ := μ.support_nonempty
  exact dist_nonneg.trans <| (Finset.le_sup' (fun y ↦ dist x₀ y) hx₀).trans
    (Finset.le_sup' (fun x ↦ μ.support.sup' μ.support_nonempty fun y ↦ dist x y) hx₀)

private lemma dist_le_supportDiam (μ : OptimalTransport.FiniteProbMeasure X)
    {x y : X} (hx : x ∈ μ.support) (hy : y ∈ μ.support) : dist x y ≤ supportDiam μ :=
  (Finset.le_sup' (fun z ↦ dist x z) hy).trans
    (Finset.le_sup' (fun w ↦ μ.support.sup' μ.support_nonempty fun z ↦ dist w z) hx)

private lemma cauchySeq_of_shift {α : Type*} [PseudoMetricSpace α] {u : ℕ → α} (m : ℕ)
    (hu : CauchySeq (fun j ↦ u (j + m))) : CauchySeq u := by
  rw [Metric.cauchySeq_iff] at hu ⊢
  intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
  refine ⟨N + m, fun a ha b hb ↦ ?_⟩
  obtain ⟨ja, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : m ≤ a)
  obtain ⟨jb, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : m ≤ b)
  exact hN ja (by omega) jb (by omega)

private def barySeq (σ : ConicalBicombing X)
    (μ : OptimalTransport.FiniteProbMeasure X) : ℕ → OptimalTransport.FiniteProbMeasure X
  | 0 => μ
  | k + 1 => σ.empPushforward (baryArity k) (one_le_baryArity k) (barySeq σ μ k)

private lemma card_support_barySeq_le (σ : ConicalBicombing X)
    (μ : OptimalTransport.FiniteProbMeasure X) (k : ℕ) :
    (barySeq σ μ k).support.card ≤ μ.support.card ^ baryExp k := by
  induction k with
  | zero => simp [barySeq, baryExp, baryExpAndArity]
  | succ k ih =>
    refine (σ.card_support_empPushforward_le _ _ _).trans ?_
    change _ ≤ μ.support.card ^ (baryExp k * baryArity k)
    rw [pow_mul]; exact Nat.pow_le_pow_left ih _

private def baryApprox (σ : ConicalBicombing X)
    (μ : OptimalTransport.FiniteProbMeasure X) (k : ℕ) : X :=
  (exists_mem_support_dist_dirac_le_pairEnergy (barySeq σ μ (k + 1))).choose

private lemma baryApprox_mem_support (σ : ConicalBicombing X)
    (μ : OptimalTransport.FiniteProbMeasure X) (k : ℕ) :
    baryApprox σ μ k ∈ (barySeq σ μ (k + 1)).support :=
  (exists_mem_support_dist_dirac_le_pairEnergy (barySeq σ μ (k + 1))).choose_spec.1

private lemma dist_barySeq_dirac_baryApprox (σ : ConicalBicombing X)
    (μ : OptimalTransport.FiniteProbMeasure X) (k : ℕ) :
    dist (barySeq σ μ (k + 1)) (OptimalTransport.FiniteProbMeasure.dirac (baryApprox σ μ k)) ≤
      pairEnergy (barySeq σ μ (k + 1)) :=
  (exists_mem_support_dist_dirac_le_pairEnergy (barySeq σ μ (k + 1))).choose_spec.2

end MetricSpace

section CompleteSpace
variable {X : Type*} [MetricSpace X] [CompleteSpace X]

private lemma dist_barySeq_le (σ : ConicalBicombing X)
    (μ ν : OptimalTransport.FiniteProbMeasure X) (k : ℕ) :
    dist (barySeq σ μ k) (barySeq σ ν k) ≤ dist μ ν := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact ((σ.lipschitzWith_one_empPushforward (baryArity k)
      (one_le_baryArity k)).dist_le_mul_of_le ih).trans_eq (one_mul _)

private lemma barySeq_dirac (σ : ConicalBicombing X) (x : X) (k : ℕ) :
    barySeq σ (OptimalTransport.FiniteProbMeasure.dirac x) k =
      OptimalTransport.FiniteProbMeasure.dirac x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [barySeq, ih, σ.empPushforward_dirac]

private lemma support_barySeq_subset (σ : ConicalBicombing X)
    (μ : OptimalTransport.FiniteProbMeasure X) (k : ℕ) :
    ((barySeq σ μ k).support : Set X) ⊆ σ.closedConvexHull (μ.support : Set X) := by
  induction k with
  | zero => exact σ.subset_closedConvexHull (μ.support : Set X)
  | succ k ih =>
    exact (σ.support_empPushforward_subset _ _ _).trans
      ((σ.closedConvexHull_mono ih).trans_eq (σ.closedConvexHull_idempotent _))

private lemma pairEnergy_barySeq_succ_le (σ : ConicalBicombing X)
    (μ : OptimalTransport.FiniteProbMeasure X) {k : ℕ} (hk : μ.support.card ≤ k) :
    pairEnergy (barySeq σ μ (k + 1)) ≤ supportDiam μ * (1 / 2 : ℝ) ^ (k + 1) := by
  have hdiam_k : ∀ x ∈ (barySeq σ μ k).support, ∀ y ∈ (barySeq σ μ k).support,
      dist x y ≤ supportDiam μ := fun x hx y hy ↦
    σ.dist_le_of_mem_closedConvexHull (fun a ha b hb ↦ dist_le_supportDiam μ ha hb)
      (support_barySeq_subset σ μ k hx) (support_barySeq_subset σ μ k hy)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (one_le_baryArity k))
  have hpe_raw := pairEnergy_empPushforward_le σ n (barySeq σ μ k) (supportDiam_nonneg μ) hdiam_k
  have hemp : σ.empPushforward (baryArity k) (one_le_baryArity k) (barySeq σ μ k) =
      σ.empPushforward (n + 1) (by omega) (barySeq σ μ k) := by congr 1
  have hpe : pairEnergy (barySeq σ μ (k + 1)) ≤
      supportDiam μ * ((barySeq σ μ k).support.card : ℝ) / Real.sqrt (baryArity k) := by
    change pairEnergy (σ.empPushforward (baryArity k) (one_le_baryArity k) (barySeq σ μ k)) ≤ _
    rw [hemp, hn]; exact_mod_cast hpe_raw
  have hcard : ((barySeq σ μ k).support.card : ℝ) ≤ (μ.support.card : ℝ) ^ baryExp k := by
    exact_mod_cast card_support_barySeq_le σ μ k
  have hk_pow : μ.support.card ≤ 2 ^ (k + 1) :=
    hk.trans (by omega : k ≤ k + 1) |>.trans Nat.lt_two_pow_self.le
  have hbase : ((μ.support.card : ℝ) ^ baryExp k) ≤ (2 : ℝ) ^ ((k + 1) * baryExp k) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hk_pow) _
  have hsqrt : Real.sqrt (baryArity k) =
      (2 : ℝ) ^ ((k + 1) * baryExp k) * (2 : ℝ) ^ (k + 1) := by
    rw [baryArity_eq]; push_cast
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul,
      mul_comm 2 ((k + 1) * baryExp k + (k + 1)), pow_mul, Real.sqrt_sq (by positivity), pow_add]
  have hspos : (0 : ℝ) < Real.sqrt (baryArity k) :=
    Real.sqrt_pos.2 (by exact_mod_cast one_le_baryArity k)
  refine hpe.trans ?_
  calc supportDiam μ * ((barySeq σ μ k).support.card : ℝ) / Real.sqrt (baryArity k)
      ≤ supportDiam μ * ((2 : ℝ) ^ ((k + 1) * baryExp k)) / Real.sqrt (baryArity k) := by
          gcongr
          · exact supportDiam_nonneg μ
          · exact hcard.trans hbase
    _ = supportDiam μ * (1 / 2 : ℝ) ^ (k + 1) := by
          rw [hsqrt]; have hpne : ((2 : ℝ) ^ ((k + 1) * baryExp k)) ≠ 0 := by positivity
          rw [mul_div_assoc, div_mul_eq_div_div, div_self hpne, one_div_pow]

private lemma cauchySeq_baryApprox (σ : ConicalBicombing X)
    (μ : OptimalTransport.FiniteProbMeasure X) : CauchySeq (baryApprox σ μ) := by
  let m := μ.support.card; refine cauchySeq_of_shift m ?_
  let C := 3 * supportDiam μ * (1 / 2 : ℝ) ^ (m + 1)
  refine cauchySeq_of_le_geometric (1 / 2) C (by norm_num) fun j ↦ ?_
  set k := j + m
  have hk : m ≤ k := Nat.le_add_left m j; have hk1 : m ≤ k + 1 := Nat.le_succ_of_le hk
  have h1 := dist_barySeq_dirac_baryApprox σ μ k
  have h2 : dist (barySeq σ μ (k + 1)) (barySeq σ μ (k + 2)) ≤
      pairEnergy (barySeq σ μ (k + 1)) :=
    dist_self_empPushforward_le_pairEnergy σ (baryArity (k + 1))
      (one_le_baryArity (k + 1)) (barySeq σ μ (k + 1))
  have h3 : dist (barySeq σ μ (k + 2))
      (OptimalTransport.FiniteProbMeasure.dirac (baryApprox σ μ (k + 1))) ≤
      pairEnergy (barySeq σ μ (k + 2)) :=
    dist_barySeq_dirac_baryApprox σ μ (k + 1)
  have htri : dist (OptimalTransport.FiniteProbMeasure.dirac (baryApprox σ μ k))
      (OptimalTransport.FiniteProbMeasure.dirac (baryApprox σ μ (k + 1))) ≤
      dist (OptimalTransport.FiniteProbMeasure.dirac (baryApprox σ μ k)) (barySeq σ μ (k + 1)) +
        dist (barySeq σ μ (k + 1)) (barySeq σ μ (k + 2)) +
        dist (barySeq σ μ (k + 2))
          (OptimalTransport.FiniteProbMeasure.dirac (baryApprox σ μ (k + 1))) :=
    (dist_triangle _ _ _).trans (add_le_add_left (dist_triangle _ _ _) _)
  rw [OptimalTransport.FiniteProbMeasure.dist_dirac_dirac,
    dist_comm (OptimalTransport.FiniteProbMeasure.dirac (baryApprox σ μ k))] at htri
  have hp1 := pairEnergy_barySeq_succ_le σ μ hk
  have h2le : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)]
  have hp2' : pairEnergy (barySeq σ μ (k + 2)) ≤ supportDiam μ * (1 / 2 : ℝ) ^ (k + 1) :=
    (pairEnergy_barySeq_succ_le σ μ hk1).trans
      (mul_le_mul_of_nonneg_left h2le (supportDiam_nonneg μ))
  calc dist (baryApprox σ μ (j + m)) (baryApprox σ μ (j + 1 + m))
      = dist (baryApprox σ μ k) (baryApprox σ μ (k + 1)) := by congr 2; ring
    _ ≤ pairEnergy (barySeq σ μ (k + 1)) + pairEnergy (barySeq σ μ (k + 1)) +
          pairEnergy (barySeq σ μ (k + 2)) := by linarith
    _ ≤ 3 * supportDiam μ * (1 / 2 : ℝ) ^ (k + 1) := by linarith
    _ = C * (1 / 2 : ℝ) ^ j := by simp only [C, k]; ring

/-- Basso's canonical $1$-Lipschitz conical barycenter on `OptimalTransport.FiniteProbMeasure X`. -/
def conicalBarycenter (σ : ConicalBicombing X)
    (μ : OptimalTransport.FiniteProbMeasure X) : X :=
  have : Nonempty X := ⟨baryApprox σ μ 0⟩
  limUnder atTop (baryApprox σ μ)

private lemma tendsto_baryApprox (σ : ConicalBicombing X)
    (μ : OptimalTransport.FiniteProbMeasure X) :
    Tendsto (baryApprox σ μ) atTop (𝓝 (conicalBarycenter σ μ)) := by
  have : Nonempty X := ⟨baryApprox σ μ 0⟩
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchySeq_baryApprox σ μ))

private lemma tendsto_barySeq_dirac (σ : ConicalBicombing X)
    (μ : OptimalTransport.FiniteProbMeasure X) :
    Tendsto (barySeq σ μ) atTop
      (𝓝 (OptimalTransport.FiniteProbMeasure.dirac (conicalBarycenter σ μ))) := by
  rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_dist_tendsto_zero]
  have h1 : Tendsto (fun j : ℕ ↦
      pairEnergy (barySeq σ μ (j + μ.support.card + 1)) +
        dist (baryApprox σ μ (j + μ.support.card)) (conicalBarycenter σ μ))
      atTop (𝓝 (0 + 0)) := by
    refine Tendsto.add ?_ (tendsto_iff_dist_tendsto_zero.1
      ((tendsto_add_atTop_iff_nat μ.support.card).2 (tendsto_baryApprox σ μ)))
    have hgeo : Tendsto (fun j : ℕ ↦ supportDiam μ * (1 / 2 : ℝ) ^ (j + μ.support.card + 1))
        atTop (𝓝 0) := by
      have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul
        (supportDiam μ * (1 / 2 : ℝ) ^ (μ.support.card + 1))
      rw [mul_zero] at hg
      exact hg.congr fun j ↦ by
        rw [show j + μ.support.card + 1 = (μ.support.card + 1) + j by omega, pow_add]; ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeo
      (fun _ ↦ pairEnergy_nonneg _)
      (fun _ ↦ pairEnergy_barySeq_succ_le σ μ (Nat.le_add_left _ _))
  rw [add_zero] at h1
  have h2 : Tendsto (fun j : ℕ ↦
      dist (barySeq σ μ (j + μ.support.card + 1))
        (OptimalTransport.FiniteProbMeasure.dirac (conicalBarycenter σ μ)))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun _ ↦ dist_nonneg) fun j ↦ ?_
    have htri := dist_triangle (barySeq σ μ (j + μ.support.card + 1))
      (OptimalTransport.FiniteProbMeasure.dirac (baryApprox σ μ (j + μ.support.card)))
      (OptimalTransport.FiniteProbMeasure.dirac (conicalBarycenter σ μ))
    rw [OptimalTransport.FiniteProbMeasure.dist_dirac_dirac] at htri
    exact htri.trans (add_le_add_left (dist_barySeq_dirac_baryApprox σ μ (j + μ.support.card)) _)
  exact (tendsto_add_atTop_iff_nat μ.support.card).1
    (h2.congr fun j ↦ by rw [show j + μ.support.card + 1 = (j + 1) + μ.support.card by omega])

/-- Basso's barycenter `σ.conicalBarycenter` is `1`-Lipschitz in the $1$-Wasserstein metric. -/
theorem lipschitzWith_one_conicalBarycenter (σ : ConicalBicombing X) :
    LipschitzWith 1 σ.conicalBarycenter := by
  refine LipschitzWith.of_dist_le_mul fun μ ν ↦ ?_
  rw [NNReal.coe_one, one_mul, ← OptimalTransport.FiniteProbMeasure.dist_dirac_dirac]
  exact le_of_tendsto ((tendsto_barySeq_dirac σ μ).dist (tendsto_barySeq_dirac σ ν))
    (Eventually.of_forall (dist_barySeq_le σ μ ν))

/-- Basso's barycenter `σ.conicalBarycenter` fixes every Dirac probability measure. -/
@[simp] theorem conicalBarycenter_dirac (σ : ConicalBicombing X) (x : X) :
    σ.conicalBarycenter (OptimalTransport.FiniteProbMeasure.dirac x) = x := by
  have hap : baryApprox σ (OptimalTransport.FiniteProbMeasure.dirac x) = fun _ ↦ x := by
    ext k
    have hmem := baryApprox_mem_support σ (OptimalTransport.FiniteProbMeasure.dirac x) k
    rw [barySeq_dirac, OptimalTransport.FiniteProbMeasure.support_dirac,
      Finset.mem_singleton] at hmem
    exact hmem
  have ht := tendsto_baryApprox σ (OptimalTransport.FiniteProbMeasure.dirac x)
  rw [hap] at ht; exact tendsto_nhds_unique ht tendsto_const_nhds

/-- For every finitely supported probability measure `μ`, `σ.conicalBarycenter μ` lies in the
closed `σ`-convex hull $\overline{\mathrm{conv}}_\sigma(\mathrm{supp}(\mu))$. -/
theorem conicalBarycenter_mem_closedConvexHull (σ : ConicalBicombing X)
    (μ : OptimalTransport.FiniteProbMeasure X) :
    σ.conicalBarycenter μ ∈ σ.closedConvexHull (μ.support : Set X) :=
  (σ.isClosed_closedConvexHull (μ.support : Set X)).mem_of_tendsto
    (tendsto_baryApprox σ μ) (Eventually.of_forall fun k ↦
      support_barySeq_subset σ μ (k + 1) (baryApprox_mem_support σ μ k))

/-- **Basso's Theorem.** Every complete metric space `X` equipped with a conical geodesic
bicombing `σ` admits a `1`-Lipschitz barycenter `β : OptimalTransport.FiniteProbMeasure X → X`
such that `β μ ∈ σ.closedConvexHull (μ.support : Set X)` for every `μ`. -/
theorem exists_isLipschitzBarycenter (σ : ConicalBicombing X) :
    ∃ β : OptimalTransport.FiniteProbMeasure X → X,
      OptimalTransport.IsLipschitzBarycenter X 1 β ∧
        ∀ μ : OptimalTransport.FiniteProbMeasure X,
          β μ ∈ σ.closedConvexHull (μ.support : Set X) :=
  ⟨σ.conicalBarycenter,
    ⟨σ.lipschitzWith_one_conicalBarycenter, σ.conicalBarycenter_dirac⟩,
    σ.conicalBarycenter_mem_closedConvexHull⟩

end CompleteSpace
end BarycenterTheorem
end ConicalBicombing

/-- **Corollary (Es-Sahib–Heinich / Sturm / Navas / Basso).** Every complete Busemann space admits
a `1`-Lipschitz barycenter on `OptimalTransport.FiniteProbMeasure X`. -/
theorem IsBusemannSpace.exists_isLipschitzBarycenter (X : Type*)
    [MetricSpace X] [CompleteSpace X] [IsBusemannSpace X] :
    OptimalTransport.HasLipschitzBarycenter X 1 := by
  obtain ⟨β, hβ, -⟩ := (ConicalBicombing.ofBusemannSpace X).exists_isLipschitzBarycenter
  exact ⟨β, hβ⟩

end Metric

/-- **Corollary (Navas / Sturm).** Every Hadamard (complete $\mathrm{CAT}(0)$) metric space admits
a `1`-Lipschitz barycenter on `OptimalTransport.FiniteProbMeasure X`. -/
theorem TauCeti.IsCATZeroSpace.exists_isLipschitzBarycenter (X : Type*)
    [MetricSpace X] [CompleteSpace X] [TauCeti.IsCATZeroSpace X] :
    OptimalTransport.HasLipschitzBarycenter X 1 := by
  obtain ⟨β, hβ, -⟩ := (Metric.ConicalBicombing.ofCATZeroSpace X).exists_isLipschitzBarycenter
  exact ⟨β, hβ⟩

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

namespace Metric
section Witnesses

/-- Positive witness: `[0, 1]` is `(Metric.ConicalBicombing.ofNormedSpace ℝ)`-convex. -/
theorem isConvex_Icc_zero_one_ofNormedSpace :
    (Metric.ConicalBicombing.ofNormedSpace ℝ).IsConvex (Set.Icc (0 : ℝ) 1) :=
  Metric.ConicalBicombing.convex_iff_isConvex_ofNormedSpace.1 (convex_Icc (0 : ℝ) 1)

/-- Negative sharpness witness: the two-point set `{0, 2} ⊆ ℝ` fails to be
`(Metric.ConicalBicombing.ofNormedSpace ℝ)`-convex. -/
theorem not_isConvex_pair_zero_two_ofNormedSpace :
    ¬ (Metric.ConicalBicombing.ofNormedSpace ℝ).IsConvex ({0, 2} : Set ℝ) := by
  intro h
  have h1 := h (by simp : (0 : ℝ) ∈ ({0, 2} : Set ℝ)) (by simp : (2 : ℝ) ∈ ({0, 2} : Set ℝ))
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
  norm_num at h1

/-- Non-vacuity witness on `[Nontrivial ℝ]`: `ℝ` satisfies Basso's $1$-Lipschitz barycenter theorem
via `Metric.ConicalBicombing.ofNormedSpace ℝ`. -/
theorem exists_isLipschitzBarycenter_real :
    ∃ β : OptimalTransport.FiniteProbMeasure ℝ → ℝ,
      OptimalTransport.IsLipschitzBarycenter ℝ 1 β ∧
        ∀ μ : OptimalTransport.FiniteProbMeasure ℝ,
          β μ ∈ (Metric.ConicalBicombing.ofNormedSpace ℝ).closedConvexHull
            (μ.support : Set ℝ) :=
  (Metric.ConicalBicombing.ofNormedSpace ℝ).exists_isLipschitzBarycenter

end Witnesses
end Metric
