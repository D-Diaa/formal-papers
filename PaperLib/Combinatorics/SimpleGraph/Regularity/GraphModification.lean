module

public import PaperLib.Combinatorics.SimpleGraph.Regularity.CutNormSampling
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edge-Resampling Regularity and Graph Modification

General Alon–Fischer–Krivelevich–Szegedy / Fischer–Newman edge-resampling lemma for modifying a
graph along a vertex partition to match a target symmetric density matrix while preserving
regularity on regular pairs and controlling edit distance under standard Lean axioms.

## Main definitions

- `PaperLib.SimpleGraph.bernoulliEdgeWeight`: product Bernoulli weight on edge assignments.
- `PaperLib.SimpleGraph.graphFromEdgeBool`: simple graph reconstructed from edge indicators.
- `PaperLib.SimpleGraph.densityResampleProb`: edge-resampling probability toward target matrix `d`.

## Main results

- `PaperLib.SimpleGraph.sum_bernoulliEdgeWeight_mul_sum_sub_sq_le`: independent Bernoulli
  variance bound for bounded edge observables.
- `PaperLib.SimpleGraph.densityResampleProb_sub_target`: off-diagonal contraction identity.
- `PaperLib.SimpleGraph.exists_modified_graph_isUniform_of_densityMatrix`,
  `PaperLib.SimpleGraph.exists_modified_graph_almostUniform_of_densityMatrix`: edge-resampling
  graph modification regularity lemmas.

## References

- N. Alon, E. Fischer, M. Krivelevich, and M. Szegedy, *Efficient testing of large graphs*,
  Combinatorica 20 (2000), no. 4, 451–476.
- E. Fischer and I. Newman, *Testing versus estimation of graph properties*, SIAM J. Comput. 37
  (2007), no. 2, 482–501.
-/

public section
open Finset
open scoped symmDiff
namespace PaperLib.SimpleGraph

/-! ### Section 1: Independent Bernoulli Edge-Weight Calculus -/

/-- Product Bernoulli measure on `(⊤ : SimpleGraph V).edgeFinset → Bool` with probabilities `q`. -/
noncomputable def bernoulliEdgeWeight {V : Type*} [Fintype V] [DecidableEq V]
    (q : Sym2 V → ℝ) (x : (⊤ : SimpleGraph V).edgeFinset → Bool) : ℝ :=
  ∏ e : (⊤ : SimpleGraph V).edgeFinset, if x e then q e.1 else 1 - q e.1

private lemma bernoulliEdgeWeight_def {V : Type*} [Fintype V] [DecidableEq V]
    (q : Sym2 V → ℝ) (x : (⊤ : SimpleGraph V).edgeFinset → Bool) :
    bernoulliEdgeWeight q x =
      ∏ e : (⊤ : SimpleGraph V).edgeFinset, if x e then q e.1 else 1 - q e.1 := (rfl)

/-- Each Bernoulli edge weight is nonnegative when edge probabilities lie in `[0, 1]`. -/
theorem bernoulliEdgeWeight_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {q : Sym2 V → ℝ} (hq : ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset, 0 ≤ q e ∧ q e ≤ 1)
    (x : (⊤ : SimpleGraph V).edgeFinset → Bool) : 0 ≤ bernoulliEdgeWeight q x :=
  prod_nonneg fun e _ ↦ by have he := hq e.1 e.2; cases x e <;> simp <;> linarith

/-- The Bernoulli edge weights sum to `1` over all edge-indicator assignments. -/
@[simp] theorem sum_bernoulliEdgeWeight_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (q : Sym2 V → ℝ) :
    ∑ x : (⊤ : SimpleGraph V).edgeFinset → Bool, bernoulliEdgeWeight q x = 1 := by
  simp_rw [bernoulliEdgeWeight_def, ← Fintype.prod_sum fun (e : (⊤ : SimpleGraph V).edgeFinset)
    (b : Bool) ↦ if b then q e.1 else 1 - q e.1]
  exact prod_eq_one fun _ _ ↦ by simp

/-- Expectation of a product of edge factors over `bernoulliEdgeWeight q`. -/
theorem sum_bernoulliEdgeWeight_mul_prod_finset {V : Type*} [Fintype V] [DecidableEq V]
    (q : Sym2 V → ℝ) (S : Finset ((⊤ : SimpleGraph V).edgeFinset))
    (f : (⊤ : SimpleGraph V).edgeFinset → Bool → ℝ) :
    ∑ x : (⊤ : SimpleGraph V).edgeFinset → Bool, bernoulliEdgeWeight q x * ∏ e ∈ S, f e (x e) =
      ∏ e ∈ S, (q e.1 * f e true + (1 - q e.1) * f e false) := by
  let g : (⊤ : SimpleGraph V).edgeFinset → Bool → ℝ := fun e b ↦ if e ∈ S then f e b else 1
  have h1 : ∀ x, bernoulliEdgeWeight q x * ∏ e ∈ S, f e (x e) =
      ∏ e, (if x e then q e.1 else 1 - q e.1) * g e (x e) := fun x ↦ by
    rw [show ∏ e ∈ S, f e (x e) = ∏ e, g e (x e) from (prod_congr rfl fun _ h ↦ by
      simp [g, h]).trans (prod_subset (subset_univ S) fun _ _ h ↦ by simp [g, h]),
      bernoulliEdgeWeight_def, prod_mul_distrib]
  simp_rw [h1, ← Fintype.prod_sum fun (e : (⊤ : SimpleGraph V).edgeFinset) (b : Bool) ↦
    (if b then q e.1 else 1 - q e.1) * g e b]
  exact (prod_subset (subset_univ S) fun _ _ h ↦ by simp [g, h]).symm.trans
    (prod_congr rfl fun _ h ↦ by simp [g, h])

/-- Variance bound for a sum of independent bounded edge observables under `bernoulliEdgeWeight`. -/
theorem sum_bernoulliEdgeWeight_mul_sum_sub_sq_le {V : Type*} [Fintype V] [DecidableEq V]
    {q : Sym2 V → ℝ} (hq : ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset, 0 ≤ q e ∧ q e ≤ 1)
    (S : Finset ((⊤ : SimpleGraph V).edgeFinset))
    (f : (⊤ : SimpleGraph V).edgeFinset → Bool → ℝ) (hf : ∀ e ∈ S, ∀ b, |f e b| ≤ 1) :
    ∑ x : (⊤ : SimpleGraph V).edgeFinset → Bool, bernoulliEdgeWeight q x *
        (∑ e ∈ S, f e (x e) - ∑ e ∈ S, (q e.1 * f e true + (1 - q e.1) * f e false)) ^ 2 ≤
      (#S : ℝ) := by
  let μ : (⊤ : SimpleGraph V).edgeFinset → ℝ := fun e ↦ q e.1 * f e true + (1 - q e.1) * f e false
  let g : (⊤ : SimpleGraph V).edgeFinset → Bool → ℝ := fun e b ↦ f e b - μ e
  have hmean : ∀ e, q e.1 * g e true + (1 - q e.1) * g e false = 0 := fun e ↦ by dsimp [g, μ]; ring
  have hdiag : ∀ e ∈ S, ∑ x, bernoulliEdgeWeight q x * g e (x e) ^ 2 ≤ 1 := fun e he ↦ by
    have h1 := sum_bernoulliEdgeWeight_mul_prod_finset q {e} fun e' b ↦ g e' b ^ 2
    simp_rw [prod_singleton] at h1
    rw [h1, show q e.1 * g e true ^ 2 + (1 - q e.1) * g e false ^ 2 =
      q e.1 * (1 - q e.1) * (f e true - f e false) ^ 2 from by dsimp [g, μ]; ring]
    have ⟨hq0, hq1⟩ := hq e.1 e.2; have ⟨_, _⟩ := abs_le.1 (hf e he true)
    have ⟨_, _⟩ := abs_le.1 (hf e he false)
    have hqp : q e.1 * (1 - q e.1) ≤ 1 / 4 := by nlinarith [sq_nonneg (q e.1 - 1 / 2)]
    have hp2 : (f e true - f e false - 2) * (f e true - f e false + 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg hq0 (sub_nonneg.2 hq1)]
  have hoff : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ →
      ∑ x, bernoulliEdgeWeight q x * (g e₁ (x e₁) * g e₂ (x e₂)) = 0 := fun e₁ _ e₂ _ hne ↦ by
    have h1 := sum_bernoulliEdgeWeight_mul_prod_finset q {e₁, e₂} g
    simp_rw [prod_pair hne] at h1; rw [h1, hmean e₁, zero_mul]
  calc ∑ x, bernoulliEdgeWeight q x * (∑ e ∈ S, f e (x e) - ∑ e ∈ S, μ e) ^ 2
      = ∑ x, bernoulliEdgeWeight q x * ∑ e₁ ∈ S, ∑ e₂ ∈ S, g e₁ (x e₁) * g e₂ (x e₂) :=
        sum_congr rfl fun x _ ↦ by rw [show ∑ e ∈ S, f e (x e) - ∑ e ∈ S, μ e =
          ∑ e ∈ S, g e (x e) from by simp only [g, μ, sum_sub_distrib], sq, sum_mul_sum]
    _ = ∑ e₁ ∈ S, ∑ e₂ ∈ S, ∑ x, bernoulliEdgeWeight q x * (g e₁ (x e₁) * g e₂ (x e₂)) := by
        simp_rw [mul_sum]; rw [sum_comm, sum_congr rfl fun _ _ ↦ sum_comm]
    _ = ∑ e ∈ S, ∑ x, bernoulliEdgeWeight q x * g e (x e) ^ 2 := sum_congr rfl fun e₁ h ↦ by
        rw [sum_eq_single e₁ (fun _ he₂ hn ↦ hoff e₁ h _ he₂ hn.symm) (fun hn ↦ absurd h hn)]
        simp_rw [sq]
    _ ≤ ∑ _e ∈ S, (1 : ℝ) := sum_le_sum hdiag
    _ = (#S : ℝ) := by simp

/-! ### Section 2: Graph Reconstruction from Edge Booleans -/

/-- Simple graph on `V` determined by a Boolean assignment `x` on the edges of `⊤`. -/
def graphFromEdgeBool {V : Type*} [Fintype V] [DecidableEq V]
    (x : (⊤ : SimpleGraph V).edgeFinset → Bool) : SimpleGraph V where
  Adj u v := ∃ h : u ≠ v, x ⟨s(u, v), (⊤ : SimpleGraph V).mem_edgeFinset.mpr h⟩ = true
  symm := ⟨fun _ _ ⟨h, hx⟩ ↦ ⟨h.symm, by convert hx using 2; exact Subtype.ext Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Adjacency characterization for `PaperLib.SimpleGraph.graphFromEdgeBool`. -/
theorem graphFromEdgeBool_adj_iff {V : Type*} [Fintype V] [DecidableEq V]
    (x : (⊤ : SimpleGraph V).edgeFinset → Bool) (u v : V) : (graphFromEdgeBool x).Adj u v ↔
    ∃ h : u ≠ v, x ⟨s(u, v), (⊤ : SimpleGraph V).mem_edgeFinset.mpr h⟩ = true := Iff.rfl

/-- Decidable adjacency instance for `PaperLib.SimpleGraph.graphFromEdgeBool`. -/
instance instDecidableRelAdjGraphFromEdgeBool {V : Type*} [Fintype V] [DecidableEq V]
    (x : (⊤ : SimpleGraph V).edgeFinset → Bool) : DecidableRel (graphFromEdgeBool x).Adj :=
  fun u v ↦ decidable_of_iff ((if h : u ≠ v then
    x ⟨s(u, v), (⊤ : SimpleGraph V).mem_edgeFinset.mpr h⟩ else false) = true)
    (by rw [graphFromEdgeBool_adj_iff]; by_cases h : u ≠ v <;> simp [h])

/-- The empty graph is reconstructed from the all-`false` edge assignment. -/
@[simp] theorem graphFromEdgeBool_bot {V : Type*} [Fintype V] [DecidableEq V] :
    graphFromEdgeBool (fun _ : (⊤ : SimpleGraph V).edgeFinset ↦ false) = ⊥ := by
  ext u v; simp [graphFromEdgeBool_adj_iff]

/-- The complete graph is reconstructed from the all-`true` edge assignment. -/
@[simp] theorem graphFromEdgeBool_top {V : Type*} [Fintype V] [DecidableEq V] :
    graphFromEdgeBool (fun _ : (⊤ : SimpleGraph V).edgeFinset ↦ true) = ⊤ := by
  ext u v; simp [graphFromEdgeBool_adj_iff]

/-! ### Section 3: Edge-Resampling Probabilities -/

section
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
variable (P : Finpartition (univ : Finset V)) (d : Finset V → Finset V → ℝ)
private noncomputable def densityResampleProbAux (u v : V) : ℝ :=
  let A := P.part u; let B := P.part v; let t := (d A B + d B A) / 2
  let p := (G.edgeDensity A B : ℝ)
  if A = B then (if G.Adj u v then 1 else 0) else if G.Adj u v then (if p ≤ t then 1 else t / p)
  else (if t ≤ p then 0 else (t - p) / (1 - p))

private lemma densityResampleProbAux_symm (u v : V) :
    densityResampleProbAux G P d u v = densityResampleProbAux G P d v u := by
  dsimp only [densityResampleProbAux]; simp_rw [eq_comm (a := P.part u) (b := P.part v),
    add_comm (d (P.part u) (P.part v)), G.edgeDensity_comm (P.part u) (P.part v), G.adj_comm u v]
end

/-- Edge-resampling probability modifying `G` toward target density matrix `d`. -/
noncomputable def densityResampleProb {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (P : Finpartition (univ : Finset V)) (d : Finset V → Finset V → ℝ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨densityResampleProbAux G P d, densityResampleProbAux_symm G P d⟩ e

/-- Evaluation of `PaperLib.SimpleGraph.densityResampleProb` on `s(u, v)`. -/
theorem densityResampleProb_mk {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (P : Finpartition (univ : Finset V)) (d : Finset V → Finset V → ℝ) (u v : V) :
    densityResampleProb G P d s(u, v) =
      if P.part u = P.part v then (if G.Adj u v then 1 else 0)
      else if G.Adj u v then (if (G.edgeDensity (P.part u) (P.part v) : ℝ) ≤
          (d (P.part u) (P.part v) + d (P.part v) (P.part u)) / 2 then 1 else
          ((d (P.part u) (P.part v) + d (P.part v) (P.part u)) / 2) /
            (G.edgeDensity (P.part u) (P.part v) : ℝ))
      else (if (d (P.part u) (P.part v) + d (P.part v) (P.part u)) / 2 ≤
          (G.edgeDensity (P.part u) (P.part v) : ℝ) then 0 else
          ((d (P.part u) (P.part v) + d (P.part v) (P.part u)) / 2 -
            (G.edgeDensity (P.part u) (P.part v) : ℝ)) /
            (1 - (G.edgeDensity (P.part u) (P.part v) : ℝ))) := (rfl)

/-- The edge-resampling probability vanishes on diagonal pairs `s(u, u)`. -/
@[simp] theorem densityResampleProb_diag {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (P : Finpartition (univ : Finset V)) (d : Finset V → Finset V → ℝ) (u : V) :
    densityResampleProb G P d s(u, u) = 0 := by
  simp [densityResampleProb_mk]

private lemma unit_ite_mem_Icc {p t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (0 ≤ (if p ≤ t then 1 else t / p) ∧ (if p ≤ t then 1 else t / p) ≤ 1) ∧
    (0 ≤ (if t ≤ p then 0 else (t - p) / (1 - p)) ∧
      (if t ≤ p then 0 else (t - p) / (1 - p)) ≤ 1) := by
  refine ⟨?_, ?_⟩ <;> [by_cases h : p ≤ t; by_cases h : t ≤ p] <;> simp only [h, ↓reduceIte]
  · exact ⟨zero_le_one, le_rfl⟩
  · have hp : 0 < p := lt_of_le_of_lt ht0 (not_le.1 h)
    exact ⟨div_nonneg ht0 hp.le, (div_le_one hp).2 (not_le.1 h).le⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · have h1p : 0 < 1 - p := by linarith [not_le.1 h]
    exact ⟨div_nonneg (by linarith [not_le.1 h]) h1p.le,
      (div_le_one h1p).2 (by linarith [not_le.1 h])⟩

/-- The resampling probabilities lie in `[0, 1]` when `d` takes values in `[0, 1]` on parts. -/
theorem densityResampleProb_mem_Icc {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (P : Finpartition (univ : Finset V)) {d : Finset V → Finset V → ℝ}
    (hd01 : ∀ A ∈ P.parts, ∀ B ∈ P.parts, 0 ≤ d A B ∧ d A B ≤ 1) (e : Sym2 V) :
    0 ≤ densityResampleProb G P d e ∧ densityResampleProb G P d e ≤ 1 := by
  induction e using Sym2.ind with | _ u v =>
  rw [densityResampleProb_mk]
  have h1 := hd01 _ (P.part_mem.2 (mem_univ u)) _ (P.part_mem.2 (mem_univ v))
  have h2 := hd01 _ (P.part_mem.2 (mem_univ v)) _ (P.part_mem.2 (mem_univ u))
  have hm := unit_ite_mem_Icc (p := (G.edgeDensity (P.part u) (P.part v) : ℝ))
    (t := (d (P.part u) (P.part v) + d (P.part v) (P.part u)) / 2) (by linarith) (by linarith)
  by_cases hpart : P.part u = P.part v <;> simp only [hpart, ↓reduceIte]
  · split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  · by_cases hadj : G.Adj u v <;> simp only [hadj, ↓reduceIte] <;> [exact hm.1; exact hm.2]

private lemma part_eq_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (univ : Finset V)) {A : Finset V} (hA : A ∈ P.parts) {u : V} (hu : u ∈ A) :
    P.part u = A := P.eq_of_mem_parts (P.part_mem.2 (mem_univ u)) hA (P.mem_part (mem_univ u)) hu

/-- Off-diagonal centered resampling probability is an `α ∈ [0, 1]` contraction. -/
theorem densityResampleProb_sub_target {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (P : Finpartition (univ : Finset V)) {d : Finset V → Finset V → ℝ}
    (hd01 : ∀ A ∈ P.parts, ∀ B ∈ P.parts, 0 ≤ d A B ∧ d A B ≤ 1)
    (hdsymm : ∀ A ∈ P.parts, ∀ B ∈ P.parts, d A B = d B A)
    {A B : Finset V} (hA : A ∈ P.parts) (hB : B ∈ P.parts) (hAB : A ≠ B) :
    ∃ α : ℝ, (0 ≤ α ∧ α ≤ 1) ∧ ∀ u ∈ A, ∀ v ∈ B,
      densityResampleProb G P d s(u, v) - d A B =
        α * ((if G.Adj u v then (1 : ℝ) else 0) - (G.edgeDensity A B : ℝ)) := by
  have hp1 : (G.edgeDensity A B : ℝ) ≤ 1 := mod_cast G.edgeDensity_le_one A B
  set t := d A B; set p := (G.edgeDensity A B : ℝ); have ht01 := hd01 A hA B hB
  have hsym : (d A B + d B A) / 2 = t := by rw [← hdsymm A hA B hB]; ring
  have hprep : ∀ u ∈ A, ∀ v ∈ B, densityResampleProb G P d s(u, v) = if G.Adj u v then
      (if p ≤ t then 1 else t / p) else (if t ≤ p then 0 else (t - p) / (1 - p)) := fun u hu v hv ↦
    by rw [densityResampleProb_mk, part_eq_of_mem P hA hu, part_eq_of_mem P hB hv,
      ite_eq_right_iff.mpr fun h ↦ absurd h hAB, hsym]
  by_cases hpt : p ≤ t
  · by_cases hp_eq : p = 1
    · have ht1 : t = 1 := le_antisymm ht01.2 (hp_eq ▸ hpt)
      refine ⟨1, ⟨zero_le_one, le_rfl⟩, fun u hu v hv ↦ ?_⟩
      rw [hprep u hu v hv]; by_cases hadj : G.Adj u v <;> simp [hadj, hp_eq, ht1]
    · have h1p : 0 < 1 - p := sub_pos.2 (lt_of_le_of_ne hp1 hp_eq)
      refine ⟨(1 - t) / (1 - p), ⟨div_nonneg (sub_nonneg.2 ht01.2) h1p.le,
        (div_le_one h1p).2 (sub_le_sub_left hpt 1)⟩, fun u hu v hv ↦ ?_⟩
      rw [hprep u hu v hv]; by_cases hadj : G.Adj u v
      · simp [hadj, hpt]; field_simp
      · by_cases htp : t ≤ p
        · simp [hadj, le_antisymm htp hpt]; field_simp
        · simp [hadj, htp]; field_simp; ring
  · have hlt : t < p := not_le.1 hpt; have hppos : 0 < p := lt_of_le_of_lt ht01.1 hlt
    refine ⟨t / p, ⟨div_nonneg ht01.1 hppos.le, (div_le_one hppos).2 hlt.le⟩, fun u hu v hv ↦ ?_⟩
    rw [hprep u hu v hv]; by_cases hadj : G.Adj u v <;> simp [hadj, hpt, hlt.le] <;> field_simp

/-! ### Section 4: Expectation and Second-Moment Bounds Under Resampling -/

private lemma card_interedges_eq_sum_ite_block {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    (#(G.interedges A B) : ℝ) = ∑ u ∈ A, ∑ v ∈ B, (if G.Adj u v then (1 : ℝ) else 0) := by
  rw [G.interedges_def, card_filter, sum_product]; push_cast
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by split_ifs <;> norm_num

section
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_symmDiff_graphFromEdgeBool (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : (⊤ : SimpleGraph V).edgeFinset → Bool) :
    (#(G.edgeFinset ∆ (graphFromEdgeBool x).edgeFinset) : ℝ) = ∑ e : (⊤ : SimpleGraph V).edgeFinset,
        if e.1 ∈ G.edgeFinset then (if x e then (0 : ℝ) else 1) else (if x e then 1 else 0) := by
  let s := G.edgeFinset ∆ (graphFromEdgeBool x).edgeFinset
  have hsub : s ⊆ (⊤ : SimpleGraph V).edgeFinset := fun _ he ↦ (mem_symmDiff.1 he).elim
    (fun h ↦ _root_.SimpleGraph.edgeFinset_mono le_top h.1)
    (fun h ↦ _root_.SimpleGraph.edgeFinset_mono le_top h.1)
  have hcard : (#s : ℝ) = ∑ e : (⊤ : SimpleGraph V).edgeFinset, if e.1 ∈ s then (1 : ℝ) else 0 := by
    change (#s : ℝ) = ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset.attach, if e.1 ∈ s then (1 : ℝ) else 0
    rw [sum_attach _ (fun e ↦ if e ∈ s then (1 : ℝ) else 0), ← sum_filter, filter_mem_eq_inter,
      inter_eq_right.2 hsub, sum_const, nsmul_eq_mul, mul_one]
  rw [hcard]; refine sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
  have hx : e ∈ (graphFromEdgeBool x).edgeFinset ↔ x ⟨e, he⟩ = true := by
    induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, graphFromEdgeBool_adj_iff]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨(⊤ : SimpleGraph V).mem_edgeFinset.1 he, hx⟩⟩
  have hm : e ∈ s ↔ (e ∈ G.edgeFinset ↔ x ⟨e, he⟩ ≠ true) := by rw [mem_symmDiff, hx]; tauto
  by_cases h1 : e ∈ G.edgeFinset <;> by_cases h2 : x ⟨e, he⟩ = true <;> simp [hm, h1, h2]

private lemma two_mul_sum_edgeFinset_top (g : Sym2 V → ℝ) :
    2 * ∑ e : (⊤ : SimpleGraph V).edgeFinset, g e.1 =
      ∑ u : V, ∑ v : V, if u ≠ v then g s(u, v) else 0 := by
  have hrep : ∀ p ∈ (univ : Finset V).offDiag, g s(p.1, p.2) = ∑ e : (⊤ : SimpleGraph V).edgeFinset,
      if s(p.1, p.2) = e.1 then g e.1 else 0 := fun p hp ↦ by
    let e0 : (⊤ : SimpleGraph V).edgeFinset :=
      ⟨s(p.1, p.2), (⊤ : SimpleGraph V).mem_edgeFinset.2 (mem_offDiag.1 hp).2.2⟩
    rw [sum_eq_single e0 (fun _ _ hne ↦ ite_eq_right_iff.mpr fun heq ↦
      absurd (Subtype.ext heq.symm) hne) (fun hn ↦ absurd (mem_univ e0) hn)]; simp [e0]
  rw [show ∑ u : V, ∑ v : V, (if u ≠ v then g s(u, v) else 0) =
    ∑ p ∈ (univ : Finset V).offDiag, g s(p.1, p.2) by
    rw [show (univ : Finset V).offDiag = (univ ×ˢ univ).filter fun p : V × V ↦ p.1 ≠ p.2 by
      ext ⟨u, v⟩; simp [mem_offDiag], sum_filter, sum_product], sum_congr rfl hrep, sum_comm,
        mul_sum]
  refine sum_congr rfl fun ⟨e', he'⟩ _ ↦ ?_; rw [← sum_filter, sum_const, nsmul_eq_mul]; congr 1
  induction e' using Sym2.ind with | _ a b =>
  have hab : a ≠ b := (⊤ : SimpleGraph V).mem_edgeFinset.1 he'
  rw [show (univ : Finset V).offDiag.filter (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} by
    ext ⟨u, v⟩; simp only [mem_filter, mem_offDiag, mem_univ, true_and, Sym2.eq_iff,
      mem_insert, mem_singleton, Prod.mk.injEq]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto, h⟩⟩,
    card_pair (fun h ↦ hab (Prod.ext_iff.1 h).1)]; norm_num

private lemma sum_sum_finpartition (P : Finpartition (univ : Finset V)) (f : V → V → ℝ) :
    ∑ u : V, ∑ v : V, f u v = ∑ A ∈ P.parts, ∑ B ∈ P.parts, ∑ u ∈ A, ∑ v ∈ B, f u v := by
  have hrow : ∀ g : V → ℝ, ∑ u : V, g u = ∑ A ∈ P.parts, ∑ u ∈ A, g u := fun g ↦ by
    have hbi : ∑ A ∈ P.parts, ∑ u ∈ A, g u = ∑ u ∈ P.parts.biUnion id, g u :=
      (sum_biUnion fun _ h1 _ h2 hne ↦ P.disjoint h1 h2 hne).symm
    change ∑ u ∈ univ, g u = _; rw [hbi, P.biUnion_parts]
  exact (hrow _).trans (sum_congr rfl fun _ _ ↦ (sum_congr rfl fun _ _ ↦ hrow _).trans sum_comm)

private noncomputable def edgePairMap (A B : Finset V) (hdisj : Disjoint A B) :
    A × B → (⊤ : SimpleGraph V).edgeFinset := fun p ↦ ⟨s(p.1.1, p.2.1),
  (⊤ : SimpleGraph V).mem_edgeFinset.2 fun h ↦
    Finset.disjoint_left.1 hdisj p.1.2 (by dsimp at h; rw [h]; exact p.2.2)⟩

private lemma edgePairMap_injective (A B : Finset V) (hdisj : Disjoint A B) :
    Function.Injective (edgePairMap A B hdisj) := by
  rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ h
  have h1 := congrArg Subtype.val h; simp only [edgePairMap, Sym2.eq_iff] at h1
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; · rfl
  · exact absurd hb₂ (Finset.disjoint_left.1 hdisj ha₁)

private lemma graphFromEdgeBool_adj_edgePairMap {A B : Finset V} (hdisj : Disjoint A B)
    (x : (⊤ : SimpleGraph V).edgeFinset → Bool) (a : A) (b : B) :
    (graphFromEdgeBool x).Adj a.1 b.1 ↔ x (edgePairMap A B hdisj (a, b)) = true :=
  (graphFromEdgeBool_adj_iff x a.1 b.1).trans
    ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨fun h ↦ Finset.disjoint_left.1 hdisj a.2 (h ▸ b.2), hx⟩⟩

private lemma sum_sum_densityResampleProb_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset V)) {d : Finset V → Finset V → ℝ}
    (hd01 : ∀ A ∈ P.parts, ∀ B ∈ P.parts, 0 ≤ d A B ∧ d A B ≤ 1)
    (hdsymm : ∀ A ∈ P.parts, ∀ B ∈ P.parts, d A B = d B A)
    {A B : Finset V} (hA : A ∈ P.parts) (hB : B ∈ P.parts) (hAB : A ≠ B) :
    ∑ u ∈ A, ∑ v ∈ B, densityResampleProb G P d s(u, v) = d A B * (#A : ℝ) * (#B : ℝ) := by
  obtain ⟨α, _, hα⟩ := densityResampleProb_sub_target G P hd01 hdsymm hA hB hAB
  have hsub : ∑ u ∈ A, ∑ v ∈ B, (densityResampleProb G P d s(u, v) - d A B) = 0 := by
    rw [sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦ hα u hu v hv]
    simp_rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
    rw [← card_interedges_eq_sum_ite_block, ← G.card_mul_card_mul_edgeDensity_real A B]; ring
  simp_rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hsub; linarith

private lemma sum_sum_editWeight_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset V)) {d : Finset V → Finset V → ℝ}
    (hd01 : ∀ A ∈ P.parts, ∀ B ∈ P.parts, 0 ≤ d A B ∧ d A B ≤ 1)
    (hdsymm : ∀ A ∈ P.parts, ∀ B ∈ P.parts, d A B = d B A)
    {A B : Finset V} (hA : A ∈ P.parts) (hB : B ∈ P.parts) (hAB : A ≠ B) :
    ∑ u ∈ A, ∑ v ∈ B, (if s(u, v) ∈ G.edgeFinset then 1 - densityResampleProb G P d s(u, v)
        else densityResampleProb G P d s(u, v)) =
      |d A B - (G.edgeDensity A B : ℝ)| * (#A : ℝ) * (#B : ℝ) := by
  set t := d A B; set p := (G.edgeDensity A B : ℝ)
  have hsym : (d A B + d B A) / 2 = t := by rw [← hdsymm A hA B hB]; ring
  have hed : ∑ u ∈ A, ∑ v ∈ B, (if G.Adj u v then (1 : ℝ) else 0) = p * (#A : ℝ) * (#B : ℝ) := by
    rw [← card_interedges_eq_sum_ite_block, ← G.card_mul_card_mul_edgeDensity_real A B]; ring
  have hqsum := sum_sum_densityResampleProb_eq G P hd01 hdsymm hA hB hAB
  have hm_iff : ∀ u v, s(u, v) ∈ G.edgeFinset ↔ G.Adj u v :=
    fun _ _ ↦ SimpleGraph.mem_edgeFinset.trans G.mem_edgeSet
  have hbase : ∀ u ∈ A, ∀ v ∈ B, densityResampleProb G P d s(u, v) = if G.Adj u v then
      (if p ≤ t then 1 else t / p) else (if t ≤ p then 0 else (t - p) / (1 - p)) := fun u hu v hv ↦
    by rw [densityResampleProb_mk, part_eq_of_mem P hA hu, part_eq_of_mem P hB hv,
      ite_eq_right_iff.mpr fun h ↦ absurd h hAB, hsym]
  by_cases hpt : p ≤ t
  · have hterm : ∀ u ∈ A, ∀ v ∈ B, (if s(u, v) ∈ G.edgeFinset then 1 - densityResampleProb G P d
        s(u, v) else densityResampleProb G P d s(u, v)) = densityResampleProb G P d s(u, v) -
        (if G.Adj u v then 1 else 0) := fun u hu v hv ↦ by
      by_cases hadj : G.Adj u v
      · rw [hbase u hu v hv]; simp [(hm_iff u v).2 hadj, hadj, hpt]
      · simp [mt (hm_iff u v).1 hadj, hadj]
    rw [sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦ hterm u hu v hv]
    simp_rw [sum_sub_distrib]; rw [hqsum, hed, abs_of_nonneg (sub_nonneg.2 hpt)]; ring
  · have hlt : t < p := not_le.1 hpt
    have hterm : ∀ u ∈ A, ∀ v ∈ B, (if s(u, v) ∈ G.edgeFinset then 1 - densityResampleProb G P d
        s(u, v) else densityResampleProb G P d s(u, v)) = (if G.Adj u v then 1 else 0) -
        densityResampleProb G P d s(u, v) := fun u hu v hv ↦ by
      by_cases hadj : G.Adj u v
      · simp [(hm_iff u v).2 hadj, hadj]
      · rw [hbase u hu v hv]; simp [mt (hm_iff u v).1 hadj, hadj, hlt.le]
    rw [sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦ hterm u hu v hv]
    simp_rw [sum_sub_distrib]; rw [hed, hqsum, abs_of_nonpos (sub_nonpos.2 hlt.le)]; ring
end

/-- Expected edit distance between `G` and the resampled random graph. -/
theorem sum_bernoulliEdgeWeight_mul_card_symmDiff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finpartition (univ : Finset V))
    {d : Finset V → Finset V → ℝ} (hd01 : ∀ A ∈ P.parts, ∀ B ∈ P.parts, 0 ≤ d A B ∧ d A B ≤ 1)
    (hdsymm : ∀ A ∈ P.parts, ∀ B ∈ P.parts, d A B = d B A) :
    ∑ x : (⊤ : SimpleGraph V).edgeFinset → Bool, bernoulliEdgeWeight (densityResampleProb G P d) x *
          (#(G.edgeFinset ∆ (graphFromEdgeBool x).edgeFinset) : ℝ) =
      (1 / 2 : ℝ) * ∑ A ∈ P.parts, ∑ B ∈ P.parts with A ≠ B,
        |d A B - (G.edgeDensity A B : ℝ)| * (#A : ℝ) * (#B : ℝ) := by
  let q := densityResampleProb G P d; let w : Sym2 V → ℝ :=
    fun e ↦ if e ∈ G.edgeFinset then 1 - q e else q e
  have h1 : ∑ x,
    bernoulliEdgeWeight q x * (#(G.edgeFinset ∆ (graphFromEdgeBool x).edgeFinset) : ℝ) =
      ∑ e : (⊤ : SimpleGraph V).edgeFinset, w e.1 := by
    simp_rw [card_symmDiff_graphFromEdgeBool,
      mul_sum]; rw [sum_comm]; refine sum_congr rfl fun e _ ↦ ?_
    have hs := sum_bernoulliEdgeWeight_mul_prod_finset q {e}
      (fun e' b ↦ if e'.1 ∈ G.edgeFinset then (if b then (0 : ℝ) else 1) else (if b then 1 else 0))
    simp only [prod_singleton] at hs; rw [hs]; dsimp only [w]
    by_cases hg : e.1 ∈ G.edgeFinset <;>
      simp only [hg, ↓reduceIte, mul_zero, zero_add, add_zero, Bool.false_eq_true, mul_one]
  have h2 : 2 * ∑ e : (⊤ : SimpleGraph V).edgeFinset, w e.1 = ∑ A ∈ P.parts, ∑ B ∈ P.parts with
      A ≠ B, |d A B - (G.edgeDensity A B : ℝ)| * (#A : ℝ) * (#B : ℝ) := by
    rw [two_mul_sum_edgeFinset_top w, sum_sum_finpartition P]; refine sum_congr rfl fun A hA ↦ ?_
    rw [← sum_filter_add_sum_filter_not P.parts (fun B ↦ A ≠ B)]
    have hdiag : ∑ B ∈ P.parts.filter (fun B ↦ ¬(A ≠ B)),
        ∑ u ∈ A, ∑ v ∈ B, (if u ≠ v then w s(u, v) else 0) = 0 := sum_eq_zero fun B hB ↦ by
      obtain rfl : A = B := not_not.1 (mem_filter.1 hB).2
      refine sum_eq_zero fun u hu ↦ sum_eq_zero fun v hv ↦ ?_
      by_cases huv : u ≠ v
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd huv h]; dsimp only [w, q]
        rw [densityResampleProb_mk, part_eq_of_mem P hA hu, part_eq_of_mem P hA hv,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hm : s(u, v) ∈ G.edgeFinset ↔ G.Adj u v :=
          SimpleGraph.mem_edgeFinset.trans G.mem_edgeSet
        by_cases hadj : G.Adj u v <;> simp [hm, hadj]
      · simp [huv]
    rw [hdiag, add_zero]; refine sum_congr rfl fun B hB ↦ ?_; obtain ⟨hBm, hAB⟩ := mem_filter.1 hB
    rw [sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦ ite_eq_left_iff.mpr fun h ↦
      absurd hv (by rw [← not_not.1 h]; exact Finset.disjoint_left.1 (P.disjoint hA hBm hAB) hu)]
    exact sum_sum_editWeight_eq G P hd01 hdsymm hA hBm hAB
  linarith [h1]

/-- Second-moment concentration bound for the inter-part edge count under resampling. -/
theorem sum_bernoulliEdgeWeight_mul_interedges_sub_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finpartition (univ : Finset V))
    {d : Finset V → Finset V → ℝ} (hd01 : ∀ A ∈ P.parts, ∀ B ∈ P.parts, 0 ≤ d A B ∧ d A B ≤ 1)
    (hdsymm : ∀ A ∈ P.parts, ∀ B ∈ P.parts, d A B = d B A)
    {A B : Finset V} (hA : A ∈ P.parts) (hB : B ∈ P.parts) (hAB : A ≠ B) :
    ∑ x : (⊤ : SimpleGraph V).edgeFinset → Bool, bernoulliEdgeWeight (densityResampleProb G P d) x *
          ((#((graphFromEdgeBool x).interedges A B) : ℝ) - d A B * (#A : ℝ) * (#B : ℝ)) ^ 2 ≤
      (#A : ℝ) * (#B : ℝ) := by
  let q := densityResampleProb G P d; have hdisj : Disjoint A B := P.disjoint hA hB hAB
  have hq01 : ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset, 0 ≤ q e ∧ q e ≤ 1 :=
    fun e _ ↦ densityResampleProb_mem_Icc G P hd01 e
  let φ := edgePairMap A B hdisj; have hinj := edgePairMap_injective A B hdisj
  let S : Finset ((⊤ : SimpleGraph V).edgeFinset) := univ.image φ
  let f : (⊤ : SimpleGraph V).edgeFinset → Bool → ℝ := fun _ b ↦ if b then 1 else 0
  have hsum_f : ∀ x, ∑ e ∈ S, f e (x e) = (#((graphFromEdgeBool x).interedges A B) : ℝ) :=
    fun x ↦ by
    rw [sum_image (fun _ _ _ _ h ↦ hinj h), Fintype.sum_prod_type, card_interedges_eq_sum_ite_block,
      ← sum_attach A fun u ↦ ∑ v ∈ B, if (graphFromEdgeBool x).Adj u v then (1 : ℝ) else 0]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← sum_attach B fun v ↦ if (graphFromEdgeBool x).Adj a.1 v then (1 : ℝ) else 0]
    refine sum_congr rfl fun b _ ↦ ?_
    have hadj := graphFromEdgeBool_adj_edgePairMap hdisj x a b; dsimp only [f, φ]
    by_cases hx : x (edgePairMap A B hdisj (a, b)) = true
    · simp only [hadj.2 hx, ↓reduceIte, hx]
    · simp only [mt hadj.1 hx, ↓reduceIte, hx, Bool.false_eq_true]
  have hmu : ∑ e ∈ S, (q e.1 * f e true + (1 - q e.1) * f e false) =
    d A B * (#A : ℝ) * (#B : ℝ) := by
    rw [sum_image (fun _ _ _ _ h ↦ hinj h), Fintype.sum_prod_type]
    simp only [f, ↓reduceIte, mul_one, Bool.false_eq_true, mul_zero, add_zero]
    change ∑ a ∈ A.attach, ∑ b ∈ B.attach, q s(a.1, b.1) = _
    rw [sum_congr rfl fun a _ ↦ sum_attach B (fun v ↦ q s(a.1, v)),
      sum_attach A (fun u ↦ ∑ v ∈ B, q s(u, v))]
    exact sum_sum_densityResampleProb_eq G P hd01 hdsymm hA hB hAB
  calc ∑ x, bernoulliEdgeWeight q x *
        ((#((graphFromEdgeBool x).interedges A B) : ℝ) - d A B * (#A : ℝ) * (#B : ℝ)) ^ 2
      = ∑ x, bernoulliEdgeWeight q x *
          (∑ e ∈ S, f e (x e) - ∑ e ∈ S, (q e.1 * f e true + (1 - q e.1) * f e false)) ^ 2 :=
        sum_congr rfl fun x _ ↦ by rw [hsum_f x, hmu]
    _ ≤ (#S : ℝ) := sum_bernoulliEdgeWeight_mul_sum_sub_sq_le hq01 S f
        fun _ _ b ↦ by cases b <;> norm_num [f]
    _ = (#A : ℝ) * (#B : ℝ) := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_prod,
        Fintype.card_coe, Fintype.card_coe, Nat.cast_mul]

private noncomputable def c4Term {V : Type*} {A B : Finset V} (M : A → B → ℝ)
    (a₁ a₂ : A) (b₁ b₂ : B) : ℝ := M a₁ b₁ * M a₁ b₂ * M a₂ b₁ * M a₂ b₂

private lemma c4Sum_split_nondeg_deg {V : Type*} [DecidableEq V] {A B : Finset V} (M : A → B → ℝ) :
    c4Sum M = (∑ a₁ : A, ∑ a₂ : A, ∑ b₁ : B, ∑ b₂ : B,
      if a₁ ≠ a₂ ∧ b₁ ≠ b₂ then c4Term M a₁ a₂ b₁ b₂ else 0) +
      (∑ a₁ : A, ∑ a₂ : A, ∑ b₁ : B, ∑ b₂ : B,
      if a₁ = a₂ ∨ b₁ = b₂ then c4Term M a₁ a₂ b₁ b₂ else 0) := by
  rw [c4Sum_def]; simp_rw [← sum_add_distrib]
  refine sum_congr rfl fun a₁ _ ↦ sum_congr rfl fun a₂ _ ↦ sum_congr rfl fun b₁ _ ↦
    sum_congr rfl fun b₂ _ ↦ ?_; by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ =
      b₂ <;> simp [c4Term, ha, hb]

section
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_bernoulliEdgeWeight_mul_c4_deg_le
    {q : Sym2 V → ℝ} (hq01 : ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset, 0 ≤ q e ∧ q e ≤ 1)
    {A B : Finset V} (M' : ((⊤ : SimpleGraph V).edgeFinset → Bool) → A → B → ℝ)
    (hM' : ∀ x a b, |M' x a b| ≤ 1) :
    ∑ x : (⊤ : SimpleGraph V).edgeFinset → Bool, bernoulliEdgeWeight q x * (∑ a₁ : A, ∑ a₂ : A,
      ∑ b₁ : B, ∑ b₂ : B, if a₁ = a₂ ∨ b₁ = b₂ then c4Term (M' x) a₁ a₂ b₁ b₂ else 0) ≤
      (#A : ℝ) * (#B : ℝ) ^ 2 + (#A : ℝ) ^ 2 * (#B : ℝ) := by
  have hdeg : ∀ x, (∑ a₁ : A, ∑ a₂ : A, ∑ b₁ : B, ∑ b₂ : B,
      if a₁ = a₂ ∨ b₁ = b₂ then c4Term (M' x) a₁ a₂ b₁ b₂ else 0) ≤
      (#A : ℝ) * (#B : ℝ) ^ 2 + (#A : ℝ) ^ 2 * (#B : ℝ) := fun x ↦ by
    have hle1 : ∀ a₁ a₂ b₁ b₂, (if a₁ = a₂ ∨ b₁ = b₂ then c4Term (M' x) a₁ a₂ b₁ b₂ else 0) ≤
        (if a₁ = a₂ then (1 : ℝ) else 0) + (if b₁ = b₂ then (1 : ℝ) else 0) := fun a₁ a₂ b₁ b₂ ↦ by
      have h12 : |M' x a₁ b₁| * |M' x a₁ b₂| ≤ 1 :=
        (mul_le_mul (hM' x a₁ b₁) (hM' x a₁ b₂) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h34 : |M' x a₂ b₁| * |M' x a₂ b₂| ≤ 1 :=
        (mul_le_mul (hM' x a₂ b₁) (hM' x a₂ b₂) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hprod : |c4Term (M' x) a₁ a₂ b₁ b₂| ≤ 1 := by
        rw [c4Term, abs_mul, abs_mul, abs_mul, mul_assoc (|M' x a₁ b₁| * |M' x a₁ b₂|)]
        exact (mul_le_mul h12 h34 (by positivity) zero_le_one).trans_eq (one_mul _)
      split_ifs <;> first | linarith [(abs_le.1 hprod).2] | (exfalso; tauto)
    calc _ ≤ ∑ a₁ : A, ∑ a₂ : A, ∑ b₁ : B, ∑ b₂ : B,
          ((if a₁ = a₂ then (1 : ℝ) else 0) + (if b₁ = b₂ then (1 : ℝ) else 0)) :=
        sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ hle1 ..
      _ = (#A : ℝ) * (#B : ℝ) ^ 2 + (#A : ℝ) ^ 2 * (#B : ℝ) := by
        have hAd : ∑ a₁ : A, ∑ a₂ : A, (if a₁ = a₂ then (1 : ℝ) else 0) = (#A : ℝ) := by
          simp [sum_ite_eq]
        have hBd : ∑ b₁ : B, ∑ b₂ : B, (if b₁ = b₂ then (1 : ℝ) else 0) = (#B : ℝ) := by
          simp [sum_ite_eq]
        simp_rw [sum_add_distrib]
        rw [show ∑ a₁ : A, ∑ a₂ : A, ∑ _b₁ : B, ∑ _b₂ : B, (if a₁ = a₂ then (1 : ℝ) else 0) =
            (#A : ℝ) * (#B : ℝ) ^ 2 by simp_rw [sum_const, card_univ, Fintype.card_coe,
              nsmul_eq_mul, ← mul_sum]; rw [hAd]; ring,
          show ∑ _a₁ : A, ∑ _a₂ : A, ∑ b₁ : B, ∑ b₂ : B, (if b₁ = b₂ then (1 : ℝ) else 0) =
            (#A : ℝ) ^ 2 * (#B : ℝ) by
              simp_rw [hBd, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]; ring]
  exact (sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hdeg x)
    (bernoulliEdgeWeight_nonneg hq01 x)).trans_eq
    (by rw [← sum_mul, sum_bernoulliEdgeWeight_eq_one, one_mul])

private lemma sum_bernoulliEdgeWeight_mul_c4_nondeg_term (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset V)) {d : Finset V → Finset V → ℝ}
    {A B : Finset V} (hdisj : Disjoint A B) {α : ℝ} (hα : ∀ u ∈ A, ∀ v ∈ B,
      densityResampleProb G P d
      s(u, v) - d A B = α * ((if G.Adj u v then (1 : ℝ) else 0) - (G.edgeDensity A B : ℝ)))
    (a₁ a₂ : A) (b₁ b₂ : B) (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    ∑ x : (⊤ : SimpleGraph V).edgeFinset → Bool, bernoulliEdgeWeight (densityResampleProb G P d) x *
        c4Term (centeredMatrix (graphFromEdgeBool x) A B (d A B)) a₁ a₂ b₁ b₂ =
      α ^ 4 * c4Term (centeredMatrix G A B (G.edgeDensity A B)) a₁ a₂ b₁ b₂ := by
  let q := densityResampleProb G P d; let φ := edgePairMap A B hdisj
  let ab : Fin 4 → A × B := fun i ↦ match i with
    | 0 => (a₁, b₁) | 1 => (a₁, b₂) | 2 => (a₂, b₁) | 3 => (a₂, b₂)
  let eVec : Fin 4 → (⊤ : SimpleGraph V).edgeFinset := fun i ↦ φ (ab i)
  have heInj : Function.Injective eVec := fun i j hij ↦ by
    have hp := edgePairMap_injective A B hdisj hij; fin_cases i <;> fin_cases j <;> dsimp [ab] at hp
    all_goals first | rfl | exact absurd (Prod.ext_iff.1 hp).1 ha |
      exact absurd (Prod.ext_iff.1 hp).1 ha.symm |
      exact absurd (Prod.ext_iff.1 hp).2 hb | exact absurd (Prod.ext_iff.1 hp).2 hb.symm
  let ξ : (⊤ : SimpleGraph V).edgeFinset → Bool → ℝ := fun e b ↦ (if b then (1 : ℝ) else 0) - q e.1
  let c : Fin 4 → ℝ := fun i ↦ q (eVec i).1 - d A B
  have hprod_id : ∀ x, c4Term (centeredMatrix (graphFromEdgeBool x) A B (d A B)) a₁ a₂ b₁ b₂ =
      ∏ i : Fin 4, (c i + ξ (eVec i) (x (eVec i))) := fun x ↦ by
    have hcell : ∀ a : A, ∀ b : B, centeredMatrix (graphFromEdgeBool x) A B (d A B) a b =
          (q (φ (a, b)).1 - d A B) + ξ (φ (a, b)) (x (φ (a, b))) := fun a b ↦ by
      rw [centeredMatrix_apply]; have hadj := graphFromEdgeBool_adj_edgePairMap hdisj x a b
      by_cases hx : x (φ (a, b)) = true
      · simp only [hadj.2 hx, ↓reduceIte, ξ, hx]; ring
      · have hfx := Bool.eq_false_iff.2 hx
        simp only [mt hadj.1 hx, ↓reduceIte, ξ, hfx, Bool.false_eq_true]; ring
    rw [c4Term, Fin.prod_univ_four]; dsimp only [c, eVec, ab]
    rw [hcell a₁ b₁, hcell a₁ b₂, hcell a₂ b₁, hcell a₂ b₂]
  simp_rw [hprod_id, Fintype.prod_add, mul_sum]; rw [sum_comm]
  have hvanish : ∀ S : Finset (Fin 4), S ≠ univ →
      ∑ x, bernoulliEdgeWeight q x * ((∏ i ∈ S, c i) * ∏ i ∈ Sᶜ, ξ (eVec i) (x (eVec i))) = 0 := by
    intro S hSne
    obtain ⟨i₀, hi₀⟩ := nonempty_iff_ne_empty.2 fun hc ↦ hSne (by
      have hss : Sᶜᶜ = (∅ : Finset (Fin 4))ᶜ := congrArg compl hc; simpa using hss)
    have hpull : ∀ x, bernoulliEdgeWeight q x * ((∏ i ∈ S, c i) * ∏ i ∈ Sᶜ,
        ξ (eVec i) (x (eVec i))) = (∏ i ∈ S, c i) * (bernoulliEdgeWeight q x *
        ∏ e ∈ Sᶜ.image eVec, ξ e (x e)) := fun x ↦ by rw [prod_image fun _ _ _ _ h ↦ heInj h]; ring
    simp_rw [hpull, ← mul_sum, sum_bernoulliEdgeWeight_mul_prod_finset q (Sᶜ.image eVec) ξ]
    rw [prod_eq_zero (mem_image_of_mem eVec hi₀) (by dsimp [ξ]; norm_num; ring), mul_zero]
  rw [sum_eq_single univ (fun S _ hS ↦ hvanish S hS) (fun h ↦ absurd (mem_univ univ) h)]
  simp only [compl_univ, prod_empty, mul_one]
  simp_rw [mul_comm (bernoulliEdgeWeight q _), ← mul_sum, sum_bernoulliEdgeWeight_eq_one,
    mul_one, Fin.prod_univ_four]
  have hce : ∀ a : A, ∀ b : B, q (φ (a, b)).1 - d A B = α * centeredMatrix G A B
      (G.edgeDensity A B) a b := fun a b ↦ by rw [centeredMatrix_apply]; exact hα a.1 a.2 b.1 b.2
  dsimp only [c, eVec, ab]; rw [c4Term, hce a₁ b₁, hce a₁ b₂, hce a₂ b₁, hce a₂ b₂]; ring

end

/-- Expectation bound for the `C₄` functional of the `d`-centered resampled matrix. -/
theorem sum_bernoulliEdgeWeight_mul_c4Sum_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finpartition (univ : Finset V))
    {d : Finset V → Finset V → ℝ} (hd01 : ∀ A ∈ P.parts, ∀ B ∈ P.parts, 0 ≤ d A B ∧ d A B ≤ 1)
    (hdsymm : ∀ A ∈ P.parts, ∀ B ∈ P.parts, d A B = d B A)
    {A B : Finset V} (hA : A ∈ P.parts) (hB : B ∈ P.parts) (hAB : A ≠ B) :
    ∑ x : (⊤ : SimpleGraph V).edgeFinset → Bool, bernoulliEdgeWeight (densityResampleProb G P d) x *
          c4Sum (centeredMatrix (graphFromEdgeBool x) A B (d A B)) ≤
      c4Sum (centeredMatrix G A B (G.edgeDensity A B)) +
        (#A : ℝ) * (#B : ℝ) ^ 2 + (#A : ℝ) ^ 2 * (#B : ℝ) := by
  let q := densityResampleProb G P d; have hdisj : Disjoint A B := P.disjoint hA hB hAB
  have hq01 : ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset, 0 ≤ q e ∧ q e ≤ 1 :=
    fun e _ ↦ densityResampleProb_mem_Icc G P hd01 e
  obtain ⟨α, hα01, hα⟩ := densityResampleProb_sub_target G P hd01 hdsymm hA hB hAB
  let M : A → B → ℝ := centeredMatrix G A B (G.edgeDensity A B)
  let M' : ((⊤ : SimpleGraph V).edgeFinset → Bool) → A → B → ℝ :=
    fun x ↦ centeredMatrix (graphFromEdgeBool x) A B (d A B)
  have hM'_bd : ∀ x a b, |M' x a b| ≤ 1 := fun x a b ↦ by
    dsimp only [M']; rw [centeredMatrix_apply, abs_sub_le_iff]
    have hd := hd01 A hA B hB; split_ifs <;> constructor <;> linarith
  have hdeg := sum_bernoulliEdgeWeight_mul_c4_deg_le hq01 M' hM'_bd
  let Snondeg := ∑ a₁ : A, ∑ a₂ : A, ∑ b₁ : B, ∑ b₂ : B,
    if a₁ ≠ a₂ ∧ b₁ ≠ b₂ then c4Term M a₁ a₂ b₁ b₂ else 0
  have hnondeg_exp : ∑ x, bernoulliEdgeWeight q x * (∑ a₁ : A, ∑ a₂ : A, ∑ b₁ : B, ∑ b₂ : B,
      if a₁ ≠ a₂ ∧ b₁ ≠ b₂ then c4Term (M' x) a₁ a₂ b₁ b₂ else 0) = α ^ 4 * Snondeg := by
    simp_rw [mul_sum]; rw [sum_comm]
    have h4 : ∑ a₁ : A, ∑ x, ∑ a₂ : A, ∑ b₁ : B, ∑ b₂ : B, bernoulliEdgeWeight q x *
          (if a₁ ≠ a₂ ∧ b₁ ≠ b₂ then c4Term (M' x) a₁ a₂ b₁ b₂ else 0) =
        ∑ a₁ : A, ∑ a₂ : A, ∑ b₁ : B, ∑ b₂ : B,
          (if a₁ ≠ a₂ ∧ b₁ ≠ b₂ then α ^ 4 * c4Term M a₁ a₂ b₁ b₂ else 0) :=
      sum_congr rfl fun a₁ _ ↦ (sum_comm.trans <| sum_congr rfl fun a₂ _ ↦
        sum_comm.trans <| sum_congr rfl fun b₁ _ ↦ sum_comm.trans <| sum_congr rfl fun b₂ _ ↦ by
          split_ifs with hab
          · exact sum_bernoulliEdgeWeight_mul_c4_nondeg_term G P hdisj hα a₁ a₂ b₁ b₂ hab.1 hab.2
          · simp)
    rw [h4]; simp only [Snondeg, mul_sum]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
      sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have hnondeg_le : α ^ 4 * Snondeg ≤ c4Sum M := by
    rcases le_or_gt Snondeg 0 with hs0 | hs0
    · exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hα01.1 4) hs0).trans (c4Sum_nonneg M)
    · have hS_le : Snondeg ≤ c4Sum M := by
        rw [c4Sum_split_nondeg_deg M]
        refine le_add_of_le_of_nonneg le_rfl (sum_nonneg fun a₁ _ ↦ sum_nonneg fun a₂ _ ↦
          sum_nonneg fun b₁ _ ↦ sum_nonneg fun b₂ _ ↦ ?_)
        split_ifs with h
        · rcases h with rfl | rfl
          · exact (show c4Term M a₁ a₁ b₁ b₂ = (M a₁ b₁ * M a₁ b₂) ^ 2 by dsimp [c4Term]; ring) ▸
              sq_nonneg _
          · exact (show c4Term M a₁ a₂ b₁ b₁ = (M a₁ b₁ * M a₂ b₁) ^ 2 by dsimp [c4Term]; ring) ▸
              sq_nonneg _
        · exact le_rfl
      exact (mul_le_of_le_one_left hs0.le (pow_le_one₀ hα01.1 hα01.2)).trans hS_le
  change ∑ x, bernoulliEdgeWeight q x * c4Sum (M' x) ≤ _
  simp_rw [c4Sum_split_nondeg_deg (M' _), mul_add, sum_add_distrib]
  dsimp only [Snondeg] at hnondeg_exp hnondeg_le; linarith

/-! ### Section 5: Main Edge-Resampling Regularity Theorem and Non-Vacuity Witness -/

section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finpartition (univ : Finset V))
variable (d : Finset V → Finset V → ℝ)

private noncomputable def editSlack (η : ℝ) (x : (⊤ : SimpleGraph V).edgeFinset → Bool) : ℝ :=
  ((#(G.edgeFinset ∆ (graphFromEdgeBool x).edgeFinset) : ℝ) - (1 / 2 : ℝ) * ∑ A ∈ P.parts,
    ∑ B ∈ P.parts with A ≠ B, |d A B - (G.edgeDensity A B : ℝ)| * (#A : ℝ) * (#B : ℝ)) ^ 2 /
    (η * (Fintype.card V : ℝ) ^ 2) ^ 2

private noncomputable def densitySlack (η : ℝ) (x : (⊤ : SimpleGraph V).edgeFinset → Bool) : ℝ :=
  ∑ A ∈ P.parts, ∑ B ∈ P.parts with A ≠ B,
    ((#((graphFromEdgeBool x).interedges A B) : ℝ) - d A B * (#A : ℝ) * (#B : ℝ)) ^ 2 /
      (η * (#A : ℝ) * (#B : ℝ)) ^ 2

private noncomputable def c4Slack (ε_in ε_out : ℝ) [∀ A B, Decidable (G.IsUniform ε_in A B)]
    (x : (⊤ : SimpleGraph V).edgeFinset → Bool) : ℝ :=
  ∑ A ∈ P.parts, ∑ B ∈ P.parts with A ≠ B ∧ G.IsUniform ε_in A B,
    c4Sum (centeredMatrix (graphFromEdgeBool x) A B (d A B)) /
      ((ε_out ^ 12 / 256) * (#A : ℝ) ^ 2 * (#B : ℝ) ^ 2)

private lemma card_parts_pos (hV : Nonempty V) : (0 : ℝ) < #P.parts := by
  obtain ⟨v⟩ := hV; exact Nat.cast_pos.2 (Finset.Nonempty.card_pos ⟨P.part v,
    P.part_mem.2 (mem_univ v)⟩)

private lemma sum_bernoulli_mul_sum_parts_filter_le (q : Sym2 V → ℝ) (R : Finset V → Finset V →
    Prop)
    [∀ A B, Decidable (R A B)] (F : ((⊤ : SimpleGraph V).edgeFinset → Bool) → Finset V → Finset V →
      ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hpair : ∀ A ∈ P.parts, ∀ B ∈ P.parts, R A B →
      ∑ x : (⊤ : SimpleGraph V).edgeFinset → Bool, bernoulliEdgeWeight q x * F x A B ≤ c) :
    ∑ x : (⊤ : SimpleGraph V).edgeFinset → Bool, bernoulliEdgeWeight q x *
        (∑ A ∈ P.parts, ∑ B ∈ P.parts with R A B, F x A B) ≤ (#P.parts : ℝ) ^ 2 * c := by
  simp_rw [mul_sum]; rw [sum_comm, sum_congr rfl fun _ _ ↦ sum_comm]
  calc ∑ A ∈ P.parts, ∑ B ∈ P.parts with R A B, ∑ x, bernoulliEdgeWeight q x * F x A B
      ≤ ∑ _A ∈ P.parts, ∑ _B ∈ P.parts with R _A _B, c := sum_le_sum fun A hA ↦
        sum_le_sum fun B hB ↦ let h := mem_filter.1 hB; hpair A hA B h.1 h.2
    _ ≤ ∑ _A ∈ P.parts, ∑ _B ∈ P.parts, c := sum_le_sum fun _ _ ↦
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ hc
    _ = (#P.parts : ℝ) ^ 2 * c := by simp only [sum_const, nsmul_eq_mul]; ring

private lemma sum_bernoulliEdgeWeight_mul_editSlack_le
    (hd01 : ∀ A ∈ P.parts, ∀ B ∈ P.parts, 0 ≤ d A B ∧ d A B ≤ 1)
    (hdsymm : ∀ A ∈ P.parts, ∀ B ∈ P.parts, d A B = d B A) {η : ℝ} (hη : 0 < η) (hV : Nonempty V)
    (hsize1 : ∀ A ∈ P.parts, 4 * (#P.parts : ℝ) / η ≤ (#A : ℝ)) :
    ∑ x : (⊤ : SimpleGraph V).edgeFinset → Bool,
        bernoulliEdgeWeight (densityResampleProb G P d) x * editSlack G P d η x ≤ 1 / 16 := by
  let q := densityResampleProb G P d; let μ_edit : ℝ := (1 / 2 : ℝ) * ∑ A ∈ P.parts,
    ∑ B ∈ P.parts with A ≠ B, |d A B - (G.edgeDensity A B : ℝ)| * (#A : ℝ) * (#B : ℝ)
  have hq01 : ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset, 0 ≤ q e ∧ q e ≤ 1 :=
    fun e _ ↦ densityResampleProb_mem_Icc G P hd01 e
  have hK1 : (1 : ℝ) ≤ #P.parts := by exact_mod_cast Nat.succ_le_of_lt (by
    obtain ⟨v⟩ := hV; exact Finset.Nonempty.card_pos ⟨P.part v, P.part_mem.2 (mem_univ v)⟩)
  have hVpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hn_lb : 4 / η ≤ Fintype.card V := by
    have h1 := sum_le_sum fun A hA ↦ hsize1 A hA
    rw [sum_const, nsmul_eq_mul, ← Nat.cast_sum, P.sum_card_parts, card_univ] at h1
    have := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hK1 hK1) (by positivity : 0 ≤
      4 / η)
    linarith [show (#P.parts : ℝ) * (4 * (#P.parts : ℝ) / η) =
      (#P.parts : ℝ) * (#P.parts : ℝ) * (4 / η) by ring]
  have hηn : 4 ≤ η * Fintype.card V := (div_le_iff₀ hη).1 hn_lb |>.trans_eq (mul_comm _ _)
  let f : (⊤ : SimpleGraph V).edgeFinset → Bool → ℝ := fun e b ↦
    if e.1 ∈ G.edgeFinset then (if b then 0 else 1) else (if b then 1 else 0)
  have hf : ∀ e ∈ (univ : Finset ((⊤ : SimpleGraph V).edgeFinset)), ∀ b, |f e b| ≤ 1 :=
    fun _ _ b ↦ by dsimp [f]; split_ifs <;> norm_num
  have hfsum : ∀ x, ∑ e, f e (x e) = (#(G.edgeFinset ∆ (graphFromEdgeBool x).edgeFinset) : ℝ) :=
    fun x ↦ (card_symmDiff_graphFromEdgeBool G x).symm
  have hμf : ∑ e : (⊤ : SimpleGraph V).edgeFinset, (q e.1 * f e true + (1 - q e.1) * f e false) =
      μ_edit := by
    dsimp only [μ_edit]; rw [← sum_bernoulliEdgeWeight_mul_card_symmDiff G P hd01 hdsymm]
    simp_rw [← hfsum, mul_sum]; rw [sum_comm]; refine sum_congr rfl fun e _ ↦ ?_
    simpa [prod_singleton] using (sum_bernoulliEdgeWeight_mul_prod_finset q {e} f).symm
  have hvar := sum_bernoulliEdgeWeight_mul_sum_sub_sq_le hq01 univ f hf; simp_rw [hfsum,
    hμf] at hvar
  have hEcard : (#(univ : Finset ((⊤ : SimpleGraph V).edgeFinset)) : ℝ) ≤
    (Fintype.card V : ℝ) ^ 2 := by
    have hch : (Fintype.card V).choose 2 ≤ (Fintype.card V) ^ 2 := by
      rw [Nat.choose_two_right]; exact (Nat.div_le_self _ 2).trans
        ((Nat.mul_le_mul_left _ (Nat.sub_le _ 1)).trans (by rw [sq]))
    rw [card_univ, Fintype.card_coe]
    exact_mod_cast (⊤ : SimpleGraph V).card_edgeFinset_le_card_choose_two.trans hch
  simp only [editSlack, mul_div_assoc', ← sum_div]
  calc (∑ x, bernoulliEdgeWeight q x * ((#(G.edgeFinset ∆ (graphFromEdgeBool x).edgeFinset) : ℝ) -
          μ_edit) ^ 2) / (η * (Fintype.card V : ℝ) ^ 2) ^ 2
      ≤ (Fintype.card V : ℝ) ^ 2 / (η * (Fintype.card V : ℝ) ^ 2) ^ 2 :=
        div_le_div_of_nonneg_right (hvar.trans hEcard) (by positivity)
    _ = 1 / (η * Fintype.card V) ^ 2 := by field_simp
    _ ≤ 1 / 16 := div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)

private lemma sum_bernoulliEdgeWeight_mul_densitySlack_le
    (hd01 : ∀ A ∈ P.parts, ∀ B ∈ P.parts, 0 ≤ d A B ∧ d A B ≤ 1)
    (hdsymm : ∀ A ∈ P.parts, ∀ B ∈ P.parts, d A B = d B A) {η : ℝ} (hη : 0 < η) (hV : Nonempty V)
    (hsize1 : ∀ A ∈ P.parts, 4 * (#P.parts : ℝ) / η ≤ (#A : ℝ)) :
    ∑ x : (⊤ : SimpleGraph V).edgeFinset → Bool,
        bernoulliEdgeWeight (densityResampleProb G P d) x * densitySlack P d η x ≤ 1 / 16 := by
  have hKpos : (0 : ℝ) < #P.parts := card_parts_pos P hV
  have hpair : ∀ A ∈ P.parts, ∀ B ∈ P.parts, A ≠ B →
      ∑ x, bernoulliEdgeWeight (densityResampleProb G P d) x *
        (((#((graphFromEdgeBool x).interedges A B) : ℝ) - d A B * (#A : ℝ) * (#B : ℝ)) ^ 2 /
          (η * (#A : ℝ) * (#B : ℝ)) ^ 2) ≤ 1 / (16 * (#P.parts : ℝ) ^ 2) := fun A hA B hB hAB ↦ by
    have hApos : 0 < (#A : ℝ) := lt_of_lt_of_le (by positivity) (hsize1 A hA)
    have hBpos : 0 < (#B : ℝ) := lt_of_lt_of_le (by positivity) (hsize1 B hB)
    have hvar := sum_bernoulliEdgeWeight_mul_interedges_sub_sq G P hd01 hdsymm hA hB hAB
    simp_rw [mul_div_assoc', ← sum_div]
    have hdiv := div_le_div_of_nonneg_right hvar (by positivity : 0 ≤ (η * (#A : ℝ) * (#B : ℝ)) ^ 2)
    have hA' : 4 * (#P.parts : ℝ) ≤ η * (#A : ℝ) :=
      (div_le_iff₀ hη).1 (hsize1 A hA) |>.trans_eq (mul_comm _ _)
    have hB' : 4 * (#P.parts : ℝ) ≤ η * (#B : ℝ) :=
      (div_le_iff₀ hη).1 (hsize1 B hB) |>.trans_eq (mul_comm _ _)
    exact hdiv.trans (by
      rw [show (#A : ℝ) * (#B : ℝ) / (η * (#A : ℝ) * (#B : ℝ)) ^ 2 =
        1 / (η ^ 2 * (#A : ℝ) * (#B : ℝ)) by field_simp]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith))
  exact (sum_bernoulli_mul_sum_parts_filter_le P _ (· ≠
    ·) _ (by positivity) hpair).trans_eq (by field_simp)

private lemma sum_bernoulliEdgeWeight_mul_c4Slack_le
    (hd01 : ∀ A ∈ P.parts, ∀ B ∈ P.parts, 0 ≤ d A B ∧ d A B ≤ 1)
    (hdsymm : ∀ A ∈ P.parts, ∀ B ∈ P.parts, d A B = d B A) {ε_in ε_out : ℝ} (hε_out : 0 < ε_out)
    (hV : Nonempty V) [∀ A B, Decidable (G.IsUniform ε_in A B)]
    (heps : 4 * (#P.parts : ℝ) ^ 2 * ε_in ≤ ε_out ^ 12 / 512)
    (hsize2 : ∀ A ∈ P.parts, 4096 * (#P.parts : ℝ) ^ 2 / ε_out ^ 12 ≤ (#A : ℝ)) :
    ∑ x : (⊤ : SimpleGraph V).edgeFinset → Bool,
        bernoulliEdgeWeight (densityResampleProb G P d) x * c4Slack G P d ε_in ε_out x ≤ 5 / 8 := by
  have hKpos : (0 : ℝ) < #P.parts := card_parts_pos P hV
  have hpair : ∀ A ∈ P.parts, ∀ B ∈ P.parts, (A ≠ B ∧ G.IsUniform ε_in A B) →
      ∑ x, bernoulliEdgeWeight (densityResampleProb G P d) x *
        (c4Sum (centeredMatrix (graphFromEdgeBool x) A B (d A B)) /
          ((ε_out ^ 12 / 256) * (#A : ℝ) ^ 2 * (#B : ℝ) ^ 2)) ≤
        5 / (8 * (#P.parts : ℝ) ^ 2) := fun A hA B hB ⟨hAB, hunif⟩ ↦ by
    have hApos : 0 < (#A : ℝ) := lt_of_lt_of_le (by positivity) (hsize2 A hA)
    have hBpos : 0 < (#B : ℝ) := lt_of_lt_of_le (by positivity) (hsize2 B hB)
    have hc4 := sum_bernoulliEdgeWeight_mul_c4Sum_le G P hd01 hdsymm hA hB hAB
    have hun := c4Sum_centeredMatrix_le_of_isUniform G hunif
    have hcomb : ∑ x, bernoulliEdgeWeight (densityResampleProb G P d) x *
        c4Sum (centeredMatrix (graphFromEdgeBool x) A B (d A B)) ≤ 4 * ε_in * (#A : ℝ) ^ 2 *
          (#B : ℝ) ^ 2 + (#A : ℝ) * (#B : ℝ) ^ 2 + (#A : ℝ) ^ 2 * (#B : ℝ) := by linarith
    have hAe : 4096 * (#P.parts : ℝ) ^ 2 ≤ ε_out ^ 12 * (#A : ℝ) :=
      (div_le_iff₀ (by positivity)).1 (hsize2 A hA) |>.trans_eq (mul_comm _ _)
    have hBe : 4096 * (#P.parts : ℝ) ^ 2 ≤ ε_out ^ 12 * (#B : ℝ) :=
      (div_le_iff₀ (by positivity)).1 (hsize2 B hB) |>.trans_eq (mul_comm _ _)
    have h1 := mul_le_mul_of_nonneg_right heps (show 0 ≤ (#A : ℝ) ^ 2 * (#B : ℝ) ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_right hAe (show 0 ≤ (#A : ℝ) * (#B : ℝ) ^ 2 by positivity)
    have h3 := mul_le_mul_of_nonneg_right hBe (show 0 ≤ (#A : ℝ) ^ 2 * (#B : ℝ) by positivity)
    have hmul := mul_le_mul_of_nonneg_right hcomb (show 0 ≤ 8 * (#P.parts : ℝ) ^ 2 by positivity)
    simp_rw [mul_div_assoc', ← sum_div]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ (4 * ε_in * (#A : ℝ) ^ 2 * (#B : ℝ) ^ 2 + (#A : ℝ) * (#B : ℝ) ^ 2 +
            (#A : ℝ) ^ 2 * (#B : ℝ)) * (8 * (#P.parts : ℝ) ^ 2) := hmul
      _ = 8 * ((4 * (#P.parts : ℝ) ^ 2 * ε_in) * ((#A : ℝ) ^ 2 * (#B : ℝ) ^ 2)) +
            (1 / 512 : ℝ) * ((4096 * (#P.parts : ℝ) ^ 2) * ((#A : ℝ) * (#B : ℝ) ^ 2)) +
            (1 / 512 : ℝ) * ((4096 * (#P.parts : ℝ) ^ 2) * ((#A : ℝ) ^ 2 * (#B : ℝ))) := by ring
      _ ≤ 8 * ((ε_out ^ 12 / 512) * ((#A : ℝ) ^ 2 * (#B : ℝ) ^ 2)) +
            (1 / 512 : ℝ) * ((ε_out ^ 12 * (#A : ℝ)) * ((#A : ℝ) * (#B : ℝ) ^ 2)) +
            (1 / 512 : ℝ) * ((ε_out ^ 12 * (#B : ℝ)) * ((#A : ℝ) ^ 2 * (#B : ℝ))) := by linarith
      _ = 5 * ((ε_out ^ 12 / 256) * (#A : ℝ) ^ 2 * (#B : ℝ) ^ 2) := by ring
  exact (sum_bernoulli_mul_sum_parts_filter_le P _ (fun A B ↦ A ≠ B ∧ G.IsUniform ε_in A B)
    _ (by positivity) hpair).trans_eq (by field_simp)

private lemma sum_bernoulliEdgeWeight_mul_c4Slack_avg_le
    (hd01 : ∀ A ∈ P.parts, ∀ B ∈ P.parts, 0 ≤ d A B ∧ d A B ≤ 1)
    (hdsymm : ∀ A ∈ P.parts, ∀ B ∈ P.parts, d A B = d B A) {ε_in ε_out η_bad : ℝ}
    (hε_out : 0 < ε_out) (hη_bad : 0 < η_bad) (hV : Nonempty V)
    [∀ A B, Decidable (G.IsUniform ε_in A B)]
    (heps : 4 * ε_in ≤ η_bad * (ε_out ^ 12 / 512))
    (hsize2 : ∀ A ∈ P.parts, 4096 / (η_bad * ε_out ^ 12) ≤ (#A : ℝ)) :
    ∑ x : (⊤ : SimpleGraph V).edgeFinset → Bool, bernoulliEdgeWeight (densityResampleProb G P d) x *
        (((#P.parts : ℝ) ^ 2 * η_bad)⁻¹ * c4Slack G P d ε_in ε_out x) ≤ 5 / 8 := by
  have hKpos : (0 : ℝ) < #P.parts := card_parts_pos P hV
  have hpair : ∀ A ∈ P.parts, ∀ B ∈ P.parts, (A ≠ B ∧ G.IsUniform ε_in A B) →
      ∑ x, bernoulliEdgeWeight (densityResampleProb G P d) x *
        (c4Sum (centeredMatrix (graphFromEdgeBool x) A B (d A B)) /
          ((ε_out ^ 12 / 256) * (#A : ℝ) ^ 2 * (#B : ℝ) ^ 2)) ≤
        5 * η_bad / 8 := fun A hA B hB ⟨hAB, hunif⟩ ↦ by
    have hApos : 0 < (#A : ℝ) := lt_of_lt_of_le (by positivity) (hsize2 A hA)
    have hBpos : 0 < (#B : ℝ) := lt_of_lt_of_le (by positivity) (hsize2 B hB)
    have hc4 := sum_bernoulliEdgeWeight_mul_c4Sum_le G P hd01 hdsymm hA hB hAB
    have hun := c4Sum_centeredMatrix_le_of_isUniform G hunif
    have hcomb : ∑ x, bernoulliEdgeWeight (densityResampleProb G P d) x *
        c4Sum (centeredMatrix (graphFromEdgeBool x) A B (d A B)) ≤ 4 * ε_in * (#A : ℝ) ^ 2 *
          (#B : ℝ) ^ 2 + (#A : ℝ) * (#B : ℝ) ^ 2 + (#A : ℝ) ^ 2 * (#B : ℝ) := by linarith
    have hAe : 4096 ≤ η_bad * ε_out ^ 12 * (#A : ℝ) :=
      (div_le_iff₀ (by positivity)).1 (hsize2 A hA) |>.trans_eq (by ring)
    have hBe : 4096 ≤ η_bad * ε_out ^ 12 * (#B : ℝ) :=
      (div_le_iff₀ (by positivity)).1 (hsize2 B hB) |>.trans_eq (by ring)
    have h1 := mul_le_mul_of_nonneg_right heps (show 0 ≤ (#A : ℝ) ^ 2 * (#B : ℝ) ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_right hAe (show 0 ≤ (#A : ℝ) * (#B : ℝ) ^ 2 by positivity)
    have h3 := mul_le_mul_of_nonneg_right hBe (show 0 ≤ (#A : ℝ) ^ 2 * (#B : ℝ) by positivity)
    have hmul := mul_le_mul_of_nonneg_right hcomb (show 0 ≤ (8 : ℝ) by positivity)
    simp_rw [mul_div_assoc', ← sum_div]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ (4 * ε_in * (#A : ℝ) ^ 2 * (#B : ℝ) ^ 2 + (#A : ℝ) * (#B : ℝ) ^ 2 +
            (#A : ℝ) ^ 2 * (#B : ℝ)) * 8 := hmul
      _ = 8 * ((4 * ε_in) * ((#A : ℝ) ^ 2 * (#B : ℝ) ^ 2)) +
            (1 / 512 : ℝ) * (4096 * ((#A : ℝ) * (#B : ℝ) ^ 2)) +
            (1 / 512 : ℝ) * (4096 * ((#A : ℝ) ^ 2 * (#B : ℝ))) := by ring
      _ ≤ 8 * ((η_bad * (ε_out ^ 12 / 512)) * ((#A : ℝ) ^ 2 * (#B : ℝ) ^ 2)) +
            (1 / 512 : ℝ) * ((η_bad * ε_out ^ 12 * (#A : ℝ)) * ((#A : ℝ) * (#B : ℝ) ^ 2)) +
            (1 / 512 : ℝ) * ((η_bad * ε_out ^ 12 * (#B : ℝ)) * ((#A : ℝ) ^ 2 * (#B : ℝ))) := by
          linarith
      _ = 5 * η_bad * ((ε_out ^ 12 / 256) * (#A : ℝ) ^ 2 * (#B : ℝ) ^ 2) := by ring
  have hsum := sum_bernoulli_mul_sum_parts_filter_le P _ (fun A B ↦ A ≠ B ∧ G.IsUniform ε_in A B)
    _ (by positivity) hpair
  have hrew : ∀ x : (⊤ : SimpleGraph V).edgeFinset → Bool,
      bernoulliEdgeWeight (densityResampleProb G P d) x *
        (((#P.parts : ℝ) ^ 2 * η_bad)⁻¹ * c4Slack G P d ε_in ε_out x) =
      ((#P.parts : ℝ) ^ 2 * η_bad)⁻¹ *
        (bernoulliEdgeWeight (densityResampleProb G P d) x * c4Slack G P d ε_in ε_out x) :=
    fun x ↦ by ring
  simp_rw [hrew, ← mul_sum]
  calc ((#P.parts : ℝ) ^ 2 * η_bad)⁻¹ * ∑ x, bernoulliEdgeWeight (densityResampleProb G P d) x *
        c4Slack G P d ε_in ε_out x
      ≤ ((#P.parts : ℝ) ^ 2 * η_bad)⁻¹ * ((#P.parts : ℝ) ^ 2 * (5 * η_bad / 8)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 5 / 8 := by field_simp

private lemma exists_good_edgeBool
    (hd01 : ∀ A ∈ P.parts, ∀ B ∈ P.parts, 0 ≤ d A B ∧ d A B ≤ 1)
    (hdsymm : ∀ A ∈ P.parts, ∀ B ∈ P.parts, d A B = d B A)
    {ε_in ε_out η : ℝ} (hε_out : 0 < ε_out) (hη : 0 < η) (hV : Nonempty V)
    [∀ A B, Decidable (G.IsUniform ε_in A B)]
    (heps : 4 * (#P.parts : ℝ) ^ 2 * ε_in ≤ ε_out ^ 12 / 512)
    (hsize1 : ∀ A ∈ P.parts, 4 * (#P.parts : ℝ) / η ≤ (#A : ℝ))
    (hsize2 : ∀ A ∈ P.parts, 4096 * (#P.parts : ℝ) ^ 2 / ε_out ^ 12 ≤ (#A : ℝ)) :
    ∃ x : (⊤ : SimpleGraph V).edgeFinset → Bool,
      editSlack G P d η x < 1 ∧ densitySlack P d η x < 1 ∧ c4Slack G P d ε_in ε_out x < 1 := by
  let q := densityResampleProb G P d
  have hE1 := sum_bernoulliEdgeWeight_mul_editSlack_le G P d hd01 hdsymm hη hV hsize1
  have hE2 := sum_bernoulliEdgeWeight_mul_densitySlack_le G P d hd01 hdsymm hη hV hsize1
  have hE3 := sum_bernoulliEdgeWeight_mul_c4Slack_le G P d hd01 hdsymm hε_out hV heps hsize2
  have hq01 : ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset, 0 ≤ q e ∧ q e ≤ 1 :=
    fun e _ ↦ densityResampleProb_mem_Icc G P hd01 e
  have hsum : ∑ x, bernoulliEdgeWeight q x * (editSlack G P d η x + densitySlack P d η x +
      c4Slack G P d ε_in ε_out x) < ∑ x, bernoulliEdgeWeight q x := by
    simp_rw [mul_add, sum_add_distrib]; rw [sum_bernoulliEdgeWeight_eq_one]; linarith
  obtain ⟨x, hx⟩ : ∃ x, editSlack G P d η x + densitySlack P d η x +
    c4Slack G P d ε_in ε_out x < 1 := by
    by_contra! hge; linarith [sum_le_sum (s := univ) fun x _ ↦
      le_mul_of_one_le_right (bernoulliEdgeWeight_nonneg hq01 x) (hge x)]
  have h1 : 0 ≤ editSlack G P d η x := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have h2 : 0 ≤ densitySlack P d η x :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  have h3 : 0 ≤ c4Slack G P d ε_in ε_out x :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ div_nonneg (c4Sum_nonneg _) (by positivity)
  exact ⟨x, by linarith, by linarith, by linarith⟩

private lemma exists_good_edgeBool_almostUniform
    (hd01 : ∀ A ∈ P.parts, ∀ B ∈ P.parts, 0 ≤ d A B ∧ d A B ≤ 1)
    (hdsymm : ∀ A ∈ P.parts, ∀ B ∈ P.parts, d A B = d B A)
    {ε_in ε_out η η_bad : ℝ} (hε_out : 0 < ε_out) (hη : 0 < η) (hη_bad : 0 < η_bad)
    (hV : Nonempty V) [∀ A B, Decidable (G.IsUniform ε_in A B)]
    (heps : 4 * ε_in ≤ η_bad * (ε_out ^ 12 / 512))
    (hsize1 : ∀ A ∈ P.parts, 4 * (#P.parts : ℝ) / η ≤ (#A : ℝ))
    (hsize2 : ∀ A ∈ P.parts, 4096 / (η_bad * ε_out ^ 12) ≤ (#A : ℝ)) :
    ∃ x : (⊤ : SimpleGraph V).edgeFinset → Bool,
      editSlack G P d η x < 1 ∧ densitySlack P d η x < 1 ∧
      ((#P.parts : ℝ) ^ 2 * η_bad)⁻¹ * c4Slack G P d ε_in ε_out x < 1 := by
  let q := densityResampleProb G P d
  have hE1 := sum_bernoulliEdgeWeight_mul_editSlack_le G P d hd01 hdsymm hη hV hsize1
  have hE2 := sum_bernoulliEdgeWeight_mul_densitySlack_le G P d hd01 hdsymm hη hV hsize1
  have hE3 := sum_bernoulliEdgeWeight_mul_c4Slack_avg_le G P d hd01 hdsymm hε_out hη_bad hV heps
    hsize2
  have hq01 : ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset, 0 ≤ q e ∧ q e ≤ 1 :=
    fun e _ ↦ densityResampleProb_mem_Icc G P hd01 e
  have hsum : ∑ x, bernoulliEdgeWeight q x * (editSlack G P d η x + densitySlack P d η x +
      ((#P.parts : ℝ) ^ 2 * η_bad)⁻¹ * c4Slack G P d ε_in ε_out x) <
      ∑ x, bernoulliEdgeWeight q x := by
    simp_rw [mul_add, sum_add_distrib]; rw [sum_bernoulliEdgeWeight_eq_one]; linarith
  obtain ⟨x, hx⟩ : ∃ x, editSlack G P d η x + densitySlack P d η x +
      ((#P.parts : ℝ) ^ 2 * η_bad)⁻¹ * c4Slack G P d ε_in ε_out x < 1 := by
    by_contra! hge; linarith [sum_le_sum (s := univ) fun x _ ↦
      le_mul_of_one_le_right (bernoulliEdgeWeight_nonneg hq01 x) (hge x)]
  have h1 : 0 ≤ editSlack G P d η x := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have h2 : 0 ≤ densitySlack P d η x :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  have h3 : 0 ≤ ((#P.parts : ℝ) ^ 2 * η_bad)⁻¹ * c4Slack G P d ε_in ε_out x :=
    mul_nonneg (by positivity)
      (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ div_nonneg (c4Sum_nonneg _) (by positivity))
  exact ⟨x, by linarith, by linarith, by linarith⟩

private lemma editSlack_lt_one_imp {η : ℝ} (hη : 0 < η) (hV : Nonempty V)
    {x : (⊤ : SimpleGraph V).edgeFinset → Bool} (hT1 : editSlack G P d η x < 1) :
    (#(G.edgeFinset ∆ (graphFromEdgeBool x).edgeFinset) : ℝ) ≤ (1 / 2 : ℝ) * ∑ A ∈ P.parts,
      ∑ B ∈ P.parts with A ≠ B, |d A B - (G.edgeDensity A B : ℝ)| * (#A : ℝ) * (#B : ℝ) +
      η * (Fintype.card V : ℝ) ^ 2 := by
  have hVpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hsq := (div_lt_one (by positivity : 0 < (η * (Fintype.card V : ℝ) ^ 2) ^ 2)).1 hT1
  have hB : 0 ≤ η * (Fintype.card V : ℝ) ^ 2 := by positivity
  by_contra! h; nlinarith

private lemma densitySlack_lt_one_imp {η : ℝ} (hη : 0 < η) (hV : Nonempty V)
    (hsize1 : ∀ A ∈ P.parts, 4 * (#P.parts : ℝ) / η ≤ (#A : ℝ))
    {x : (⊤ : SimpleGraph V).edgeFinset → Bool} (hT2 : densitySlack P d η x < 1)
    {A B : Finset V} (hA : A ∈ P.parts) (hB : B ∈ P.parts) (hAB : A ≠ B) :
    |((graphFromEdgeBool x).edgeDensity A B : ℝ) - d A B| ≤ η := by
  have hKpos := card_parts_pos P hV
  have hApos : 0 < (#A : ℝ) := lt_of_lt_of_le (by positivity) (hsize1 A hA)
  have hBpos : 0 < (#B : ℝ) := lt_of_lt_of_le (by positivity) (hsize1 B hB)
  let g₂ : Finset V → Finset V → ℝ := fun A' B' ↦
    ((#((graphFromEdgeBool x).interedges A' B') : ℝ) - d A' B' * (#A' : ℝ) * (#B' : ℝ)) ^ 2 /
      (η * (#A' : ℝ) * (#B' : ℝ)) ^ 2
  have hsingle := single_le_sum (f := g₂ A) (fun _ _ ↦ by positivity) (mem_filter.2 ⟨hB, hAB⟩)
  have houter := single_le_sum (f := fun A' ↦ ∑ B' ∈ P.parts with A' ≠ B', g₂ A' B')
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity) hA
  have hsq := (div_lt_one (by positivity : 0 < (η * (#A : ℝ) * (#B : ℝ)) ^ 2)).1
    (hsingle.trans_lt (houter.trans_lt hT2))
  have habs : |(#((graphFromEdgeBool x).interedges A B) : ℝ) - d A B * (#A : ℝ) * (#B : ℝ)| ≤
      η * (#A : ℝ) * (#B : ℝ) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : 0 ≤ η * (#A : ℝ) * (#B : ℝ))]
    exact (Real.sqrt_lt_sqrt (sq_nonneg _) hsq).le
  rw [← (graphFromEdgeBool x).card_mul_card_mul_edgeDensity_real A B] at habs
  have hfac : (#A : ℝ) * (#B : ℝ) * ((graphFromEdgeBool x).edgeDensity A B : ℝ) - d A B * (#A : ℝ) *
      (#B : ℝ) = (((graphFromEdgeBool x).edgeDensity A B : ℝ) - d A B) * ((#A : ℝ) * (#B : ℝ)) := by
        ring
  rw [hfac, abs_mul, abs_of_pos (mul_pos hApos hBpos)] at habs
  exact le_of_mul_le_mul_right (habs.trans_eq (by ring)) (mul_pos hApos hBpos)

private lemma c4Slack_lt_one_imp {ε_in ε_out η : ℝ} (hε_out : 0 < ε_out) (hη : 0 < η)
    (hV : Nonempty V) [∀ A B, Decidable (G.IsUniform ε_in A B)]
    (hsize1 : ∀ A ∈ P.parts, 4 * (#P.parts : ℝ) / η ≤ (#A : ℝ))
    {x : (⊤ : SimpleGraph V).edgeFinset → Bool} (hT3 : c4Slack G P d ε_in ε_out x < 1)
    {A B : Finset V} (hA : A ∈ P.parts) (hB : B ∈ P.parts) (hAB : A ≠ B)
    (hunif : G.IsUniform ε_in A B) : (graphFromEdgeBool x).IsUniform ε_out A B := by
  have hKpos := card_parts_pos P hV
  have hApos : 0 < (#A : ℝ) := lt_of_lt_of_le (by positivity) (hsize1 A hA)
  have hBpos : 0 < (#B : ℝ) := lt_of_lt_of_le (by positivity) (hsize1 B hB)
  let g₃ : Finset V → Finset V → ℝ := fun A' B' ↦ c4Sum (centeredMatrix (graphFromEdgeBool x) A' B'
    (d A' B')) / ((ε_out ^ 12 / 256) * (#A' : ℝ) ^ 2 * (#B' : ℝ) ^ 2)
  have hsingle := single_le_sum (f := g₃ A) (s :=
    P.parts.filter fun B' ↦ A ≠ B' ∧ G.IsUniform ε_in A B')
    (fun _ _ ↦ div_nonneg (c4Sum_nonneg _) (by positivity)) (mem_filter.2 ⟨hB, hAB, hunif⟩)
  have houter := single_le_sum (f := fun A' ↦ ∑ B' ∈ P.parts with A' ≠ B' ∧ G.IsUniform ε_in A' B',
    g₃ A' B') (fun _ _ ↦ sum_nonneg fun _ _ ↦ div_nonneg (c4Sum_nonneg _) (by positivity)) hA
  exact isUniform_of_c4Sum_centeredMatrix_le (graphFromEdgeBool x) hε_out
    ((div_lt_one (by positivity)).1 (hsingle.trans_lt (houter.trans_lt hT3))).le

private lemma c4Slack_avg_lt_imp {ε_in ε_out η η_bad : ℝ} (hε_out : 0 < ε_out) (hη : 0 < η)
    (hη_bad : 0 < η_bad) (hV : Nonempty V) (hsize1 : ∀ A ∈ P.parts, 4 * (#P.parts : ℝ) / η ≤
      (#A : ℝ))
    {x : (⊤ : SimpleGraph V).edgeFinset → Bool} [∀ A B, Decidable (G.IsUniform ε_in A B)]
    [∀ A B, Decidable ((graphFromEdgeBool x).IsUniform ε_out A B)]
    (hT3 : ((#P.parts : ℝ) ^ 2 * η_bad)⁻¹ * c4Slack G P d ε_in ε_out x < 1) :
    (#(P.parts.offDiag.filter fun p ↦
        G.IsUniform ε_in p.1 p.2 ∧ ¬ (graphFromEdgeBool x).IsUniform ε_out p.1 p.2) : ℝ) ≤
      η_bad * (#P.parts : ℝ) ^ 2 := by
  have hKpos := card_parts_pos P hV
  let g₃ : Finset V → Finset V → ℝ := fun A' B' ↦ c4Sum (centeredMatrix (graphFromEdgeBool x) A' B'
    (d A' B')) / ((ε_out ^ 12 / 256) * (#A' : ℝ) ^ 2 * (#B' : ℝ) ^ 2)
  let bad := P.parts.offDiag.filter fun p ↦
    G.IsUniform ε_in p.1 p.2 ∧ ¬ (graphFromEdgeBool x).IsUniform ε_out p.1 p.2
  have hterm : ∀ p ∈ bad, (1 : ℝ) ≤ g₃ p.1 p.2 := fun ⟨A, B⟩ hp ↦ by
    have hp1 := mem_filter.1 hp
    have hAB := mem_offDiag.1 hp1.1
    have hApos : 0 < (#A : ℝ) := lt_of_lt_of_le (by positivity) (hsize1 A hAB.1)
    have hBpos : 0 < (#B : ℝ) := lt_of_lt_of_le (by positivity) (hsize1 B hAB.2.1)
    by_contra! hlt
    exact hp1.2.2 (isUniform_of_c4Sum_centeredMatrix_le (graphFromEdgeBool x) hε_out
      ((div_lt_one (by positivity)).1 hlt).le)
  have hsub : bad ⊆ P.parts.offDiag.filter fun p ↦ G.IsUniform ε_in p.1 p.2 :=
    fun p hp ↦ mem_filter.2 ⟨(mem_filter.1 hp).1, (mem_filter.1 hp).2.1⟩
  have hsum_eq : ∑ p ∈ P.parts.offDiag.filter (fun p ↦ G.IsUniform ε_in p.1 p.2), g₃ p.1 p.2 =
      c4Slack G P d ε_in ε_out x := by
    have hprod : ∑ p ∈ (P.parts ×ˢ P.parts).filter
        (fun p ↦ p.1 ≠ p.2 ∧ G.IsUniform ε_in p.1 p.2), g₃ p.1 p.2 =
        c4Slack G P d ε_in ε_out x := by
      rw [c4Slack, Finset.sum_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm
    rw [← hprod]
    exact Finset.sum_congr (by ext ⟨A, B⟩; simp [Finset.mem_offDiag, and_assoc]) fun _ _ ↦ rfl
  have hbound : c4Slack G P d ε_in ε_out x < η_bad * (#P.parts : ℝ) ^ 2 := by
    have hpos : 0 < (#P.parts : ℝ) ^ 2 * η_bad := by positivity
    rw [inv_mul_lt_iff₀ hpos] at hT3; linarith
  calc (#bad : ℝ) = ∑ _p ∈ bad, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ p ∈ bad, g₃ p.1 p.2 := sum_le_sum hterm
    _ ≤ ∑ p ∈ P.parts.offDiag.filter (fun p ↦ G.IsUniform ε_in p.1 p.2), g₃ p.1 p.2 :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ div_nonneg (c4Sum_nonneg _) (by positivity)
    _ = c4Slack G P d ε_in ε_out x := hsum_eq
    _ ≤ η_bad * (#P.parts : ℝ) ^ 2 := hbound.le

end

/-- Edge-resampling regularity lemma: given a partition `P` of `V` and a symmetric target density
matrix `d` in `[0, 1]`, there exists a modified graph `G'` matching `d` up to `η` on all
off-diagonal part pairs, transforming every `ε_in`-uniform off-diagonal pair into an
`ε_out`-uniform pair, and differing from `G` by at most the target edit distance plus `η |V|²`. -/
theorem exists_modified_graph_isUniform_of_densityMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finpartition (univ : Finset V))
    (d : Finset V → Finset V → ℝ)
    (hd01 : ∀ A ∈ P.parts, ∀ B ∈ P.parts, 0 ≤ d A B ∧ d A B ≤ 1)
    (hdsymm : ∀ A ∈ P.parts, ∀ B ∈ P.parts, d A B = d B A)
    {ε_in ε_out η : ℝ} (_hε_in : 0 < ε_in) (hε_out : 0 < ε_out) (hη : 0 < η)
    (hV : Nonempty V) (heps : 4 * (#P.parts : ℝ) ^ 2 * ε_in ≤ ε_out ^ 12 / 512)
    (hsize1 : ∀ A ∈ P.parts, 4 * (#P.parts : ℝ) / η ≤ (#A : ℝ))
    (hsize2 : ∀ A ∈ P.parts, 4096 * (#P.parts : ℝ) ^ 2 / ε_out ^ 12 ≤ (#A : ℝ)) :
    ∃ G' : SimpleGraph V, ∀ [DecidableRel G'.Adj],
      (#(G.edgeFinset ∆ G'.edgeFinset) : ℝ) ≤ (1 / 2 : ℝ) * ∑ A ∈ P.parts, ∑ B ∈ P.parts with A ≠ B,
        |d A B - (G.edgeDensity A B : ℝ)| * (#A : ℝ) * (#B : ℝ) + η * (Fintype.card V : ℝ) ^ 2 ∧
      (∀ A ∈ P.parts, ∀ B ∈ P.parts, A ≠ B → |(G'.edgeDensity A B : ℝ) - d A B| ≤ η) ∧
      (∀ A ∈ P.parts, ∀ B ∈ P.parts, A ≠ B → G.IsUniform ε_in A B → G'.IsUniform ε_out A B) := by
  classical
  obtain ⟨x, hT1, hT2, hT3⟩ :=
    exists_good_edgeBool G P d hd01 hdsymm hε_out hη hV heps hsize1 hsize2
  refine ⟨graphFromEdgeBool x, fun {inst} ↦ ?_⟩
  have hinst : inst = instDecidableRelAdjGraphFromEdgeBool x := Subsingleton.elim _ _; subst hinst
  exact ⟨editSlack_lt_one_imp G P d hη hV hT1,
    fun A hA B hB hAB ↦ densitySlack_lt_one_imp P d hη hV hsize1 hT2 hA hB hAB,
    fun A hA B hB hAB hunif ↦ c4Slack_lt_one_imp G P d hε_out hη hV hsize1 hT3 hA hB hAB hunif⟩

/-- Almost-uniform edge-resampling regularity lemma (partition-count-free `ε_in` threshold):
given `P`, `d`, and `ε_in, ε_out, η, η_bad > 0` with `4 * ε_in ≤ η_bad * (ε_out ^ 12 / 512)`,
there exists `G'` matching `d` up to `η` on all off-diagonal pairs, preserving edit distance
up to `η |V|²`, and failing `ε_out`-uniformity on at most `η_bad * (#P.parts)^2` of the
`ε_in`-uniform off-diagonal pairs of `P`. -/
theorem exists_modified_graph_almostUniform_of_densityMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finpartition (univ : Finset V))
    (d : Finset V → Finset V → ℝ)
    (hd01 : ∀ A ∈ P.parts, ∀ B ∈ P.parts, 0 ≤ d A B ∧ d A B ≤ 1)
    (hdsymm : ∀ A ∈ P.parts, ∀ B ∈ P.parts, d A B = d B A)
    {ε_in ε_out η η_bad : ℝ} (_hε_in : 0 < ε_in) (hε_out : 0 < ε_out) (hη : 0 < η)
    (hη_bad : 0 < η_bad) (hV : Nonempty V) (heps : 4 * ε_in ≤ η_bad * (ε_out ^ 12 / 512))
    (hsize1 : ∀ A ∈ P.parts, 4 * (#P.parts : ℝ) / η ≤ (#A : ℝ))
    (hsize2 : ∀ A ∈ P.parts, 4096 / (η_bad * ε_out ^ 12) ≤ (#A : ℝ)) :
    ∃ G' : SimpleGraph V, ∀ [DecidableRel G'.Adj],
      (#(G.edgeFinset ∆ G'.edgeFinset) : ℝ) ≤ (1 / 2 : ℝ) * ∑ A ∈ P.parts, ∑ B ∈ P.parts with A ≠ B,
        |d A B - (G.edgeDensity A B : ℝ)| * (#A : ℝ) * (#B : ℝ) + η * (Fintype.card V : ℝ) ^ 2 ∧
      (∀ A ∈ P.parts, ∀ B ∈ P.parts, A ≠ B → |(G'.edgeDensity A B : ℝ) - d A B| ≤ η) ∧
      (#(P.parts.offDiag.filter fun p ↦
          G.IsUniform ε_in p.1 p.2 ∧ ¬ G'.IsUniform ε_out p.1 p.2) : ℝ) ≤
        η_bad * (#P.parts : ℝ) ^ 2 := by
  classical
  obtain ⟨x, hT1, hT2, hT3⟩ :=
    exists_good_edgeBool_almostUniform G P d hd01 hdsymm hε_out hη hη_bad hV heps hsize1 hsize2
  refine ⟨graphFromEdgeBool x, fun {inst} ↦ ?_⟩
  have hinst : inst = instDecidableRelAdjGraphFromEdgeBool x := Subsingleton.elim _ _; subst hinst
  refine ⟨editSlack_lt_one_imp G P d hη hV hT1,
    fun A hA B hB hAB ↦ densitySlack_lt_one_imp P d hη hV hsize1 hT2 hA hB hAB, ?_⟩
  convert c4Slack_avg_lt_imp G P d hε_out hη hη_bad hV hsize1 hT3

/-- Non-vacuity witness showing that all hypotheses of
`PaperLib.SimpleGraph.exists_modified_graph_isUniform_of_densityMatrix` are simultaneously
satisfiable on a non-trivial `2`-part partition whose two distinct parts are `ε_in`-uniform. -/
private theorem modified_graph_witness_satisfiable.{u} :
    ∃ (V : Type u) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (P : Finpartition (univ : Finset V))
      (d : Finset V → Finset V → ℝ) (ε_in ε_out η : ℝ),
      (∀ A ∈ P.parts, ∀ B ∈ P.parts, 0 ≤ d A B ∧ d A B ≤ 1) ∧
      (∀ A ∈ P.parts, ∀ B ∈ P.parts, d A B = d B A) ∧
      0 < ε_in ∧ 0 < ε_out ∧ 0 < η ∧ Nonempty V ∧ #P.parts = 2 ∧
      (∀ A ∈ P.parts, ∀ B ∈ P.parts, A ≠ B → G.IsUniform ε_in A B) ∧
      4 * (#P.parts : ℝ) ^ 2 * ε_in ≤ ε_out ^ 12 / 512 ∧
      (∀ A ∈ P.parts, 4 * (#P.parts : ℝ) / η ≤ (#A : ℝ)) ∧
      (∀ A ∈ P.parts, 4096 * (#P.parts : ℝ) ^ 2 / ε_out ^ 12 ≤ (#A : ℝ)) := by
  let V := ULift.{u} (Fin 16384) ⊕ ULift.{u} (Fin 16384); let A₀ : Finset V := univ.image Sum.inl
  have hA₀c : A₀ᶜ = univ.image Sum.inr := by ext ⟨x | x⟩ <;> simp [A₀]
  have hcard₁ : #A₀ = 16384 := by rw [card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj h),
    card_univ, Fintype.card_ulift, Fintype.card_fin]
  have hcard₂ : #A₀ᶜ = 16384 := by rw [hA₀c, card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj h),
    card_univ, Fintype.card_ulift, Fintype.card_fin]
  have hne₁ : ∅ ≠ A₀ := by rw [ne_comm, ← nonempty_iff_ne_empty, ← card_pos, hcard₁]; norm_num
  have hne₂ : ∅ ≠ A₀ᶜ := by rw [ne_comm, ← nonempty_iff_ne_empty, ← card_pos, hcard₂]; norm_num
  have hne : A₀ ≠ A₀ᶜ := fun h ↦ by
    have hm : Sum.inl ⟨0⟩ ∈ A₀ := mem_image_of_mem _ (mem_univ _); rw [h, hA₀c] at hm; simp at hm
  let P : Finpartition (univ : Finset V) := Finpartition.bipartition A₀
  have hparts : P.parts = {A₀, A₀ᶜ} := by simp [P, Finpartition.parts_bipartition, hne₁, hne₂]
  have hPcard : #P.parts = 2 := by rw [hparts, card_pair hne]
  refine ⟨V, inferInstance, inferInstance, ⊥, inferInstance, P, fun _ _ ↦ (1 / 2 : ℝ),
    1 / 32768, 1, 1, fun _ _ _ _ ↦ ⟨by norm_num, by norm_num⟩, fun _ _ _ _ ↦ rfl,
    by norm_num, by norm_num, by norm_num, ⟨Sum.inl ⟨0⟩⟩, hPcard, ?_, ?_, ?_, ?_⟩
  · intro A _ B _ _ s _ t _ _ _
    have hbot : ∀ X Y : Finset V, ((⊥ : SimpleGraph V).edgeDensity X Y : ℝ) = 0 :=
      fun X Y ↦ by simp [SimpleGraph.edgeDensity_def, SimpleGraph.interedges_def]
    simp [hbot]
  · rw [hPcard]; norm_num
  · intro A hA; rw [hparts, mem_insert, mem_singleton] at hA; rw [hPcard]
    rcases hA with rfl | rfl <;> [rw [hcard₁]; rw [hcard₂]] <;> norm_num
  · intro A hA; rw [hparts, mem_insert, mem_singleton] at hA; rw [hPcard]
    rcases hA with rfl | rfl <;> [rw [hcard₁]; rw [hcard₂]] <;> norm_num

end PaperLib.SimpleGraph
