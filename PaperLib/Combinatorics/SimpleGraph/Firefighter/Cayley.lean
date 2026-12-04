/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Firefighter.Bounds
public import PaperLib.GroupTheory.AsymptoticRigidity.GraphGrowth.CayleyBridge

import PaperLib.GroupTheory.Growth.Exponential
import PaperLib.Topology.GeodesicQuasiIsometry

/-!
# Firefighter Retainment and Lehner's Sub-Rate Non-Containment on Cayley Graphs

Cayley-graph specialization of Hartnell's firefighter containment problem and the
Martínez-Pedroza–Prytuła fire-retainment property on `SimpleGraph.mulCayley S`, proved
unconditionally under standard Lean axioms:

1. **Cayley specialization & vertex transitivity**: reduction of weak and strong fire retainment on
   `SimpleGraph.mulCayley S` to the identity basepoint `1 : G`, using basepoint invariance and
   submultiplicativity `Group.cayleyGrowth_add_le`.
2. **Generating-set invariance**: bi-Lipschitz equivalence between `SimpleGraph.mulCayley S₁` and
   `SimpleGraph.mulCayley S₂`, transfer of monotone and eventually-zero fire retainment, and
   generating-set invariance of `PaperLib.SimpleGraph.HasPolynomialRetainment d` (`0 ≤ d`) for
   `Group.IsFiniteSymmGenSet` and arbitrary finite generating sets.
3. **Lehner's sub-rate non-containment**: infiniteness from `1 < Group.cayleyGrowthRate S`, failure
   of `{f}`-fire containment for budgets bounded by `C * α ^ n` with
   `1 ≤ α < Group.cayleyGrowthRate S`, and subexponential and arbitrary-generating-set corollaries.
4. **Exponential fire spread**: quantitative exponential fire-spread lower bound
   `Real.exp (c * n) ≤ |F_n|` under exponential growth.
5. **Weak/strong retainment equivalence**: equivalence of weak and strong fire retainment under
   two-sided polynomial ball growth of order `d ≥ 0`, both for general connected locally finite
   graphs and for `SimpleGraph.mulCayley S`.
6. **Concrete Cayley witnesses**: strong `{1}`-fire retainment and `{0}`-non-containment on
   `SimpleGraph.mulCayley Group.intSymmGenSet`, and Lehner non-containment on
   `SimpleGraph.mulCayley Group.freeGroupFin2SymmGenSet` for
   `n ↦ Nat.floor ((3 / 2 : ℝ) ^ n)`.

## Main declarations

* `PaperLib.SimpleGraph.mulCayley_symmUnit_eq`,
  `PaperLib.SimpleGraph.mulCayley_hasFireRetainment_iff_at_one`,
  `PaperLib.SimpleGraph.mulCayley_hasFireRetainment_iff_at_one_of_closure_eq_top`,
  `PaperLib.SimpleGraph.mulCayley_hasStrongFireRetainment_iff_at_one`,
  `PaperLib.SimpleGraph.mulCayley_hasStrongFireRetainment_iff_at_one_of_closure_eq_top`.
* `PaperLib.SimpleGraph.exists_mulCayley_biLipschitz`,
  `PaperLib.SimpleGraph.hasFireRetainment_mulCayley_of_isFiniteSymmGenSet_monotone`,
  `PaperLib.SimpleGraph.hasFireRetainment_mulCayley_of_closure_eq_top_monotone`,
  `PaperLib.SimpleGraph.hasFireRetainment_mulCayley_of_isFiniteSymmGenSet_eventually_zero`,
  `PaperLib.SimpleGraph.hasFireRetainment_mulCayley_of_closure_eq_top_eventually_zero`,
  `PaperLib.SimpleGraph.hasPolynomialRetainment_mulCayley_iff_of_isFiniteSymmGenSet`,
  `PaperLib.SimpleGraph.hasPolynomialRetainment_mulCayley_iff_of_closure_eq_top`.
* `PaperLib.SimpleGraph.infinite_of_one_lt_cayleyGrowthRate`,
  `PaperLib.SimpleGraph.not_hasFireContainment_mulCayley_of_le_rpow`,
  `PaperLib.SimpleGraph.not_hasFireContainment_mulCayley_of_subexponential`,
  `PaperLib.SimpleGraph.not_hasFireContainment_mulCayley_of_closure_eq_top_of_le_rpow`,
  `PaperLib.SimpleGraph.not_hasFireContainment_mulCayley_of_closure_eq_top_of_subexponential`.
* `PaperLib.SimpleGraph.exists_fireBurnt_ncard_ge_exp_of_hasExponentialGrowthSet`,
  `PaperLib.SimpleGraph.exists_fireBurnt_ncard_ge_exp_of_hasExponentialGrowth`.
* `PaperLib.SimpleGraph.hasFireRetainment_iff_hasStrongFireRetainment_of_polynomial_order`
* `PaperLib.SimpleGraph.hasFireRetainment_iff_hasStrongFireRetainment_mulCayley_of_polynomial_order`
* `PaperLib.SimpleGraph.hasFireRetainment_iff_hasStrong_mulCayley_of_closure_eq_top_of_poly_order`.
* `PaperLib.SimpleGraph.hasStrongFireRetainment_one_mulCayley_intSymmGenSet`,
  `PaperLib.SimpleGraph.not_hasFireContainment_zero_mulCayley_intSymmGenSet`,
  `PaperLib.SimpleGraph.not_hasFireContainment_half_pow_freeGroup_fin_two`.

## References

* A. Bonato and R. J. Nowakowski, *The Game of Cops and Robbers on Graphs*, Student Mathematical
  Library, Vol. 61, American Mathematical Society, Providence, RI, 2011. DOI: `10.1090/stml/061`.
* R. Diestel, *Graph Theory*, Graduate Texts in Mathematics, Springer-Verlag, Berlin, 2017.
  DOI: `10.1007/978-3-662-53622-3`.
* S. Finbow, A. King, G. MacGillivray, and R. Rizzi, *The firefighter problem for graphs of maximum
  degree three*, Discrete Mathematics (2006). DOI: `10.1016/j.disc.2005.12.053`.
* M. Develin and S. G. Hartke, *Fire containment in grids of dimension three and higher*, Discrete
  Applied Mathematics (2007). DOI: `10.1016/j.dam.2007.06.002`.
* L. Cai and W. Wang, *The Surviving Rate of a Graph for the Firefighter Problem*, SIAM Journal on
  Discrete Mathematics (2009). DOI: `10.1137/070700395`.

## Tags

firefighter problem, Cayley graph, fire retainment, fire containment, exponential growth
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open Filter
open scoped Pointwise

/-! ### 1. Cayley Firefighter Specialization and Vertex Transitivity -/

section CayleySpecialization

variable {G : Type*} [Group G]

/-- Unital symmetrization `Group.symmUnit S` induces the same undirected Cayley graph as `S`. -/
theorem mulCayley_symmUnit_eq (S : Set G) :
    mulCayley (Group.symmUnit S) = mulCayley S := by
  rw [Group.symmUnit_def, mulCayley_union, mulCayley_union, mulCayley_inv,
    mulCayley_singleton_one, sup_bot_eq, sup_idem]

private lemma ballGrowth_mulCayley_eq_cayleyGrowth {S : Set G} (hS : Group.IsFiniteSymmGenSet S)
    (x : G) (n : ℕ) : ballGrowth (mulCayley S) x n = Group.cayleyGrowth S n := by
  rw [ballGrowth_def, ncard_vertexMetricBall_mulCayley hS.inv_eq_self hS.one_mem n x]

/-- For a finite symmetric generating set `S` containing `1`, `{f}`-fire retainment on
`SimpleGraph.mulCayley S` reduces to checking `Group.GrowthEquiv` against `Group.cayleyGrowth S`
at the single basepoint `1 : G`. -/
theorem mulCayley_hasFireRetainment_iff_at_one {S : Set G} (hS : Group.IsFiniteSymmGenSet S)
    (f : ℕ → ℕ) :
    HasFireRetainment (mulCayley S) f ↔
      ∀ F₀ : Set G, F₀.Finite →
        ∃ W : ℕ → Finset G, IsAllowedStrategy (mulCayley S) f F₀ W ∧
          Group.GrowthEquiv
            (subsetBallGrowth (mulCayley S) (fireNeverBurnt (mulCayley S) W F₀) 1)
            (Group.cayleyGrowth S) := by
  have hloc : (mulCayley S).LocallyFinite := locallyFiniteMulCayley hS.finite
  have hconn : (mulCayley S).Connected := hS.connected_mulCayley
  have hbg_eq : ∀ x₀ : G, ballGrowth (mulCayley S) x₀ = Group.cayleyGrowth S := fun x₀ ↦
    funext (ballGrowth_mulCayley_eq_cayleyGrowth hS x₀)
  rw [@hasFireRetainment_iff_of_locallyFinite _ _ hloc]
  refine ⟨fun h F₀ hF₀ ↦ ?_, fun h F₀ hF₀ ↦ ?_⟩
  · obtain ⟨W, hW, hgr⟩ := h F₀ hF₀
    exact ⟨W, hW, hbg_eq 1 ▸ hgr 1⟩
  · obtain ⟨W, hW, hgr1⟩ := h F₀ hF₀
    refine ⟨W, hW, fun x₀ ↦ ?_⟩
    exact (Connected.growthEquiv_subsetBallGrowth_iff hconn
      (fireNeverBurnt (mulCayley S) W F₀) 1 x₀).mp (by simpa only [hbg_eq 1] using hgr1)

/-- Arbitrary-generating-set reduction of `{f}`-fire retainment on `SimpleGraph.mulCayley S`
to `Group.GrowthEquiv` against `Group.cayleyGrowth (Group.symmUnit S)` at `1 : G`. -/
theorem mulCayley_hasFireRetainment_iff_at_one_of_closure_eq_top {S : Set G}
    (hfin : S.Finite) (hcl : Subgroup.closure S = ⊤) (f : ℕ → ℕ) :
    HasFireRetainment (mulCayley S) f ↔
      ∀ F₀ : Set G, F₀.Finite →
        ∃ W : ℕ → Finset G, IsAllowedStrategy (mulCayley S) f F₀ W ∧
          Group.GrowthEquiv
            (subsetBallGrowth (mulCayley S) (fireNeverBurnt (mulCayley S) W F₀) 1)
            (Group.cayleyGrowth (Group.symmUnit S)) := by
  rw [← mulCayley_symmUnit_eq S]
  exact mulCayley_hasFireRetainment_iff_at_one (Group.isFiniteSymmGenSet_symmUnit hfin hcl) f

/-- For a finite symmetric generating set `S` containing `1`, strong `{f}`-fire retainment on
`SimpleGraph.mulCayley S` reduces to retaining a positive fraction of `Group.cayleyGrowth S`
around the single basepoint `1 : G`. -/
theorem mulCayley_hasStrongFireRetainment_iff_at_one {S : Set G} (hS : Group.IsFiniteSymmGenSet S)
    (f : ℕ → ℕ) :
    HasStrongFireRetainment (mulCayley S) f ↔
      ∀ F₀ : Set G, F₀.Finite →
        ∃ W : ℕ → Finset G, IsAllowedStrategy (mulCayley S) f F₀ W ∧
          ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
            c * (Group.cayleyGrowth S n : ℝ) ≤
              (subsetBallGrowth (mulCayley S) (fireNeverBurnt (mulCayley S) W F₀) 1 n : ℝ) := by
  have hloc : (mulCayley S).LocallyFinite := locallyFiniteMulCayley hS.finite
  have hconn : (mulCayley S).Connected := hS.connected_mulCayley
  have hΔ := hasBoundedDegree_mulCayley hS.inv_eq_self hS.finite
  have hbg_eq : ∀ x₀ n, ballGrowth (mulCayley S) x₀ n = Group.cayleyGrowth S n :=
    ballGrowth_mulCayley_eq_cayleyGrowth hS
  rw [@hasStrongFireRetainment_iff_of_locallyFinite _ _ hloc]
  refine ⟨fun h F₀ hF₀ ↦ ?_, fun h F₀ hF₀ ↦ ?_⟩
  · obtain ⟨W, hW, hstr⟩ := h F₀ hF₀
    obtain ⟨c, hc, N, hN⟩ := hstr 1
    exact ⟨W, hW, c, hc, N, fun n hn ↦ by simpa only [hbg_eq 1 n] using hN n hn⟩
  · obtain ⟨W, hW, c, hc, N, hN⟩ := h F₀ hF₀
    refine ⟨W, hW, fun x₀ ↦ ?_⟩
    let D : ℕ := (mulCayley S).dist 1 x₀
    have hD_edist : (mulCayley S).edist 1 x₀ = (D : ℕ∞) := (hconn 1 x₀).coe_dist_eq_edist.symm
    have hvD_pos : (0 : ℝ) < (Group.cayleyGrowth S D : ℝ) := by
      exact_mod_cast Group.one_le_cayleyGrowth hS.finite hS.one_mem D
    refine ⟨c / (Group.cayleyGrowth S D : ℝ), div_pos hc hvD_pos, N + D, fun n hn ↦ ?_⟩
    have hND : N ≤ n - D := by omega
    have hn_eq : (n - D) + D = n := Nat.sub_add_cancel (by omega)
    have hball_sub :
        fireNeverBurnt (mulCayley S) W F₀ ∩ (mulCayley S).vertexMetricBall (n - D) 1 ⊆
          fireNeverBurnt (mulCayley S) W F₀ ∩ (mulCayley S).vertexMetricBall n x₀ := by
      rintro y ⟨hyU, hyB⟩
      refine ⟨hyU, mem_vertexMetricBall.mpr ?_⟩
      calc (mulCayley S).edist y x₀
          ≤ (mulCayley S).edist y 1 + (mulCayley S).edist 1 x₀ := (mulCayley S).edist_triangle
        _ ≤ ((n - D : ℕ) : ℕ∞) + (D : ℕ∞) := add_le_add (mem_vertexMetricBall.mp hyB) hD_edist.le
        _ = (n : ℕ∞) := by rw [← Nat.cast_add, hn_eq]
    have hsub_le : (subsetBallGrowth (mulCayley S) (fireNeverBurnt (mulCayley S) W F₀) 1
        (n - D) : ℝ) ≤
        (subsetBallGrowth (mulCayley S) (fireNeverBurnt (mulCayley S) W F₀) x₀ n : ℝ) := by
      rw [subsetBallGrowth_def, subsetBallGrowth_def]
      exact_mod_cast Set.ncard_le_ncard hball_sub
        ((hΔ.finite_vertexMetricBall n x₀).subset Set.inter_subset_right)
    have hsubmul : (Group.cayleyGrowth S n : ℝ) ≤
        (Group.cayleyGrowth S (n - D) : ℝ) * (Group.cayleyGrowth S D : ℝ) := by
      conv_lhs => rw [← hn_eq]
      exact_mod_cast Group.cayleyGrowth_add_le hS.finite (n - D) D
    have hfrac : (Group.cayleyGrowth S n : ℝ) / (Group.cayleyGrowth S D : ℝ) ≤
        (Group.cayleyGrowth S (n - D) : ℝ) := (div_le_iff₀ hvD_pos).mpr hsubmul
    rw [hbg_eq x₀ n]
    calc (c / (Group.cayleyGrowth S D : ℝ)) * (Group.cayleyGrowth S n : ℝ)
        = c * ((Group.cayleyGrowth S n : ℝ) / (Group.cayleyGrowth S D : ℝ)) := by ring
      _ ≤ c * (Group.cayleyGrowth S (n - D) : ℝ) := mul_le_mul_of_nonneg_left hfrac hc.le
      _ ≤ (subsetBallGrowth (mulCayley S) (fireNeverBurnt (mulCayley S) W F₀) 1
            (n - D) : ℝ) := hN (n - D) hND
      _ ≤ (subsetBallGrowth (mulCayley S) (fireNeverBurnt (mulCayley S) W F₀) x₀ n : ℝ) :=
          hsub_le

/-- Arbitrary-generating-set reduction of strong `{f}`-fire retainment on
`SimpleGraph.mulCayley S` to retaining a positive fraction of `Group.cayleyGrowth
(Group.symmUnit S)` around `1 : G`. -/
theorem mulCayley_hasStrongFireRetainment_iff_at_one_of_closure_eq_top {S : Set G}
    (hfin : S.Finite) (hcl : Subgroup.closure S = ⊤) (f : ℕ → ℕ) :
    HasStrongFireRetainment (mulCayley S) f ↔
      ∀ F₀ : Set G, F₀.Finite →
        ∃ W : ℕ → Finset G, IsAllowedStrategy (mulCayley S) f F₀ W ∧
          ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
            c * (Group.cayleyGrowth (Group.symmUnit S) n : ℝ) ≤
              (subsetBallGrowth (mulCayley S) (fireNeverBurnt (mulCayley S) W F₀) 1 n : ℝ) := by
  rw [← mulCayley_symmUnit_eq S]
  exact mulCayley_hasStrongFireRetainment_iff_at_one
    (Group.isFiniteSymmGenSet_symmUnit hfin hcl) f

end CayleySpecialization

/-! ### 2. Generating-Set Invariance -/

section GeneratingSetInvariance

variable {G : Type*} [Group G]

/-- Any two finite symmetric generating sets `S₁, S₂` containing `1` yield bi-Lipschitz-equivalent
Cayley graph metrics on `G` via `id : G → G`. -/
theorem exists_mulCayley_biLipschitz {S₁ S₂ : Set G}
    (hS₁ : Group.IsFiniteSymmGenSet S₁) (hS₂ : Group.IsFiniteSymmGenSet S₂) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ x y : G,
      (mulCayley S₁).dist x y ≤ L * (mulCayley S₂).dist x y ∧
        (mulCayley S₂).dist x y ≤ L * (mulCayley S₁).dist x y := by
  obtain ⟨L, hL, hball⟩ := Group.exists_cayleyBall_subset_mul_of_isFiniteSymmGenSet hS₁ hS₂
  have hstep : ∀ {A B : Set G}, Group.IsFiniteSymmGenSet A → Group.IsFiniteSymmGenSet B →
      (∀ n : ℕ, Group.cayleyBall A n ⊆ Group.cayleyBall B (L * n)) →
        ∀ x y : G, (mulCayley B).dist x y ≤ L * (mulCayley A).dist x y := by
    intro A B hA hB hsub x y
    let d : ℕ := (mulCayley A).dist x y
    have hxyA : y ∈ (mulCayley A).vertexMetricBall d x := by
      rw [mem_vertexMetricBall, edist_comm, ← (hA.connected_mulCayley x y).coe_dist_eq_edist]
    rw [vertexMetricBall_mulCayley_eq hA.inv_eq_self hA.one_mem d x] at hxyA
    obtain ⟨g, hg, hgx⟩ := hxyA
    have hxyB : y ∈ (mulCayley B).vertexMetricBall (L * d) x := by
      rw [vertexMetricBall_mulCayley_eq hB.inv_eq_self hB.one_mem (L * d) x]
      exact ⟨g, hsub d hg, hgx⟩
    have hedB : (mulCayley B).edist x y ≤ ((L * d : ℕ) : ℕ∞) := by
      rw [edist_comm]; exact mem_vertexMetricBall.mp hxyB
    rw [← (hB.connected_mulCayley x y).coe_dist_eq_edist, ENat.natCast_le_natCast] at hedB
    exact hedB
  exact ⟨L, hL, fun x y ↦ ⟨hstep hS₂ hS₁ (fun n ↦ (hball n).2) x y,
    hstep hS₁ hS₂ (fun n ↦ (hball n).1) x y⟩⟩

/-- **Generating-set invariance for monotone fire retainment**: for finite symmetric generating sets
`S₁, S₂` containing `1`, there exist `L, K ≥ 1` such that for every monotone `f : ℕ → ℕ`,
`HasFireRetainment (mulCayley S₂) f` implies
`HasFireRetainment (mulCayley S₁) (fun n ↦ K * f (L * n))`. -/
theorem hasFireRetainment_mulCayley_of_isFiniteSymmGenSet_monotone {S₁ S₂ : Set G}
    (hS₁ : Group.IsFiniteSymmGenSet S₁) (hS₂ : Group.IsFiniteSymmGenSet S₂) :
    ∃ L K : ℕ, 1 ≤ L ∧ 1 ≤ K ∧ ∀ {f : ℕ → ℕ}, Monotone f →
      HasFireRetainment (mulCayley S₂) f →
        HasFireRetainment (mulCayley S₁) (fun n ↦ K * f (L * n)) := by
  obtain ⟨L, hL, hbilip⟩ := exists_mulCayley_biLipschitz hS₁ hS₂
  have hloc₁ : (mulCayley S₁).LocallyFinite := locallyFiniteMulCayley hS₁.finite
  have hloc₂ : (mulCayley S₂).LocallyFinite := locallyFiniteMulCayley hS₂.finite
  have hΔ₁ := hasBoundedDegree_mulCayley hS₁.inv_eq_self hS₁.finite
  let K : ℕ := L * (S₁.ncard + 1) ^ (L * (L - 1))
  have hK : 1 ≤ K :=
    Nat.mul_pos hL (Nat.one_le_pow (L * (L - 1)) (S₁.ncard + 1) (Nat.le_add_left 1 _))
  refine ⟨L, K, hL, hK, fun {f} hf hret ↦ ?_⟩
  exact HasFireRetainment.of_biLipschitz hS₁.connected_mulCayley hS₂.connected_mulCayley
    hΔ₁ (Equiv.refl G) hL hbilip hf hret

/-- Arbitrary-generating-set invariance for monotone fire retainment on `SimpleGraph.mulCayley`. -/
theorem hasFireRetainment_mulCayley_of_closure_eq_top_monotone {S₁ S₂ : Set G}
    (hfin₁ : S₁.Finite) (hcl₁ : Subgroup.closure S₁ = ⊤)
    (hfin₂ : S₂.Finite) (hcl₂ : Subgroup.closure S₂ = ⊤) :
    ∃ L K : ℕ, 1 ≤ L ∧ 1 ≤ K ∧ ∀ {f : ℕ → ℕ}, Monotone f →
      HasFireRetainment (mulCayley S₂) f →
        HasFireRetainment (mulCayley S₁) (fun n ↦ K * f (L * n)) := by
  obtain ⟨L, K, hL, hK, hmain⟩ := hasFireRetainment_mulCayley_of_isFiniteSymmGenSet_monotone
    (Group.isFiniteSymmGenSet_symmUnit hfin₁ hcl₁) (Group.isFiniteSymmGenSet_symmUnit hfin₂ hcl₂)
  refine ⟨L, K, hL, hK, fun {f} hf hret ↦ ?_⟩
  rw [← mulCayley_symmUnit_eq S₁]
  exact hmain hf (by rwa [mulCayley_symmUnit_eq S₂])

/-- Generating-set transfer of eventually-zero fire retainment to one-step fire retainment for
finite symmetric generating sets containing `1`. -/
theorem hasFireRetainment_mulCayley_of_isFiniteSymmGenSet_eventually_zero {S₁ S₂ : Set G}
    (hS₁ : Group.IsFiniteSymmGenSet S₁) (hS₂ : Group.IsFiniteSymmGenSet S₂)
    {f : ℕ → ℕ} (hf_ev : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → f n = 0)
    (hret : HasFireRetainment (mulCayley S₂) f) :
    ∃ M : ℕ, HasFireRetainment (mulCayley S₁) (fun n ↦ if n = 1 then M else 0) := by
  obtain ⟨L, hL, hbilip⟩ := exists_mulCayley_biLipschitz hS₁ hS₂
  have hloc₁ : (mulCayley S₁).LocallyFinite := locallyFiniteMulCayley hS₁.finite
  have hloc₂ : (mulCayley S₂).LocallyFinite := locallyFiniteMulCayley hS₂.finite
  have hΔ₁ := hasBoundedDegree_mulCayley hS₁.inv_eq_self hS₁.finite
  exact HasFireRetainment.of_biLipschitz_eventually_zero
    hS₁.connected_mulCayley hS₂.connected_mulCayley hΔ₁ (Equiv.refl G) hL hbilip hf_ev hret

/-- Arbitrary-generating-set transfer of eventually-zero fire retainment to one-step fire
retainment on `SimpleGraph.mulCayley`. -/
theorem hasFireRetainment_mulCayley_of_closure_eq_top_eventually_zero {S₁ S₂ : Set G}
    (hfin₁ : S₁.Finite) (hcl₁ : Subgroup.closure S₁ = ⊤)
    (hfin₂ : S₂.Finite) (hcl₂ : Subgroup.closure S₂ = ⊤)
    {f : ℕ → ℕ} (hf_ev : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → f n = 0)
    (hret : HasFireRetainment (mulCayley S₂) f) :
    ∃ M : ℕ, HasFireRetainment (mulCayley S₁) (fun n ↦ if n = 1 then M else 0) := by
  rw [← mulCayley_symmUnit_eq S₁]
  exact hasFireRetainment_mulCayley_of_isFiniteSymmGenSet_eventually_zero
    (Group.isFiniteSymmGenSet_symmUnit hfin₁ hcl₁) (Group.isFiniteSymmGenSet_symmUnit hfin₂ hcl₂)
    hf_ev (by rwa [mulCayley_symmUnit_eq S₂])

private lemma hasPolynomialRetainment_mulCayley_mp {S₁ S₂ : Set G}
    (hS₁ : Group.IsFiniteSymmGenSet S₁) (hS₂ : Group.IsFiniteSymmGenSet S₂)
    {d : ℝ} (hd : 0 ≤ d) (hret : HasPolynomialRetainment (mulCayley S₂) d) :
    HasPolynomialRetainment (mulCayley S₁) d := by
  obtain ⟨L, hL, hbilip⟩ := exists_mulCayley_biLipschitz hS₁ hS₂
  have hloc₁ : (mulCayley S₁).LocallyFinite := locallyFiniteMulCayley hS₁.finite
  have hloc₂ : (mulCayley S₂).LocallyFinite := locallyFiniteMulCayley hS₂.finite
  have hΔ₁ := hasBoundedDegree_mulCayley hS₁.inv_eq_self hS₁.finite
  exact HasPolynomialRetainment.of_biLipschitz
    hS₁.connected_mulCayley hS₂.connected_mulCayley hΔ₁ (Equiv.refl G) hL hbilip hd hret

/-- **Generating-set invariance of polynomial retainment (`0 ≤ d`)**: for finite symmetric
generating sets `S₁, S₂` containing `1`, `HasPolynomialRetainment (mulCayley S₁) d` holds if and
only if `HasPolynomialRetainment (mulCayley S₂) d` holds. -/
theorem hasPolynomialRetainment_mulCayley_iff_of_isFiniteSymmGenSet {S₁ S₂ : Set G}
    (hS₁ : Group.IsFiniteSymmGenSet S₁) (hS₂ : Group.IsFiniteSymmGenSet S₂)
    {d : ℝ} (hd : 0 ≤ d) :
    HasPolynomialRetainment (mulCayley S₁) d ↔ HasPolynomialRetainment (mulCayley S₂) d :=
  ⟨hasPolynomialRetainment_mulCayley_mp hS₂ hS₁ hd,
    hasPolynomialRetainment_mulCayley_mp hS₁ hS₂ hd⟩

/-- Arbitrary-generating-set invariance of `PaperLib.SimpleGraph.HasPolynomialRetainment d`
(`0 ≤ d`) on `SimpleGraph.mulCayley`. -/
theorem hasPolynomialRetainment_mulCayley_iff_of_closure_eq_top {S₁ S₂ : Set G}
    (hfin₁ : S₁.Finite) (hcl₁ : Subgroup.closure S₁ = ⊤)
    (hfin₂ : S₂.Finite) (hcl₂ : Subgroup.closure S₂ = ⊤) {d : ℝ} (hd : 0 ≤ d) :
    HasPolynomialRetainment (mulCayley S₁) d ↔ HasPolynomialRetainment (mulCayley S₂) d := by
  rw [← mulCayley_symmUnit_eq S₁, ← mulCayley_symmUnit_eq S₂]
  exact hasPolynomialRetainment_mulCayley_iff_of_isFiniteSymmGenSet
    (Group.isFiniteSymmGenSet_symmUnit hfin₁ hcl₁) (Group.isFiniteSymmGenSet_symmUnit hfin₂ hcl₂) hd

end GeneratingSetInvariance

/-! ### 3. Lehner's Sub-Rate Non-Containment Theorem -/

section LehnerSubRateNonContainment

variable {G : Type*} [Group G]

/-- Any group `G` admitting a finite subset `S` with `1 ∈ S` and exponential growth rate
`1 < Group.cayleyGrowthRate S` is infinite. -/
theorem infinite_of_one_lt_cayleyGrowthRate {S : Set G} (hfin : S.Finite) (h1 : (1 : G) ∈ S)
    (hlt : 1 < Group.cayleyGrowthRate S) : Infinite G := by
  by_contra hnot
  have : Finite G := not_infinite_iff_finite.mp hnot
  obtain ⟨n, hn1, hgt⟩ :=
    ((eventually_ge_atTop 1).and
      ((tendsto_pow_atTop_atTop_of_one_lt hlt).eventually
        (eventually_gt_atTop (Nat.card G : ℝ)))).exists
  have hle : (Group.cayleyGrowth S n : ℝ) ≤ (Nat.card G : ℝ) := by
    rw [Group.cayleyGrowth_def]
    exact_mod_cast (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq
      (Set.ncard_univ G)
  have hpow := Group.pow_cayleyGrowthRate_le hfin h1 hn1
  linarith

private lemma ncard_biUnion_finset_le {α β : Type*} (I : Finset α) (f : α → Set β)
    (hf : ∀ i ∈ I, (f i).Finite) :
    (⋃ i ∈ I, f i).ncard ≤ ∑ i ∈ I, (f i).ncard := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have huni : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by ext x; simp
    rw [huni, Finset.sum_insert ha]
    exact (Set.ncard_union_le (f a) _).trans
      (Nat.add_le_add_left (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) _)

private lemma sum_Icc_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, q ^ k ≤ q / (1 - q) := by
  have hmul : (1 - q) * ∑ k ∈ Finset.Icc 1 n, q ^ k = q - q ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), mul_add, ih]
      ring
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hle : (1 - q) * ∑ k ∈ Finset.Icc 1 n, q ^ k ≤ q := by
    rw [hmul]; linarith [pow_nonneg hq0 (n + 1)]
  exact (le_div_iff₀' h1q).mpr hle

private lemma exists_record_index_gt {v : ℕ → ℕ} {γ ω : ℝ} (hγ0 : 0 < γ) (hγω : γ < ω)
    (hpow : ∀ r : ℕ, 1 ≤ r → ω ^ r ≤ (v r : ℝ)) (M : ℕ) :
    ∃ rStar : ℕ, M < rStar ∧
      ∀ i : ℕ, i ≤ rStar → (v i : ℝ) / γ ^ i ≤ (v rStar : ℝ) / γ ^ rStar := by
  let a : ℕ → ℝ := fun r ↦ (v r : ℝ) / γ ^ r
  have h1ωγ : 1 < ω / γ := (one_lt_div hγ0).mpr hγω
  have ha_top : Tendsto a atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_ge_atTop 1 |>.mono fun r hr ↦ by
      dsimp only [a]
      rw [div_pow]
      exact div_le_div_of_nonneg_right (hpow r hr) (pow_nonneg hγ0.le r))
      (tendsto_pow_atTop_atTop_of_one_lt h1ωγ)
  have hne0 : (Finset.range (M + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨i₀, _, hi₀⟩ := (Finset.range (M + 1)).exists_max_image a hne0
  obtain ⟨r₁, _, hr₁_ge⟩ :=
    ((eventually_gt_atTop M).and ((tendsto_atTop.mp ha_top) (a i₀ + 1))).exists
  have hne1 : (Finset.range (r₁ + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨rStar, hrStar_mem, hrStar_max⟩ :=
    (Finset.range (r₁ + 1)).exists_max_image a hne1
  have hrStar_le : rStar ≤ r₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrStar_mem)
  have hM_lt : M < rStar := by
    by_contra! hle
    have h1 := hrStar_max r₁ (Finset.mem_range.mpr (Nat.lt_succ_self r₁))
    have h2 := hi₀ rStar (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    linarith
  exact ⟨rStar, hM_lt, fun i hi ↦ hrStar_max i (Finset.mem_range.mpr (by omega))⟩

private lemma lehner_ball_cover {S : Set G} (hS : Group.IsFiniteSymmGenSet S) {R₀ : ℕ}
    {W : ℕ → Finset G} {F_inf : Set G}
    (hF₀ : (mulCayley S).vertexMetricBall R₀ 1 ⊆ F_inf)
    (hF_inf : ∀ t : ℕ, fireBurnt (mulCayley S) W ((mulCayley S).vertexMetricBall R₀ 1) t ⊆ F_inf)
    (n : ℕ) :
    (mulCayley S).vertexMetricBall (R₀ + n) 1 \ F_inf ⊆
      ⋃ k ∈ Finset.Icc 1 n, ⋃ w ∈ W k, (mulCayley S).vertexMetricBall (n - k) w := by
  intro g ⟨hg_ball, hg_not⟩
  have hg_not₀ : g ∉ (mulCayley S).vertexMetricBall R₀ 1 := fun hmem ↦ hg_not (hF₀ hmem)
  obtain ⟨p, hp⟩ := (hS.connected_mulCayley 1 g).exists_walk_length_eq_dist
  have hed_eq : (mulCayley S).edist g 1 = (p.length : ℕ∞) := by
    rw [edist_comm, ← (hS.connected_mulCayley 1 g).coe_dist_eq_edist, hp]
  have hp_gt : R₀ < p.length := by
    by_contra! hle
    exact hg_not₀ (mem_vertexMetricBall.mpr (hed_eq ▸ Nat.cast_le.mpr hle))
  have hp_le : p.length ≤ R₀ + n := by
    have hed_le := mem_vertexMetricBall.mp hg_ball
    rw [hed_eq, ENat.natCast_le_natCast] at hed_le
    exact hed_le
  obtain ⟨w₀, hw₀, q, hqlen⟩ := exists_walk_suffix_of_length_le p (by omega : R₀ ≤ p.length)
  have hw₀_burnt : w₀ ∈ fireBurnt (mulCayley S) W ((mulCayley S).vertexMetricBall R₀ 1) 0 := by
    simpa only [fireBurnt_zero] using hw₀
  have hg_not_q : g ∉ fireBurnt (mulCayley S) W ((mulCayley S).vertexMetricBall R₀ 1)
      (0 + q.length) := fun hmem ↦ hg_not (hF_inf (0 + q.length) hmem)
  obtain ⟨j, _, hjq, hjprot⟩ := walk_getVert_mem_fireProtected hw₀_burnt q hg_not_q
  obtain ⟨k, hk1, hkj, hwk⟩ := mem_fireProtected_iff.mp hjprot
  simp only [Nat.zero_add] at hkj
  have hk_mem : k ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hk1, by omega⟩
  have hg_ball_w : g ∈ (mulCayley S).vertexMetricBall (n - k) (q.getVert j) := by
    rw [mem_vertexMetricBall, edist_comm]
    exact (edist_getVert_right_le q hjq).trans (Nat.cast_le.mpr (by omega))
  exact Set.mem_biUnion hk_mem (Set.mem_biUnion hwk hg_ball_w)

private lemma lehner_ball_ncard_bound {S : Set G} (hS : Group.IsFiniteSymmGenSet S) {R₀ : ℕ}
    {f : ℕ → ℕ} {C' α : ℝ} (hf' : ∀ n : ℕ, 1 ≤ n → (f n : ℝ) ≤ C' * α ^ n)
    {W : ℕ → Finset G}
    (hW : IsAllowedStrategy (mulCayley S) f ((mulCayley S).vertexMetricBall R₀ 1) W)
    (hfin : (fireTotalBurnt (mulCayley S) W ((mulCayley S).vertexMetricBall R₀ 1)).Finite)
    (n : ℕ) :
    (Group.cayleyGrowth S (R₀ + n) : ℝ) -
        ((fireTotalBurnt (mulCayley S) W ((mulCayley S).vertexMetricBall R₀ 1)).ncard : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 n, C' * α ^ k * (Group.cayleyGrowth S (n - k) : ℝ) := by
  have hΔ := hasBoundedDegree_mulCayley hS.inv_eq_self hS.finite
  let F₀ : Set G := (mulCayley S).vertexMetricBall R₀ 1
  let F_inf : Set G := fireTotalBurnt (mulCayley S) W F₀
  have hcov := lehner_ball_cover hS (fun x hx ↦ fireBurnt_subset_fireTotalBurnt _ W F₀ 0 hx)
    (fun t x hx ↦ fireBurnt_subset_fireTotalBurnt _ W F₀ t hx) n
  have hfin_rhs : (⋃ k ∈ Finset.Icc 1 n, ⋃ w ∈ W k,
      (mulCayley S).vertexMetricBall (n - k) w).Finite :=
    (Finset.Icc 1 n).finite_toSet.biUnion fun k _ ↦
      (W k).finite_toSet.biUnion fun w _ ↦ hΔ.finite_vertexMetricBall (n - k) w
  have hnc_rhs : (⋃ k ∈ Finset.Icc 1 n, ⋃ w ∈ W k,
      (mulCayley S).vertexMetricBall (n - k) w).ncard ≤
      ∑ k ∈ Finset.Icc 1 n, (W k).card * Group.cayleyGrowth S (n - k) := by
    refine (ncard_biUnion_finset_le _ _ fun k _ ↦
      (W k).finite_toSet.biUnion fun w _ ↦ hΔ.finite_vertexMetricBall (n - k) w).trans ?_
    refine Finset.sum_le_sum fun k _ ↦ ?_
    refine (ncard_biUnion_finset_le (W k) _ fun w _ ↦
      hΔ.finite_vertexMetricBall (n - k) w).trans_eq ?_
    have hpt : ∀ w ∈ W k,
        ((mulCayley S).vertexMetricBall (n - k) w).ncard = Group.cayleyGrowth S (n - k) :=
      fun w _ ↦ ncard_vertexMetricBall_mulCayley hS.inv_eq_self hS.one_mem (n - k) w
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul]
  have hsplit : ((mulCayley S).vertexMetricBall (R₀ + n) 1).ncard ≤
      ((mulCayley S).vertexMetricBall (R₀ + n) 1 \ F_inf).ncard + F_inf.ncard := by
    refine (Set.ncard_le_ncard (fun x hx ↦ ?_)
      (((hΔ.finite_vertexMetricBall (R₀ + n) 1).sdiff).union hfin)).trans
      (Set.ncard_union_le _ _)
    by_cases hxF : x ∈ F_inf
    · exact Or.inr hxF
    · exact Or.inl ⟨hx, hxF⟩
  have hnat : Group.cayleyGrowth S (R₀ + n) ≤
      (∑ k ∈ Finset.Icc 1 n, (W k).card * Group.cayleyGrowth S (n - k)) + F_inf.ncard := by
    rw [← ncard_vertexMetricBall_mulCayley hS.inv_eq_self hS.one_mem (R₀ + n) 1]
    exact hsplit.trans (Nat.add_le_add_right
      ((Set.ncard_le_ncard hcov hfin_rhs).trans hnc_rhs) _)
  have hreal : (Group.cayleyGrowth S (R₀ + n) : ℝ) - (F_inf.ncard : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 n, ((W k).card : ℝ) * (Group.cayleyGrowth S (n - k) : ℝ) := by
    have hcast : ((Group.cayleyGrowth S (R₀ + n) : ℝ)) ≤
        (∑ k ∈ Finset.Icc 1 n, ((W k).card : ℝ) * (Group.cayleyGrowth S (n - k) : ℝ)) +
          (F_inf.ncard : ℝ) := by exact_mod_cast hnat
    linarith
  refine hreal.trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hW_le : ((W k).card : ℝ) ≤ C' * α ^ k :=
    (by exact_mod_cast hW.1 k hk1 : ((W k).card : ℝ) ≤ (f k : ℝ)).trans (hf' k hk1)
  exact mul_le_mul_of_nonneg_right hW_le (Nat.cast_nonneg _)

/-- **Lehner's sub-rate non-containment theorem**: if `S` is a finite symmetric generating set
containing `1`, `0 < C`, `1 ≤ α < Group.cayleyGrowthRate S`, and `(f n : ℝ) ≤ C * α ^ n` for all
`n ≥ N₀`, then `SimpleGraph.mulCayley S` does not satisfy `{f}`-fire containment. -/
theorem not_hasFireContainment_mulCayley_of_le_rpow {S : Set G} (hS : Group.IsFiniteSymmGenSet S)
    {C α : ℝ} (hC : 0 < C) (hα1 : 1 ≤ α) (hαω : α < Group.cayleyGrowthRate S)
    {f : ℕ → ℕ} {N₀ : ℕ} (hf : ∀ n : ℕ, N₀ ≤ n → (f n : ℝ) ≤ C * α ^ n) :
    ¬ HasFireContainment (mulCayley S) f := by
  classical
  let ω : ℝ := Group.cayleyGrowthRate S
  let γ : ℝ := (α + ω) / 2
  have hαγ : α < γ := by dsimp [γ]; linarith
  have hγω : γ < ω := by dsimp [γ]; linarith
  have hγ1 : 1 < γ := hα1.trans_lt hαγ
  have hγ0 : 0 < γ := zero_lt_one.trans hγ1
  have hω1 : 1 < ω := hγ1.trans hγω
  let M_sup : ℕ := (Finset.Icc 1 N₀).sup f
  let C' : ℝ := max C (M_sup : ℝ)
  have hC' : 0 < C' := hC.trans_le (le_max_left C _)
  have hf' : ∀ n : ℕ, 1 ≤ n → (f n : ℝ) ≤ C' * α ^ n := fun n hn1 ↦ by
    by_cases hnN : N₀ ≤ n
    · exact (hf n hnN).trans (mul_le_mul_of_nonneg_right (le_max_left C _) (by positivity))
    · have hfn_le : (f n : ℝ) ≤ (M_sup : ℝ) := by
        exact_mod_cast Finset.le_sup (f := f) (Finset.mem_Icc.mpr ⟨hn1, by omega⟩)
      have h1pow : 1 ≤ α ^ n := one_le_pow₀ hα1
      calc (f n : ℝ) ≤ (M_sup : ℝ) := hfn_le
        _ ≤ C' := le_max_right _ _
        _ = C' * 1 := (mul_one C').symm
        _ ≤ C' * α ^ n := mul_le_mul_of_nonneg_left h1pow hC'.le
  obtain ⟨R₀, hR₀_ge⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hγ1).eventually
    (eventually_ge_atTop (2 * (C' * α / (γ - α))))).exists
  have hR₀_inv : C' * α / (γ - α) * (γ ^ R₀)⁻¹ ≤ 1 / 2 := by
    have hpow_pos : 0 < γ ^ R₀ := pow_pos hγ0 R₀
    rw [← div_eq_mul_inv, div_le_div_iff₀ hpow_pos two_pos]
    linarith
  have hΔ := hasBoundedDegree_mulCayley hS.inv_eq_self hS.finite
  let F₀ : Set G := (mulCayley S).vertexMetricBall R₀ 1
  have hF₀_fin : F₀.Finite := hΔ.finite_vertexMetricBall R₀ 1
  intro hcont
  obtain ⟨W, hW, hfin⟩ := (hasFireContainment_iff.mp hcont) F₀ hF₀_fin
  let F_inf : Set G := fireTotalBurnt (mulCayley S) W F₀
  obtain ⟨M₀, hM₀⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hω1).eventually
    (eventually_gt_atTop (2 * (F_inf.ncard : ℝ)))).exists
  obtain ⟨rStar, hrStar_gt, hrStar_rec⟩ := exists_record_index_gt hγ0 hγω
    (fun r hr ↦ Group.pow_cayleyGrowthRate_le hS.finite hS.one_mem hr) (max R₀ M₀)
  have hrStar_gt_R₀ : R₀ < rStar := (le_max_left R₀ M₀).trans_lt hrStar_gt
  have hrStar_ge_M₀ : M₀ ≤ rStar := ((le_max_right R₀ M₀).trans_lt hrStar_gt).le
  let n : ℕ := rStar - R₀
  have hRn : R₀ + n = rStar := by omega
  have hrec_term : ∀ k ∈ Finset.Icc 1 n,
      (Group.cayleyGrowth S (n - k) : ℝ) ≤
        (Group.cayleyGrowth S rStar : ℝ) * (γ ^ R₀)⁻¹ * (γ ^ k)⁻¹ := fun k hk ↦ by
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hr := hrStar_rec (n - k) (by omega)
    have hpow_nk : 0 < γ ^ (n - k) := pow_pos hγ0 (n - k)
    have hpow_eq : γ ^ rStar = γ ^ R₀ * γ ^ k * γ ^ (n - k) := by
      rw [← pow_add, ← pow_add, show R₀ + k + (n - k) = rStar by omega]
    calc (Group.cayleyGrowth S (n - k) : ℝ)
        = ((Group.cayleyGrowth S (n - k) : ℝ) / γ ^ (n - k)) * γ ^ (n - k) := by
          field_simp [hpow_nk.ne']
      _ ≤ ((Group.cayleyGrowth S rStar : ℝ) / γ ^ rStar) * γ ^ (n - k) :=
          mul_le_mul_of_nonneg_right hr hpow_nk.le
      _ = (Group.cayleyGrowth S rStar : ℝ) * (γ ^ R₀)⁻¹ * (γ ^ k)⁻¹ := by
          rw [hpow_eq]; field_simp [(pow_pos hγ0 R₀).ne', (pow_pos hγ0 k).ne', hpow_nk.ne']
  have hsum_le : (Group.cayleyGrowth S rStar : ℝ) - (F_inf.ncard : ℝ) ≤
      (1 / 2 : ℝ) * (Group.cayleyGrowth S rStar : ℝ) := by
    have hbase := lehner_ball_ncard_bound hS hf' hW hfin n
    rw [hRn] at hbase
    have hsum1 : ∑ k ∈ Finset.Icc 1 n, C' * α ^ k * (Group.cayleyGrowth S (n - k) : ℝ) ≤
        C' * (γ ^ R₀)⁻¹ * (Group.cayleyGrowth S rStar : ℝ) *
          ∑ k ∈ Finset.Icc 1 n, (α / γ) ^ k := by
      calc ∑ k ∈ Finset.Icc 1 n, C' * α ^ k * (Group.cayleyGrowth S (n - k) : ℝ)
          ≤ ∑ k ∈ Finset.Icc 1 n,
              C' * α ^ k * ((Group.cayleyGrowth S rStar : ℝ) * (γ ^ R₀)⁻¹ * (γ ^ k)⁻¹) :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hrec_term k hk) (by positivity)
        _ = C' * (γ ^ R₀)⁻¹ * (Group.cayleyGrowth S rStar : ℝ) *
              ∑ k ∈ Finset.Icc 1 n, (α / γ) ^ k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [div_pow]; ring
    have hgeom :=
      sum_Icc_pow_le (show 0 ≤ α / γ by positivity) ((div_lt_one hγ0).mpr hαγ) n
    have hq_eq : (α / γ) / (1 - α / γ) = α / (γ - α) := by field_simp [hγ0.ne']
    rw [hq_eq] at hgeom
    calc (Group.cayleyGrowth S rStar : ℝ) - (F_inf.ncard : ℝ)
        ≤ C' * (γ ^ R₀)⁻¹ * (Group.cayleyGrowth S rStar : ℝ) * (α / (γ - α)) :=
          hbase.trans (hsum1.trans (mul_le_mul_of_nonneg_left hgeom (by positivity)))
      _ = (C' * α / (γ - α) * (γ ^ R₀)⁻¹) * (Group.cayleyGrowth S rStar : ℝ) := by ring
      _ ≤ (1 / 2 : ℝ) * (Group.cayleyGrowth S rStar : ℝ) :=
          mul_le_mul_of_nonneg_right hR₀_inv (Nat.cast_nonneg _)
  have hlow : 2 * (F_inf.ncard : ℝ) < (Group.cayleyGrowth S rStar : ℝ) :=
    hM₀.trans_le ((pow_le_pow_right₀ hω1.le hrStar_ge_M₀).trans
      (Group.pow_cayleyGrowthRate_le hS.finite hS.one_mem (Nat.one_le_of_lt hrStar_gt_R₀)))
  linarith

/-- On a Cayley graph `SimpleGraph.mulCayley S` of exponential growth
(`1 < Group.cayleyGrowthRate S`), no subexponential budget `f` satisfies `{f}`-fire containment.
-/
theorem not_hasFireContainment_mulCayley_of_subexponential {S : Set G}
    (hS : Group.IsFiniteSymmGenSet S) (hrate : 1 < Group.cayleyGrowthRate S) {f : ℕ → ℕ}
    (hsub : ∀ α : ℝ, 1 < α → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (f n : ℝ) ≤ C * α ^ n) :
    ¬ HasFireContainment (mulCayley S) f := by
  let α : ℝ := (1 + Group.cayleyGrowthRate S) / 2
  have hα1 : 1 < α := by dsimp [α]; linarith
  have hαω : α < Group.cayleyGrowthRate S := by dsimp [α]; linarith
  obtain ⟨C, hC, N₀, hN₀⟩ := hsub α hα1
  exact not_hasFireContainment_mulCayley_of_le_rpow hS hC hα1.le hαω hN₀

/-- Arbitrary-generating-set version of Lehner's sub-rate non-containment theorem for
`SimpleGraph.mulCayley S`. -/
theorem not_hasFireContainment_mulCayley_of_closure_eq_top_of_le_rpow {S : Set G}
    (hfin : S.Finite) (hcl : Subgroup.closure S = ⊤) {C α : ℝ} (hC : 0 < C) (hα1 : 1 ≤ α)
    (hαω : α < Group.cayleyGrowthRate (Group.symmUnit S)) {f : ℕ → ℕ} {N₀ : ℕ}
    (hf : ∀ n : ℕ, N₀ ≤ n → (f n : ℝ) ≤ C * α ^ n) :
    ¬ HasFireContainment (mulCayley S) f := by
  rw [← mulCayley_symmUnit_eq S]
  exact not_hasFireContainment_mulCayley_of_le_rpow
    (Group.isFiniteSymmGenSet_symmUnit hfin hcl) hC hα1 hαω hf

/-- Arbitrary-generating-set subexponential non-containment on `SimpleGraph.mulCayley S`. -/
theorem not_hasFireContainment_mulCayley_of_closure_eq_top_of_subexponential {S : Set G}
    (hfin : S.Finite) (hcl : Subgroup.closure S = ⊤)
    (hrate : 1 < Group.cayleyGrowthRate (Group.symmUnit S)) {f : ℕ → ℕ}
    (hsub : ∀ α : ℝ, 1 < α → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (f n : ℝ) ≤ C * α ^ n) :
    ¬ HasFireContainment (mulCayley S) f := by
  rw [← mulCayley_symmUnit_eq S]
  exact not_hasFireContainment_mulCayley_of_subexponential
    (Group.isFiniteSymmGenSet_symmUnit hfin hcl) hrate hsub

end LehnerSubRateNonContainment

/-! ### 4. Exponential Fire-Spread Corollary -/

section ExponentialFireSpread

variable {G : Type*} [Group G]

/-- **Exponential fire-spread corollary**: if `S` is a finite symmetric generating set containing
`1` with `1 < Group.cayleyGrowthRate S`, there exists `c > 0` such that any budget
`f(n) ≤ exp (c * n)` eventually admits a finite initial fire `F₀` forcing `exp (c * n) ≤ |F_n|`
at all times `n : ℕ`. -/
theorem exists_fireBurnt_ncard_ge_exp_of_hasExponentialGrowthSet {S : Set G}
    (hS : Group.IsFiniteSymmGenSet S) (hrate : 1 < Group.cayleyGrowthRate S) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : ℕ → ℕ,
      (∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → (f n : ℝ) ≤ Real.exp (c * n)) →
        ∃ F₀ : Set G, F₀.Finite ∧ ∀ W : ℕ → Finset G, IsAllowedStrategy (mulCayley S) f F₀ W →
          ∀ n : ℕ, Real.exp (c * n) ≤ ((fireBurnt (mulCayley S) W F₀ n).ncard : ℝ) := by
  have hinf : Infinite G := infinite_of_one_lt_cayleyGrowthRate hS.finite hS.one_mem hrate
  have hloc : (mulCayley S).LocallyFinite := locallyFiniteMulCayley hS.finite
  let ω : ℝ := Group.cayleyGrowthRate S
  let b : ℝ := Real.log ω / 2
  let c : ℝ := b / 2
  have hlogω : 0 < Real.log ω := Real.log_pos hrate
  have hc_pos : 0 < c := by dsimp [c, b]; positivity
  have hb_lt_log : b < Real.log ω := by dsimp [b]; linarith
  have hexp_b1 : 1 ≤ Real.exp b := Real.one_le_exp (by dsimp [b]; positivity)
  have hexp_bω : Real.exp b < ω :=
    (Real.exp_lt_exp.mpr hb_lt_log).trans_eq (Real.exp_log (zero_lt_one.trans hrate))
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (Real.log 2 / c)
  let K₁ : ℕ := max K₀ 1
  have hK₁_exp : 2 ≤ Real.exp (c * (K₁ : ℝ)) := by
    have h1 : Real.log 2 ≤ c * (K₁ : ℝ) := by
      calc Real.log 2 = c * (Real.log 2 / c) := by field_simp [hc_pos.ne']
        _ ≤ c * (K₀ : ℝ) := mul_le_mul_of_nonneg_left hK₀ hc_pos.le
        _ ≤ c * (K₁ : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast le_max_left K₀ 1) hc_pos.le
    simpa only [Real.exp_log two_pos] using Real.exp_le_exp.mpr h1
  refine ⟨c, hc_pos, fun f ⟨N₀, hN₀⟩ ↦ ?_⟩
  let N₁ : ℕ := max N₀ K₁
  let g : ℕ → ℕ := fun n ↦ max (f n) (Nat.ceil (Real.exp (b * n)))
  have hfg : ∀ n : ℕ, 1 ≤ n → f n ≤ g n := fun n _ ↦ le_max_left _ _
  have hnot_g : ¬ HasFireContainment (mulCayley S) g := by
    refine not_hasFireContainment_mulCayley_of_le_rpow hS two_pos hexp_b1 hexp_bω
      (N₀ := N₀) fun n hn ↦ ?_
    have hbn_nn : 0 ≤ b * (n : ℝ) := by dsimp [b]; positivity
    have hf_le_exp : (f n : ℝ) ≤ Real.exp (b * n) :=
      (hN₀ n hn).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (by dsimp [c]; linarith [show 0 ≤ b by dsimp [b]; positivity]) (Nat.cast_nonneg n)))
    have hf_le_ceil : f n ≤ Nat.ceil (Real.exp (b * n)) := by
      exact_mod_cast hf_le_exp.trans (Nat.le_ceil (Real.exp (b * n)))
    have hexp_bn : Real.exp (b * n) = Real.exp b ^ n := by rw [← Real.exp_nat_mul]; ring_nf
    dsimp only [g]; rw [max_eq_right hf_le_ceil, ← hexp_bn]
    linarith [Nat.ceil_lt_add_one (Real.exp_nonneg (b * n)), Real.one_le_exp hbn_nn]
  obtain ⟨F₀, hF₀, hM_le, hspread⟩ :=
    exists_large_fireBurnt_ncard_ge_of_not_hasFireContainment hfg hnot_g
      (Nat.ceil (Real.exp (c * N₁)))
  refine ⟨F₀, hF₀, fun W hW n ↦ ?_⟩
  have hbound : (F₀.ncard : ℝ) + ∑ k ∈ Finset.Icc 1 n, ((g k - f k + 1 : ℕ) : ℝ) ≤
      ((fireBurnt (mulCayley S) W F₀ n).ncard : ℝ) := by exact_mod_cast hspread W hW n
  by_cases hn : n ≤ N₁
  · have hexp_le : Real.exp (c * n) ≤ (F₀.ncard : ℝ) :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by exact_mod_cast hn : (n : ℝ) ≤ (N₁ : ℝ)) hc_pos.le)).trans
        ((Nat.le_ceil _).trans (by exact_mod_cast hM_le))
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, ((g k - f k + 1 : ℕ) : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    linarith
  · push Not at hn
    have hn1 : 1 ≤ n := (le_trans (by omega : 1 ≤ K₁) (le_max_right N₀ K₁)).trans hn.le
    have hterm_le : ((g n - f n + 1 : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 n, ((g k - f k + 1 : ℕ) : ℝ) :=
      Finset.single_le_sum (f := fun k ↦ ((g k - f k + 1 : ℕ) : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩)
    have hsub_cast : (g n : ℝ) - (f n : ℝ) ≤ ((g n - f n + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub (hfg n hn1)]; linarith
    have hg_ge : Real.exp (b * n) ≤ (g n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right (f n) (Nat.ceil (Real.exp (b * n))))
    have hexp_2c : 2 * Real.exp (c * n) ≤ Real.exp (b * n) := by
      have h2_le : 2 ≤ Real.exp (c * n) := hK₁_exp.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left
          (by exact_mod_cast (le_max_right N₀ K₁).trans hn.le) hc_pos.le))
      have hb_eq : Real.exp (b * n) = Real.exp (c * n) * Real.exp (c * n) := by
        rw [← Real.exp_add]; congr 1; dsimp [c]; ring
      rw [hb_eq]; nlinarith [Real.exp_pos (c * n)]
    have hf_le : (f n : ℝ) ≤ Real.exp (c * n) := hN₀ n ((le_max_left N₀ K₁).trans hn.le)
    linarith [show (0 : ℝ) ≤ (F₀.ncard : ℝ) from Nat.cast_nonneg _]

/-- Arbitrary-generating-set exponential fire-spread corollary for groups of exponential growth
(`[Group.HasExponentialGrowth G]`). -/
theorem exists_fireBurnt_ncard_ge_exp_of_hasExponentialGrowth [Group.HasExponentialGrowth G]
    {S : Set G} (hfin : S.Finite) (hcl : Subgroup.closure S = ⊤) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : ℕ → ℕ,
      (∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → (f n : ℝ) ≤ Real.exp (c * n)) →
        ∃ F₀ : Set G, F₀.Finite ∧ ∀ W : ℕ → Finset G, IsAllowedStrategy (mulCayley S) f F₀ W →
          ∀ n : ℕ, Real.exp (c * n) ≤ ((fireBurnt (mulCayley S) W F₀ n).ncard : ℝ) := by
  have hU := Group.isFiniteSymmGenSet_symmUnit hfin hcl
  have hexp : Group.HasExponentialGrowthSet (Group.symmUnit S) :=
    hU.hasExponentialGrowthSet_iff_hasExponentialGrowth.mpr inferInstance
  obtain ⟨c, hc, hmain⟩ := exists_fireBurnt_ncard_ge_exp_of_hasExponentialGrowthSet hU hexp.2.2
  refine ⟨c, hc, fun f hf ↦ ?_⟩
  simpa only [mulCayley_symmUnit_eq S] using hmain f hf

end ExponentialFireSpread

/-! ### 5. Equivalence of Weak and Strong Retainment Under Polynomial Order -/

section PolynomialWeakStrongEquivalence

private lemma twoSided_ballGrowth_all_pos {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (x₀ : V) {d c₁ c₂ : ℝ} (hd : 0 ≤ d) (hc₁ : 0 < c₁) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hgrowth : ∀ n : ℕ, n₀ ≤ n →
      c₁ * (n : ℝ) ^ d ≤ (ballGrowth G x₀ n : ℝ) ∧
        (ballGrowth G x₀ n : ℝ) ≤ c₂ * (n : ℝ) ^ d) :
    ∃ c₁' c₂' : ℝ, 0 < c₁' ∧ 0 < c₂' ∧ ∀ n : ℕ, 1 ≤ n →
      c₁' * (n : ℝ) ^ d ≤ (ballGrowth G x₀ n : ℝ) ∧
        (ballGrowth G x₀ n : ℝ) ≤ c₂' * (n : ℝ) ^ d := by
  have hn₀_pow : 1 ≤ (n₀ : ℝ) ^ d := Real.one_le_rpow (by exact_mod_cast hn₀) hd
  have hc₂ : 0 < c₂ := by
    have h0 := hgrowth n₀ le_rfl
    have hpow_pos : 0 < (n₀ : ℝ) ^ d := zero_lt_one.trans_le hn₀_pow
    exact pos_of_mul_pos_left (lt_of_lt_of_le (mul_pos hc₁ hpow_pos) (h0.1.trans h0.2)) hpow_pos.le
  refine ⟨min c₁ (1 / (n₀ : ℝ) ^ d), c₂ * (n₀ : ℝ) ^ d,
    lt_min hc₁ (by positivity), by positivity, fun n hn ↦ ⟨?_, ?_⟩⟩
  · by_cases hn_ge : n₀ ≤ n
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Real.rpow_nonneg (Nat.cast_nonneg n) d)).trans (hgrowth n hn_ge).1
    · have hle : (n : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast (show n ≤ n₀ by omega)
      have hpow_le := Real.rpow_le_rpow (Nat.cast_nonneg n) hle hd
      calc min c₁ (1 / (n₀ : ℝ) ^ d) * (n : ℝ) ^ d
          ≤ (1 / (n₀ : ℝ) ^ d) * (n : ℝ) ^ d :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg n) d)
        _ ≤ (1 / (n₀ : ℝ) ^ d) * (n₀ : ℝ) ^ d := mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = 1 := one_div_mul_cancel (by positivity)
        _ ≤ (ballGrowth G x₀ n : ℝ) := by exact_mod_cast one_le_ballGrowth G x₀ n
  · have hn_pow : 1 ≤ (n : ℝ) ^ d := Real.one_le_rpow (by exact_mod_cast hn) hd
    by_cases hn_ge : n₀ ≤ n
    · calc (ballGrowth G x₀ n : ℝ) ≤ c₂ * (n : ℝ) ^ d := (hgrowth n hn_ge).2
        _ = c₂ * 1 * (n : ℝ) ^ d := by ring
        _ ≤ c₂ * (n₀ : ℝ) ^ d * (n : ℝ) ^ d :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn₀_pow hc₂.le)
              (Real.rpow_nonneg (Nat.cast_nonneg n) d)
    · have hmono : (ballGrowth G x₀ n : ℝ) ≤ (ballGrowth G x₀ n₀ : ℝ) := by
        exact_mod_cast ballGrowth_mono G x₀ (by omega)
      calc (ballGrowth G x₀ n : ℝ) ≤ (ballGrowth G x₀ n₀ : ℝ) := hmono
        _ ≤ c₂ * (n₀ : ℝ) ^ d := (hgrowth n₀ le_rfl).2
        _ = c₂ * (n₀ : ℝ) ^ d * 1 := by ring
        _ ≤ c₂ * (n₀ : ℝ) ^ d * (n : ℝ) ^ d := mul_le_mul_of_nonneg_left hn_pow (by positivity)

/-- **Equivalence of weak and strong retainment under exact polynomial order**: if a connected
locally finite graph `G` has two-sided polynomial ball growth `c₁ n^d ≤ ballGrowth G x₀ n ≤ c₂ n^d`
for all `n ≥ n₀` (`0 ≤ d`, `0 < c₁`, `1 ≤ n₀`), then `HasFireRetainment G f` is equivalent to
`HasStrongFireRetainment G f` for every budget `f : ℕ → ℕ`. -/
theorem hasFireRetainment_iff_hasStrongFireRetainment_of_polynomial_order {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected) (x₀ : V) {d c₁ c₂ : ℝ}
    (hd : 0 ≤ d) (hc₁ : 0 < c₁) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hgrowth : ∀ n : ℕ, n₀ ≤ n →
      c₁ * (n : ℝ) ^ d ≤ (ballGrowth G x₀ n : ℝ) ∧
        (ballGrowth G x₀ n : ℝ) ≤ c₂ * (n : ℝ) ^ d)
    (f : ℕ → ℕ) :
    HasFireRetainment G f ↔ HasStrongFireRetainment G f := by
  refine ⟨fun hret ↦ ?_, HasStrongFireRetainment.hasFireRetainment⟩
  obtain ⟨c₁', c₂', hc₁', hc₂', hbounds⟩ := twoSided_ballGrowth_all_pos x₀ hd hc₁ hn₀ hgrowth
  rw [hasStrongFireRetainment_iff_of_locallyFinite]
  intro F₀ hF₀
  obtain ⟨W, hW, hgr⟩ := (hasFireRetainment_iff_of_locallyFinite.mp hret) F₀ hF₀
  let U : Set V := fireNeverBurnt G W F₀
  obtain ⟨C, hC1, hC_le⟩ := Group.growthLe_iff.mp (Group.growthEquiv_iff.mp (hgr x₀)).2
  let c₀ : ℝ := c₁' / (c₂' * (C : ℝ) * (2 * (C : ℝ)) ^ d)
  have hc₀_pos : 0 < c₀ := by positivity
  have hbase : ∀ r : ℕ, C ≤ r → c₀ * (ballGrowth G x₀ r : ℝ) ≤ (subsetBallGrowth G U x₀ r : ℝ) :=
    fun r hr ↦ by
      let m : ℕ := r / C
      have hm1 : 1 ≤ m := Nat.div_pos hr hC1
      have hCm_le : C * m ≤ r := Nat.mul_div_le r C
      have hr_le : r ≤ m * (2 * C) := by
        have hlt := Nat.lt_mul_div_succ r hC1
        calc r ≤ C * (m + 1) := hlt.le
          _ ≤ C * (2 * m) := Nat.mul_le_mul_left C (by omega)
          _ = m * (2 * C) := by ring
      have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC1
      have hr_div_le : (r : ℝ) / (2 * (C : ℝ)) ≤ (m : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        exact_mod_cast hr_le
      have hpow_le : ((r : ℝ) / (2 * (C : ℝ))) ^ d ≤ (m : ℝ) ^ d :=
        Real.rpow_le_rpow (by positivity) hr_div_le hd
      have hpow_div : ((r : ℝ) / (2 * (C : ℝ))) ^ d = (r : ℝ) ^ d / (2 * (C : ℝ)) ^ d :=
        Real.div_rpow (Nat.cast_nonneg r) (by positivity) d
      have hball_m : (ballGrowth G x₀ m : ℝ) ≤ (C : ℝ) * (subsetBallGrowth G U x₀ (C * m) : ℝ) :=
        by exact_mod_cast hC_le m hm1
      have hmono_U : (subsetBallGrowth G U x₀ (C * m) : ℝ) ≤ (subsetBallGrowth G U x₀ r : ℝ) :=
        by exact_mod_cast subsetBallGrowth_mono G U x₀ hCm_le
      have hlow_m : c₁' * (m : ℝ) ^ d ≤ (ballGrowth G x₀ m : ℝ) := (hbounds m hm1).1
      have hup_r : (ballGrowth G x₀ r : ℝ) ≤ c₂' * (r : ℝ) ^ d :=
        (hbounds r (hC1.trans hr)).2
      calc c₀ * (ballGrowth G x₀ r : ℝ)
          ≤ c₀ * (c₂' * (r : ℝ) ^ d) := mul_le_mul_of_nonneg_left hup_r hc₀_pos.le
        _ = (c₁' / (C : ℝ)) * ((r : ℝ) ^ d / (2 * (C : ℝ)) ^ d) := by
            dsimp [c₀]; field_simp [hc₂'.ne', hC_pos.ne']
        _ ≤ (c₁' / (C : ℝ)) * (m : ℝ) ^ d := by
            rw [← hpow_div]; exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (c₁' * (m : ℝ) ^ d) / (C : ℝ) := by ring
        _ ≤ (ballGrowth G x₀ m : ℝ) / (C : ℝ) := div_le_div_of_nonneg_right hlow_m hC_pos.le
        _ ≤ (subsetBallGrowth G U x₀ (C * m) : ℝ) := (div_le_iff₀' hC_pos).mpr hball_m
        _ ≤ (subsetBallGrowth G U x₀ r : ℝ) := hmono_U
  refine ⟨W, hW, fun y₀ ↦ ?_⟩
  let D : ℕ := G.dist x₀ y₀
  have hD_edist : G.edist x₀ y₀ = (D : ℕ∞) := (hconn x₀ y₀).coe_dist_eq_edist.symm
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ d := Real.rpow_pos_of_pos (by norm_num) d
  refine ⟨c₀ * c₁' / (c₂' * (4 : ℝ) ^ d), by positivity, max (C + D) (max (2 * D) 1),
      fun n hn ↦ ?_⟩
  have hn_CD : C + D ≤ n := (le_max_left _ _).trans hn
  have hn_2D : 2 * D ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hsub_C : C ≤ n - D := by omega
  have hsub_1 : 1 ≤ n - D := hC1.trans hsub_C
  have hball_U_sub : U ∩ G.vertexMetricBall (n - D) x₀ ⊆ U ∩ G.vertexMetricBall n y₀ := by
    rintro z ⟨hzU, hzB⟩; refine ⟨hzU, mem_vertexMetricBall.mpr ?_⟩
    calc G.edist z y₀ ≤ G.edist z x₀ + G.edist x₀ y₀ := G.edist_triangle
      _ ≤ ((n - D : ℕ) : ℕ∞) + (D : ℕ∞) := add_le_add (mem_vertexMetricBall.mp hzB) hD_edist.le
      _ = (n : ℕ∞) := by rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
  have hball_y_sub : G.vertexMetricBall n y₀ ⊆ G.vertexMetricBall (n + D) x₀ := fun z hz ↦ by
    rw [mem_vertexMetricBall] at hz ⊢
    calc G.edist z x₀ ≤ G.edist z y₀ + G.edist y₀ x₀ := G.edist_triangle
      _ ≤ (n : ℕ∞) + (D : ℕ∞) := by
          rw [G.edist_comm (u := y₀) (v := x₀)]; exact add_le_add hz hD_edist.le
      _ = ((n + D : ℕ) : ℕ∞) := by push_cast; rfl
  have hU_mono : (subsetBallGrowth G U x₀ (n - D) : ℝ) ≤ (subsetBallGrowth G U y₀ n : ℝ) := by
    rw [subsetBallGrowth_def, subsetBallGrowth_def]
    exact_mod_cast Set.ncard_le_ncard hball_U_sub ((G.finite_edist_le y₀ n).subset fun z hz ↦ by
      have hzB := hz.2; rw [mem_vertexMetricBall, G.edist_comm] at hzB; exact hzB)
  have hG_mono : (ballGrowth G y₀ n : ℝ) ≤ (ballGrowth G x₀ (n + D) : ℝ) := by
    rw [ballGrowth_def, ballGrowth_def]
    have heq : G.vertexMetricBall (n + D) x₀ = {z : V | G.edist x₀ z ≤ ((n + D : ℕ) : ℕ∞)} := by
      ext z; simp [mem_vertexMetricBall, edist_comm]
    exact_mod_cast Set.ncard_le_ncard hball_y_sub (heq ▸ G.finite_edist_le x₀ (n + D))
  have hpow_4 : ((n + D : ℕ) : ℝ) ^ d ≤ (4 : ℝ) ^ d * ((n - D : ℕ) : ℝ) ^ d := by
    rw [← Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast (by omega : n + D ≤ 4 * (n - D))) hd
  have hby_x : (ballGrowth G y₀ n : ℝ) ≤
      (c₂' * (4 : ℝ) ^ d / c₁') * (ballGrowth G x₀ (n - D) : ℝ) := by
    calc (ballGrowth G y₀ n : ℝ) ≤ (ballGrowth G x₀ (n + D) : ℝ) := hG_mono
      _ ≤ c₂' * ((n + D : ℕ) : ℝ) ^ d := (hbounds (n + D) (by omega)).2
      _ ≤ c₂' * ((4 : ℝ) ^ d * ((n - D : ℕ) : ℝ) ^ d) := mul_le_mul_of_nonneg_left hpow_4 hc₂'.le
      _ = (c₂' * (4 : ℝ) ^ d / c₁') * (c₁' * ((n - D : ℕ) : ℝ) ^ d) := by field_simp [hc₁'.ne']
      _ ≤ (c₂' * (4 : ℝ) ^ d / c₁') * (ballGrowth G x₀ (n - D) : ℝ) :=
          mul_le_mul_of_nonneg_left (hbounds (n - D) hsub_1).1 (by positivity)
  calc (c₀ * c₁' / (c₂' * (4 : ℝ) ^ d)) * (ballGrowth G y₀ n : ℝ)
      ≤ (c₀ * c₁' / (c₂' * (4 : ℝ) ^ d)) *
          ((c₂' * (4 : ℝ) ^ d / c₁') * (ballGrowth G x₀ (n - D) : ℝ)) :=
        mul_le_mul_of_nonneg_left hby_x (by positivity)
    _ = c₀ * (ballGrowth G x₀ (n - D) : ℝ) := by field_simp [hc₁'.ne', hc₂'.ne', h4pos.ne']
    _ ≤ (subsetBallGrowth G U x₀ (n - D) : ℝ) := hbase (n - D) hsub_C
    _ ≤ (subsetBallGrowth G U y₀ n : ℝ) := hU_mono

/-- Specialization of
`PaperLib.SimpleGraph.hasFireRetainment_iff_hasStrongFireRetainment_of_polynomial_order` to
Cayley graphs `SimpleGraph.mulCayley S` (`hS : Group.IsFiniteSymmGenSet S`). -/
theorem hasFireRetainment_iff_hasStrongFireRetainment_mulCayley_of_polynomial_order {G : Type*}
    [Group G] {S : Set G} (hS : Group.IsFiniteSymmGenSet S) {d c₁ c₂ : ℝ} (hd : 0 ≤ d)
    (hc₁ : 0 < c₁) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hgrowth : ∀ n : ℕ, n₀ ≤ n →
      c₁ * (n : ℝ) ^ d ≤ (Group.cayleyGrowth S n : ℝ) ∧
        (Group.cayleyGrowth S n : ℝ) ≤ c₂ * (n : ℝ) ^ d)
    (f : ℕ → ℕ) :
    HasFireRetainment (mulCayley S) f ↔ HasStrongFireRetainment (mulCayley S) f := by
  have hloc : (mulCayley S).LocallyFinite := locallyFiniteMulCayley hS.finite
  refine hasFireRetainment_iff_hasStrongFireRetainment_of_polynomial_order
    hS.connected_mulCayley 1 (c₂ := c₂) hd hc₁ hn₀ (fun n hn ↦ ?_) f
  simpa only [ballGrowth_mulCayley_eq_cayleyGrowth hS 1 n] using hgrowth n hn

/-- Arbitrary-generating-set specialization of
`PaperLib.SimpleGraph.hasFireRetainment_iff_hasStrongFireRetainment_of_polynomial_order` to
Cayley graphs `SimpleGraph.mulCayley S`. -/
theorem hasFireRetainment_iff_hasStrong_mulCayley_of_closure_eq_top_of_poly_order
    {G : Type*} [Group G] {S : Set G} (hfin : S.Finite) (hcl : Subgroup.closure S = ⊤)
    {d c₁ c₂ : ℝ} (hd : 0 ≤ d) (hc₁ : 0 < c₁) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hgrowth : ∀ n : ℕ, n₀ ≤ n →
      c₁ * (n : ℝ) ^ d ≤ (Group.cayleyGrowth (Group.symmUnit S) n : ℝ) ∧
        (Group.cayleyGrowth (Group.symmUnit S) n : ℝ) ≤ c₂ * (n : ℝ) ^ d)
    (f : ℕ → ℕ) :
    HasFireRetainment (mulCayley S) f ↔ HasStrongFireRetainment (mulCayley S) f := by
  rw [← mulCayley_symmUnit_eq S]
  exact hasFireRetainment_iff_hasStrongFireRetainment_mulCayley_of_polynomial_order
    (Group.isFiniteSymmGenSet_symmUnit hfin hcl) hd hc₁ hn₀ hgrowth f

end PolynomialWeakStrongEquivalence

/-! ### 6. Concrete Cayley Witnesses -/

section ConcreteCayleyWitnesses

private def mulCayleyIntIso : mulCayley Group.intSymmGenSet ≃g intLineGraph where
  toFun := Multiplicative.toAdd
  invFun := Multiplicative.ofAdd
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    change intLineGraph.Adj a.toAdd b.toAdd ↔ (mulCayley Group.intSymmGenSet).Adj a b
    rw [intLineGraph_adj, mulCayley_adj, Group.mem_intSymmGenSet_iff,
      Group.mem_intSymmGenSet_iff, abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
    have hmem : ∀ x y : Multiplicative ℤ, x ≠ y →
        (x⁻¹ * y = Multiplicative.ofAdd 1 ∨
          x⁻¹ * y = Multiplicative.ofAdd (-1) ∨ x⁻¹ * y = 1) →
        x.toAdd - y.toAdd = 1 ∨ x.toAdd - y.toAdd = -1 := fun x y hne h ↦ by
      have hne' : x.toAdd ≠ y.toAdd := fun heq ↦ hne (Multiplicative.toAdd.injective heq)
      rcases h with h1 | h1 | h1 <;>
        [have := congrArg Multiplicative.toAdd h1;
         have := congrArg Multiplicative.toAdd h1;
         have := congrArg Multiplicative.toAdd h1] <;> simp at this <;> omega
    refine ⟨fun h ↦ ⟨fun heq ↦ by subst heq; simp at h, Or.inl ?_⟩,
      fun ⟨hne, h⟩ ↦ h.elim (hmem a b hne) fun h' ↦
        (hmem b a hne.symm h').elim (fun e ↦ Or.inr (by omega)) (fun e ↦ Or.inl (by omega))⟩
    have hto : a⁻¹ * b = Multiplicative.ofAdd (b.toAdd - a.toAdd) :=
      Multiplicative.toAdd.injective (by simp; omega)
    rcases h with h1 | h1
    · right; left; rw [hto]; congr 1; omega
    · left; rw [hto]; congr 1; omega

private lemma iso_fireProtected_map {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (W_strat : ℕ → Finset V) (n : ℕ) :
    fireProtected (fun k ↦ (W_strat k).map e.toEquiv.toEmbedding) n =
      e '' fireProtected W_strat n := by
  ext y
  simp only [mem_fireProtected_iff, Set.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨k, hk1, hkn, x, hxk, rfl⟩
    exact ⟨x, ⟨k, hk1, hkn, hxk⟩, rfl⟩
  · rintro ⟨x, ⟨k, hk1, hkn, hxk⟩, rfl⟩
    exact ⟨k, hk1, hkn, x, hxk, rfl⟩

private lemma iso_fireBurnt_map {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (W_strat : ℕ → Finset V) (F₀ : Set V) (n : ℕ) :
    fireBurnt G' (fun k ↦ (W_strat k).map e.toEquiv.toEmbedding) (e '' F₀) n =
      e '' fireBurnt G W_strat F₀ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fireBurnt_succ, fireBurnt_succ, ih, ← Iso.image_outerVertexBoundary e,
      iso_fireProtected_map, ← Set.image_sdiff e.injective, ← Set.image_union]

private lemma iso_strategy_transport {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {f : ℕ → ℕ} {F₀' : Set W} {W_strat : ℕ → Finset V}
    (hW : IsAllowedStrategy G f (e.symm '' F₀') W_strat) :
    let W' : ℕ → Finset W := fun k ↦ (W_strat k).map e.toEquiv.toEmbedding
    IsAllowedStrategy G' f F₀' W' ∧
      fireTotalBurnt G' W' F₀' = e '' fireTotalBurnt G W_strat (e.symm '' F₀') ∧
      fireNeverBurnt G' W' F₀' = e '' fireNeverBurnt G W_strat (e.symm '' F₀') := by
  let W' : ℕ → Finset W := fun k ↦ (W_strat k).map e.toEquiv.toEmbedding
  have himg_F₀ : e '' (e.symm '' F₀') = F₀' := by
    ext y; simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨z, hz, hzx⟩, hzy⟩ ↦ by simpa [← hzx, ← hzy] using hz,
      fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
  have hW' : IsAllowedStrategy G' f F₀' W' := by
    refine isAllowedStrategy_iff.mpr ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
    · simpa [W', Finset.card_map] using hW.1 n hn
    · rw [← himg_F₀, iso_fireBurnt_map]
      have hWcoe : (W' n : Set W) = e '' (W_strat n : Set V) := by ext y; simp [W']
      rw [hWcoe]
      exact (Set.disjoint_image_iff e.injective).mpr (hW.2 n hn)
  have htot : fireTotalBurnt G' W' F₀' = e '' fireTotalBurnt G W_strat (e.symm '' F₀') := by
    rw [fireTotalBurnt_def, fireTotalBurnt_def, Set.image_iUnion]
    exact Set.iUnion_congr fun n ↦
      by simpa only [himg_F₀] using iso_fireBurnt_map e W_strat (e.symm '' F₀') n
  have hU : fireNeverBurnt G' W' F₀' = e '' fireNeverBurnt G W_strat (e.symm '' F₀') := by
    rw [fireNeverBurnt_def, fireNeverBurnt_def, Set.image_compl_eq e.bijective, htot]
  exact ⟨hW', htot, hU⟩

private lemma iso_hasFireContainment {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {f : ℕ → ℕ} (h : HasFireContainment G f) : HasFireContainment G' f := by
  rw [hasFireContainment_iff] at h ⊢
  intro F₀' hF₀'
  obtain ⟨W_strat, hW, hfin⟩ := h (e.symm '' F₀') (hF₀'.image e.symm)
  obtain ⟨hW', htot, -⟩ := iso_strategy_transport e hW
  exact ⟨_, hW', htot ▸ hfin.image e⟩

private lemma iso_hasStrongFireRetainment {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {f : ℕ → ℕ} (h : HasStrongFireRetainment G f) :
    HasStrongFireRetainment G' f := by
  obtain ⟨⟨hloc⟩, hstr_all⟩ := hasStrongFireRetainment_iff.mp h
  have hloc' : G'.LocallyFinite := fun y ↦ by
    let _ := hloc (e.symm y)
    refine Fintype.ofEquiv (G.neighborSet (e.symm y))
      { toFun := fun x ↦ ⟨e x.1, by simpa only [mem_neighborSet, ← e.map_adj_iff,
            RelIso.apply_symm_apply] using x.2⟩
        invFun := fun z ↦ ⟨e.symm z.1, by simpa only [mem_neighborSet,
            ← e.symm.map_adj_iff] using z.2⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun z ↦ Subtype.ext (e.apply_symm_apply z.1) }
  refine hasStrongFireRetainment_iff.mpr ⟨⟨hloc'⟩, fun F₀' hF₀' ↦ ?_⟩
  obtain ⟨W_strat, hW, hstr⟩ := hstr_all (e.symm '' F₀') (hF₀'.image e.symm)
  obtain ⟨hW', -, hU_eq⟩ := iso_strategy_transport e hW
  refine ⟨_, hW', fun y₀ ↦ ?_⟩
  obtain ⟨c, hc, N, hN⟩ := hstr (e.symm y₀)
  refine ⟨c, hc, N, fun n hn ↦ ?_⟩
  rw [hU_eq, ← e.apply_symm_apply y₀, Iso.subsetBallGrowth_eq e, Iso.ballGrowth_eq e]
  exact hN n hn

/-- Positive witness: `SimpleGraph.mulCayley Group.intSymmGenSet` satisfies strong `{1}`-fire
retainment. -/
theorem hasStrongFireRetainment_one_mulCayley_intSymmGenSet :
    HasStrongFireRetainment (mulCayley Group.intSymmGenSet) (fun _ ↦ 1) :=
  iso_hasStrongFireRetainment mulCayleyIntIso.symm hasStrongFireRetainment_one_intLineGraph

/-- Negative witness: `SimpleGraph.mulCayley Group.intSymmGenSet` fails `{0}`-fire containment. -/
theorem not_hasFireContainment_zero_mulCayley_intSymmGenSet :
    ¬ HasFireContainment (mulCayley Group.intSymmGenSet) (fun _ ↦ 0) := fun hcont ↦
  not_hasFireContainment_zero_intLineGraph (iso_hasFireContainment mulCayleyIntIso hcont)

/-- Concrete exponential witness via Lehner's theorem: `SimpleGraph.mulCayley
Group.freeGroupFin2SymmGenSet` fails `{n ↦ Nat.floor ((3 / 2 : ℝ) ^ n)}`-fire containment. -/
theorem not_hasFireContainment_half_pow_freeGroup_fin_two :
    ¬ HasFireContainment (mulCayley Group.freeGroupFin2SymmGenSet)
      (fun n ↦ Nat.floor ((3 / 2 : ℝ) ^ n)) := by
  have hgrowth_eq : ∀ n : ℕ,
      Group.cayleyGrowth Group.freeGroupFin2SymmGenSet n =
        Group.wordGrowth (FreeGroup.stdGenFinset (Fin 2)) n := fun n ↦ by
    rw [Group.cayleyGrowth_def, Group.wordGrowth_def, Group.freeGroupFin2SymmGenSet_def,
      FreeGroup.coe_stdGenFinset, Nat.card_coe_set_eq]
  have hrate_eq :
      Group.cayleyGrowthRate Group.freeGroupFin2SymmGenSet =
        Group.growthRate (FreeGroup.stdGenFinset (Fin 2)) := by
    simp only [Group.cayleyGrowthRate_def, Group.growthRate_def, hgrowth_eq]
  have hrate_val : Group.cayleyGrowthRate Group.freeGroupFin2SymmGenSet = 3 := by
    rw [hrate_eq, FreeGroup.growthRate_stdGenFinset (by decide : 1 ≤ Fintype.card (Fin 2))]
    norm_num
  refine not_hasFireContainment_mulCayley_of_le_rpow
    Group.isFiniteSymmGenSet_freeGroupFin2SymmGenSet one_pos (by norm_num : (1 : ℝ) ≤ 3 / 2)
    (by rw [hrate_val]; norm_num) (N₀ := 0) fun n _ ↦ ?_
  simpa only [one_mul] using Nat.floor_le (by positivity : 0 ≤ (3 / 2 : ℝ) ^ n)

end ConcreteCayleyWitnesses

end PaperLib.SimpleGraph
