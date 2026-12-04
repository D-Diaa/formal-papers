/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Probability.Percolation.Isoperimetry

import PaperLib.Probability.Percolation.CorrelationInequality
import PaperLib.Probability.Percolation.PhaseDichotomy
import PaperLib.Probability.Percolation.SubcriticalDecay

/-!
# Boundary-Touch Lower Bounds, Subcritical Obstructions, and Integer-Lattice Isoperimetry

Building on `PaperLib.Probability.Percolation.Isoperimetry` and
`PaperLib.Combinatorics.Grid.IntLattice`, this module develops structural properties of
`SimpleGraph.HasTouchLowerBound` and exact set-isoperimetric / boundary-touch dichotomies on the
$d$-dimensional integer lattices `SimpleGraph.intLatticeGraph d` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **General touch-lower-bound structure**:
   - `PaperLib.Probability.Percolation.hasTouchLowerBound_mono`: monotonicity of
     `SimpleGraph.HasTouchLowerBound` in the bond density parameter $q \in [0, 1]$ on countable
     locally finite graphs via stochastic monotonicity of Bernoulli product measures.
   - `PaperLib.Probability.Percolation.hasTouchLowerBound_of_bddAbove_setIsoperimetricProfile`:
     uniform boundedness of `SimpleGraph.setIsoperimetricProfile` implies `HasTouchLowerBound q`
     for every $q \in [0, 1]$.
   - `PaperLib.Probability.Percolation.not_hasTouchLowerBound_of_forall_bondTheta_eq_zero` and
     `PaperLib.Probability.Percolation.not_hasTouchLowerBound_of_lt_bondCritProb`: on countable
     locally finite graphs with unbounded `setIsoperimetricProfile`, vanishing of `bondTheta` (in
     particular, every subcritical regime $q < p_c^{\mathrm{bond}}(G, v_0)$ when connected)
     refutes `HasTouchLowerBound q`.
2. **Integer-lattice set isoperimetry and dimensional dichotomy**:
   - `PaperLib.Probability.Percolation.le_setIsoperimetricProfile_intLatticeGraph_intLInfBall` and
     `PaperLib.Probability.Percolation.le_setIsoperimetricProfile_intLatticeGraph_two_box`: exact
     $2 (2 m + 1)^{d - 1}$ lower bound on the set-isoperimetric profile of $\ell_\infty$ boxes
     `intLInfBall c m` in $\mathbb{Z}^d$ for every $d \ge 1$.
   - `PaperLib.Probability.Percolation.setIsoperimetricProfile_intLatticeGraph_one_le`,
     `PaperLib.Probability.Percolation.setIsoperimetricProfile_intLatticeGraph_one_eq_two`, and
     `PaperLib.Probability.Percolation.hasTouchLowerBound_intLatticeGraph_one_forall`: in
     dimension $d = 1$, every finite nonempty set has set-isoperimetric profile $2$, so
     `HasTouchLowerBound q` holds for every $q \in [0, 1]$.
   - `PaperLib.Probability.Percolation.not_hasTouchLowerBound_intLatticeGraph_of_lt_bondCritProb`,
     `PaperLib.Probability.Percolation.not_hasTouchLowerBound_intLatticeGraph_of_lt_inv`,
     `PaperLib.Probability.Percolation.not_hasTouchLowerBound_intLatticeGraph_zero`, and
     `PaperLib.Probability.Percolation.not_hasTouchLowerBound_intLatticeGraph_two_zero`: for every
     $d \ge 2$, `HasTouchLowerBound q` fails throughout the subcritical regime
     $q < p_c^{\mathrm{bond}}(\mathbb{Z}^d, x)$ (and in particular for $q < 1/(2d - 1)$ and
     $q = 0$).
-/

namespace PaperLib.Probability.Percolation

open _root_.SimpleGraph Combinatorics.Grid MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### General structural properties of `HasTouchLowerBound` -/

section GeneralTouchLowerBound

variable {V : Type*}

/-- On a countable locally finite graph, `SimpleGraph.HasTouchLowerBound` is monotone in the
bond density parameter `q : unitInterval`. -/
public theorem hasTouchLowerBound_mono [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
    {p q : unitInterval} (hpq : p ≤ q) (h : G.HasTouchLowerBound p) :
    G.HasTouchLowerBound q := by
  intro ε hε
  obtain ⟨c, hc, hbound⟩ := h ε hε
  refine ⟨c, hc, fun S hS t ht hle ↦ (hbound S hS t ht hle).trans ?_⟩
  rw [G.bondMeasure_def p, G.bondMeasure_def q]
  exact bernoulliHomMeasure_real_mono_of_isUpperSet hpq
    (G.isUpperSet_bondTouches_ge hS t) (G.measurableSet_bondTouches_ge hS t)

/-- If `G.setIsoperimetricProfile` is uniformly bounded above on finite subsets of `V`, then
`G.HasTouchLowerBound q` holds for every bond density `q : unitInterval`. -/
public theorem hasTouchLowerBound_of_bddAbove_setIsoperimetricProfile (G : SimpleGraph V)
    (hbdd : ∃ M : ℕ, ∀ S : Set V, S.Finite → G.setIsoperimetricProfile S ≤ M)
    (q : unitInterval) : G.HasTouchLowerBound q := by
  obtain ⟨M, hM⟩ := hbdd
  intro ε _
  refine ⟨1 / ((M : ℝ) + 1), by positivity, fun S hS t ht hle ↦ ?_⟩
  exfalso
  have hSM : (G.setIsoperimetricProfile S : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM S hS
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hdiv : (1 : ℝ) / ((M : ℝ) + 1) * (M : ℝ) < 1 := by
    rw [one_div, inv_mul_lt_iff₀ (by positivity)]
    linarith
  have hlt : (t : ℝ) < 1 :=
    hle.trans_lt ((mul_le_mul_of_nonneg_left hSM (by positivity)).trans_lt hdiv)
  linarith

/-- On a countable locally finite graph with unbounded `SimpleGraph.setIsoperimetricProfile`,
vanishing of `SimpleGraph.bondTheta q v` at every vertex `v : V` refutes
`SimpleGraph.HasTouchLowerBound q`. -/
public theorem not_hasTouchLowerBound_of_forall_bondTheta_eq_zero [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite]
    (hunb : ∀ M : ℕ, ∃ S : Set V, S.Finite ∧ M ≤ G.setIsoperimetricProfile S)
    {q : unitInterval} (hθ : ∀ v : V, G.bondTheta q v = 0) :
    ¬ G.HasTouchLowerBound q := by
  intro h
  obtain ⟨c, hc, hbound⟩ := h (1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨S, hS, hM⟩ := hunb ⌈(1 : ℝ) / c⌉₊
  have h1le : ((1 : ℕ) : ℝ) ≤ c * (G.setIsoperimetricProfile S : ℝ) := by
    have hceil : (1 : ℝ) / c ≤ (⌈(1 : ℝ) / c⌉₊ : ℝ) := Nat.le_ceil _
    have hM' : (⌈(1 : ℝ) / c⌉₊ : ℝ) ≤ (G.setIsoperimetricProfile S : ℝ) := by exact_mod_cast hM
    have hmul : 1 ≤ c * (⌈(1 : ℝ) / c⌉₊ : ℝ) := by
      have := mul_le_mul_of_nonneg_left hceil hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    calc
      ((1 : ℕ) : ℝ) = 1 := by simp
      _ ≤ c * (⌈(1 : ℝ) / c⌉₊ : ℝ) := hmul
      _ ≤ c * (G.setIsoperimetricProfile S : ℝ) := mul_le_mul_of_nonneg_left hM' hc.le
  have hprob := hbound S hS 1 le_rfl h1le
  have hsub : {ω : G.edgeSet → Bool | 1 ≤ G.bondTouches ω S} ⊆
      ⋃ v : V, G.bondInfClusterEvent v := by
    intro ω hω
    obtain ⟨e, he⟩ := (Set.ncard_pos (G.finite_bondTouchEdges_of_finite ω hS)).mp
      (lt_of_lt_of_le Nat.zero_lt_one hω)
    obtain ⟨_, _, _, v, _, _, hinf⟩ := he
    exact Set.mem_iUnion.mpr ⟨v, G.bondInfInCompl_implies_bondCluster_infinite hinf⟩
  have hnull : ∀ v : V, G.bondMeasure q (G.bondInfClusterEvent v) = 0 := fun v ↦ by
    have hreal : (G.bondMeasure q).real (G.bondInfClusterEvent v) = 0 := by
      simpa [G.bondTheta_def] using hθ v
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal
  have hzero : (G.bondMeasure q).real {ω | 1 ≤ G.bondTouches ω S} = 0 := by
    rw [measureReal_def, measure_mono_null hsub (measure_iUnion_null hnull), ENNReal.toReal_zero]
  linarith [show (1 - 1 / 2 : ℝ) ^ 1 = 1 / 2 by norm_num]

/-- On a connected countable locally finite graph with unbounded
`SimpleGraph.setIsoperimetricProfile`, every subcritical density `q < G.bondCritProb v₀` fails
`SimpleGraph.HasTouchLowerBound q`. -/
public theorem not_hasTouchLowerBound_of_lt_bondCritProb [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected)
    (hunb : ∀ M : ℕ, ∃ S : Set V, S.Finite ∧ M ≤ G.setIsoperimetricProfile S)
    (v₀ : V) {q : unitInterval} (hq : (q : ℝ) < G.bondCritProb v₀) :
    ¬ G.HasTouchLowerBound q := by
  refine not_hasTouchLowerBound_of_forall_bondTheta_eq_zero G hunb fun v ↦ ?_
  have hglob : G.bondMeasure q G.bondGlobalInfEvent = 0 :=
    G.bondMeasure_bondGlobalInfEvent_eq_zero_of_lt_bondCritProb hconn hq
  have hsub : G.bondInfClusterEvent v ⊆ G.bondGlobalInfEvent := fun _ hv ↦ ⟨v, hv⟩
  rw [G.bondTheta_def, measureReal_def, measure_mono_null hsub hglob, ENNReal.toReal_zero]

end GeneralTouchLowerBound

/-! ### Integer-lattice set isoperimetry and dimensional boundary-touch dichotomy -/

section IntLatticeIsoperimetry

private lemma intLatticeGraph_adj_step_add {d : ℕ} (x : Fin d → ℤ) (i₀ : Fin d) (k : ℤ) :
    (intLatticeGraph d).Adj (x + intAxisPoint d i₀ k) (x + intAxisPoint d i₀ (k + 1)) := by
  rw [intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_def, add_sub_add_left_eq_sub,
    show intAxisPoint d i₀ k - intAxisPoint d i₀ (k + 1) = -intAxisPoint d i₀ 1 by
      ext j; simp only [Pi.sub_apply, Pi.neg_apply, intAxisPoint_apply]; split_ifs <;> ring,
    intL1Norm_neg, intL1Norm_intAxisPoint]
  rfl

private lemma intLatticeGraph_adj_step_sub {d : ℕ} (x : Fin d → ℤ) (i₀ : Fin d) (k : ℤ) :
    (intLatticeGraph d).Adj (x - intAxisPoint d i₀ k) (x - intAxisPoint d i₀ (k + 1)) := by
  rw [intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_def, sub_sub_sub_cancel_left,
    show intAxisPoint d i₀ (k + 1) - intAxisPoint d i₀ k = intAxisPoint d i₀ 1 by
      ext j; simp only [Pi.sub_apply, intAxisPoint_apply]; split_ifs <;> ring,
    intL1Norm_intAxisPoint]
  rfl

/-- Exact exponential-in-dimension lower bound on the set-isoperimetric profile of any
$\ell_\infty$ box `intLInfBall c m` in $\mathbb{Z}^d$ ($d \ge 1$):
$2 (2 m + 1)^{d - 1} \le \Phi_{\mathbb{Z}^d}(B_m^\infty(c))$. -/
public theorem le_setIsoperimetricProfile_intLatticeGraph_intLInfBall {d : ℕ} (hd : 1 ≤ d)
    (c : Fin d → ℤ) (m : ℕ) :
    2 * (2 * m + 1) ^ (d - 1) ≤ (intLatticeGraph d).setIsoperimetricProfile
      ((intLInfBall c m : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) := by
  classical
  let i₀ : Fin d := ⟨0, hd⟩
  let slice : Fin d → Finset ℤ := fun j ↦
    if j = i₀ then {c i₀} else Finset.Icc (c j - (m : ℤ)) (c j + (m : ℤ))
  let F : Finset (Fin d → ℤ) := Fintype.piFinset slice
  have hFcard : F.card = (2 * m + 1) ^ (d - 1) := by
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hi₀ : (slice i₀).card = 1 := by simp [slice]
    have hprod : ∏ j ∈ Finset.univ.erase i₀, (slice j).card =
        ∏ _j ∈ Finset.univ.erase i₀, (2 * m + 1) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      simp only [slice, hne, ↓reduceIte, Int.card_Icc]
      omega
    rw [hi₀, one_mul, hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin]
  refine (intLatticeGraph d).le_setIsoperimetricProfile (Finset.finite_toSet _) fun W hW hBW ↦ ?_
  let step : (Fin d → ℤ) → Bool → ℕ → Fin d → ℤ := fun x b k ↦
    if b then x + intAxisPoint d i₀ (k : ℤ) else x - intAxisPoint d i₀ (k : ℤ)
  have hex : ∀ x ∈ F, ∀ b : Bool,
      ∃ k : ℕ, step x b k ∈ W ∧ step x b (k + 1) ∉ W := fun x hx b ↦ by
    have hx_mem : x ∈ intLInfBall c m := by
      rw [Fintype.mem_piFinset] at hx
      rw [mem_intLInfBall, intLInfDist_le_iff]
      intro j
      have hxj := hx j
      by_cases hj : j = i₀
      · subst hj
        simp only [slice, ↓reduceIte, Finset.mem_singleton] at hxj
        simp [hxj]
      · simp only [slice, hj, ↓reduceIte, Finset.mem_Icc] at hxj
        omega
    have hxW : step x b 0 ∈ W := by
      simpa [step] using hBW hx_mem
    have hnot_all : ∃ n : ℕ, step x b n ∉ W := by
      by_contra! hall
      have hinj : Function.Injective (step x b) := fun a₁ a₂ hab ↦ by
        have h0 := congrFun hab i₀
        cases b <;> simp only [step, ↓reduceIte, Bool.false_eq_true, Pi.add_apply,
          Pi.sub_apply, intAxisPoint_apply_self] at h0 <;> omega
      exact (Set.infinite_range_of_injective hinj) (hW.subset fun _ ⟨n, hn⟩ ↦ hn ▸ hall n)
    let n₀ := Nat.find hnot_all
    have hn₀ : step x b n₀ ∉ W := Nat.find_spec hnot_all
    have hn₀_pos : 0 < n₀ := Nat.pos_of_ne_zero fun h0 ↦ hn₀ (h0 ▸ hxW)
    refine ⟨n₀ - 1, ?_, ?_⟩
    · by_contra hnot
      exact Nat.find_min hnot_all (Nat.sub_lt hn₀_pos Nat.zero_lt_one) hnot
    · rwa [Nat.sub_add_cancel hn₀_pos]
  let idx : Finset ((Fin d → ℤ) × Bool) := F ×ˢ Finset.univ
  have hidx_card : idx.card = 2 * (2 * m + 1) ^ (d - 1) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, hFcard, mul_comm]
  let kFun : (Fin d → ℤ) × Bool → ℕ := fun p ↦
    if hp : p.1 ∈ F then Nat.find (hex p.1 hp p.2) else 0
  have hkFun : ∀ p ∈ idx, step p.1 p.2 (kFun p) ∈ W ∧ step p.1 p.2 (kFun p + 1) ∉ W := by
    rintro ⟨x, b⟩ hp
    have hx : x ∈ F := (Finset.mem_product.mp hp).1
    simp only [kFun, hx, ↓reduceDIte]
    exact Nat.find_spec (hex x hx b)
  let f : (Fin d → ℤ) × Bool → Sym2 (Fin d → ℤ) := fun p ↦
    s(step p.1 p.2 (kFun p), step p.1 p.2 (kFun p + 1))
  have hf_sub : ((idx.image f : Finset (Sym2 (Fin d → ℤ))) : Set (Sym2 (Fin d → ℤ))) ⊆
      (intLatticeGraph d).edgeBoundarySet W := by
    rintro _ he
    rw [Finset.mem_coe, Finset.mem_image] at he
    obtain ⟨p, hp, rfl⟩ := he
    have hmem := hkFun p hp
    refine ((intLatticeGraph d).mem_edgeBoundarySet_mk W _ _).mpr ⟨?_, Or.inl hmem⟩
    rcases p with ⟨x, b⟩
    cases b
    · simpa [step, Nat.cast_add, Nat.cast_one] using
        intLatticeGraph_adj_step_sub x i₀ (kFun (x, false))
    · simpa [step, Nat.cast_add, Nat.cast_one] using
        intLatticeGraph_adj_step_add x i₀ (kFun (x, true))
  have hf_inj : Set.InjOn f (idx : Set ((Fin d → ℤ) × Bool)) := by
    rintro ⟨x, b⟩ hxp ⟨y, b'⟩ hyp heq
    have hxF : x ∈ F := (Finset.mem_product.mp hxp).1
    have hyF : y ∈ F := (Finset.mem_product.mp hyp).1
    have hxi₀ : x i₀ = c i₀ := by
      have := (Fintype.mem_piFinset.mp hxF) i₀
      simpa [slice] using this
    have hyi₀ : y i₀ = c i₀ := by
      have := (Fintype.mem_piFinset.mp hyF) i₀
      simpa [slice] using this
    have step_ne : ∀ (z : Fin d → ℤ) (bz : Bool) (kz : ℕ) {j : Fin d},
        j ≠ i₀ → step z bz kz j = z j := fun z bz kz j hj ↦ by
      cases bz <;> simp [step, hj]
    have hxy : x = y := by
      ext j
      by_cases hj : j = i₀
      · subst hj; exact hxi₀.trans hyi₀.symm
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          · have hj1 := congrFun h1 j
            rwa [step_ne x b _ hj, step_ne y b' _ hj] at hj1
    have hbb' : b = b' := by
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hi1 := congrFun h1 i₀
        have hi2 := congrFun h2 i₀
        cases b <;> cases b'
        · rfl
        · exfalso
          simp only [step, ↓reduceIte, Bool.false_eq_true, Pi.sub_apply, Pi.add_apply,
            intAxisPoint_apply_self, hxi₀, hyi₀] at hi1 hi2
          omega
        · exfalso
          simp only [step, ↓reduceIte, Bool.false_eq_true, Pi.sub_apply, Pi.add_apply,
            intAxisPoint_apply_self, hxi₀, hyi₀] at hi1 hi2
          omega
        · rfl
      · have hi1 := congrFun h1 i₀
        have hi2 := congrFun h2 i₀
        cases b <;> cases b'
        · rfl
        · exfalso
          simp only [step, ↓reduceIte, Bool.false_eq_true, Pi.sub_apply, Pi.add_apply,
            intAxisPoint_apply_self, hxi₀, hyi₀] at hi1 hi2
          omega
        · exfalso
          simp only [step, ↓reduceIte, Bool.false_eq_true, Pi.sub_apply, Pi.add_apply,
            intAxisPoint_apply_self, hxi₀, hyi₀] at hi1 hi2
          omega
        · rfl
    exact Prod.ext hxy hbb'
  calc
    2 * (2 * m + 1) ^ (d - 1) = idx.card := hidx_card.symm
    _ = (idx.image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ = ((idx.image f : Finset (Sym2 (Fin d → ℤ))) : Set (Sym2 (Fin d → ℤ))).ncard :=
      (Set.ncard_coe_finset _).symm
    _ ≤ ((intLatticeGraph d).edgeBoundarySet W).ncard :=
      Set.ncard_le_ncard hf_sub ((intLatticeGraph d).finite_edgeBoundarySet_of_finite hW)

/-- On `intLatticeGraph 2`, the $\ell_\infty$ box of radius $m$ around the origin has
`setIsoperimetricProfile` at least $m + 1$. -/
public theorem le_setIsoperimetricProfile_intLatticeGraph_two_box (m : ℕ) :
    m + 1 ≤ (intLatticeGraph 2).setIsoperimetricProfile
      ((intLInfBall (0 : Fin 2 → ℤ) m : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) :=
  (by simp; omega : m + 1 ≤ 2 * (2 * m + 1) ^ (2 - 1)).trans
    (le_setIsoperimetricProfile_intLatticeGraph_intLInfBall (by decide) 0 m)

/-- On the $1$-dimensional integer lattice `intLatticeGraph 1`, every finite vertex subset has
`setIsoperimetricProfile` at most $2$. -/
public theorem setIsoperimetricProfile_intLatticeGraph_one_le (S : Set (Fin 1 → ℤ))
    (hS : S.Finite) : (intLatticeGraph 1).setIsoperimetricProfile S ≤ 2 := by
  classical
  let m : ℕ := hS.toFinset.sup fun x ↦ (x 0).natAbs
  have hsub : S ⊆ ((intLInfBall (0 : Fin 1 → ℤ) m : Finset (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) := by
    intro x hx
    rw [Finset.mem_coe, mem_intLInfBall, intLInfDist_le_iff]
    intro i
    fin_cases i
    simpa [m] using Finset.le_sup (f := fun y : Fin 1 → ℤ ↦ (y 0).natAbs)
      ((Set.Finite.mem_toFinset hS).mpr hx)
  let eR : Sym2 (Fin 1 → ℤ) := s(fun _ ↦ (m : ℤ), fun _ ↦ (m : ℤ) + 1)
  let eL : Sym2 (Fin 1 → ℤ) := s(fun _ ↦ -(m : ℤ), fun _ ↦ -(m : ℤ) - 1)
  have hbd_sub : (intLatticeGraph 1).edgeBoundarySet
      ((intLInfBall (0 : Fin 1 → ℤ) m : Finset (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) ⊆
      ({eR, eL} : Set (Sym2 (Fin 1 → ℤ))) := by
    intro e he
    refine Sym2.ind (fun u v huv ↦ ?_) e he
    rw [mem_edgeBoundarySet_mk] at huv
    have hstep : ∀ {a b : Fin 1 → ℤ}, (intLatticeGraph 1).Adj a b →
        a ∈ intLInfBall (0 : Fin 1 → ℤ) m → b ∉ intLInfBall (0 : Fin 1 → ℤ) m →
        s(a, b) = eR ∨ s(a, b) = eL := fun {a b} hadj ha hb ↦ by
      rw [intLatticeGraph_adj, Fin.sum_univ_one] at hadj
      rw [mem_intLInfBall, intLInfDist_le_iff] at ha hb
      have ha0 : (a 0).natAbs ≤ m := by simpa using ha 0
      have hb0 : ¬ (b 0).natAbs ≤ m := fun h ↦ hb fun j ↦ by
        fin_cases j; simpa using h
      have hconst : ∀ z : Fin 1 → ℤ, z = fun _ ↦ z 0 := fun z ↦ funext fun j ↦ by
        fin_cases j; rfl
      have hadj' : a 0 - b 0 = 1 ∨ a 0 - b 0 = -1 := abs_eq (by norm_num) |>.mp hadj
      rcases hadj' with hpos | hneg
      · right
        have ham : a 0 = -(m : ℤ) := by omega
        have hbm : b 0 = -(m : ℤ) - 1 := by omega
        rw [hconst a, hconst b, ham, hbm]
      · left
        have ham : a 0 = (m : ℤ) := by omega
        have hbm : b 0 = (m : ℤ) + 1 := by omega
        rw [hconst a, hconst b, ham, hbm]
    rcases huv with ⟨hadj, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hstep hadj hu hv
    · rw [Sym2.eq_swap]
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hstep hadj.symm hv hu
  calc
    (intLatticeGraph 1).setIsoperimetricProfile S
      ≤ ((intLatticeGraph 1).edgeBoundarySet
          ((intLInfBall (0 : Fin 1 → ℤ) m : Finset (Fin 1 → ℤ)) : Set (Fin 1 → ℤ))).ncard :=
        (intLatticeGraph 1).setIsoperimetricProfile_le (Finset.finite_toSet _) hsub
    _ ≤ ({eR, eL} : Set (Sym2 (Fin 1 → ℤ))).ncard :=
        Set.ncard_le_ncard hbd_sub ((Set.finite_singleton eL).insert eR)
    _ ≤ 2 := (Set.ncard_insert_le eR {eL}).trans (by simp)

/-- On the $1$-dimensional integer lattice `intLatticeGraph 1`, every finite nonempty vertex
subset has `setIsoperimetricProfile` equal to $2$. -/
public theorem setIsoperimetricProfile_intLatticeGraph_one_eq_two {S : Set (Fin 1 → ℤ)}
    (hS : S.Finite) (hne : S.Nonempty) : (intLatticeGraph 1).setIsoperimetricProfile S = 2 := by
  refine le_antisymm (setIsoperimetricProfile_intLatticeGraph_one_le S hS) ?_
  obtain ⟨x₀, hx₀⟩ := hne
  have hsub : ((intLInfBall x₀ 0 : Finset (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) ⊆ S := by
    intro y hy
    rw [Finset.mem_coe, intLInfBall_zero, Finset.mem_singleton] at hy
    exact hy ▸ hx₀
  have hlow := le_setIsoperimetricProfile_intLatticeGraph_intLInfBall (d := 1) le_rfl x₀ 0
  simpa using hlow.trans ((intLatticeGraph 1).setIsoperimetricProfile_mono hsub hS)

/-- On the $1$-dimensional integer lattice `intLatticeGraph 1`, `SimpleGraph.HasTouchLowerBound q`
holds for every bond density `q : unitInterval` (vacuously for $q < 1$ because the
set-isoperimetric profile is bounded by $2$, and genuinely at $q = 1$). -/
public theorem hasTouchLowerBound_intLatticeGraph_one_forall (q : unitInterval) :
    (intLatticeGraph 1).HasTouchLowerBound q :=
  hasTouchLowerBound_of_bddAbove_setIsoperimetricProfile (intLatticeGraph 1)
    ⟨2, setIsoperimetricProfile_intLatticeGraph_one_le⟩ q

private lemma unbounded_setIsoperimetricProfile_intLatticeGraph {d : ℕ} (hd : 2 ≤ d) :
    ∀ M : ℕ, ∃ S : Set (Fin d → ℤ),
      S.Finite ∧ M ≤ (intLatticeGraph d).setIsoperimetricProfile S := by
  intro M
  refine ⟨((intLInfBall (0 : Fin d → ℤ) M : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)),
    Finset.finite_toSet _, ?_⟩
  have hpow : M ≤ 2 * (2 * M + 1) ^ (d - 1) := by
    have hbase : 2 * M + 1 ≤ (2 * M + 1) ^ (d - 1) :=
      Nat.le_self_pow (by omega) (2 * M + 1)
    omega
  exact hpow.trans (le_setIsoperimetricProfile_intLatticeGraph_intLInfBall (by omega) 0 M)

/-- For every dimension $d \ge 2$, `intLatticeGraph d` fails `SimpleGraph.HasTouchLowerBound q`
for every subcritical bond density $q < p_c^{\mathrm{bond}}(\mathbb{Z}^d, x)$. -/
public theorem not_hasTouchLowerBound_intLatticeGraph_of_lt_bondCritProb {d : ℕ} (hd : 2 ≤ d)
    (x : Fin d → ℤ) {q : unitInterval} (hq : (q : ℝ) < (intLatticeGraph d).bondCritProb x) :
    ¬ (intLatticeGraph d).HasTouchLowerBound q :=
  not_hasTouchLowerBound_of_lt_bondCritProb (intLatticeGraph d)
    (connected_intLatticeGraph d) (unbounded_setIsoperimetricProfile_intLatticeGraph hd) x hq

/-- For every dimension $d \ge 2$, `intLatticeGraph d` fails `SimpleGraph.HasTouchLowerBound q`
for every bond density $q < 1 / (2 d - 1)$. -/
public theorem not_hasTouchLowerBound_intLatticeGraph_of_lt_inv {d : ℕ} (hd : 2 ≤ d)
    {q : unitInterval} (hq : (q : ℝ) < 1 / (2 * (d : ℝ) - 1)) :
    ¬ (intLatticeGraph d).HasTouchLowerBound q :=
  not_hasTouchLowerBound_intLatticeGraph_of_lt_bondCritProb hd 0
    (hq.trans_le (one_div_two_mul_sub_one_le_intLatticeGraph_bondCritProb (by omega) 0))

/-- For every dimension $d \ge 2$, `intLatticeGraph d` fails `SimpleGraph.HasTouchLowerBound 0`. -/
public theorem not_hasTouchLowerBound_intLatticeGraph_zero {d : ℕ} (hd : 2 ≤ d) :
    ¬ (intLatticeGraph d).HasTouchLowerBound 0 := by
  refine not_hasTouchLowerBound_intLatticeGraph_of_lt_inv hd ?_
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden : 0 < 2 * (d : ℝ) - 1 := by linarith
  exact div_pos one_pos hden

/-- On `intLatticeGraph 2`, `SimpleGraph.HasTouchLowerBound 0` fails. -/
public theorem not_hasTouchLowerBound_intLatticeGraph_two_zero :
    ¬ (intLatticeGraph 2).HasTouchLowerBound 0 :=
  not_hasTouchLowerBound_intLatticeGraph_zero le_rfl

end IntLatticeIsoperimetry

end PaperLib.Probability.Percolation
