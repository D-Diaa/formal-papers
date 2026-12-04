module

public import PaperLib.Combinatorics.SpectralGraph.FractionalCapacityDegree
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SimpleGraph.Kneser
import PaperLib.Probability.Combinatorics.ExtremalGraph.Independence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Shannon-Capacity Upper Bounds, Boundary Limits, and Connected-Graph Sandwich

This module establishes Shannon-capacity upper bounds, small-$\gamma$ boundary limits, Turán /
Caro–Wei average-degree bounds, and combined two-sided connected-graph bounds for fractional graph
capacities:

1. **Recursive and Shannon-capacity upper bounds**: The one-step fiber bound
   $\alpha(G(r + 1, d)) \le |V|\,\alpha(G(r, d))$ (`SimpleGraph.fracStrongPow_indepNum_succ_le`),
   the iterated bound $\alpha(G(r, d)) \le |V|^{r - d}\,\alpha(G^{\boxtimes d})$
   (`SimpleGraph.fracStrongPow_indepNum_le`), the single-block Shannon capacity bound
   (`SimpleGraph.fracStrongPow_indepNum_rpow_le`), the ceiling-rounded capacity upper bound
   $\Theta_\gamma^{\mathrm{ceil}}(G) \le |V|\,(\Theta(G) / |V|)^\gamma$
   (`SimpleGraph.fracCapacityCeil_le_shannonCapacity`), the exact-integer-radius bound for floor
   rounding (`SimpleGraph.fracStrongPow_floor_indepNum_rpow_le_of_mul_eq_nat`), and the asymptotic
   `Filter.limsup` upper bound (`SimpleGraph.limsup_fracCapacity_le_shannonCapacity`).
2. **Right-hand limit at $\gamma = 0$ and Caro–Wei bounds**: Convergence
   $\lim_{\gamma \to 0^+} \Theta_\gamma^{\mathrm{ceil}}(G) = \lim_{\gamma \to 0^+} \Theta_\gamma(G)
   = |V|$ (`SimpleGraph.tendsto_fracCapacityCeil_zero_right`,
   `SimpleGraph.tendsto_fracCapacity_zero_right`), together with the average-degree independence
   and Shannon capacity bounds $|V| / (\bar{d}(G) + 1) \le \alpha(G) \le \Theta(G)$
   (`SimpleGraph.card_div_one_add_avgDegree_le_indepNum`,
   `SimpleGraph.card_div_one_add_avgDegree_le_shannonCapacity`).
3. **Combined connected-graph theorems and concrete witness**: Two-sided bounds on connected graphs
   with $|V| \ge 3$ (`SimpleGraph.fracCapacityCeil_bounds_of_connected`,
   `SimpleGraph.fracCapacity_bounds_of_connected`) and an explicit witness on `cycleGraph 5`
   (`SimpleGraph.exists_connected_fracCapacity_bounds_witness`).

All results are proved under standard Lean axioms.

## Main declarations

* `SimpleGraph.fracStrongPow_indepNum_succ_le`,
  `SimpleGraph.fracStrongPow_indepNum_le`,
  `SimpleGraph.fracStrongPow_indepNum_rpow_le`,
  `SimpleGraph.fracCapacityCeil_le_shannonCapacity`,
  `SimpleGraph.fracStrongPow_floor_indepNum_rpow_le_of_mul_eq_nat`,
  `SimpleGraph.limsup_fracCapacity_le_shannonCapacity`.
* `SimpleGraph.tendsto_fracCapacityCeil_zero_right`,
  `SimpleGraph.tendsto_fracCapacity_zero_right`,
  `SimpleGraph.card_div_one_add_avgDegree_le_indepNum`,
  `SimpleGraph.card_div_one_add_avgDegree_le_shannonCapacity`.
* `SimpleGraph.fracCapacityCeil_bounds_of_connected`,
  `SimpleGraph.fracCapacity_bounds_of_connected`,
  `SimpleGraph.exists_connected_fracCapacity_bounds_witness`.
-/

public section

namespace SimpleGraph

open Filter Set
open scoped Topology SimpleGraph

/-! ### 1. Recursive Upper Bound and Shannon-Capacity Upper Bounds -/

section UpperBound

variable {V : Type*}

/-- One-step recursion: `(G.fracStrongPow (r + 1) d).indepNum ≤
Fintype.card V * (G.fracStrongPow r d).indepNum`. -/
theorem fracStrongPow_indepNum_succ_le [Fintype V] (G : SimpleGraph V) (r d : ℕ) :
    (G.fracStrongPow (r + 1) d).indepNum ≤
      Fintype.card V * (G.fracStrongPow r d).indepNum := by
  classical
  obtain ⟨S, hS⟩ := (G.fracStrongPow (r + 1) d).exists_isNIndepSet_indepNum
  have hfib : S.card = ∑ v : V, (S.filter fun u ↦ u (Fin.last r) = v).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun u : Fin (r + 1) → V ↦ u (Fin.last r))
      (fun _ _ ↦ Finset.mem_univ _)
  have hpiece : ∀ v : V,
      (S.filter fun u ↦ u (Fin.last r) = v).card ≤ (G.fracStrongPow r d).indepNum := fun v ↦ by
    let Sv := S.filter fun u ↦ u (Fin.last r) = v
    let Dv := Sv.image Fin.init
    have hinj : Set.InjOn Fin.init (Sv : Set (Fin (r + 1) → V)) := fun u hu w hw heq ↦ by
      ext i
      exact Fin.lastCases ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hw).2.symm)
        (fun j ↦ congrFun heq j) i
    have hind : (G.fracStrongPow r d).IsIndepSet (Dv : Set (Fin r → V)) := by
      intro x hx y hy hxy hadj
      rw [Finset.coe_image, Set.mem_image] at hx hy
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨w, hw, rfl⟩ := hy
      have huv : u (Fin.last r) = v := (Finset.mem_filter.mp hu).2
      have hwv : w (Fin.last r) = v := (Finset.mem_filter.mp hw).2
      have huw_ne : u ≠ w := fun h ↦ hxy (congrArg Fin.init h)
      rw [fracStrongPow_adj, strongPow_adj] at hadj
      have hstrong : (G.strongPow (r + 1)).Adj u w := by
        rw [strongPow_adj]
        exact ⟨huw_ne, Fin.lastCases (Or.inl (huv.trans hwv.symm)) (fun j ↦ hadj.1.2 j)⟩
      have hdeq : hammingDist u w = hammingDist (Fin.init u) (Fin.init w) := by
        simp only [hammingDist]
        rw [← Finset.card_map ⟨Fin.castSucc, Fin.castSucc_injective r⟩]
        congr 1
        ext i
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · induction i using Fin.lastCases with
          | last => exact fun hne ↦ absurd (huv.trans hwv.symm) hne
          | cast j => exact fun hj ↦ ⟨j, hj, rfl⟩
        · rintro ⟨j, hj, hij⟩; exact hij ▸ hj
      exact hS.isIndepSet (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hw).1 huw_ne
        (fracStrongPow_adj.mpr ⟨hstrong, hdeq ▸ hadj.2⟩)
    exact (Finset.card_image_of_injOn hinj).symm ▸ hind.card_le_indepNum
  calc (G.fracStrongPow (r + 1) d).indepNum
    _ = S.card := hS.card_eq.symm
    _ = ∑ v : V, (S.filter fun u ↦ u (Fin.last r) = v).card := hfib
    _ ≤ ∑ _v : V, (G.fracStrongPow r d).indepNum := Finset.sum_le_sum fun v _ ↦ hpiece v
    _ = Fintype.card V * (G.fracStrongPow r d).indepNum := by simp

/-- Iterated recursion: for `d ≤ r`,
`(G.fracStrongPow r d).indepNum ≤ Fintype.card V ^ (r - d) * (G.strongPow d).indepNum`. -/
theorem fracStrongPow_indepNum_le [Fintype V] (G : SimpleGraph V) {r d : ℕ} (hdr : d ≤ r) :
    (G.fracStrongPow r d).indepNum ≤ Fintype.card V ^ (r - d) * (G.strongPow d).indepNum := by
  induction r, hdr using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hsub : m + 1 - d = m - d + 1 := by omega
    calc (G.fracStrongPow (m + 1) d).indepNum
      _ ≤ Fintype.card V * (G.fracStrongPow m d).indepNum := fracStrongPow_indepNum_succ_le G m d
      _ ≤ Fintype.card V * (Fintype.card V ^ (m - d) * (G.strongPow d).indepNum) :=
        Nat.mul_le_mul_left _ ih
      _ = Fintype.card V ^ (m + 1 - d) * (G.strongPow d).indepNum := by
        rw [hsub, pow_succ']; ring

private lemma one_le_shannonCapacity_aux [Finite V] [Nonempty V] (G : SimpleGraph V) :
    (1 : ℝ) ≤ G.shannonCapacity := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hs : G.IsIndepSet (({v₀} : Finset V) : Set V) := by simp
  exact (by exact_mod_cast (by simpa using hs.card_le_indepNum : 1 ≤ G.indepNum) :
    (1 : ℝ) ≤ G.indepNum).trans G.indepNum_le_shannonCapacity

private lemma exists_nat_one_le_mul_aux {γ : ℝ} (hγ : 0 < γ) : ∃ r : ℕ, 1 ≤ γ * r :=
  ⟨⌈1 / γ⌉₊, by
    calc 1 = γ * (1 / γ) := (mul_one_div_cancel hγ.ne').symm
      _ ≤ γ * (⌈1 / γ⌉₊ : ℕ) := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hγ.le⟩

/-- Single-block upper bound in terms of `G.shannonCapacity`: for `1 ≤ d` and `d ≤ r`,
`((G.fracStrongPow r d).indepNum : ℝ) ^ (1 / (r : ℝ)) ≤
Fintype.card V * (G.shannonCapacity / Fintype.card V) ^ ((d : ℝ) / r)`. -/
theorem fracStrongPow_indepNum_rpow_le [Fintype V] (G : SimpleGraph V) {r d : ℕ} (hd : 1 ≤ d)
    (hdr : d ≤ r) :
    ((G.fracStrongPow r d).indepNum : ℝ) ^ (1 / (r : ℝ)) ≤
      Fintype.card V * (G.shannonCapacity / Fintype.card V) ^ ((d : ℝ) / r) := by
  by_cases hV : IsEmpty V
  · have hr1 : 1 ≤ r := hd.trans hdr
    have h_empty : IsEmpty (Fin r → V) := ⟨fun f ↦ IsEmpty.false (f ⟨0, hr1⟩)⟩
    have hr_ne : (1 / (r : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    simp only [(G.fracStrongPow r d).indepNum_of_isEmpty, Nat.cast_zero, Real.zero_rpow hr_ne]
    exact mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (div_nonneg G.shannonCapacity_nonneg (Nat.cast_nonneg _)) _)
  · have hne : Nonempty V := not_isEmpty_iff.mp hV
    have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hθ_pos : 0 < G.shannonCapacity := zero_lt_one.trans_le (one_le_shannonCapacity_aux G)
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (hd.trans hdr)
    have hd_pow : ((G.strongPow d).indepNum : ℝ) ≤ G.shannonCapacity ^ d := by
      have h2 := Real.rpow_le_rpow (by positivity) (G.indepNum_rpow_le_shannonCapacity hd) hd_pos.le
      rwa [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hd_pos.ne', Real.rpow_one,
        Real.rpow_natCast] at h2
    have hind_le : ((G.fracStrongPow r d).indepNum : ℝ) ≤
        (Fintype.card V : ℝ) ^ (r - d) * G.shannonCapacity ^ d :=
      (by exact_mod_cast fracStrongPow_indepNum_le G hdr :
        ((G.fracStrongPow r d).indepNum : ℝ) ≤
          (Fintype.card V : ℝ) ^ (r - d) * ((G.strongPow d).indepNum : ℝ)).trans
        (mul_le_mul_of_nonneg_left hd_pow (by positivity))
    calc ((G.fracStrongPow r d).indepNum : ℝ) ^ (1 / (r : ℝ))
      _ ≤ ((Fintype.card V : ℝ) ^ (r - d) * G.shannonCapacity ^ d) ^ (1 / (r : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hind_le (by positivity)
      _ = ((Fintype.card V : ℝ) ^ (r - d)) ^ (1 / (r : ℝ)) *
          (G.shannonCapacity ^ d) ^ (1 / (r : ℝ)) :=
        Real.mul_rpow (pow_nonneg hn_pos.le _) (pow_nonneg hθ_pos.le _)
      _ = (Fintype.card V : ℝ) ^ (((r : ℝ) - d) / r) * G.shannonCapacity ^ ((d : ℝ) / r) := by
        rw [← Real.rpow_natCast (Fintype.card V : ℝ) (r - d), ← Real.rpow_mul hn_pos.le,
          Nat.cast_sub hdr, ← Real.rpow_natCast G.shannonCapacity d, ← Real.rpow_mul hθ_pos.le]
        simp only [one_div, ← div_eq_mul_inv]
      _ = Fintype.card V * (G.shannonCapacity / Fintype.card V) ^ ((d : ℝ) / r) := by
        rw [Real.div_rpow hθ_pos.le hn_pos.le,
          show ((r : ℝ) - d) / r = 1 - (d : ℝ) / r by field_simp [hr_pos.ne'],
          Real.rpow_sub hn_pos, Real.rpow_one]; ring

/-- Capacity upper bound under ceiling rounding: for nonempty finite `G` and `0 < γ ≤ 1`,
`G.fracCapacityCeil γ ≤ Fintype.card V * (G.shannonCapacity / Fintype.card V) ^ γ`. -/
theorem fracCapacityCeil_le_shannonCapacity [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    G.fracCapacityCeil γ ≤ Fintype.card V * (G.shannonCapacity / Fintype.card V) ^ γ := by
  rw [fracCapacityCeil_def]
  refine csSup_le (Set.Nonempty.image _ (exists_nat_one_le_mul_aux hγ0)) ?_
  rintro _ ⟨r, hr, rfl⟩
  simp only [Set.mem_ofPred_eq] at hr
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero fun h0 ↦ by subst h0; norm_num at hr)
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hratio_pos : 0 < G.shannonCapacity / Fintype.card V :=
    div_pos (zero_lt_one.trans_le (one_le_shannonCapacity_aux G)) hn_pos
  have hrpow_le : (G.shannonCapacity / Fintype.card V) ^ ((⌈γ * r⌉₊ : ℝ) / r) ≤
      (G.shannonCapacity / Fintype.card V) ^ γ :=
    Real.rpow_le_rpow_of_exponent_ge hratio_pos ((div_le_one hn_pos).mpr G.shannonCapacity_le_card)
      ((le_div_iff₀ hr_pos).mpr (Nat.le_ceil (γ * r)))
  exact (fracStrongPow_indepNum_rpow_le G (Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by linarith)))
    (Nat.ceil_le.mpr (by nlinarith))).trans (mul_le_mul_of_nonneg_left hrpow_le hn_pos.le)

/-- Exact-integer-radius upper bound for floor rounding: when `γ * r = d : ℕ` with `1 ≤ r` and
`0 < γ ≤ 1`,
`((G.fracStrongPow r ⌊γ * r⌋₊).indepNum : ℝ) ^ (1 / (r : ℝ)) ≤
Fintype.card V * (G.shannonCapacity / Fintype.card V) ^ γ`. -/
theorem fracStrongPow_floor_indepNum_rpow_le_of_mul_eq_nat [Fintype V] (G : SimpleGraph V)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {r d : ℕ} (hr : 1 ≤ r) (hdr : γ * r = d) :
    ((G.fracStrongPow r ⌊γ * r⌋₊).indepNum : ℝ) ^ (1 / (r : ℝ)) ≤
      Fintype.card V * (G.shannonCapacity / Fintype.card V) ^ γ := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ by
    have h := hdr ▸ mul_pos hγ0 hr_pos; subst h0; norm_num at h
  have hdr_le : d ≤ r := by exact_mod_cast (hdr ▸ mul_le_of_le_one_left hr_pos.le hγ1 : (d : ℝ) ≤ r)
  have hdiv : (d : ℝ) / r = γ := by rw [← hdr, mul_div_cancel_right₀ _ hr_pos.ne']
  rw [hdr, Nat.floor_natCast]
  simpa [hdiv] using fracStrongPow_indepNum_rpow_le G hd_pos hdr_le

/-- Asymptotic upper bound for floor rounding (`Filter.limsup` form): for nonempty finite `G` and
`0 < γ ≤ 1`,
`Filter.limsup (fun r : ℕ ↦ ((G.fracStrongPow r ⌊γ * r⌋₊).indepNum : ℝ) ^ (1 / (r : ℝ)))
Filter.atTop ≤ Fintype.card V * (G.shannonCapacity / Fintype.card V) ^ γ`. -/
theorem limsup_fracCapacity_le_shannonCapacity [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    Filter.limsup (fun r : ℕ ↦ ((G.fracStrongPow r ⌊γ * r⌋₊).indepNum : ℝ) ^ (1 / (r : ℝ)))
        Filter.atTop ≤
      Fintype.card V * (G.shannonCapacity / Fintype.card V) ^ γ := by
  let f : ℕ → ℝ := fun r ↦ ((G.fracStrongPow r ⌊γ * r⌋₊).indepNum : ℝ) ^ (1 / (r : ℝ))
  let g : ℕ → ℝ := fun r ↦
    (Fintype.card V : ℝ) * (G.shannonCapacity / Fintype.card V) ^ ((⌊γ * r⌋₊ : ℝ) / r)
  have hfg : f ≤ᶠ[Filter.atTop] g := by
    filter_upwards [Filter.eventually_ge_atTop (max 1 ⌈1 / γ⌉₊)] with r hr
    have hceil : 1 / γ ≤ (r : ℝ) :=
      (Nat.le_ceil (1 / γ)).trans (by exact_mod_cast (le_max_right 1 _).trans hr)
    have h1_le : 1 ≤ γ * r := by
      calc 1 = γ * (1 / γ) := (mul_one_div_cancel hγ0.ne').symm
        _ ≤ γ * r := mul_le_mul_of_nonneg_left hceil hγ0.le
    exact fracStrongPow_indepNum_rpow_le G (Nat.floor_pos.mpr h1_le)
      (by exact_mod_cast ((Nat.floor_le (by positivity)).trans (by nlinarith) : (⌊γ * r⌋₊ : ℝ) ≤ r))
  have hdiv_tend : Tendsto (fun r : ℕ ↦ ((⌊γ * r⌋₊ : ℝ) / r)) Filter.atTop (𝓝 γ) := by
    have hlo : Tendsto (fun r : ℕ ↦ γ - 1 / (r : ℝ)) Filter.atTop (𝓝 γ) := by
      simpa using (tendsto_const_nhds (x := γ)).sub
        (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with r hr1
      have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
      rw [le_div_iff₀ hr0, show (γ - 1 / (r : ℝ)) * r = γ * r - 1 by field_simp [hr0.ne']]
      linarith [Nat.lt_floor_add_one (γ * r)]
    · filter_upwards [Filter.eventually_ge_atTop 1] with r hr1
      exact (div_le_iff₀ (Nat.cast_pos.mpr hr1)).mpr (Nat.floor_le (by positivity))
  have hratio_pos : 0 < G.shannonCapacity / Fintype.card V :=
    div_pos (zero_lt_one.trans_le (one_le_shannonCapacity_aux G))
      (Nat.cast_pos.mpr Fintype.card_pos)
  have hg_tend : Tendsto g Filter.atTop
      (𝓝 (Fintype.card V * (G.shannonCapacity / Fintype.card V) ^ γ)) :=
    tendsto_const_nhds.mul
      (Filter.Tendsto.rpow tendsto_const_nhds hdiv_tend (Or.inl hratio_pos.ne'))
  have hf_cob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop f :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      (Filter.Eventually.of_forall fun r ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact (Filter.limsup_le_limsup hfg hf_cob hg_tend.isBoundedUnder_le).trans_eq hg_tend.limsup_eq

end UpperBound

/-! ### 2. Boundary Limits at $\gamma \to 0^+$ and Turán / Caro–Wei Bounds -/

section BoundaryLimits

/-- As `γ → 0⁺`, `G.fracCapacityCeil γ` converges to `Fintype.card V` on any finite graph `G`. -/
theorem tendsto_fracCapacityCeil_zero_right {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Tendsto G.fracCapacityCeil (𝓝[>] (0 : ℝ)) (𝓝 (Fintype.card V : ℝ)) := by
  classical
  by_cases hV : IsEmpty V
  · have hzero : G.fracCapacityCeil = fun _ ↦ 0 := funext fun γ ↦
      le_antisymm (by simpa using fracCapacityCeil_le_card G γ) (fracCapacityCeil_nonneg G γ)
    rw [hzero, Fintype.card_eq_zero, Nat.cast_zero]
    exact tendsto_const_nhds
  · have hne : Nonempty V := not_isEmpty_iff.mp hV
    by_cases havg : G.avgDegree = 0
    · have hsum_zero : ∑ v : V, (G.degree v : ℝ) = 0 := by
        rw [← G.card_mul_avgDegree, havg, mul_zero]
      have hdeg_zero : ∀ v : V, G.degree v = 0 := fun v ↦ by
        exact_mod_cast (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.cast_nonneg _)).mp
          hsum_zero v (Finset.mem_univ v)
      have hbot : G = ⊥ := by
        ext u v
        simp only [bot_adj, iff_false]
        intro hadj
        have hpos : 0 < G.degree u := (G.card_neighborFinset_eq_degree u).symm ▸
          Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
        exact absurd hpos (by rw [hdeg_zero u]; exact lt_irrefl 0)
      have hconst : ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ), G.fracCapacityCeil γ = (Fintype.card V : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with γ hγ
        have hγ_pos : 0 < γ := hγ
        refine le_antisymm (fracCapacityCeil_le_card G γ) ?_
        obtain ⟨r, hr⟩ := exists_nat_one_le_mul_aux hγ_pos
        have hr_ne : r ≠ 0 := fun h0 ↦ by subst h0; norm_num at hr
        have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr_ne)
        have hbot_ind : ((G.fracStrongPow r ⌈γ * r⌉₊).indepNum : ℝ) = (Fintype.card V : ℝ) ^ r := by
          rw [hbot, fracStrongPow_bot, indepNum_bot, Nat.card_eq_fintype_card, Fintype.card_fun,
            Fintype.card_fin]
          push_cast; rfl
        have hval : ((G.fracStrongPow r ⌈γ * r⌉₊).indepNum : ℝ) ^ (1 / (r : ℝ)) =
            (Fintype.card V : ℝ) := by
          rw [hbot_ind, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
            mul_one_div_cancel hr_pos.ne', Real.rpow_one]
        exact hval ▸ indepNum_rpow_le_fracCapacityCeil G hr
      exact tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hconst)
    · have havg_pos : 0 < G.avgDegree := lt_of_le_of_ne G.avgDegree_nonneg (Ne.symm havg)
      let lb : ℝ → ℝ := fun γ ↦
        (Fintype.card V : ℝ) * (2 ^ Real.qaryEntropyBase 2 γ * G.avgDegree ^ γ)⁻¹
      have hlo : ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ), lb γ ≤ G.fracCapacityCeil γ := by
        filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < G.avgDegree / (G.avgDegree + 1))]
          with γ ⟨hγ0, hγ_lt⟩
        have hfn : lb γ = (Fintype.card V : ℝ) * fracLowerBoundFn γ G.avgDegree := by
          simp [lb, fracLowerBoundFn_def, hγ_lt]
        rw [hfn]
        exact card_mul_fracLowerBoundFn_avgDegree_le_fracCapacityCeil G havg_pos hγ0
      have hcont : Continuous lb :=
        continuous_const.mul (Continuous.inv₀
          ((Continuous.rpow continuous_const (Real.qaryEntropyBase_continuous 2)
              (fun _ ↦ Or.inl two_ne_zero)).mul
            (Continuous.rpow continuous_const continuous_id (fun _ ↦ Or.inl havg_pos.ne')))
          fun _ ↦ by positivity)
      have hlb_tend : Tendsto lb (𝓝[>] (0 : ℝ)) (𝓝 (Fintype.card V : ℝ)) := by
        have h0 : lb 0 = (Fintype.card V : ℝ) := by simp [lb]
        rw [← h0]
        exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_tend tendsto_const_nhds hlo
        (Filter.Eventually.of_forall fun γ ↦ fracCapacityCeil_le_card G γ)

/-- As `γ → 0⁺`, `G.fracCapacity γ` converges to `Fintype.card V` on any finite graph `G`. -/
theorem tendsto_fracCapacity_zero_right {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Tendsto G.fracCapacity (𝓝[>] (0 : ℝ)) (𝓝 (Fintype.card V : ℝ)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_fracCapacityCeil_zero_right G) tendsto_const_nhds
    (Filter.Eventually.of_forall fun γ ↦ fracCapacityCeil_le_fracCapacity G γ)
    (Filter.Eventually.of_forall fun γ ↦ fracCapacity_le_card G γ)

/-- Turán / Caro–Wei average-degree independence bound:
`(Fintype.card V : ℝ) / (G.avgDegree + 1) ≤ (G.indepNum : ℝ)`. -/
theorem card_div_one_add_avgDegree_le_indepNum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (Fintype.card V : ℝ) / (G.avgDegree + 1) ≤ (G.indepNum : ℝ) := by
  by_cases hV : IsEmpty V
  · simp
  · have hne : Nonempty V := not_isEmpty_iff.mp hV
    have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hcs := G.sq_card_div_two_mul_card_edgeFinset_add_card_le_indepNum
    have hden : 2 * (G.edgeFinset.card : ℝ) + (Fintype.card V : ℝ) =
        (Fintype.card V : ℝ) * (G.avgDegree + 1) := by
      rw [G.avgDegree_eq_two_mul_card_edgeFinset_div]; field_simp [hn_pos.ne']
    have heq : (Fintype.card V : ℝ) / (G.avgDegree + 1) =
        ((Fintype.card V : ℝ) ^ 2) / (2 * (G.edgeFinset.card : ℝ) + (Fintype.card V : ℝ)) := by
      rw [hden, sq, mul_div_mul_left _ _ hn_pos.ne']
    exact heq ▸ hcs

/-- Turán / Caro–Wei average-degree bound on Shannon capacity:
`(Fintype.card V : ℝ) / (G.avgDegree + 1) ≤ G.shannonCapacity`. -/
theorem card_div_one_add_avgDegree_le_shannonCapacity {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (Fintype.card V : ℝ) / (G.avgDegree + 1) ≤ G.shannonCapacity :=
  (card_div_one_add_avgDegree_le_indepNum G).trans G.indepNum_le_shannonCapacity

end BoundaryLimits

/-! ### 3. Combined Connected-Graph Bounds and Concrete Witness -/

section CombinedBounds

/-- Combined degree lower bound and Shannon-capacity upper bound for `G.fracCapacityCeil γ`
on any connected finite simple graph `G` with `3 ≤ Fintype.card V` and `0 < γ ≤ 1`. -/
theorem fracCapacityCeil_bounds_of_connected {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hn : 3 ≤ Fintype.card V) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (Fintype.card V : ℝ) *
        max (fracLowerBoundFn γ G.avgDegree)
          (max (fracLowerBoundFn γ G.maxDegree)
            (fracLowerBoundFn γ ((Fintype.card V : ℝ) - 1))) ≤
      G.fracCapacityCeil γ ∧
    G.fracCapacityCeil γ ≤
      (Fintype.card V : ℝ) * (G.shannonCapacity / Fintype.card V) ^ γ := by
  have hne : Nonempty V := hG.nonempty
  exact ⟨fracCapacityCeil_lower_bound_of_connected G hG hn hγ0,
    fracCapacityCeil_le_shannonCapacity G hγ0 hγ1⟩

/-- Combined degree lower bound, exact-integer-radius upper bound, and asymptotic `Filter.limsup`
upper bound for `G.fracCapacity γ` on any connected finite simple graph `G` with
`3 ≤ Fintype.card V` and `0 < γ ≤ 1`. -/
theorem fracCapacity_bounds_of_connected {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hn : 3 ≤ Fintype.card V) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (Fintype.card V : ℝ) *
        max (fracLowerBoundFn γ G.avgDegree)
          (max (fracLowerBoundFn γ G.maxDegree)
            (fracLowerBoundFn γ ((Fintype.card V : ℝ) - 1))) ≤
      G.fracCapacity γ ∧
    (∀ r d : ℕ, 1 ≤ r → γ * r = d →
      ((G.fracStrongPow r ⌊γ * r⌋₊).indepNum : ℝ) ^ (1 / (r : ℝ)) ≤
        (Fintype.card V : ℝ) * (G.shannonCapacity / Fintype.card V) ^ γ) ∧
    Filter.limsup
        (fun r : ℕ ↦ ((G.fracStrongPow r ⌊γ * r⌋₊).indepNum : ℝ) ^ (1 / (r : ℝ)))
        Filter.atTop ≤
      (Fintype.card V : ℝ) * (G.shannonCapacity / Fintype.card V) ^ γ := by
  have hne : Nonempty V := hG.nonempty
  exact ⟨fracCapacity_lower_bound_of_connected G hG hn hγ0,
    fun r d hr hdr ↦ fracStrongPow_floor_indepNum_rpow_le_of_mul_eq_nat G hγ0 hγ1 hr hdr,
    limsup_fracCapacity_le_shannonCapacity G hγ0 hγ1⟩

/-- Concrete non-vacuity witness for the connected-graph fractional capacity bounds on the
$5$-cycle `cycleGraph 5` at $\gamma = 1 / 2$. -/
theorem exists_connected_fracCapacity_bounds_witness :
    (cycleGraph 5).Connected ∧ 3 ≤ Fintype.card (Fin 5) ∧
      (cycleGraph 5).avgDegree = 2 ∧
      ((Fintype.card (Fin 5) : ℝ) *
          max (fracLowerBoundFn (1 / 2) (cycleGraph 5).avgDegree)
            (max (fracLowerBoundFn (1 / 2) (cycleGraph 5).maxDegree)
              (fracLowerBoundFn (1 / 2) ((Fintype.card (Fin 5) : ℝ) - 1))) ≤
        (cycleGraph 5).fracCapacityCeil (1 / 2) ∧
      (cycleGraph 5).fracCapacityCeil (1 / 2) ≤
        (Fintype.card (Fin 5) : ℝ) *
          ((cycleGraph 5).shannonCapacity / Fintype.card (Fin 5)) ^ (1 / 2 : ℝ)) ∧
      ((Fintype.card (Fin 5) : ℝ) *
          max (fracLowerBoundFn (1 / 2) (cycleGraph 5).avgDegree)
            (max (fracLowerBoundFn (1 / 2) (cycleGraph 5).maxDegree)
              (fracLowerBoundFn (1 / 2) ((Fintype.card (Fin 5) : ℝ) - 1))) ≤
        (cycleGraph 5).fracCapacity (1 / 2) ∧
      (∀ r d : ℕ, 1 ≤ r → (1 / 2 : ℝ) * r = d →
        (((cycleGraph 5).fracStrongPow r ⌊(1 / 2 : ℝ) * r⌋₊).indepNum : ℝ) ^
            (1 / (r : ℝ)) ≤
          (Fintype.card (Fin 5) : ℝ) *
            ((cycleGraph 5).shannonCapacity / Fintype.card (Fin 5)) ^ (1 / 2 : ℝ)) ∧
      Filter.limsup
          (fun r : ℕ ↦
            (((cycleGraph 5).fracStrongPow r ⌊(1 / 2 : ℝ) * r⌋₊).indepNum : ℝ) ^
              (1 / (r : ℝ)))
          Filter.atTop ≤
        (Fintype.card (Fin 5) : ℝ) *
          ((cycleGraph 5).shannonCapacity / Fintype.card (Fin 5)) ^ (1 / 2 : ℝ)) := by
  have hconn : (cycleGraph 5).Connected := connected_cycleGraph_add_one
  have hreg : (cycleGraph 5).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
  have havg : (cycleGraph 5).avgDegree = 2 := by
    simpa using (cycleGraph 5).avgDegree_eq_const_of_isRegularOfDegree hreg
  exact ⟨hconn, by decide, havg,
    fracCapacityCeil_bounds_of_connected (cycleGraph 5) hconn (by decide) (by norm_num)
      (by norm_num),
    fracCapacity_bounds_of_connected (cycleGraph 5) hconn (by decide) (by norm_num)
      (by norm_num)⟩

end CombinedBounds

end SimpleGraph
