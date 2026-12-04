module

public import PaperLib.Probability.Combinatorics.ConfigurationModel.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Probability.Combinatorics.ConfigurationModel.BalancedColoringAnalytic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Pair-Overlap Upper Bound for Regular Configuration Colorings

Proves the KL/Stirling upper bound on the fraction of pairings on `HalfEdge (fun _ : U₀ ↦ r)`
simultaneously proper for two balanced `q₀`-colorings `c₁, c₂ : U₀ → Fin q₀`
(`PaperLib.SimpleGraph.pair_proper_inter_card_upper`).

All theorems in this module are proved strictly under standard Lean axioms.

## References

- A. M. Frieze and T. Łuczak, *On the independence and chromatic numbers of random regular
  graphs*, J. Combin. Theory Ser. B **54** (1992), 123–132,
  doi:10.1016/0095-8956(92)90070-E.
- C. Cooper, A. M. Frieze, B. Reed, and O. Riordan, *Random regular graphs of non-constant
  degree: independence and chromatic number*, Combin. Probab. Comput. **11** (2002), 323–341,
  doi:10.1017/S0963548302005254.
-/

public section

open Real
open scoped BigOperators Finset Nat

namespace PaperLib.SimpleGraph

/-- Upper bound on the fraction of pairings on `HalfEdge (fun _ : U₀ ↦ r)` simultaneously proper
for two balanced `q₀`-colorings `c₁, c₂ : U₀ → Fin q₀` in terms of their overlap matrix `p`. -/
theorem pair_proper_inter_card_upper
    {U₀ : Type*} [Fintype U₀] [DecidableEq U₀]
    {r q₀ k₀ hM' : ℕ} {B : ℝ}
    (hr : 1 ≤ r) (hq₀ : 4 ≤ q₀) (hk₀ : 1 ≤ k₀)
    (hU₀ : Fintype.card U₀ = q₀ * k₀)
    (hM'_eq : q₀ * k₀ * r = 2 * hM')
    (hB_pos : 0 < B)
    (hB_M' : ((q₀ * k₀ * r + 1 : ℕ) : ℝ) ≤ B)
    (hB_bound : ∀ x : ℕ, x ≤ q₀ * k₀ * r → Real.exp 1 * ((x : ℝ) + 1) ≤ B)
    {c₁ c₂ : U₀ → Fin q₀}
    (hc₁ : ∀ i : Fin q₀, #(Finset.univ.filter fun v : U₀ ↦ c₁ v = i) = k₀)
    (hc₂ : ∀ i : Fin q₀, #(Finset.univ.filter fun v : U₀ ↦ c₂ v = i) = k₀) :
    let H' := _root_.SimpleGraph.HalfEdge (fun _ : U₀ ↦ r)
    let P_U := _root_.SimpleGraph.pairingFinset H'
    let P_both := P_U.filter fun σ ↦ ∀ x : H', c₁ x.1 ≠ c₁ (σ x).1 ∧ c₂ x.1 ≠ c₂ (σ x).1
    let p : Fin q₀ → Fin q₀ → ℝ := fun i j ↦
      (#(Finset.univ.filter fun v : U₀ ↦ c₁ v = i ∧ c₂ v = j) : ℝ) / ((q₀ * k₀ : ℕ) : ℝ)
    (#P_both : ℝ) / (#P_U : ℝ) ≤
      B ^ (q₀ ^ 4 + q₀ ^ 2 + 1) *
        (1 - 2 / (q₀ : ℝ) + ∑ i : Fin q₀, ∑ j : Fin q₀, (p i j) ^ 2) ^ hM' := by
  classical
  dsimp only
  set n' : ℕ := q₀ * k₀
  set M' : ℕ := n' * r
  let H' := _root_.SimpleGraph.HalfEdge (fun _ : U₀ ↦ r)
  let P_U := _root_.SimpleGraph.pairingFinset H'
  let P_both := P_U.filter fun σ ↦ ∀ x : H', c₁ x.1 ≠ c₁ (σ x).1 ∧ c₂ x.1 ≠ c₂ (σ x).1
  let pairIdx : Fin q₀ × Fin q₀ ≃ Fin (q₀ * q₀) := finProdFinEquiv
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (by omega : 0 < q₀)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr hk₀
  have hn'_pos : 0 < n' := Nat.mul_pos (by omega) hk₀
  have hM'_pos : 0 < M' := Nat.mul_pos hn'_pos hr
  have hhM'_pos : 1 ≤ hM' := by omega
  have hcard_H' : Fintype.card H' = M' := by
    simp [H', hU₀, M', n']
  have hP_U_pos : 0 < #P_U :=
    Finset.Nonempty.card_pos ((_root_.SimpleGraph.pairingFinset_nonempty_iff).mpr
      ⟨hM', by omega⟩)
  set p : Fin q₀ → Fin q₀ → ℝ := fun i j ↦
    (#(Finset.univ.filter fun v : U₀ ↦ c₁ v = i ∧ c₂ v = j) : ℝ) / (n' : ℝ)
  let g₂ : H' → Fin (q₀ * q₀) := fun x ↦ pairIdx (c₁ x.1, c₂ x.1)
  let m₂ : Fin (q₀ * q₀) → ℕ := fun u ↦ #(Finset.univ.filter fun x : H' ↦ g₂ x = u)
  have hm₂_eq : ∀ i j : Fin q₀, m₂ (pairIdx (i, j)) =
      r * #(Finset.univ.filter fun v : U₀ ↦ c₁ v = i ∧ c₂ v = j) := by
    intro i j
    dsimp only [m₂]
    rw [← Fintype.card_subtype]
    have hbij : {x : H' // g₂ x = pairIdx (i, j)} ≃
        {v : U₀ // c₁ v = i ∧ c₂ v = j} × Fin r :=
      { toFun := fun ⟨⟨v, k⟩, hv⟩ ↦
          have hp : (c₁ v, c₂ v) = (i, j) := pairIdx.injective hv
          (⟨v, Prod.ext_iff.mp hp⟩, k)
        invFun := fun ⟨⟨v, hv1, hv2⟩, k⟩ ↦
          ⟨⟨v, k⟩, by dsimp only [g₂]; rw [hv1, hv2]⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    rw [Fintype.card_congr hbij, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype,
      mul_comm]
  have hm₂_sum : ∑ u : Fin (q₀ * q₀), m₂ u = M' := by
    have := Finset.card_eq_sum_card_fiberwise (f := g₂) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
    simpa [m₂, hcard_H'] using this.symm
  have hp_eq_m₂ : ∀ i j : Fin q₀, p i j = (m₂ (pairIdx (i, j)) : ℝ) / (M' : ℝ) := by
    intro i j
    dsimp only [p, M', n']
    rw [hm₂_eq i j]
    push_cast
    field_simp [hq₀_pos.ne', hk₀_pos.ne', hr_pos.ne']
  have hp_row : ∀ i : Fin q₀, ∑ j : Fin q₀, p i j = 1 / (q₀ : ℝ) := by
    intro i
    dsimp only [p]
    rw [← Finset.sum_div]
    have hsum : ∑ j : Fin q₀, #(Finset.univ.filter fun v : U₀ ↦ c₁ v = i ∧ c₂ v = j) = k₀ := by
      rw [← hc₁ i]
      have := Finset.card_eq_sum_card_fiberwise (f := c₂)
        (s := Finset.univ.filter fun v : U₀ ↦ c₁ v = i) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)
      rw [this]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; ext v; simp [Finset.mem_filter]
    rw [← Nat.cast_sum, hsum]
    have hn'_R : (n' : ℝ) = (q₀ : ℝ) * (k₀ : ℝ) := by exact_mod_cast rfl
    rw [hn'_R]; field_simp [hq₀_pos.ne', hk₀_pos.ne']
  have hp_col : ∀ j : Fin q₀, ∑ i : Fin q₀, p i j = 1 / (q₀ : ℝ) := by
    intro j
    dsimp only [p]
    rw [← Finset.sum_div]
    have hsum : ∑ i : Fin q₀, #(Finset.univ.filter fun v : U₀ ↦ c₁ v = i ∧ c₂ v = j) = k₀ := by
      rw [← hc₂ j]
      have := Finset.card_eq_sum_card_fiberwise (f := c₁)
        (s := Finset.univ.filter fun v : U₀ ↦ c₂ v = j) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)
      rw [this]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; ext v; simp [Finset.mem_filter, and_comm]
    rw [← Nat.cast_sum, hsum]
    have hn'_R : (n' : ℝ) = (q₀ : ℝ) * (k₀ : ℝ) := by exact_mod_cast rfl
    rw [hn'_R]; field_simp [hq₀_pos.ne', hk₀_pos.ne']
  -- Define the set of valid cross-block pairing matrices `b`.
  let goodPair : Fin (q₀ * q₀) → Fin (q₀ * q₀) → Prop := fun u v ↦
    (pairIdx.symm u).1 ≠ (pairIdx.symm v).1 ∧ (pairIdx.symm u).2 ≠ (pairIdx.symm v).2
  let ValidB : Finset (Fin (q₀ * q₀) → Fin (q₀ * q₀) → Fin (M' + 1)) :=
    Finset.univ.filter fun b ↦
      (∀ u v, ¬ goodPair u v → (b u v).1 = 0) ∧
      (∀ u v, (b u v).1 = (b v u).1) ∧
      (∀ u, ∑ v : Fin (q₀ * q₀), (b u v).1 = m₂ u)
  let matOf : Equiv.Perm H' → Fin (q₀ * q₀) → Fin (q₀ * q₀) → Fin (M' + 1) :=
    fun σ u v ↦
      ⟨#(Finset.univ.filter fun x : H' ↦ g₂ x = u ∧ g₂ (σ x) = v),
        Nat.lt_succ_of_le
          ((Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, hcard_H']))⟩
  have hmat_valid : ∀ σ ∈ P_both, matOf σ ∈ ValidB := by
    intro σ hσ
    have hσP : _root_.SimpleGraph.IsPairing σ :=
      _root_.SimpleGraph.mem_pairingFinset.mp (Finset.mem_filter.mp hσ).1
    have hprop : ∀ x : H', c₁ x.1 ≠ c₁ (σ x).1 ∧ c₂ x.1 ≠ c₂ (σ x).1 :=
      (Finset.mem_filter.mp hσ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro u v hng
      apply Finset.card_eq_zero.mpr
      rw [Finset.filter_eq_empty_iff]
      intro x _ ⟨hxu, hxv⟩
      have hu1 : c₁ x.1 = (pairIdx.symm u).1 := by
        have := congrArg (fun z ↦ (pairIdx.symm z).1) hxu; simpa [g₂] using this
      have hu2 : c₂ x.1 = (pairIdx.symm u).2 := by
        have := congrArg (fun z ↦ (pairIdx.symm z).2) hxu; simpa [g₂] using this
      have hv1 : c₁ (σ x).1 = (pairIdx.symm v).1 := by
        have := congrArg (fun z ↦ (pairIdx.symm z).1) hxv; simpa [g₂] using this
      have hv2 : c₂ (σ x).1 = (pairIdx.symm v).2 := by
        have := congrArg (fun z ↦ (pairIdx.symm z).2) hxv; simpa [g₂] using this
      exact hng ⟨by rw [← hu1, ← hv1]; exact (hprop x).1,
        by rw [← hu2, ← hv2]; exact (hprop x).2⟩
    · intro u v
      refine Finset.card_bij (fun x _ ↦ σ x)
        (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hx).2.2, by rw [hσP.1 x]; exact (Finset.mem_filter.mp hx).2.1⟩)
        (fun _ _ _ _ h ↦ σ.injective h)
        (fun y hy ↦ ⟨σ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hy).2.2, by rw [hσP.1 y]; exact (Finset.mem_filter.mp hy).2.1⟩,
          hσP.1 y⟩)
    · intro u
      dsimp only [matOf, m₂]
      have := Finset.card_eq_sum_card_fiberwise (f := fun x : H' ↦ g₂ (σ x))
        (s := Finset.univ.filter fun x : H' ↦ g₂ x = u) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)
      rw [this]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      congr 1; ext x; simp [Finset.mem_filter]
  -- Compute `S_good := ∑_{goodPair u v} (m₂ u / M') * (m₂ v / M')`.
  set S_good : ℝ := 1 - 2 / (q₀ : ℝ) + ∑ i : Fin q₀, ∑ j : Fin q₀, (p i j) ^ 2
  have hS_good_eq :
      ∑ u : Fin (q₀ * q₀), ∑ v : Fin (q₀ * q₀),
        (if goodPair u v then ((m₂ u : ℝ) / (M' : ℝ)) * ((m₂ v : ℝ) / (M' : ℝ)) else 0) =
      S_good := by
    let pU : Fin (q₀ * q₀) → ℝ := fun u ↦ (m₂ u : ℝ) / (M' : ℝ)
    have hpU_pair : ∀ i j : Fin q₀, pU (pairIdx (i, j)) = p i j := fun i j ↦ (hp_eq_m₂ i j).symm
    have hpU_symm : ∀ v : Fin (q₀ * q₀),
        pU v = p (pairIdx.symm v).1 (pairIdx.symm v).2 := fun v ↦ by
      simpa using hpU_pair (pairIdx.symm v).1 (pairIdx.symm v).2
    have hreidx :
        ∑ u : Fin (q₀ * q₀), ∑ v : Fin (q₀ * q₀),
          (if goodPair u v then pU u * pU v else 0) =
        ∑ i : Fin q₀, ∑ j : Fin q₀, ∑ i' : Fin q₀, ∑ j' : Fin q₀,
          if i ≠ i' ∧ j ≠ j' then p i j * p i' j' else 0 := by
      rw [Fintype.sum_equiv pairIdx.symm _ (fun q : Fin q₀ × Fin q₀ ↦
        ∑ v : Fin (q₀ * q₀), if goodPair (pairIdx q) v then pU (pairIdx q) * pU v else 0)
        (fun u ↦ by simp)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fintype.sum_equiv pairIdx.symm _ (fun q' : Fin q₀ × Fin q₀ ↦
        if i ≠ q'.1 ∧ j ≠ q'.2 then p i j * p q'.1 q'.2 else 0)
        (fun v ↦ by simp [goodPair, hpU_pair, hpU_symm])]
      exact Fintype.sum_prod_type _
    rw [hreidx]
    have hind : ∀ (i j i' j' : Fin q₀),
        (if i ≠ i' ∧ j ≠ j' then p i j * p i' j' else 0) =
          p i j * p i' j'
          - (if i = i' then p i j * p i' j' else 0)
          - (if j = j' then p i j * p i' j' else 0)
          + (if i = i' ∧ j = j' then p i j * p i' j' else 0) := by
      intro i j i' j'
      by_cases h1 : i = i' <;> by_cases h2 : j = j' <;> simp [h1, h2]
    simp_rw [hind, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have htot_sum : (∑ i : Fin q₀, ∑ j : Fin q₀, p i j) = 1 := by
      simp_rw [hp_row, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hq₀_pos.ne']
    have h1 : (∑ i : Fin q₀, ∑ j : Fin q₀, ∑ i' : Fin q₀, ∑ j' : Fin q₀, p i j * p i' j') = 1 := by
      have : ∀ i j : Fin q₀, ∑ i' : Fin q₀, ∑ j' : Fin q₀, p i j * p i' j' = p i j := fun i j ↦ by
        simp_rw [← Finset.mul_sum, htot_sum, mul_one]
      simp_rw [this, htot_sum]
    have h2 : (∑ i : Fin q₀, ∑ j : Fin q₀, ∑ i' : Fin q₀, ∑ j' : Fin q₀,
        if i = i' then p i j * p i' j' else 0) = 1 / (q₀ : ℝ) := by
      have hstep : ∀ i j : Fin q₀,
          (∑ i' : Fin q₀, ∑ j' : Fin q₀, if i = i' then p i j * p i' j' else 0) =
            p i j * (1 / (q₀ : ℝ)) := by
        intro i j
        have : ∀ i' : Fin q₀,
            (∑ j' : Fin q₀, if i = i' then p i j * p i' j' else 0) =
              if i = i' then p i j * (1 / (q₀ : ℝ)) else 0 := by
          intro i'
          split_ifs with hi
          · rw [← Finset.mul_sum, hp_row]
          · simp
        simp_rw [this]
        simp
      simp_rw [hstep, ← Finset.sum_mul, htot_sum, one_mul]
    have h3 : (∑ i : Fin q₀, ∑ j : Fin q₀, ∑ i' : Fin q₀, ∑ j' : Fin q₀,
        if j = j' then p i j * p i' j' else 0) = 1 / (q₀ : ℝ) := by
      have hstep : ∀ i j : Fin q₀,
          (∑ i' : Fin q₀, ∑ j' : Fin q₀, if j = j' then p i j * p i' j' else 0) =
            p i j * (1 / (q₀ : ℝ)) := by
        intro i j
        have : ∀ i' : Fin q₀,
            (∑ j' : Fin q₀, if j = j' then p i j * p i' j' else 0) = p i j * p i' j := fun i' ↦ by
          simp [Finset.sum_ite_eq]
        simp_rw [this, ← Finset.mul_sum, hp_col]
      simp_rw [hstep, ← Finset.sum_mul, htot_sum, one_mul]
    have h4 : (∑ i : Fin q₀, ∑ j : Fin q₀, ∑ i' : Fin q₀, ∑ j' : Fin q₀,
        if i = i' ∧ j = j' then p i j * p i' j' else 0) =
        ∑ i : Fin q₀, ∑ j : Fin q₀, (p i j) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have : ∀ i' : Fin q₀,
          (∑ j' : Fin q₀, if i = i' ∧ j = j' then p i j * p i' j' else 0) =
            if i = i' then (p i j) ^ 2 else 0 := by
        intro i'
        split_ifs with hi
        · subst hi
          simp [sq]
        · simp [hi]
      simp_rw [this]
      simp
    rw [h1, h2, h3, h4]
    dsimp only [S_good]; ring
  have hS_good_pos : 0 < S_good := by
    have hsq_nn : 0 ≤ ∑ i : Fin q₀, ∑ j : Fin q₀, (p i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2q : 2 / (q₀ : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hq₀_pos zero_lt_two]
      have : (4 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
      linarith
    dsimp only [S_good]; linarith
  -- Bound each fiber of `matOf` in `P_both`.
  have hfib_bound : ∀ b ∈ ValidB,
      (#((P_both).filter fun σ ↦ matOf σ = b) : ℝ) / (#P_U : ℝ) ≤
        B ^ (q₀ ^ 2 + 1) * S_good ^ hM' := by
    intro b hb
    obtain ⟨_, hb_good, hb_sym, hb_row⟩ := Finset.mem_filter.mp hb
    have hb_diag : ∀ u, (b u u).1 = 0 := fun u ↦ hb_good u u (fun h ↦ h.1 rfl)
    let bN : Fin (q₀ * q₀) → Fin (q₀ * q₀) → ℕ := fun u v ↦ (b u v).1
    have hsub : (P_both).filter (fun σ ↦ matOf σ = b) ⊆
        P_U.filter fun σ ↦
          ∀ u v, #(Finset.univ.filter fun x : H' ↦ g₂ x = u ∧ g₂ (σ x) = v) = bN u v := by
      intro σ hσ
      obtain ⟨hσ12, hσm⟩ := Finset.mem_filter.mp hσ
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hσ12).1, fun u v ↦ ?_⟩
      have := congrArg (fun f ↦ (f u v).1) hσm
      simpa [matOf, bN] using this
    set Pb := P_U.filter fun σ ↦
      ∀ u v, #(Finset.univ.filter fun x : H' ↦ g₂ x = u ∧ g₂ (σ x) = v) = bN u v
    have hcard_le : #((P_both).filter fun σ ↦ matOf σ = b) ≤ #Pb :=
      Finset.card_le_card hsub
    have hmat_eq := card_pairingFinset_matrix_eq g₂ bN hb_diag hb_sym hb_row
    have hmat_R : (#Pb : ℝ) *
        (∏ q ∈ Finset.univ.filter (fun q : Fin (q₀ * q₀) × Fin (q₀ * q₀) ↦ q.1 < q.2),
          ((bN q.1 q.2).factorial : ℝ)) =
        ∏ u : Fin (q₀ * q₀), ((m₂ u).factorial : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) hmat_eq
      simpa [Pb, m₂, Nat.cast_prod] using this
    set Slt := Finset.univ.filter (fun q : Fin (q₀ * q₀) × Fin (q₀ * q₀) ↦ q.1 < q.2)
    -- Stirling upper bound on numerator `∏ u, m₂ u !`, lower bound on denominator.
    have hnum_hi : (∏ u : Fin (q₀ * q₀), ((m₂ u).factorial : ℝ)) ≤
        B ^ (q₀ ^ 2) * (Real.exp 1) ^ (-((M' : ℝ))) *
          ∏ u : Fin (q₀ * q₀), (m₂ u : ℝ) ^ m₂ u := by
      have hterm : ∀ u : Fin (q₀ * q₀), ((m₂ u).factorial : ℝ) ≤
          B * ((m₂ u : ℝ) / Real.exp 1) ^ m₂ u := fun u ↦ by
        have hle_M' : m₂ u ≤ M' := by
          rw [← hm₂_sum]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
        exact (factorial_le_exp_mul_succ_mul (m₂ u)).trans
          (mul_le_mul_of_nonneg_right (hB_bound (m₂ u) hle_M') (by positivity))
      calc (∏ u : Fin (q₀ * q₀), ((m₂ u).factorial : ℝ))
          ≤ ∏ u : Fin (q₀ * q₀), (B * ((m₂ u : ℝ) / Real.exp 1) ^ m₂ u) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun u _ ↦ hterm u)
        _ = B ^ (q₀ ^ 2) * ∏ u : Fin (q₀ * q₀), ((m₂ u : ℝ) ^ m₂ u / (Real.exp 1) ^ m₂ u) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              sq]
            congr 1
            refine Finset.prod_congr rfl fun u _ ↦ div_pow _ _ _
        _ = B ^ (q₀ ^ 2) * (Real.exp 1) ^ (-((M' : ℝ))) *
              ∏ u : Fin (q₀ * q₀), (m₂ u : ℝ) ^ m₂ u := by
            rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hm₂_sum,
              Real.rpow_neg (Real.exp_pos 1).le, Real.rpow_natCast]
            ring
    have hb_sum_lt : 2 * ∑ q ∈ Slt, bN q.1 q.2 = M' := by
      have htot : ∑ u : Fin (q₀ * q₀), ∑ v : Fin (q₀ * q₀), bN u v = M' := by
        calc ∑ u : Fin (q₀ * q₀), ∑ v : Fin (q₀ * q₀), bN u v
            = ∑ u : Fin (q₀ * q₀), m₂ u := Finset.sum_congr rfl fun u _ ↦ hb_row u
          _ = M' := hm₂_sum
      rw [← Fintype.sum_prod_type'] at htot
      let Sgt := Finset.univ.filter (fun q : Fin (q₀ * q₀) × Fin (q₀ * q₀) ↦ q.2 < q.1)
      let Seq := Finset.univ.filter (fun q : Fin (q₀ * q₀) × Fin (q₀ * q₀) ↦ q.1 = q.2)
      have hd1 : Disjoint Slt Sgt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
      have hd2 : Disjoint (Slt ∪ Sgt) Seq := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
        have heq := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h | h
        · exact (ne_of_lt (Finset.mem_filter.mp h).2) heq
        · exact (ne_of_gt (Finset.mem_filter.mp h).2) heq
      have hu : (Finset.univ : Finset (Fin (q₀ * q₀) × Fin (q₀ * q₀))) = (Slt ∪ Sgt) ∪ Seq := by
        ext ⟨u, v⟩
        simp only [Slt, Sgt, Seq, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
          true_and, true_iff]
        rcases lt_trichotomy u v with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      have hSeq0 : ∑ q ∈ Seq, bN q.1 q.2 = 0 :=
        Finset.sum_eq_zero fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2]; exact hb_diag q.2
      have hSgt_eq : ∑ q ∈ Sgt, bN q.1 q.2 = ∑ q ∈ Slt, bN q.1 q.2 :=
        Finset.sum_bij (fun q _ ↦ (q.2, q.1))
          (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩)
          (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun q hq ↦ ⟨(q.2, q.1),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩)
          (fun q _ ↦ hb_sym q.1 q.2)
      rw [hu, Finset.sum_union hd2, Finset.sum_union hd1, hSeq0, add_zero, hSgt_eq] at htot
      omega
    have hsum_lt_eq : ∑ q ∈ Slt, bN q.1 q.2 = hM' := by omega
    have hden_lo :
        (B⁻¹ * (Real.exp 1) ^ (-((M' : ℝ))) * (M' : ℝ) ^ hM' *
          ∏ q ∈ Slt, (bN q.1 q.2 : ℝ) ^ bN q.1 q.2) ≤
        (#P_U : ℝ) * ∏ q ∈ Slt, ((bN q.1 q.2).factorial : ℝ) := by
      have hPU_lo : B⁻¹ * ((M' : ℝ) / Real.exp 1) ^ hM' ≤ (#P_U : ℝ) := by
        have h := (card_pairingFinset_bounds hhM'_pos (hcard_H'.trans hM'_eq)).1
        rw [← hM'_eq] at h
        have hBM' : Real.exp 1 * (M' : ℝ) ≤ B := by
          have h1 : Real.exp 1 * (M' : ℝ) ≤ Real.exp 1 * ((M' : ℝ) + 1) := by
            nlinarith [Real.exp_pos 1]
          exact h1.trans (hB_bound M' le_rfl)
        have hinv : B⁻¹ ≤ (Real.exp 1 * (M' : ℝ))⁻¹ :=
          inv_anti₀ (mul_pos (Real.exp_pos 1) (Nat.cast_pos.mpr hM'_pos)) hBM'
        exact (mul_le_mul_of_nonneg_right hinv (by positivity)).trans h
      have hbfac_lo :
          (Real.exp 1) ^ (-((hM' : ℝ))) * ∏ q ∈ Slt, (bN q.1 q.2 : ℝ) ^ bN q.1 q.2 ≤
            ∏ q ∈ Slt, ((bN q.1 q.2).factorial : ℝ) := by
        calc (Real.exp 1) ^ (-((hM' : ℝ))) * ∏ q ∈ Slt, (bN q.1 q.2 : ℝ) ^ bN q.1 q.2
            = (∏ q ∈ Slt, (bN q.1 q.2 : ℝ) ^ bN q.1 q.2) / (Real.exp 1) ^ hM' := by
              rw [Real.rpow_neg (Real.exp_pos 1).le, Real.rpow_natCast, inv_mul_eq_div]
          _ = ∏ q ∈ Slt, ((bN q.1 q.2 : ℝ) / Real.exp 1) ^ bN q.1 q.2 := by
              rw [← hsum_lt_eq, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
              refine Finset.prod_congr rfl fun q _ ↦ (div_pow _ _ _).symm
          _ ≤ ∏ q ∈ Slt, ((bN q.1 q.2).factorial : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
                (fun q _ ↦ config_pow_div_exp_le_factorial _)
      have hmul := mul_le_mul hPU_lo hbfac_lo (by positivity) (Nat.cast_nonneg _)
      refine (le_of_eq ?_).trans hmul
      rw [div_pow, Real.rpow_neg (Real.exp_pos 1).le, Real.rpow_neg (Real.exp_pos 1).le,
        Real.rpow_natCast, Real.rpow_natCast, hM'_eq, two_mul, pow_add]
      field_simp [(Real.exp_pos 1).ne', hB_pos.ne']
    -- KL bound on `(∏ u, (m₂ u)^m₂ u) / ((M')^hM' * ∏_{q ∈ Slt} (bN q)^bN q) ≤ S_good ^ hM'`.
    have hkl_ratio :
        (∏ u : Fin (q₀ * q₀), (m₂ u : ℝ) ^ m₂ u) ≤
          S_good ^ hM' * ((M' : ℝ) ^ hM' * ∏ q ∈ Slt, (bN q.1 q.2 : ℝ) ^ bN q.1 q.2) := by
      have hM'_R_pos : (0 : ℝ) < (M' : ℝ) := Nat.cast_pos.mpr hM'_pos
      let E := Finset.univ.filter fun q : Fin (q₀ * q₀) × Fin (q₀ * q₀) ↦ goodPair q.1 q.2
      let Q : Fin (q₀ * q₀) × Fin (q₀ * q₀) → ℝ := fun q ↦ (bN q.1 q.2 : ℝ) / (M' : ℝ)
      let P : Fin (q₀ * q₀) × Fin (q₀ * q₀) → ℝ := fun q ↦
        ((m₂ q.1 : ℝ) / (M' : ℝ)) * ((m₂ q.2 : ℝ) / (M' : ℝ))
      have hQ_sum : ∑ q ∈ E, Q q = 1 := by
        have htot : ∑ q : Fin (q₀ * q₀) × Fin (q₀ * q₀), (bN q.1 q.2 : ℝ) = (M' : ℝ) := by
          rw [Fintype.sum_prod_type]
          have : ∀ u, ∑ v : Fin (q₀ * q₀), (bN u v : ℝ) = (m₂ u : ℝ) := fun u ↦ by
            exact_mod_cast hb_row u
          simp_rw [this]
          exact_mod_cast hm₂_sum
        have hsub_sum : ∑ q ∈ E, (bN q.1 q.2 : ℝ) =
            ∑ q : Fin (q₀ * q₀) × Fin (q₀ * q₀), (bN q.1 q.2 : ℝ) := by
          refine Finset.sum_subset (Finset.subset_univ E) fun q _ hq ↦ ?_
          have hng : ¬ goodPair q.1 q.2 := by simpa [E] using hq
          have h0 : bN q.1 q.2 = 0 := hb_good q.1 q.2 hng
          simp [h0]
        dsimp only [Q]
        rw [← Finset.sum_div, hsub_sum, htot, div_self hM'_R_pos.ne']
      have hP_sum : ∑ q ∈ E, P q = S_good := by
        rw [← hS_good_eq, ← Fintype.sum_prod_type']
        rw [Finset.sum_filter]
      have hP_pos_of_Q : ∀ q ∈ E, 0 < Q q → 0 < P q := by
        intro q _ hQq
        have hb_pos : 0 < bN q.1 q.2 := by
          by_contra h0; have : bN q.1 q.2 = 0 := by omega
          simp [Q, this] at hQq
        have hm1 : 0 < m₂ q.1 := by
          rw [← hb_row q.1]
          exact lt_of_lt_of_le hb_pos
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q.2))
        have hm2 : 0 < m₂ q.2 := by
          rw [← hb_row q.2]
          exact lt_of_lt_of_le (hb_sym q.1 q.2 ▸ hb_pos)
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q.1))
        dsimp only [P]
        exact mul_pos (div_pos (Nat.cast_pos.mpr hm1) hM'_R_pos)
          (div_pos (Nat.cast_pos.mpr hm2) hM'_R_pos)
      have hkl := kl_sum_le_log_sum E Q P
        (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) hM'_R_pos.le) hQ_sum
        (fun _ _ ↦ mul_nonneg (div_nonneg (Nat.cast_nonneg _) hM'_R_pos.le)
          (div_nonneg (Nat.cast_nonneg _) hM'_R_pos.le))
        hP_pos_of_Q (hP_sum ▸ hS_good_pos)
      rw [hP_sum] at hkl
      -- Convert `hkl` into the product inequality via `Real.exp`.
      have hprod_pos_b : 0 < ∏ q ∈ Slt, (bN q.1 q.2 : ℝ) ^ bN q.1 q.2 :=
        Finset.prod_pos fun q _ ↦ by
          rcases Nat.eq_zero_or_pos (bN q.1 q.2) with h0 | hp
          · simp [h0]
          · exact pow_pos (Nat.cast_pos.mpr hp) _
      have hprod_pos_m : 0 < ∏ u : Fin (q₀ * q₀), (m₂ u : ℝ) ^ m₂ u :=
        Finset.prod_pos fun u _ ↦ by
          rcases Nat.eq_zero_or_pos (m₂ u) with h0 | hp
          · simp [h0]
          · exact pow_pos (Nat.cast_pos.mpr hp) _
      have hlog_lhs :
          Real.log ((∏ u : Fin (q₀ * q₀), (m₂ u : ℝ) ^ m₂ u) /
            ((M' : ℝ) ^ hM' * ∏ q ∈ Slt, (bN q.1 q.2 : ℝ) ^ bN q.1 q.2)) =
          (hM' : ℝ) * ∑ q ∈ E, Q q * Real.log (P q / Q q) := by
        have hterm_log : ∀ q ∈ E, Q q * Real.log (P q / Q q) =
            Q q * Real.log ((m₂ q.1 : ℝ) / (M' : ℝ)) +
            Q q * Real.log ((m₂ q.2 : ℝ) / (M' : ℝ)) -
            Q q * Real.log (Q q) := by
          intro q hq
          rcases eq_or_lt_of_le (div_nonneg (Nat.cast_nonneg (bN q.1 q.2)) hM'_R_pos.le) with
            hQ0 | hQ_pos
          · change 0 = Q q at hQ0; simp [← hQ0]
          · have hPq := hP_pos_of_Q q hq hQ_pos
            have hm1_pos : (0 : ℝ) < (m₂ q.1 : ℝ) / (M' : ℝ) := by
              by_contra hle; push Not at hle
              have h0 : (m₂ q.1 : ℝ) / (M' : ℝ) = 0 :=
                le_antisymm hle (div_nonneg (Nat.cast_nonneg _) hM'_R_pos.le)
              simp [P, h0] at hPq
            have hm2_pos : (0 : ℝ) < (m₂ q.2 : ℝ) / (M' : ℝ) := by
              by_contra hle; push Not at hle
              have h0 : (m₂ q.2 : ℝ) / (M' : ℝ) = 0 :=
                le_antisymm hle (div_nonneg (Nat.cast_nonneg _) hM'_R_pos.le)
              simp [P, h0] at hPq
            rw [Real.log_div hPq.ne' hQ_pos.ne', Real.log_mul hm1_pos.ne' hm2_pos.ne']
            ring
        rw [Finset.sum_congr rfl hterm_log, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        -- Rewrite each of the three sums over `E` as sums over `univ`.
        have hE_to_univ : ∀ f : Fin (q₀ * q₀) × Fin (q₀ * q₀) → ℝ,
            (∀ q, ¬ goodPair q.1 q.2 → f q = 0) →
            ∑ q ∈ E, f q = ∑ q : Fin (q₀ * q₀) × Fin (q₀ * q₀), f q := fun f hf ↦
          Finset.sum_subset (Finset.subset_univ E) fun q _ hq ↦ hf q (by simpa [E] using hq)
        have hsum1 : ∑ q ∈ E, Q q * Real.log ((m₂ q.1 : ℝ) / (M' : ℝ)) =
            ∑ u : Fin (q₀ * q₀), ((m₂ u : ℝ) / (M' : ℝ)) * Real.log ((m₂ u : ℝ) / (M' : ℝ)) := by
          rw [hE_to_univ _ (fun q hq ↦ by simp [Q, bN, hb_good q.1 q.2 hq]), Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          dsimp only
          rw [← Finset.sum_mul]
          congr 1
          dsimp only [Q]; rw [← Finset.sum_div, ← Nat.cast_sum]
          exact congrArg (fun x : ℕ ↦ (x : ℝ) / (M' : ℝ)) (hb_row u)
        have hsum2 : ∑ q ∈ E, Q q * Real.log ((m₂ q.2 : ℝ) / (M' : ℝ)) =
            ∑ v : Fin (q₀ * q₀), ((m₂ v : ℝ) / (M' : ℝ)) * Real.log ((m₂ v : ℝ) / (M' : ℝ)) := by
          rw [hE_to_univ _ (fun q hq ↦ by simp [Q, bN, hb_good q.1 q.2 hq]), Fintype.sum_prod_type,
            Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          dsimp only
          rw [← Finset.sum_mul]
          congr 1
          dsimp only [Q]; rw [← Finset.sum_div, ← Nat.cast_sum]
          have hcol : ∑ u : Fin (q₀ * q₀), bN u v = m₂ v := by
            rw [← hb_row v]; exact Finset.sum_congr rfl fun u _ ↦ hb_sym u v
          exact congrArg (fun x : ℕ ↦ (x : ℝ) / (M' : ℝ)) hcol
        have hsum3 : ∑ q ∈ E, Q q * Real.log (Q q) =
            2 * ∑ q ∈ Slt, Q q * Real.log (Q q) := by
          rw [hE_to_univ _ (fun q hq ↦ by simp [Q, bN, hb_good q.1 q.2 hq])]
          let Sgt := Finset.univ.filter (fun q : Fin (q₀ * q₀) × Fin (q₀ * q₀) ↦ q.2 < q.1)
          let Seq := Finset.univ.filter (fun q : Fin (q₀ * q₀) × Fin (q₀ * q₀) ↦ q.1 = q.2)
          have hd1 : Disjoint Slt Sgt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
          have hd2 : Disjoint (Slt ∪ Sgt) Seq := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
            have heq := (Finset.mem_filter.mp h2).2
            rcases Finset.mem_union.mp h1 with h | h
            · exact (ne_of_lt (Finset.mem_filter.mp h).2) heq
            · exact (ne_of_gt (Finset.mem_filter.mp h).2) heq
          have hu : (Finset.univ : Finset (Fin (q₀ * q₀) × Fin (q₀ * q₀))) = (Slt ∪ Sgt) ∪ Seq := by
            ext ⟨u, v⟩
            simp only [Slt, Sgt, Seq, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
              true_and, true_iff]
            rcases lt_trichotomy u v with h | h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr h
            · exact Or.inl (Or.inr h)
          have hSeq0 : ∑ q ∈ Seq, Q q * Real.log (Q q) = 0 :=
            Finset.sum_eq_zero fun q hq ↦ by
              have := (Finset.mem_filter.mp hq).2; simp [Q, bN, this, hb_diag]
          have hSgt_eq : ∑ q ∈ Sgt, Q q * Real.log (Q q) = ∑ q ∈ Slt, Q q * Real.log (Q q) :=
            Finset.sum_bij (fun q _ ↦ (q.2, q.1))
              (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩)
              (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
              (fun q hq ↦ ⟨(q.2, q.1),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩)
              (fun q _ ↦ by simp [Q, bN, hb_sym q.1 q.2])
          rw [hu, Finset.sum_union hd2, Finset.sum_union hd1, hSeq0, add_zero, hSgt_eq, two_mul]
        rw [hsum1, hsum2, hsum3]
        have hM'_two : (M' : ℝ) = 2 * (hM' : ℝ) := by exact_mod_cast hM'_eq
        have hlog_m : Real.log (∏ u : Fin (q₀ * q₀), (m₂ u : ℝ) ^ m₂ u) =
            ∑ u : Fin (q₀ * q₀), (m₂ u : ℝ) * Real.log (m₂ u : ℝ) := by
          rw [Real.log_prod fun u _ ↦ by
            rcases Nat.eq_zero_or_pos (m₂ u) with h0 | hp
            · simp [h0]
            · exact (pow_pos (Nat.cast_pos.mpr hp) _).ne']
          refine Finset.sum_congr rfl fun u _ ↦ by rw [Real.log_pow]
        have hlog_b : Real.log (∏ q ∈ Slt, (bN q.1 q.2 : ℝ) ^ bN q.1 q.2) =
            ∑ q ∈ Slt, (bN q.1 q.2 : ℝ) * Real.log (bN q.1 q.2 : ℝ) := by
          rw [Real.log_prod fun q _ ↦ by
            rcases Nat.eq_zero_or_pos (bN q.1 q.2) with h0 | hp
            · simp [h0]
            · exact (pow_pos (Nat.cast_pos.mpr hp) _).ne']
          refine Finset.sum_congr rfl fun q _ ↦ by rw [Real.log_pow]
        rw [Real.log_div hprod_pos_m.ne' (mul_pos (pow_pos hM'_R_pos hM') hprod_pos_b).ne',
          Real.log_mul (pow_pos hM'_R_pos hM').ne' hprod_pos_b.ne', Real.log_pow, hlog_m, hlog_b]
        have hm_expand :
            (M' : ℝ) * ∑ u : Fin (q₀ * q₀),
              ((m₂ u : ℝ) / (M' : ℝ)) * Real.log ((m₂ u : ℝ) / (M' : ℝ)) =
            (∑ u : Fin (q₀ * q₀), (m₂ u : ℝ) * Real.log (m₂ u : ℝ)) -
              (M' : ℝ) * Real.log (M' : ℝ) := by
          rw [Finset.mul_sum]
          have hcongr : ∀ u : Fin (q₀ * q₀),
              (M' : ℝ) * (((m₂ u : ℝ) / (M' : ℝ)) * Real.log ((m₂ u : ℝ) / (M' : ℝ))) =
                (m₂ u : ℝ) * Real.log (m₂ u : ℝ) - (m₂ u : ℝ) * Real.log (M' : ℝ) := by
            intro u
            rcases Nat.eq_zero_or_pos (m₂ u) with h0 | hp
            · simp [h0]
            · rw [Real.log_div (Nat.cast_pos.mpr hp).ne' hM'_R_pos.ne']
              field_simp [hM'_R_pos.ne']
          rw [Finset.sum_congr rfl (fun u _ ↦ hcongr u), Finset.sum_sub_distrib,
            ← Finset.sum_mul, ← Nat.cast_sum, hm₂_sum]
        have hb_expand :
            (M' : ℝ) * ∑ q ∈ Slt, Q q * Real.log (Q q) =
            (∑ q ∈ Slt, (bN q.1 q.2 : ℝ) * Real.log (bN q.1 q.2 : ℝ)) -
              (hM' : ℝ) * Real.log (M' : ℝ) := by
          rw [Finset.mul_sum]
          have hcongr : ∀ q ∈ Slt,
              (M' : ℝ) * (Q q * Real.log (Q q)) =
                (bN q.1 q.2 : ℝ) * Real.log (bN q.1 q.2 : ℝ) -
                  (bN q.1 q.2 : ℝ) * Real.log (M' : ℝ) := by
            intro q _
            rcases Nat.eq_zero_or_pos (bN q.1 q.2) with h0 | hp
            · simp [Q, h0]
            · dsimp only [Q]
              rw [Real.log_div (Nat.cast_pos.mpr hp).ne' hM'_R_pos.ne']
              field_simp [hM'_R_pos.ne']
          rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, ← Finset.sum_mul,
            ← Nat.cast_sum, hsum_lt_eq]
        have hM_log : (M' : ℝ) * Real.log (M' : ℝ) = 2 * ((hM' : ℝ) * Real.log (M' : ℝ)) := by
          rw [hM'_two]; ring
        have hlin : (hM' : ℝ) * (∑ u : Fin (q₀ * q₀), ((m₂ u : ℝ) / (M' : ℝ)) *
              Real.log ((m₂ u : ℝ) / (M' : ℝ)) +
            ∑ v : Fin (q₀ * q₀), ((m₂ v : ℝ) / (M' : ℝ)) * Real.log ((m₂ v : ℝ) / (M' : ℝ)) -
            2 * ∑ q ∈ Slt, Q q * Real.log (Q q)) =
          (M' : ℝ) * ∑ u : Fin (q₀ * q₀), ((m₂ u : ℝ) / (M' : ℝ)) *
              Real.log ((m₂ u : ℝ) / (M' : ℝ)) -
          (M' : ℝ) * ∑ q ∈ Slt, Q q * Real.log (Q q) := by rw [hM'_two]; ring
        linarith [hm_expand, hb_expand, hM_log, hlin]
      have hle_exp :
          (∏ u : Fin (q₀ * q₀), (m₂ u : ℝ) ^ m₂ u) /
            ((M' : ℝ) ^ hM' * ∏ q ∈ Slt, (bN q.1 q.2 : ℝ) ^ bN q.1 q.2) ≤
          S_good ^ hM' := by
        have h1 : Real.log ((∏ u : Fin (q₀ * q₀), (m₂ u : ℝ) ^ m₂ u) /
            ((M' : ℝ) ^ hM' * ∏ q ∈ Slt, (bN q.1 q.2 : ℝ) ^ bN q.1 q.2)) ≤
            Real.log (S_good ^ hM') := by
          rw [hlog_lhs, Real.log_pow]
          exact mul_le_mul_of_nonneg_left hkl (Nat.cast_nonneg hM')
        have hpos_lhs : 0 < (∏ u : Fin (q₀ * q₀), (m₂ u : ℝ) ^ m₂ u) /
            ((M' : ℝ) ^ hM' * ∏ q ∈ Slt, (bN q.1 q.2 : ℝ) ^ bN q.1 q.2) :=
          div_pos hprod_pos_m (mul_pos (pow_pos hM'_R_pos hM') hprod_pos_b)
        exact (Real.log_le_log_iff hpos_lhs (pow_pos hS_good_pos hM')).mp h1
      exact (div_le_iff₀ (mul_pos (pow_pos hM'_R_pos hM') hprod_pos_b)).mp hle_exp
    -- Combine `hnum_hi`, `hden_lo`, `hkl_ratio` to bound `#Pb / #P_U`.
    have hPb_le : (#Pb : ℝ) / (#P_U : ℝ) ≤ B ^ (q₀ ^ 2 + 1) * S_good ^ hM' := by
      have hfac_pos : 0 < ∏ q ∈ Slt, ((bN q.1 q.2).factorial : ℝ) :=
        Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hPU_pos_R : (0 : ℝ) < (#P_U : ℝ) := Nat.cast_pos.mpr hP_U_pos
      rw [div_le_iff₀ hPU_pos_R]
      refine le_of_mul_le_mul_right ?_ hfac_pos
      calc (#Pb : ℝ) * ∏ q ∈ Slt, ((bN q.1 q.2).factorial : ℝ)
          = ∏ u : Fin (q₀ * q₀), ((m₂ u).factorial : ℝ) := hmat_R
        _ ≤ B ^ (q₀ ^ 2) * (Real.exp 1) ^ (-((M' : ℝ))) *
              ∏ u : Fin (q₀ * q₀), (m₂ u : ℝ) ^ m₂ u := hnum_hi
        _ ≤ B ^ (q₀ ^ 2) * (Real.exp 1) ^ (-((M' : ℝ))) *
              (S_good ^ hM' * ((M' : ℝ) ^ hM' * ∏ q ∈ Slt, (bN q.1 q.2 : ℝ) ^ bN q.1 q.2)) :=
            mul_le_mul_of_nonneg_left hkl_ratio (by positivity)
        _ = B ^ (q₀ ^ 2 + 1) * S_good ^ hM' *
              (B⁻¹ * (Real.exp 1) ^ (-((M' : ℝ))) * (M' : ℝ) ^ hM' *
                ∏ q ∈ Slt, (bN q.1 q.2 : ℝ) ^ bN q.1 q.2) := by
            rw [pow_succ]; field_simp [hB_pos.ne']; ring
        _ ≤ B ^ (q₀ ^ 2 + 1) * S_good ^ hM' *
              ((#P_U : ℝ) * ∏ q ∈ Slt, ((bN q.1 q.2).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hden_lo (by positivity)
        _ = B ^ (q₀ ^ 2 + 1) * S_good ^ hM' * (#P_U : ℝ) *
              ∏ q ∈ Slt, ((bN q.1 q.2).factorial : ℝ) := by ring
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (Nat.cast_nonneg _)).trans hPb_le
  -- Sum over `b ∈ ValidB`.
  have hValidB_card : (#ValidB : ℝ) ≤ B ^ (q₀ ^ 4) := by
    have hle : #ValidB ≤ (M' + 1) ^ (q₀ ^ 4) := by
      calc #ValidB ≤ #(Finset.univ : Finset (Fin (q₀ * q₀) → Fin (q₀ * q₀) → Fin (M' + 1))) :=
            Finset.card_filter_le _ _
        _ = (M' + 1) ^ (q₀ ^ 4) := by
            simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
            rw [← pow_mul]; congr 1; ring
    have hM'B : ((M' + 1 : ℕ) : ℝ) ≤ B := hB_M'
    calc (#ValidB : ℝ) ≤ (((M' + 1 : ℕ) : ℝ)) ^ (q₀ ^ 4) := by exact_mod_cast hle
      _ ≤ B ^ (q₀ ^ 4) := pow_le_pow_left₀ (by positivity) hM'B _
  have hfiber_sum : #(P_both) =
      ∑ b ∈ ValidB, #((P_both).filter fun σ ↦ matOf σ = b) :=
    Finset.card_eq_sum_card_fiberwise (fun σ hσ ↦ hmat_valid σ hσ)
  calc (#(P_both) : ℝ) / (#P_U : ℝ)
      = ∑ b ∈ ValidB, (#((P_both).filter fun σ ↦ matOf σ = b) : ℝ) / (#P_U : ℝ) := by
        rw [hfiber_sum, Nat.cast_sum, Finset.sum_div]
    _ ≤ ∑ _b ∈ ValidB, (B ^ (q₀ ^ 2 + 1) * S_good ^ hM') := Finset.sum_le_sum hfib_bound
    _ = (#ValidB : ℝ) * (B ^ (q₀ ^ 2 + 1) * S_good ^ hM') := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ B ^ (q₀ ^ 4) * (B ^ (q₀ ^ 2 + 1) * S_good ^ hM') :=
        mul_le_mul_of_nonneg_right hValidB_card (by positivity)
    _ = B ^ (q₀ ^ 4 + q₀ ^ 2 + 1) * S_good ^ hM' := by rw [← mul_assoc, ← pow_add]; ring_nf

end PaperLib.SimpleGraph
