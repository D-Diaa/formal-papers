module

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.StructuralDecomposition.TMinor
public import PaperLib.Combinatorics.StructuralDecomposition.TPerfect

import PaperLib.Combinatorics.StructuralDecomposition.TMinorPerfection
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Odd-Wheel Obstructions to t-Perfection

This module proves under standard Lean axioms that odd wheel graphs `wheelGraph n` (`3 ≤ n`,
`Odd n`) are not t-perfect, and combines this with the Gerards–Shepherd theorem
(`PaperLib.SimpleGraph.IsTPerfect.isTMinor`) to conclude that no t-perfect simple graph contains
an odd wheel
as a t-minor.

## Main declarations

* `PaperLib.SimpleGraph.not_isTPerfect_wheelGraph_of_odd`: for odd `n ≥ 3`, `wheelGraph n` is
  not t-perfect.
* `PaperLib.SimpleGraph.IsTPerfect.not_isTMinor_wheelGraph_of_odd`: no t-perfect graph contains
  an odd
  wheel as a t-minor.
* `PaperLib.SimpleGraph.not_isTPerfect_wheelGraph_five`,
  `PaperLib.SimpleGraph.not_isTMinor_wheelGraph_three_top_fin_three`: concrete witnesses.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Odd-Wheel Non-t-Perfection and t-Minor Exclusion -/

section OddWheels

private lemma length_ge_of_isCycle_cycleGraph {n : ℕ} (hn3 : 3 ≤ n) {u : Fin n}
    {c : (cycleGraph n).Walk u u} (hc : c.IsCycle) : n ≤ c.length := by
  have : NeZero n := ⟨by omega⟩
  have hstep : ∀ i ∈ c.support, i + 1 ∈ c.support := by
    intro i hi
    let c' := c.rotate i hi
    have hc' : c'.IsCycle := (Walk.isCycle_rotate hi).mpr hc
    have h3 : 3 ≤ c'.length := hc'.three_le_length
    have hsnd_ne : c'.snd ≠ c'.penultimate := fun h ↦ by
      have hinj := hc'.getVert_injOn' (x₁ := 1) (x₂ := c'.length - 1)
        (by change 1 ≤ c'.length - 1; omega) (by change c'.length - 1 ≤ c'.length - 1; omega) h
      omega
    have hadj_snd : (cycleGraph n).Adj i c'.snd := c'.adj_snd hc'.not_nil
    have hadj_pen : (cycleGraph n).Adj i c'.penultimate := (Walk.adj_penultimate hc'.not_nil).symm
    have h1 := TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj_snd
    have h2 := TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj_pen
    have hi1_c' : i + 1 ∈ c'.support := by
      rcases h1 with hs | hs
      · rw [← hs]; exact c'.getVert_mem_support 1
      · rcases h2 with hp | hp
        · rw [← hp]; exact c'.getVert_mem_support (c'.length - 1)
        · exfalso
          exact hsnd_ne (add_right_cancel (hs.symm.trans hp))
    have hmem_tail : i + 1 ∈ c'.support.tail := by
      rcases hc'_eq : c' with _ | ⟨_, q⟩
      · exact absurd hc'_eq hc'.ne_nil
      · rw [hc'_eq] at hi1_c'
        rw [Walk.support_cons, List.mem_cons] at hi1_c'
        simp only [Walk.support_cons, List.tail_cons]
        exact hi1_c'.elim (fun h ↦ by rw [h]; exact q.end_mem_support) id
    have hmem_c : i + 1 ∈ c.support.tail :=
      (Walk.support_rotate c i hi).perm.mem_iff.mp (by simpa [c'] using hmem_tail)
    exact List.mem_of_mem_tail hmem_c
  let step : ℕ → Fin n := Nat.rec u fun _ x ↦ x + 1
  have hall : ∀ k : ℕ, step k ∈ c.support := by
    intro k
    induction k with
    | zero => exact c.start_mem_support
    | succ k ih => exact hstep _ ih
  have h1val : (1 : Fin n).1 = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hstep_val : ∀ k : ℕ, (step k).1 = (u.1 + k) % n := by
    intro k
    induction k with
    | zero => simp [step, Nat.mod_eq_of_lt u.2]
    | succ k ih =>
      change (step k + 1).1 = (u.1 + (k + 1)) % n
      rw [Fin.val_add, ih, h1val, Nat.mod_add_mod, Nat.add_assoc]
  have hsub : ∀ j : Fin n, j ∈ c.support.tail := by
    intro j
    have hj : j ∈ c.support := by
      let k : ℕ := if u.1 ≤ j.1 then j.1 - u.1 else j.1 + n - u.1
      have hk_eq : step k = j := by
        apply Fin.ext
        rw [hstep_val]
        by_cases huj : u.1 ≤ j.1
        · simp only [k, huj, ↓reduceIte]
          rw [show u.1 + (j.1 - u.1) = j.1 by omega, Nat.mod_eq_of_lt j.2]
        · simp only [k, huj, ↓reduceIte]
          rw [show u.1 + (j.1 + n - u.1) = j.1 + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt j.2]
      exact hk_eq ▸ hall k
    cases c with
    | nil => exact absurd rfl hc.ne_nil
    | cons _ q =>
      simp only [Walk.support_cons, List.tail_cons, List.mem_cons] at hj ⊢
      exact hj.elim (fun h ↦ h ▸ q.end_mem_support) id
  have hlen : c.support.tail.length = c.length := by
    rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel]
  have hcard' : n ≤ c.support.tail.length := by
    have h1 := List.toFinset_card_of_nodup hc.support_nodup
    have h2 : (Finset.univ : Finset (Fin n)) ⊆ c.support.tail.toFinset :=
      fun j _ ↦ List.mem_toFinset.mpr (hsub j)
    have h3 := Finset.card_le_card h2
    simp only [Finset.card_univ, Fintype.card_fin] at h3
    omega
  omega

/-- For every odd `n ≥ 3`, the wheel graph `wheelGraph n` is not t-perfect. -/
theorem not_isTPerfect_wheelGraph_of_odd {n : ℕ} (hn3 : 3 ≤ n) (hodd : Odd n) :
    ¬ IsTPerfect (wheelGraph n) := by
  classical
  obtain ⟨k, hk⟩ := hodd
  have : NeZero n := ⟨by omega⟩
  have hk1 : 1 ≤ k := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let x : Option (Fin n) → ℝ
    | none => (1 : ℝ) / (n : ℝ)
    | some _ => (k : ℝ) / (n : ℝ)
  have hx_t : x ∈ tStableSetPolytope (wheelGraph n) := by
    rw [mem_tStableSetPolytope_iff]
    refine ⟨fun v ↦ ?_, fun a b hab ↦ ?_, fun u c hc hcodd ↦ ?_⟩
    · cases v with
      | none =>
        refine ⟨by positivity, ?_⟩
        rw [div_le_one hn_pos]
        exact_mod_cast (by omega : 1 ≤ n)
      | some _ =>
        refine ⟨by positivity, ?_⟩
        rw [div_le_one hn_pos]
        exact_mod_cast (by omega : k ≤ n)
    · cases a with
      | none =>
        cases b with
        | none => exact absurd hab (wheelGraph_adj_none_none n)
        | some _ =>
          simp only [x, ← add_div, div_le_one hn_pos]
          exact_mod_cast (by omega : 1 + k ≤ n)
      | some _ =>
        cases b with
        | none =>
          simp only [x, ← add_div, div_le_one hn_pos]
          exact_mod_cast (by omega : k + 1 ≤ n)
        | some _ =>
          simp only [x, ← add_div, div_le_one hn_pos]
          exact_mod_cast (by omega : k + k ≤ n)
    · obtain ⟨t, ht⟩ := hcodd
      have h3 : 3 ≤ c.length := hc.three_le_length
      have ht1 : 1 ≤ t := by omega
      have ht_sub : ((c.length - 1 : ℕ) : ℝ) / 2 = (t : ℝ) := by
        rw [show c.length - 1 = 2 * t by omega]
        push_cast
        ring
      rw [ht_sub]
      by_cases hnone : none ∈ c.support
      · have hnone_tail : none ∈ c.support.tail := by
          cases c with
          | nil => exact absurd rfl hc.ne_nil
          | cons _ q =>
            simp only [Walk.support_cons, List.tail_cons, List.mem_cons] at hnone ⊢
            exact hnone.elim (fun h ↦ h ▸ q.end_mem_support) id
        have hperm := List.perm_cons_erase hnone_tail
        have hsum_eq : (c.support.tail.map x).sum =
            x none + ((c.support.tail.erase none).map x).sum := by
          have := (hperm.map x).sum_eq
          simpa [List.map_cons, List.sum_cons] using this
        have hlen_erase : (c.support.tail.erase none).length = 2 * t := by
          have := hperm.length_eq
          simp only [List.length_cons, List.length_tail, Walk.length_support,
            Nat.add_sub_cancel] at this
          omega
        have hnot_none : ∀ z ∈ c.support.tail.erase none, z ≠ none := by
          intro z hz hzn
          subst hzn
          have hnod := hc.support_nodup
          rw [hperm.nodup_iff, List.nodup_cons] at hnod
          exact hnod.1 hz
        have hmap_const : ((c.support.tail.erase none).map x).sum =
            (2 * t : ℕ) * ((k : ℝ) / (n : ℝ)) := by
          have hall : ∀ z ∈ c.support.tail.erase none, x z = (k : ℝ) / (n : ℝ) := by
            intro z hz
            cases z with
            | none => exact absurd rfl (hnot_none none hz)
            | some _ => rfl
          rw [List.map_congr_left hall, List.map_const', List.sum_replicate, hlen_erase,
            nsmul_eq_mul]
        rw [hsum_eq, hmap_const]
        simp only [x]
        rw [mul_div_assoc', ← add_div, div_le_iff₀ hn_pos]
        have hmul : (1 + (2 * t : ℕ) * k : ℝ) ≤ (t : ℝ) * (n : ℝ) := by
          push_cast
          have hnat : 1 + 2 * t * k ≤ t * n := by nlinarith
          exact_mod_cast hnat
        exact hmul
      · let f := Embedding.wheelGraphRim n
        have hmem_range : ∀ z ∈ c.support, z ∈ Set.range f := by
          intro z hz
          cases z with
          | none => exact absurd hz hnone
          | some i => exact ⟨i, rfl⟩
        obtain ⟨u', hu'⟩ := hmem_range u c.start_mem_support
        have hn_le : n ≤ c.length := by
          have lift_nodup : ∀ {a b : Option (Fin n)} (p : (wheelGraph n).Walk a b),
              (∀ z ∈ p.support, z ∈ Set.range f) → ∀ {a' b' : Fin n}
              (ha : f a' = a) (hb : f b' = b), ∃ q : (cycleGraph n).Walk a' b',
                q.map f.toHom = p.copy ha.symm hb.symm := by
            intro a b p
            induction p with
            | nil =>
              intro _ a' b' ha hb
              obtain rfl := f.injective (ha.trans hb.symm)
              subst ha
              exact ⟨.nil, rfl⟩
            | @cons x y z hadj p' ih =>
              intro hp a' b' ha hb
              obtain ⟨m', rfl⟩ := hp y (by simp [Walk.support_cons])
              obtain ⟨q', hq'⟩ := ih (fun w hw ↦ hp w (by simp [Walk.support_cons, hw])) rfl hb
              have hadj' : (cycleGraph n).Adj a' m' := f.map_adj_iff.mp (ha ▸ hadj)
              refine ⟨.cons hadj' q', ?_⟩
              subst ha hb
              simpa [Walk.map_cons] using hq'
          obtain ⟨q, hq⟩ := lift_nodup c hmem_range hu' hu'
          have hq_map_cyc : (q.map f.toHom).IsCycle := hq ▸ (Walk.isCycle_copy c hu'.symm).mpr hc
          have hq_cyc : q.IsCycle :=
            { ne_nil := by
                cases q with
                | nil => exact absurd (by simpa using hq_map_cyc.ne_nil) id
                | cons _ _ => simp
              edges_nodup := List.Nodup.of_map _
                (by rw [← Walk.edges_map]; exact hq_map_cyc.edges_nodup)
              support_nodup := by
                have hmap : (q.map f.toHom).support.tail = q.support.tail.map f := by
                  rw [Walk.support_map, List.map_tail]
                  rfl
                exact List.Nodup.of_map f (hmap ▸ hq_map_cyc.support_nodup) }
          have hq_len : q.length = c.length := by
            rw [← q.length_map f.toHom, hq, Walk.length_copy]
          exact hq_len ▸ length_ge_of_isCycle_cycleGraph hn3 hq_cyc
        have hsum_map : (c.support.tail.map x).sum = (c.length : ℝ) * ((k : ℝ) / (n : ℝ)) := by
          have hall : ∀ z ∈ c.support.tail, x z = (k : ℝ) / (n : ℝ) := by
            intro z hz
            cases z with
            | none => exact absurd (List.mem_of_mem_tail hz) hnone
            | some _ => rfl
          rw [List.map_congr_left hall, List.map_const', List.sum_replicate,
            List.length_tail, Walk.length_support, Nat.add_sub_cancel, nsmul_eq_mul]
        rw [hsum_map, ht, mul_div_assoc', div_le_iff₀ hn_pos]
        have hnat : (2 * t + 1) * k ≤ t * n := by
          have : k ≤ t := by omega
          nlinarith
        exact_mod_cast hnat
  intro hT
  rw [isTPerfect_iff] at hT
  have hx_stab : x ∈ stableSetPolytope (wheelGraph n) := hT ▸ hx_t
  have hconv : Convex ℝ {y : Option (Fin n) → ℝ | ∑ v : Option (Fin n), y v ≤ (k : ℝ)} := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hy₁ hy₂ ⊢
    nlinarith
  have hsub : stableSetPolytope (wheelGraph n) ⊆
      {y : Option (Fin n) → ℝ | ∑ v : Option (Fin n), y v ≤ (k : ℝ)} := by
    rw [stableSetPolytope_def]
    refine convexHull_min ?_ hconv
    rintro _ ⟨I, hI, rfl⟩
    rw [Set.mem_ofPred_eq, Fintype.sum_option]
    dsimp only
    by_cases hnone : none ∈ I
    · have hzero : ∀ i : Fin n, Set.indicator I (1 : Option (Fin n) → ℝ) (some i) = 0 := by
        intro i
        have hi : some i ∉ I := fun hsi ↦
          hI hnone hsi (by simp) (wheelGraph_adj_none_some n i)
        simp [Set.indicator, hi]
      simp_rw [hzero]
      simp only [Set.indicator_of_mem hnone, Pi.one_apply, Finset.sum_const_zero, add_zero]
      exact_mod_cast hk1
    · have hnone0 : Set.indicator I (1 : Option (Fin n) → ℝ) none = 0 := by
        simp [Set.indicator, hnone]
      rw [hnone0, zero_add]
      let f : Fin n → ℕ := fun i ↦ if some i ∈ I then 1 else 0
      have hsum_f : ∑ i : Fin n, Set.indicator I (1 : Option (Fin n) → ℝ) (some i) =
          ((∑ i : Fin n, f i : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : some i ∈ I <;> simp [f, hi]
      rw [hsum_f]
      have hadj : ∀ i : Fin n, f i + f (i + 1) ≤ 1 := fun i ↦ by
        by_cases h1 : some i ∈ I <;> by_cases h2 : some (i + 1) ∈ I
        · exfalso
          have hcyc := TauCeti.cycleGraph_adj_add_one hn3 i
          exact hI h1 h2 (fun h ↦ (cycleGraph n).ne_of_adj hcyc (Option.some.inj h))
            ((wheelGraph_adj_some_some n i (i + 1)).mpr hcyc)
        · simp [f, h1, h2]
        · simp [f, h1, h2]
        · simp [f, h1, h2]
      have h2sum : 2 * ∑ i : Fin n, f i ≤ n := by
        have hdouble : 2 * ∑ i : Fin n, f i = ∑ i : Fin n, (f i + f (i + 1)) := by
          rw [Finset.sum_add_distrib]
          have hshift : ∑ i : Fin n, f (i + 1) = ∑ i : Fin n, f i :=
            Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
          omega
        calc 2 * ∑ i : Fin n, f i
            = ∑ i : Fin n, (f i + f (i + 1)) := hdouble
          _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ ↦ hadj i
          _ = n := by simp
      have hle_k : ∑ i : Fin n, f i ≤ k := by omega
      exact_mod_cast hle_k
  have hle := hsub hx_stab
  rw [Set.mem_ofPred_eq, Fintype.sum_option] at hle
  have hval : x none + ∑ i : Fin n, x (some i) = (k : ℝ) + (1 : ℝ) / (n : ℝ) := by
    simp only [x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
    ring
  rw [hval] at hle
  have hinv : (0 : ℝ) < (1 : ℝ) / (n : ℝ) := by positivity
  linarith

/-- No t-perfect simple graph contains an odd wheel `wheelGraph n` (`3 ≤ n`, `Odd n`) as a
t-minor. -/
theorem IsTPerfect.not_isTMinor_wheelGraph_of_odd {V : Type*} {G : SimpleGraph V}
    (hG : IsTPerfect G) {n : ℕ} (hn3 : 3 ≤ n) (hodd : Odd n) :
    ¬ IsTMinor (wheelGraph n) G := fun hminor ↦
  not_isTPerfect_wheelGraph_of_odd hn3 hodd (hG.isTMinor hminor)

end OddWheels

/-! ### 2. Concrete Odd-Wheel Obstruction Witnesses -/

section Witnesses

/-- The $5$-wheel `wheelGraph 5` is not t-perfect. -/
theorem not_isTPerfect_wheelGraph_five : ¬ IsTPerfect (wheelGraph 5) :=
  not_isTPerfect_wheelGraph_of_odd (by decide) (by decide)

/-- The $3$-wheel `wheelGraph 3` is not a t-minor of the t-perfect triangle $K_3$. -/
theorem not_isTMinor_wheelGraph_three_top_fin_three :
    ¬ IsTMinor (wheelGraph 3) (⊤ : SimpleGraph (Fin 3)) :=
  isTPerfect_top_fin_three.not_isTMinor_wheelGraph_of_odd (by decide) (by decide)

end Witnesses

end PaperLib.SimpleGraph
