/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Hypergraph.TightPath

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Circle-Layered Uniform Hypergraphs and Cyclic-Arc Covering Numbers

Under standard Lean axioms, this module develops the combinatorics of cyclic-arc covering numbers
and circle-layered uniform hypergraphs over `TauCeti.UniformHypergraph`:

1. **Cyclic-arc covering number `gamma` and inverse `gammaInv`**: for uniformity `u` and cycle
   length `k`, `gamma u k = k - ⌈k / u⌉ + 1` is the smallest arc length guaranteed to cover every
   `u`-element subset of `Fin k`. We prove monotonicity (`gamma_mono`), unit-step growth
   (`gamma_succ_le`), strict interiority and non-divisibility (`gamma_lt_self`,
   `not_dvd_gamma_self`), the order equivalence `gamma c k ≤ u ↔ k ≤ gammaInv c u` for `c ≥ 2` and
   `u ≥ 1`, and closed forms at `c = 2` and `c = 3` (`gammaInv_three_eq`).
2. **Cyclic-arc subset covering (`exists_subset_cyclicArcFinset_gamma`)**: for `2 ≤ u < k`, every
   `u`-element subset of `Fin k` is contained in `TauCeti.UniformHypergraph.cyclicArcFinset k
   (gamma u k) i` for some starting index `i : Fin k`.
3. **Tight cycles, `k`-circle-layered hypergraphs, and divisibility**: we define tight `k`-cycles
   (`IsTightCycle`), `k`-circle-layered `u`-uniform hypergraphs (`IsCircleLayered`), prove the
   divisibility theorem that any tight `k`-cycle in a `k`-circle-layered `u`-uniform hypergraph
   missing at least one vertex part forces `u ∣ k` (`dvd_of_isCircleLayered_of_not_surjective`),
   and establish the tripartite non-covering bound (`card_inter_tripartite_le_two_of_gammaInv_lt`)
   for `k > gammaInv 3 u`.

## Main definitions

* `PaperLib.UniformHypergraph.gamma`: cyclic-arc covering length `k - (k + u - 1) / u + 1`.
* `PaperLib.UniformHypergraph.gammaInv`: maximum `k` achieving `gamma c k = u`.
* `PaperLib.UniformHypergraph.IsTightCycle`: tight `k`-cycle vertex sequence in a `u`-uniform
  hypergraph.
* `PaperLib.UniformHypergraph.IsCircleLayered`: `k`-circle-layered `u`-uniform hypergraph with
  respect to a vertex partition `part : V → Fin k`.
* `PaperLib.UniformHypergraph.tripartiteSet`: three-part set `{i, i + δ, i + 2δ} ⊆ Fin k` with
  `δ = (k + 2) / 3`.

## Main results

* `PaperLib.UniformHypergraph.gamma_mono`, `PaperLib.UniformHypergraph.gamma_succ_le`,
  `PaperLib.UniformHypergraph.not_dvd_gamma_self`,
  `PaperLib.UniformHypergraph.gamma_le_iff_le_gammaInv`,
  `PaperLib.UniformHypergraph.gammaInv_three_eq`: monotonicity, non-divisibility, inverse Galois
  equivalence, and `c = 3` closed form.
* `PaperLib.UniformHypergraph.exists_subset_cyclicArcFinset_gamma`: every `u`-subset of `Fin k`
  lies in a cyclic arc of length `gamma u k`.
* `PaperLib.UniformHypergraph.dvd_of_isCircleLayered_of_not_surjective`: a tight `k`-cycle in a
  `k`-circle-layered `u`-uniform hypergraph that misses a vertex part implies `u ∣ k`.
* `PaperLib.UniformHypergraph.card_inter_tripartite_le_two_of_gammaInv_lt`: when
  `k > gammaInv 3 u`, every length-`u` cyclic arc in `Fin k` meets `tripartiteSet k i` in at most
  `2` elements.

## References

* A. Lincoln, V. Vassilevska Williams, and R. Williams, *Tight hardness for shortest cycles and
  paths in sparse graphs*, Proceedings of the Twenty-Ninth Annual ACM-SIAM Symposium on Discrete
  Algorithms (SODA 2018), 1236–1252, `doi:10.1137/1.9781611975031.80`.

## Tags

uniform hypergraph, tight cycle, circle-layered hypergraph, cyclic arc
-/

public section

open Finset TauCeti

namespace PaperLib.UniformHypergraph

section Gamma

/-- Cyclic-arc covering length `γ_u(k) = k - ⌈k / u⌉ + 1` (`k - (k + u - 1) / u + 1`). -/
@[expose]
def gamma (u k : ℕ) : ℕ :=
  k - (k + u - 1) / u + 1

/-- Inverse cyclic-arc threshold `γ_c⁻¹(u) = sup {k : ℕ | γ_c(k) = u}`. -/
noncomputable def gammaInv (c u : ℕ) : ℕ :=
  sSup {k : ℕ | gamma c k = u}

private lemma ceil_div_le_self {c k : ℕ} (hc : 1 ≤ c) (hk : 1 ≤ k) :
    (k + c - 1) / c ≤ k := by
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hc, Nat.add_one_mul]
  have hkc : k ≤ k * c := Nat.le_mul_of_pos_right k hc
  omega

private lemma ceil_div_succ_le {c k : ℕ} (hc : 1 ≤ c) :
    (k + 1 + c - 1) / c ≤ (k + c - 1) / c + 1 := by
  have h1 : (k + c - 1) / c + 1 = (k + c - 1 + c) / c :=
    (Nat.add_div_right (k + c - 1) hc).symm
  rw [h1]
  exact Nat.div_le_div_right (by omega)

/-- Closed arithmetic formula for `gamma u k`. -/
theorem gamma_eq_sub_ceilDiv (u k : ℕ) : gamma u k = k - (k + u - 1) / u + 1 := rfl

/-- At `k = 0`, `gamma u 0 = 1` for every `u : ℕ`. -/
@[simp]
theorem gamma_zero (u : ℕ) : gamma u 0 = 1 := by
  simp [gamma]

/-- At `k = 1`, `gamma u 1 = 1` for every `u ≥ 1`. -/
theorem gamma_one {u : ℕ} (hu : 1 ≤ u) : gamma u 1 = 1 := by
  have hdiv : u / u = 1 := Nat.div_self hu
  simp [gamma, hdiv]

/-- At `k = u`, `gamma u u = u` for every `u ≥ 1`. -/
theorem gamma_self {u : ℕ} (hu : 1 ≤ u) : gamma u u = u := by
  have hnum : u + u - 1 = u + (u - 1) := by omega
  have hdiv : (u + (u - 1)) / u = 1 := by
    rw [Nat.add_comm, Nat.add_div_right _ hu, Nat.div_eq_of_lt (by omega), zero_add]
  rw [gamma, hnum, hdiv]
  omega

/-- Single-step growth of `gamma`: for `c ≥ 1`, `gamma c k ≤ gamma c (k + 1)` and
`gamma c (k + 1) ≤ gamma c k + 1`. -/
theorem gamma_succ_bounds {c k : ℕ} (hc : 1 ≤ c) :
    gamma c k ≤ gamma c (k + 1) ∧ gamma c (k + 1) ≤ gamma c k + 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [gamma_one hc]
  · have hle1 := ceil_div_le_self hc hk
    have hle2 := ceil_div_le_self hc (Nat.succ_pos k)
    have hstep1 := ceil_div_succ_le hc (k := k)
    have hstep2 : (k + c - 1) / c ≤ (k + 1 + c - 1) / c := Nat.div_le_div_right (by omega)
    unfold gamma
    omega

/-- `gamma c` increases by at most `1` when `k` increments by `1`. -/
theorem gamma_succ_le {c k : ℕ} (hc : 1 ≤ c) : gamma c (k + 1) ≤ gamma c k + 1 :=
  (gamma_succ_bounds hc).2

/-- Monotonicity of `gamma c` in `k` for every `c ≥ 1` (in particular for all `c ≥ 2`). -/
@[gcongr]
theorem gamma_mono {c : ℕ} (hc : 1 ≤ c) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    gamma c k₁ ≤ gamma c k₂ := by
  induction hk with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (gamma_succ_bounds hc).1

/-- Whenever `1 ≤ u ≤ k`, `u ≤ gamma u k`. -/
theorem le_gamma_of_le {u k : ℕ} (hu : 1 ≤ u) (huk : u ≤ k) : u ≤ gamma u k := by
  simpa [gamma_self hu] using gamma_mono hu huk

/-- Strict upper bound `gamma u k < k` whenever `2 ≤ u < k`. -/
theorem gamma_lt_self {u k : ℕ} (hu : 2 ≤ u) (huk : u < k) : gamma u k < k := by
  have htwo : 2 ≤ (k + u - 1) / u := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  have hle := ceil_div_le_self (by omega : 1 ≤ u) (by omega : 1 ≤ k)
  unfold gamma
  omega

/-- Strict lower bound `k < 2 * gamma u k` whenever `2 ≤ u` and `1 ≤ k`. -/
theorem lt_two_mul_gamma {u k : ℕ} (hu : 2 ≤ u) (hk : 1 ≤ k) : k < 2 * gamma u k := by
  set q := (k + u - 1) / u
  have hqu : q * u ≤ k + u - 1 := Nat.div_mul_le_self (k + u - 1) u
  have hq_le : q ≤ k := ceil_div_le_self (by omega) hk
  have h2q : 2 * q ≤ k + 1 := by
    rcases Nat.eq_zero_or_pos q with hq0 | hqpos
    · omega
    · have hsub : (q - 1) * u ≤ k - 1 := by
        have hmul : (q - 1) * u + u = q * u := by
          rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left u hqpos)]
        omega
      have h2 : (q - 1) * 2 ≤ (q - 1) * u := Nat.mul_le_mul_left _ hu
      omega
  change k < 2 * (k - q + 1)
  omega

/-- For `2 ≤ u < k`, `gamma u k` never divides `k`. -/
theorem not_dvd_gamma_self {u k : ℕ} (hu : 2 ≤ u) (huk : u < k) : ¬ (gamma u k ∣ k) := by
  rintro ⟨m, hm⟩
  have hlt := gamma_lt_self hu huk
  have h2 := lt_two_mul_gamma hu (by omega : 1 ≤ k)
  rcases m with _ | _ | m
  · omega
  · omega
  · nlinarith

private lemma gamma_mul_eq {c u : ℕ} (hc : 1 ≤ c) (hu : 1 ≤ u) :
    gamma c (c * u) = (c - 1) * u + 1 := by
  have hpos : 1 ≤ c * u := Nat.mul_pos hc hu
  have hnum : c * u + c - 1 = (c - 1) + u * c := by
    have hmul : u * c = c * u := Nat.mul_comm u c
    omega
  have hdiv : (c * u + c - 1) / c = u := by
    rw [hnum, Nat.add_mul_div_right _ _ hc, Nat.div_eq_of_lt (by omega), zero_add]
  rw [gamma, hdiv]
  have hsub : c * u - u = (c - 1) * u := by
    rw [Nat.sub_mul, one_mul]
  rw [hsub]

private lemma bddAbove_gamma_fiber {c u : ℕ} (hc : 2 ≤ c) (hu : 1 ≤ u) :
    BddAbove {k : ℕ | gamma c k = u} := by
  refine ⟨c * u, fun k hk ↦ ?_⟩
  by_contra hlt
  have hge : gamma c (c * u) ≤ gamma c k := gamma_mono (by omega) (by omega)
  rw [gamma_mul_eq (by omega) hu, hk] at hge
  have : 1 * u ≤ (c - 1) * u := Nat.mul_le_mul_right u (by omega)
  omega

private lemma nonempty_gamma_fiber {c u : ℕ} (hc : 2 ≤ c) (hu : 1 ≤ u) :
    {k : ℕ | gamma c k = u}.Nonempty := by
  suffices h : ∀ m : ℕ, ∀ t : ℕ, 1 ≤ t → t ≤ gamma c m → ∃ k ≤ m, gamma c k = t by
    have htop : u ≤ gamma c (c * u) := by
      rw [gamma_mul_eq (by omega) hu]
      have : 1 * u ≤ (c - 1) * u := Nat.mul_le_mul_right u (by omega)
      omega
    rcases h (c * u) u hu htop with ⟨k, _, hk⟩
    exact ⟨k, hk⟩
  intro m
  induction m with
  | zero =>
    intro t ht1 htle
    rw [gamma_zero] at htle
    exact ⟨0, le_rfl, by rw [gamma_zero]; omega⟩
  | succ m ih =>
    intro t ht1 htle
    by_cases hprev : t ≤ gamma c m
    · rcases ih t ht1 hprev with ⟨k, hkm, hkt⟩
      exact ⟨k, by omega, hkt⟩
    · have hstep := gamma_succ_le (c := c) (k := m) (by omega)
      exact ⟨m + 1, le_rfl, by omega⟩

/-- For `c ≥ 2` and `u ≥ 1`, `gamma c (gammaInv c u) = u`. -/
theorem gamma_gammaInv {c u : ℕ} (hc : 2 ≤ c) (hu : 1 ≤ u) :
    gamma c (gammaInv c u) = u :=
  Nat.sSup_mem (nonempty_gamma_fiber hc hu) (bddAbove_gamma_fiber hc hu)

/-- Galois-type threshold characterization: for `c ≥ 2` and `u ≥ 1`,
`gamma c k ≤ u ↔ k ≤ gammaInv c u`. -/
theorem gamma_le_iff_le_gammaInv {c u k : ℕ} (hc : 2 ≤ c) (hu : 1 ≤ u) :
    gamma c k ≤ u ↔ k ≤ gammaInv c u := by
  constructor
  · intro hle
    by_contra hgt
    have hge : gamma c (gammaInv c u + 1) ≤ gamma c k :=
      gamma_mono (by omega) (by omega)
    have hgt_u : u < gamma c (gammaInv c u + 1) := by
      by_contra hle_u
      have heq : gamma c (gammaInv c u + 1) = u := by
        have hlo : u ≤ gamma c (gammaInv c u + 1) := by
          simpa [gamma_gammaInv hc hu] using
            gamma_mono (c := c) (by omega) (Nat.le_succ (gammaInv c u))
        omega
      have hmem : gammaInv c u + 1 ≤ gammaInv c u :=
        le_csSup (bddAbove_gamma_fiber hc hu) heq
      omega
    omega
  · intro hle
    exact (gamma_mono (by omega) hle).trans (gamma_gammaInv hc hu).le

/-- Strict contrapositive of `gamma_le_iff_le_gammaInv`: for `c ≥ 2` and `u ≥ 1`,
`gammaInv c u < k ↔ u < gamma c k`. -/
theorem gammaInv_lt_iff_lt_gamma {c u k : ℕ} (hc : 2 ≤ c) (hu : 1 ≤ u) :
    gammaInv c u < k ↔ u < gamma c k := by
  rw [← not_le, ← not_le, gamma_le_iff_le_gammaInv hc hu]

/-- Closed form of `gammaInv 3 u`: for every `u ≥ 1`, `gammaInv 3 u = (3 * u - 1) / 2`. -/
theorem gammaInv_three_eq {u : ℕ} (hu : 1 ≤ u) :
    gammaInv 3 u = (3 * u - 1) / 2 := by
  apply le_antisymm
  · by_contra hgt
    have hge : gamma 3 ((3 * u - 1) / 2 + 1) ≤ gamma 3 (gammaInv 3 u) :=
      gamma_mono (by decide) (by omega)
    rw [gamma_gammaInv (by decide) hu] at hge
    unfold gamma at hge
    omega
  · apply le_csSup (bddAbove_gamma_fiber (by decide) hu)
    change gamma 3 ((3 * u - 1) / 2) = u
    unfold gamma
    omega

/-- Odd cycle identity at `c = 2`: for `u ≥ 1`, `gamma 2 (2 * u - 1) = u`. -/
theorem gamma_two_odd {u : ℕ} (hu : 1 ≤ u) : gamma 2 (2 * u - 1) = u := by
  unfold gamma
  omega

/-- Even cycle identity at `c = 2`: for `u ≥ 2`, `gamma 2 (2 * u - 2) = u`. -/
theorem gamma_two_even {u : ℕ} (hu : 2 ≤ u) : gamma 2 (2 * u - 2) = u := by
  unfold gamma
  omega

end Gamma

section CyclicArcCover

/-- **Cyclic-arc subset covering theorem.**
For `2 ≤ u < k`, every `u`-element subset `S ⊆ Fin k` is contained in some cyclic arc
`TauCeti.UniformHypergraph.cyclicArcFinset k (gamma u k) i` of length `gamma u k`. -/
theorem exists_subset_cyclicArcFinset_gamma {u k : ℕ} (hu : 2 ≤ u) (huk : u < k)
    {S : Finset (Fin k)} (hS : #S = u) :
    ∃ i : Fin k, S ⊆ TauCeti.UniformHypergraph.cyclicArcFinset k (gamma u k) i := by
  classical
  have hk_pos : 0 < k := by omega
  set g := (k + u - 1) / u - 1
  have hg_lt : u * g < k := by
    have hq_pos : 1 ≤ (k + u - 1) / u := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      omega
    have hmul : ((k + u - 1) / u) * u ≤ k + u - 1 := Nat.div_mul_le_self _ _
    have hsub : g * u + u = ((k + u - 1) / u) * u := by
      dsimp [g]
      rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left u hq_pos)]
    have hcomm : u * g = g * u := Nat.mul_comm u g
    omega
  have hg_le_k : g ≤ k := by nlinarith
  let hitSet (x : Fin k) : Finset (Fin k) :=
    (range g).image (fun t ↦ ⟨(x.1 + k - t % k) % k, Nat.mod_lt _ hk_pos⟩)
  have hmem_hit : ∀ (x j : Fin k),
      x ∈ TauCeti.UniformHypergraph.cyclicArcFinset k g j ↔ j ∈ hitSet x := by
    intro x j
    rw [TauCeti.UniformHypergraph.mem_cyclicArcFinset_iff]
    simp only [hitSet, mem_image, mem_range]
    constructor
    · rintro ⟨t, htg, hEq⟩
      refine ⟨t, htg, Fin.ext ?_⟩
      dsimp only
      have htk : t % k = t := Nat.mod_eq_of_lt (lt_of_lt_of_le htg hg_le_k)
      rw [htk, ← hEq]
      have hjk : j.1 < k := j.2
      have htk' : t < k := lt_of_lt_of_le htg hg_le_k
      by_cases hsum : j.1 + t < k
      · rw [Nat.mod_eq_of_lt hsum]
        have : j.1 + t + k - t = j.1 + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hjk]
      · have hmod : (j.1 + t) % k = j.1 + t - k := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have : j.1 + t - k + k - t = j.1 := by omega
        rw [this, Nat.mod_eq_of_lt hjk]
    · rintro ⟨t, htg, hEq⟩
      refine ⟨t, htg, ?_⟩
      have hjval := congrArg Fin.val hEq
      dsimp only at hjval
      have htk : t % k = t := Nat.mod_eq_of_lt (lt_of_lt_of_le htg hg_le_k)
      rw [htk] at hjval
      rw [← hjval, Nat.mod_add_mod]
      have hxk : x.1 < k := x.2
      have htk' : t < k := lt_of_lt_of_le htg hg_le_k
      have : x.1 + k - t + t = x.1 + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hxk]
  have hcard_union : #(S.biUnion hitSet) < #(univ : Finset (Fin k)) := by
    calc #(S.biUnion hitSet)
        ≤ ∑ x ∈ S, #(hitSet x) := card_biUnion_le
      _ ≤ ∑ _x ∈ S, g := Finset.sum_le_sum fun x _ ↦ card_image_le.trans (by simp)
      _ = u * g := by simp [hS]
      _ < k := hg_lt
      _ = #(univ : Finset (Fin k)) := by simp
  have hnot_univ : S.biUnion hitSet ≠ univ := fun hEq ↦ by
    rw [hEq] at hcard_union
    exact lt_irrefl _ hcard_union
  obtain ⟨j, _, hj_not⟩ : ∃ j ∈ (univ : Finset (Fin k)), j ∉ S.biUnion hitSet := by
    by_contra h_all
    push Not at h_all
    exact hnot_univ (eq_univ_of_forall fun z ↦ h_all z (mem_univ z))
  let i : Fin k := ⟨(j.1 + g) % k, Nat.mod_lt _ hk_pos⟩
  refine ⟨i, fun x hx ↦ ?_⟩
  have hx_not_arc : x ∉ TauCeti.UniformHypergraph.cyclicArcFinset k g j := by
    rw [hmem_hit]
    exact fun hjx ↦ hj_not (mem_biUnion.mpr ⟨x, hx, hjx⟩)
  rw [TauCeti.UniformHypergraph.mem_cyclicArcFinset_iff] at hx_not_arc ⊢
  push Not at hx_not_arc
  let dist := (x.1 + k - j.1) % k
  have hdist_lt : dist < k := Nat.mod_lt _ hk_pos
  have hj_dist : (j.1 + dist) % k = x.1 := by
    dsimp [dist]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : j.1 + (x.1 + k - j.1) = x.1 + k := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
  have hdist_ge : g ≤ dist := by
    by_contra hlt
    exact hx_not_arc dist (by omega) hj_dist
  have hgamma_eq : k - g = gamma u k := by
    have hle := ceil_div_le_self (by omega : 1 ≤ u) (by omega : 1 ≤ k)
    have hq_pos : 1 ≤ (k + u - 1) / u := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      omega
    dsimp [g, gamma]
    omega
  refine ⟨dist - g, by omega, ?_⟩
  dsimp [i]
  rw [Nat.mod_add_mod]
  have : j.1 + g + (dist - g) = j.1 + dist := by omega
  rw [this, hj_dist]

end CyclicArcCover

section CircleLayered

/-- The vertex finset `{v ((i + j) % k) | j < u}` of `u` cyclically consecutive vertices along a
tuple `v : Fin k → V` (`k ≥ 1`). -/
@[expose]
def cycleWindowEdge {V : Type*} [DecidableEq V] {k : ℕ} (hk : 1 ≤ k) (u : ℕ)
    (v : Fin k → V) (i : Fin k) : Finset V :=
  (range u).image (fun j ↦ v ⟨(i.1 + j) % k, Nat.mod_lt _ hk⟩)

/-- `cycleWindowEdge` as the image of `range u`. -/
theorem cycleWindowEdge_eq_image_range {V : Type*} [DecidableEq V] {k : ℕ} (hk : 1 ≤ k) (u : ℕ)
    (v : Fin k → V) (i : Fin k) :
    cycleWindowEdge hk u v i =
      (range u).image (fun j ↦ v ⟨(i.1 + j) % k, Nat.mod_lt _ hk⟩) := rfl

/-- Membership characterization for `cycleWindowEdge`. -/
theorem mem_cycleWindowEdge_iff {V : Type*} [DecidableEq V] {k : ℕ} (hk : 1 ≤ k) (u : ℕ)
    (v : Fin k → V) (i : Fin k) (x : V) :
    x ∈ cycleWindowEdge hk u v i ↔ ∃ j < u, v ⟨(i.1 + j) % k, Nat.mod_lt _ hk⟩ = x := by
  simp only [cycleWindowEdge, mem_image, mem_range]

/-- `cycleWindowEdge` expressed as the image of `cyclicArcFinset k u i` under `v`. -/
theorem cycleWindowEdge_eq_image_cyclicArcFinset {V : Type*} [DecidableEq V] {k : ℕ} (hk : 1 ≤ k)
    (u : ℕ) (v : Fin k → V) (i : Fin k) :
    cycleWindowEdge hk u v i = (TauCeti.UniformHypergraph.cyclicArcFinset k u i).image v := by
  ext x
  rw [mem_cycleWindowEdge_iff]
  simp only [mem_image, TauCeti.UniformHypergraph.mem_cyclicArcFinset_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨(i.1 + j) % k, Nat.mod_lt _ hk⟩, ⟨j, hj, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨j, hj, hy⟩, rfl⟩
    exact ⟨j, hj, congrArg v (Fin.ext hy)⟩

/-- A tuple `v : Fin k → V` (`k ≥ 1`) is a *tight `k`-cycle* in a `u`-uniform hypergraph `G` if
`v` is injective (all `k` vertices are distinct) and every cyclic window of `u` consecutive
vertices belongs to `G.edges`. -/
@[expose]
def IsTightCycle {V : Type*} [DecidableEq V] {u k : ℕ} (hk : 1 ≤ k)
    (G : UniformHypergraph u V) (v : Fin k → V) : Prop :=
  Function.Injective v ∧ ∀ i : Fin k, cycleWindowEdge hk u v i ∈ G.edges

/-- A `u`-uniform hypergraph `G` is *`k`-circle-layered* with respect to a vertex partition
`part : V → Fin k` if every hyperedge `e ∈ G.edges` maps under `part` onto some cyclic arc
`cyclicArcFinset k u i` of length `u` (which forces `part` to be injective on `e` when `u ≤ k`). -/
@[expose]
def IsCircleLayered {V : Type*} {u k : ℕ}
    (G : UniformHypergraph u V) (part : V → Fin k) : Prop :=
  ∀ e ∈ G.edges, ∃ i : Fin k, e.image part = TauCeti.UniformHypergraph.cyclicArcFinset k u i

/-- **No-backward-tight-cycle divisibility theorem.**
In a `k`-circle-layered `u`-uniform hypergraph (`1 ≤ u ≤ k`), if `v : Fin k → V` has every
length-`u` cyclic window in `G.edges` (in particular, if `v` is a tight `k`-cycle) and `part ∘ v`
does not visit every part of `Fin k`, then `u ∣ k`. -/
theorem dvd_of_isCircleLayered_of_not_surjective {V : Type*} [DecidableEq V] {u k : ℕ}
    (hu : 1 ≤ u) (huk : u ≤ k) {G : UniformHypergraph u V} {part : V → Fin k}
    (hlayer : IsCircleLayered G part) {v : Fin k → V}
    (hwin : ∀ i : Fin k, cycleWindowEdge (by omega) u v i ∈ G.edges)
    (hmiss : ¬ Function.Surjective (part ∘ v)) :
    u ∣ k := by
  classical
  have hk_pos : 1 ≤ k := by omega
  obtain ⟨c, hc⟩ : ∃ c : Fin k, ∀ i : Fin k, part (v i) ≠ c := by
    by_contra hall
    push Not at hall
    exact hmiss hall
  let shift (x : Fin k) : ℕ := (x.1 + (k - 1 - c.1)) % k
  have hshift_c : shift c = k - 1 := by
    dsimp [shift]
    have : c.1 + (k - 1 - c.1) = k - 1 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  have hshift_inj : Function.Injective shift := by
    intro x y hEq
    dsimp [shift] at hEq
    have hx : x.1 < k := x.2
    have hy : y.1 < k := y.2
    have hs : k - 1 - c.1 < k := by omega
    have h1 : (x.1 + (k - 1 - c.1)) % k =
        if x.1 + (k - 1 - c.1) < k then x.1 + (k - 1 - c.1) else x.1 + (k - 1 - c.1) - k := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h2 : (y.1 + (k - 1 - c.1)) % k =
        if y.1 + (k - 1 - c.1) < k then y.1 + (k - 1 - c.1) else y.1 + (k - 1 - c.1) - k := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2] at hEq
    split_ifs at hEq <;> exact Fin.ext (by omega)
  have hshift_lt_pred : ∀ i : Fin k, shift (part (v i)) < k - 1 := by
    intro i
    have hlt_k : shift (part (v i)) < k := Nat.mod_lt _ hk_pos
    have hne : shift (part (v i)) ≠ k - 1 := by
      rw [← hshift_c]
      exact fun hEq ↦ hc i (hshift_inj hEq)
    omega
  have hwindow_interval : ∀ i : Fin k,
      ∃ b : ℕ, b + u ≤ k - 1 ∧
        image (fun j : Fin u ↦ shift (part (v ⟨(i.1 + j.1) % k, Nat.mod_lt _ hk_pos⟩))) univ =
          Ico b (b + u) := by
    intro i
    have he := hwin i
    obtain ⟨a, ha⟩ := hlayer _ he
    let b := shift a
    have hb_lt : b < k := Nat.mod_lt _ hk_pos
    have himg_eq : image (fun j : Fin u ↦ shift (part (v ⟨(i.1 + j.1) % k, Nat.mod_lt _ hk_pos⟩)))
        univ = (TauCeti.UniformHypergraph.cyclicArcFinset k u a).image shift := by
      calc image (fun j : Fin u ↦ shift (part (v ⟨(i.1 + j.1) % k, Nat.mod_lt _ hk_pos⟩))) univ
          = ((cycleWindowEdge hk_pos u v i).image part).image shift := by
            ext m
            simp only [cycleWindowEdge, mem_image, mem_univ, true_and, mem_range]
            constructor
            · rintro ⟨j, rfl⟩
              exact ⟨_, ⟨_, ⟨j.1, j.2, rfl⟩, rfl⟩, rfl⟩
            · rintro ⟨_, ⟨_, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩
              exact ⟨⟨j, hj⟩, rfl⟩
        _ = (TauCeti.UniformHypergraph.cyclicArcFinset k u a).image shift := by rw [ha]
    have himg_lt_pred : ∀ m ∈ (TauCeti.UniformHypergraph.cyclicArcFinset k u a).image shift,
        m < k - 1 := by
      rw [← himg_eq]
      intro m hm
      rcases mem_image.mp hm with ⟨j, _, rfl⟩
      exact hshift_lt_pred _
    have hshift_step : ∀ j < u,
        shift ⟨(a.1 + j) % k, Nat.mod_lt _ hk_pos⟩ = (b + j) % k := by
      intro j _
      dsimp [shift, b]
      rw [Nat.mod_add_mod]
      symm
      rw [Nat.mod_add_mod]
      congr 1
      omega
    have hbu_le : b + u ≤ k - 1 := by
      by_contra hgt
      have hj_lt : k - 1 - b < u := by omega
      let x : Fin k := ⟨(a.1 + (k - 1 - b)) % k, Nat.mod_lt _ hk_pos⟩
      have hx_mem : x ∈ TauCeti.UniformHypergraph.cyclicArcFinset k u a :=
        TauCeti.UniformHypergraph.mem_cyclicArcFinset_iff.mpr ⟨k - 1 - b, hj_lt, rfl⟩
      have hval : shift x = k - 1 := by
        rw [hshift_step (k - 1 - b) hj_lt]
        have : b + (k - 1 - b) = k - 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      have hlt_pred := himg_lt_pred (shift x) (mem_image_of_mem shift hx_mem)
      omega
    refine ⟨b, hbu_le, ?_⟩
    rw [himg_eq]
    ext m
    simp only [mem_image, TauCeti.UniformHypergraph.mem_cyclicArcFinset_iff, mem_Ico]
    constructor
    · rintro ⟨x, ⟨j, hju, hjx⟩, rfl⟩
      have hx_eq : x = ⟨(a.1 + j) % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext hjx.symm
      rw [hx_eq, hshift_step j hju, Nat.mod_eq_of_lt (by omega)]
      omega
    · intro hm
      refine ⟨⟨(a.1 + (m - b)) % k, Nat.mod_lt _ hk_pos⟩, ⟨m - b, by omega, rfl⟩, ?_⟩
      rw [hshift_step (m - b) (by omega)]
      have : b + (m - b) = m := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
  have hinter_mult_one : ∀ b : ℕ, #((Ico b (b + u)).filter (fun m ↦ u ∣ m)) = 1 := by
    intro b
    let q := (b + u - 1) / u
    have hqu_le : q * u ≤ b + u - 1 := Nat.div_mul_le_self _ _
    have hqu_le' : q * u + 1 ≤ b + u := by omega
    have hqu_gt : b + u - 1 < (q + 1) * u :=
      (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self q)
    have hqu_ge : b ≤ q * u := by
      rw [Nat.add_one_mul] at hqu_gt
      omega
    have hsingleton : (Ico b (b + u)).filter (fun m ↦ u ∣ m) = {q * u} := by
      ext m
      simp only [mem_filter, mem_Ico, mem_singleton]
      constructor
      · rintro ⟨⟨hbm, hmbu⟩, ⟨r, rfl⟩⟩
        have hr1 : q ≤ r := by
          by_contra hlt
          have h1 : (r + 1) * u ≤ q * u := Nat.mul_le_mul_right u (by omega)
          rw [Nat.add_one_mul, Nat.mul_comm r u] at h1
          omega
        have hr2 : r ≤ q := by
          by_contra hgt
          have h1 : (q + 1) * u ≤ r * u := Nat.mul_le_mul_right u (by omega)
          rw [Nat.add_one_mul, Nat.mul_comm r u] at h1
          omega
        have hreq : r = q := by omega
        rw [hreq, Nat.mul_comm]
      · rintro rfl
        exact ⟨⟨hqu_ge, by omega⟩, dvd_mul_left u q⟩
    rw [hsingleton, card_singleton]
  let indicator (i : Fin k) (j : Fin u) : ℕ :=
    if u ∣ shift (part (v ⟨(i.1 + j.1) % k, Nat.mod_lt _ hk_pos⟩)) then 1 else 0
  have hrow_sum : ∀ i : Fin k, ∑ j : Fin u, indicator i j = 1 := by
    intro i
    obtain ⟨b, _, himg⟩ := hwindow_interval i
    let f : Fin u → ℕ := fun j ↦ shift (part (v ⟨(i.1 + j.1) % k, Nat.mod_lt _ hk_pos⟩))
    have hf_injOn : Set.InjOn f ↑(univ : Finset (Fin u)) := by
      apply Finset.card_image_iff.mp
      rw [himg, Nat.card_Ico, Nat.add_sub_cancel_left, card_univ, Fintype.card_fin]
    have hsum_img : ∑ j : Fin u, indicator i j =
        ∑ m ∈ image f univ, if u ∣ m then 1 else 0 := by
      rw [sum_image fun x hx y hy hxy ↦ hf_injOn hx hy hxy]
    rw [hsum_img, himg, ← card_filter, hinter_mult_one b]
  let M : ℕ := ∑ i : Fin k, if u ∣ shift (part (v i)) then 1 else 0
  have hcol_sum : ∀ j : Fin u, ∑ i : Fin k, indicator i j = M := by
    intro j
    let rot : Fin k ≃ Fin k :=
      { toFun := fun i ↦ ⟨(i.1 + j.1) % k, Nat.mod_lt _ hk_pos⟩
        invFun := fun x ↦ ⟨(x.1 + k - j.1 % k) % k, Nat.mod_lt _ hk_pos⟩
        left_inv := fun i ↦ by
          ext; dsimp
          have hjk : j.1 % k = j.1 := Nat.mod_eq_of_lt (lt_of_lt_of_le j.2 huk)
          rw [hjk]
          have hjl : j.1 < k := lt_of_lt_of_le j.2 huk
          by_cases hsum : i.1 + j.1 < k
          · rw [Nat.mod_eq_of_lt hsum]
            have : i.1 + j.1 + k - j.1 = i.1 + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
          · have hmod : (i.1 + j.1) % k = i.1 + j.1 - k := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hmod]
            have : i.1 + j.1 - k + k - j.1 = i.1 := by omega
            rw [this, Nat.mod_eq_of_lt i.2]
        right_inv := fun x ↦ by
          ext; dsimp
          have hjk : j.1 % k = j.1 := Nat.mod_eq_of_lt (lt_of_lt_of_le j.2 huk)
          have hjl : j.1 < k := lt_of_lt_of_le j.2 huk
          rw [hjk, Nat.mod_add_mod]
          have : x.1 + k - j.1 + j.1 = x.1 + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt x.2] }
    exact Fintype.sum_equiv rot (fun i ↦ indicator i j)
      (fun x ↦ if u ∣ shift (part (v x)) then 1 else 0) fun _ ↦ rfl
  have hk_eq : k = u * M := by
    calc k = ∑ _i : Fin k, 1 := by simp
      _ = ∑ i : Fin k, ∑ j : Fin u, indicator i j := sum_congr rfl fun i _ ↦ (hrow_sum i).symm
      _ = ∑ j : Fin u, ∑ i : Fin k, indicator i j := sum_comm
      _ = ∑ _j : Fin u, M := sum_congr rfl fun j _ ↦ hcol_sum j
      _ = u * M := by simp
  exact ⟨M, hk_eq⟩

/-- Corollary specialized directly to `IsTightCycle`: if a tight `k`-cycle in a `k`-circle-layered
`u`-uniform hypergraph (`1 ≤ u ≤ k`) is not surjective onto `Fin k` under `part`, then `u ∣ k`. -/
theorem IsTightCycle.dvd_of_not_surjective {V : Type*} [DecidableEq V] {u k : ℕ}
    (hu : 1 ≤ u) (huk : u ≤ k) {G : UniformHypergraph u V} {part : V → Fin k}
    (hlayer : IsCircleLayered G part) {v : Fin k → V}
    (hcyc : IsTightCycle (by omega) G v) (hmiss : ¬ Function.Surjective (part ∘ v)) :
    u ∣ k :=
  dvd_of_isCircleLayered_of_not_surjective hu huk hlayer hcyc.2 hmiss

/-- Contrapositive: when `¬ (u ∣ k)` and `1 ≤ u ≤ k`, every tight `k`-cycle `v` in a
`k`-circle-layered `u`-uniform hypergraph visits every vertex part
(`Function.Bijective (part ∘ v)`), and in fact winds consecutively around `Fin k`. -/
theorem IsTightCycle.bijective_part_comp_of_not_dvd {V : Type*} [DecidableEq V] {u k : ℕ}
    (hu : 1 ≤ u) (huk : u ≤ k) (hndvd : ¬ (u ∣ k)) {G : UniformHypergraph u V} {part : V → Fin k}
    (hlayer : IsCircleLayered G part) {v : Fin k → V} (hcyc : IsTightCycle (by omega) G v) :
    Function.Bijective (part ∘ v) := by
  have hsurj : Function.Surjective (part ∘ v) := by
    by_contra hns
    exact hndvd (hcyc.dvd_of_not_surjective hu huk hlayer hns)
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, rfl⟩

end CircleLayered

section Tripartite

/-- The three equally spaced partition indices `{i, (i + δ) mod k, (i + 2δ) mod k}` in `Fin k`,
where `δ = ⌈k / 3⌉ = (k + 2) / 3`. -/
def tripartiteSet (k : ℕ) (i : Fin k) : Finset (Fin k) :=
  let δ := (k + 2) / 3
  {i, ⟨(i.1 + δ) % k, Nat.mod_lt _ (Fin.pos i)⟩,
    ⟨(i.1 + 2 * δ) % k, Nat.mod_lt _ (Fin.pos i)⟩}

/-- For `k ≥ 5`, `tripartiteSet k i` consists of `3` pairwise distinct partition indices. -/
theorem card_tripartiteSet {k : ℕ} (hk : 5 ≤ k) (i : Fin k) :
    #(tripartiteSet k i) = 3 := by
  dsimp [tripartiteSet]
  set δ := (k + 2) / 3
  have hδ1 : 1 ≤ δ := by omega
  have h2δ_lt : 2 * δ < k := by omega
  let p₁ : Fin k := ⟨(i.1 + δ) % k, Nat.mod_lt _ (Fin.pos i)⟩
  let p₂ : Fin k := ⟨(i.1 + 2 * δ) % k, Nat.mod_lt _ (Fin.pos i)⟩
  have h01 : i ≠ p₁ := by
    intro hEq
    have hval := congrArg Fin.val hEq
    dsimp [p₁] at hval
    by_cases hlt : i.1 + δ < k
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
  have h02 : i ≠ p₂ := by
    intro hEq
    have hval := congrArg Fin.val hEq
    dsimp [p₂] at hval
    by_cases hlt : i.1 + 2 * δ < k
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
  have h12 : p₁ ≠ p₂ := by
    intro hEq
    have hval := congrArg Fin.val hEq
    dsimp [p₁, p₂] at hval
    have hi : i.1 < k := i.2
    have hm1 : (i.1 + δ) % k = if i.1 + δ < k then i.1 + δ else i.1 + δ - k := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hm2 : (i.1 + 2 * δ) % k = if i.1 + 2 * δ < k then i.1 + 2 * δ else i.1 + 2 * δ - k := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hm1, hm2] at hval
    split_ifs at hval <;> omega
  have hnot : i ∉ ({p₁, p₂} : Finset (Fin k)) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨h01, h02⟩
  change #(insert i {p₁, p₂}) = 3
  rw [card_insert_of_notMem hnot, card_pair h12]

/-- **Tripartite arc non-covering theorem.**
Whenever `1 ≤ u` and `gammaInv 3 u < k`, every length-`u` cyclic arc in `Fin k` intersects
`tripartiteSet k i` in at most `2` elements. -/
theorem card_inter_tripartite_le_two_of_gammaInv_lt {u k : ℕ} (hu : 1 ≤ u)
    (hk : gammaInv 3 u < k) (i s : Fin k) :
    #(tripartiteSet k i ∩ TauCeti.UniformHypergraph.cyclicArcFinset k u s) ≤ 2 := by
  have hk_pos : 0 < k := Fin.pos i
  have hu_lt_gamma : u < gamma 3 k := (gammaInv_lt_iff_lt_gamma (by decide) hu).mp hk
  have hu_lt_k : u < k := by
    unfold gamma at hu_lt_gamma
    omega
  by_cases hk5 : k < 5
  · by_cases hu2 : u ≤ 2
    · exact (card_le_card inter_subset_right).trans
        ((TauCeti.UniformHypergraph.card_cyclicArcFinset hu_lt_k.le s).le.trans hu2)
    · exfalso
      unfold gamma at hu_lt_gamma
      omega
  · push Not at hk5
    have hcard3 := card_tripartiteSet hk5 i
    by_contra hgt
    have hsub : tripartiteSet k i ⊆ TauCeti.UniformHypergraph.cyclicArcFinset k u s := by
      have hle : #(tripartiteSet k i ∩ TauCeti.UniformHypergraph.cyclicArcFinset k u s) ≤
          #(tripartiteSet k i) := card_le_card inter_subset_left
      have hge : #(tripartiteSet k i) ≤
          #(tripartiteSet k i ∩ TauCeti.UniformHypergraph.cyclicArcFinset k u s) := by omega
      have heq := eq_of_subset_of_card_le inter_subset_left hge
      intro x hx
      exact (mem_inter.mp (heq ▸ hx)).2
    set δ := (k + 2) / 3
    let p₀ : Fin k := i
    let p₁ : Fin k := ⟨(i.1 + δ) % k, Nat.mod_lt _ hk_pos⟩
    let p₂ : Fin k := ⟨(i.1 + 2 * δ) % k, Nat.mod_lt _ hk_pos⟩
    have hp₀ : p₀ ∈ TauCeti.UniformHypergraph.cyclicArcFinset k u s :=
      hsub (by simp [tripartiteSet, p₀])
    have hp₁ : p₁ ∈ TauCeti.UniformHypergraph.cyclicArcFinset k u s :=
      hsub (by simp [tripartiteSet, p₁, δ])
    have hp₂ : p₂ ∈ TauCeti.UniformHypergraph.cyclicArcFinset k u s :=
      hsub (by simp [tripartiteSet, p₂, δ])
    rcases TauCeti.UniformHypergraph.mem_cyclicArcFinset_iff.mp hp₀ with ⟨j₀, hj₀, h₀⟩
    rcases TauCeti.UniformHypergraph.mem_cyclicArcFinset_iff.mp hp₁ with ⟨j₁, hj₁, h₁⟩
    rcases TauCeti.UniformHypergraph.mem_cyclicArcFinset_iff.mp hp₂ with ⟨j₂, hj₂, h₂⟩
    have hstep_mod : ∀ (a b step : ℕ), a < u → b < u → step < k →
        ((s.1 + a) % k + step) % k = (s.1 + b) % k →
        (a ≤ b ∧ b - a = step) ∨ (b < a ∧ k - (a - b) = step) := by
      intro a b step ha hb hstep hmod
      rw [Nat.mod_add_mod] at hmod
      have hdiff : (a + step) % k = b := by
        have h1 : (s.1 + (a + step) % k) % k = (s.1 + b) % k := by
          rw [Nat.add_mod s.1 ((a + step) % k), Nat.mod_mod, ← Nat.add_mod, ← Nat.add_assoc]
          exact hmod
        have hslt : s.1 < k := s.2
        have hm_lt : (a + step) % k < k := Nat.mod_lt _ hk_pos
        have hblt : b < k := by omega
        have hif : ∀ x < k, (s.1 + x) % k = if s.1 + x < k then s.1 + x else s.1 + x - k := by
          intro x _
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hif _ hm_lt, hif b hblt] at h1
        split_ifs at h1 <;> omega
      by_cases hab : a ≤ b
      · left
        have hsum_lt : a + step < k := by
          by_contra hge
          have hmod_sub : (a + step) % k = a + step - k := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        rw [Nat.mod_eq_of_lt hsum_lt] at hdiff
        omega
      · right
        have hsum_ge : k ≤ a + step := by
          by_contra hlt
          rw [Nat.mod_eq_of_lt (by omega)] at hdiff
          omega
        have hmod_sub : (a + step) % k = a + step - k := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod_sub] at hdiff
        omega
    have h01 : ((s.1 + j₀) % k + δ) % k = (s.1 + j₁) % k := by
      rw [h₀, h₁]
    have h12 : ((s.1 + j₁) % k + δ) % k = (s.1 + j₂) % k := by
      rw [h₁, h₂]
      dsimp [p₁, p₂]
      rw [Nat.mod_add_mod]
      congr 1; omega
    have h20 : ((s.1 + j₂) % k + (k - 2 * δ)) % k = (s.1 + j₀) % k := by
      rw [h₂, h₀]
      dsimp [p₂, p₀]
      rw [Nat.mod_add_mod]
      have h2δ_lt : 2 * δ < k := by omega
      have : i.1 + 2 * δ + (k - 2 * δ) = i.1 + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    unfold gamma at hu_lt_gamma
    rcases hstep_mod j₀ j₁ δ hj₀ hj₁ (by omega) h01 with ⟨_, hd01⟩ | ⟨_, hd01⟩ <;>
    rcases hstep_mod j₁ j₂ δ hj₁ hj₂ (by omega) h12 with ⟨_, hd12⟩ | ⟨_, hd12⟩ <;>
    rcases hstep_mod j₂ j₀ (k - 2 * δ) hj₂ hj₀ (by omega) h20 with ⟨_, hd20⟩ | ⟨_, hd20⟩ <;>
    omega

/-- Corollary for `k`-circle-layered `u`-uniform hypergraphs: when `1 ≤ u` and `gammaInv 3 u < k`,
every hyperedge `e ∈ G.edges` meets at most `2` of the `3` vertex parts in `tripartiteSet k i`. -/
theorem card_inter_tripartiteSet_image_le_two {V : Type*} {u k : ℕ}
    (hu : 1 ≤ u) (hk : gammaInv 3 u < k) {G : UniformHypergraph u V} {part : V → Fin k}
    (hlayer : IsCircleLayered G part) {e : Finset V} (he : e ∈ G.edges) (i : Fin k) :
    #(tripartiteSet k i ∩ e.image part) ≤ 2 := by
  obtain ⟨s, hs⟩ := hlayer e he
  rw [hs]
  exact card_inter_tripartite_le_two_of_gammaInv_lt hu hk i s

end Tripartite

section NonVacuityExamples

example : gamma 3 7 = 5 ∧ gammaInv 3 3 = 4 ∧ gammaInv 3 4 = 5 := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [gammaInv_three_eq (by decide)]
  · rw [gammaInv_three_eq (by decide)]

example :
    let G := TauCeti.UniformHypergraph.tightCycle 3 5 (by decide)
    IsCircleLayered G id ∧ IsTightCycle (by decide) G id ∧ ¬ (3 ∣ 5) := by
  refine ⟨fun e he ↦ ?_, ⟨Function.injective_id, fun i ↦ ?_⟩, by decide⟩
  · rcases (TauCeti.UniformHypergraph.mem_tightCycle_edges_iff (by decide)).mp he with ⟨i, rfl⟩
    exact ⟨i, by simp⟩
  · rw [TauCeti.UniformHypergraph.mem_tightCycle_edges_iff (by decide)]
    refine ⟨i, ?_⟩
    ext x
    simp [cycleWindowEdge, TauCeti.UniformHypergraph.mem_cyclicArcFinset_iff, Fin.ext_iff]

end NonVacuityExamples

end PaperLib.UniformHypergraph
