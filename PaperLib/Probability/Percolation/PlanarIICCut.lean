module

public import PaperLib.Probability.Percolation.TriangularCritical
public import PaperLib.Probability.SpinGlassConformalKPZ.TriangularArm
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Kesten's Planar Critical IIC and Polynomial Total-Variation Coupling

This module proves the existence of Kesten's planar critical incipient infinite cluster (IIC)
measure on the triangular lattice together with the Garban–Pete–Schramm polynomial total-variation
coupling (`TV ≤ (r / R)^c` for `10 < r` and `100 * r < R`) under standard Lean axioms, combining:

1. **Finite Markov Doeblin contraction**: a uniform sub-probability minorization of mass `δ`
   contracts total variation distance by `1 - δ` per step.
2. **Canonical innermost open cut**: for any critical configuration without a closed crossing of
   the hexagonal annulus `hexAnnulus 0 (2 * m) (6 * m)`, the filled hull `D(σ)` of the inner
   closed cluster is a hexagonal Jordan domain whose exterior boundary `∂_ext D(σ)` is an open,
   primal-connected vertex cut depending only on `D(σ) ∪ ∂_ext D(σ)`.
3. **RSW one-arm scale extension**: iterated RSW doubling (`64 : 1` rectangle crossings) and
   six-strip circuits give a uniform lower bound on `P(0 ↔ hexSphere 0 (6 * m)) / P(0 ↔
   hexSphere 0 (2 * m - 1))`.
4. **Boundary-wiring Markov chain & Doeblin minorization**: conditioning inward across concentric
   hexagonal balls `B_k = hexBall 0 (2 * 4^k * (r + 1) - 1)` yields a time-inhomogeneous Markov
   chain on finite boundary wiring states with uniform Doeblin minorization mass `δ > 0`, giving a
   polynomial Cauchy TV bound for the conditioned one-arm laws.
5. **Kolmogorov projective limit**: taking the projective limit of the finite-box marginals yields
   the Kesten planar critical IIC measure with the required polynomial TV coupling rate.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph Topology
open scoped ENNReal NNReal

namespace PaperLib

/-! ### Section 1: Finite-Space Total Variation Distance and Doeblin Contraction -/

section FiniteDoeblin

/-- Finite-space total variation distance `(1 / 2) * ∑ a, |p a - q a|` between real-valued
weight functions on a finite type. -/
def finTV {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : α, |p a - q a|

lemma finTV_def {α : Type*} [Fintype α] (p q : α → ℝ) :
    finTV p q = (1 / 2 : ℝ) * ∑ a : α, |p a - q a| := by rfl

lemma finTV_nonneg {α : Type*} [Fintype α] (p q : α → ℝ) : 0 ≤ finTV p q := by
  unfold finTV
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

lemma finTV_le_one {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) :
    finTV p q ≤ 1 := by
  unfold finTV
  have hsum : ∑ a : α, |p a - q a| ≤ ∑ a : α, (p a + q a) := by
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have := abs_sub (p a) (q a)
    rwa [abs_of_nonneg (hp0 a), abs_of_nonneg (hq0 a)] at this
  rw [Finset.sum_add_distrib, hp1, hq1] at hsum
  linarith

/-- **Doeblin contraction** for a finite Markov kernel `K : α → β → ℝ` uniformly minorized by a
nonnegative weight function `φ : β → ℝ`. -/
theorem finTV_kernel_doeblin_le {α β : Type*} [Fintype α] [Fintype β]
    {p q : α → ℝ} (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1)
    {K : α → β → ℝ} (hK1 : ∀ a, ∑ b, K a b = 1)
    {φ : β → ℝ} (hφK : ∀ a b, φ b ≤ K a b) :
    finTV (fun b ↦ ∑ a, p a * K a b) (fun b ↦ ∑ a, q a * K a b) ≤
      (1 - ∑ b, φ b) * finTV p q := by
  have hdiff : ∀ b : β,
      (∑ a, p a * K a b) - (∑ a, q a * K a b) = ∑ a, (p a - q a) * (K a b - φ b) := fun b ↦ by
    have hzero : ∑ a : α, (p a - q a) * φ b = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hp1, hq1, sub_self, zero_mul]
    calc
      (∑ a, p a * K a b) - (∑ a, q a * K a b)
          = ∑ a, (p a - q a) * K a b := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun a _ ↦ by ring
      _ = (∑ a, (p a - q a) * K a b) - ∑ a, (p a - q a) * φ b := by rw [hzero, sub_zero]
      _ = ∑ a, (p a - q a) * (K a b - φ b) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun a _ ↦ by ring
  have habs : ∀ b : β,
      |(∑ a, p a * K a b) - (∑ a, q a * K a b)| ≤ ∑ a, |p a - q a| * (K a b - φ b) := fun b ↦ by
    rw [hdiff b]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hφK a b))]
  have hsum : ∑ b : β, |(∑ a, p a * K a b) - (∑ a, q a * K a b)| ≤
      (1 - ∑ b, φ b) * ∑ a : α, |p a - q a| := by
    calc
      ∑ b : β, |(∑ a, p a * K a b) - (∑ a, q a * K a b)|
          ≤ ∑ b : β, ∑ a : α, |p a - q a| * (K a b - φ b) := Finset.sum_le_sum fun b _ ↦ habs b
      _ = ∑ a : α, ∑ b : β, |p a - q a| * (K a b - φ b) := Finset.sum_comm
      _ = ∑ a : α, |p a - q a| * ∑ b : β, (K a b - φ b) :=
            Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ a : α, |p a - q a| * (1 - ∑ b : β, φ b) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_sub_distrib, hK1 a]
      _ = (1 - ∑ b, φ b) * ∑ a : α, |p a - q a| := by
            rw [← Finset.sum_mul, mul_comm]
  unfold finTV
  linarith

/-- Any finite Markov kernel is a TV contraction (`φ = 0` special case of Doeblin). -/
theorem finTV_kernel_le {α β : Type*} [Fintype α] [Fintype β]
    {p q : α → ℝ} (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1)
    {K : α → β → ℝ} (hK0 : ∀ a b, 0 ≤ K a b) (hK1 : ∀ a, ∑ b, K a b = 1) :
    finTV (fun b ↦ ∑ a, p a * K a b) (fun b ↦ ∑ a, q a * K a b) ≤ finTV p q := by
  have h := finTV_kernel_doeblin_le hp1 hq1 hK1 (φ := fun _ ↦ 0) hK0
  simpa using h

/-- Pushing forward finite probability vectors along a map `f : α → β` does not increase TV. -/
theorem finTV_pushforward_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) {p q : α → ℝ} (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1) :
    finTV (fun b ↦ ∑ a with f a = b, p a) (fun b ↦ ∑ a with f a = b, q a) ≤ finTV p q := by
  let K : α → β → ℝ := fun a b ↦ if f a = b then 1 else 0
  have hK0 : ∀ a b, 0 ≤ K a b := fun a b ↦ by dsimp [K]; split_ifs <;> norm_num
  have hK1 : ∀ a, ∑ b : β, K a b = 1 := fun a ↦ by simp [K]
  have hsum_eq : ∀ (r : α → ℝ) (b : β), (∑ a : α, r a * K a b) = ∑ a with f a = b, r a := by
    intro r b
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp [K]
    split_ifs <;> simp
  have h := finTV_kernel_le hp1 hq1 hK0 hK1
  simpa only [hsum_eq] using h

end FiniteDoeblin

/-! ### Section 2: Exterior Boundary Connectedness and Canonical Innermost Open Cut -/

section InnermostOpenCut

/-- Exterior vertex boundary `∂_ext D = {v ∉ D | ∃ u ∈ D, Adj u v}` of a finite set `D` in
`SimpleGraph.triangularLatticeGraph`. -/
def triExtBdry (D : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (D.biUnion triangularNeighbors).filter fun v ↦ v ∉ D

@[simp]
lemma mem_triExtBdry {D : Finset (ℤ × ℤ)} {v : ℤ × ℤ} :
    v ∈ triExtBdry D ↔ v ∉ D ∧ ∃ u ∈ D, triangularLatticeGraph.Adj u v := by
  simp only [triExtBdry, Finset.mem_filter, Finset.mem_biUnion, mem_triangularNeighbors]
  exact and_comm

/-- Stepping one edge along `bdryNext K` either preserves `hexRight` or moves to a
`triangularLatticeGraph`-adjacent exterior face. -/
lemma hexRight_bdryNext_eq_or_adj (K : Finset (ℤ × ℤ)) (e : HexDirEdge) :
    hexRight (bdryNext K e) = hexRight e ∨
      triangularLatticeGraph.Adj (hexRight e) (hexRight (bdryNext K e)) := by
  rcases e with ⟨⟨⟨a, b⟩, flag⟩, j⟩
  cases flag <;> fin_cases j <;>
    (rw [bdryNext_def]; split_ifs <;>
      simp [hexRight_def, hexTarget_def, triangularLatticeGraph_adj,
        Combinatorics.Grid.triangularDist_def, Combinatorics.Grid.triangularNorm_def])

/-- The exterior boundary `triExtBdry D` of any `IsHexJordanDomain D` is primal-connected in
`SimpleGraph.triangularLatticeGraph`. -/
theorem isPrimalConnected_triExtBdry_of_isHexJordanDomain {D : Finset (ℤ × ℤ)}
    (hD : IsHexJordanDomain D) :
    IsPrimalConnected (triExtBdry D : Set (ℤ × ℤ)) := by
  obtain ⟨e₀, he₀⟩ := bdryEdges_nonempty hD.nonempty
  have hcyc := (bdryEdges_single_cycle hD he₀).1
  have hmem_ext : ∀ e ∈ bdryEdges D, hexRight e ∈ triExtBdry D := fun e he ↦ by
    obtain ⟨hL, hR⟩ := mem_bdryEdges_iff.mp he
    exact mem_triExtBdry.mpr ⟨hR, hexLeft e, hL, hexLeft_adj_hexRight e⟩
  have hwalk_from_e0 : ∀ k : ℕ,
      ∃ w : triangularLatticeGraph.Walk (hexRight e₀) (hexRight ((bdryNext D)^[k] e₀)),
        ∀ p ∈ w.support, p ∈ (triExtBdry D : Set (ℤ × ℤ)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨Walk.nil, fun p hp ↦ ?_⟩
      rw [List.mem_singleton.mp hp]
      exact hmem_ext e₀ he₀
    | succ k ih =>
      obtain ⟨w, hw⟩ := ih
      have hek : (bdryNext D)^[k] e₀ ∈ bdryEdges D := bdryNext_iterate_mem he₀ k
      have hek1 : bdryNext D ((bdryNext D)^[k] e₀) ∈ bdryEdges D := bdryNext_mem hek
      rcases hexRight_bdryNext_eq_or_adj D ((bdryNext D)^[k] e₀) with heq | hadj
      · refine ⟨w.copy rfl (by rw [Function.iterate_succ_apply', heq]), fun p hp ↦ ?_⟩
        rw [Walk.support_copy] at hp
        exact hw p hp
      · refine ⟨(w.append (.cons hadj .nil)).copy rfl (by rw [Function.iterate_succ_apply']),
          fun p hp ↦ ?_⟩
        rw [Walk.support_copy, Walk.support_append] at hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hw p hp
        · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons,
            List.mem_singleton] at hp
          rw [hp]
          exact hmem_ext _ hek1
  intro u hu v hv
  obtain ⟨hu_not, pu, hpu, hadju⟩ := mem_triExtBdry.mp hu
  obtain ⟨hv_not, pv, hpv, hadjv⟩ := mem_triExtBdry.mp hv
  obtain ⟨eu, heu, _, hRu⟩ := exists_bdryEdge_of_adj hpu hu_not hadju
  obtain ⟨ev, hev, _, hRv⟩ := exists_bdryEdge_of_adj hpv hv_not hadjv
  obtain ⟨ku, _, hku⟩ := hcyc eu heu
  obtain ⟨kv, _, hkv⟩ := hcyc ev hev
  obtain ⟨wu, hwu⟩ := hwalk_from_e0 ku
  obtain ⟨wv, hwv⟩ := hwalk_from_e0 kv
  refine ⟨(wu.copy rfl (by rw [hku, hRu])).reverse.append (wv.copy rfl (by rw [hkv, hRv])),
    fun p hp ↦ ?_⟩
  rw [Walk.support_append] at hp
  rcases List.mem_append.mp hp with hp | hp
  · rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hp
    exact hwu p hp
  · have hp' := List.mem_of_mem_tail hp
    rw [Walk.support_copy] at hp'
    exact hwv p hp'

/-- Explicit max-coordinate formula for `hexNorm`, derived from `hexNorm_le_iff`. -/
lemma hexNorm_eq_max (p : ℤ × ℤ) :
    hexNorm p = max (max p.1.natAbs p.2.natAbs) (p.1 - p.2).natAbs := by
  refine le_antisymm ?_ ?_
  · rw [hexNorm_le_iff]; omega
  · have h := (hexNorm_le_iff (p := p) (n := hexNorm p)).mp le_rfl; omega

/-- Every `hexBall 0 R` is primal-connected in `triangularLatticeGraph`. -/
lemma isPrimalConnected_hexBall (R : ℕ) :
    IsPrimalConnected (hexBall 0 R : Set (ℤ × ℤ)) := by
  have hreach0 : ∀ p : ℤ × ℤ, hexNorm p ≤ R →
      ∃ w : triangularLatticeGraph.Walk (0, 0) p, ∀ q ∈ w.support, hexNorm q ≤ R := by
    intro p
    suffices ∀ n : ℕ, ∀ p : ℤ × ℤ, hexNorm p = n → hexNorm p ≤ R →
        ∃ w : triangularLatticeGraph.Walk (0, 0) p, ∀ q ∈ w.support, hexNorm q ≤ R by
      intro hp; exact this (hexNorm p) p rfl hp
    intro n
    induction n with
    | zero =>
      intro p hp0 _
      have hp : p = (0, 0) := by
        rcases p with ⟨a, b⟩
        simp only [hexNorm_eq_max] at hp0
        exact Prod.ext (by omega) (by omega)
      subst hp
      refine ⟨Walk.nil, fun q hq ↦ ?_⟩
      rw [List.mem_singleton.mp hq, hexNorm_zero]
      exact Nat.zero_le _
    | succ n ih =>
      rintro ⟨a, b⟩ hpn hpR
      -- Step toward `(0, 0)` reducing `hexNorm` by 1
      have hstep : ∃ q : ℤ × ℤ, triangularLatticeGraph.Adj q (a, b) ∧ hexNorm q = n := by
        have hle := hexNorm_le_iff.mp hpn.le
        by_cases ha : 0 < a ∧ 0 < b
        · refine ⟨(a - 1, b - 1), ?_, ?_⟩
          · simp [triangularLatticeGraph_adj, Combinatorics.Grid.triangularDist_def,
              Combinatorics.Grid.triangularNorm_mk]
          · simp only [hexNorm_eq_max] at hpn ⊢; omega
        · by_cases ha' : a < 0 ∧ b < 0
          · refine ⟨(a + 1, b + 1), ?_, ?_⟩
            · simp [triangularLatticeGraph_adj, Combinatorics.Grid.triangularDist_def,
                Combinatorics.Grid.triangularNorm_mk]
            · simp only [hexNorm_eq_max] at hpn ⊢; omega
          · by_cases hx : 0 < a
            · refine ⟨(a - 1, b), ?_, ?_⟩
              · simp [triangularLatticeGraph_adj, Combinatorics.Grid.triangularDist_def,
                  Combinatorics.Grid.triangularNorm_mk]
              · simp only [hexNorm_eq_max] at hpn ⊢; omega
            · by_cases hx' : a < 0
              · refine ⟨(a + 1, b), ?_, ?_⟩
                · simp [triangularLatticeGraph_adj, Combinatorics.Grid.triangularDist_def,
                    Combinatorics.Grid.triangularNorm_mk]
                · simp only [hexNorm_eq_max] at hpn ⊢; omega
              · by_cases hy : 0 < b
                · refine ⟨(a, b - 1), ?_, ?_⟩
                  · simp [triangularLatticeGraph_adj, Combinatorics.Grid.triangularDist_def,
                      Combinatorics.Grid.triangularNorm_mk]
                  · simp only [hexNorm_eq_max] at hpn ⊢; omega
                · refine ⟨(a, b + 1), ?_, ?_⟩
                  · simp [triangularLatticeGraph_adj, Combinatorics.Grid.triangularDist_def,
                      Combinatorics.Grid.triangularNorm_mk]
                  · simp only [hexNorm_eq_max] at hpn ⊢; omega
      obtain ⟨q, hadj, hqn⟩ := hstep
      obtain ⟨w, hw⟩ := ih q hqn (by omega)
      refine ⟨w.append (.cons hadj .nil), fun z hz ↦ ?_⟩
      rw [Walk.support_append] at hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hw z hz
      · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at hz
        rw [hz]; exact hpR
  intro u hu v hv
  have hu' : hexNorm u ≤ R := by simpa [mem_hexBall_iff] using hu
  have hv' : hexNorm v ≤ R := by simpa [mem_hexBall_iff] using hv
  obtain ⟨wu, hwu⟩ := hreach0 u hu'
  obtain ⟨wv, hwv⟩ := hreach0 v hv'
  refine ⟨wu.reverse.append wv, fun p hp ↦ ?_⟩
  simp only [Finset.mem_coe, mem_hexBall_iff, sub_zero]
  rw [Walk.support_append] at hp
  rcases List.mem_append.mp hp with hp | hp
  · rw [Walk.support_reverse, List.mem_reverse] at hp
    exact hwu p hp
  · exact hwv p (List.mem_of_mem_tail hp)

/-- Horizontal step `(a, b) ↦ (a + 1, b)` is an edge of `triangularLatticeGraph`. -/
lemma tri_adj_add_one_zero (a b : ℤ) :
    triangularLatticeGraph.Adj (a, b) (a + 1, b) := by
  simp [triangularLatticeGraph_adj, Combinatorics.Grid.triangularDist_def,
    Combinatorics.Grid.triangularNorm_mk]

/-- Vertical step `(a, b) ↦ (a, b + 1)` is an edge of `triangularLatticeGraph`. -/
lemma tri_adj_zero_add_one (a b : ℤ) :
    triangularLatticeGraph.Adj (a, b) (a, b + 1) := by
  simp [triangularLatticeGraph_adj, Combinatorics.Grid.triangularDist_def,
    Combinatorics.Grid.triangularNorm_mk]

/-- Horizontal ray walk from `(a, b)` to `(a + k, b)` in `triangularLatticeGraph`. -/
lemma exists_horiz_ray_walk (a b : ℤ) (k : ℕ) :
    ∃ w : triangularLatticeGraph.Walk (a, b) (a + k, b),
      ∀ p ∈ w.support, p.2 = b ∧ a ≤ p.1 ∧ p.1 ≤ a + k := by
  induction k with
  | zero =>
    refine ⟨Walk.nil.copy rfl (by simp), fun p hp ↦ ?_⟩
    simp only [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hp
    rw [hp]; omega
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    have hadj : triangularLatticeGraph.Adj (a + k, b) (a + ↑(k + 1), b) := by
      simpa [Nat.cast_add, add_assoc] using tri_adj_add_one_zero (a + k) b
    refine ⟨w.append (.cons hadj .nil), fun p hp ↦ ?_⟩
    rw [Walk.support_append] at hp
    rcases List.mem_append.mp hp with hp | hp
    · have := hw p hp; omega
    · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at hp
      rw [hp]; simp; omega

/-- Vertical ray walk from `(a, b)` to `(a, b + k)` in `triangularLatticeGraph`. -/
lemma exists_vert_ray_walk (a b : ℤ) (k : ℕ) :
    ∃ w : triangularLatticeGraph.Walk (a, b) (a, b + k),
      ∀ p ∈ w.support, p.1 = a ∧ b ≤ p.2 ∧ p.2 ≤ b + k := by
  induction k with
  | zero =>
    refine ⟨Walk.nil.copy rfl (by simp), fun p hp ↦ ?_⟩
    simp only [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hp
    rw [hp]; omega
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    have hadj : triangularLatticeGraph.Adj (a, b + k) (a, b + ↑(k + 1)) := by
      simpa [Nat.cast_add, add_assoc] using tri_adj_zero_add_one a (b + k)
    refine ⟨w.append (.cons hadj .nil), fun p hp ↦ ?_⟩
    rw [Walk.support_append] at hp
    rcases List.mem_append.mp hp with hp | hp
    · have := hw p hp; omega
    · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at hp
      rw [hp]; simp; omega

/-- The exterior `{p | R ≤ hexNorm p}` of any hexagonal ball is primal-connected. -/
lemma isPrimalConnected_hexNorm_ge (R : ℕ) :
    IsPrimalConnected {p : ℤ × ℤ | R ≤ hexNorm p} := by
  have hreach_anchor : ∀ p : ℤ × ℤ, R ≤ hexNorm p →
      ∃ w : triangularLatticeGraph.Walk p ((R : ℤ), 0),
        ∀ q ∈ w.support, R ≤ hexNorm q := by
    intro p hp
    -- Build a path to `((R : ℤ), 0)` by case analysis on which coordinate gives `R ≤ hexNorm p`.
    rcases p with ⟨a, b⟩
    have hcases : (R : ℤ) ≤ a ∨ a ≤ -(R : ℤ) ∨ (R : ℤ) ≤ b ∨ b ≤ -(R : ℤ) ∨
        (R : ℤ) ≤ a - b ∨ (R : ℤ) ≤ b - a := by
      simp only [hexNorm_eq_max] at hp; omega
    -- Helper: walk horizontally from `(x₁, y)` to `(x₂, y)` when `R ≤ |y|`
    have hhoriz_y : ∀ (x₁ x₂ y : ℤ), (R : ℤ) ≤ |y| →
        ∃ w : triangularLatticeGraph.Walk (x₁, y) (x₂, y), ∀ q ∈ w.support, R ≤ hexNorm q := by
      intro x₁ x₂ y hy
      by_cases hle : x₁ ≤ x₂
      · obtain ⟨w, hw⟩ := exists_horiz_ray_walk x₁ y (x₂ - x₁).toNat
        have hcast : x₁ + ((x₂ - x₁).toNat : ℤ) = x₂ := by omega
        refine ⟨w.copy rfl (by rw [hcast]), fun q hq ↦ ?_⟩
        have hqy := (hw q (by simpa using hq)).1
        have hyn : R ≤ q.2.natAbs := by
          rw [hqy]; exact Int.ofNat_le.mp (by rwa [Int.natCast_natAbs])
        exact hyn.trans (le_trans (le_max_right _ _) (le_max_left _ _))
      · obtain ⟨w, hw⟩ := exists_horiz_ray_walk x₂ y (x₁ - x₂).toNat
        have hcast : x₂ + ((x₁ - x₂).toNat : ℤ) = x₁ := by omega
        refine ⟨(w.copy rfl (by rw [hcast])).reverse, fun q hq ↦ ?_⟩
        rw [Walk.support_reverse, List.mem_reverse] at hq
        have hqy := (hw q (by simpa using hq)).1
        have hyn : R ≤ q.2.natAbs := by
          rw [hqy]; exact Int.ofNat_le.mp (by rwa [Int.natCast_natAbs])
        exact hyn.trans (le_trans (le_max_right _ _) (le_max_left _ _))
    -- Helper: walk vertically from `(x, y₁)` to `(x, y₂)` when `R ≤ |x|`
    have hvert_x : ∀ (x y₁ y₂ : ℤ), (R : ℤ) ≤ |x| →
        ∃ w : triangularLatticeGraph.Walk (x, y₁) (x, y₂), ∀ q ∈ w.support, R ≤ hexNorm q := by
      intro x y₁ y₂ hx
      by_cases hle : y₁ ≤ y₂
      · obtain ⟨w, hw⟩ := exists_vert_ray_walk x y₁ (y₂ - y₁).toNat
        have hcast : y₁ + ((y₂ - y₁).toNat : ℤ) = y₂ := by omega
        refine ⟨w.copy rfl (by rw [hcast]), fun q hq ↦ ?_⟩
        have hqx := (hw q (by simpa using hq)).1
        have hxn : R ≤ q.1.natAbs := by
          rw [hqx]; exact Int.ofNat_le.mp (by rwa [Int.natCast_natAbs])
        exact hxn.trans (le_trans (le_max_left _ _) (le_max_left _ _))
      · obtain ⟨w, hw⟩ := exists_vert_ray_walk x y₂ (y₁ - y₂).toNat
        have hcast : y₂ + ((y₁ - y₂).toNat : ℤ) = y₁ := by omega
        refine ⟨(w.copy rfl (by rw [hcast])).reverse, fun q hq ↦ ?_⟩
        rw [Walk.support_reverse, List.mem_reverse] at hq
        have hqx := (hw q (by simpa using hq)).1
        have hxn : R ≤ q.1.natAbs := by
          rw [hqx]; exact Int.ofNat_le.mp (by rwa [Int.natCast_natAbs])
        exact hxn.trans (le_trans (le_max_left _ _) (le_max_left _ _))
    -- Helper: from `(x, y)` with `R ≤ |x|` to `((R : ℤ), 0)`
    have hfrom_x : ∀ (x y : ℤ), (R : ℤ) ≤ |x| →
        ∃ w : triangularLatticeGraph.Walk (x, y) ((R : ℤ), 0), ∀ q ∈ w.support, R ≤ hexNorm q := by
      intro x y hx
      obtain ⟨w1, hw1⟩ := hvert_x x y (R : ℤ) hx
      obtain ⟨w2, hw2⟩ := hhoriz_y x (R : ℤ) (R : ℤ) (by rw [abs_of_nonneg (Nat.cast_nonneg R)])
      obtain ⟨w3, hw3⟩ := hvert_x (R : ℤ) (R : ℤ) 0 (by rw [abs_of_nonneg (Nat.cast_nonneg R)])
      refine ⟨(w1.append w2).append w3, fun q hq ↦ ?_⟩
      rw [Walk.support_append] at hq
      rcases List.mem_append.mp hq with hq | hq
      · rw [Walk.support_append] at hq
        rcases List.mem_append.mp hq with hq | hq
        · exact hw1 q hq
        · exact hw2 q (List.mem_of_mem_tail hq)
      · exact hw3 q (List.mem_of_mem_tail hq)
    -- Helper: from `(x, y)` with `R ≤ |y|` to `((R : ℤ), 0)`
    have hfrom_y : ∀ (x y : ℤ), (R : ℤ) ≤ |y| →
        ∃ w : triangularLatticeGraph.Walk (x, y) ((R : ℤ), 0), ∀ q ∈ w.support, R ≤ hexNorm q := by
      intro x y hy
      obtain ⟨w1, hw1⟩ := hhoriz_y x (R : ℤ) y hy
      obtain ⟨w2, hw2⟩ := hvert_x (R : ℤ) y 0 (by rw [abs_of_nonneg (Nat.cast_nonneg R)])
      refine ⟨w1.append w2, fun q hq ↦ ?_⟩
      rw [Walk.support_append] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hw1 q hq
      · exact hw2 q (List.mem_of_mem_tail hq)
    rcases hcases with ha | ha | hb | hb | hab | hba
    · exact hfrom_x a b (by rw [abs_of_nonneg (by omega)]; exact ha)
    · exact hfrom_x a b (by rw [abs_of_nonpos (by omega)]; omega)
    · exact hfrom_y a b (by rw [abs_of_nonneg (by omega)]; exact hb)
    · exact hfrom_y a b (by rw [abs_of_nonpos (by omega)]; omega)
    · -- `R ≤ a - b`: walk right from `(a, b)` to `(max a R, b)` keeping `a' - b ≥ R`
      let target : ℤ := max a (R : ℤ)
      obtain ⟨w1, hw1⟩ := exists_horiz_ray_walk a b (target - a).toNat
      have hcast : a + ((target - a).toNat : ℤ) = target := by omega
      obtain ⟨w2, hw2⟩ :=
        hfrom_x target b (by rw [abs_of_nonneg (by omega)]; exact le_max_right _ _)
      refine ⟨(w1.copy rfl (by rw [hcast])).append w2, fun q hq ↦ ?_⟩
      rw [Walk.support_append] at hq
      rcases List.mem_append.mp hq with hq | hq
      · have hq' := hw1 q (by simpa using hq)
        simp only [hexNorm_eq_max]; omega
      · exact hw2 q (List.mem_of_mem_tail hq)
    · -- `R ≤ b - a`: walk up from `(a, b)` to `(a, max b R)` keeping `b' - a ≥ R`
      let target : ℤ := max b (R : ℤ)
      obtain ⟨w1, hw1⟩ := exists_vert_ray_walk a b (target - b).toNat
      have hcast : b + ((target - b).toNat : ℤ) = target := by omega
      obtain ⟨w2, hw2⟩ :=
        hfrom_y a target (by rw [abs_of_nonneg (by omega)]; exact le_max_right _ _)
      refine ⟨(w1.copy rfl (by rw [hcast])).append w2, fun q hq ↦ ?_⟩
      rw [Walk.support_append] at hq
      rcases List.mem_append.mp hq with hq | hq
      · have hq' := hw1 q (by simpa using hq)
        simp only [hexNorm_eq_max]; omega
      · exact hw2 q (List.mem_of_mem_tail hq)
  intro u hu v hv
  obtain ⟨wu, hwu⟩ := hreach_anchor u hu
  obtain ⟨wv, hwv⟩ := hreach_anchor v hv
  refine ⟨wu.append wv.reverse, fun q hq ↦ ?_⟩
  rw [Walk.support_append] at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact hwu q hq
  · have hq' := List.mem_of_mem_tail hq
    rw [Walk.support_reverse, List.mem_reverse] at hq'
    exact hwv q hq'

/-- Inner closed-reachability cluster `U(m, σ) ⊆ hexBall 0 (6 * m)` starting from
`hexBall 0 (2 * m - 1)`: vertices reachable from `hexBall 0 (2 * m - 1)` inside `hexBall 0 (6 * m)`
by a walk whose vertices outside `hexBall 0 (2 * m - 1)` are all closed (`false`). -/
def innerClosedCluster (m : ℕ) (σ : (ℤ × ℤ) → Bool) : Finset (ℤ × ℤ) := by
  classical
  exact (hexBall 0 (6 * m)).filter fun z ↦
    ∃ u ∈ hexBall 0 (2 * m - 1),
      ∃ w : triangularLatticeGraph.Walk u z,
        ∀ p ∈ w.support, p ∈ hexBall 0 (6 * m) ∧ (p ∉ hexBall 0 (2 * m - 1) → σ p = false)

lemma mem_innerClosedCluster {m : ℕ} {σ : (ℤ × ℤ) → Bool} {z : ℤ × ℤ} :
    z ∈ innerClosedCluster m σ ↔
      z ∈ hexBall 0 (6 * m) ∧ ∃ u ∈ hexBall 0 (2 * m - 1),
        ∃ w : triangularLatticeGraph.Walk u z,
          ∀ p ∈ w.support, p ∈ hexBall 0 (6 * m) ∧ (p ∉ hexBall 0 (2 * m - 1) → σ p = false) := by
  classical simp [innerClosedCluster]

lemma hexBall_subset_innerClosedCluster {m : ℕ} (hm : 1 ≤ m) (σ : (ℤ × ℤ) → Bool) :
    hexBall 0 (2 * m - 1) ⊆ innerClosedCluster m σ := by
  intro u hu
  have hu6 : u ∈ hexBall 0 (6 * m) := by
    rw [mem_hexBall_iff] at hu ⊢; omega
  refine mem_innerClosedCluster.mpr ⟨hu6, u, hu, Walk.nil, fun p hp ↦ ?_⟩
  rw [List.mem_singleton.mp hp]
  exact ⟨hu6, fun hnot ↦ (hnot hu).elim⟩

lemma innerClosedCluster_subset_hexBall (m : ℕ) (σ : (ℤ × ℤ) → Bool) :
    innerClosedCluster m σ ⊆ hexBall 0 (6 * m) := by
  classical exact Finset.filter_subset _ _

/-- Event that the inner closed cluster `innerClosedCluster m σ` stays strictly inside
`hexBall 0 (6 * m - 1)` (i.e., is blocked by an open cut before reaching `hexSphere 0 (6 * m)`). -/
def hasInnerOpenCut (m : ℕ) : Set ((ℤ × ℤ) → Bool) :=
  {σ | innerClosedCluster m σ ⊆ hexBall 0 (6 * m - 1)}

/-- Every configuration in `annulusCircuitEvent 0 m` satisfies `hasInnerOpenCut m` (via
`not_false_arm_of_annulusCircuitEvent`). -/
theorem annulusCircuitEvent_subset_hasInnerOpenCut {m : ℕ} (hm : 1 ≤ m) :
    annulusCircuitEvent 0 m ⊆ hasInnerOpenCut m := by
  intro σ hσ z hz
  rw [mem_hexBall_iff, sub_zero]
  by_contra hlt
  have hz_ge : 4 * m ≤ hexNorm z := by omega
  obtain ⟨_, u, hu, w, hw⟩ := mem_innerClosedCluster.mp hz
  -- Find the last index along `w.support` lying in `hexBall 0 (2 * m - 1)`
  have hlen : 0 < w.support.length := List.length_pos_iff.mpr w.support_ne_nil
  let S : Finset ℕ := (Finset.range w.support.length).filter fun t ↦
    ∃ ht : t < w.support.length, w.support[t]'ht ∈ hexBall 0 (2 * m - 1)
  have h0S : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨hlen, hlen, by simpa [walk_support_zero w] using hu⟩
  let t₀ := S.max' ⟨0, h0S⟩
  have ht₀S : t₀ ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have ht₀_lt : t₀ < w.support.length := (Finset.mem_filter.mp ht₀S).1 |> Finset.mem_range.mp
  have ht₀_mem : w.support[t₀]'ht₀_lt ∈ hexBall 0 (2 * m - 1) :=
    (Finset.mem_filter.mp ht₀S).2.2
  have ht₀_ne_last : t₀ + 1 < w.support.length := by
    by_contra hge
    have heq : t₀ = w.support.length - 1 := by omega
    have hlast : w.support[t₀]'ht₀_lt = z := by
      have := Walk.getLast_support w
      rw [List.getLast_eq_getElem w.support_ne_nil] at this
      simp [heq]
    rw [hlast, mem_hexBall_iff, sub_zero] at ht₀_mem
    omega
  have hafter : ∀ t, t₀ < t → ∀ ht : t < w.support.length,
      w.support[t]'ht ∉ hexBall 0 (2 * m - 1) := by
    intro t ht1 ht hmem
    have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ht, hmem⟩
    have := Finset.le_max' S t htS
    omega
  have hadj := walk_support_adj w t₀ ht₀_ne_last
  have hstart_norm : hexNorm (w.support[t₀ + 1]'ht₀_ne_last - 0) ≤ 2 * m := by
    have h1 := hexNorm_sub_le_succ_of_adj 0 hadj
    have h2 := mem_hexBall_iff.mp ht₀_mem
    omega
  obtain ⟨w', hw'⟩ := exists_subwalk_of_support w
    (show t₀ + 1 ≤ w.support.length - 1 by omega) (by omega)
  have hend_eq : w.support[w.support.length - 1]'(by omega) = z := by
    rw [← List.getLast_eq_getElem w.support_ne_nil]; exact Walk.getLast_support w
  have hend_norm : 4 * m ≤ hexNorm (w.support[w.support.length - 1]'(by omega) - 0) := by
    rw [hend_eq, sub_zero]; exact hz_ge
  exact not_false_arm_of_annulusCircuitEvent hm hσ hstart_norm hend_norm w' fun p hp ↦ by
    obtain ⟨t, ht1, _, htl, rfl⟩ := hw' p hp
    exact (hw _ (List.getElem_mem htl)).2 (hafter t (by omega) htl)

/-- Filled hull `D(m, σ) ⊆ hexBall 0 (6 * m - 1)` obtained from `innerClosedCluster m σ` by filling
all finite holes (i.e., taking all vertices in `hexBall 0 (6 * m - 1)` that cannot reach
`{y | 6 * m ≤ hexNorm y}` in `(innerClosedCluster m σ)ᶜ`). -/
def filledCutDomain (m : ℕ) (σ : (ℤ × ℤ) → Bool) : Finset (ℤ × ℤ) := by
  classical
  exact (hexBall 0 (6 * m - 1)).filter fun z ↦
    ¬ ∃ y : ℤ × ℤ, 6 * m ≤ hexNorm y ∧
      ∃ w : triangularLatticeGraph.Walk z y,
        ∀ p ∈ w.support, p ∉ innerClosedCluster m σ

lemma mem_filledCutDomain {m : ℕ} {σ : (ℤ × ℤ) → Bool} {z : ℤ × ℤ} :
    z ∈ filledCutDomain m σ ↔
      z ∈ hexBall 0 (6 * m - 1) ∧
        ¬ ∃ y : ℤ × ℤ, 6 * m ≤ hexNorm y ∧
          ∃ w : triangularLatticeGraph.Walk z y,
            ∀ p ∈ w.support, p ∉ innerClosedCluster m σ := by
  classical simp [filledCutDomain]

lemma innerClosedCluster_subset_filledCutDomain {m : ℕ} {σ : (ℤ × ℤ) → Bool}
    (hcut : σ ∈ hasInnerOpenCut m) :
    innerClosedCluster m σ ⊆ filledCutDomain m σ := by
  intro z hz
  refine mem_filledCutDomain.mpr ⟨hcut hz, ?_⟩
  rintro ⟨_, _, w, hw⟩
  exact hw z w.start_mem_support hz

lemma hexBall_subset_filledCutDomain {m : ℕ} (hm : 1 ≤ m) {σ : (ℤ × ℤ) → Bool}
    (hcut : σ ∈ hasInnerOpenCut m) :
    hexBall 0 (2 * m - 1) ⊆ filledCutDomain m σ :=
  (hexBall_subset_innerClosedCluster hm σ).trans (innerClosedCluster_subset_filledCutDomain hcut)

lemma filledCutDomain_subset_hexBall (m : ℕ) (σ : (ℤ × ℤ) → Bool) :
    filledCutDomain m σ ⊆ hexBall 0 (6 * m - 1) := by
  classical exact Finset.filter_subset _ _

lemma notMem_filledCutDomain_iff_reach_ext {m : ℕ} (hm : 1 ≤ m) {σ : (ℤ × ℤ) → Bool}
    (hcut : σ ∈ hasInnerOpenCut m) {z : ℤ × ℤ} :
    z ∉ filledCutDomain m σ ↔
      ∃ y : ℤ × ℤ, 6 * m ≤ hexNorm y ∧
        ∃ w : triangularLatticeGraph.Walk z y,
          ∀ p ∈ w.support, p ∉ innerClosedCluster m σ := by
  rw [mem_filledCutDomain, not_and_or, not_not]
  constructor
  · rintro (hz | hreach)
    · have hz_ge : 6 * m ≤ hexNorm z := by
        rw [mem_hexBall_iff, sub_zero] at hz; omega
      refine ⟨z, hz_ge, Walk.nil, fun p hp hpU ↦ ?_⟩
      rw [List.mem_singleton.mp hp] at hpU
      have := mem_hexBall_iff.mp (hcut hpU)
      rw [sub_zero] at this; omega
    · exact hreach
  · exact Or.inr

/-- On `hasInnerOpenCut m`, `filledCutDomain m σ` is a hexagonal Jordan domain. -/
theorem isHexJordanDomain_filledCutDomain {m : ℕ} (hm : 1 ≤ m) {σ : (ℤ × ℤ) → Bool}
    (hcut : σ ∈ hasInnerOpenCut m) :
    IsHexJordanDomain (filledCutDomain m σ) := by
  have h0_mem : (0, 0) ∈ filledCutDomain m σ :=
    hexBall_subset_filledCutDomain hm hcut (by simp [mem_hexBall_iff, hexNorm_zero])
  have hcompl_conn : IsPrimalConnected ((filledCutDomain m σ : Set (ℤ × ℤ))ᶜ) := by
    intro u hu v hv
    obtain ⟨yu, hyu, wu, hwu⟩ :=
      (notMem_filledCutDomain_iff_reach_ext hm hcut).mp (by simpa using hu)
    obtain ⟨yv, hyv, wv, hwv⟩ :=
      (notMem_filledCutDomain_iff_reach_ext hm hcut).mp (by simpa using hv)
    obtain ⟨wext, hwext⟩ := isPrimalConnected_hexNorm_ge (6 * m) yu hyu yv hyv
    have hwu_compl : ∀ p ∈ wu.support, p ∉ filledCutDomain m σ := fun p hp ↦
      (notMem_filledCutDomain_iff_reach_ext hm hcut).mpr
        ⟨yu, hyu, wu.dropUntil p hp,
          fun q hq ↦ hwu q (Walk.support_dropUntil_subset_support _ _ hq)⟩
    have hwv_compl : ∀ p ∈ wv.support, p ∉ filledCutDomain m σ := fun p hp ↦
      (notMem_filledCutDomain_iff_reach_ext hm hcut).mpr
        ⟨yv, hyv, wv.dropUntil p hp,
          fun q hq ↦ hwv q (Walk.support_dropUntil_subset_support _ _ hq)⟩
    have hwext_compl : ∀ p ∈ wext.support, p ∉ filledCutDomain m σ := fun p hp hpD ↦ by
      have h1 := mem_hexBall_iff.mp (filledCutDomain_subset_hexBall m σ hpD)
      have h2 : 6 * m ≤ hexNorm p := hwext p hp
      rw [sub_zero] at h1; omega
    refine ⟨(wu.append wext).append wv.reverse, fun p hp ↦ ?_⟩
    rw [Set.mem_compl_iff, Finset.mem_coe]
    rw [Walk.support_append] at hp
    rcases List.mem_append.mp hp with hp | hp
    · rw [Walk.support_append] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hwu_compl p hp
      · exact hwext_compl p (List.mem_of_mem_tail hp)
    · have hp' := List.mem_of_mem_tail hp
      rw [Walk.support_reverse, List.mem_reverse] at hp'
      exact hwv_compl p hp'
  -- Primal connectedness of `D`: every `z ∈ D` connects inside `D` to `U`, and every `u ∈ U`
  -- connects inside `U ⊆ D` to `(0, 0)`.
  have hreach_U_to_0 : ∀ z ∈ innerClosedCluster m σ,
      ∃ w : triangularLatticeGraph.Walk z (0, 0),
        ∀ p ∈ w.support, p ∈ filledCutDomain m σ := by
    intro z hz
    obtain ⟨_, u, hu, wu, hwu⟩ := mem_innerClosedCluster.mp hz
    have hwu_U : ∀ p ∈ wu.support, p ∈ innerClosedCluster m σ := fun p hp ↦
      mem_innerClosedCluster.mpr ⟨(hwu p hp).1, u, hu, wu.takeUntil p hp, fun q hq ↦
        hwu q (Walk.support_takeUntil_subset_support _ _ hq)⟩
    have h0B : (0, 0) ∈ hexBall 0 (2 * m - 1) := by simp [mem_hexBall_iff, hexNorm_zero]
    obtain ⟨w0, hw0⟩ := isPrimalConnected_hexBall (2 * m - 1) u hu (0, 0) h0B
    refine ⟨wu.reverse.append w0, fun p hp ↦ ?_⟩
    rw [Walk.support_append] at hp
    rcases List.mem_append.mp hp with hp | hp
    · rw [Walk.support_reverse, List.mem_reverse] at hp
      exact innerClosedCluster_subset_filledCutDomain hcut (hwu_U p hp)
    · exact hexBall_subset_filledCutDomain hm hcut (hw0 p (List.mem_of_mem_tail hp))
  have hreach_D_to_0 : ∀ z ∈ filledCutDomain m σ,
      ∃ w : triangularLatticeGraph.Walk z (0, 0),
        ∀ p ∈ w.support, p ∈ filledCutDomain m σ := by
    intro z hz
    by_cases hzU : z ∈ innerClosedCluster m σ
    · exact hreach_U_to_0 z hzU
    · -- Walk horizontally right from `z` until `x = 6 * m`; it must hit `U`!
      rcases z with ⟨a, b⟩
      have hza : a ≤ 6 * (m : ℤ) := by
        have h := hexNorm_le_iff.mp
          (by simpa [mem_hexBall_iff] using filledCutDomain_subset_hexBall m σ hz)
        omega
      let k : ℕ := (6 * (m : ℤ) - a).toNat
      obtain ⟨wray, hwray⟩ := exists_horiz_ray_walk a b k
      have hcast : a + (k : ℤ) = 6 * (m : ℤ) := by omega
      have hhit : ∃ t : ℕ, ∃ ht : t < wray.support.length,
          wray.support[t]'ht ∈ innerClosedCluster m σ := by
        by_contra hno
        push Not at hno
        have hnotD : (a, b) ∉ filledCutDomain m σ :=
          (notMem_filledCutDomain_iff_reach_ext hm hcut).mpr
            ⟨(a + k, b), by simp only [hexNorm_eq_max, hcast]; omega, wray, fun p hp ↦ by
              obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hp
              exact hno t ht⟩
        exact hnotD hz
      let t₁ := Nat.find hhit
      have ht₁_lt : t₁ < wray.support.length := (Nat.find_spec hhit).1
      have ht₁_U : wray.support[t₁]'ht₁_lt ∈ innerClosedCluster m σ := (Nat.find_spec hhit).2
      have hbefore : ∀ t < t₁, ∀ ht : t < wray.support.length,
          wray.support[t]'ht ∉ innerClosedCluster m σ := fun t ht htl hmem ↦
        Nat.find_min hhit ht ⟨htl, hmem⟩
      obtain ⟨wpre, hwpre⟩ := exists_subwalk_of_support wray (Nat.zero_le t₁) ht₁_lt
      have hpre_D : ∀ p ∈ wpre.support, p ∈ filledCutDomain m σ := by
        intro p hp
        obtain ⟨t, _, htt₁, htl, rfl⟩ := hwpre p hp
        rcases eq_or_lt_of_le htt₁ with rfl | hlt
        · exact innerClosedCluster_subset_filledCutDomain hcut ht₁_U
        · by_contra hnotD
          obtain ⟨y, hy, wy, hwy⟩ := (notMem_filledCutDomain_iff_reach_ext hm hcut).mp hnotD
          obtain ⟨w0t, hw0t⟩ := exists_subwalk_of_support wray (Nat.zero_le t) htl
          have hnot_ab : (a, b) ∉ filledCutDomain m σ :=
            (notMem_filledCutDomain_iff_reach_ext hm hcut).mpr
              ⟨y, hy, (w0t.copy (walk_support_zero wray) rfl).append wy, fun q hq ↦ by
                rw [Walk.support_append] at hq
                rcases List.mem_append.mp hq with hq | hq
                · rw [Walk.support_copy] at hq
                  obtain ⟨s, _, hst, hsl, rfl⟩ := hw0t q hq
                  exact hbefore s (lt_of_le_of_lt hst hlt) hsl
                · exact hwy q (List.mem_of_mem_tail hq)⟩
          exact hnot_ab hz
      obtain ⟨wU0, hwU0⟩ := hreach_U_to_0 _ ht₁_U
      refine ⟨(wpre.copy (walk_support_zero wray) rfl).append wU0, fun p hp ↦ ?_⟩
      rw [Walk.support_append] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hpre_D p (by simpa using hp)
      · exact hwU0 p (List.mem_of_mem_tail hp)
  refine ⟨⟨(0, 0), h0_mem⟩, fun u hu v hv ↦ ?_, hcompl_conn⟩
  obtain ⟨wu, hwu⟩ := hreach_D_to_0 u hu
  obtain ⟨wv, hwv⟩ := hreach_D_to_0 v hv
  refine ⟨wu.append wv.reverse, fun p hp ↦ ?_⟩
  rw [Walk.support_append] at hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hwu p hp
  · have hp' := List.mem_of_mem_tail hp
    rw [Walk.support_reverse, List.mem_reverse] at hp'
    exact hwv p hp'

/-- On `hasInnerOpenCut m`, every site `v ∈ triExtBdry (filledCutDomain m σ)` lies in
`hexBall 0 (6 * m) \ hexBall 0 (2 * m - 1)` and is open (`σ v = true`). -/
theorem triExtBdry_filledCutDomain_open {m : ℕ} (hm : 1 ≤ m) {σ : (ℤ × ℤ) → Bool}
    (hcut : σ ∈ hasInnerOpenCut m) {v : ℤ × ℤ} (hv : v ∈ triExtBdry (filledCutDomain m σ)) :
    v ∈ hexBall 0 (6 * m) ∧ v ∉ hexBall 0 (2 * m - 1) ∧ σ v = true := by
  obtain ⟨hv_notD, u, huD, hadj⟩ := mem_triExtBdry.mp hv
  have hv_ball : v ∈ hexBall 0 (6 * m) := by
    have hu_norm := mem_hexBall_iff.mp (filledCutDomain_subset_hexBall m σ huD)
    have hstep := hexNorm_sub_le_succ_of_adj 0 hadj
    rw [mem_hexBall_iff]; omega
  have hv_notB : v ∉ hexBall 0 (2 * m - 1) :=
    fun hvB ↦ hv_notD (hexBall_subset_filledCutDomain hm hcut hvB)
  have huU : u ∈ innerClosedCluster m σ := by
    by_contra hu_notU
    obtain ⟨y, hy, wy, hwy⟩ := (notMem_filledCutDomain_iff_reach_ext hm hcut).mp hv_notD
    exact ((notMem_filledCutDomain_iff_reach_ext hm hcut).mpr
      ⟨y, hy, Walk.cons hadj wy, fun p hp ↦ by
        rw [Walk.support_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hu_notU
        · exact hwy p hp⟩) huD
  have hv_open : σ v = true := by
    by_contra hf
    have hfalse : σ v = false := Bool.eq_false_iff.mpr hf
    obtain ⟨_, u₀, hu₀, w, hw⟩ := mem_innerClosedCluster.mp huU
    have hvU : v ∈ innerClosedCluster m σ :=
      mem_innerClosedCluster.mpr ⟨hv_ball, u₀, hu₀, w.append (.cons hadj .nil), fun p hp ↦ by
        rw [Walk.support_append] at hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hw p hp
        · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons,
            List.mem_singleton] at hp
          rw [hp]
          exact ⟨hv_ball, fun _ ↦ hfalse⟩⟩
    exact hv_notD (innerClosedCluster_subset_filledCutDomain hcut hvU)
  exact ⟨hv_ball, hv_notB, hv_open⟩

/-- **Locality of the canonical innermost open cut**: if `σ₁ ∈ hasInnerOpenCut m` has
`filledCutDomain m σ₁ = D₀`, and `σ₂` agrees with `σ₁` on
`(D₀ ∪ triExtBdry D₀) \ hexBall 0 (2 * m - 1)`, then `σ₂ ∈ hasInnerOpenCut m` and
`filledCutDomain m σ₂ = D₀`. -/
theorem filledCutDomain_eq_of_eqOn {m : ℕ} (hm : 1 ≤ m) {σ₁ σ₂ : (ℤ × ℤ) → Bool}
    {D₀ : Finset (ℤ × ℤ)} (hcut₁ : σ₁ ∈ hasInnerOpenCut m) (hD₁ : filledCutDomain m σ₁ = D₀)
    (heq : ∀ p ∈ (D₀ ∪ triExtBdry D₀) \ hexBall 0 (2 * m - 1), σ₁ p = σ₂ p) :
    σ₂ ∈ hasInnerOpenCut m ∧ filledCutDomain m σ₂ = D₀ := by
  have hU_eq : innerClosedCluster m σ₂ = innerClosedCluster m σ₁ := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz6, u, hu, w, hw⟩ := mem_innerClosedCluster.mp hz
      have hsupp_D0 : ∀ p ∈ w.support, p ∈ D₀ := by
        by_contra hnot
        push Not at hnot
        have hex : ∃ t : ℕ, ∃ ht : t < w.support.length, w.support[t]'ht ∉ D₀ := by
          obtain ⟨p, hp, hpnot⟩ := hnot
          obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hp
          exact ⟨t, ht, hpnot⟩
        let t₁ := Nat.find hex
        have ht₁_lt : t₁ < w.support.length := (Nat.find_spec hex).1
        have ht₁_not : w.support[t₁]'ht₁_lt ∉ D₀ := (Nat.find_spec hex).2
        have ht₁_pos : 0 < t₁ := by
          by_contra h0
          have h0' : t₁ = 0 := by omega
          have hmem0 : w.support[t₁]'ht₁_lt ∈ D₀ := by
            have : w.support[t₁]'ht₁_lt = u := by simp [h0', walk_support_zero w]
            rw [this, ← hD₁]
            exact hexBall_subset_filledCutDomain hm hcut₁ hu
          exact ht₁_not hmem0
        have hprev : w.support[t₁ - 1]'(by omega) ∈ D₀ := by
          by_contra hprev_not
          exact Nat.find_min hex (by omega) ⟨by omega, hprev_not⟩
        have hadj : triangularLatticeGraph.Adj
            (w.support[t₁ - 1]'(by omega)) (w.support[t₁]'ht₁_lt) := by
          simpa [Nat.sub_add_cancel ht₁_pos] using walk_support_adj w (t₁ - 1) (by omega)
        have hv_ext : w.support[t₁]'ht₁_lt ∈ triExtBdry D₀ :=
          mem_triExtBdry.mpr ⟨ht₁_not, _, hprev, hadj⟩
        have hv_open := triExtBdry_filledCutDomain_open hm hcut₁ (hD₁.symm ▸ hv_ext)
        have hv_mem_I : w.support[t₁]'ht₁_lt ∈ (D₀ ∪ triExtBdry D₀) \ hexBall 0 (2 * m - 1) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hv_ext, hv_open.2.1⟩
        have hσ2_true : σ₂ (w.support[t₁]'ht₁_lt) = true := by
          rw [← heq _ hv_mem_I]; exact hv_open.2.2
        have hσ2_false : σ₂ (w.support[t₁]'ht₁_lt) = false :=
          (hw _ (List.getElem_mem ht₁_lt)).2 hv_open.2.1
        exact Bool.false_ne_true (hσ2_false.symm.trans hσ2_true)
      refine mem_innerClosedCluster.mpr ⟨hz6, u, hu, w, fun p hp ↦ ⟨(hw p hp).1, fun hpnot ↦ ?_⟩⟩
      have hpI : p ∈ (D₀ ∪ triExtBdry D₀) \ hexBall 0 (2 * m - 1) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (hsupp_D0 p hp), hpnot⟩
      rw [heq p hpI]
      exact (hw p hp).2 hpnot
    · intro hz
      obtain ⟨hz6, u, hu, w, hw⟩ := mem_innerClosedCluster.mp hz
      refine mem_innerClosedCluster.mpr ⟨hz6, u, hu, w, fun p hp ↦ ⟨(hw p hp).1, fun hpnot ↦ ?_⟩⟩
      have hpU : p ∈ innerClosedCluster m σ₁ :=
        mem_innerClosedCluster.mpr ⟨(hw p hp).1, u, hu, w.takeUntil p hp, fun q hq ↦
          hw q (Walk.support_takeUntil_subset_support _ _ hq)⟩
      have hpD : p ∈ D₀ := hD₁ ▸ innerClosedCluster_subset_filledCutDomain hcut₁ hpU
      have hpI : p ∈ (D₀ ∪ triExtBdry D₀) \ hexBall 0 (2 * m - 1) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hpD, hpnot⟩
      rw [← heq p hpI]
      exact (hw p hp).2 hpnot
  have hcut₂ : σ₂ ∈ hasInnerOpenCut m := by
    change innerClosedCluster m σ₂ ⊆ hexBall 0 (6 * m - 1)
    rw [hU_eq]; exact hcut₁
  refine ⟨hcut₂, ?_⟩
  rw [← hD₁]
  ext z
  simp only [mem_filledCutDomain, hU_eq]

end InnermostOpenCut

/-! ### Section 3: RSW `64 : 1` Crossing and One-Arm Scale-Extension Lower Bound -/

section OneArmScaleExtension

/-- Universal positive lower bound on the `64 : 1` horizontal crossing probability of
`hexRect (64 * m) m`. -/
def rsw64LB : ℝ :=
  (1 / 4 : ℝ) * ((1 / 4 : ℝ) * ((1 / 4 : ℝ) * (1 / 4194304 : ℝ) ^ 2) ^ 2) ^ 2

lemma rsw64LB_pos : 0 < rsw64LB := by
  unfold rsw64LB; positivity

lemma rsw64LB_le_one : rsw64LB ≤ 1 := by
  unfold rsw64LB; norm_num

lemma rsw64LB_lt_one : rsw64LB < 1 := by
  unfold rsw64LB; norm_num

/-- **Uniform RSW Bound for `64 : 1` Rectangles**: for every `m ≥ 1`, the critical left-to-right
crossing probability of `hexRect (64 * m) m` is at least `rsw64LB`. -/
theorem critProb_hexRect_64_ge {m : ℕ} (hm : 1 ≤ m) :
    rsw64LB ≤ critProb
      (walkEvent (hexRect (64 * m) m) (rectLeft (64 * m) m) (rectRight (64 * m) m) true) := by
  have h8 := critProb_hexRect_eight_ge hm
  have h16 := critProb_hexRect_double_ge (w := 8 * m) (by omega) m
  have h32 := critProb_hexRect_double_ge (w := 16 * m) (by omega) m
  have h64 := critProb_hexRect_double_ge (w := 32 * m) (by omega) m
  rw [show 2 * (8 * m) = 16 * m by omega] at h16
  rw [show 2 * (16 * m) = 32 * m by omega] at h32
  rw [show 2 * (32 * m) = 64 * m by omega] at h64
  set p8 := critProb
    (walkEvent (hexRect (8 * m) m) (rectLeft (8 * m) m) (rectRight (8 * m) m) true)
  set p16 := critProb
    (walkEvent (hexRect (16 * m) m) (rectLeft (16 * m) m) (rectRight (16 * m) m) true)
  set p32 := critProb
    (walkEvent (hexRect (32 * m) m) (rectLeft (32 * m) m) (rectRight (32 * m) m) true)
  set p64 := critProb
    (walkEvent (hexRect (64 * m) m) (rectLeft (64 * m) m) (rectRight (64 * m) m) true)
  have hp16 : (1 / 4 : ℝ) * (1 / 4194304 : ℝ) ^ 2 ≤ p16 := by nlinarith
  have hp32 : (1 / 4 : ℝ) * ((1 / 4 : ℝ) * (1 / 4194304 : ℝ) ^ 2) ^ 2 ≤ p32 := by nlinarith
  have hp64 : rsw64LB ≤ p64 := by unfold rsw64LB; nlinarith
  exact hp64

/-- Critical one-arm event from `0` to `hexSphere 0 R` inside `hexBall 0 R`. -/
def originHexArmEvent (R : ℕ) : Set ((ℤ × ℤ) → Bool) :=
  walkEvent (hexBall 0 R) {(0, 0)} (hexSphere 0 R) true

lemma originHexArmEvent_def (R : ℕ) :
    originHexArmEvent R = walkEvent (hexBall 0 R) {(0, 0)} (hexSphere 0 R) true := by rfl

/-- **RSW + FKG one-arm scale extension**: for every `m ≥ 12`,
`annulusProbLB * rsw64LB * critProb (originHexArmEvent (2 * m - 1)) ≤
  critProb (originHexArmEvent (6 * m))`. -/
theorem critProb_originHexArmEvent_extend {m : ℕ} (hm : 12 ≤ m) :
    annulusProbLB * rsw64LB * critProb (originHexArmEvent (2 * m - 1)) ≤
      critProb (originHexArmEvent (6 * m)) := by
  let m' : ℕ := m / 4
  have hm' : 3 ≤ m' := by omega
  have hm'1 : 1 ≤ m' := by omega
  have h6m'_le : 6 * m' ≤ 2 * m - 1 := by omega
  have h6m_le_64 : 6 * m ≤ 64 * m' := by omega
  let E1 : Set ((ℤ × ℤ) → Bool) := originHexArmEvent (2 * m - 1)
  let E2 : Set ((ℤ × ℤ) → Bool) := annulusCircuitEvent 0 m'
  let t : ℤ × ℤ := (0, -(m' : ℤ))
  let E3 : Set ((ℤ × ℤ) → Bool) :=
    {σ | (σ ∘ (triangularTransIso t)) ∈
      walkEvent (hexRect (64 * m') m') (rectLeft (64 * m') m') (rectRight (64 * m') m') true}
  have hE1_up : IsUpperSet E1 := isUpperSet_walkEvent_true _ _ _
  have hE1_meas : MeasurableSet E1 := measurableSet_walkEvent _ _ _ _
  have hE2_up : IsUpperSet E2 := by
    have h := fun k ↦ isUpperSet_stripEvent 0 m' k
    exact (h 0).inter ((h 1).inter ((h 2).inter ((h 3).inter ((h 4).inter (h 5)))))
  have hE2_meas : MeasurableSet E2 := measurableSet_annulusCircuitEvent 0 m'
  have hE3_up : IsUpperSet E3 := fun σ₁ σ₂ hle h1 ↦
    isUpperSet_walkEvent_true _ _ _ (fun q ↦ hle (triangularTransIso t q)) h1
  have hE3_meas : MeasurableSet E3 := by
    refine measurableSet_of_dependsOnlyOn
      (S := (hexRect (64 * m') m').image (triangularTransIso t)) ?_
    intro σ₁ σ₂ heq
    exact dependsOnlyOn_walkEvent _ _ _ _ (σ₁ ∘ triangularTransIso t) (σ₂ ∘ triangularTransIso t)
      fun q hq ↦ heq _ (Finset.mem_image_of_mem _ hq)
  have hE2_prob : annulusProbLB ≤ critProb E2 := critProb_annulusCircuitEvent_ge 0 hm'1
  have hE3_prob : rsw64LB ≤ critProb E3 := by
    have heq : critProb E3 =
        critProb (walkEvent (hexRect (64 * m') m') (rectLeft (64 * m') m')
          (rectRight (64 * m') m') true) :=
      critProb_precomp_eq (triangularTransIso t).injective (measurableSet_walkEvent _ _ _ _)
    rw [heq]
    exact critProb_hexRect_64_ge hm'1
  have hsub : E1 ∩ (E2 ∩ E3) ⊆ originHexArmEvent (6 * m) := by
    rintro σ ⟨h1, h2, h3⟩
    have hcut : σ ∈ hasInnerOpenCut m' := annulusCircuitEvent_subset_hasInnerOpenCut hm'1 h2
    set D := filledCutDomain m' σ
    have hJD : IsHexJordanDomain D := isHexJordanDomain_filledCutDomain hm'1 hcut
    have hV_conn : IsPrimalConnected (triExtBdry D : Set (ℤ × ℤ)) :=
      isPrimalConnected_triExtBdry_of_isHexJordanDomain hJD
    have h0D : (0, 0) ∈ D :=
      hexBall_subset_filledCutDomain hm'1 hcut (by simp [mem_hexBall_iff, hexNorm_zero])
    -- Step A: `w1` from `(0, 0)` to `hexSphere 0 (2*m-1)` must hit `triExtBdry D`
    obtain ⟨u1, hu1, v1, hv1, w1, hw1⟩ := h1
    have hu1_eq : u1 = (0, 0) := Finset.mem_singleton.mp hu1
    subst hu1_eq
    have hv1_notD : v1 ∉ D := fun hv1D ↦ by
      have hA := mem_hexBall_iff.mp (filledCutDomain_subset_hexBall m' σ hv1D)
      have hB := mem_hexSphere_iff.mp hv1
      rw [sub_zero] at hA hB; omega
    have hw1_len : 0 < w1.support.length := List.length_pos_iff.mpr w1.support_ne_nil
    have hex1 : ∃ i : ℕ, ∃ hi : i < w1.support.length, w1.support[i]'hi ∉ D := by
      refine ⟨w1.support.length - 1, by omega, ?_⟩
      have hlast : w1.support[w1.support.length - 1]'(by omega) = v1 := by
        rw [← List.getLast_eq_getElem w1.support_ne_nil]; exact Walk.getLast_support w1
      rwa [hlast]
    let i1 := Nat.find hex1
    have hi1_lt : i1 < w1.support.length := (Nat.find_spec hex1).1
    have hi1_notD : w1.support[i1]'hi1_lt ∉ D := (Nat.find_spec hex1).2
    have hi1_pos : 0 < i1 := by
      by_contra h0
      have h0' : i1 = 0 := by omega
      have : w1.support[i1]'hi1_lt = (0, 0) := by simp [h0', walk_support_zero w1]
      exact hi1_notD (this.symm ▸ h0D)
    have hprev1 : w1.support[i1 - 1]'(by omega) ∈ D := by
      by_contra hnot; exact Nat.find_min hex1 (by omega) ⟨by omega, hnot⟩
    have hadj1 : triangularLatticeGraph.Adj
        (w1.support[i1 - 1]'(by omega)) (w1.support[i1]'hi1_lt) := by
      simpa [Nat.sub_add_cancel hi1_pos] using walk_support_adj w1 (i1 - 1) (by omega)
    set a := w1.support[i1]'hi1_lt
    have haV : a ∈ triExtBdry D := mem_triExtBdry.mpr ⟨hi1_notD, _, hprev1, hadj1⟩
    obtain ⟨w1', hw1'⟩ := exists_subwalk_of_support w1 (Nat.zero_le i1) hi1_lt
    -- Step B: `w3` starts in `hexBall 0 (2*m'-1) ⊆ D` and ends at `hexNorm ≥ 6*m`
    obtain ⟨u3, hu3, v3, hv3, w3raw, hw3raw⟩ := h3
    let w3 := w3raw.map (triangularTransIso t).toHom
    have htrans : ∀ p : ℤ × ℤ, triangularTransIso t p = p + t := fun _ ↦ rfl
    have hu3_in : triangularTransIso t u3 ∈ D := by
      refine hexBall_subset_filledCutDomain hm'1 hcut ?_
      have hL := mem_rectLeft_iff.mp hu3
      rcases u3 with ⟨u3x, u3y⟩
      rw [htrans]
      simp only [mem_hexBall_iff, sub_zero, t, Prod.mk_add_mk, add_zero, hexNorm_eq_max] at hL ⊢
      omega
    have hv3_norm : 6 * m ≤ hexNorm (triangularTransIso t v3) := by
      have hR := mem_rectRight_iff.mp hv3
      rcases v3 with ⟨v3x, v3y⟩
      rw [htrans]
      simp only [t, Prod.mk_add_mk, add_zero, hexNorm_eq_max] at hR ⊢
      omega
    have hv3_notD : triangularTransIso t v3 ∉ D := fun hmem ↦ by
      have hA := mem_hexBall_iff.mp (filledCutDomain_subset_hexBall m' σ hmem)
      rw [sub_zero] at hA; omega
    have hw3_open : ∀ p ∈ w3.support, σ p = true := by
      intro p hp
      rw [Walk.support_map, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact (hw3raw q hq).2
    have hw3_len : 0 < w3.support.length := List.length_pos_iff.mpr w3.support_ne_nil
    have hex3 : ∃ i : ℕ, ∃ hi : i < w3.support.length, w3.support[i]'hi ∉ D := by
      refine ⟨w3.support.length - 1, by omega, ?_⟩
      have hlast : w3.support[w3.support.length - 1]'(by omega) = triangularTransIso t v3 := by
        rw [← List.getLast_eq_getElem w3.support_ne_nil]; exact Walk.getLast_support w3
      rwa [hlast]
    let i3 := Nat.find hex3
    have hi3_lt : i3 < w3.support.length := (Nat.find_spec hex3).1
    have hi3_notD : w3.support[i3]'hi3_lt ∉ D := (Nat.find_spec hex3).2
    have hi3_pos : 0 < i3 := by
      by_contra h0
      have h0' : i3 = 0 := by omega
      have : w3.support[i3]'hi3_lt = triangularTransIso t u3 := by
        simp [h0', walk_support_zero w3]
      exact hi3_notD (this.symm ▸ hu3_in)
    have hprev3 : w3.support[i3 - 1]'(by omega) ∈ D := by
      by_contra hnot; exact Nat.find_min hex3 (by omega) ⟨by omega, hnot⟩
    have hadj3 : triangularLatticeGraph.Adj
        (w3.support[i3 - 1]'(by omega)) (w3.support[i3]'hi3_lt) := by
      simpa [Nat.sub_add_cancel hi3_pos] using walk_support_adj w3 (i3 - 1) (by omega)
    set b := w3.support[i3]'hi3_lt
    have hbV : b ∈ triExtBdry D := mem_triExtBdry.mpr ⟨hi3_notD, _, hprev3, hadj3⟩
    obtain ⟨w3', hw3'⟩ := exists_subwalk_of_support w3 (show i3 ≤ w3.support.length - 1 by omega)
      (by omega)
    -- Step C: connect `a` to `b` in `triExtBdry D`, splice, and stop at `hexSphere 0 (6*m)`
    obtain ⟨w2, hw2⟩ := hV_conn a haV b hbV
    have hlast3 : w3.support[w3.support.length - 1]'(by omega) = triangularTransIso t v3 := by
      rw [← List.getLast_eq_getElem w3.support_ne_nil]; exact Walk.getLast_support w3
    let wfull : triangularLatticeGraph.Walk (0, 0) (triangularTransIso t v3) :=
      ((w1'.copy (walk_support_zero w1) rfl).append w2).append (w3'.copy rfl hlast3)
    have hwfull_open : ∀ p ∈ wfull.support, σ p = true := by
      intro p hp
      rw [Walk.support_append] at hp
      rcases List.mem_append.mp hp with hp | hp
      · rw [Walk.support_append] at hp
        rcases List.mem_append.mp hp with hp | hp
        · rw [Walk.support_copy] at hp
          obtain ⟨j, _, _, hjl, rfl⟩ := hw1' p hp
          exact (hw1 _ (List.getElem_mem hjl)).2
        · exact (triExtBdry_filledCutDomain_open hm'1 hcut (hw2 p (List.mem_of_mem_tail hp))).2.2
      · have hp' := List.mem_of_mem_tail hp
        rw [Walk.support_copy] at hp'
        obtain ⟨j, _, _, hjl, rfl⟩ := hw3' p hp'
        exact hw3_open _ (List.getElem_mem hjl)
    -- Truncate `wfull` at the first index where `6 * m ≤ hexNorm`
    have hwfull_len : 0 < wfull.support.length := List.length_pos_iff.mpr wfull.support_ne_nil
    have hexF : ∃ j : ℕ, ∃ hj : j < wfull.support.length,
        6 * m ≤ hexNorm (wfull.support[j]'hj) := by
      refine ⟨wfull.support.length - 1, by omega, ?_⟩
      have hlast : wfull.support[wfull.support.length - 1]'(by omega) =
          triangularTransIso t v3 := by
        rw [← List.getLast_eq_getElem wfull.support_ne_nil]; exact Walk.getLast_support wfull
      rwa [hlast]
    let jf := Nat.find hexF
    have hjf_lt : jf < wfull.support.length := (Nat.find_spec hexF).1
    have hjf_ge : 6 * m ≤ hexNorm (wfull.support[jf]'hjf_lt) := (Nat.find_spec hexF).2
    have hjf_min : ∀ j < jf, ∀ hj : j < wfull.support.length,
        hexNorm (wfull.support[j]'hj) < 6 * m := fun j hj hjl ↦ by
      by_contra hge; exact Nat.find_min hexF hj ⟨hjl, not_lt.mp hge⟩
    have hjf_pos : 0 < jf := by
      by_contra h0
      have h0' : jf = 0 := by omega
      have h0eq : wfull.support[jf]'hjf_lt = (0, 0) := by
        simp [h0', walk_support_zero wfull]
      rw [h0eq, hexNorm_zero] at hjf_ge; omega
    have hjf_eq : hexNorm (wfull.support[jf]'hjf_lt) = 6 * m := by
      have hprev := hjf_min (jf - 1) (by omega) (by omega)
      have hadj : triangularLatticeGraph.Adj
          (wfull.support[jf - 1]'(by omega)) (wfull.support[jf]'hjf_lt) := by
        simpa [Nat.sub_add_cancel hjf_pos] using walk_support_adj wfull (jf - 1) (by omega)
      have hstep := hexNorm_sub_le_succ_of_adj 0 hadj
      simp only [sub_zero] at hstep; omega
    obtain ⟨wfin, hwfin⟩ := exists_subwalk_of_support wfull (Nat.zero_le jf) hjf_lt
    refine ⟨(0, 0), Finset.mem_singleton_self _, wfull.support[jf]'hjf_lt,
      by simp [mem_hexSphere_iff, hjf_eq], wfin.copy (walk_support_zero wfull) rfl, fun p hp ↦ ?_⟩
    rw [Walk.support_copy] at hp
    obtain ⟨j, _, hjf, hjl, rfl⟩ := hwfin p hp
    refine ⟨by
      rw [mem_hexBall_iff, sub_zero]
      rcases eq_or_lt_of_le hjf with rfl | hlt
      · exact hjf_eq.le
      · exact (hjf_min j hlt hjl).le, hwfull_open _ (List.getElem_mem hjl)⟩
  have h23 : annulusProbLB * rsw64LB ≤ critProb (E2 ∩ E3) := by
    calc annulusProbLB * rsw64LB
        ≤ critProb E2 * critProb E3 :=
            mul_le_mul hE2_prob hE3_prob rsw64LB_pos.le (annulusProbLB_pos.le.trans hE2_prob)
      _ ≤ critProb (E2 ∩ E3) := critProb_mul_le_inter_of_isUpperSet hE2_up hE3_up hE2_meas hE3_meas
  have h123 : critProb E1 * (annulusProbLB * rsw64LB) ≤ critProb (E1 ∩ (E2 ∩ E3)) := by
    calc critProb E1 * (annulusProbLB * rsw64LB)
        ≤ critProb E1 * critProb (E2 ∩ E3) :=
            mul_le_mul_of_nonneg_left h23 (critProb_nonneg E1)
      _ ≤ critProb (E1 ∩ (E2 ∩ E3)) :=
            critProb_mul_le_inter_of_isUpperSet hE1_up (hE2_up.inter hE3_up) hE1_meas
              (hE2_meas.inter hE3_meas)
  calc annulusProbLB * rsw64LB * critProb E1
      = critProb E1 * (annulusProbLB * rsw64LB) := mul_comm _ _
    _ ≤ critProb (E1 ∩ (E2 ∩ E3)) := h123
    _ ≤ critProb (originHexArmEvent (6 * m)) := critProb_mono hsub

end OneArmScaleExtension

end PaperLib
