module

public import PaperLib.Topology.BMetricSpace.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Tactic

/-!
# Ball-Generated Topology, Asymptotic Distortion, and Discontinuity Counterexample

Building on `PaperLib.Topology.BMetricSpace.Basic`, this module establishes the topological and
asymptotic properties of the ball-generated topology $\tau_d$ (`BMetric.inducedTopology`) on a
$b$-metric space:

1. **Iterated chain bound and ball neighborhood theorem**: weighted chain inequality
   `BMetric.IsBMetric.dist_le_sum_pow_succ_mul`, open $b$-ball neighborhood membership
   `BMetric.IsBMetric.bBall_mem_nhds_inducedTopology`, equivalence of topological and sequential
   convergence, sequential characterization of $\tau_d$-closed sets, and agreement with the metric
   topology when $s = 1$.
2. **Asymptotic distortion bounds**: two-variable ($s^2$) and one-variable ($s$) `liminf`/`limsup`
   bounds along convergent sequences.
3. **Discontinuous $b$-metric witness (`BMetric.discontBMetric`)**: explicit $b$-metric on `ℕ` with
   $s = 2$ admitting a non-open ball $B_d(1, 1)$ and a convergent sequence along which distance to
   `1` fails to converge to $d(0, 1)$.

## Main declarations

- `BMetric.IsBMetric.dist_le_sum_pow_succ_mul`,
  `BMetric.IsBMetric.bBall_mem_nhds_inducedTopology`,
  `BMetric.IsBMetric.tendsto_inducedTopology_iff_convergesTo`,
  `BMetric.IsBMetric.isClosed_inducedTopology_iff_seq`, `BMetric.inducedTopology_dist_eq`.
- `BMetric.IsBMetric.dist_div_sq_le_liminf_le_limsup_le_mul_sq`,
  `BMetric.IsBMetric.dist_div_le_liminf_le_limsup_le_mul`.
- `BMetric.discontBMetric`, `BMetric.isBMetric_two_discontBMetric`,
  `BMetric.not_isOpen_bBall_discontBMetric`, `BMetric.not_tendsto_discontBMetric_first`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace BMetric

/-! ### Iterated Chain Bound, Neighborhood Theorem, and Sequential Closedness -/

section InducedTopology

variable {X : Type*}

/-- Iterated $b$-triangle inequality along any finite chain $z_0, \dots, z_m$:
$d(z_0, z_m) \le \sum_{i=0}^{m-1} s^{i+1} d(z_i, z_{i+1})$. -/
theorem IsBMetric.dist_le_sum_pow_succ_mul {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) :
    ∀ (m : ℕ) (z : ℕ → X),
      d (z 0) (z m) ≤ ∑ i ∈ Finset.range m, s ^ (i + 1) * d (z i) (z (i + 1))
  | 0, z => by simp [hd.self (z 0)]
  | m + 1, z => by
      have ih := hd.dist_le_sum_pow_succ_mul m (fun k ↦ z (k + 1))
      calc
        d (z 0) (z (m + 1))
          ≤ s * (d (z 0) (z 1) + d (z 1) (z (m + 1))) := hd.triangle (z 0) (z (m + 1)) (z 1)
        _ ≤ s * (d (z 0) (z 1) +
              ∑ j ∈ Finset.range m, s ^ (j + 1) * d (z (j + 1)) (z (j + 2))) := by
            refine mul_le_mul_of_nonneg_left ?_ hd.s_nonneg
            linarith
        _ = s ^ 1 * d (z 0) (z 1) +
              ∑ j ∈ Finset.range m, s ^ (j + 2) * d (z (j + 1)) (z (j + 2)) := by
            rw [mul_add, pow_one, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
        _ = ∑ i ∈ Finset.range (m + 1), s ^ (i + 1) * d (z i) (z (i + 1)) := by
            rw [Finset.sum_range_succ']
            ring

/-- Although open $b$-balls need not be open sets, every open $b$-ball $B_d(l, r)$ of positive
radius $r > 0$ belongs to the neighborhood filter of $l$ in `BMetric.inducedTopology d`. -/
theorem IsBMetric.bBall_mem_nhds_inducedTopology {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    (l : X) {r : ℝ} (hr : 0 < r) :
    bBall d l r ∈ @nhds X (inducedTopology d) l := by
  let W : Set X :=
    {x | ∃ δ > 0, ∀ (m : ℕ) (z : ℕ → X),
      z 0 = x → (∑ i ∈ Finset.range m, s ^ (i + 1) * d (z i) (z (i + 1))) < δ → d l (z m) < r}
  refine (@mem_nhds_iff X (inducedTopology d) l (bBall d l r)).mpr ⟨W, ?_, ?_, ?_⟩
  · intro x ⟨δ, hδ, hx⟩
    exact hx 0 (fun _ ↦ x) rfl (by simpa using hδ)
  · rw [isOpen_inducedTopology_iff]
    intro x ⟨δ, hδ, hx⟩
    have hρ : 0 < δ / (2 * s) := div_pos hδ (mul_pos (by norm_num) hd.pos)
    refine ⟨δ / (2 * s), hρ, fun y hy ↦ ⟨δ / (2 * s), hρ, fun m w hw0 hsum ↦ ?_⟩⟩
    let z : ℕ → X := Nat.rec x fun k _ ↦ w k
    have hz_sum : (∑ i ∈ Finset.range (m + 1), s ^ (i + 1) * d (z i) (z (i + 1))) < δ := by
      rw [Finset.sum_range_succ']
      have hfirst : s ^ (0 + 1) * d (z 0) (z 1) < δ / 2 := by
        have hy' : d x y < δ / (2 * s) := hy
        have hmul := mul_lt_mul_of_pos_left hy' hd.pos
        have hsne : s ≠ 0 := hd.pos.ne'
        have heq : s * (δ / (2 * s)) = δ / 2 := by field_simp [hsne]
        simpa [z, hw0, heq] using hmul
      have htail :
          (∑ k ∈ Finset.range m, s ^ (k + 1 + 1) * d (z (k + 1)) (z (k + 2))) < δ / 2 := by
        have hrew :
            (∑ k ∈ Finset.range m, s ^ (k + 1 + 1) * d (z (k + 1)) (z (k + 2))) =
              s * ∑ k ∈ Finset.range m, s ^ (k + 1) * d (w k) (w (k + 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [z]
          ring
        rw [hrew]
        have hmul := mul_lt_mul_of_pos_left hsum hd.pos
        have hsne : s ≠ 0 := hd.pos.ne'
        have heq : s * (δ / (2 * s)) = δ / 2 := by field_simp [hsne]
        linarith
      exact (add_lt_add htail hfirst).trans_eq (add_halves δ)
    exact hx (m + 1) z rfl hz_sum
  · refine ⟨r, hr, fun m z hz0 hsum ↦ ?_⟩
    have hchain := hd.dist_le_sum_pow_succ_mul m z
    rw [hz0] at hchain
    exact lt_of_le_of_lt hchain hsum

/-- Sequential convergence in `BMetric.inducedTopology d` coincides with `BMetric.ConvergesTo d`
for every $b$-metric $d$. -/
theorem IsBMetric.tendsto_inducedTopology_iff_convergesTo {s : ℝ} {d : X → X → ℝ}
    (hd : IsBMetric s d) {x : ℕ → X} {l : X} :
    Tendsto x atTop (@nhds X (inducedTopology d) l) ↔ ConvergesTo d x l := by
  rw [hd.convergesTo_iff_eps]
  constructor
  · intro h ε hε
    have hmem : x ⁻¹' bBall d l ε ∈ atTop := h (hd.bBall_mem_nhds_inducedTopology l hε)
    rcases mem_atTop_sets.mp hmem with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt : d l (x n) < ε := hN n hn
    rwa [hd.symm (x n) l]
  · intro h U hU
    rcases (@mem_nhds_iff X (inducedTopology d) l U).mp hU with ⟨V, hVU, hVopen, hlV⟩
    rcases hVopen l hlV with ⟨r, hr, hball⟩
    rcases h r hr with ⟨N, hN⟩
    refine mem_atTop_sets.mpr ⟨N, fun n hn ↦ hVU (hball ?_)⟩
    rw [mem_bBall_iff, hd.symm l (x n)]
    exact hN n hn

/-- A subset $A \subseteq X$ is closed in `BMetric.inducedTopology d` if and only if it is
sequentially closed under `BMetric.ConvergesTo d`. -/
theorem IsBMetric.isClosed_inducedTopology_iff_seq {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {A : Set X} :
    @IsClosed X (inducedTopology d) A ↔
      ∀ (x : ℕ → X) (l : X), (∀ n, x n ∈ A) → ConvergesTo d x l → l ∈ A := by
  rw [← @isOpen_compl_iff X A (inducedTopology d), isOpen_inducedTopology_iff]
  constructor
  · intro hopen x l hx hl
    by_contra hlA
    rcases hopen l hlA with ⟨r, hr, hsub⟩
    rcases (hd.convergesTo_iff_eps.mp hl) r hr with ⟨N, hN⟩
    have hmem : x N ∈ bBall d l r := by
      rw [mem_bBall_iff, hd.symm l (x N)]
      exact hN N le_rfl
    exact hsub hmem (hx N)
  · intro hseq l hlA
    by_contra hno
    push Not at hno
    have hex : ∀ n : ℕ, ∃ y ∈ A, d l y < 1 / ((n : ℝ) + 1) := by
      intro n
      rcases Set.not_subset.mp (hno (1 / ((n : ℝ) + 1)) (by positivity)) with ⟨y, hyB, hycompl⟩
      rw [mem_compl_iff, not_not] at hycompl
      exact ⟨y, hycompl, hyB⟩
    choose x hxA hxd using hex
    have hconv : ConvergesTo d x l := by
      rw [hd.convergesTo_iff_eps]
      intro ε hε
      rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [hd.symm (x n) l]
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlt : 1 / ((n : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hn_pos]
        have hN_lt : 1 / ε < (n : ℝ) + 1 := by
          have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        have hmul := (div_lt_iff₀ hε).mp hN_lt
        linarith
      exact (hxd n).trans hlt
    exact hlA (hseq x l hxA hconv)

/-- On a metric space, `BMetric.inducedTopology dist` coincides identically with the underlying
metric topology. -/
theorem inducedTopology_dist_eq [MetricSpace X] :
    inducedTopology (dist : X → X → ℝ) = (inferInstance : TopologicalSpace X) := by
  ext U
  rw [isOpen_inducedTopology_iff, Metric.isOpen_iff]
  refine forall₂_congr fun x _ ↦ exists_congr fun r ↦ and_congr_right fun _ ↦ ?_
  have hball : bBall (dist : X → X → ℝ) x r = Metric.ball x r := by
    ext y
    simp [Metric.mem_ball, dist_comm]
  rw [hball]

end InducedTopology

/-! ### Asymptotic `liminf`/`limsup` Distortion Bounds -/

section DistortionBounds

variable {X : Type*}

/-- Along two convergent sequences $x_n \to x$ and $y_n \to y$ in a $b$-metric space, the sequence
$d(x_n, y_n)$ is eventually bounded above. -/
theorem IsBMetric.isBoundedUnder_le_dist {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {x y : ℕ → X} {lx ly : X} (hx : ConvergesTo d x lx) (hy : ConvergesTo d y ly) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ d (x n) (y n)) := by
  rcases (hd.convergesTo_iff_eps.mp hx) 1 zero_lt_one with ⟨N₁, hN₁⟩
  rcases (hd.convergesTo_iff_eps.mp hy) 1 zero_lt_one with ⟨N₂, hN₂⟩
  refine ⟨s * 1 + s ^ 2 * (d lx ly + 1), eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩⟩
  have h1 : d (x n) lx < 1 := hN₁ n ((le_max_left _ _).trans hn)
  have h2 : d (y n) ly < 1 := hN₂ n ((le_max_right _ _).trans hn)
  have ht1 : d (x n) (y n) ≤ s * (d (x n) lx + d lx (y n)) := hd.triangle (x n) (y n) lx
  have ht2 : d lx (y n) ≤ s * (d lx ly + d ly (y n)) := hd.triangle lx (y n) ly
  rw [hd.symm ly (y n)] at ht2
  change d (x n) (y n) ≤ s * 1 + s ^ 2 * (d lx ly + 1)
  have hs := hd.s_nonneg
  nlinarith

/-- Along any two sequences in a $b$-metric space, $d(x_n, y_n)$ is bounded below by $0$. -/
theorem IsBMetric.isBoundedUnder_ge_dist {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    (x y : ℕ → X) : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ d (x n) (y n)) :=
  ⟨0, eventually_atTop.mpr ⟨0, fun n _ ↦ hd.nonneg (x n) (y n)⟩⟩

/-- Two-variable asymptotic distortion inequality: if $x_n \to l_x$ and $y_n \to l_y$ in a
$b$-metric space with constant $s$, then
$\frac{1}{s^2} d(l_x, l_y) \le \liminf_{n \to \infty} d(x_n, y_n) \le
\limsup_{n \to \infty} d(x_n, y_n) \le s^2 d(l_x, l_y)$. -/
theorem IsBMetric.dist_div_sq_le_liminf_le_limsup_le_mul_sq {s : ℝ} {d : X → X → ℝ}
    (hd : IsBMetric s d) {x y : ℕ → X} {lx ly : X}
    (hx : ConvergesTo d x lx) (hy : ConvergesTo d y ly) :
    d lx ly / s ^ 2 ≤ liminf (fun n ↦ d (x n) (y n)) atTop ∧
      liminf (fun n ↦ d (x n) (y n)) atTop ≤ limsup (fun n ↦ d (x n) (y n)) atTop ∧
      limsup (fun n ↦ d (x n) (y n)) atTop ≤ s ^ 2 * d lx ly := by
  have hbdd_le := hd.isBoundedUnder_le_dist hx hy
  have hbdd_ge := hd.isBoundedUnder_ge_dist x y
  have hcobdd_le : IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ d (x n) (y n)) :=
    hbdd_ge.isCobounded_le
  have hcobdd_ge : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ d (x n) (y n)) :=
    hbdd_le.isCobounded_ge
  refine ⟨?_, liminf_le_limsup hbdd_le hbdd_ge, ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hd.pos
    have hδ : 0 < ε / 2 := half_pos hε
    rcases (hd.convergesTo_iff_eps.mp hx) (ε / 2 * s) (mul_pos hδ hd.pos) with ⟨N₁, hN₁⟩
    rcases (hd.convergesTo_iff_eps.mp hy) (ε / 2) hδ with ⟨N₂, hN₂⟩
    have hev : ∀ᶠ n in atTop, d lx ly / s ^ 2 - ε ≤ d (x n) (y n) := by
      refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have h1 : d (x n) lx < ε / 2 * s := hN₁ n ((le_max_left _ _).trans hn)
      have h2 : d (y n) ly < ε / 2 := hN₂ n ((le_max_right _ _).trans hn)
      have ht1 : d lx ly ≤ s * (d lx (x n) + d (x n) ly) := hd.triangle lx ly (x n)
      have ht2 : d (x n) ly ≤ s * (d (x n) (y n) + d (y n) ly) := hd.triangle (x n) ly (y n)
      rw [hd.symm lx (x n)] at ht1
      have hcomb : d lx ly ≤ s * d (x n) lx + s ^ 2 * d (x n) (y n) + s ^ 2 * d (y n) ly := by
        have hs := hd.s_nonneg
        nlinarith
      have hdiv : d lx ly / s ^ 2 ≤
          d (x n) lx / s + d (x n) (y n) + d (y n) ly := by
        rw [div_le_iff₀ hs2_pos]
        have hsne : s ≠ 0 := hd.pos.ne'
        have hrew : (d (x n) lx / s + d (x n) (y n) + d (y n) ly) * s ^ 2 =
            s * d (x n) lx + s ^ 2 * d (x n) (y n) + s ^ 2 * d (y n) ly := by
          field_simp [hsne]
        linarith
      have hsmall1 : d (x n) lx / s < ε / 2 := (div_lt_iff₀ hd.pos).mpr h1
      linarith
    have hle := le_liminf_of_le hcobdd_ge hev
    linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hδ1 : 0 < ε / (2 * s) := div_pos hε (mul_pos (by norm_num) hd.pos)
    have hδ2 : 0 < ε / (2 * s ^ 2) := div_pos hε (mul_pos (by norm_num) (sq_pos_of_pos hd.pos))
    rcases (hd.convergesTo_iff_eps.mp hx) _ hδ1 with ⟨N₁, hN₁⟩
    rcases (hd.convergesTo_iff_eps.mp hy) _ hδ2 with ⟨N₂, hN₂⟩
    have hev : ∀ᶠ n in atTop, d (x n) (y n) ≤ s ^ 2 * d lx ly + ε := by
      refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have h1 : d (x n) lx < ε / (2 * s) := hN₁ n ((le_max_left _ _).trans hn)
      have h2 : d (y n) ly < ε / (2 * s ^ 2) := hN₂ n ((le_max_right _ _).trans hn)
      have ht1 : d (x n) (y n) ≤ s * (d (x n) lx + d lx (y n)) := hd.triangle (x n) (y n) lx
      have ht2 : d lx (y n) ≤ s * (d lx ly + d ly (y n)) := hd.triangle lx (y n) ly
      rw [hd.symm ly (y n)] at ht2
      have hcomb : d (x n) (y n) ≤ s * d (x n) lx + s ^ 2 * d lx ly + s ^ 2 * d (y n) ly := by
        have hs := hd.s_nonneg
        nlinarith
      have hm1 : s * d (x n) lx < ε / 2 := by
        have hmul := mul_lt_mul_of_pos_left h1 hd.pos
        have hsne : s ≠ 0 := hd.pos.ne'
        have heq : s * (ε / (2 * s)) = ε / 2 := by field_simp [hsne]
        linarith
      have hm2 : s ^ 2 * d (y n) ly < ε / 2 := by
        have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hd.pos
        have hmul := mul_lt_mul_of_pos_left h2 hs2_pos
        have hsne : s ≠ 0 := hd.pos.ne'
        have heq : s ^ 2 * (ε / (2 * s ^ 2)) = ε / 2 := by field_simp [hsne]
        linarith
      linarith
    exact limsup_le_of_le hcobdd_le hev

/-- One-variable asymptotic distortion inequality: if $x_n \to l_x$ in a $b$-metric space with
constant $s$, then for every $y \in X$,
$\frac{1}{s} d(l_x, y) \le \liminf_{n \to \infty} d(x_n, y) \le
\limsup_{n \to \infty} d(x_n, y) \le s d(l_x, y)$. -/
theorem IsBMetric.dist_div_le_liminf_le_limsup_le_mul {s : ℝ} {d : X → X → ℝ}
    (hd : IsBMetric s d) {x : ℕ → X} {lx : X} (hx : ConvergesTo d x lx) (y : X) :
    d lx y / s ≤ liminf (fun n ↦ d (x n) y) atTop ∧
      liminf (fun n ↦ d (x n) y) atTop ≤ limsup (fun n ↦ d (x n) y) atTop ∧
      limsup (fun n ↦ d (x n) y) atTop ≤ s * d lx y := by
  have hbdd_le := hd.isBoundedUnder_le_dist hx (hd.convergesTo_const y)
  have hbdd_ge := hd.isBoundedUnder_ge_dist x (fun _ ↦ y)
  have hcobdd_le : IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ d (x n) y) := hbdd_ge.isCobounded_le
  have hcobdd_ge : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ d (x n) y) := hbdd_le.isCobounded_ge
  refine ⟨?_, liminf_le_limsup hbdd_le hbdd_ge, ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases (hd.convergesTo_iff_eps.mp hx) ε hε with ⟨N, hN⟩
    have hev : ∀ᶠ n in atTop, d lx y / s - ε ≤ d (x n) y := by
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have h1 : d (x n) lx < ε := hN n hn
      have ht : d lx y ≤ s * (d lx (x n) + d (x n) y) := hd.triangle lx y (x n)
      rw [hd.symm lx (x n)] at ht
      have hdiv : d lx y / s ≤ d (x n) lx + d (x n) y :=
        (div_le_iff₀ hd.pos).mpr (by linarith)
      linarith
    have hle := le_liminf_of_le hcobdd_ge hev
    linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases (hd.convergesTo_iff_eps.mp hx) (ε / s) (div_pos hε hd.pos) with ⟨N, hN⟩
    have hev : ∀ᶠ n in atTop, d (x n) y ≤ s * d lx y + ε := by
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have h1 : d (x n) lx < ε / s := hN n hn
      have ht : d (x n) y ≤ s * (d (x n) lx + d lx y) := hd.triangle (x n) y lx
      have hm : s * d (x n) lx < ε := by
        have hmul := mul_lt_mul_of_pos_left h1 hd.pos
        have hsne : s ≠ 0 := hd.pos.ne'
        have heq : s * (ε / s) = ε := by field_simp [hsne]
        linarith
      linarith
    exact limsup_le_of_le hcobdd_le hev

end DistortionBounds

/-! ### Explicit $b$-Metric with Non-Open Ball and Discontinuous Distance -/

/-- Explicit $b$-metric on $\mathbb{N}$ with constant $s = 2$ witnessing both that an open ball
$B_d(x, r)$ need not be open in `inducedTopology` and that $d$ need not be sequentially continuous:
$0$ is the limit of $n + 2$ ($d(0, n + 2) = \frac{1}{n + 2}$), while $d(1, 0) = \frac{2}{3} < 1$
and $d(1, n + 2) = 1$. -/
noncomputable def discontBMetric (x y : ℕ) : ℝ :=
  if x = y then 0
  else if min x y = 0 ∧ max x y = 1 then 2 / 3
  else if min x y = 0 then 1 / ((max x y : ℕ) : ℝ)
  else if min x y = 1 then 1
  else 1 / (x : ℝ) + 1 / (y : ℝ)

/-- Definitional unfolding of `BMetric.discontBMetric`. -/
lemma discontBMetric_def (x y : ℕ) :
    discontBMetric x y =
      if x = y then 0
      else if min x y = 0 ∧ max x y = 1 then 2 / 3
      else if min x y = 0 then 1 / ((max x y : ℕ) : ℝ)
      else if min x y = 1 then 1
      else 1 / (x : ℝ) + 1 / (y : ℝ) := rfl

/-- Symmetry of `BMetric.discontBMetric`. -/
lemma discontBMetric_symm (x y : ℕ) : discontBMetric x y = discontBMetric y x := by
  simp only [discontBMetric_def, eq_comm (a := x) (b := y), min_comm x y, max_comm x y,
    add_comm (1 / (x : ℝ)) (1 / (y : ℝ))]

private lemma discontBMetric_lt_case (x y : ℕ) (hxy : x < y) :
    discontBMetric x y =
      if x = 0 ∧ y = 1 then 2 / 3
      else if x = 0 then 1 / (y : ℝ)
      else if x = 1 then 1
      else 1 / (x : ℝ) + 1 / (y : ℝ) := by
  have hne : x ≠ y := hxy.ne
  simp [discontBMetric_def, hne, min_eq_left hxy.le, max_eq_right hxy.le]

private lemma discontBMetric_pos_of_lt {x y : ℕ} (hxy : x < y) : 0 < discontBMetric x y := by
  rw [discontBMetric_lt_case x y hxy]
  split_ifs with h01 h0 h1
  · positivity
  · have hy : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
    positivity
  · positivity
  · have hx_pos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hy_pos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
    positivity

private lemma discontBMetric_le_one_of_lt {x y : ℕ} (hxy : x < y) : discontBMetric x y ≤ 1 := by
  rw [discontBMetric_lt_case x y hxy]
  split_ifs with h01 h0 h1
  · norm_num
  · have hy2 : (2 : ℝ) ≤ y := by exact_mod_cast (by omega : 2 ≤ y)
    have hle : 1 / (y : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hy2
    linarith
  · norm_num
  · have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast (by omega : 2 ≤ x)
    have hy2 : (2 : ℝ) ≤ y := by exact_mod_cast (by omega : 2 ≤ y)
    have h1' : 1 / (x : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hx2
    have h2' : 1 / (y : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hy2
    linarith

private lemma discontBMetric_le_one (x y : ℕ) : discontBMetric x y ≤ 1 := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact discontBMetric_le_one_of_lt hxy
  · simp [discontBMetric_def]
  · rw [discontBMetric_symm]
    exact discontBMetric_le_one_of_lt hyx

private lemma discontBMetric_nonneg (x y : ℕ) : 0 ≤ discontBMetric x y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact (discontBMetric_pos_of_lt hxy).le
  · simp [discontBMetric_def]
  · rw [discontBMetric_symm]
    exact (discontBMetric_pos_of_lt hyx).le

private lemma discontBMetric_two_le {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hne : x ≠ y) :
    discontBMetric x y = 1 / (x : ℝ) + 1 / (y : ℝ) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [discontBMetric_lt_case x y hlt]
    simp [show x ≠ 0 by omega, show x ≠ 1 by omega]
  · rw [discontBMetric_symm, discontBMetric_lt_case y x hgt]
    simp [show y ≠ 0 by omega, show y ≠ 1 by omega, add_comm]

private lemma discontBMetric_triangle_lt {x y : ℕ} (hxy : x < y) (z : ℕ) :
    discontBMetric x y ≤ 2 * (discontBMetric x z + discontBMetric z y) := by
  by_cases hxz : z = x
  · subst hxz
    have h0 : discontBMetric z z = 0 := by simp [discontBMetric_def]
    linarith [discontBMetric_pos_of_lt hxy]
  by_cases hzy : z = y
  · subst hzy
    have h0 : discontBMetric z z = 0 := by simp [discontBMetric_def]
    linarith [discontBMetric_pos_of_lt hxy]
  by_cases hx0 : x = 0
  · subst hx0
    by_cases hy1 : y = 1
    · subst hy1
      have hd01 : discontBMetric 0 1 = 2 / 3 := by simp [discontBMetric_def]
      have hd1z : discontBMetric z 1 = 1 := by
        rw [discontBMetric_symm, discontBMetric_lt_case 1 z (by omega)]
        simp
      linarith [discontBMetric_nonneg 0 z]
    · by_cases hz1 : z = 1
      · subst hz1
        have hd1y : discontBMetric 1 y = 1 := by
          rw [discontBMetric_lt_case 1 y (by omega)]
          simp
        linarith [discontBMetric_le_one 0 y, discontBMetric_nonneg 0 1]
      · have hd0y : discontBMetric 0 y = 1 / (y : ℝ) := by
          rw [discontBMetric_lt_case 0 y (by omega)]
          simp [hy1]
        have hdzy := discontBMetric_two_le (by omega : 2 ≤ z) (by omega : 2 ≤ y) hzy
        have hz_nn : (0 : ℝ) ≤ 1 / (z : ℝ) := by positivity
        have hy_nn : (0 : ℝ) ≤ 1 / (y : ℝ) := by positivity
        linarith [discontBMetric_nonneg 0 z]
  · by_cases hx1 : x = 1
    · subst hx1
      have hd1y : discontBMetric 1 y = 1 := by
        rw [discontBMetric_lt_case 1 y (by omega)]
        simp
      by_cases hz0 : z = 0
      · subst hz0
        have hd10 : discontBMetric 1 0 = 2 / 3 := by
          rw [discontBMetric_symm]
          simp [discontBMetric_def]
        linarith [discontBMetric_nonneg 0 y]
      · have hd1z : discontBMetric 1 z = 1 := by
          rw [discontBMetric_lt_case 1 z (by omega)]
          simp
        linarith [discontBMetric_nonneg z y]
    · have hdxy := discontBMetric_two_le (by omega : 2 ≤ x) (by omega : 2 ≤ y) hxy.ne
      by_cases hz0 : z = 0
      · subst hz0
        have hdx0 : discontBMetric x 0 = 1 / (x : ℝ) := by
          rw [discontBMetric_symm, discontBMetric_lt_case 0 x (by omega)]
          simp [hx1]
        have hd0y : discontBMetric 0 y = 1 / (y : ℝ) := by
          rw [discontBMetric_lt_case 0 y (by omega)]
          simp [show y ≠ 1 by omega]
        have hx_nn : (0 : ℝ) ≤ 1 / (x : ℝ) := by positivity
        have hy_nn : (0 : ℝ) ≤ 1 / (y : ℝ) := by positivity
        linarith
      · by_cases hz1 : z = 1
        · subst hz1
          have hdx1 : discontBMetric x 1 = 1 := by
            rw [discontBMetric_symm, discontBMetric_lt_case 1 x (by omega)]
            simp
          have hd1y : discontBMetric 1 y = 1 := by
            rw [discontBMetric_lt_case 1 y (by omega)]
            simp
          linarith [discontBMetric_le_one x y]
        · have hdxz := discontBMetric_two_le (by omega : 2 ≤ x) (by omega : 2 ≤ z) (Ne.symm hxz)
          have hdzy := discontBMetric_two_le (by omega : 2 ≤ z) (by omega : 2 ≤ y) hzy
          have hx_nn : (0 : ℝ) ≤ 1 / (x : ℝ) := by positivity
          have hy_nn : (0 : ℝ) ≤ 1 / (y : ℝ) := by positivity
          have hz_nn : (0 : ℝ) ≤ 1 / (z : ℝ) := by positivity
          linarith

/-- `BMetric.discontBMetric` is a $b$-metric on $\mathbb{N}$ with constant $s = 2$. -/
theorem isBMetric_two_discontBMetric : IsBMetric 2 discontBMetric := by
  refine ⟨by norm_num, discontBMetric_nonneg, fun x y ↦ ?_, discontBMetric_symm, fun x y z ↦ ?_⟩
  · constructor
    · intro h0
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · linarith [discontBMetric_pos_of_lt hxy]
      · rfl
      · rw [discontBMetric_symm] at h0
        linarith [discontBMetric_pos_of_lt hyx]
    · rintro rfl
      simp [discontBMetric_def]
  · rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact discontBMetric_triangle_lt hxy z
    · have h0 : discontBMetric x x = 0 := by simp [discontBMetric_def]
      linarith [discontBMetric_nonneg x z, discontBMetric_nonneg z x]
    · rw [discontBMetric_symm x y, discontBMetric_symm x z, discontBMetric_symm z y,
        add_comm (discontBMetric z x)]
      exact discontBMetric_triangle_lt hyx z

/-- In the $b$-metric space $(\mathbb{N}, \mathrm{discontBMetric})$, the open ball $B_d(1, 1)$ is
not open in `inducedTopology discontBMetric`. -/
theorem not_isOpen_bBall_discontBMetric :
    ¬ @IsOpen ℕ (inducedTopology discontBMetric) (bBall discontBMetric 1 1) := by
  rw [isOpen_inducedTopology_iff]
  intro hopen
  have h0_mem : 0 ∈ bBall discontBMetric 1 1 := by
    rw [mem_bBall_iff, discontBMetric_symm]
    norm_num [discontBMetric_def]
  rcases hopen 0 h0_mem with ⟨r, hr, hsub⟩
  rcases exists_nat_gt (1 / r) with ⟨k, hk⟩
  let m : ℕ := max k 2
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_ball : m ∈ bBall discontBMetric 0 r := by
    rw [mem_bBall_iff, discontBMetric_lt_case 0 m (by omega)]
    simp only [true_and, ↓reduceIte, show m ≠ 1 by omega]
    rw [div_lt_iff₀ hm_pos]
    have hk_le : (k : ℝ) ≤ m := by exact_mod_cast le_max_left k 2
    have hmul := (div_lt_iff₀ hr).mp (lt_of_lt_of_le hk hk_le)
    linarith
  have hm_in : m ∈ bBall discontBMetric 1 1 := hsub hm_ball
  rw [mem_bBall_iff, discontBMetric_lt_case 1 m (by omega)] at hm_in
  norm_num at hm_in

/-- The sequence $x_n = n + 2$ converges to $0$ in $(\mathbb{N}, \mathrm{discontBMetric})$, yet
$d(x_n, 1) = 1$ does not converge to $d(0, 1) = \frac{2}{3}$, witnessing discontinuity of a
$b$-metric in its first variable. -/
theorem not_tendsto_discontBMetric_first :
    ConvergesTo discontBMetric (fun n ↦ n + 2) 0 ∧
      ¬ Tendsto (fun n ↦ discontBMetric (n + 2) 1) atTop (nhds (discontBMetric 0 1)) := by
  constructor
  · rw [isBMetric_two_discontBMetric.convergesTo_iff_eps]
    intro ε hε
    rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [discontBMetric_symm, discontBMetric_lt_case 0 (n + 2) (by omega)]
    simp only [true_and, ↓reduceIte, show n + 2 ≠ 1 by omega]
    have hpos : (0 : ℝ) < (n + 2 : ℕ) := by positivity
    rw [div_lt_iff₀ hpos]
    have hgt : 1 / ε < (n + 2 : ℕ) := by
      have hNn : (N : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast (by omega : N ≤ n + 2)
      linarith
    have hmul := (div_lt_iff₀ hε).mp hgt
    linarith
  · intro htend
    have hconst : (fun n : ℕ ↦ discontBMetric (n + 2) 1) = fun _ ↦ (1 : ℝ) := by
      ext n
      rw [discontBMetric_symm, discontBMetric_lt_case 1 (n + 2) (by omega)]
      simp
    rw [hconst] at htend
    have hd01 : discontBMetric 0 1 = 2 / 3 := by simp [discontBMetric_def]
    rw [hd01] at htend
    have heq : (1 : ℝ) = 2 / 3 := tendsto_nhds_unique tendsto_const_nhds htend
    norm_num at heq

end BMetric
