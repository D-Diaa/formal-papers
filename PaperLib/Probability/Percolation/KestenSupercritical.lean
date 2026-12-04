module

public import PaperLib.Probability.Percolation.Sharpness

import PaperLib.Probability.Percolation.PhaseDichotomy
import PaperLib.Probability.Percolation.PlanarCrossing
import PaperLib.Probability.Percolation.PlanarPeierls
import PaperLib.Probability.Percolation.SubcriticalDecay
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Kesten's Supercritical Percolation Theorem on $\mathbb{Z}^d$

This module combines the Duminil-Copin–Tassion sharpness inequalities
(`PaperLib.Probability.Percolation.Sharpness`) with the self-dual planar rectangle crossing
and critical one-arm lower bound (`PaperLib.Probability.Percolation.PlanarCrossing`) to prove
Kesten's supercritical percolation theorem on `SimpleGraph.intLatticeGraph d` for all $d \ge 2$:

1. **Critical surface lower bound on $\mathbb{Z}^2$**
   (`SimpleGraph.one_le_dctPhi_half_intLatticeGraph_two`): for every finite $S \subseteq
   \mathbb{Z}^2$ containing $0$, $\varphi_{1/2}(S) \ge 1$.
2. **Quantitative supercritical mean-field lower bound on $\mathbb{Z}^2$ and $\mathbb{Z}^d$**
   (`SimpleGraph.two_mul_sub_one_le_bondTheta_intLatticeGraph_two`,
   `SimpleGraph.two_mul_sub_one_le_bondTheta_intLatticeGraph`): for every $d \ge 2$, every
   $p \in [1/2, 1]$, and every $x \in \mathbb{Z}^d$,
   $2p - 1 \le \theta_{\mathbb{Z}^d}^{\mathrm{bond}}(p, x)$, hence
   $\theta_{\mathbb{Z}^d}^{\mathrm{bond}}(p, x) > 0$ for all $p \in (1/2, 1]$.
3. **Kesten critical upper bound and supercritical zero–one law**
   (`SimpleGraph.bondCritProb_intLatticeGraph_le_half`,
   `SimpleGraph.kesten_bondCritProb_bounds`,
   `SimpleGraph.bondMeasure_real_bondGlobalInfEvent_intLatticeGraph_eq_one_of_half_lt`):
   for every $d \ge 2$ and $x \in \mathbb{Z}^d$,
   $\frac{1}{2d - 1} \le p_c^{\mathrm{bond}}(\mathbb{Z}^d, x) \le \frac{1}{2}$ (in particular
   $\frac{1}{3} \le p_c^{\mathrm{bond}}(\mathbb{Z}^2, x) \le \frac{1}{2}$), and
   $\mathbb{P}_{\mathbb{Z}^d, p}^{\mathrm{bond}}(\mathcal{I}_{\mathbb{Z}^d}^{\mathrm{bond}}) = 1$
   for all $p \in (1/2, 1]$.

## Main declarations

- `SimpleGraph.one_le_dctPhi_half_intLatticeGraph_two`: $\varphi_{1/2}(S) \ge 1$ for every finite
  $S \subseteq \mathbb{Z}^2$ with $0 \in S$.
- `SimpleGraph.two_mul_sub_one_le_bondTheta_intLatticeGraph_two`,
  `SimpleGraph.two_mul_sub_one_le_bondTheta_intLatticeGraph_two_at`,
  `SimpleGraph.bondTheta_intLatticeGraph_two_pos_of_half_lt`,
  `SimpleGraph.bondCritProb_intLatticeGraph_two_le_half`: Kesten's supercritical lower bound
  $2p - 1 \le \theta_{\mathbb{Z}^2}^{\mathrm{bond}}(p, x)$ and $p_c^{\mathrm{bond}}(\mathbb{Z}^2,
  x) \le 1/2$.
- `SimpleGraph.two_mul_sub_one_le_bondTheta_intLatticeGraph`,
  `SimpleGraph.bondTheta_intLatticeGraph_pos_of_half_lt`,
  `SimpleGraph.bondCritProb_intLatticeGraph_le_half`,
  `SimpleGraph.kesten_bondCritProb_bounds`,
  `SimpleGraph.kesten_bondCritProb_two_bounds`,
  `SimpleGraph.bondMeasure_real_bondGlobalInfEvent_intLatticeGraph_eq_one_of_half_lt`,
  `SimpleGraph.bondMeasure_bondGlobalInfEvent_intLatticeGraph_eq_one_of_half_lt`:
  higher-dimensional lift to all $d \ge 2$ via `Combinatorics.Grid.planarSliceEmbedding`.
- `SimpleGraph.bondTheta_intLatticeGraph_eleven_twentieths_ge`,
  `SimpleGraph.bondTheta_intLatticeGraph_eleven_twentieths_pos`,
  `SimpleGraph.exists_kesten_supercritical_and_dim_one_witness`: concrete rational supercritical
  witness at $p = 11 / 20$ and dimension-$1$ sharpness witness.
-/

@[expose] public section

namespace SimpleGraph

open Combinatorics.Grid

/-! ### Critical surface lower bound and planar Kesten theorem -/

section PlanarKesten

/-- **Critical surface lower bound on $\mathbb{Z}^2$**: for every finite $S \subseteq \mathbb{Z}^2$
containing $0$, the Duminil-Copin–Tassion functional at $p = 1 / 2$ satisfies
$\varphi_{1/2}(S) \ge 1$. -/
theorem one_le_dctPhi_half_intLatticeGraph_two (S : Finset (Fin 2 → ℤ))
    (h0 : (0 : Fin 2 → ℤ) ∈ S) :
    (1 : ℝ) ≤ dctPhi 2 ⟨1 / 2, by norm_num⟩ S := by
  by_contra hlt
  push Not at hlt
  set half : unitInterval := ⟨1 / 2, by norm_num⟩
  set r : ℝ := dctPhi 2 half S
  set L : ℕ := S.sup' ⟨0, h0⟩ intL1Norm + 1
  have hS : ∀ x ∈ S, intL1Norm x < L := fun x hx ↦
    Nat.lt_succ_of_le (Finset.le_sup' intL1Norm hx)
  have hbound : ∀ k : ℕ, 1 ≤ k → (1 : ℝ) / 2 ≤ (L : ℝ) * ((k : ℝ) * r ^ k) := by
    intro k hk
    have hkL : 1 ≤ k * L := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hlow := half_le_mul_bondMeasure_real_intLatticeGraph_two_reachOutside hkL
    have hhigh := bondMeasure_real_intLatticeGraph_reachOutside_le_dctPhi_pow 2 half S h0 hS k
    have heq : {ω : (intLatticeGraph 2).edgeSet → Bool |
        ∃ z : Fin 2 → ℤ, k * L ≤ intL1Norm z ∧
          ((intLatticeGraph 2).bondOpenGraph ω).Reachable 0 z} =
        (intLatticeGraph 2).bondReachSetEvent 0 {z : Fin 2 → ℤ | k * L ≤ intL1Norm z} := by
      ext ω; simp [mem_bondReachSetEvent]
    rw [heq] at hlow
    have hmul : ((k * L : ℕ) : ℝ) *
        ((intLatticeGraph 2).bondMeasure half).real
          ((intLatticeGraph 2).bondReachSetEvent 0 {z : Fin 2 → ℤ | k * L ≤ intL1Norm z}) ≤
        ((k * L : ℕ) : ℝ) * r ^ k :=
      mul_le_mul_of_nonneg_left hhigh (Nat.cast_nonneg _)
    have hcast : ((k * L : ℕ) : ℝ) * r ^ k = (L : ℝ) * ((k : ℝ) * r ^ k) := by
      push_cast; ring
    linarith [hlow, hmul, hcast]
  have hr_nn : 0 ≤ r := dctPhi_nonneg 2 half S
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr_nn]
  have htend : Filter.Tendsto (fun k : ℕ ↦ (L : ℝ) * ((k : ℝ) * r ^ k)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.tendsto_atTop_zero).const_mul
        (L : ℝ)
  have hge : (1 : ℝ) / 2 ≤ 0 :=
    ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, hbound⟩)
  linarith

/-- **Kesten's supercritical lower bound at the origin of $\mathbb{Z}^2$**: for every
$p \in [1 / 2, 1]$, $2p - 1 \le \theta_{\mathbb{Z}^2}^{\mathrm{bond}}(p, 0)$. -/
theorem two_mul_sub_one_le_bondTheta_intLatticeGraph_two {p : unitInterval}
    (hp : (1 : ℝ) / 2 ≤ (p : ℝ)) :
    2 * (p : ℝ) - 1 ≤ (intLatticeGraph 2).bondTheta p 0 := by
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  have h := sub_div_one_sub_le_bondTheta_intLatticeGraph (d := 2) (by omega)
    (p₀ := half) (p := p) (by norm_num [half]) (show half ≤ p from hp)
    one_le_dctPhi_half_intLatticeGraph_two
  have hid : ((p : ℝ) - (half : ℝ)) / (1 - (half : ℝ)) = 2 * (p : ℝ) - 1 := by
    change ((p : ℝ) - 1 / 2) / (1 - 1 / 2) = 2 * (p : ℝ) - 1
    ring
  rwa [hid] at h

/-- **Kesten's supercritical lower bound on $\mathbb{Z}^2$**: for every $p \in [1 / 2, 1]$ and
every $x \in \mathbb{Z}^2$, $2p - 1 \le \theta_{\mathbb{Z}^2}^{\mathrm{bond}}(p, x)$. -/
theorem two_mul_sub_one_le_bondTheta_intLatticeGraph_two_at {p : unitInterval}
    (hp : (1 : ℝ) / 2 ≤ (p : ℝ)) (x : Fin 2 → ℤ) :
    2 * (p : ℝ) - 1 ≤ (intLatticeGraph 2).bondTheta p x := by
  rw [bondTheta_intLatticeGraph_eq p x]
  exact two_mul_sub_one_le_bondTheta_intLatticeGraph_two hp

/-- Positivity of the percolation density on $\mathbb{Z}^2$ for all $p \in (1 / 2, 1]$ and
$x \in \mathbb{Z}^2$. -/
theorem bondTheta_intLatticeGraph_two_pos_of_half_lt {p : unitInterval}
    (hp : (1 : ℝ) / 2 < (p : ℝ)) (x : Fin 2 → ℤ) :
    0 < (intLatticeGraph 2).bondTheta p x := by
  linarith [two_mul_sub_one_le_bondTheta_intLatticeGraph_two_at hp.le x]

/-- **Kesten's critical upper bound on $\mathbb{Z}^2$**: for every $x \in \mathbb{Z}^2$,
$p_c^{\mathrm{bond}}(\mathbb{Z}^2, x) \le 1 / 2$. -/
theorem bondCritProb_intLatticeGraph_two_le_half (x : Fin 2 → ℤ) :
    (intLatticeGraph 2).bondCritProb x ≤ 1 / 2 := by
  by_contra hlt
  push Not at hlt
  have hle1 : (intLatticeGraph 2).bondCritProb x ≤ 1 :=
    (bondCritProb_intLatticeGraph_two_lt_one x).le
  set m : ℝ := (1 / 2 + (intLatticeGraph 2).bondCritProb x) / 2 with hm
  let pm : unitInterval := ⟨m, ⟨by linarith [hm], by linarith [hm]⟩⟩
  have hpm_gt : (1 : ℝ) / 2 < (pm : ℝ) := by change (1 : ℝ) / 2 < m; linarith [hm]
  have hpm_lt : (pm : ℝ) < (intLatticeGraph 2).bondCritProb x := by
    change m < (intLatticeGraph 2).bondCritProb x; linarith [hm]
  have hpos : 0 < (intLatticeGraph 2).bondTheta pm x :=
    bondTheta_intLatticeGraph_two_pos_of_half_lt hpm_gt x
  have hzero : (intLatticeGraph 2).bondTheta pm x = 0 :=
    (intLatticeGraph 2).bondTheta_eq_zero_of_lt_bondCritProb (connected_intLatticeGraph 2) hpm_lt x
  linarith

end PlanarKesten

/-! ### Higher-dimensional lift to $\mathbb{Z}^d$ for all $d \ge 2$ -/

section HigherDimensionalKesten

private lemma bondTheta_intLatticeGraph_two_le_intLatticeGraph {d : ℕ} (hd : 2 ≤ d)
    (p : unitInterval) (x : Fin d → ℤ) :
    (intLatticeGraph 2).bondTheta p 0 ≤ (intLatticeGraph d).bondTheta p x := by
  have h0 : gridGraphZ2IsoIntLatticeTwo (0, 0) = (0 : Fin 2 → ℤ) := by
    ext i; fin_cases i <;> rfl
  have h2eq : (intLatticeGraph 2).bondTheta p 0 = gridGraphZ2.bondTheta p (0, 0) := by
    rw [← h0]; exact gridGraphZ2IsoIntLatticeTwo.bondTheta_eq p (0, 0)
  have hslice := (planarSliceEmbedding hd x).bondTheta_le p (x ⟨0, by omega⟩, x ⟨1, by omega⟩)
  rw [planarSliceEmbedding_basepoint, bondTheta_gridGraphZ2_eq] at hslice
  rwa [h2eq]

/-- **Kesten's supercritical lower bound on $\mathbb{Z}^d$ for all $d \ge 2$**: for every
$p \in [1 / 2, 1]$ and every $x \in \mathbb{Z}^d$,
$2p - 1 \le \theta_{\mathbb{Z}^d}^{\mathrm{bond}}(p, x)$. -/
theorem two_mul_sub_one_le_bondTheta_intLatticeGraph {d : ℕ} (hd : 2 ≤ d)
    {p : unitInterval} (hp : (1 : ℝ) / 2 ≤ (p : ℝ)) (x : Fin d → ℤ) :
    2 * (p : ℝ) - 1 ≤ (intLatticeGraph d).bondTheta p x :=
  (two_mul_sub_one_le_bondTheta_intLatticeGraph_two hp).trans
    (bondTheta_intLatticeGraph_two_le_intLatticeGraph hd p x)

/-- Positivity of the percolation density on $\mathbb{Z}^d$ for all $d \ge 2$,
$p \in (1 / 2, 1]$, and $x \in \mathbb{Z}^d$. -/
theorem bondTheta_intLatticeGraph_pos_of_half_lt {d : ℕ} (hd : 2 ≤ d)
    {p : unitInterval} (hp : (1 : ℝ) / 2 < (p : ℝ)) (x : Fin d → ℤ) :
    0 < (intLatticeGraph d).bondTheta p x := by
  linarith [two_mul_sub_one_le_bondTheta_intLatticeGraph hd hp.le x]

/-- **Kesten's critical upper bound on $\mathbb{Z}^d$ for all $d \ge 2$**: for every
$x \in \mathbb{Z}^d$, $p_c^{\mathrm{bond}}(\mathbb{Z}^d, x) \le 1 / 2$. -/
theorem bondCritProb_intLatticeGraph_le_half {d : ℕ} (hd : 2 ≤ d) (x : Fin d → ℤ) :
    (intLatticeGraph d).bondCritProb x ≤ 1 / 2 := by
  have hslice := (planarSliceEmbedding hd x).bondCritProb_le (x ⟨0, by omega⟩, x ⟨1, by omega⟩)
  rw [planarSliceEmbedding_basepoint, bondCritProb_gridGraphZ2_eq] at hslice
  have h0 : gridGraphZ2IsoIntLatticeTwo (0, 0) = (0 : Fin 2 → ℤ) := by
    ext i; fin_cases i <;> rfl
  have h2eq : (intLatticeGraph 2).bondCritProb 0 = gridGraphZ2.bondCritProb (0, 0) := by
    rw [← h0]; exact gridGraphZ2IsoIntLatticeTwo.bondCritProb_eq (0, 0)
  exact hslice.trans (h2eq ▸ bondCritProb_intLatticeGraph_two_le_half 0)

/-- **Combined Hammersley–Kesten critical probability bounds on $\mathbb{Z}^d$**: for every
$d \ge 2$ and every $x \in \mathbb{Z}^d$,
$\frac{1}{2d - 1} \le p_c^{\mathrm{bond}}(\mathbb{Z}^d, x) \le \frac{1}{2}$. -/
theorem kesten_bondCritProb_bounds {d : ℕ} (hd : 2 ≤ d) (x : Fin d → ℤ) :
    (1 : ℝ) / (2 * (d : ℝ) - 1) ≤ (intLatticeGraph d).bondCritProb x ∧
      (intLatticeGraph d).bondCritProb x ≤ 1 / 2 :=
  ⟨one_div_two_mul_sub_one_le_intLatticeGraph_bondCritProb (by omega) x,
    bondCritProb_intLatticeGraph_le_half hd x⟩

/-- Specialization of the Hammersley–Kesten critical bounds to $d = 2$:
$\frac{1}{3} \le p_c^{\mathrm{bond}}(\mathbb{Z}^2, x) \le \frac{1}{2}$ for every
$x \in \mathbb{Z}^2$. -/
theorem kesten_bondCritProb_two_bounds (x : Fin 2 → ℤ) :
    (1 : ℝ) / 3 ≤ (intLatticeGraph 2).bondCritProb x ∧
      (intLatticeGraph 2).bondCritProb x ≤ 1 / 2 := by
  have h := kesten_bondCritProb_bounds (d := 2) le_rfl x
  norm_num at h
  exact h

/-- **Almost-sure global infinite cluster in $\mathbb{Z}^d$ above $1/2$ ($\mathbb{R}$-valued)**:
for every $d \ge 2$ and $p \in (1 / 2, 1]$,
$\mathbb{P}_{\mathbb{Z}^d, p}^{\mathrm{bond}}(\mathcal{I}_{\mathbb{Z}^d}^{\mathrm{bond}}) = 1$. -/
theorem bondMeasure_real_bondGlobalInfEvent_intLatticeGraph_eq_one_of_half_lt {d : ℕ}
    (hd : 2 ≤ d) {p : unitInterval} (hp : (1 : ℝ) / 2 < (p : ℝ)) :
    ((intLatticeGraph d).bondMeasure p).real (intLatticeGraph d).bondGlobalInfEvent = 1 :=
  (intLatticeGraph d).bondMeasure_real_bondGlobalInfEvent_eq_one_of_bondCritProb_lt
    (connected_intLatticeGraph d)
    (lt_of_le_of_lt (bondCritProb_intLatticeGraph_le_half hd (0 : Fin d → ℤ)) hp)

/-- **Almost-sure global infinite cluster in $\mathbb{Z}^d$ above $1/2$
($\mathbb{R}_{\ge 0}^\infty$-valued)**: for every $d \ge 2$ and $p \in (1 / 2, 1]$,
$\mathbb{P}_{\mathbb{Z}^d, p}^{\mathrm{bond}}(\mathcal{I}_{\mathbb{Z}^d}^{\mathrm{bond}}) = 1$. -/
theorem bondMeasure_bondGlobalInfEvent_intLatticeGraph_eq_one_of_half_lt {d : ℕ}
    (hd : 2 ≤ d) {p : unitInterval} (hp : (1 : ℝ) / 2 < (p : ℝ)) :
    (intLatticeGraph d).bondMeasure p (intLatticeGraph d).bondGlobalInfEvent = 1 :=
  (intLatticeGraph d).bondMeasure_bondGlobalInfEvent_eq_one_of_bondCritProb_lt
    (connected_intLatticeGraph d)
    (lt_of_le_of_lt (bondCritProb_intLatticeGraph_le_half hd (0 : Fin d → ℤ)) hp)

end HigherDimensionalKesten

/-! ### Concrete rational and dimension-sharpness witnesses -/

section Witnesses

/-- Concrete rational supercritical density bound on $\mathbb{Z}^2$ at $p = 11 / 20$:
$1 / 10 \le \theta_{\mathbb{Z}^2}^{\mathrm{bond}}(11 / 20, 0)$. -/
theorem bondTheta_intLatticeGraph_eleven_twentieths_ge :
    (1 : ℝ) / 10 ≤ (intLatticeGraph 2).bondTheta ⟨11 / 20, by norm_num⟩ 0 := by
  have h := two_mul_sub_one_le_bondTheta_intLatticeGraph_two (p := ⟨11 / 20, by norm_num⟩)
    (by norm_num)
  linarith [show 2 * ((⟨11 / 20, by norm_num⟩ : unitInterval) : ℝ) - 1 = 1 / 10 by norm_num]

/-- Concrete rational supercritical positivity witness on $\mathbb{Z}^2$ at $p = 11 / 20$:
$0 < \theta_{\mathbb{Z}^2}^{\mathrm{bond}}(11 / 20, 0)$. -/
theorem bondTheta_intLatticeGraph_eleven_twentieths_pos :
    0 < (intLatticeGraph 2).bondTheta ⟨11 / 20, by norm_num⟩ 0 :=
  lt_of_lt_of_le (by norm_num) bondTheta_intLatticeGraph_eleven_twentieths_ge

/-- Combined non-vacuity and sharpness witness: at $p = 11 / 20$ on $\mathbb{Z}^2$,
$\theta_{\mathbb{Z}^2}^{\mathrm{bond}}(11 / 20, 0) \ge 1 / 10 > 0$, whereas dropping $2 \le d$
to $d = 1$ gives $p_c^{\mathrm{bond}}(\mathbb{Z}^1, 0) = 1 > 1 / 2$. -/
theorem exists_kesten_supercritical_and_dim_one_witness :
    (1 : ℝ) / 10 ≤ (intLatticeGraph 2).bondTheta ⟨11 / 20, by norm_num⟩ 0 ∧
      0 < (intLatticeGraph 2).bondTheta ⟨11 / 20, by norm_num⟩ 0 ∧
      (1 : ℝ) / 2 < (intLatticeGraph 1).bondCritProb 0 :=
  ⟨bondTheta_intLatticeGraph_eleven_twentieths_ge,
    bondTheta_intLatticeGraph_eleven_twentieths_pos,
    by rw [intLatticeGraph_one_bondCritProb 0]; norm_num⟩

end Witnesses

end SimpleGraph
