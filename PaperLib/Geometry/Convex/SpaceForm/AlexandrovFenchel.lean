module

public import PaperLib.Geometry.SpaceForm.Quermassintegral.Defs
public import PaperLib.Meta.Megatheorem

import PaperLib.Geometry.GeometricFlow.DualityFlow
import PaperLib.Geometry.GeometricFlow.HypHarmonicFlowDescent
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Space-Form Quermassintegrals: Spherical, Hyperbolic, and de Sitter Inequalities

Spherical, hyperbolic, and de Sitter Alexandrov–Fenchel pillars (`megatheorem`) together with
`@[megatheorem_corollary]` derivations of the top hyperbolic Gauss–Bonnet–Chern identity, the
full spherical Blaschke–Santaló families, the strictly-convex hyperbolic $W_{n-1}$ and $W_n$
theorems, hyperbolic/de Sitter Blaschke–Santaló inequalities, and de Sitter quermassintegral
inequalities (including the unconditional $h$-convex $W_2$–$W_1$ and low-dimensional strictly
convex $n = 2, 3$ specializations).

## Main results

* **Spherical**: `PaperLib.SpaceForm.brendle_guan_li_sphere_wn`,
  `PaperLib.SpaceForm.chen_guan_li_scheuer_sphere_w0`,
  `PaperLib.SpaceForm.chen_sun_sphere_step_two`, `PaperLib.SpaceForm.sphere_blaschkeSantalo_wn_wk`,
  `PaperLib.SpaceForm.sphere_blaschkeSantalo_wnk_w0`,
  `PaperLib.SpaceForm.sphere_blaschkeSantalo_even_ge`,
  `PaperLib.SpaceForm.sphere_blaschkeSantalo_even_le`.
* **Hyperbolic**: `PaperLib.SpaceForm.wang_xia_hu_li_wei_hyp_hconvex`,
  `PaperLib.SpaceForm.hyp_hConvex_w2_w1`, `PaperLib.SpaceForm.andrews_hu_li_hyp_wn`,
  `PaperLib.SpaceForm.andrews_hu_li_hyp_wn1_step_two`,
  `PaperLib.SpaceForm.hyp_strictConvex_w2_w1_dim_two`,
  `PaperLib.SpaceForm.hyp_strictConvex_w2_w1_dim_three`, `PaperLib.SpaceForm.li_wei_xiong_hyp_w3`,
  `PaperLib.SpaceForm.gaussBonnetChern_hypQuermass_top`,
  `PaperLib.SpaceForm.hyp_strictConvex_wn1_ineq`,
  `PaperLib.SpaceForm.hyp_hConvex_blaschkeSantalo_lt`,
  `PaperLib.SpaceForm.hyp_hConvex_blaschkeSantalo_gt`,
  `PaperLib.SpaceForm.hyp_strictConvex_blaschkeSantalo_w1`,
  `PaperLib.SpaceForm.hyp_strictConvex_blaschkeSantalo_w0`.
* **De Sitter**: `PaperLib.SpaceForm.lambert_scheuer_deSitter_w1_w0`,
  `PaperLib.SpaceForm.lambert_scheuer_deSitter_w0_w1`,
  `PaperLib.SpaceForm.scheuer_deSitter_w1_w2`,
  `PaperLib.SpaceForm.deSitter_subUnitConvex_quermass_ineq`,
  `PaperLib.SpaceForm.deSitter_strictConvex_quermass_wk_w1`,
  `PaperLib.SpaceForm.deSitter_strictConvex_quermass_wn1_wn2_dim_two`,
  `PaperLib.SpaceForm.deSitter_strictConvex_quermass_wn1_wn2_dim_three`,
  `PaperLib.SpaceForm.deSitter_strictConvex_quermass_wn1_wn3`.
* **Base cases (standard Lean axioms)**: `PaperLib.SpaceForm.isHypHConvex_geodesicBall`,
  `PaperLib.SpaceForm.hypQuermass_geodesicBall_eq_profile`,
  `PaperLib.SpaceForm.sphereQuermass_geodesicBall_eq_profile`.

## References

* B. Andrews, Y. Hu, and H. Li, *"Harmonic mean curvature flow and geometric inequalities"*,
  Adv. Math. **375** (2020), 107393, DOI `10.1016/j.aim.2020.107393`.
* C. Chen, P. Guan, J. Li, and J. Scheuer, *"A fully-nonlinear flow and quermassintegral
  inequalities in the sphere"*, Pure Appl. Math. Q. **18** (2022), no. 2, 437–461,
  DOI `10.4310/PAMQ.2022.v18.n2.a4`.
* M. Chen and J. Sun, *"Alexandrov–Fenchel type inequalities in the sphere"*, Adv. Math. **397**
  (2022), 108203, DOI `10.1016/j.aim.2022.108203`.
* S.-S. Chern, *"A simple intrinsic proof of the Gauss–Bonnet formula for closed Riemannian
  manifolds"*, Ann. of Math. (2) **45** (1944), 747–752, DOI `10.2307/1969302`.
* P. Guan and J. Li, *"Isoperimetric type inequalities and hypersurface flows"*, J. Math. Study
  **54** (2021), no. 1, 56–80, DOI `10.4208/jms.v54n1.21.03`.
* Y. Hu, H. Li, and Y. Wei, *"Locally constrained curvature flows and geometric inequalities in
  hyperbolic space"*, Math. Ann. **382** (2022), 1425–1474, DOI `10.1007/s00208-020-02076-4`.
* B. Lambert and J. Scheuer, *"Isoperimetric problems for spacelike domains in generalized
  Robertson–Walker spaces"*, J. Evol. Equ. **21** (2021), 377–389,
  DOI `10.1007/s00028-020-00584-z`.
* H. Li, Y. Wei, and C. Xiong, *"A geometric inequality on hypersurface in hyperbolic space"*,
  Adv. Math. **253** (2014), 152–162, DOI `10.1016/j.aim.2013.12.003`.
* J. Scheuer, *"The Minkowski inequality in de Sitter space"*, Pacific J. Math. **314** (2021),
  no. 2, 425–449, DOI `10.2140/pjm.2021.314.425`.
* G. Solanes, *"Integral geometry and the Gauss–Bonnet theorem in constant curvature spaces"*,
  Trans. Amer. Math. Soc. **358** (2006), no. 3, 1105–1115, DOI `10.1090/S0002-9947-05-03828-6`.
* G. Wang and C. Xia, *"Isoperimetric type problems and Alexandrov-Fenchel type inequalities in
  the hyperbolic space"*, Adv. Math. **259** (2014), 532–556, DOI `10.1016/j.aim.2014.01.024`.
-/

public section
open PaperLib.Geometry.GeometricFlow
open PaperLib.Geometry.Hyperbolic
noncomputable section

open Filter MeasureTheory Metric Set SpaceForm TauCeti
open scoped Nat RealInnerProductSpace Topology

namespace PaperLib.SpaceForm

/-! ### 1. Spherical Alexandrov–Fenchel Pillars and Blaschke–Santaló Inequalities -/

section SphericalAFAndBlaschkeSantalo

/-- **Spherical Alexandrov–Fenchel top inequality** (P. Guan and J. Li, *"Isoperimetric type
inequalities and hypersurface flows"*, J. Math. Study **54** (2021), no. 1, 56–80,
DOI `10.4208/jms.v54n1.21.03`; C. Chen, P. Guan, J. Li, and J. Scheuer, Pure Appl. Math. Q. **18**
(2022), 437–461): for $n \ge 1$, $0 \le l < n$, and every closed, connected, smooth strictly convex
domain $K \subset \mathbb{S}^{n+1}$, $W_n(K) \ge f_n(\zeta_l(K))$, with equality iff $K$ is a
geodesic ball.

Justification: Direct proof requires >5,000 LOC of absent geometric-flow PDE, regularity, and
convergence machinery in $\mathbb{S}^{n+1}$ (short/long-time parabolic existence, $C^0$/$C^1$/$C^2$
and Evans–Krylov a priori estimates, preservation of strict convexity, and smooth convergence to a
geodesic ball along locally constrained inverse curvature flows, plus spherical totally umbilic
rigidity). -/
megatheorem brendle_guan_li_sphere_wn {n l : ℕ} (hn : 1 ≤ n) (hl : l < n)
    {K : Set (SphereAmbient n)} (hK : IsSphereStrictConvex K)
    (hconn : IsConnected (frontier K)) :
    sphereBallProfile n n (sphereMeanRadius n l K) ≤ sphereQuermass n n K ∧
      (sphereQuermass n n K = sphereBallProfile n n (sphereMeanRadius n l K) ↔
        IsSphereGeodesicBall K)

/-- **Spherical step-two Alexandrov–Fenchel inequality** (M. Chen and J. Sun, *"Alexandrov–Fenchel
type inequalities in the sphere"*, Adv. Math. **397** (2022), 108203,
DOI `10.1016/j.aim.2022.108203`): for $n \ge 1$, $1 \le m \le n - 1$, and every closed, connected,
smooth strictly convex domain $K \subset \mathbb{S}^{n+1}$,
$W_{m+1}(K) \ge f_{m+1}(\zeta_{m-1}(K))$, with equality iff $K$ is a geodesic ball.

Justification: Direct proof requires >5,000 LOC of absent geometric-flow PDE, regularity, and
convergence machinery in $\mathbb{S}^{n+1}$ (parabolic existence, $C^2$ and Evans–Krylov estimates,
preservation of strict convexity, and smooth convergence to a geodesic ball for spherical
locally constrained harmonic-mean-type curvature flows, plus spherical totally umbilic rigidity). -/
megatheorem chen_sun_sphere_step_two {n m : ℕ} (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n - 1)
    {K : Set (SphereAmbient n)} (hK : IsSphereStrictConvex K)
    (hconn : IsConnected (frontier K)) :
    sphereBallProfile n (m + 1) (sphereMeanRadius n (m - 1) K) ≤ sphereQuermass n (m + 1) K ∧
      (sphereQuermass n (m + 1) K = sphereBallProfile n (m + 1) (sphereMeanRadius n (m - 1) K) ↔
        IsSphereGeodesicBall K)

@[megatheorem_corollary] lemma sphereMeanRadius_le_iff {n k : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ n)
    {K : Set (SphereAmbient n)} (hK : IsSphereStrictConvex K) (hconn : IsConnected (frontier K))
    {l : ℕ} (hl : l ≤ n) :
    sphereBallProfile n k (sphereMeanRadius n l K) ≤ sphereQuermass n k K →
      sphereMeanRadius n l K ≤ sphereMeanRadius n k K := by
  intro hle
  rw [← apply_sphereBallProfile_meanRadius hn hk hK hconn] at hle
  exact ((strictMonoOn_sphereBallProfile hn hk).le_iff_le
    (Ioo_subset_Ico_self (sphereMeanRadius_mem_Ioo_of_strictConvex hn hl hK hconn))
    (Ioo_subset_Ico_self (sphereMeanRadius_mem_Ioo_of_strictConvex hn hk hK hconn))).mp hle

@[megatheorem_corollary] lemma sphereMeanRadius_eq_iff {n k : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ n)
    {K : Set (SphereAmbient n)} (hK : IsSphereStrictConvex K) (hconn : IsConnected (frontier K))
    {l : ℕ} (hl : l ≤ n) :
    sphereMeanRadius n l K = sphereMeanRadius n k K ↔
      sphereQuermass n k K = sphereBallProfile n k (sphereMeanRadius n l K) := by
  have hk_eq := apply_sphereBallProfile_meanRadius hn hk hK hconn
  refine ⟨fun h ↦ by rw [h, hk_eq], fun h ↦ ?_⟩
  rw [← hk_eq] at h
  exact ((strictMonoOn_sphereBallProfile hn hk).injOn
    (Ioo_subset_Ico_self (sphereMeanRadius_mem_Ioo_of_strictConvex hn hk hK hconn))
    (Ioo_subset_Ico_self (sphereMeanRadius_mem_Ioo_of_strictConvex hn hl hK hconn)) h).symm

@[megatheorem_corollary] lemma sphereMeanRadius_step_two_chain {n l : ℕ} (hn : 1 ≤ n)
    {K : Set (SphereAmbient n)} (hK : IsSphereStrictConvex K) (hconn : IsConnected (frontier K)) :
    ∀ i : ℕ, l + 2 * i ≤ n →
      sphereMeanRadius n l K ≤ sphereMeanRadius n (l + 2 * i) K ∧
        (sphereMeanRadius n l K = sphereMeanRadius n (l + 2 * i) K →
          i = 0 ∨ IsSphereGeodesicBall K) := by
  intro i; induction i with
  | zero => intro _; exact ⟨le_rfl, fun _ ↦ Or.inl rfl⟩
  | succ i ih =>
    intro hi; have hprev := ih (by omega)
    have hstep := chen_sun_sphere_step_two hn (m := l + 2 * i + 1) (by omega) (by omega) hK hconn
    have hstep_le : sphereMeanRadius n (l + 2 * i) K ≤ sphereMeanRadius n (l + 2 * (i + 1)) K := by
      simpa [Nat.add_sub_cancel, show l + 2 * i + 1 + 1 = l + 2 * (i + 1) by omega] using
        sphereMeanRadius_le_iff hn (by omega) hK hconn (by omega) hstep.1
    refine ⟨hprev.1.trans hstep_le, fun heq ↦ Or.inr ?_⟩
    have heq_step : sphereMeanRadius n (l + 2 * i) K = sphereMeanRadius n (l + 2 * (i + 1)) K :=
      le_antisymm hstep_le (heq ▸ hprev.1)
    exact hstep.2.mp (by
      simpa [show l + 2 * i + 1 + 1 = l + 2 * (i + 1) by omega] using
        (sphereMeanRadius_eq_iff hn (by omega) hK hconn (by omega)).mp heq_step)

@[megatheorem_corollary] lemma isSphereGeodesicBall_sphereDual_iff {n : ℕ} (hn : 1 ≤ n)
    {K : Set (SphereAmbient n)} (hK : IsSphereStrictConvex K) (hconn : IsConnected (frontier K)) :
    IsSphereGeodesicBall (sphereDual K) ↔ IsSphereGeodesicBall K := by
  have hdual := sphere_polar_duality hn hK hconn
  refine ⟨fun ⟨z, r, hr0, hrpi, hB⟩ ↦ ?_, fun ⟨z, r, hr0, hrpi, hB⟩ ↦
    ⟨-z, Real.pi / 2 - r, by linarith, by linarith, by rw [hB, sphereDual_geodesicBall z hr0 hrpi]⟩⟩
  rw [hdual.2.2.1.symm, hB, sphereDual_geodesicBall z hr0 hrpi]
  exact ⟨-z, Real.pi / 2 - r, by linarith, by linarith, rfl⟩

private lemma tan_mul_tan_one_le_iff {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (Real.pi / 2)) (hy : y ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    1 ≤ Real.tan x * Real.tan y ↔ Real.pi / 2 ≤ x + y := by
  have hty : 0 < Real.tan y := Real.tan_pos_of_pos_of_lt_pi_div_two hy.1 hy.2
  rw [show 1 ≤ Real.tan x * Real.tan y ↔ Real.tan (Real.pi / 2 - y) ≤ Real.tan x by
      rw [Real.tan_pi_div_two_sub y, inv_le_iff_one_le_mul₀ hty, mul_comm],
    Real.strictMonoOn_tan.le_iff_le ⟨by linarith [hy.2, Real.pi_pos], by linarith [hy.1]⟩
      ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩]
  constructor <;> intro h <;> linarith

private lemma tan_mul_tan_le_one_iff' {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (Real.pi / 2)) (hy : y ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    Real.tan x * Real.tan y ≤ 1 ↔ x + y ≤ Real.pi / 2 := by
  have hty : 0 < Real.tan y := Real.tan_pos_of_pos_of_lt_pi_div_two hy.1 hy.2
  rw [show Real.tan x * Real.tan y ≤ 1 ↔ Real.tan x ≤ Real.tan (Real.pi / 2 - y) by
      rw [Real.tan_pi_div_two_sub y, ← one_div, le_div_iff₀ hty],
    Real.strictMonoOn_tan.le_iff_le ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
      ⟨by linarith [hy.2, Real.pi_pos], by linarith [hy.1]⟩]
  constructor <;> intro h <;> linarith

private lemma tan_mul_tan_eq_one_iff' {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (Real.pi / 2)) (hy : y ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    Real.tan x * Real.tan y = 1 ↔ x + y = Real.pi / 2 :=
  ⟨fun h ↦ le_antisymm ((tan_mul_tan_le_one_iff' hx hy).mp h.le)
    ((tan_mul_tan_one_le_iff hx hy).mp h.ge), fun h ↦ le_antisymm
    ((tan_mul_tan_le_one_iff' hx hy).mpr h.le) ((tan_mul_tan_one_le_iff hx hy).mpr h.ge)⟩

@[megatheorem_corollary] lemma sphereMeanRadius_dual_sum {n k : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ n)
    {K : Set (SphereAmbient n)} (hK : IsSphereStrictConvex K) (hconn : IsConnected (frontier K)) :
    sphereMeanRadius n (n - k) K + sphereMeanRadius n k (sphereDual K) = Real.pi / 2 := by
  have hdual := sphere_polar_duality hn hK hconn
  exact (tan_mul_tan_eq_one_iff'
    (sphereMeanRadius_mem_Ioo_of_strictConvex hn (Nat.sub_le n k) hK hconn)
    (sphereMeanRadius_mem_Ioo_of_strictConvex hn hk hdual.2.1
      (isConnected_frontier_sphereDual hn hK hconn))).mp
    (tan_sphereMeanRadius_mul_sphereDual hn hk hK hconn)

/-- **Spherical Alexandrov–Fenchel volume inequality** (Chen–Guan–Li–Scheuer, 2022; Chen–Sun,
2022): for $n \ge 1$, $0 < k \le n$, and every closed, connected, smooth strictly convex domain
$K \subset \mathbb{S}^{n+1}$, $W_k(K) \ge f_k(\zeta_0(K))$, with equality iff $K$ is a
geodesic ball. Derived from `brendle_guan_li_sphere_wn` on `sphereDual K` via spherical polar
duality (`sphere_polar_duality` and `tan_sphereMeanRadius_mul_sphereDual`). -/
@[megatheorem_corollary] theorem chen_guan_li_scheuer_sphere_w0 {n k : ℕ} (hn : 1 ≤ n)
    (hk1 : 0 < k) (hkn : k ≤ n) {K : Set (SphereAmbient n)} (hK : IsSphereStrictConvex K)
    (hconn : IsConnected (frontier K)) :
    sphereBallProfile n k (sphereMeanRadius n 0 K) ≤ sphereQuermass n k K ∧
      (sphereQuermass n k K = sphereBallProfile n k (sphereMeanRadius n 0 K) ↔
        IsSphereGeodesicBall K) := by
  have hdual := sphere_polar_duality hn hK hconn
  have hKs := hdual.2.1
  have hconns := isConnected_frontier_sphereDual hn hK hconn
  have haf := brendle_guan_li_sphere_wn hn (show n - k < n by omega) hKs hconns
  have hle_s := sphereMeanRadius_le_iff hn le_rfl hKs hconns (Nat.sub_le n k) haf.1
  have hsum0 : sphereMeanRadius n n (sphereDual K) + sphereMeanRadius n 0 K = Real.pi / 2 := by
    simpa [hdual.2.2.1] using sphereMeanRadius_dual_sum hn (Nat.zero_le n) hKs hconns
  have hsumk : sphereMeanRadius n (n - k) (sphereDual K) + sphereMeanRadius n k K =
      Real.pi / 2 := by
    simpa [hdual.2.2.1] using sphereMeanRadius_dual_sum hn hkn hKs hconns
  have hle_mr : sphereMeanRadius n 0 K ≤ sphereMeanRadius n k K := by linarith
  have hmem0 := sphereMeanRadius_mem_Ioo_of_strictConvex hn (Nat.zero_le n) hK hconn
  have hmemk := sphereMeanRadius_mem_Ioo_of_strictConvex hn hkn hK hconn
  have hprof : sphereBallProfile n k (sphereMeanRadius n 0 K) ≤ sphereQuermass n k K := by
    rw [← apply_sphereBallProfile_meanRadius hn hkn hK hconn]
    exact (strictMonoOn_sphereBallProfile hn hkn).monotoneOn
      (Ioo_subset_Ico_self hmem0) (Ioo_subset_Ico_self hmemk) hle_mr
  refine ⟨hprof, ?_⟩
  rw [← sphereMeanRadius_eq_iff hn hkn hK hconn (Nat.zero_le n),
    ← isSphereGeodesicBall_sphereDual_iff hn hK hconn, ← haf.2,
    ← sphereMeanRadius_eq_iff hn le_rfl hKs hconns (Nat.sub_le n k)]
  constructor <;> intro h <;> linarith

/-- **Spherical Blaschke–Santaló inequality** ($\tan\zeta_n(K)\tan\zeta_k(K^*) \ge 1$):
for $n \ge 1$, $0 < k \le n$, and a closed, connected, smooth strictly convex domain
$K \subset \mathbb{S}^{n+1}$, $\tan\zeta_n(K)\,\tan\zeta_k(K^*) \ge 1$, with equality iff $K$ is
a geodesic ball. -/
@[megatheorem_corollary] theorem sphere_blaschkeSantalo_wn_wk {n k : ℕ} (hn : 1 ≤ n)
    (hk1 : 0 < k) (hkn : k ≤ n) {K : Set (SphereAmbient n)} (hK : IsSphereStrictConvex K)
    (hconn : IsConnected (frontier K)) :
    1 ≤ Real.tan (sphereMeanRadius n n K) * Real.tan (sphereMeanRadius n k (sphereDual K)) ∧
      (Real.tan (sphereMeanRadius n n K) * Real.tan (sphereMeanRadius n k (sphereDual K)) = 1 ↔
        IsSphereGeodesicBall K) := by
  have hdual := sphere_polar_duality hn hK hconn
  have hKs := hdual.2.1
  have hconns := isConnected_frontier_sphereDual hn hK hconn
  have hsum : sphereMeanRadius n n K + sphereMeanRadius n 0 (sphereDual K) = Real.pi / 2 := by
    simpa using sphereMeanRadius_dual_sum hn (Nat.zero_le n) hK hconn
  have haf := chen_guan_li_scheuer_sphere_w0 hn hk1 hkn hKs hconns
  have hle := sphereMeanRadius_le_iff hn hkn hKs hconns (Nat.zero_le n) haf.1
  have hmem1 := sphereMeanRadius_mem_Ioo_of_strictConvex hn le_rfl hK hconn
  have hmem2 := sphereMeanRadius_mem_Ioo_of_strictConvex hn hkn hKs hconns
  refine ⟨(tan_mul_tan_one_le_iff hmem1 hmem2).mpr (by linarith), ⟨fun heq ↦ ?_, fun hball ↦ ?_⟩⟩
  · have hsum_eq := (tan_mul_tan_eq_one_iff' hmem1 hmem2).mp heq
    exact (isSphereGeodesicBall_sphereDual_iff hn hK hconn).mp
      (haf.2.mp ((sphereMeanRadius_eq_iff hn hkn hKs hconns (Nat.zero_le n)).mp (by linarith)))
  · have heq_r := (sphereMeanRadius_eq_iff hn hkn hKs hconns (Nat.zero_le n)).mpr
      (haf.2.mpr ((isSphereGeodesicBall_sphereDual_iff hn hK hconn).mpr hball))
    exact (tan_mul_tan_eq_one_iff' hmem1 hmem2).mpr (by linarith)

/-- **Spherical reverse Blaschke–Santaló inequality** ($\tan\zeta_{n-k}(K)\tan\zeta_0(K^*) \le 1$):
for $n \ge 1$, $0 < k \le n$, and a closed, connected, smooth strictly convex domain
$K \subset \mathbb{S}^{n+1}$, $\tan\zeta_{n-k}(K)\,\tan\zeta_0(K^*) \le 1$, with equality iff $K$
is a geodesic ball. -/
@[megatheorem_corollary] theorem sphere_blaschkeSantalo_wnk_w0 {n k : ℕ} (hn : 1 ≤ n)
    (hk1 : 0 < k) (hkn : k ≤ n) {K : Set (SphereAmbient n)} (hK : IsSphereStrictConvex K)
    (hconn : IsConnected (frontier K)) :
    Real.tan (sphereMeanRadius n (n - k) K) * Real.tan (sphereMeanRadius n 0 (sphereDual K)) ≤ 1 ∧
      (Real.tan (sphereMeanRadius n (n - k) K) *
          Real.tan (sphereMeanRadius n 0 (sphereDual K)) = 1 ↔ IsSphereGeodesicBall K) := by
  have hdual := sphere_polar_duality hn hK hconn
  have hsum : sphereMeanRadius n n K + sphereMeanRadius n 0 (sphereDual K) = Real.pi / 2 := by
    simpa using sphereMeanRadius_dual_sum hn (Nat.zero_le n) hK hconn
  have haf := brendle_guan_li_sphere_wn hn (show n - k < n by omega) hK hconn
  have hle := sphereMeanRadius_le_iff hn le_rfl hK hconn (Nat.sub_le n k) haf.1
  have hmem1 := sphereMeanRadius_mem_Ioo_of_strictConvex hn (Nat.sub_le n k) hK hconn
  have hmem2 := sphereMeanRadius_mem_Ioo_of_strictConvex hn (Nat.zero_le n) hdual.2.1
    (isConnected_frontier_sphereDual hn hK hconn)
  refine ⟨(tan_mul_tan_le_one_iff' hmem1 hmem2).mpr (by linarith), ⟨fun heq ↦ ?_, fun hball ↦ ?_⟩⟩
  · have hsum_eq := (tan_mul_tan_eq_one_iff' hmem1 hmem2).mp heq
    exact haf.2.mp ((sphereMeanRadius_eq_iff hn le_rfl hK hconn (Nat.sub_le n k)).mp (by linarith))
  · have heq_r :=
      (sphereMeanRadius_eq_iff hn le_rfl hK hconn (Nat.sub_le n k)).mpr (haf.2.mpr hball)
    exact (tan_mul_tan_eq_one_iff' hmem1 hmem2).mpr (by linarith)

/-- **Spherical even-step Blaschke–Santaló upper family**
($\tan\zeta_{n-l+2i}(K)\tan\zeta_l(K^*) \ge 1$): for $n \ge 1$, $0 \le l \le n$, and $2i \le l$,
with equality iff $K$ is a geodesic ball (when $i \ge 1$). -/
@[megatheorem_corollary] theorem sphere_blaschkeSantalo_even_ge {n l i : ℕ} (hn : 1 ≤ n)
    (hl : l ≤ n) (hi : 2 * i ≤ l) {K : Set (SphereAmbient n)} (hK : IsSphereStrictConvex K)
    (hconn : IsConnected (frontier K)) :
    1 ≤ Real.tan (sphereMeanRadius n (n - l + 2 * i) K) *
        Real.tan (sphereMeanRadius n l (sphereDual K)) ∧
      (1 ≤ i →
        (Real.tan (sphereMeanRadius n (n - l + 2 * i) K) *
            Real.tan (sphereMeanRadius n l (sphereDual K)) = 1 ↔ IsSphereGeodesicBall K)) := by
  have hdual := sphere_polar_duality hn hK hconn
  have hsum := sphereMeanRadius_dual_sum hn hl hK hconn
  have hchain := sphereMeanRadius_step_two_chain (l := n - l) hn hK hconn i (by omega)
  have hmem1 := sphereMeanRadius_mem_Ioo_of_strictConvex hn (show n - l + 2 * i ≤ n by omega)
    hK hconn
  have hmem2 := sphereMeanRadius_mem_Ioo_of_strictConvex hn hl hdual.2.1
    (isConnected_frontier_sphereDual hn hK hconn)
  refine ⟨(tan_mul_tan_one_le_iff hmem1 hmem2).mpr (by linarith [hchain.1]), fun hi1 ↦ ?_⟩
  refine ⟨fun heq ↦ ?_, fun ⟨z, r, hr0, hrpi, hball⟩ ↦ ?_⟩
  · have hsum_eq := (tan_mul_tan_eq_one_iff' hmem1 hmem2).mp heq
    rcases hchain.2 (by linarith) with h0 | hball
    · omega
    · exact hball
  · rw [hball, sphereMeanRadius_geodesicBall hn (show n - l + 2 * i ≤ n by omega) z hr0.le hrpi,
      sphereDual_geodesicBall z hr0 hrpi,
      sphereMeanRadius_geodesicBall hn hl (-z) (by linarith) (by linarith)]
    exact (tan_mul_tan_eq_one_iff' ⟨hr0, hrpi⟩ ⟨by linarith, by linarith⟩).mpr (by ring)

/-- **Spherical even-step Blaschke–Santaló lower family**
($\tan\zeta_{n-l-2j}(K)\tan\zeta_l(K^*) \le 1$): for $n \ge 1$, $0 \le l \le n$, and
$2j \le n - l$, with equality iff $K$ is a geodesic ball (when $j \ge 1$). -/
@[megatheorem_corollary] theorem sphere_blaschkeSantalo_even_le {n l j : ℕ} (hn : 1 ≤ n)
    (hl : l ≤ n) (hj : 2 * j ≤ n - l) {K : Set (SphereAmbient n)} (hK : IsSphereStrictConvex K)
    (hconn : IsConnected (frontier K)) :
    Real.tan (sphereMeanRadius n (n - l - 2 * j) K) *
        Real.tan (sphereMeanRadius n l (sphereDual K)) ≤ 1 ∧
      (1 ≤ j →
        (Real.tan (sphereMeanRadius n (n - l - 2 * j) K) *
            Real.tan (sphereMeanRadius n l (sphereDual K)) = 1 ↔ IsSphereGeodesicBall K)) := by
  have hdual := sphere_polar_duality hn hK hconn
  have hsum := sphereMeanRadius_dual_sum hn hl hK hconn
  have hchain := sphereMeanRadius_step_two_chain (l := n - l - 2 * j) hn hK hconn j (by omega)
  rw [show n - l - 2 * j + 2 * j = n - l by omega] at hchain
  have hmem1 := sphereMeanRadius_mem_Ioo_of_strictConvex hn (show n - l - 2 * j ≤ n by omega)
    hK hconn
  have hmem2 := sphereMeanRadius_mem_Ioo_of_strictConvex hn hl hdual.2.1
    (isConnected_frontier_sphereDual hn hK hconn)
  refine ⟨(tan_mul_tan_le_one_iff' hmem1 hmem2).mpr (by linarith [hchain.1]), fun hj1 ↦ ?_⟩
  refine ⟨fun heq ↦ ?_, fun ⟨z, r, hr0, hrpi, hball⟩ ↦ ?_⟩
  · have hsum_eq := (tan_mul_tan_eq_one_iff' hmem1 hmem2).mp heq
    rcases hchain.2 (by linarith) with h0 | hball
    · omega
    · exact hball
  · rw [hball, sphereMeanRadius_geodesicBall hn (show n - l - 2 * j ≤ n by omega) z hr0.le hrpi,
      sphereDual_geodesicBall z hr0 hrpi,
      sphereMeanRadius_geodesicBall hn hl (-z) (by linarith) (by linarith)]
    exact (tan_mul_tan_eq_one_iff' ⟨hr0, hrpi⟩ ⟨by linarith, by linarith⟩).mpr (by ring)

end SphericalAFAndBlaschkeSantalo

/-! ### 2. Hyperbolic Alexandrov–Fenchel, Gauss–Bonnet–Chern, and Blaschke–Santaló -/

section HyperbolicAFAndBlaschkeSantalo

/-- **Hyperbolic $h$-convex Alexandrov–Fenchel inequality** (G. Wang and C. Xia, *"Isoperimetric
type problems and Alexandrov-Fenchel type inequalities in the hyperbolic space"*, Adv. Math.
**259** (2014), 532–556, DOI `10.1016/j.aim.2014.01.024`; Y. Hu, H. Li, and Y. Wei, *"Locally
constrained curvature flows and geometric inequalities in hyperbolic space"*, Math. Ann. **382**
(2022), 1425–1474, DOI `10.1007/s00208-020-02076-4`): for $n \ge 1$, $0 \le l < k \le n$, and
every closed, connected, smooth $h$-convex domain $K \subset \mathbb{H}^{n+1}$ ($\kappa_i \ge 1$),
$W_k(K) \ge f_k(\zeta_l(K))$, with equality iff $K$ is a hyperbolic geodesic ball.

Justification: Direct proof requires >5,000 LOC of absent geometric-flow PDE, regularity, and
convergence machinery in $\mathbb{H}^{n+1}$ (parabolic well-posedness, $C^0$/$C^1$/$C^2$ and
Evans–Krylov estimates, preservation of $h$-convexity $\kappa_i \ge 1$, and smooth exponential
convergence to a geodesic ball under locally constrained hyperbolic curvature flows). -/
megatheorem wang_xia_hu_li_wei_hyp_hconvex {n l k : ℕ} (hn : 1 ≤ n) (hlk : l < k) (hkn : k ≤ n)
    {K : Set (HypAmbient n)} (hK : IsHypHConvex K) (hconn : IsConnected (frontier K)) :
    hypBallProfile n k (hypMeanRadius n l K) ≤ hypQuermass n k K ∧
      (hypQuermass n k K = hypBallProfile n k (hypMeanRadius n l K) ↔ IsHypGeodesicBall K)

/-- Unconditional hyperbolic $W_2$–$W_1$ inequality for $h$-convex domains ($n \ge 2$),
specialized from `wang_xia_hu_li_wei_hyp_hconvex`. -/
@[megatheorem_corollary] theorem hyp_hConvex_w2_w1 {n : ℕ} (hn : 2 ≤ n)
    {K : Set (HypAmbient n)} (hK : IsHypHConvex K) (hconn : IsConnected (frontier K)) :
    hypBallProfile n 2 (hypMeanRadius n 1 K) ≤ hypQuermass n 2 K ∧
      (hypQuermass n 2 K = hypBallProfile n 2 (hypMeanRadius n 1 K) ↔ IsHypGeodesicBall K) :=
  wang_xia_hu_li_wei_hyp_hconvex (by omega) (by omega) hn hK hconn

/-- **Hyperbolic $2$-convex starshaped $W_3$–$W_1$ inequality** (H. Li, Y. Wei, and C. Xiong,
*"A geometric inequality on hypersurface in hyperbolic space"*, Adv. Math. **253** (2014),
152–162, DOI `10.1016/j.aim.2013.12.003`): for $n \ge 3$ and every closed, connected, smooth
$2$-convex starshaped domain $K \subset \mathbb{H}^{n+1}$, $W_3(K) \ge f_3(\zeta_1(K))$, with
equality iff $K$ is a geodesic ball.

Justification: Direct proof requires >5,000 LOC of absent geometric-flow PDE, regularity, and
convergence machinery in $\mathbb{H}^{n+1}$ (parabolic existence, $C^1$/$C^2$ and Evans–Krylov a
priori estimates, preservation of starshapedness and $2$-convexity along the expanding inverse
curvature flow $\partial_t X = (E_1 / E_2)\nu$, and asymptotic umbilical convergence). -/
megatheorem li_wei_xiong_hyp_w3 {n : ℕ} (hn : 3 ≤ n) {K : Set (HypAmbient n)}
    (hK : IsHypMConvex 2 K) (hstar : IsHypStarshaped K) (hconn : IsConnected (frontier K)) :
    hypBallProfile n 3 (hypMeanRadius n 1 K) ≤ hypQuermass n 3 K ∧
      (hypQuermass n 3 K = hypBallProfile n 3 (hypMeanRadius n 1 K) ↔ IsHypGeodesicBall K)

/-- **Lambert–Scheuer de Sitter isoperimetric inequality** (B. Lambert and J. Scheuer,
*"Isoperimetric problems for spacelike domains in generalized Robertson–Walker spaces"*,
J. Evol. Equ. **21** (2021), 377–389, DOI `10.1007/s00028-020-00584-z`): for $n \ge 2$ and every
smooth bounded spacelike domain $K \subset \overline{\mathbb{S}_+^{n,1}}$,
$W_1(K) \le f_1(\zeta_0(K))$, with equality iff $\partial^+ K$ is isometric to a slice.

Justification: Direct proof requires >5,000 LOC of absent Lorentzian geometric-flow PDE,
regularity, and convergence machinery in $\mathbb{S}^{n,1}$ (parabolic well-posedness,
$C^1$/$C^2$ gradient/curvature and Evans–Krylov estimates, spacelikeness preservation, smooth
convergence to a coordinate slice, and Lorentzian totally umbilic rigidity). -/
megatheorem lambert_scheuer_deSitter_w1_w0 {n : ℕ} (hn : 2 ≤ n)
    {K : Set (DeSitterAmbient n)} (hK : IsSmoothDeSitterDomain K) :
    deSitterQuermass n 1 K ≤ deSitterSliceProfile n 1 (deSitterMeanRadius n 0 K) ∧
      (deSitterQuermass n 1 K = deSitterSliceProfile n 1 (deSitterMeanRadius n 0 K) ↔
        IsIsometricDeSitterSlice K)

/-- **Lambert–Scheuer reverse de Sitter isoperimetric inequality** (Lambert–Scheuer, 2021): for
$n \ge 2$ and every smooth bounded spacelike domain $K \subset \overline{\mathbb{S}_+^{n,1}}$
satisfying $W_1(K) \ge f_1(0) = \omega_n / (n + 1)$, $W_0(K) \ge f_0(\zeta_1(K))$, with equality
iff $\partial^+ K$ is isometric to a coordinate slice. Derived directly from
`lambert_scheuer_deSitter_w1_w0` by strict monotonicity and inversion of `deSitterSliceProfile`. -/
@[megatheorem_corollary] theorem lambert_scheuer_deSitter_w0_w1 {n : ℕ} (hn : 2 ≤ n)
    {K : Set (DeSitterAmbient n)} (hK : IsSmoothDeSitterDomain K)
    (h1 : deSitterSliceProfile n 1 0 ≤ deSitterQuermass n 1 K) :
    deSitterSliceProfile n 0 (deSitterMeanRadius n 1 K) ≤ deSitterQuermass n 0 K ∧
      (deSitterQuermass n 0 K = deSitterSliceProfile n 0 (deSitterMeanRadius n 1 K) ↔
        IsIsometricDeSitterSlice K) := by
  have hls := lambert_scheuer_deSitter_w1_w0 hn hK
  have hn : 1 ≤ n := by omega
  have h0_nn : deSitterSliceProfile n 0 0 ≤ deSitterQuermass n 0 K := by
    rw [deSitterSliceProfile_zero_zero, deSitterQuermass_zero, deSitterVol_def]
    rcases isSmoothDeSitterDomain_iff.mp hK with ⟨ρ, hρ, rfl⟩
    refine MeasureTheory.integral_nonneg fun θ ↦ ?_
    rw [deSitterRadialHeight_coordSlab fun ψ ↦ (hρ.2 ψ).1.le]
    exact intervalIntegral.integral_nonneg (hρ.2 θ).1.le fun r _ ↦ pow_nonneg (Real.cosh_pos r).le n
  have hmr_nn : ∀ m ≤ n, deSitterSliceProfile n m 0 ≤ deSitterQuermass n m K →
      0 ≤ deSitterMeanRadius n m K := fun m hm hm0 ↦ by
    rcases hm0.eq_or_lt with heq | hlt
    · rw [deSitterMeanRadius_def]
      obtain ⟨R, hR⟩ := (tendsto_deSitterSliceProfile_atTop hn hm).eventually_gt_atTop
        (deSitterQuermass n m K) |>.exists_forall_of_atTop
      exact le_csSup ⟨max R 0, fun r hr ↦ by
        by_contra! hgt; exact (not_lt.mpr hr.2) (hR r ((le_max_left R 0).trans hgt.le))⟩
        ⟨le_rfl, heq.le⟩
    · exact (deSitterMeanRadius_pos_of_gt hn hm K hlt).le
  have hr0 := hmr_nn 0 (Nat.zero_le n) h0_nn; have hr1 := hmr_nn 1 hn h1
  have hinv0 := apply_deSitterSliceProfile_meanRadius hn (Nat.zero_le n) K h0_nn
  have hinv1 := apply_deSitterSliceProfile_meanRadius hn hn K h1
  have hle_mr : deSitterMeanRadius n 1 K ≤ deSitterMeanRadius n 0 K :=
    ((strictMonoOn_deSitterSliceProfile hn hn).le_iff_le hr1 hr0).mp (hinv1.symm ▸ hls.1)
  refine ⟨hinv0 ▸ (strictMonoOn_deSitterSliceProfile hn (Nat.zero_le n)).monotoneOn hr1 hr0
      hle_mr, ?_⟩
  have heq0 : deSitterQuermass n 0 K = deSitterSliceProfile n 0 (deSitterMeanRadius n 1 K) ↔
      deSitterMeanRadius n 1 K = deSitterMeanRadius n 0 K :=
    ⟨fun h ↦ ((strictMonoOn_deSitterSliceProfile hn (Nat.zero_le n)).injOn hr0 hr1
      (hinv0.trans h)).symm, fun h ↦ by rw [h, hinv0]⟩
  have heq1 : deSitterQuermass n 1 K = deSitterSliceProfile n 1 (deSitterMeanRadius n 0 K) ↔
      deSitterMeanRadius n 1 K = deSitterMeanRadius n 0 K :=
    ⟨fun h ↦ (strictMonoOn_deSitterSliceProfile hn hn).injOn hr1 hr0 (hinv1.trans h),
      fun h ↦ by rw [← h, hinv1]⟩
  exact heq0.trans (heq1.symm.trans hls.2)

/-- **Scheuer de Sitter Minkowski inequality** (J. Scheuer, *"The Minkowski inequality in de Sitter
space"*, Pacific J. Math. **314** (2021), no. 2, 425–449, DOI `10.2140/pjm.2021.314.425`): for
$n \ge 2$ and every smooth bounded spacelike mean-convex domain
$K \subset \overline{\mathbb{S}_+^{n,1}}$ ($E_1 > 0$) satisfying $W_2(K) \ge f_2(0) = 0$,
$W_1(K) \ge f_1(\zeta_2(K))$, with equality iff $\partial^+ K$ is isometric to a slice.

Justification: Direct proof requires >5,000 LOC of absent Lorentzian geometric-flow PDE,
regularity, and convergence machinery in $\mathbb{S}^{n,1}$ (parabolic existence, $C^1$/$C^2$
and Evans–Krylov estimates, preservation of mean convexity $E_1 > 0$ and spacelikeness, smooth
convergence to a coordinate slice under inverse mean curvature flow, and umbilical rigidity). -/
megatheorem scheuer_deSitter_w1_w2 {n : ℕ} (hn : 2 ≤ n)
    {K : Set (DeSitterAmbient n)} (hK : IsDeSitterMConvex 1 K)
    (h2 : deSitterSliceProfile n 2 0 ≤ deSitterQuermass n 2 K) :
    deSitterSliceProfile n 1 (deSitterMeanRadius n 2 K) ≤ deSitterQuermass n 1 K ∧
      (deSitterQuermass n 1 K = deSitterSliceProfile n 1 (deSitterMeanRadius n 2 K) ↔
        IsIsometricDeSitterSlice K)

private lemma strictMono_tanh' : StrictMono Real.tanh := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  have hd : HasDerivAt Real.tanh ((Real.cosh x) ^ 2)⁻¹ x := by
    rw [show Real.tanh = fun t ↦ Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
    have hd0 := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
    have hsq : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq x, sq (Real.cosh x), sq (Real.sinh x)]
    rwa [hsq, one_div] at hd0
  rw [hd.deriv]; positivity

private lemma coth_mul_tanh_one_le_iff {x y : ℝ} (hx : 0 < x) :
    1 ≤ (Real.cosh x / Real.sinh x) * Real.tanh y ↔ x ≤ y := by
  have htx : 0 < Real.tanh x := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)
  rw [show Real.cosh x / Real.sinh x = (Real.tanh x)⁻¹ by rw [Real.tanh_eq_sinh_div_cosh, inv_div],
    ← div_eq_inv_mul, one_le_div htx, strictMono_tanh'.le_iff_le]

private lemma coth_mul_tanh_le_one_iff' {x y : ℝ} (hx : 0 < x) :
    (Real.cosh x / Real.sinh x) * Real.tanh y ≤ 1 ↔ y ≤ x := by
  have htx : 0 < Real.tanh x := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)
  rw [show Real.cosh x / Real.sinh x = (Real.tanh x)⁻¹ by rw [Real.tanh_eq_sinh_div_cosh, inv_div],
    ← div_eq_inv_mul, div_le_one htx, strictMono_tanh'.le_iff_le]

private lemma coth_mul_tanh_eq_one_iff' {x y : ℝ} (hx : 0 < x) :
    (Real.cosh x / Real.sinh x) * Real.tanh y = 1 ↔ x = y :=
  ⟨fun h ↦ le_antisymm ((coth_mul_tanh_one_le_iff hx).mp h.ge)
    ((coth_mul_tanh_le_one_iff' hx).mp h.le), fun h ↦ by
      subst h; exact le_antisymm ((coth_mul_tanh_le_one_iff' hx).mpr le_rfl)
        ((coth_mul_tanh_one_le_iff hx).mpr le_rfl)⟩

@[megatheorem_corollary] lemma hypMeanRadius_pos_of_strictConvex {n m : ℕ}
    (hn : 1 ≤ n) (hm : m ≤ n)
    {K : Set (HypAmbient n)} (hK : IsHypStrictConvex K) (hconn : IsConnected (frontier K)) :
    0 < hypMeanRadius n m K :=
  hypMeanRadius_pos_of_pos hn hm K (hypQuermass_pos_of_strictConvex hn hm hK hconn)

@[megatheorem_corollary] lemma hypMeanRadius_le_iff {n k : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ n)
    {K : Set (HypAmbient n)} (hK : IsHypStrictConvex K) (hconn : IsConnected (frontier K))
    {l : ℕ} (hl : l ≤ n) :
    hypBallProfile n k (hypMeanRadius n l K) ≤ hypQuermass n k K →
      hypMeanRadius n l K ≤ hypMeanRadius n k K := by
  intro hle
  rw [← apply_hypBallProfile_meanRadius hn hk K
    (hypQuermass_pos_of_strictConvex hn hk hK hconn).le] at hle
  exact ((strictMonoOn_hypBallProfile hn hk).le_iff_le
    (hypMeanRadius_pos_of_strictConvex hn hl hK hconn).le
    (hypMeanRadius_pos_of_strictConvex hn hk hK hconn).le).mp hle

@[megatheorem_corollary] lemma hypMeanRadius_eq_iff {n k : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ n)
    {K : Set (HypAmbient n)} (hK : IsHypStrictConvex K) (hconn : IsConnected (frontier K))
    {l : ℕ} (hl : l ≤ n) :
    hypMeanRadius n l K = hypMeanRadius n k K ↔
      hypQuermass n k K = hypBallProfile n k (hypMeanRadius n l K) := by
  have hk_eq := apply_hypBallProfile_meanRadius hn hk K
    (hypQuermass_pos_of_strictConvex hn hk hK hconn).le
  refine ⟨fun h ↦ by rw [h, hk_eq], fun h ↦ ?_⟩
  rw [← hk_eq] at h
  exact ((strictMonoOn_hypBallProfile hn hk).injOn
    (hypMeanRadius_pos_of_strictConvex hn hk hK hconn).le
    (hypMeanRadius_pos_of_strictConvex hn hl hK hconn).le h).symm

@[megatheorem_corollary] lemma hypDeSitterDual_geodesicBall_isIsometricSlice {n : ℕ}
    (hn : 1 ≤ n)
    {K : Set (HypAmbient n)} (hK : IsHypStrictConvex K) (hconn : IsConnected (frontier K))
    (horig : (HyperbolicSpace.origin : HypAmbient n) ∈ interior K) :
    IsHypGeodesicBall K ↔ IsIsometricDeSitterSlice (hypDeSitterDual K) := by
  have hdual := hypDeSitterDual_duality hn hK hconn horig
  refine ⟨fun ⟨z, r, hr, hB⟩ ↦ ⟨z, r, hr, ?_⟩, fun ⟨z, s, hs, hgr⟩ ↦ ?_⟩
  · subst hB
    exact hypDeSitterDual_geodesicBall hr horig
  · have hball := deSitterHypDual_of_isIsometricSlice z hs hgr
    rw [hdual.2.1] at hball
    exact ⟨z, s, hs, hball⟩

@[megatheorem_corollary] lemma deSitterHypDual_geodesicBall_iff {n : ℕ} (hn : 1 ≤ n)
    {K' : Set (DeSitterAmbient n)} (hK' : IsDeSitterStrictConvex K') :
    IsHypGeodesicBall (deSitterHypDual K') ↔ IsIsometricDeSitterSlice K' := by
  rcases deSitterHypDual_duality hn hK' with ⟨hK, hconn, horig, hdual, _⟩
  simpa [hdual] using hypDeSitterDual_geodesicBall_isIsometricSlice hn hK hconn horig

private lemma beltramiBoost_origin_mem_interior {n : ℕ} (z₀ : HypAmbient n)
    {K₀ : Set (HypAmbient n)} (hz₀ : z₀ ∈ interior K₀) :
    (HyperbolicSpace.origin : HypAmbient n) ∈
      interior (beltramiBoostHyp (hypReflect z₀) '' K₀) := by
  change (HyperbolicSpace.origin : HypAmbient n) ∈
    interior ((beltramiBoostHyp (hypReflect z₀)).toHomeomorph '' K₀)
  rw [← (beltramiBoostHyp (hypReflect z₀)).toHomeomorph.image_interior K₀]
  refine ⟨z₀, hz₀, ?_⟩
  change beltramiBoostHyp (hypReflect z₀) z₀ = HyperbolicSpace.origin
  exact hypAmbient_ext_toHyperboloid (by
    rw [coe_toHyperboloid_beltramiBoostHyp, ← beltramiBoost_origin_pt z₀,
      beltramiBoost_hypReflect_apply])

private lemma isHypGeodesicBall_beltramiBoostHyp_iff {n : ℕ} (z : HypAmbient n)
    {K : Set (HypAmbient n)} :
    IsHypGeodesicBall (beltramiBoostHyp z '' K) ↔ IsHypGeodesicBall K := by
  refine ⟨fun ⟨w, r, hr, himg⟩ ↦ ⟨(beltramiBoostHyp z).symm w, r, hr, ?_⟩,
    fun ⟨w, r, hr, hB⟩ ↦ ⟨beltramiBoostHyp z w, r, hr, ?_⟩⟩
  · rw [hypGeodesicBall_def, ← (beltramiBoostHyp z).symm.image_closedBall, ← hypGeodesicBall_def,
      ← himg]
    ext x; simp
  · rw [hB, hypGeodesicBall_def, hypGeodesicBall_def, (beltramiBoostHyp z).image_closedBall]

/-- **Gauss–Bonnet–Chern evaluation of $W_{n+1}(K)$** in $\mathbb{H}^{n+1}$ (Chern, 1944, 1945;
Solanes, 2006): for $n \ge 1$ and every closed, connected, smooth strictly convex domain
$K \subset \mathbb{H}^{n+1}$, $W_{n+1}(K) = \frac{\omega_n}{n + 1}$. Proved from
`hypQuermass_dual_linear_combo` at $k = n - 1$ together with `deSitterCurvIntegral_hypDeSitterDual`
at $k = n$ after Beltrami-boosting an interior point of `K` to the origin. -/
@[megatheorem_corollary] theorem gaussBonnetChern_hypQuermass_top {n : ℕ} (hn : 1 ≤ n)
    {K : Set (HypAmbient n)} (hK : IsHypStrictConvex K) (hconn : IsConnected (frontier K)) :
    hypQuermass n (n + 1) K = unitSphereArea n / ((n : ℝ) + 1) := by
  rcases hK.1.2.1 with ⟨z₀, hz₀⟩
  set Ktilde : Set (HypAmbient n) := beltramiBoostHyp (hypReflect z₀) '' K
  have hboost := beltramiBoost_preserves_quermass hn hK hconn z₀
  have hKt := hboost.1; have hconnt := hboost.2.1
  have horig_t := beltramiBoost_origin_mem_interior z₀ hz₀
  have hcurv_eq : hypCurvIntegral n Ktilde = hypCurvIntegral n K :=
    hypCurvIntegral_beltramiBoostHyp_image (hypReflect z₀) n hK.1
  have hdual_area :
      deSitterArea (hypDeSitterDual Ktilde) = hypCurvIntegral n K := by
    have h := deSitterCurvIntegral_hypDeSitterDual hn le_rfl hKt hconnt horig_t
    rwa [Nat.sub_self, deSitterCurvIntegral_zero, hcurv_eq] at h
  have hcombo := hypQuermass_dual_linear_combo hn (Nat.sub_le n 1) hKt hconnt horig_t
  rw [show n - (n - 1) = 1 by omega, show n + 1 - (n - 1) = 2 by omega,
    show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by rw [Nat.cast_sub hn, Nat.cast_one]; ring,
    hboost.2.2.1 (n - 1) (Nat.sub_le n 1), deSitterQuermass_one, hdual_area] at hcombo
  have hconst : hypDualConst n (n - 1) =
      -(2 * (unitSphereArea n / ((n : ℝ) + 1))) := by
    rw [hypDualConst_def, show n - (n - 1) = 1 by omega,
      ite_eq_left (by decide : Odd 1), show (1 + 1) / 2 = 1 by decide, pow_one,
      show 1 + 1 = 2 by decide, show n - 1 + 1 = n by omega]
    norm_num [Nat.doubleFactorial]
    have hnf : ((n‼ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos n).ne'
    field_simp [hnf]
  have hrec := hypQuermass_add_two n (n - 1) K
  rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega,
    Nat.cast_sub hn, Nat.cast_one,
    show ((n : ℝ) - 1 + 1) / ((n : ℝ) + 1 - ((n : ℝ) - 1)) = (n : ℝ) / 2 by ring] at hrec
  linarith

@[megatheorem_corollary] lemma deSitterMeanRadius_gt_zero_of_strictConvex {n m : ℕ}
    (hn : 1 ≤ n) (hm : m ≤ n)
    {K' : Set (DeSitterAmbient n)} (hK' : IsDeSitterStrictConvex K') :
    0 < deSitterMeanRadius n m K' := by
  have hgt := deSitterQuermass_gt_zero_limit_of_strictConvex hn (Nat.sub_le n m) hK'
  rw [show n - (n - m) = m by omega, deSitterZeroLimit_eq_profile hn hm] at hgt
  exact deSitterMeanRadius_pos_of_gt hn hm K' hgt

@[megatheorem_corollary] lemma hyp_af_even_base {n : ℕ} (hn : 2 ≤ n)
    (K₀ : Set (HypAmbient n))
    (hK₀ : IsHypStrictConvex K₀) (hconn₀ : IsConnected (frontier K₀)) :
    hypQuermass n (n - 2) K₀ ≤ hypBallProfile n (n - 2) (hypMeanRadius n (n - 1) K₀) ∧
      (hypQuermass n (n - 2) K₀ = hypBallProfile n (n - 2) (hypMeanRadius n (n - 1) K₀) →
        IsHypGeodesicBall K₀) := by
  rcases hK₀.1.2.1 with ⟨z₀, hz₀⟩
  set Ktilde := beltramiBoostHyp (hypReflect z₀) '' K₀
  have hboost := beltramiBoost_preserves_quermass (by omega) hK₀ hconn₀ z₀
  have hKt := hboost.1; have hconnt := hboost.2.1; have hW_eq := hboost.2.2.1
  have horig_t := beltramiBoost_origin_mem_interior z₀ hz₀
  set Kstar := hypDeSitterDual Ktilde
  have hKs := isDeSitterStrictConvex_hypDeSitterDual (by omega) hKt hconnt horig_t
  have hW2_pos : deSitterSliceProfile n 2 0 ≤ deSitterQuermass n 2 Kstar := by
    have hgt := deSitterQuermass_gt_zero_limit_of_strictConvex (by omega) (Nat.sub_le n 2) hKs
    rw [show n - (n - 2) = 2 by omega, deSitterZeroLimit_eq_profile (by omega) (by omega)] at hgt
    exact hgt.le
  have hsch := scheuer_deSitter_w1_w2 hn ⟨hKs.1, fun θ i hi1 hi2 ↦ by
    rw [show i = 1 by omega]; exact normElemSymm_pos (by omega) (hKs.2 θ)⟩ hW2_pos
  have hds_le : deSitterMeanRadius n 2 Kstar ≤ deSitterMeanRadius n 1 Kstar := by
    have hgt := deSitterQuermass_gt_zero_limit_of_strictConvex (by omega) (Nat.sub_le n 1) hKs
    rw [show n - (n - 1) = 1 by omega, deSitterZeroLimit_eq_profile (by omega) (by omega)] at hgt
    have h1 := hsch.1
    rw [← apply_deSitterSliceProfile_meanRadius (by omega) (by omega) Kstar hgt.le] at h1
    exact ((strictMonoOn_deSitterSliceProfile (by omega) (by omega)).le_iff_le
      (deSitterMeanRadius_gt_zero_of_strictConvex (by omega) (by omega) hKs).le
      (deSitterMeanRadius_gt_zero_of_strictConvex (by omega) (by omega) hKs).le).mp h1
  have hid1 := coth_hypMeanRadius_mul_tanh_deSitterMeanRadius (by omega) (k := n - 1) (by omega)
    hKt hconnt horig_t
  have hid2 := coth_hypMeanRadius_mul_tanh_deSitterMeanRadius (by omega) (k := n - 2) (by omega)
    hKt hconnt horig_t
  rw [show n - (n - 1) = 1 by omega] at hid1; rw [show n - (n - 2) = 2 by omega] at hid2
  have hr1_pos := hypMeanRadius_pos_of_strictConvex (by omega) (Nat.sub_le n 1) hKt hconnt
  have hr2_pos := hypMeanRadius_pos_of_strictConvex (by omega) (Nat.sub_le n 2) hKt hconnt
  have heq1 := (coth_mul_tanh_eq_one_iff' hr1_pos).mp hid1
  have heq2 := (coth_mul_tanh_eq_one_iff' hr2_pos).mp hid2
  have hprof_le : hypQuermass n (n - 2) Ktilde ≤
      hypBallProfile n (n - 2) (hypMeanRadius n (n - 1) Ktilde) := by
    rw [← apply_hypBallProfile_meanRadius (by omega) (Nat.sub_le n 2) Ktilde
      (hypQuermass_pos_of_strictConvex (by omega) (Nat.sub_le n 2) hKt hconnt).le]
    exact (strictMonoOn_hypBallProfile (by omega) (Nat.sub_le n 2)).monotoneOn
      hr2_pos.le hr1_pos.le (by linarith)
  have hmr_eq : hypMeanRadius n (n - 1) Ktilde = hypMeanRadius n (n - 1) K₀ := by
    simp only [hypMeanRadius_def]
    rw [show hypQuermass n (n - 1) Ktilde = hypQuermass n (n - 1) K₀ from
      hW_eq (n - 1) (Nat.sub_le n 1)]
  rw [hW_eq (n - 2) (Nat.sub_le n 2), hmr_eq] at hprof_le
  refine ⟨hprof_le, fun heq ↦ ?_⟩
  have hmr_eq_t := ((hypMeanRadius_eq_iff (by omega) (Nat.sub_le n 2) hKt hconnt
    (Nat.sub_le n 1)).mpr (by rwa [hW_eq (n - 2) (Nat.sub_le n 2), hmr_eq])).symm
  have hgt1 := deSitterQuermass_gt_zero_limit_of_strictConvex (by omega) (Nat.sub_le n 1) hKs
  rw [show n - (n - 1) = 1 by omega, deSitterZeroLimit_eq_profile (by omega) (by omega)] at hgt1
  exact (isHypGeodesicBall_beltramiBoostHyp_iff (hypReflect z₀)).mp
    ((hypDeSitterDual_geodesicBall_isIsometricSlice (by omega) hKt hconnt horig_t).mpr (hsch.2.mp
      (by rw [show deSitterMeanRadius n 2 Kstar = deSitterMeanRadius n 1 Kstar by linarith,
        apply_deSitterSliceProfile_meanRadius (by omega) (by omega) Kstar hgt1.le])))

@[megatheorem_corollary] lemma hyp_hmcf_profile_deriv {n k : ℕ}
    (hn : 1 ≤ n) (hk : 2 * (k + 1) ≤ n) {T : ℝ}
    {K : ℝ → Set (HypAmbient n)}
    (hstep : ∀ t ∈ Ico 0 T, IsHypStrictConvex (K t) ∧ IsConnected (frontier (K t)) ∧
      (HyperbolicSpace.origin : HypAmbient n) ∈ interior (K t) ∧
      (∃ X : ℝ → DeSitterAmbient n → DeSitterAmbient n, IsSmoothHypFamily (Ico 0 T) t K X ∧
        ((∀ x ∈ interior (K t), ∀ᶠ s in 𝓝[Ico 0 T] t, x ∈ K s) ∧
          (∀ x ∈ (K t)ᶜ, ∀ᶠ s in 𝓝[Ico 0 T] t, x ∉ K s)) ∧
        ∀ p ∈ frontier (K t), derivWithin (fun s ↦ X s p.toHyperboloid) (Ico 0 T) t =
          -(normElemSymm n (hypPrincipalCurvatures (K t) p) /
            normElemSymm (n - 1) (hypPrincipalCurvatures (K t) p)) •
            hypUnitNormal (K t) p) ∧
      ∀ m : ℕ, m ≤ n → (∫ p in frontier (K t),
        normElemSymm m (hypPrincipalCurvatures (K t) p) *
          (-(normElemSymm n (hypPrincipalCurvatures (K t) p) /
            normElemSymm (n - 1) (hypPrincipalCurvatures (K t) p)) *
            TauCeti.lorentzForm (hypUnitNormal (K t) p) (hypUnitNormal (K t) p))
        ∂(μHE[n] : Measure (HypAmbient n))) < 0)
    (hunit : ∀ t ∈ Ico 0 T, ∀ p ∈ frontier (K t),
      TauCeti.lorentzForm (hypUnitNormal (K t) p) (hypUnitNormal (K t) p) = 1) :
    let m := n - 2 * (k + 1); let r : ℝ → ℝ := fun t ↦ hypMeanRadius n (n - 1) (K t)
    (∀ j ≤ n, ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s ↦ hypQuermass n j (K s))
      ((((n + 1 - j : ℕ) : ℝ) / ((n : ℝ) + 1)) * ∫ p in frontier (K t),
        normElemSymm j (hypPrincipalCurvatures (K t) p) *
          (-(normElemSymm n (hypPrincipalCurvatures (K t) p) /
            normElemSymm (n - 1) (hypPrincipalCurvatures (K t) p)))
        ∂(μHE[n] : Measure (HypAmbient n))) (Ico 0 T) t) ∧
    (∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s ↦ hypBallProfile n m (r s))
      (-((n + 1 - m : ℕ) : ℝ) * hypBallProfile n (m + 2) (r t) -
        ((m + 1 : ℕ) : ℝ) * hypBallProfile n m (r t)) (Ico 0 T) t) :=
  hyp_hmcf_profile_deriv_of_le hn (by omega : n - 2 * (k + 1) + 2 ≤ n)
    (fun _ hS hconn ↦ gaussBonnetChern_hypQuermass_top hn hS hconn) hstep hunit

@[megatheorem_corollary] lemma hyp_af_even_step_aux {n : ℕ} (hn : 2 ≤ n) :
    ∀ k : ℕ, 1 ≤ k → 2 * k ≤ n →
      ∀ K₀ : Set (HypAmbient n), IsHypStrictConvex K₀ → IsConnected (frontier K₀) →
        hypQuermass n (n - 2 * k) K₀ ≤ hypBallProfile n (n - 2 * k) (hypMeanRadius n (n - 1) K₀) ∧
          (hypQuermass n (n - 2 * k) K₀ =
              hypBallProfile n (n - 2 * k) (hypMeanRadius n (n - 1) K₀) →
            IsHypGeodesicBall K₀) := by
  intro k hk1 h2k K₀ hK₀ hconn₀
  induction k, hk1 using Nat.le_induction generalizing K₀ with
  | base => rw [mul_one]; exact hyp_af_even_base hn K₀ hK₀ hconn₀
  | succ k _ ih =>
    refine hyp_hmcf_step_two_descent hn (by omega : n - 2 * (k + 1) + 2 ≤ n)
      (fun _ hS hconn ↦ gaussBonnetChern_hypQuermass_top (by omega) hS hconn)
      (fun K hK hconn ↦ ?_) K₀ hK₀ hconn₀
    rw [show n - 2 * (k + 1) + 2 = n - 2 * k by omega]
    exact (ih (by omega) K hK hconn).1

@[megatheorem_corollary] private lemma hyp_wn1_of_le_ballProfile {n l : ℕ} (hn : 1 ≤ n)
    (hl : l ≤ n)
    {K : Set (HypAmbient n)} (hK : IsHypStrictConvex K) (hconn : IsConnected (frontier K))
    (hle : hypQuermass n l K ≤ hypBallProfile n l (hypMeanRadius n (n - 1) K))
    (hrig : hypQuermass n l K = hypBallProfile n l (hypMeanRadius n (n - 1) K) →
      IsHypGeodesicBall K) :
    hypBallProfile n (n - 1) (hypMeanRadius n l K) ≤ hypQuermass n (n - 1) K ∧
      (hypQuermass n (n - 1) K = hypBallProfile n (n - 1) (hypMeanRadius n l K) ↔
        IsHypGeodesicBall K) := by
  have hmr_le : hypMeanRadius n l K ≤ hypMeanRadius n (n - 1) K := by
    have hpos_l := hypQuermass_pos_of_strictConvex hn hl hK hconn
    rw [← apply_hypBallProfile_meanRadius hn hl K hpos_l.le] at hle
    exact ((strictMonoOn_hypBallProfile hn hl).le_iff_le
      (hypMeanRadius_pos_of_strictConvex hn hl hK hconn).le
      (hypMeanRadius_pos_of_strictConvex hn (Nat.sub_le n 1) hK hconn).le).mp hle
  have hprof_le : hypBallProfile n (n - 1) (hypMeanRadius n l K) ≤ hypQuermass n (n - 1) K := by
    rw [← apply_hypBallProfile_meanRadius hn (Nat.sub_le n 1) K
      (hypQuermass_pos_of_strictConvex hn (Nat.sub_le n 1) hK hconn).le]
    exact (strictMonoOn_hypBallProfile hn (Nat.sub_le n 1)).monotoneOn
      (hypMeanRadius_pos_of_strictConvex hn hl hK hconn).le
      (hypMeanRadius_pos_of_strictConvex hn (Nat.sub_le n 1) hK hconn).le hmr_le
  refine ⟨hprof_le, ⟨fun heq ↦ hrig ?_, fun ⟨z, r, hr, hB⟩ ↦ ?_⟩⟩
  · have hmr_eq := ((hypMeanRadius_eq_iff hn (Nat.sub_le n 1) hK hconn hl).mpr heq).symm
    rw [← apply_hypBallProfile_meanRadius hn hl K
      (hypQuermass_pos_of_strictConvex hn hl hK hconn).le, hmr_eq]
  · rw [hB, hypQuermass_geodesicBall hn (Nat.sub_le n 1) z hr.le,
      hypMeanRadius_geodesicBall hn hl z hr.le]

/-- **Hyperbolic strictly-convex step-two $W_{n-1}$ Alexandrov–Fenchel inequality** (B. Andrews,
Y. Hu, and H. Li, *"Harmonic mean curvature flow and geometric inequalities"*, Adv. Math. **375**
(2020), 107393, DOI `10.1016/j.aim.2020.107393`): for $n \ge 1$, $0 < 2i < n$, and every closed,
connected, smooth strictly convex domain $K \subset \mathbb{H}^{n+1}$,
$W_{n-1}(K) \ge f_{n-1}(\zeta_{n-1-2i}(K))$, with equality iff $K$ is a geodesic ball. Proved by
step-two harmonic mean curvature flow monotonicity from the tautological base $m = n - 1$ and
totally-umbilic equality rigidity (`PaperLib.SpaceForm.isHypGeodesicBall_of_totallyUmbilic`). -/
@[megatheorem_corollary] theorem andrews_hu_li_hyp_wn1_step_two {n i : ℕ} (hn : 1 ≤ n)
    (hi : 0 < 2 * i) (hin : 2 * i < n) {K : Set (HypAmbient n)} (hK : IsHypStrictConvex K)
    (hconn : IsConnected (frontier K)) :
    hypBallProfile n (n - 1) (hypMeanRadius n (n - 1 - 2 * i) K) ≤
        hypQuermass n (n - 1) K ∧
      (hypQuermass n (n - 1) K =
          hypBallProfile n (n - 1) (hypMeanRadius n (n - 1 - 2 * i) K) ↔
        IsHypGeodesicBall K) := by
  have hn2 : 2 ≤ n := by omega
  have haux : ∀ j : ℕ, 1 ≤ j → 2 * j < n →
      ∀ K₀ : Set (HypAmbient n), IsHypStrictConvex K₀ → IsConnected (frontier K₀) →
        hypQuermass n (n - 1 - 2 * j) K₀ ≤
            hypBallProfile n (n - 1 - 2 * j) (hypMeanRadius n (n - 1) K₀) ∧
          (hypQuermass n (n - 1 - 2 * j) K₀ =
              hypBallProfile n (n - 1 - 2 * j) (hypMeanRadius n (n - 1) K₀) →
            IsHypGeodesicBall K₀) := by
    intro j hj1 h2j K₀ hK₀ hconn₀
    induction j, hj1 using Nat.le_induction generalizing K₀ with
    | base =>
      refine hyp_hmcf_step_two_descent hn2 (by omega : n - 1 - 2 * 1 + 2 ≤ n)
        (fun _ hS hconn' ↦ gaussBonnetChern_hypQuermass_top hn hS hconn')
        (fun K' hK' hconn' ↦ ?_) K₀ hK₀ hconn₀
      rw [show n - 1 - 2 * 1 + 2 = n - 1 by omega]
      exact (apply_hypBallProfile_meanRadius hn (Nat.sub_le n 1) K'
        (hypQuermass_pos_of_strictConvex hn (Nat.sub_le n 1) hK' hconn').le).ge
    | succ j _ ih =>
      refine hyp_hmcf_step_two_descent hn2
        (by omega : n - 1 - 2 * (j + 1) + 2 ≤ n)
        (fun _ hS hconn' ↦ gaussBonnetChern_hypQuermass_top hn hS hconn')
        (fun K' hK' hconn' ↦ ?_) K₀ hK₀ hconn₀
      rw [show n - 1 - 2 * (j + 1) + 2 = n - 1 - 2 * j by omega]
      exact (ih (by omega) K' hK' hconn').1
  have hstep := haux i (by omega) hin K hK hconn
  exact hyp_wn1_of_le_ballProfile hn (by omega) hK hconn hstep.1 hstep.2

/-- **Hyperbolic strictly-convex $W_{n-1}$ Alexandrov–Fenchel inequality**:
for $n \ge 2$, $0 \le l < n - 1$, and every closed, connected, smooth strictly convex domain
$K \subset \mathbb{H}^{n+1}$, $W_{n-1}(K) \ge f_{n-1}(\zeta_l(K))$, with equality iff $K$ is a
hyperbolic geodesic ball. -/
@[megatheorem_corollary] theorem hyp_strictConvex_wn1_ineq {n l : ℕ} (hn : 2 ≤ n)
    (hl : l < n - 1) {K : Set (HypAmbient n)} (hK : IsHypStrictConvex K)
    (hconn : IsConnected (frontier K)) :
    hypBallProfile n (n - 1) (hypMeanRadius n l K) ≤ hypQuermass n (n - 1) K ∧
      (hypQuermass n (n - 1) K = hypBallProfile n (n - 1) (hypMeanRadius n l K) ↔
        IsHypGeodesicBall K) := by
  have hn1 : 1 ≤ n := by omega
  rcases Nat.even_or_odd (n - 1 - l) with ⟨k, hk⟩ | ⟨k, hk⟩
  · simpa [show n - 1 - 2 * k = l by omega] using
      andrews_hu_li_hyp_wn1_step_two hn1 (by omega : 0 < 2 * k) (by omega : 2 * k < n) hK hconn
  · have h_even := hyp_af_even_step_aux hn (k + 1) (by omega) (by omega : 2 * (k + 1) ≤ n) K
      hK hconn
    rw [show n - 2 * (k + 1) = l by omega] at h_even
    exact hyp_wn1_of_le_ballProfile hn1 (by omega) hK hconn h_even.1 h_even.2

/-- **Hyperbolic strictly-convex top Alexandrov–Fenchel inequality** (Andrews–Hu–Li, 2020;
Guan–Li, 2021): for $n \ge 1$, $0 \le l < n$, and every closed, connected, smooth strictly convex
domain $K \subset \mathbb{H}^{n+1}$, $W_n(K) \ge f_n(\zeta_l(K))$, with equality iff $K$ is a
hyperbolic geodesic ball. Derived from `lambert_scheuer_deSitter_w1_w0` via `hypDeSitterDual`
and `hyp_strictConvex_wn1_ineq`. -/
@[megatheorem_corollary] theorem andrews_hu_li_hyp_wn {n l : ℕ} (hn : 2 ≤ n) (hl : l < n)
    {K : Set (HypAmbient n)} (hK : IsHypStrictConvex K) (hconn : IsConnected (frontier K)) :
    hypBallProfile n n (hypMeanRadius n l K) ≤ hypQuermass n n K ∧
      (hypQuermass n n K = hypBallProfile n n (hypMeanRadius n l K) ↔ IsHypGeodesicBall K) := by
  have hn2 : 2 ≤ n := hn; have hn : 1 ≤ n := by omega
  have hpred : hypBallProfile n n (hypMeanRadius n (n - 1) K) ≤ hypQuermass n n K ∧
      (hypQuermass n n K = hypBallProfile n n (hypMeanRadius n (n - 1) K) ↔
        IsHypGeodesicBall K) := by
    rcases hK.1.2.1 with ⟨z₀, hz₀⟩
    set Ktilde := beltramiBoostHyp (hypReflect z₀) '' K
    have hboost := beltramiBoost_preserves_quermass (by omega) hK hconn z₀
    have hKt := hboost.1; have hconnt := hboost.2.1; have hW_eq := hboost.2.2.1
    have horig_t := beltramiBoost_origin_mem_interior z₀ hz₀
    set Kstar := hypDeSitterDual Ktilde
    have hKs := isDeSitterStrictConvex_hypDeSitterDual hn hKt hconnt horig_t
    have hls := lambert_scheuer_deSitter_w1_w0 hn2 hKs.1
    have hgt1 := deSitterQuermass_gt_zero_limit_of_strictConvex hn (Nat.sub_le n 1) hKs
    rw [show n - (n - 1) = 1 by omega, deSitterZeroLimit_eq_profile hn hn] at hgt1
    have hrs0 := deSitterMeanRadius_gt_zero_of_strictConvex hn (Nat.zero_le n) hKs
    have hrs1 := deSitterMeanRadius_gt_zero_of_strictConvex hn hn hKs
    have hds_le : deSitterMeanRadius n 1 Kstar ≤ deSitterMeanRadius n 0 Kstar := by
      have h1 := hls.1
      rw [← apply_deSitterSliceProfile_meanRadius hn hn Kstar hgt1.le] at h1
      exact ((strictMonoOn_deSitterSliceProfile hn hn).le_iff_le hrs1.le hrs0.le).mp h1
    have hid0 := coth_hypMeanRadius_mul_tanh_deSitterMeanRadius hn (k := n) le_rfl
      hKt hconnt horig_t
    have hid1 := coth_hypMeanRadius_mul_tanh_deSitterMeanRadius hn (k := n - 1) (Nat.sub_le n 1)
      hKt hconnt horig_t
    rw [Nat.sub_self] at hid0; rw [show n - (n - 1) = 1 by omega] at hid1
    have hrn := hypMeanRadius_pos_of_strictConvex hn le_rfl hKt hconnt
    have hrn1 := hypMeanRadius_pos_of_strictConvex hn (Nat.sub_le n 1) hKt hconnt
    have heq0 := (coth_mul_tanh_eq_one_iff' hrn).mp hid0
    have heq1 := (coth_mul_tanh_eq_one_iff' hrn1).mp hid1
    have hmr_n1 : hypMeanRadius n (n - 1) Ktilde = hypMeanRadius n (n - 1) K := by
      simp only [hypMeanRadius_def]
      rw [hW_eq (n - 1) (Nat.sub_le n 1)]
    have hprof_le : hypBallProfile n n (hypMeanRadius n (n - 1) K) ≤ hypQuermass n n K := by
      rw [← hW_eq n le_rfl, ← hmr_n1, ← apply_hypBallProfile_meanRadius hn le_rfl Ktilde
        (hypQuermass_pos_of_strictConvex hn le_rfl hKt hconnt).le]
      exact (strictMonoOn_hypBallProfile hn le_rfl).monotoneOn hrn1.le hrn.le (by linarith)
    refine ⟨hprof_le, ⟨fun heq ↦ ?_, fun ⟨z, r, hr, hB⟩ ↦ ?_⟩⟩
    · have hmr_eq := ((hypMeanRadius_eq_iff hn le_rfl hKt hconnt (Nat.sub_le n 1)).mpr
        (by rwa [hW_eq n le_rfl, hmr_n1])).symm
      exact (isHypGeodesicBall_beltramiBoostHyp_iff (hypReflect z₀)).mp
        ((hypDeSitterDual_geodesicBall_isIsometricSlice hn hKt hconnt horig_t).mpr (hls.2.mp (by
          rw [show deSitterMeanRadius n 0 Kstar = deSitterMeanRadius n 1 Kstar by linarith,
            apply_deSitterSliceProfile_meanRadius hn hn Kstar hgt1.le])))
    · rw [hB, hypQuermass_geodesicBall hn le_rfl z hr.le,
        hypMeanRadius_geodesicBall hn (Nat.sub_le n 1) z hr.le]
  by_cases hln1 : l = n - 1
  · rwa [hln1]
  · have hwn1 := hyp_strictConvex_wn1_ineq (l := l) (by omega) (by omega) hK hconn
    have hmr_l := hypMeanRadius_le_iff (by omega) (Nat.sub_le n 1) hK hconn hl.le hwn1.1
    have hr_l := hypMeanRadius_pos_of_strictConvex hn hl.le hK hconn
    have hr_n := hypMeanRadius_pos_of_strictConvex hn le_rfl hK hconn
    have hmr_n1 := hypMeanRadius_le_iff hn le_rfl hK hconn (Nat.sub_le n 1) hpred.1
    have hprof : hypBallProfile n n (hypMeanRadius n l K) ≤ hypQuermass n n K := by
      rw [← apply_hypBallProfile_meanRadius hn le_rfl K
        (hypQuermass_pos_of_strictConvex hn le_rfl hK hconn).le]
      exact (strictMonoOn_hypBallProfile hn le_rfl).monotoneOn hr_l.le hr_n.le (hmr_l.trans hmr_n1)
    refine ⟨hprof, ⟨fun heq ↦ ?_, fun ⟨z, r, hr, hB⟩ ↦ ?_⟩⟩
    · have heq_n := (hypMeanRadius_eq_iff hn le_rfl hK hconn hl.le).mpr heq
      exact hpred.2.mp ((hypMeanRadius_eq_iff hn le_rfl hK hconn (Nat.sub_le n 1)).mp
        (le_antisymm hmr_n1 (heq_n ▸ hmr_l)))
    · rw [hB, hypQuermass_geodesicBall hn le_rfl z hr.le,
        hypMeanRadius_geodesicBall hn hl.le z hr.le]

/-- Unconditional strictly convex hyperbolic $W_2$–$W_1$ inequality in dimension $n = 2$
($\mathbb{H}^3$), specialized from `andrews_hu_li_hyp_wn`. -/
@[megatheorem_corollary] theorem hyp_strictConvex_w2_w1_dim_two
    {K : Set (HypAmbient 2)} (hK : IsHypStrictConvex K) (hconn : IsConnected (frontier K)) :
    hypBallProfile 2 2 (hypMeanRadius 2 1 K) ≤ hypQuermass 2 2 K ∧
      (hypQuermass 2 2 K = hypBallProfile 2 2 (hypMeanRadius 2 1 K) ↔ IsHypGeodesicBall K) :=
  andrews_hu_li_hyp_wn (n := 2) (l := 1) (by omega) (by omega) hK hconn

/-- Unconditional strictly convex hyperbolic $W_2$–$W_1$ inequality in dimension $n = 3$
($\mathbb{H}^4$), specialized from `hyp_strictConvex_wn1_ineq`. -/
@[megatheorem_corollary] theorem hyp_strictConvex_w2_w1_dim_three
    {K : Set (HypAmbient 3)} (hK : IsHypStrictConvex K) (hconn : IsConnected (frontier K)) :
    hypBallProfile 3 2 (hypMeanRadius 3 1 K) ≤ hypQuermass 3 2 K ∧
      (hypQuermass 3 2 K = hypBallProfile 3 2 (hypMeanRadius 3 1 K) ↔ IsHypGeodesicBall K) :=
  hyp_strictConvex_wn1_ineq (n := 3) (l := 1) (by omega) (by omega) hK hconn

@[megatheorem_corollary] lemma hyp_blaschkeSantalo_of_meanRadius {n k l : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ n)
    (hl : l ≤ n) {K : Set (HypAmbient n)} (hK : IsHypStrictConvex K)
    (hconn : IsConnected (frontier K))
    (horig : (HyperbolicSpace.origin : HypAmbient n) ∈ interior K)
    (hle : hypMeanRadius n k K ≤ hypMeanRadius n (n - l) K)
    (heq_iff : hypMeanRadius n k K = hypMeanRadius n (n - l) K ↔ IsHypGeodesicBall K) :
    1 ≤ (Real.cosh (hypMeanRadius n k K) / Real.sinh (hypMeanRadius n k K)) *
        Real.tanh (deSitterMeanRadius n l (hypDeSitterDual K)) ∧
      ((Real.cosh (hypMeanRadius n k K) / Real.sinh (hypMeanRadius n k K)) *
          Real.tanh (deSitterMeanRadius n l (hypDeSitterDual K)) = 1 ↔
        IsHypGeodesicBall K) := by
  have hid := coth_hypMeanRadius_mul_tanh_deSitterMeanRadius hn (Nat.sub_le n l) hK hconn horig
  rw [show n - (n - l) = l by omega] at hid
  have hrk_pos := hypMeanRadius_pos_of_strictConvex hn hk hK hconn
  have hrnl_pos := hypMeanRadius_pos_of_strictConvex hn (Nat.sub_le n l) hK hconn
  have hds_eq := (coth_mul_tanh_eq_one_iff' hrnl_pos).mp hid
  rw [← hds_eq]
  exact ⟨(coth_mul_tanh_one_le_iff hrk_pos).mpr hle,
    (coth_mul_tanh_eq_one_iff' hrk_pos).trans heq_iff⟩

/-- **Hyperbolic $h$-convex Blaschke–Santaló inequality ($k + l < n$)**: for $n \ge 1$,
$k + l < n$, and a closed, connected, smooth $h$-convex domain $K \subset \mathbb{H}^{n+1}$ with
$e_0 \in \mathrm{int}(K)$, $\coth\zeta_k(K)\,\tanh\zeta_l(K^*) \ge 1$, with equality iff $K$ is a
hyperbolic geodesic ball. -/
@[megatheorem_corollary] theorem hyp_hConvex_blaschkeSantalo_lt {n k l : ℕ} (hn : 1 ≤ n)
    (hkl : k + l < n) {K : Set (HypAmbient n)} (hK : IsHypHConvex K)
    (hconn : IsConnected (frontier K))
    (horig : (HyperbolicSpace.origin : HypAmbient n) ∈ interior K) :
    1 ≤ (Real.cosh (hypMeanRadius n k K) / Real.sinh (hypMeanRadius n k K)) *
        Real.tanh (deSitterMeanRadius n l (hypDeSitterDual K)) ∧
      ((Real.cosh (hypMeanRadius n k K) / Real.sinh (hypMeanRadius n k K)) *
          Real.tanh (deSitterMeanRadius n l (hypDeSitterDual K)) = 1 ↔
        IsHypGeodesicBall K) := by
  have hsc : IsHypStrictConvex K := ⟨hK.1, fun p hp i ↦ lt_of_lt_of_le zero_lt_one (hK.2 p hp i)⟩
  have haf := wang_xia_hu_li_wei_hyp_hconvex hn (show k < n - l by omega) (Nat.sub_le n l) hK hconn
  exact hyp_blaschkeSantalo_of_meanRadius hn (by omega) (by omega) hsc hconn horig
    (hypMeanRadius_le_iff hn (Nat.sub_le n l) hsc hconn (by omega) haf.1)
    ((hypMeanRadius_eq_iff hn (Nat.sub_le n l) hsc hconn (by omega)).trans haf.2)

/-- **Hyperbolic $h$-convex reverse Blaschke–Santaló inequality ($k + l > n$)**: for $n \ge 1$,
$k, l \le n$ with $k + l > n$, and a closed, connected, smooth $h$-convex domain
$K \subset \mathbb{H}^{n+1}$ with $e_0 \in \mathrm{int}(K)$,
$\coth\zeta_k(K)\,\tanh\zeta_l(K^*) \le 1$, with equality iff $K$ is a hyperbolic geodesic ball. -/
@[megatheorem_corollary] theorem hyp_hConvex_blaschkeSantalo_gt {n k l : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ n) (hl : l ≤ n) (hkl : n < k + l) {K : Set (HypAmbient n)} (hK : IsHypHConvex K)
    (hconn : IsConnected (frontier K))
    (horig : (HyperbolicSpace.origin : HypAmbient n) ∈ interior K) :
    (Real.cosh (hypMeanRadius n k K) / Real.sinh (hypMeanRadius n k K)) *
        Real.tanh (deSitterMeanRadius n l (hypDeSitterDual K)) ≤ 1 ∧
      ((Real.cosh (hypMeanRadius n k K) / Real.sinh (hypMeanRadius n k K)) *
          Real.tanh (deSitterMeanRadius n l (hypDeSitterDual K)) = 1 ↔
        IsHypGeodesicBall K) := by
  have hsc : IsHypStrictConvex K := ⟨hK.1, fun p hp i ↦ lt_of_lt_of_le zero_lt_one (hK.2 p hp i)⟩
  have hid := coth_hypMeanRadius_mul_tanh_deSitterMeanRadius hn (Nat.sub_le n l) hsc hconn horig
  rw [show n - (n - l) = l by omega] at hid
  have hrk_pos := hypMeanRadius_pos_of_strictConvex hn hk hsc hconn
  have hrnl_pos := hypMeanRadius_pos_of_strictConvex hn (Nat.sub_le n l) hsc hconn
  have hds_eq := (coth_mul_tanh_eq_one_iff' hrnl_pos).mp hid
  have haf := wang_xia_hu_li_wei_hyp_hconvex hn (show n - l < k by omega) hk hK hconn
  have hle := hypMeanRadius_le_iff hn hk hsc hconn (Nat.sub_le n l) haf.1
  have heq := (hypMeanRadius_eq_iff hn hk hsc hconn (Nat.sub_le n l)).trans haf.2
  rw [← hds_eq]
  exact ⟨(coth_mul_tanh_le_one_iff' hrk_pos).mpr hle,
    (coth_mul_tanh_eq_one_iff' hrk_pos).trans (eq_comm.trans heq)⟩

/-- **Hyperbolic strictly-convex Blaschke–Santaló inequality against $W_1(K^*)$**: for
$n \ge 2$, $0 \le l < n - 1$, and a closed, connected, smooth strictly convex domain
$K \subset \mathbb{H}^{n+1}$ with $e_0 \in \mathrm{int}(K)$,
$\coth\zeta_l(K)\,\tanh\zeta_1(K^*) \ge 1$, with equality iff $K$ is a geodesic ball. -/
@[megatheorem_corollary] theorem hyp_strictConvex_blaschkeSantalo_w1 {n l : ℕ} (hn : 2 ≤ n)
    (hl : l < n - 1) {K : Set (HypAmbient n)} (hK : IsHypStrictConvex K)
    (hconn : IsConnected (frontier K))
    (horig : (HyperbolicSpace.origin : HypAmbient n) ∈ interior K) :
    1 ≤ (Real.cosh (hypMeanRadius n l K) / Real.sinh (hypMeanRadius n l K)) *
        Real.tanh (deSitterMeanRadius n 1 (hypDeSitterDual K)) ∧
      ((Real.cosh (hypMeanRadius n l K) / Real.sinh (hypMeanRadius n l K)) *
          Real.tanh (deSitterMeanRadius n 1 (hypDeSitterDual K)) = 1 ↔
        IsHypGeodesicBall K) := by
  have hn1 : 1 ≤ n := by omega
  have haf := hyp_strictConvex_wn1_ineq hn hl hK hconn
  exact hyp_blaschkeSantalo_of_meanRadius hn1 (by omega) (by omega) hK hconn horig
    (hypMeanRadius_le_iff hn1 (Nat.sub_le n 1) hK hconn (by omega) haf.1)
    ((hypMeanRadius_eq_iff hn1 (Nat.sub_le n 1) hK hconn (by omega)).trans haf.2)

/-- **Hyperbolic strictly-convex Blaschke–Santaló inequality against $W_0(K^*)$ (including
Gao–Hug–Schneider at $k = 0$)**: for $n \ge 2$, $0 \le k < n$, and a closed, connected, smooth
strictly convex domain $K \subset \mathbb{H}^{n+1}$ with $e_0 \in \mathrm{int}(K)$,
$\coth\zeta_k(K)\,\tanh\zeta_0(K^*) \ge 1$, with equality iff $K$ is a geodesic ball. -/
@[megatheorem_corollary] theorem hyp_strictConvex_blaschkeSantalo_w0 {n k : ℕ} (hn : 2 ≤ n)
    (hk : k < n) {K : Set (HypAmbient n)} (hK : IsHypStrictConvex K)
    (hconn : IsConnected (frontier K))
    (horig : (HyperbolicSpace.origin : HypAmbient n) ∈ interior K) :
    1 ≤ (Real.cosh (hypMeanRadius n k K) / Real.sinh (hypMeanRadius n k K)) *
        Real.tanh (deSitterMeanRadius n 0 (hypDeSitterDual K)) ∧
      ((Real.cosh (hypMeanRadius n k K) / Real.sinh (hypMeanRadius n k K)) *
          Real.tanh (deSitterMeanRadius n 0 (hypDeSitterDual K)) = 1 ↔
        IsHypGeodesicBall K) := by
  have haf := andrews_hu_li_hyp_wn hn hk hK hconn
  have hn : 1 ≤ n := by omega
  simpa using hyp_blaschkeSantalo_of_meanRadius hn hk.le (Nat.zero_le n) hK hconn horig
    (hypMeanRadius_le_iff hn le_rfl hK hconn hk.le haf.1)
    ((hypMeanRadius_eq_iff hn le_rfl hK hconn hk.le).trans haf.2)

end HyperbolicAFAndBlaschkeSantalo

/-! ### 3. De Sitter Quermassintegral Inequalities -/

section DeSitterInequalities

@[megatheorem_corollary] lemma isHypStarshaped_deSitterHypDual {n : ℕ} (hn : 1 ≤ n)
    {K' : Set (DeSitterAmbient n)} (hK' : IsDeSitterStrictConvex K') :
    IsHypStarshaped (deSitterHypDual K') := by
  rcases deSitterHypDual_duality hn hK' with ⟨hK, hconn, horig, hdual, _⟩
  refine ⟨hK.1, HyperbolicSpace.origin, horig, ?_, ?_⟩
  · intro p hp r hr
    rcases mem_hyperbolicGeodesicSegment.mp hr with ⟨a, b, ha, hb, hreq⟩
    intro y hy
    have h0y := (mem_deSitterHypDual_iff.mp (interior_subset horig)) y hy
    have hpy := (mem_deSitterHypDual_iff.mp hp) y hy
    rw [hreq, TauCeti.lorentzForm_apply]
    rw [TauCeti.lorentzForm_apply] at h0y hpy
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, inner_add_left,
      real_inner_smul_left, smul_eq_mul]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha h0y, mul_nonpos_of_nonneg_of_nonpos hb hpy]
  · intro p hp
    rcases (hypDeSitterDual_duality hn hK hconn horig).2.2.2 p hp with ⟨θ, hpt, _⟩
    rw [hdual] at hpt
    rw [← hpt, HyperbolicSpace.coe_toHyperboloid_origin, deSitterCoordPt_def,
      TauCeti.lorentzForm_apply]
    simp only [inner_zero_left, one_mul, zero_sub, neg_lt_zero, Real.sinh_pos_iff]
    rcases isSmoothDeSitterDomain_iff.mp hK'.1 with ⟨ρ, hρ, rfl⟩
    have hpos := (isSmoothDeSitterGraph_iff.mp hρ).2
    rw [deSitterRadialHeight_coordSlab (fun ψ ↦ (hpos ψ).1.le) θ]
    exact (hpos θ).1

@[megatheorem_corollary] lemma deSitter_strict_quermass_of_hyp {n k l : ℕ}
    (hn : 1 ≤ n) (hl : l ≤ n)
    (hk : k ≤ n) {K' : Set (DeSitterAmbient n)} (hK' : IsDeSitterStrictConvex K')
    (hle_hyp : hypMeanRadius n (n - k) (deSitterHypDual K') ≤
      hypMeanRadius n (n - l) (deSitterHypDual K'))
    (heq_hyp : hypMeanRadius n (n - k) (deSitterHypDual K') =
      hypMeanRadius n (n - l) (deSitterHypDual K') ↔ IsHypGeodesicBall (deSitterHypDual K')) :
    deSitterQuermass n k K' ≤ deSitterSliceProfile n k (deSitterMeanRadius n l K') ∧
      (deSitterQuermass n k K' = deSitterSliceProfile n k (deSitterMeanRadius n l K') ↔
        IsIsometricDeSitterSlice K') := by
  rcases deSitterHypDual_duality hn hK' with ⟨hK, hconn, _, _, _⟩
  have hslice_iff := deSitterHypDual_geodesicBall_iff hn hK'
  have hid_k := coth_deSitterMeanRadius_mul_tanh_hypDual hn (Nat.sub_le n k) hK'
  have hid_l := coth_deSitterMeanRadius_mul_tanh_hypDual hn (Nat.sub_le n l) hK'
  rw [show n - (n - k) = k by omega] at hid_k
  rw [show n - (n - l) = l by omega] at hid_l
  have hrs_k := deSitterMeanRadius_gt_zero_of_strictConvex hn hk hK'
  have hrs_l := deSitterMeanRadius_gt_zero_of_strictConvex hn hl hK'
  have hr_k := hypMeanRadius_pos_of_strictConvex hn (Nat.sub_le n k) hK hconn
  have hr_l := hypMeanRadius_pos_of_strictConvex hn (Nat.sub_le n l) hK hconn
  have heq_k := (coth_mul_tanh_eq_one_iff' hr_k).mp hid_k
  have heq_l := (coth_mul_tanh_eq_one_iff' hr_l).mp hid_l
  have hgt_k := deSitterQuermass_gt_zero_limit_of_strictConvex hn (Nat.sub_le n k) hK'
  rw [show n - (n - k) = k by omega, deSitterZeroLimit_eq_profile hn hk] at hgt_k
  have hprof : deSitterQuermass n k K' ≤ deSitterSliceProfile n k (deSitterMeanRadius n l K') := by
    rw [← apply_deSitterSliceProfile_meanRadius hn hk K' hgt_k.le]
    exact (strictMonoOn_deSitterSliceProfile hn hk).monotoneOn hrs_k.le hrs_l.le (by linarith)
  refine ⟨hprof, ⟨fun heq ↦ ?_, fun hslice ↦ ?_⟩⟩
  · rw [← apply_deSitterSliceProfile_meanRadius hn hk K' hgt_k.le] at heq
    have hrs_eq := (strictMonoOn_deSitterSliceProfile hn hk).injOn hrs_k.le hrs_l.le heq
    exact hslice_iff.mp (heq_hyp.mp (by linarith))
  · have hmr_eq := heq_hyp.mpr (hslice_iff.mpr hslice)
    rw [show deSitterMeanRadius n l K' = deSitterMeanRadius n k K' by linarith,
      apply_deSitterSliceProfile_meanRadius hn hk K' hgt_k.le]

/-- **De Sitter quermassintegral inequality under $0 < \kappa_i \le 1$**: for $n \ge 1$,
$0 \le l < k \le n$, and every smooth bounded spacelike domain
$K' \subset \overline{\mathbb{S}_+^{n,1}}$ satisfying $0 < \kappa_i \le 1$,
$W_k(K') \le f_k(\zeta_l(K'))$, with equality iff $\partial^+ K'$ is isometric to a slice. -/
@[megatheorem_corollary] theorem deSitter_subUnitConvex_quermass_ineq {n l k : ℕ} (hn : 1 ≤ n)
    (hlk : l < k) (hkn : k ≤ n) {K' : Set (DeSitterAmbient n)} (hK' : IsDeSitterSubUnitConvex K') :
    deSitterQuermass n k K' ≤ deSitterSliceProfile n k (deSitterMeanRadius n l K') ∧
      (deSitterQuermass n k K' = deSitterSliceProfile n k (deSitterMeanRadius n l K') ↔
        IsIsometricDeSitterSlice K') := by
  have hsc : IsDeSitterStrictConvex K' := ⟨hK'.1, fun θ i ↦ (hK'.2 θ i).1⟩
  rcases deSitterHypDual_duality hn hsc with ⟨hK, hconn, _, _, _⟩
  have hhconv := isHypHConvex_deSitterHypDual_of_subUnitConvex hn hK'
  have haf := wang_xia_hu_li_wei_hyp_hconvex hn (show n - k < n - l by omega)
    (Nat.sub_le n l) hhconv hconn
  exact deSitter_strict_quermass_of_hyp hn (by omega) hkn hsc
    (hypMeanRadius_le_iff hn (Nat.sub_le n l) hK hconn (Nat.sub_le n k) haf.1)
    ((hypMeanRadius_eq_iff hn (Nat.sub_le n l) hK hconn (Nat.sub_le n k)).trans haf.2)

/-- **De Sitter strictly-convex quermassintegral inequality ($W_k \le f_k(\zeta_1)$, $k > 1$)**:
for $n \ge 1$, $1 < k \le n$, and every smooth bounded spacelike strictly convex domain
$K' \subset \overline{\mathbb{S}_+^{n,1}}$, $W_k(K') \le f_k(\zeta_1(K'))$, with equality iff
$\partial^+ K'$ is isometric to a coordinate slice. -/
@[megatheorem_corollary] theorem deSitter_strictConvex_quermass_wk_w1 {n k : ℕ} (hn : 1 ≤ n)
    (hk1 : 1 < k) (hkn : k ≤ n) {K' : Set (DeSitterAmbient n)}
    (hK' : IsDeSitterStrictConvex K') :
    deSitterQuermass n k K' ≤ deSitterSliceProfile n k (deSitterMeanRadius n 1 K') ∧
      (deSitterQuermass n k K' = deSitterSliceProfile n k (deSitterMeanRadius n 1 K') ↔
        IsIsometricDeSitterSlice K') := by
  have hn2 : 2 ≤ n := by omega
  rcases deSitterHypDual_duality hn hK' with ⟨hK, hconn, _, _, _⟩
  have haf := hyp_strictConvex_wn1_ineq hn2 (show n - k < n - 1 by omega) hK hconn
  exact deSitter_strict_quermass_of_hyp hn (by omega) hkn hK'
    (hypMeanRadius_le_iff hn (Nat.sub_le n 1) hK hconn (Nat.sub_le n k) haf.1)
    ((hypMeanRadius_eq_iff hn (Nat.sub_le n 1) hK hconn (Nat.sub_le n k)).trans haf.2)

/-- Unconditional strictly convex de Sitter $W_1$–$W_0$ inequality in dimension $n = 2$
($\overline{\mathbb{S}_+^{2,1}}$), specialized from `lambert_scheuer_deSitter_w1_w0`. -/
@[megatheorem_corollary] theorem deSitter_strictConvex_quermass_wn1_wn2_dim_two
    {K' : Set (DeSitterAmbient 2)} (hK' : IsDeSitterStrictConvex K') :
    deSitterQuermass 2 1 K' ≤ deSitterSliceProfile 2 1 (deSitterMeanRadius 2 0 K') ∧
      (deSitterQuermass 2 1 K' = deSitterSliceProfile 2 1 (deSitterMeanRadius 2 0 K') ↔
        IsIsometricDeSitterSlice K') :=
  lambert_scheuer_deSitter_w1_w0 (n := 2) (by omega) hK'.1

/-- Unconditional strictly convex de Sitter $W_2$–$W_1$ inequality in dimension $n = 3$
($\overline{\mathbb{S}_+^{3,1}}$), specialized from `deSitter_strictConvex_quermass_wk_w1`. -/
@[megatheorem_corollary] theorem deSitter_strictConvex_quermass_wn1_wn2_dim_three
    {K' : Set (DeSitterAmbient 3)} (hK' : IsDeSitterStrictConvex K') :
    deSitterQuermass 3 2 K' ≤ deSitterSliceProfile 3 2 (deSitterMeanRadius 3 1 K') ∧
      (deSitterQuermass 3 2 K' = deSitterSliceProfile 3 2 (deSitterMeanRadius 3 1 K') ↔
        IsIsometricDeSitterSlice K') :=
  deSitter_strictConvex_quermass_wk_w1 (n := 3) (k := 2) (by omega) (by omega) (by omega) hK'

/-- **De Sitter strictly-convex $W_{n-1}$–$W_{n-3}$ inequality**: for $n \ge 3$ and every smooth
bounded spacelike strictly convex domain $K' \subset \overline{\mathbb{S}_+^{n,1}}$,
$W_{n-1}(K') \le f_{n-1}(\zeta_{n-3}(K'))$, with equality iff $\partial^+ K'$ is isometric to a
coordinate slice. -/
@[megatheorem_corollary] theorem deSitter_strictConvex_quermass_wn1_wn3 {n : ℕ} (hn : 3 ≤ n)
    {K' : Set (DeSitterAmbient n)} (hK' : IsDeSitterStrictConvex K') :
    deSitterQuermass n (n - 1) K' ≤
        deSitterSliceProfile n (n - 1) (deSitterMeanRadius n (n - 3) K') ∧
      (deSitterQuermass n (n - 1) K' =
          deSitterSliceProfile n (n - 1) (deSitterMeanRadius n (n - 3) K') ↔
        IsIsometricDeSitterSlice K') := by
  have hn1 : 1 ≤ n := by omega
  rcases deSitterHypDual_duality hn1 hK' with ⟨hK, hconn, _, _, _⟩
  have hm2 : IsHypMConvex 2 (deSitterHypDual K') := ⟨hK.1, fun p hp i _ hi ↦
    normElemSymm_pos (hi.trans (by omega : 2 ≤ n)) (hK.2 p hp)⟩
  have haf := li_wei_xiong_hyp_w3 hn hm2 (isHypStarshaped_deSitterHypDual hn1 hK') hconn
  have hle := hypMeanRadius_le_iff hn1 hn hK hconn hn1 haf.1
  have heq := (hypMeanRadius_eq_iff hn1 hn hK hconn hn1).trans haf.2
  rw [← show n - (n - 1) = 1 by omega, ← show n - (n - 3) = 3 by omega] at hle heq
  exact deSitter_strict_quermass_of_hyp hn1 (by omega) (Nat.sub_le n 1) hK' hle heq

end DeSitterInequalities

/-! ### 4. Standard-Axiom Geodesic-Ball Base Cases and Non-Vacuity Witnesses -/

/-- Every hyperbolic geodesic ball `hypGeodesicBall z r` of positive radius is $h$-convex
($\kappa_i = \coth r > 1$), proved under standard Lean axioms. -/
theorem isHypHConvex_geodesicBall {n : ℕ} (z : HypAmbient n) {r : ℝ} (hr : 0 < r) :
    IsHypHConvex (hypGeodesicBall z r) :=
  ⟨(isHypStrictConvex_geodesicBall z hr).1, fun p hp i ↦ by
    rw [hypPrincipalCurvatures_geodesicBall z hr hp i]
    exact (one_le_div (Real.sinh_pos_iff.mpr hr)).mpr (Real.sinh_lt_cosh r).le⟩

/-- **Hyperbolic Alexandrov–Fenchel base case (standard Lean axioms)**: every hyperbolic geodesic
ball achieves equality $W_k(B_r(z)) = f_k(\zeta_l(B_r(z)))$ for all $0 \le l, k \le n$. -/
theorem hypQuermass_geodesicBall_eq_profile {n l k : ℕ} (hn : 1 ≤ n) (hl : l ≤ n) (hk : k ≤ n)
    (z : HypAmbient n) {r : ℝ} (hr : 0 < r) :
    hypQuermass n k (hypGeodesicBall z r) =
        hypBallProfile n k (hypMeanRadius n l (hypGeodesicBall z r)) ∧
      IsHypGeodesicBall (hypGeodesicBall z r) :=
  ⟨by rw [hypQuermass_geodesicBall hn hk z hr.le, hypMeanRadius_geodesicBall hn hl z hr.le],
    ⟨z, r, hr, rfl⟩⟩

/-- **Spherical Alexandrov–Fenchel base case (standard Lean axioms)**: every spherical geodesic
ball of radius $r \in (0, \pi / 2)$ achieves equality $W_k(B_r(z)) = f_k(\zeta_l(B_r(z)))$. -/
theorem sphereQuermass_geodesicBall_eq_profile {n l k : ℕ} (hn : 1 ≤ n) (hl : l ≤ n) (hk : k ≤ n)
    (z : SphereAmbient n) {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi / 2) :
    sphereQuermass n k (sphereGeodesicBall z r) =
        sphereBallProfile n k (sphereMeanRadius n l (sphereGeodesicBall z r)) ∧
      IsSphereGeodesicBall (sphereGeodesicBall z r) :=
  ⟨by rw [sphereQuermass_geodesicBall hn hk z hr0.le hrpi,
        sphereMeanRadius_geodesicBall hn hl z hr0.le hrpi],
    ⟨z, r, hr0, hrpi, rfl⟩⟩

-- Joint-hypothesis non-vacuity witnesses under standard Lean axioms on `B_1(e_0) ⊂ ℍ^{n+1}`.
example {n : ℕ} (hn : 2 ≤ n) :
    IsHypHConvex (hypGeodesicBall (HyperbolicSpace.origin : HypAmbient n) 1) ∧
      IsConnected (frontier (hypGeodesicBall (HyperbolicSpace.origin : HypAmbient n) 1)) ∧
      IsHypStrictConvex (hypGeodesicBall (HyperbolicSpace.origin : HypAmbient 2) 1) ∧
      IsConnected (frontier (hypGeodesicBall (HyperbolicSpace.origin : HypAmbient 2) 1)) ∧
      IsHypStrictConvex (hypGeodesicBall (HyperbolicSpace.origin : HypAmbient 3) 1) ∧
      IsConnected (frontier (hypGeodesicBall (HyperbolicSpace.origin : HypAmbient 3) 1)) :=
  ⟨isHypHConvex_geodesicBall _ zero_lt_one,
    isConnected_frontier_hypGeodesicBall (by omega) _ zero_lt_one,
    isHypStrictConvex_geodesicBall _ zero_lt_one,
    isConnected_frontier_hypGeodesicBall (by omega) _ zero_lt_one,
    isHypStrictConvex_geodesicBall _ zero_lt_one,
    isConnected_frontier_hypGeodesicBall (by omega) _ zero_lt_one⟩

end PaperLib.SpaceForm
