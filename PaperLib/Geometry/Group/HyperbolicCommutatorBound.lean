module

public import PaperLib.Geometry.Group.Acylindrical
public import PaperLib.Topology.MetricSpace.GromovHyperbolic

import PaperLib.Geometry.Group.HyperbolicBoundaryAction
import PaperLib.Geometry.Metric.HyperbolicIsometry

/-!
# Hyperbolic Interior Orbit Preservation and Commutator Displacement Bound

This module establishes metric estimates for isometric group actions on $\delta$-hyperbolic
pseudometric spaces along interior points lying near a geodesic segment between two endpoints
$x, y \in X$.

In particular, we prove:
- Quantitative distance and Gromov-product transfer bounds for points with controlled Gromov
  products relative to $x$ and $y$ (`PaperLib.Metric`).
- Gromov-product preservation, inverse-endpoint bounds, and loxodromicity/orientation criteria
  for an isometry moving an interior point by more than $6\alpha + 10\delta$ while moving
  endpoints by at most $d$.
- Quasi-geodesic orbit chain Gromov-product bounds and upper bounds on orbit power displacements
  in terms of the stable translation length.
- Uniform forward-shift transfer and opposite-step Gromov-product bounds along interior points.
- Interior orbit preservation under negative powers of a loxodromic isometry.
- The commutator displacement bound: if two oriented loxodromic isometries $\tau_0, \gamma_0$
  move $x, y$ by at most $d$ and translate interior points forward along the segment from $x$ to
  $y$, then the commutator $[\tau_0, \gamma_0] = \tau_0 \gamma_0 \tau_0^{-1} \gamma_0^{-1}$
  moves every point $\gamma_0^{-j} \cdot z$ ($0 \le j \le m$) by at most
  $262\delta + 60\alpha$.

## Main declarations

- `PaperLib.Metric.dist_le_of_gromovProduct_le`
- `PaperLib.Metric.dist_le_of_gromovProduct_le_of_le`
- `PaperLib.Metric.gromovProduct_between_transfer`
- `PaperLib.MulAction.gromovProduct_smul_le`
- `PaperLib.MulAction.dist_inv_smul_endpoint_le`
- `PaperLib.MulAction.orient_and_isLoxodromic_of_move`
- `PaperLib.MulAction.orbit_chain_gromovProduct_le`
- `PaperLib.MulAction.dist_pow_le_mul_stableTranslationLength`
- `PaperLib.MulAction.dist_inv_pow_le_mul_stableTranslationLength`
- `PaperLib.MulAction.dist_smul_endpoint_gt_of_shift`
- `PaperLib.MulAction.dist_smul_endpoint_ge_of_shift_of_dist_gt`
- `PaperLib.MulAction.gromovProduct_inv_smul_self_smul_le`
- `PaperLib.MulAction.interior_orbit_stay_near`
- `PaperLib.MulAction.commutator_disp_le`

## Axioms

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace PaperLib

namespace Metric

/-- In a $\delta$-hyperbolic space, if two points $u, v$ have Gromov products at most $\alpha$ and
$\beta$ relative to $x, y$, then
$\mathrm{dist}(u, v) \le |\mathrm{dist}(x, u) - \mathrm{dist}(x, v)| + 2\max(\alpha, \beta) +
2\delta$. -/
theorem dist_le_of_gromovProduct_le {X : Type*} [PseudoMetricSpace X] {δ α β : ℝ}
    (hδ : _root_.Metric.IsGromovHyperbolicWith δ X) {x y u v : X}
    (hu : _root_.Metric.gromovProduct u x y ≤ α)
    (hv : _root_.Metric.gromovProduct v x y ≤ β) :
    dist u v ≤ |dist x u - dist x v| + 2 * max α β + 2 * δ := by
  have h4 := hδ.dist_add_dist_le x y u v
  rw [_root_.Metric.gromovProduct_eq, dist_comm u x] at hu
  rw [_root_.Metric.gromovProduct_eq, dist_comm v x] at hv
  rw [dist_comm y v, dist_comm y u] at h4
  rcases le_max_iff.mp (sub_le_iff_le_add.mpr h4) with h | h
  · have hsub : dist u v ≤ dist x u - dist x v + 2 * β + 2 * δ := by linarith
    have hab : dist x u - dist x v ≤ |dist x u - dist x v| := le_abs_self _
    linarith [le_max_right α β]
  · have hsub : dist u v ≤ dist x v - dist x u + 2 * α + 2 * δ := by linarith
    have hab : dist x v - dist x u ≤ |dist x u - dist x v| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith [le_max_left α β]

/-- In a $\delta$-hyperbolic space, if two points $u, v$ have small Gromov products relative to
$x, y$ with $\mathrm{dist}(x, u) \le \mathrm{dist}(x, v)$ and
$\mathrm{dist}(u, v) > 2\beta + 2\delta$, then
$\mathrm{dist}(u, v) \le \mathrm{dist}(x, v) - \mathrm{dist}(x, u) + 2\alpha + 2\delta$. -/
theorem dist_le_of_gromovProduct_le_of_le {X : Type*} [PseudoMetricSpace X] {δ α β : ℝ}
    (hδ : _root_.Metric.IsGromovHyperbolicWith δ X) {x y u v : X}
    (hu : _root_.Metric.gromovProduct u x y ≤ α)
    (hv : _root_.Metric.gromovProduct v x y ≤ β)
    (hle : dist x u ≤ dist x v) (hbig : 2 * β + 2 * δ < dist u v) :
    dist u v ≤ dist x v - dist x u + 2 * α + 2 * δ := by
  have h4 := hδ.dist_add_dist_le x y u v
  rw [_root_.Metric.gromovProduct_eq, dist_comm u x] at hu
  rw [_root_.Metric.gromovProduct_eq, dist_comm v x] at hv
  rw [dist_comm y v, dist_comm y u] at h4
  rcases le_max_iff.mp (sub_le_iff_le_add.mpr h4) with h | h
  · exfalso; linarith
  · linarith

/-- Gromov-product transfer across segments in a $\delta$-hyperbolic space: if
$(u \mid v)_w \le A$, $(x \mid y)_u \le B$, and $(x \mid y)_v \le C$, then
$(x \mid y)_w \le A + \max(B, C) + 2\delta$. -/
theorem gromovProduct_between_transfer {X : Type*} [PseudoMetricSpace X] {δ A B C : ℝ}
    (hδ : _root_.Metric.IsGromovHyperbolicWith δ X) {x y u v w : X}
    (hw : _root_.Metric.gromovProduct w u v ≤ A)
    (hu : _root_.Metric.gromovProduct u x y ≤ B)
    (hv : _root_.Metric.gromovProduct v x y ≤ C) :
    _root_.Metric.gromovProduct w x y ≤ A + max B C + 2 * δ := by
  have hB_nn : 0 ≤ B := (_root_.Metric.gromovProduct_nonneg u x y).trans hu
  have hM_nn : 0 ≤ max B C := hB_nn.trans (le_max_left B C)
  have hA_nn : 0 ≤ A := (_root_.Metric.gromovProduct_nonneg w u v).trans hw
  by_contra! hgt
  have h_pt : ∀ {p : X} {P : ℝ}, _root_.Metric.gromovProduct p x y ≤ P → P ≤ max B C →
      A + δ < _root_.Metric.gromovProduct w x p ∧
        A + δ < _root_.Metric.gromovProduct w y p := by
    intro p P hp hPM
    have hdiff : 2 * A + 4 * δ < (dist w x - dist p x) + (dist w y - dist p y) := by
      rw [_root_.Metric.gromovProduct_eq] at hp hgt; linarith
    have hbranch : A + 2 * δ < dist w x - dist p x ∨ A + 2 * δ < dist w y - dist p y := by
      by_contra! hno; linarith [hno.1, hno.2]
    have hwp : A + 2 * δ < dist w p := by
      have htri1 := dist_triangle w p x; have htri2 := dist_triangle w p y
      rcases hbranch with h | h <;> linarith
    have hmin_x : A + 2 * δ < _root_.Metric.gromovProduct w x y := by linarith
    rcases hbranch with hx | hy
    · have hwxp : A + 2 * δ < _root_.Metric.gromovProduct w x p := by
        rw [_root_.Metric.gromovProduct_eq, dist_comm x p]; linarith
      have h1 := hδ.le_gromovProduct w y x p
      rw [_root_.Metric.gromovProduct_comm w y x] at h1
      have hwyp : A + δ < _root_.Metric.gromovProduct w y p := by
        by_contra! hle; linarith [lt_min hmin_x hwxp]
      exact ⟨by linarith [hδ.nonneg], hwyp⟩
    · have hwyp : A + 2 * δ < _root_.Metric.gromovProduct w y p := by
        rw [_root_.Metric.gromovProduct_eq, dist_comm y p]; linarith
      have h1 := hδ.le_gromovProduct w x y p
      have hwxp : A + δ < _root_.Metric.gromovProduct w x p := by
        by_contra! hle; linarith [lt_min hmin_x hwyp]
      exact ⟨hwxp, by linarith [hδ.nonneg]⟩
  have hwu := h_pt hu (le_max_left B C); have hwv := h_pt hv (le_max_right B C)
  have htri := hδ.le_gromovProduct w u x v
  rw [_root_.Metric.gromovProduct_comm w u x] at htri
  linarith [lt_min hwu.1 hwv.1]

end Metric

namespace MulAction

open _root_.MulAction

private lemma dist_inv_smul_self_le {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] {d : ℝ} {x : X} {g : Γ}
    (hx : dist (g • x) x ≤ d) : dist (g⁻¹ • x) x ≤ d := by
  have h : dist (g⁻¹ • x) x = dist (g • x) x := by
    rw [← dist_smul g (g⁻¹ • x) x, smul_inv_smul, dist_comm]
  linarith

private lemma dist_inv_pow_smul_ge {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] {d : ℝ} {x : X} {g : Γ}
    (hg : dist (g • x) x ≤ d) (n : ℕ) (w : X) :
    dist x ((g⁻¹ ^ n) • w) ≥ dist x w - (n : ℝ) * d := by
  have hg_inv : dist x (g⁻¹ • x) ≤ d := by rw [dist_comm]; exact dist_inv_smul_self_le hg
  have hpow : dist x ((g⁻¹ ^ n) • x) ≤ (n : ℝ) * d := by
    induction n with
    | zero => simp
    | succ n ihn =>
      have heq : (g⁻¹ ^ (n + 1)) • x = g⁻¹ • ((g⁻¹ ^ n) • x) := by rw [← mul_smul, ← pow_succ']
      have htri := dist_triangle x (g⁻¹ • x) ((g⁻¹ ^ (n + 1)) • x)
      rw [heq, dist_smul] at htri; rw [heq]; push_cast; linarith
  have htri := dist_triangle ((g⁻¹ ^ n) • x) x ((g⁻¹ ^ n) • w)
  rw [dist_smul, dist_comm ((g⁻¹ ^ n) • x) x] at htri; linarith

private lemma gromovProduct_smul_of_sum_gt {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] {δ d α : ℝ}
    (hδ : _root_.Metric.IsGromovHyperbolicWith δ X) {x y w : X} {g : Γ}
    (hx : dist (g • x) x ≤ d) (hy : dist (g • y) y ≤ d)
    (hw : _root_.Metric.gromovProduct w x y ≤ α)
    (hsum_x : 2 * α + 4 * δ < dist x w + dist x (g • w) - d)
    (hsum_y : 2 * α + 2 * δ < dist w y + dist (g • w) y - d) :
    _root_.Metric.gromovProduct (g • w) x y ≤ α + 2 * δ := by
  have hgx : α + 2 * δ < _root_.Metric.gromovProduct (g • w) (g • x) x := by
    rw [_root_.Metric.gromovProduct_eq, dist_smul g w x, dist_comm (g • w) x, dist_comm w x]
    linarith
  have hgy : α + δ < _root_.Metric.gromovProduct (g • w) y (g • y) := by
    rw [_root_.Metric.gromovProduct_eq, dist_smul g w y, dist_comm y (g • y)]; linarith
  have hiso_gp : _root_.Metric.gromovProduct (g • w) (g • x) (g • y) =
      _root_.Metric.gromovProduct w x y := by
    simp only [_root_.Metric.gromovProduct_eq, dist_smul]
  by_contra! hgt
  have h1 := hδ.le_gromovProduct (g • w) (g • x) x y
  have h2 := hδ.le_gromovProduct (g • w) (g • x) y (g • y)
  have hm1 : α + δ < _root_.Metric.gromovProduct (g • w) (g • x) y := by linarith [lt_min hgx hgt]
  have hm2 : α < _root_.Metric.gromovProduct (g • w) (g • x) (g • y) := by linarith [lt_min hm1 hgy]
  linarith

/-- Preservation of small Gromov product relative to endpoints $x, y$ under an isometry $g$
moving $x, y$ by at most $d$, provided $z$ is at distance $> d + \alpha + 2\delta$ from both
$x$ and $y$. -/
theorem gromovProduct_smul_le {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] {δ d α : ℝ}
    (hδ : _root_.Metric.IsGromovHyperbolicWith δ X) {x y z : X} {g : Γ}
    (hx : dist (g • x) x ≤ d) (hy : dist (g • y) y ≤ d)
    (hz : _root_.Metric.gromovProduct z x y ≤ α)
    (hxz : d + α + 2 * δ < dist x z) (hzy : d + α + 2 * δ < dist z y) :
    _root_.Metric.gromovProduct (g • z) x y ≤ α + 2 * δ := by
  have htx := dist_triangle (g • x) x (g • z)
  have hty := dist_triangle (g • y) y (g • z)
  rw [dist_smul g x z] at htx; rw [dist_smul g y z, dist_comm y z, dist_comm y (g • z)] at hty
  exact gromovProduct_smul_of_sum_gt hδ hx hy hz (by linarith) (by linarith [hδ.nonneg])

/-- Inverse-endpoint contraction bound: if $g$ moves $x$ by at most $d$, keeps $z$ and $g \cdot z$
near $[x, y]$, and shifts $z$ forward away from $x$ by more than $2\alpha + 4\delta$, then $g^{-1}$
pulls $z$ back toward $x$ by at least $\mathrm{dist}(z, g \cdot z) - 2\alpha - 4\delta$. -/
theorem dist_inv_smul_endpoint_le {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] {δ d α : ℝ}
    (hδ : _root_.Metric.IsGromovHyperbolicWith δ X) {x y z : X} {g : Γ}
    (hx : dist (g • x) x ≤ d) (hz : _root_.Metric.gromovProduct z x y ≤ α)
    (hgz : _root_.Metric.gromovProduct (g • z) x y ≤ α + 2 * δ)
    (hxz : d + 2 * δ + α < dist x z)
    (hfwd : dist x z + 2 * α + 4 * δ < dist x (g • z)) :
    dist x (g⁻¹ • z) ≤ dist x z - dist z (g • z) + 2 * α + 4 * δ := by
  have hα_nn : 0 ≤ α := (_root_.Metric.gromovProduct_nonneg z x y).trans hz
  have hfwd_dist : dist z (g • z) ≤ dist x (g • z) - dist x z + 2 * α + 2 * δ := by
    have h4 := hδ.dist_add_dist_le x y z (g • z)
    have htri := dist_triangle x z (g • z)
    have hz' := hz; have hgz' := hgz
    rw [_root_.Metric.gromovProduct_eq, dist_comm z x] at hz'
    rw [_root_.Metric.gromovProduct_eq, dist_comm (g • z) x] at hgz'
    rw [dist_comm y (g • z), dist_comm y z] at h4
    rcases le_max_iff.mp (sub_le_iff_le_add.mpr h4) with h | h
    · exfalso; linarith [hδ.nonneg]
    · linarith
  have hdz_ub : dist z (g • z) ≤ d + 2 * α + 2 * δ := by
    have htri := dist_triangle x (g • x) (g • z)
    rw [dist_smul, dist_comm x (g • x)] at htri; linarith
  have hgxx : dist z (g • z) - α - δ ≤ _root_.Metric.gromovProduct (g • z) (g • x) x := by
    rw [_root_.Metric.gromovProduct_eq, dist_comm (g • z) x, dist_smul g z x, dist_comm z x]
    linarith [hδ.nonneg]
  have hxz_gp : dist z (g • z) - α - δ ≤ _root_.Metric.gromovProduct (g • z) x z := by
    rw [_root_.Metric.gromovProduct_eq, dist_comm (g • z) x, dist_comm (g • z) z]; linarith
  have htri := hδ.le_gromovProduct (g • z) (g • x) x z
  have hmin : dist z (g • z) - α - 2 * δ ≤ _root_.Metric.gromovProduct (g • z) (g • x) z := by
    linarith [le_min hgxx hxz_gp]
  have hiso : dist (g • x) z = dist x (g⁻¹ • z) := by
    rw [← dist_smul g x (g⁻¹ • z), smul_inv_smul]
  rw [_root_.Metric.gromovProduct_eq, dist_smul g z x, dist_comm z x, dist_comm (g • z) z,
    hiso] at hmin
  linarith

private lemma stableTranslationLength_ge_of_dist_sq_gt {Γ X : Type*} [Group Γ]
    [PseudoMetricSpace X] [MulAction Γ X] [IsIsometricSMul Γ X] {δ : ℝ}
    (hδ : _root_.Metric.IsGromovHyperbolicWith δ X) (x z : X) (g : Γ)
    (hgt : dist z ((g ^ 2) • z) > dist z (g • z) + 2 * δ) :
    stableTranslationLength x g ≥ dist z ((g ^ 2) • z) - dist z (g • z) - 2 * δ := by
  let e : X ≃ᵢ X := ⟨_root_.MulAction.toPerm g, isometry_smul X g⟩
  have he_apply : ∀ w : X, e w = g • w := fun _ ↦ rfl
  have hpow : ∀ n : ℕ, (e ^ n) z = (g ^ n) • z := by
    intro n
    induction n with
    | zero => simp [pow_zero]
    | succ n ih =>
      rw [pow_succ', IsometryEquiv.mul_apply, he_apply, ih, pow_succ', mul_smul]
  have heq : _root_.Metric.isometryStableTranslationLength e z =
      stableTranslationLength z g := by
    simp only [_root_.Metric.isometryStableTranslationLength_def, stableTranslationLength_def, hpow]
  have hgt' : dist z ((e ^ 2) z) > dist z (e z) + 2 * δ := by
    rw [hpow 2, he_apply]
    exact hgt
  have hst := _root_.Metric.isometryStableTranslationLength_ge_of_dist_sq_gt hδ e z hgt'
  rw [hpow 2, he_apply] at hst
  rw [stableTranslationLength_indep_basepoint x z g, ← heq]
  exact hst

/-- Orientation and loxodromicity criterion for an isometry moving an interior point near a
segment between $x$ and $y$ by more than $6\alpha + 10\delta$ while moving the endpoints by at
most $d$. Either $g$ or $g^{-1}$ is a loxodromic isometry translating $z$ forward away from $x$
with controlled endpoint displacements and stable translation length lower bound. -/
theorem orient_and_isLoxodromic_of_move {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] {δ d α : ℝ}
    (hδ : _root_.Metric.IsGromovHyperbolicWith δ X)
    {x y z : X} {g : Γ} (hx : dist (g • x) x ≤ d) (hy : dist (g • y) y ≤ d)
    (hz : _root_.Metric.gromovProduct z x y ≤ α)
    (hxz : d + α + 2 * δ < dist x z) (hzy : d + α + 2 * δ < dist z y)
    (hmove : 6 * α + 10 * δ < dist z (g • z)) :
    ∃ g₀ : Γ, (g₀ = g ∨ g₀ = g⁻¹) ∧ IsLoxodromic X g₀ ∧
      dist x (g₀ • z) ≥ dist x z + dist z (g • z) - 2 * α - 2 * δ ∧
      dist x (g₀⁻¹ • z) ≤ dist x z - dist z (g • z) + 2 * α + 4 * δ ∧
      dist z (g • z) - 4 * α - 8 * δ ≤ stableTranslationLength x g₀ := by
  have hα_nn : 0 ≤ α := (_root_.Metric.gromovProduct_nonneg z x y).trans hz
  have hδ_nn : 0 ≤ δ := hδ.nonneg
  have hgp_pos := gromovProduct_smul_le hδ hx hy hz hxz hzy
  have hxinv := dist_inv_smul_self_le hx; have hyinv := dist_inv_smul_self_le hy
  have hgp_neg := gromovProduct_smul_le hδ hxinv hyinv hz hxz hzy
  have hdiff_pos : dist z (g • z) - 2 * α - 6 * δ ≤ |dist x (g • z) - dist x z| := by
    have hbd := PaperLib.Metric.dist_le_of_gromovProduct_le hδ hz hgp_pos
    rw [max_eq_right (by linarith), abs_sub_comm (dist x z)] at hbd; linarith
  have hmove_inv : dist z (g⁻¹ • z) = dist z (g • z) := by
    rw [← dist_smul g z (g⁻¹ • z), smul_inv_smul, dist_comm]
  have hdiff_neg : dist z (g • z) - 2 * α - 6 * δ ≤ |dist x (g⁻¹ • z) - dist x z| := by
    have hbd := PaperLib.Metric.dist_le_of_gromovProduct_le hδ hz hgp_neg
    rw [max_eq_right (by linarith), abs_sub_comm (dist x z)] at hbd; linarith
  have hfwd_or_bwd : dist x z + 2 * α + 4 * δ < dist x (g • z) ∨
      dist x z + 2 * α + 4 * δ < dist x (g⁻¹ • z) := by
    by_contra! hno
    have hlt1 : dist x (g • z) - dist x z < 0 := by
      by_contra! hge; rw [abs_of_nonneg hge] at hdiff_pos; linarith
    have hlt2 : dist x (g⁻¹ • z) - dist x z < 0 := by
      by_contra! hge; rw [abs_of_nonneg hge] at hdiff_neg; linarith
    rw [abs_of_neg hlt1] at hdiff_pos; rw [abs_of_neg hlt2] at hdiff_neg
    have htri1 := dist_triangle x (g • z) y; have htri2 := dist_triangle x (g⁻¹ • z) y
    have hz_eq := hz; rw [_root_.Metric.gromovProduct_eq, dist_comm z x] at hz_eq
    have hy1 : dist y z + 2 * α + 4 * δ < dist y (g • z) := by
      rw [dist_comm y z, dist_comm y (g • z)]; linarith
    have hy2 : dist y z + 2 * α + 4 * δ < dist y (g⁻¹ • z) := by
      rw [dist_comm y z, dist_comm y (g⁻¹ • z)]; linarith
    have hz_comm : _root_.Metric.gromovProduct z y x ≤ α := by
      rw [_root_.Metric.gromovProduct_comm]; exact hz
    have hgp_comm : _root_.Metric.gromovProduct (g • z) y x ≤ α + 2 * δ := by
      rw [_root_.Metric.gromovProduct_comm]; exact hgp_pos
    have hinv_g := dist_inv_smul_endpoint_le hδ hy hz_comm hgp_comm
      (by rw [dist_comm]; linarith) hy1
    linarith
  rcases hfwd_or_bwd with hfwd | hbwd
  · have hinv_le := dist_inv_smul_endpoint_le hδ hx hz hgp_pos (by linarith) hfwd
    have hfwd_le := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hz hgp_pos
      (by linarith) (by linarith)
    have hsq_ge : dist z ((g ^ 2) • z) ≥ 2 * dist z (g • z) - 4 * α - 6 * δ := by
      have hiso : dist z ((g ^ 2) • z) = dist (g⁻¹ • z) (g • z) := by
        rw [← dist_smul g⁻¹ z, pow_two, mul_smul, inv_smul_smul]
      have htri := dist_triangle x (g⁻¹ • z) (g • z); linarith
    have hsq : dist z (g • z) + 2 * δ < dist z ((g ^ 2) • z) := by linarith
    have hlox := isLoxodromic_of_dist_sq_gt_two_mul hδ z g hsq
    have hstl := stableTranslationLength_ge_of_dist_sq_gt hδ x z g hsq
    exact ⟨g, Or.inl rfl, hlox, by linarith, hinv_le, by linarith⟩
  · have hinv_le := dist_inv_smul_endpoint_le hδ hxinv hz hgp_neg (by linarith) hbwd
    rw [inv_inv, hmove_inv] at hinv_le
    have hfwd_le := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hz hgp_neg
      (by linarith) (by linarith)
    have hsq_ge : dist z ((g⁻¹ ^ 2) • z) ≥ 2 * dist z (g⁻¹ • z) - 4 * α - 6 * δ := by
      have hiso : dist z ((g⁻¹ ^ 2) • z) = dist (g • z) (g⁻¹ • z) := by
        rw [← dist_smul g z, pow_two, mul_smul, smul_inv_smul]
      have htri := dist_triangle x (g • z) (g⁻¹ • z); linarith
    have hsq : dist z (g⁻¹ • z) + 2 * δ < dist z ((g⁻¹ ^ 2) • z) := by linarith
    have hlox_inv := isLoxodromic_of_dist_sq_gt_two_mul hδ z g⁻¹ hsq
    have hstl := stableTranslationLength_ge_of_dist_sq_gt hδ x z g⁻¹ hsq
    refine ⟨g⁻¹, Or.inr rfl, hlox_inv, by linarith, ?_, by linarith⟩
    rw [inv_inv]; exact hinv_le

private lemma orbit_chain_adj_le {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] {δ C : ℝ}
    (hδ : _root_.Metric.IsGromovHyperbolicWith δ X) {z : X} {g : Γ}
    (hmove : 2 * C + 2 * δ < dist z (g • z))
    (hopp : _root_.Metric.gromovProduct z (g⁻¹ • z) (g • z) ≤ C) :
    ∀ n : ℕ, 2 ≤ n →
      _root_.Metric.gromovProduct ((g ^ (n - 1)) • z) z ((g ^ n) • z) ≤ C + δ := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hn with h2 | hgt
    · have : n = 1 := by omega
      subst this
      have hstep : _root_.Metric.gromovProduct (g • z) z ((g ^ 2) • z) =
          _root_.Metric.gromovProduct z (g⁻¹ • z) (g • z) := by
        have h1 : dist (g • z) z = dist z (g⁻¹ • z) := by
          rw [← dist_smul g⁻¹ (g • z) z, inv_smul_smul]
        have h2 : dist (g • z) ((g ^ 2) • z) = dist z (g • z) := by
          rw [← dist_smul g⁻¹ (g • z), inv_smul_smul, pow_two, mul_smul, inv_smul_smul]
        have h3 : dist z ((g ^ 2) • z) = dist (g⁻¹ • z) (g • z) := by
          rw [← dist_smul g⁻¹ z, pow_two, mul_smul, inv_smul_smul]
        simp only [_root_.Metric.gromovProduct_eq, h1, h2, h3]
      simpa only [Nat.add_sub_cancel, pow_one] using hstep ▸ hopp.trans (by linarith [hδ.nonneg])
    · have ih_prev := ih (by omega)
      have h_low : dist z (g • z) - C - δ ≤
          _root_.Metric.gromovProduct ((g ^ n) • z) ((g ^ (n - 1)) • z) z := by
        have h1 : dist ((g ^ n) • z) ((g ^ (n - 1)) • z) = dist z (g • z) := by
          have heq : (g ^ n) • z = (g ^ (n - 1)) • (g • z) := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
            simp [pow_succ, mul_smul]
          rw [heq, dist_smul, dist_comm]
        rw [_root_.Metric.gromovProduct_eq] at ih_prev ⊢
        rw [dist_comm ((g ^ (n - 1)) • z) z, dist_comm ((g ^ (n - 1)) • z) ((g ^ n) • z), h1]
          at ih_prev
        rw [dist_comm ((g ^ n) • z) z, dist_comm ((g ^ (n - 1)) • z) z, h1]
        linarith
      have h_mid : _root_.Metric.gromovProduct ((g ^ n) • z) ((g ^ (n - 1)) • z)
          ((g ^ (n + 1)) • z) ≤ C := by
        have h1 : (g ^ (n - 1)) • z = (g ^ n) • (g⁻¹ • z) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          simp [pow_succ, mul_smul]
        have h2 : (g ^ (n + 1)) • z = (g ^ n) • (g • z) := by rw [pow_succ, mul_smul]
        rw [h1, h2]
        simpa only [_root_.Metric.gromovProduct_eq, dist_smul] using hopp
      have htri := hδ.le_gromovProduct ((g ^ n) • z) ((g ^ (n - 1)) • z) z ((g ^ (n + 1)) • z)
      by_contra! hgt'
      simp only [Nat.add_sub_cancel] at hgt'
      linarith [lt_min (by linarith : C + δ <
        _root_.Metric.gromovProduct ((g ^ n) • z) ((g ^ (n - 1)) • z) z) hgt']

/-- Orbit chain Gromov-product bound: if $\mathrm{dist}(z, g \cdot z) > 2C + 3\delta$ and the
opposite-step Gromov product satisfies $(g^{-1} \cdot z \mid g \cdot z)_z \le C$, then for all
integers $i \le k \le n$, $(g^i \cdot z \mid g^n \cdot z)_{g^k \cdot z} \le C + 2\delta$. -/
theorem orbit_chain_gromovProduct_le {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] {δ C : ℝ}
    (hδ : _root_.Metric.IsGromovHyperbolicWith δ X) {z : X} {g : Γ}
    (hmove : 2 * C + 3 * δ < dist z (g • z))
    (hopp : _root_.Metric.gromovProduct z (g⁻¹ • z) (g • z) ≤ C)
    {i k n : ℤ} (hik : i ≤ k) (hkn : k ≤ n) :
    _root_.Metric.gromovProduct ((g ^ k) • z) ((g ^ i) • z) ((g ^ n) • z) ≤ C + 2 * δ := by
  have hC_nn : 0 ≤ C := (_root_.Metric.gromovProduct_nonneg z (g⁻¹ • z) (g • z)).trans hopp
  have hiso : _root_.Metric.gromovProduct ((g ^ k) • z) ((g ^ i) • z) ((g ^ n) • z) =
      _root_.Metric.gromovProduct ((g ^ (k - i).toNat) • z) z ((g ^ (n - i).toNat) • z) := by
    have h1 : (g ^ i)⁻¹ • ((g ^ k) • z) = (g ^ (k - i).toNat) • z := by
      rw [← mul_smul, ← zpow_neg, ← zpow_add, ← zpow_natCast]; congr 2; omega
    have h2 : (g ^ i)⁻¹ • ((g ^ i) • z) = z := inv_smul_smul _ _
    have h3 : (g ^ i)⁻¹ • ((g ^ n) • z) = (g ^ (n - i).toNat) • z := by
      rw [← mul_smul, ← zpow_neg, ← zpow_add, ← zpow_natCast]; congr 2; omega
    calc _root_.Metric.gromovProduct ((g ^ k) • z) ((g ^ i) • z) ((g ^ n) • z)
        = _root_.Metric.gromovProduct ((g ^ i)⁻¹ • ((g ^ k) • z)) ((g ^ i)⁻¹ • ((g ^ i) • z))
            ((g ^ i)⁻¹ • ((g ^ n) • z)) := by
          simp only [_root_.Metric.gromovProduct_eq, dist_smul]
      _ = _root_.Metric.gromovProduct ((g ^ (k - i).toNat) • z) z ((g ^ (n - i).toNat) • z) := by
          rw [h1, h2, h3]
  rw [hiso]
  let a : ℕ := (k - i).toNat
  let b : ℕ := (n - i).toNat
  have hab : a ≤ b := by omega
  change _root_.Metric.gromovProduct ((g ^ a) • z) z ((g ^ b) • z) ≤ C + 2 * δ
  rcases Nat.eq_zero_or_pos a with ha0 | hapos
  · rw [ha0, pow_zero, one_smul, _root_.Metric.gromovProduct_self_left]
    linarith [hδ.nonneg]
  · rcases eq_or_lt_of_le hab with hab_eq | hab_lt
    · rw [hab_eq, _root_.Metric.gromovProduct_self_right]
      linarith [hδ.nonneg]
    · have hmove' : 2 * C + 2 * δ < dist z (g • z) := by linarith [hδ.nonneg]
      have hleft : _root_.Metric.gromovProduct ((g ^ a) • z) z ((g ^ (a + 1)) • z) ≤ C + δ := by
        simpa only [Nat.add_sub_cancel] using
          orbit_chain_adj_le hδ hmove' hopp (a + 1) (by omega)
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hab_lt) with hb_eq | hb_gt
      · rw [← hb_eq]; exact hleft.trans (by linarith [hδ.nonneg])
      · have hmove_inv : 2 * C + 2 * δ < dist z (g⁻¹ • z) := by
          have := dist_smul g z (g⁻¹ • z)
          rw [smul_inv_smul, dist_comm (g • z) z] at this
          rwa [← this]
        have hopp_inv : _root_.Metric.gromovProduct z (g⁻¹⁻¹ • z) (g⁻¹ • z) ≤ C := by
          rw [inv_inv, _root_.Metric.gromovProduct_comm]; exact hopp
        have hadj_inv := orbit_chain_adj_le hδ hmove_inv hopp_inv (b - a) (by omega)
        have hright : dist z (g • z) - C - δ ≤
            _root_.Metric.gromovProduct ((g ^ a) • z) ((g ^ (a + 1)) • z) ((g ^ b) • z) := by
          have h1 : (g ^ a) • z = (g ^ b) • ((g⁻¹ ^ (b - a)) • z) := by
            rw [← mul_smul, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
              ← zpow_neg, ← zpow_add]
            congr 2; omega
          have h2 : (g ^ (a + 1)) • z = (g ^ b) • ((g⁻¹ ^ (b - a - 1)) • z) := by
            rw [← mul_smul, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
              ← zpow_neg, ← zpow_add]
            congr 2; omega
          have heq : _root_.Metric.gromovProduct ((g ^ a) • z) ((g ^ (a + 1)) • z) ((g ^ b) • z) =
              _root_.Metric.gromovProduct ((g⁻¹ ^ (b - a)) • z) ((g⁻¹ ^ (b - a - 1)) • z) z := by
            conv_lhs => rw [h1, h2]
            simp only [_root_.Metric.gromovProduct_eq, dist_smul]
          rw [heq]
          have hd_step :
              dist ((g⁻¹ ^ (b - a)) • z) ((g⁻¹ ^ (b - a - 1)) • z) = dist z (g • z) := by
            have heq' : (g⁻¹ ^ (b - a)) • z = (g⁻¹ ^ (b - a - 1)) • (g⁻¹ • z) := by
              rw [← mul_smul, ← pow_succ]; congr 2; omega
            rw [heq', dist_smul, dist_comm, ← dist_smul g z (g⁻¹ • z), smul_inv_smul, dist_comm]
          rw [_root_.Metric.gromovProduct_eq] at hadj_inv ⊢
          rw [dist_comm ((g⁻¹ ^ (b - a - 1)) • z) z,
            dist_comm ((g⁻¹ ^ (b - a - 1)) • z) ((g⁻¹ ^ (b - a)) • z), hd_step] at hadj_inv
          rw [dist_comm ((g⁻¹ ^ (b - a)) • z) z, dist_comm ((g⁻¹ ^ (b - a - 1)) • z) z, hd_step]
          linarith
        have htri := hδ.le_gromovProduct ((g ^ a) • z) z ((g ^ b) • z) ((g ^ (a + 1)) • z)
        have hlt : C + 2 * δ <
            _root_.Metric.gromovProduct ((g ^ a) • z) ((g ^ b) • z) ((g ^ (a + 1)) • z) := by
          rw [_root_.Metric.gromovProduct_comm]; linarith
        by_contra! hgt
        linarith [lt_min hgt hlt]

/-- Upper bound on the displacement of $z$ under $g^k$ in terms of the stable translation length
along a quasi-geodesic orbit chain with step size $> 2C + 3\delta$ and opposite-step Gromov
product $\le C$. -/
theorem dist_pow_le_mul_stableTranslationLength {Γ X : Type*} [Group Γ]
    [PseudoMetricSpace X] [MulAction Γ X] [IsIsometricSMul Γ X] {δ C : ℝ}
    (hδ : _root_.Metric.IsGromovHyperbolicWith δ X) {z : X} {g : Γ}
    (hmove : 2 * C + 3 * δ < dist z (g • z))
    (hopp : _root_.Metric.gromovProduct z (g⁻¹ • z) (g • z) ≤ C) (x : X) (k : ℕ) :
    dist z ((g ^ k) • z) ≤ (k : ℝ) * stableTranslationLength x g + 2 * C + 4 * δ := by
  have hC_nn : 0 ≤ C := (_root_.Metric.gromovProduct_nonneg z (g⁻¹ • z) (g • z)).trans hopp
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp; linarith [hδ.nonneg]
  · have hblk : ∀ q : ℕ, 1 ≤ q →
        (q : ℝ) * dist z ((g ^ k) • z) - ((q : ℝ) - 1) * (2 * C + 4 * δ) ≤
          dist z ((g ^ (q * k)) • z) := by
      intro q hq
      induction q with
      | zero => omega
      | succ q ih =>
        rcases Nat.eq_zero_or_pos q with rfl | hqpos
        · simp
        · have ih' := ih hqpos
          have hgp := orbit_chain_gromovProduct_le hδ hmove hopp
            (i := 0) (k := (k : ℤ)) (n := (((q + 1) * k : ℕ) : ℤ)) (by omega)
            (by exact_mod_cast Nat.le_mul_of_pos_left k (Nat.succ_pos q))
          simp only [zpow_zero, one_smul, zpow_natCast] at hgp
          have hiso : dist ((g ^ k) • z) ((g ^ ((q + 1) * k)) • z) =
              dist z ((g ^ (q * k)) • z) := by
            have heq : (g ^ ((q + 1) * k)) • z = (g ^ k) • ((g ^ (q * k)) • z) := by
              rw [← mul_smul, ← pow_add, add_mul, one_mul, add_comm]
            rw [heq, dist_smul]
          rw [_root_.Metric.gromovProduct_eq, dist_comm ((g ^ k) • z) z, hiso] at hgp
          push_cast; linarith
    by_contra! hgt
    rw [stableTranslationLength_indep_basepoint x z g] at hgt
    let η : ℝ := (dist z ((g ^ k) • z) - ((k : ℝ) * stableTranslationLength z g + 2 * C + 4 * δ))
      / (2 * (k : ℝ))
    have hk_pos_r : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
    have hη_pos : 0 < η := by positivity
    obtain ⟨n₀, hn₀⟩ : ∃ n : ℕ, dist z ((g ^ (n + 1)) • z) / ((n + 1 : ℕ) : ℝ) <
        stableTranslationLength z g + η := by
      have hlt_inf : stableTranslationLength z g < stableTranslationLength z g + η := by linarith
      rw [stableTranslationLength_def] at hlt_inf
      obtain ⟨r, ⟨n, rfl⟩, hr⟩ := (csInf_lt_iff
        ⟨0, by rintro _ ⟨m, rfl⟩; positivity⟩ (Set.range_nonempty _)).mp hlt_inf
      exact ⟨n, hr⟩
    let m : ℕ := n₀ + 1
    have hm_pos : (0 : ℝ) < m := by positivity
    have hm_dist : dist z ((g ^ m) • z) < (m : ℝ) * (stableTranslationLength z g + η) := by
      have h := (div_lt_iff₀ hm_pos).mp hn₀
      linarith
    have htri_m : dist z ((g ^ (m * k)) • z) ≤ (k : ℝ) * dist z ((g ^ m) • z) := by
      rw [pow_mul]
      exact dist_pow_smul_le_mul_dist z (g ^ m) k
    have hlow_m := hblk m (Nat.succ_pos n₀)
    have hcmp : (m : ℝ) * dist z ((g ^ k) • z) - ((m : ℝ) - 1) * (2 * C + 4 * δ) <
        (m : ℝ) * ((k : ℝ) * (stableTranslationLength z g + η)) := by
      have : (k : ℝ) * dist z ((g ^ m) • z) <
          (k : ℝ) * ((m : ℝ) * (stableTranslationLength z g + η)) :=
        mul_lt_mul_of_pos_left hm_dist hk_pos_r
      linarith
    have h1 : (m : ℝ) * (dist z ((g ^ k) • z) - (2 * C + 4 * δ)) <
        (m : ℝ) * ((k : ℝ) * (stableTranslationLength z g + η)) := by linarith [hδ.nonneg]
    have hdiv := lt_of_mul_lt_mul_left h1 hm_pos.le
    have hkη : (k : ℝ) * η = (dist z ((g ^ k) • z) -
        ((k : ℝ) * stableTranslationLength z g + 2 * C + 4 * δ)) / 2 := by
      dsimp only [η]; field_simp [hk_pos_r.ne']
    linarith

/-- Upper bound on the displacement of $z$ under $g^{-k}$ in terms of the stable translation length
along a quasi-geodesic orbit chain with step size $> 2C + 3\delta$ and opposite-step Gromov
product $\le C$. -/
theorem dist_inv_pow_le_mul_stableTranslationLength {Γ X : Type*} [Group Γ]
    [PseudoMetricSpace X] [MulAction Γ X] [IsIsometricSMul Γ X] {δ C : ℝ}
    (hδ : _root_.Metric.IsGromovHyperbolicWith δ X) {z : X} {g : Γ}
    (hmove : 2 * C + 3 * δ < dist z (g • z))
    (hopp : _root_.Metric.gromovProduct z (g⁻¹ • z) (g • z) ≤ C) (x : X) (k : ℕ) :
    dist z ((g⁻¹ ^ k) • z) ≤ (k : ℝ) * stableTranslationLength x g + 2 * C + 4 * δ := by
  have hinv_k : dist z ((g⁻¹ ^ k) • z) = dist z ((g ^ k) • z) := by
    rw [← dist_smul (g ^ k) z ((g⁻¹ ^ k) • z), ← mul_smul, inv_pow, mul_inv_cancel, one_smul,
      dist_comm]
  rw [hinv_k]
  exact dist_pow_le_mul_stableTranslationLength hδ hmove hopp x k

/-- Uniform forward-shift transfer along the interior of a segment in a $\delta$-hyperbolic space:
if $g$ moves $x, y$ by at most $d$ and shifts an interior reference point $z_0$ forward by more
than $s > 0$, then any interior point $w$ near $[x, y]$ is shifted forward by more than
$s - 6\max(\alpha, \beta) - 12\delta$. -/
theorem dist_smul_endpoint_gt_of_shift {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] {δ d α β s : ℝ}
    (hδ : _root_.Metric.IsGromovHyperbolicWith δ X) {x y z₀ w : X} {g : Γ}
    (hx : dist (g • x) x ≤ d) (hy : dist (g • y) y ≤ d)
    (hz₀ : _root_.Metric.gromovProduct z₀ x y ≤ α)
    (hw : _root_.Metric.gromovProduct w x y ≤ β)
    (hxz₀ : d + α + 2 * δ < dist x z₀) (hz₀y : d + α + 2 * δ < dist z₀ y)
    (hxw : d + β + 2 * δ < dist x w) (hwy : d + β + 2 * δ < dist w y)
    (hfwd₀ : dist x z₀ + s < dist x (g • z₀)) (hs : 0 < s) :
    dist x w + (s - 6 * max α β - 12 * δ) < dist x (g • w) := by
  have hα_nn : 0 ≤ α := (_root_.Metric.gromovProduct_nonneg z₀ x y).trans hz₀
  have hβ_nn : 0 ≤ β := (_root_.Metric.gromovProduct_nonneg w x y).trans hw
  have hδ_nn : 0 ≤ δ := hδ.nonneg
  have hd_nn : 0 ≤ d := dist_nonneg.trans hx
  have hM_nn : 0 ≤ max α β := hα_nn.trans (le_max_left α β)
  have hgp_w := gromovProduct_smul_le hδ hx hy hw hxw hwy
  have hgp_z₀ := gromovProduct_smul_le hδ hx hy hz₀ hxz₀ hz₀y
  set T : ℝ := 2 * max α β + 5 * δ
  rcases le_or_gt (|dist x w - dist x z₀|) T with hnear | hfar
  · have hbd := PaperLib.Metric.dist_le_of_gromovProduct_le hδ hw hz₀
    have htri := dist_triangle x (g • w) (g • z₀)
    rw [max_comm β α] at hbd
    rw [dist_smul g w z₀] at htri
    have h1 : dist x w - dist x z₀ ≤ T := (abs_le.mp hnear).2
    linarith
  · rcases le_total (dist x z₀) (dist x w) with hzw | hwz
    · have hdzw : T < dist z₀ w := by
        have htri := dist_triangle x z₀ w
        rw [abs_of_nonneg (sub_nonneg.mpr hzw)] at hfar
        linarith
      have horder : dist x (g • z₀) ≤ dist x (g • w) := by
        by_contra! hflip
        have h4a := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hz₀ hw hzw
          (by linarith [le_max_right α β])
        have hzxw : _root_.Metric.gromovProduct z₀ x w ≤ α + δ := by
          have := dist_triangle x z₀ w
          rw [_root_.Metric.gromovProduct_eq, dist_comm z₀ x]
          linarith
        have hgx_x : α + 2 * δ < _root_.Metric.gromovProduct (g • z₀) x (g • x) := by
          rw [_root_.Metric.gromovProduct_eq, dist_smul g z₀ x, dist_comm (g • z₀) x,
            dist_comm x (g • x), dist_comm z₀ x]
          linarith
        have h4b := PaperLib.Metric.dist_le_of_gromovProduct_le hδ hgp_w hgp_z₀
        rw [abs_of_nonpos (sub_nonpos.mpr hflip.le), neg_sub, dist_comm (g • w) (g • z₀),
          dist_smul g z₀ w] at h4b
        have hmax_bd : max (β + 2 * δ) (α + 2 * δ) ≤ max α β + 2 * δ :=
          max_le (by linarith [le_max_right α β]) (by linarith [le_max_left α β])
        have hgw_x : α + 2 * δ < _root_.Metric.gromovProduct (g • z₀) x (g • w) := by
          rw [_root_.Metric.gromovProduct_eq, dist_comm (g • z₀) x, dist_smul g z₀ w]
          linarith [le_max_left α β]
        have htri := hδ.le_gromovProduct (g • z₀) (g • x) x (g • w)
        rw [_root_.Metric.gromovProduct_comm (g • z₀) (g • x) x] at htri
        have hiso : _root_.Metric.gromovProduct (g • z₀) (g • x) (g • w) =
            _root_.Metric.gromovProduct z₀ x w := by
          simp only [_root_.Metric.gromovProduct_eq, dist_smul]
        linarith [lt_min hgx_x hgw_x]
      have hbd2 := PaperLib.Metric.dist_le_of_gromovProduct_le hδ hgp_z₀ hgp_w
      rw [abs_of_nonpos (sub_nonpos.mpr horder), neg_sub] at hbd2
      have hmax_bd : max (α + 2 * δ) (β + 2 * δ) ≤ max α β + 2 * δ :=
        max_le (by linarith [le_max_left α β]) (by linarith [le_max_right α β])
      have htri := dist_triangle x z₀ w
      have hiso : dist (g • z₀) (g • w) = dist z₀ w := dist_smul g z₀ w
      linarith
    · have hdzw : T < dist w z₀ := by
        have htri := dist_triangle x w z₀
        rw [abs_of_nonpos (sub_nonpos.mpr hwz), neg_sub] at hfar
        linarith
      have hbd1 := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hw hz₀ hwz
        (by linarith [le_max_left α β])
      have htri := dist_triangle x (g • w) (g • z₀)
      rw [dist_smul g w z₀] at htri
      linarith [le_max_right α β]

/-- Forward shift transfer from $p_0$ to a further point $q$ along the segment $[x, y]$ when
$\mathrm{dist}(p_0, q) > 2\max(\alpha, \beta) + 6\delta$. -/
theorem dist_smul_endpoint_ge_of_shift_of_dist_gt {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] {δ d α β s : ℝ}
    (hδ : _root_.Metric.IsGromovHyperbolicWith δ X) {x y p₀ q : X} {g : Γ}
    (hx : dist (g • x) x ≤ d) (hy : dist (g • y) y ≤ d)
    (hp₀ : _root_.Metric.gromovProduct p₀ x y ≤ α)
    (hq : _root_.Metric.gromovProduct q x y ≤ β)
    (hxp₀ : d + α + 2 * δ < dist x p₀) (hp₀y : d + α + 2 * δ < dist p₀ y)
    (hxq : d + β + 2 * δ < dist x q) (hqy : d + β + 2 * δ < dist q y)
    (hord : dist x p₀ ≤ dist x q)
    (hdist : 2 * max α β + 6 * δ < dist p₀ q)
    (hfwd_p : dist x p₀ + s < dist x (g • p₀)) (hs : 0 < s) :
    dist x q + s - 2 * α - 6 * δ ≤ dist x (g • q) := by
  have hα_nn : 0 ≤ α := (_root_.Metric.gromovProduct_nonneg p₀ x y).trans hp₀
  have hβ_nn : 0 ≤ β := (_root_.Metric.gromovProduct_nonneg q x y).trans hq
  have hδ_nn : 0 ≤ δ := hδ.nonneg
  have hd_nn : 0 ≤ d := dist_nonneg.trans hx
  have hgp_gq := gromovProduct_smul_le hδ hx hy hq hxq hqy
  have hgp_gp := gromovProduct_smul_le hδ hx hy hp₀ hxp₀ hp₀y
  have hdpq_big1 : 2 * β + 2 * δ < dist p₀ q := by
    linarith [le_max_right α β]
  have hdpq_big2 : 2 * (β + 2 * δ) + 2 * δ < dist p₀ q := by
    linarith [le_max_right α β]
  have hdpq_big3 : 2 * (α + 2 * δ) + 2 * δ < dist p₀ q := by
    linarith [le_max_left α β]
  have hord_g : dist x (g • p₀) ≤ dist x (g • q) := by
    by_contra! hflip
    have h4a := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hp₀ hq hord hdpq_big1
    have hgp_p : _root_.Metric.gromovProduct p₀ x q ≤ α + δ := by
      have := dist_triangle x p₀ q
      rw [_root_.Metric.gromovProduct_eq, dist_comm p₀ x]
      linarith
    have h4b := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hgp_gq hgp_gp hflip.le
      (by rw [dist_smul, dist_comm]; exact hdpq_big3)
    rw [dist_smul, dist_comm q p₀] at h4b
    have hgx_x : α + 2 * δ < _root_.Metric.gromovProduct (g • p₀) (g • x) x := by
      rw [_root_.Metric.gromovProduct_eq, dist_smul g p₀ x, dist_comm p₀ x, dist_comm (g • p₀) x]
      linarith
    have hgx_q : α + 2 * δ < _root_.Metric.gromovProduct (g • p₀) x (g • q) := by
      rw [_root_.Metric.gromovProduct_eq, dist_comm (g • p₀) x, dist_smul g p₀ q]
      linarith [le_max_left α β, le_max_right α β]
    have htri := hδ.le_gromovProduct (g • p₀) (g • x) x (g • q)
    have hiso : _root_.Metric.gromovProduct (g • p₀) (g • x) (g • q) =
        _root_.Metric.gromovProduct p₀ x q := by
      simp only [_root_.Metric.gromovProduct_eq, dist_smul]
    linarith [lt_min hgx_x hgx_q]
  have h4b := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hgp_gp hgp_gq hord_g
    (by rw [dist_smul]; exact hdpq_big2)
  have htri := dist_triangle x p₀ q
  rw [dist_smul] at h4b
  linarith

/-- Opposite-step Gromov-product bound at an interior point $w$ shifted forward by more than
$r > 2\beta + 6\delta$. -/
theorem gromovProduct_inv_smul_self_smul_le {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] {δ d β r : ℝ}
    (hδ : _root_.Metric.IsGromovHyperbolicWith δ X) {x y w : X} {g : Γ}
    (hx : dist (g • x) x ≤ d) (hy : dist (g • y) y ≤ d)
    (hw : _root_.Metric.gromovProduct w x y ≤ β)
    (hxw : d + β + 2 * δ < dist x w) (hwy : d + β + 2 * δ < dist w y)
    (hfwd : dist x w + r < dist x (g • w)) (hr : 2 * β + 6 * δ < r) :
    _root_.Metric.gromovProduct w (g⁻¹ • w) (g • w) ≤ 2 * β + 3 * δ := by
  have hβ_nn : 0 ≤ β := (_root_.Metric.gromovProduct_nonneg w x y).trans hw
  have hδ_nn : 0 ≤ δ := hδ.nonneg
  have hgp_w := gromovProduct_smul_le hδ hx hy hw hxw hwy
  have hinv_le := dist_inv_smul_endpoint_le hδ hx hw hgp_w (by linarith) (by linarith)
  have hmove_w : r < dist w (g • w) := by
    have htri := dist_triangle x w (g • w); linarith
  have hfwd_le := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hw hgp_w
    (by linarith) (by linarith)
  have hmove_inv : dist w (g⁻¹ • w) = dist w (g • w) := by
    rw [← dist_smul g w (g⁻¹ • w), smul_inv_smul, dist_comm]
  have htri := dist_triangle x (g⁻¹ • w) (g • w)
  rw [_root_.Metric.gromovProduct_eq, hmove_inv]
  linarith

/-- Interior orbit preservation along negative powers of a loxodromic isometry: if $p_0, a$ lie
near the segment between $x$ and $y$ and $g$ translates both forward along quasi-geodesic orbit
chains with opposite-step Gromov product at most $C$, then any intermediate negative iterate
$g^{-k} \cdot a$ stays within Gromov product $2C + 8\delta$ of $[p_0, a]$. -/
theorem interior_orbit_stay_near {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] {δ α α' C : ℝ}
    (hδ : _root_.Metric.IsGromovHyperbolicWith δ X)
    {x y p₀ a : X} {g : Γ}
    (hp₀ : _root_.Metric.gromovProduct p₀ x y ≤ α)
    (ha : _root_.Metric.gromovProduct a x y ≤ α)
    (hpa_ord : dist x p₀ ≤ dist x a)
    (hmove_p : 2 * C + 3 * δ < dist p₀ (g • p₀))
    (hgp_p_big : C + max α α' + α + 5 * δ < dist p₀ (g • p₀))
    (hinv_p : dist x (g⁻¹ • p₀) ≤ dist x p₀)
    (hgp_pinv : _root_.Metric.gromovProduct (g⁻¹ • p₀) x y ≤ α')
    (hopp_p : _root_.Metric.gromovProduct p₀ (g⁻¹ • p₀) (g • p₀) ≤ C)
    (hmove_a : 2 * C + 3 * δ < dist a (g • a))
    (hopp_a : _root_.Metric.gromovProduct a (g⁻¹ • a) (g • a) ≤ C)
    (hlox : IsLoxodromic X g)
    (hpa_big : 2 * (max α α' + α + 3 * δ) ≤ dist p₀ a)
    (k : ℕ) (hk_p : 2 * C + 10 * δ < dist p₀ ((g⁻¹ ^ k) • a))
    (hk_a : 2 * C + 10 * δ < dist ((g⁻¹ ^ k) • a) a)
    (hk_bd : dist ((g⁻¹ ^ k) • a) a + 2 * C + 6 * δ < dist p₀ a) :
    _root_.Metric.gromovProduct ((g⁻¹ ^ k) • a) p₀ a ≤ 2 * C + 8 * δ := by
  have hα_nn : 0 ≤ α := (_root_.Metric.gromovProduct_nonneg p₀ x y).trans hp₀
  have hα'_nn : 0 ≤ α' := (_root_.Metric.gromovProduct_nonneg (g⁻¹ • p₀) x y).trans hgp_pinv
  have hC_nn : 0 ≤ C := (_root_.Metric.gromovProduct_nonneg p₀ (g⁻¹ • p₀) (g • p₀)).trans hopp_p
  have hδ_nn : 0 ≤ δ := hδ.nonneg
  let w : X := (g⁻¹ ^ k) • a; let D : ℝ := dist p₀ a
  have hℓ_pos : 0 < stableTranslationLength a g := hlox.stableTranslationLength_pos a
  have hD_nn : 0 ≤ D := dist_nonneg
  obtain ⟨N, hN⟩ :=
    exists_nat_ge ((2 * D + 2 * C + 10 * δ) / stableTranslationLength a g + (k : ℝ) + 2)
  let u₁ : X := (g⁻¹ ^ N) • p₀; let v₁ : X := (g ^ N) • p₀
  let u₂ : X := (g⁻¹ ^ N) • a; let v₂ : X := (g ^ N) • a
  have hdiv_nn : 0 ≤ (2 * D + 2 * C + 10 * δ) / stableTranslationLength a g := by positivity
  have hkN : k ≤ N := by exact_mod_cast (by linarith : (k : ℝ) ≤ (N : ℝ))
  have hN1 : 1 ≤ N := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (N : ℝ))
  have hN_len : 2 * D + 2 * C + 10 * δ < (N : ℝ) * stableTranslationLength a g := by
    have h2 := (div_lt_iff₀ hℓ_pos).mp
      (by linarith : (2 * D + 2 * C + 10 * δ) / stableTranslationLength a g < (N : ℝ))
    linarith
  have hu₁v₁_p : _root_.Metric.gromovProduct p₀ u₁ v₁ ≤ C + 2 * δ := by
    simpa only [zpow_zero, one_smul, zpow_neg, zpow_natCast, ← inv_pow] using
      orbit_chain_gromovProduct_le hδ hmove_p hopp_p
        (i := -(N : ℤ)) (k := 0) (n := (N : ℤ)) (by omega) (by omega)
  have hu₂v₂_a : _root_.Metric.gromovProduct a u₂ v₂ ≤ C + 2 * δ := by
    simpa only [zpow_zero, one_smul, zpow_neg, zpow_natCast, ← inv_pow] using
      orbit_chain_gromovProduct_le hδ hmove_a hopp_a
        (i := -(N : ℤ)) (k := 0) (n := (N : ℤ)) (by omega) (by omega)
  have hu₂v₂_w : _root_.Metric.gromovProduct w u₂ v₂ ≤ C + 2 * δ := by
    simpa only [zpow_neg, zpow_natCast, ← inv_pow] using
      orbit_chain_gromovProduct_le hδ hmove_a hopp_a
        (i := -(N : ℤ)) (k := -(k : ℤ)) (n := (N : ℤ)) (by omega) (by omega)
  have hw_u₂_big : 2 * D + 2 * C + 10 * δ ≤ dist w u₂ := by
    have hiso : dist w u₂ = dist a ((g⁻¹ ^ (N - k)) • a) := by
      have hu2_eq : u₂ = (g⁻¹ ^ k) • ((g⁻¹ ^ (N - k)) • a) := by
        rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' hkN]
      rw [hu2_eq]; exact dist_smul (g⁻¹ ^ k) a _
    rw [hiso]
    have h1 := mul_stableTranslationLength_le_dist_pow a g⁻¹ (N - k)
    rw [stableTranslationLength_inv] at h1
    have hcast : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub hkN
    have hNk : 2 * D + 2 * C + 10 * δ < ((N - k : ℕ) : ℝ) * stableTranslationLength a g := by
      rw [hcast]; exact (div_lt_iff₀ hℓ_pos).mp (by linarith)
    linarith
  have hw_v₂_big : 2 * D + 2 * C + 10 * δ ≤ dist w v₂ := by
    have hiso : dist w v₂ = dist a ((g ^ (N + k)) • a) := by
      have hv2_eq : v₂ = (g⁻¹ ^ k) • ((g ^ (N + k)) • a) := by
        change (g ^ N) • a = (g⁻¹ ^ k) • ((g ^ (N + k)) • a)
        rw [← mul_smul, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
          ← zpow_neg, ← zpow_add]
        congr 2; omega
      rw [hv2_eq]; exact dist_smul (g⁻¹ ^ k) a _
    rw [hiso]
    have h1 := mul_stableTranslationLength_le_dist_pow a g (N + k)
    have h2 : (N : ℝ) * stableTranslationLength a g ≤
        ((N + k : ℕ) : ℝ) * stableTranslationLength a g :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right N k) hℓ_pos.le
    linarith
  have ha_u₂_big : 2 * D + 2 * C + 10 * δ ≤ dist a u₂ := by
    have h1 := mul_stableTranslationLength_le_dist_pow a g⁻¹ N
    rw [stableTranslationLength_inv] at h1; linarith
  have ha_v₂_big : 2 * D + 2 * C + 10 * δ ≤ dist a v₂ := by
    have h1 := mul_stableTranslationLength_le_dist_pow a g N; linarith
  have hquad : ∀ {q x₁ y₁ x₂ y₂ : X}, _root_.Metric.gromovProduct q x₁ y₁ ≤ C + 2 * δ →
      dist x₁ x₂ = D → dist y₁ y₂ = D →
      2 * D + 2 * C + 10 * δ ≤ dist q x₁ → 2 * D + 2 * C + 10 * δ ≤ dist q y₁ →
      _root_.Metric.gromovProduct q x₂ y₂ ≤ C + 4 * δ := by
    intro q x₁ y₁ x₂ y₂ hq hx₁₂ hy₁₂ hqx hqy
    have hgp_x : D + C + 5 * δ ≤ _root_.Metric.gromovProduct q x₁ x₂ := by
      have htri := dist_triangle q x₂ x₁; rw [dist_comm x₂ x₁, hx₁₂] at htri
      rw [_root_.Metric.gromovProduct_eq, hx₁₂]; linarith
    have hgp_y : D + C + 5 * δ ≤ _root_.Metric.gromovProduct q y₂ y₁ := by
      have htri := dist_triangle q y₂ y₁; rw [dist_comm y₂ y₁, hy₁₂] at htri
      rw [_root_.Metric.gromovProduct_eq, dist_comm y₂ y₁, hy₁₂]; linarith
    have h1 := hδ.le_gromovProduct q x₁ x₂ y₁
    have hstep1 : _root_.Metric.gromovProduct q x₂ y₁ ≤ C + 3 * δ := by
      by_contra! hgt
      linarith [lt_min (by linarith : C + 3 * δ < _root_.Metric.gromovProduct q x₁ x₂) hgt]
    have h2 := hδ.le_gromovProduct q x₂ y₂ y₁
    by_contra! hgt
    linarith [lt_min hgt (by linarith : C + 4 * δ < _root_.Metric.gromovProduct q y₂ y₁)]
  have hu₁u₂ : dist u₁ u₂ = D := dist_smul (g⁻¹ ^ N) p₀ a
  have hv₁v₂ : dist v₁ v₂ = D := dist_smul (g ^ N) p₀ a
  have hu₁v₁_w : _root_.Metric.gromovProduct w u₁ v₁ ≤ C + 4 * δ :=
    hquad hu₂v₂_w (by rw [dist_comm, hu₁u₂]) (by rw [dist_comm, hv₁v₂]) hw_u₂_big hw_v₂_big
  have hu₁v₁_a : _root_.Metric.gromovProduct a u₁ v₁ ≤ C + 4 * δ :=
    hquad hu₂v₂_a (by rw [dist_comm, hu₁u₂]) (by rw [dist_comm, hv₁v₂]) ha_u₂_big ha_v₂_big
  have hord_pa : dist u₁ p₀ ≤ dist u₁ a := by
    have hchain := orbit_chain_gromovProduct_le hδ hmove_p hopp_p
      (i := -(N : ℤ)) (k := -1) (n := 0) (by omega) (by omega)
    simp only [zpow_zero, one_smul, zpow_neg, zpow_one, zpow_natCast, ← inv_pow] at hchain
    have h_u1_gp : dist p₀ (g⁻¹ • p₀) - C - 2 * δ ≤
        _root_.Metric.gromovProduct p₀ u₁ (g⁻¹ • p₀) := by
      rw [_root_.Metric.gromovProduct_eq] at hchain ⊢
      rw [dist_comm (g⁻¹ • p₀) p₀, dist_comm u₁ p₀] at hchain
      rw [dist_comm u₁ (g⁻¹ • p₀)]; linarith
    have h_pa_inv : _root_.Metric.gromovProduct p₀ (g⁻¹ • p₀) a ≤ max α α' + α + 2 * δ := by
      have hbd2 := PaperLib.Metric.dist_le_of_gromovProduct_le hδ hgp_pinv hp₀
      rw [abs_of_nonpos (sub_nonpos.mpr hinv_p), neg_sub, max_comm α' α,
        dist_comm (g⁻¹ • p₀) p₀] at hbd2
      have htri := dist_triangle x (g⁻¹ • p₀) a
      have hbd1 := PaperLib.Metric.dist_le_of_gromovProduct_le hδ hp₀ ha
      rw [abs_of_nonpos (sub_nonpos.mpr hpa_ord), neg_sub, max_self] at hbd1
      rw [_root_.Metric.gromovProduct_eq]; linarith
    have htri := hδ.le_gromovProduct p₀ (g⁻¹ • p₀) u₁ a
    rw [_root_.Metric.gromovProduct_comm p₀ (g⁻¹ • p₀) u₁] at htri
    have hlt : max α α' + α + 3 * δ < _root_.Metric.gromovProduct p₀ u₁ (g⁻¹ • p₀) := by
      have hd_inv : dist p₀ (g⁻¹ • p₀) = dist p₀ (g • p₀) := by
        rw [← dist_smul g p₀ (g⁻¹ • p₀), smul_inv_smul, dist_comm]
      linarith
    have hu1_a : _root_.Metric.gromovProduct p₀ u₁ a ≤ max α α' + α + 3 * δ := by
      by_contra! hgt; linarith [lt_min hlt hgt]
    rw [_root_.Metric.gromovProduct_eq, dist_comm p₀ u₁] at hu1_a; linarith
  have hord_pw : dist u₁ p₀ ≤ dist u₁ w := by
    by_contra! hlt
    have hpa := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hu₁v₁_p hu₁v₁_a hord_pa
      (by linarith)
    have htri := dist_triangle u₁ w a; linarith
  have hord_wa : dist u₁ w ≤ dist u₁ a := by
    have hw_u2_a : _root_.Metric.gromovProduct w u₂ a ≤ C + 2 * δ := by
      simpa only [zpow_zero, one_smul, zpow_neg, zpow_natCast, ← inv_pow] using
        orbit_chain_gromovProduct_le hδ hmove_a hopp_a
          (i := -(N : ℤ)) (k := -(k : ℤ)) (n := 0) (by omega) (by omega)
    have hgp_u1_u2 : D + C + 5 * δ ≤ _root_.Metric.gromovProduct w u₂ u₁ := by
      have htri := dist_triangle w u₁ u₂
      rw [_root_.Metric.gromovProduct_eq, dist_comm u₂ u₁, hu₁u₂]; linarith
    have htri := hδ.le_gromovProduct w u₂ u₁ a
    have hgp_u1_a : _root_.Metric.gromovProduct w u₁ a ≤ C + 3 * δ := by
      by_contra! hgt
      linarith [lt_min (by linarith : C + 3 * δ < _root_.Metric.gromovProduct w u₂ u₁) hgt]
    rw [_root_.Metric.gromovProduct_eq, dist_comm w u₁] at hgp_u1_a; linarith
  have hdpw := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hu₁v₁_p hu₁v₁_w hord_pw
    (by linarith [hk_p])
  have hdwa := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hu₁v₁_w hu₁v₁_a hord_wa
    (by linarith [hk_a])
  have htri_u := dist_triangle u₁ p₀ a
  rw [_root_.Metric.gromovProduct_eq, dist_comm w p₀]; linarith

private lemma commutator_q0_bounds {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] {δ d α s L : ℝ}
    (hδ : _root_.Metric.IsGromovHyperbolicWith δ X)
    (hs : 110 * δ + 25 * α < s) (hL : 300 * δ + 25 * α < L) (hd : 120 * δ + 30 * α < d)
    {x y p₀ z : X} {γ₀ : Γ} {m j : ℕ}
    (hγx : dist (γ₀ • x) x ≤ d) (hγy : dist (γ₀ • y) y ≤ d)
    (hp₀ : _root_.Metric.gromovProduct p₀ x y ≤ α) (hz : _root_.Metric.gromovProduct z x y ≤ α)
    (hxp₀_low : d + α + 2 * δ < dist x p₀) (hxp₀_high : dist x p₀ ≤ d + 3 * δ + 2 * α)
    (hp₀y : d + α + 2 * δ < dist p₀ y)
    (hxz : (m + 2 : ℝ) * d + 21 * δ + 10 * α ≤ dist x z)
    (hzy : d + α + 2 * δ < dist z y)
    (hγ_p : dist x p₀ + s < dist x (γ₀ • p₀)) (hγ_z : dist x z + s < dist x (γ₀ • z))
    (hℓ_γ : L < stableTranslationLength x γ₀) (hj : j ≤ m) :
    let q₀ : X := (γ₀⁻¹ ^ j) • z
    2 * d + 21 * δ + 10 * α ≤ dist x q₀ ∧
    _root_.Metric.gromovProduct q₀ x y ≤ 16 * δ + 5 * α ∧
    d + α + 2 * δ < dist q₀ y ∧
    (j ≠ 0 → d + 268 * δ + 14 * α < dist q₀ y) ∧
    dist x q₀ ≤ dist x z := by
  intro q₀
  have hα_nn : 0 ≤ α := (_root_.Metric.gromovProduct_nonneg p₀ x y).trans hp₀
  have hδ_nn : 0 ≤ δ := hδ.nonneg
  have hlox_γ : IsLoxodromic X γ₀ := ⟨x, by linarith⟩
  have hγ_le_d : stableTranslationLength x γ₀ ≤ d :=
    (stableTranslationLength_le_dist x γ₀).trans (by rw [dist_comm]; exact hγx)
  have hxz_low : d + α + 2 * δ < dist x z := by
    have hmd : (2 : ℝ) * d ≤ (m + 2 : ℝ) * d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left 2 m) (by linarith)
    linarith
  have hxq₀ : 2 * d + 21 * δ + 10 * α ≤ dist x q₀ := by
    have h1 := dist_inv_pow_smul_ge hγx j z
    have hjm : (j : ℝ) * d ≤ (m : ℝ) * d :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by linarith)
    linarith
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · refine ⟨hxq₀, ?_, ?_, fun h ↦ absurd rfl h, ?_⟩
    · simpa only [pow_zero, one_smul, q₀] using hz.trans (by linarith)
    · simpa only [pow_zero, one_smul, q₀] using hzy
    · simp only [pow_zero, one_smul, q₀, le_refl]
  · have hgp_γp_inv := gromovProduct_smul_le hδ (dist_inv_smul_self_le hγx)
      (dist_inv_smul_self_le hγy) hp₀ hxp₀_low hp₀y
    have hgp_γp := gromovProduct_smul_le hδ hγx hγy hp₀ hxp₀_low hp₀y
    have hγ_p_inv := dist_inv_smul_endpoint_le hδ hγx hp₀ hgp_γp (by linarith) (by linarith)
    have hmove_γp : s < dist p₀ (γ₀ • p₀) := by have := dist_triangle x p₀ (γ₀ • p₀); linarith
    have hmove_γz : s < dist z (γ₀ • z) := by have := dist_triangle x z (γ₀ • z); linarith
    have hopp_γp := gromovProduct_inv_smul_self_smul_le hδ hγx hγy hp₀ hxp₀_low hp₀y hγ_p
      (by linarith)
    have hopp_γz := gromovProduct_inv_smul_self_smul_le hδ hγx hγy hz hxz_low hzy hγ_z
      (by linarith)
    have hpa_ord : dist x p₀ ≤ dist x z := by
      have : (0 : ℝ) ≤ (m + 1 : ℝ) * d := mul_nonneg (by positivity) (by linarith)
      linarith
    have hpz_big : (m + 1 : ℝ) * d + 18 * δ + 8 * α ≤ dist p₀ z := by
      have := dist_triangle x p₀ z; linarith
    have hj_len : dist q₀ z ≤ (j : ℝ) * d + 10 * δ + 4 * α := by
      have h2 := dist_inv_pow_le_mul_stableTranslationLength hδ (C := 2 * α + 3 * δ)
        (by linarith) hopp_γz x j
      rw [dist_comm z q₀] at h2
      have h3 : (j : ℝ) * stableTranslationLength x γ₀ ≤ (j : ℝ) * d :=
        mul_le_mul_of_nonneg_left hγ_le_d (Nat.cast_nonneg j)
      linarith
    have hq₀z_low : L < dist q₀ z := by
      have h1 := mul_stableTranslationLength_le_dist_pow z γ₀⁻¹ j
      rw [stableTranslationLength_inv, ← stableTranslationLength_indep_basepoint x z γ₀] at h1
      have h2 : (1 : ℝ) * stableTranslationLength x γ₀ ≤
          (j : ℝ) * stableTranslationLength x γ₀ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hjpos) (by linarith)
      rw [dist_comm]; linarith
    have hbd_pz : dist q₀ z + 2 * (2 * α + 3 * δ) + 6 * δ < dist p₀ z := by
      have hjm : (j : ℝ) * d ≤ (m : ℝ) * d :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by linarith)
      linarith
    have hpq₀ : 2 * (2 * α + 3 * δ) + 10 * δ < dist p₀ q₀ := by
      have := dist_triangle x p₀ q₀; linarith
    have hstay := interior_orbit_stay_near hδ (α := α) (α' := α + 2 * δ) (C := 2 * α + 3 * δ)
      hp₀ hz hpa_ord (by linarith) (by rw [max_eq_right (by linarith)]; linarith)
      (by linarith) hgp_γp_inv hopp_γp (by linarith) hopp_γz hlox_γ
      (by rw [max_eq_right (by linarith)]; linarith) j hpq₀ (by linarith) hbd_pz
    have hstay_xy : _root_.Metric.gromovProduct q₀ x y ≤ 16 * δ + 5 * α := by
      have htr := PaperLib.Metric.gromovProduct_between_transfer hδ hstay hp₀ hz
      rw [max_self] at htr; linarith
    have hord_q₀z : dist x q₀ ≤ dist x z := by
      by_contra! hord
      have h4 := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hz hstay_xy hord.le
        (by rw [dist_comm]; linarith)
      have hpz_ub := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hp₀ hz hpa_ord
        (by linarith)
      have htri := dist_triangle x p₀ q₀
      rw [_root_.Metric.gromovProduct_eq, dist_comm q₀ p₀] at hstay
      rw [dist_comm z q₀] at h4
      linarith
    have hxq₀_le : dist x q₀ ≤ dist x z - dist q₀ z + 34 * δ + 10 * α := by
      have h4 := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hstay_xy hz hord_q₀z
        (by linarith)
      linarith
    have hq₀y : dist q₀ y ≥ dist z y + dist q₀ z - 34 * δ - 12 * α := by
      have htri := dist_triangle x q₀ y
      have hz_eq := hz; rw [_root_.Metric.gromovProduct_eq, dist_comm z x] at hz_eq
      linarith
    exact ⟨hxq₀, hstay_xy, by linarith, fun _ ↦ by linarith, hord_q₀z⟩

private lemma commutator_q1_q2_bounds {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] {δ d α s L : ℝ}
    (hδ : _root_.Metric.IsGromovHyperbolicWith δ X)
    (hs : 110 * δ + 25 * α < s) (hL : 300 * δ + 25 * α < L) (hd : 120 * δ + 30 * α < d)
    {x y p₀ z : X} {τ₀ γ₀ : Γ} {m j : ℕ}
    (hτx : dist (τ₀ • x) x ≤ d) (hτy : dist (τ₀ • y) y ≤ d)
    (hγx : dist (γ₀ • x) x ≤ d) (hγy : dist (γ₀ • y) y ≤ d)
    (hp₀ : _root_.Metric.gromovProduct p₀ x y ≤ α) (hz : _root_.Metric.gromovProduct z x y ≤ α)
    (hxp₀_low : d + α + 2 * δ < dist x p₀) (hxp₀_high : dist x p₀ ≤ d + 3 * δ + 2 * α)
    (hp₀y : d + α + 2 * δ < dist p₀ y)
    (hxz : (m + 2 : ℝ) * d + 21 * δ + 10 * α ≤ dist x z) (hzy : d + α + 2 * δ < dist z y)
    (hτ_p : dist x p₀ + s < dist x (τ₀ • p₀))
    (hγ_p : dist x p₀ + s < dist x (γ₀ • p₀)) (hγ_z : dist x z + s < dist x (γ₀ • z))
    (hℓ_γ : L < stableTranslationLength x γ₀) (hj : j ≤ m)
    (hxq₀ : 2 * d + 21 * δ + 10 * α ≤ dist x ((γ₀⁻¹ ^ j) • z))
    (hq₀_gp : _root_.Metric.gromovProduct ((γ₀⁻¹ ^ j) • z) x y ≤ 16 * δ + 5 * α)
    (hq₀y_pos : j ≠ 0 → d + 268 * δ + 14 * α < dist ((γ₀⁻¹ ^ j) • z) y)
    (hord_q₀z : dist x ((γ₀⁻¹ ^ j) • z) ≤ dist x z) :
    let q₀ : X := (γ₀⁻¹ ^ j) • z
    let q₁ : X := γ₀⁻¹ • q₀
    let q₂ : X := τ₀⁻¹ • q₁
    d + 21 * δ + 10 * α ≤ dist x q₁ ∧
    21 * δ + 10 * α ≤ dist x q₂ ∧
    _root_.Metric.gromovProduct q₁ x y ≤ 18 * δ + 5 * α ∧
    d + 266 * δ + 14 * α < dist q₁ y ∧
    _root_.Metric.gromovProduct q₂ x y ≤ 20 * δ + 5 * α ∧
    dist x q₁ < dist x q₀ - (106 * δ + 9 * α) ∧
    dist x q₂ < dist x q₁ - (86 * δ + 21 * α) ∧
    d + 316 * δ + 25 * α < dist q₂ y := by
  intro q₀ q₁ q₂
  have hα_nn : 0 ≤ α := (_root_.Metric.gromovProduct_nonneg p₀ x y).trans hp₀
  have hδ_nn : 0 ≤ δ := hδ.nonneg
  have hxz_low : d + α + 2 * δ < dist x z := by
    have hmd : (2 : ℝ) * d ≤ (m + 2 : ℝ) * d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left 2 m) (by linarith)
    linarith
  have hq₁_eq : q₁ = (γ₀⁻¹ ^ (j + 1)) • z := by simp only [q₁, q₀, ← mul_smul, ← pow_succ']
  have hxq₁ : d + 21 * δ + 10 * α ≤ dist x q₁ := by
    rw [hq₁_eq]
    have h1 := dist_inv_pow_smul_ge hγx (j + 1) z
    have hjm : ((j + 1 : ℕ) : ℝ) * d ≤ ((m + 1 : ℕ) : ℝ) * d :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_succ hj)) (by linarith)
    push_cast at h1 hjm; linarith
  have hxq₂ : 21 * δ + 10 * α ≤ dist x q₂ := by
    have h1 := dist_inv_pow_smul_ge hτx 1 q₁
    simp only [pow_one, Nat.cast_one, one_mul] at h1; linarith
  have hgp_τp := gromovProduct_smul_le hδ hτx hτy hp₀ hxp₀_low hp₀y
  have hgp_γp := gromovProduct_smul_le hδ hγx hγy hp₀ hxp₀_low hp₀y
  have hgp_γz := gromovProduct_smul_le hδ hγx hγy hz hxz_low hzy
  have hgp_γz_inv := gromovProduct_smul_le hδ (dist_inv_smul_self_le hγx)
    (dist_inv_smul_self_le hγy) hz hxz_low hzy
  have hτ_p_inv := dist_inv_smul_endpoint_le hδ hτx hp₀ hgp_τp (by linarith) (by linarith)
  have hγ_z_inv := dist_inv_smul_endpoint_le hδ hγx hz hgp_γz (by linarith) (by linarith)
  have hmove_τp : s < dist p₀ (τ₀ • p₀) := by have := dist_triangle x p₀ (τ₀ • p₀); linarith
  have hmove_γz : s < dist z (γ₀ • z) := by have := dist_triangle x z (γ₀ • z); linarith
  have hγp_fwd_strong : dist x p₀ + (L - 2 * α - 2 * δ) < dist x (γ₀ • p₀) := by
    have hdist_γp : L < dist p₀ (γ₀ • p₀) := by
      have h := mul_stableTranslationLength_le_dist_pow p₀ γ₀ 1
      rw [pow_one, Nat.cast_one, one_mul, ← stableTranslationLength_indep_basepoint x p₀ γ₀] at h
      linarith
    have h4 := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hp₀ hgp_γp
      (by linarith) (by linarith)
    linarith
  have hxq₁_lt : dist x q₁ < dist x q₀ - (106 * δ + 9 * α) := by
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simpa only [pow_zero, one_smul, q₁, q₀] using (by linarith : dist x (γ₀⁻¹ • z) < _)
    · have hq₀y_big := hq₀y_pos hjpos.ne'
      have hdpq₀ : d + 18 * δ + 8 * α ≤ dist p₀ q₀ := by have := dist_triangle x p₀ q₀; linarith
      have hq₀_fwd : dist x (γ₀ • q₀) ≥ dist x q₀ + (L - 4 * α - 8 * δ) := by
        have htr := dist_smul_endpoint_ge_of_shift_of_dist_gt hδ hγx hγy hp₀ hq₀_gp
          hxp₀_low hp₀y (by linarith) (by linarith) (by linarith)
          (by rw [max_eq_right (by linarith)]; linarith) hγp_fwd_strong (by linarith)
        linarith
      have hgp_γq₀ := gromovProduct_smul_le hδ hγx hγy hq₀_gp (by linarith) (by linarith)
      have hinv := dist_inv_smul_endpoint_le hδ hγx hq₀_gp hgp_γq₀ (by linarith) (by linarith)
      have hmove_q₀ : L - 4 * α - 8 * δ ≤ dist q₀ (γ₀ • q₀) := by
        have := dist_triangle x q₀ (γ₀ • q₀); linarith
      linarith
  have hgp1 : _root_.Metric.gromovProduct q₁ x y ≤ 18 * δ + 5 * α := by
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simpa only [pow_zero, one_smul, q₁, q₀] using hgp_γz_inv.trans (by linarith)
    · have hq₀y_big := hq₀y_pos hjpos.ne'
      have hsm := gromovProduct_smul_le hδ (dist_inv_smul_self_le hγx)
        (dist_inv_smul_self_le hγy) hq₀_gp (by linarith) (by linarith)
      linarith
  have hq₁y : d + 266 * δ + 14 * α < dist q₁ y := by
    have h1 := mul_stableTranslationLength_le_dist_pow z γ₀⁻¹ (j + 1)
    rw [stableTranslationLength_inv, ← stableTranslationLength_indep_basepoint x z γ₀] at h1
    rw [← hq₁_eq, dist_comm] at h1
    have htri := dist_triangle x q₁ y
    have hz_eq := hz; rw [_root_.Metric.gromovProduct_eq, dist_comm z x] at hz_eq
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · have hq₁z : L < dist q₁ z := by
        have : (1 : ℝ) * stableTranslationLength x γ₀ = ((0 + 1 : ℕ) : ℝ) *
            stableTranslationLength x γ₀ := by simp
        linarith
      have hgp1_0 : _root_.Metric.gromovProduct q₁ x y ≤ α + 2 * δ := by
        simpa only [pow_zero, one_smul, q₁, q₀] using hgp_γz_inv
      have h4 := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hgp1_0 hz
        (by linarith) (by linarith)
      linarith
    · have hq₁z : 2 * L < dist q₁ z := by
        have h2 : (2 : ℝ) * stableTranslationLength x γ₀ ≤
            ((j + 1 : ℕ) : ℝ) * stableTranslationLength x γ₀ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 ≤ j + 1)) (by linarith)
        linarith
      have h4 := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hgp1 hz
        (by linarith) (by linarith)
      linarith
  have hq₂_gp : _root_.Metric.gromovProduct q₂ x y ≤ 20 * δ + 5 * α := by
    have hsm := gromovProduct_smul_le hδ (dist_inv_smul_self_le hτx)
      (dist_inv_smul_self_le hτy) hgp1 (by linarith) (by linarith)
    linarith
  have hq₂_ord : dist x q₂ < dist x q₁ - (86 * δ + 21 * α) := by
    have htri := dist_triangle x (τ₀⁻¹ • p₀) q₂
    have hiso : dist (τ₀⁻¹ • p₀) q₂ = dist p₀ q₁ := dist_smul τ₀⁻¹ p₀ q₁
    rcases le_or_gt (dist p₀ q₁) (38 * δ + 10 * α) with hsmall | hbig
    · linarith
    · have h4 := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hp₀ hgp1
        (by linarith) (by linarith)
      linarith
  have hq₂y_big : d + 316 * δ + 25 * α < dist q₂ y := by
    have htri := dist_triangle x q₂ y
    have hgp1' := hgp1; rw [_root_.Metric.gromovProduct_eq, dist_comm q₁ x] at hgp1'
    linarith
  exact ⟨hxq₁, hxq₂, hgp1, hq₁y, hq₂_gp, hxq₁_lt, hq₂_ord, hq₂y_big⟩

private lemma commutator_q3_gp_near {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] {δ d α s L : ℝ}
    (hδ : _root_.Metric.IsGromovHyperbolicWith δ X)
    (hs : 110 * δ + 25 * α < s) (hL : 300 * δ + 25 * α < L)
    {x y z : X} {τ₀ γ₀ : Γ} {j : ℕ}
    (hγx : dist (γ₀ • x) x ≤ d) (hγy : dist (γ₀ • y) y ≤ d)
    (hz : _root_.Metric.gromovProduct z x y ≤ α)
    (hxz_low : d + α + 2 * δ < dist x z) (hzy : d + α + 2 * δ < dist z y)
    (hγ_z : dist x z + s < dist x (γ₀ • z)) (hℓ_γ : L < stableTranslationLength x γ₀)
    (hq₀_gp : _root_.Metric.gromovProduct ((γ₀⁻¹ ^ j) • z) x y ≤ 16 * δ + 5 * α)
    (hq₁_gp : _root_.Metric.gromovProduct (γ₀⁻¹ • ((γ₀⁻¹ ^ j) • z)) x y ≤ 18 * δ + 5 * α)
    (hq₂_gp : _root_.Metric.gromovProduct (τ₀⁻¹ • (γ₀⁻¹ • ((γ₀⁻¹ ^ j) • z))) x y ≤ 20 * δ + 5 * α)
    (hq₂_ord : dist x (τ₀⁻¹ • (γ₀⁻¹ • ((γ₀⁻¹ ^ j) • z))) <
      dist x (γ₀⁻¹ • ((γ₀⁻¹ ^ j) • z)) - (86 * δ + 21 * α))
    (hr_sm : d - stableTranslationLength x γ₀ ≤ 35 * δ + 6 * α) :
    _root_.Metric.gromovProduct (γ₀ • (τ₀⁻¹ • (γ₀⁻¹ • ((γ₀⁻¹ ^ j) • z)))) x y ≤
      43.5 * δ + 10 * α := by
  have hα_nn : 0 ≤ α := (_root_.Metric.gromovProduct_nonneg z x y).trans hz
  have hδ_nn : 0 ≤ δ := hδ.nonneg
  set q₀ : X := (γ₀⁻¹ ^ j) • z; set q₁ : X := γ₀⁻¹ • q₀; set q₂ : X := τ₀⁻¹ • q₁
  have hq₀_eq : q₀ = γ₀ • q₁ := by simp only [q₁, smul_inv_smul]
  have hq₂q₁_dist : 86 * δ + 21 * α < dist q₂ q₁ := by have := dist_triangle x q₂ q₁; linarith
  have hgp_γz_inv := gromovProduct_smul_le hδ (dist_inv_smul_self_le hγx)
    (dist_inv_smul_self_le hγy) hz hxz_low hzy
  have hgp_γz := gromovProduct_smul_le hδ hγx hγy hz hxz_low hzy
  have hγ_z_inv := dist_inv_smul_endpoint_le hδ hγx hz hgp_γz (by linarith) (by linarith)
  have hmove_γz : s < dist z (γ₀ • z) := by have := dist_triangle x z (γ₀ • z); linarith
  have hγx_y : dist (γ₀ • x) y ≤ dist x y - stableTranslationLength x γ₀ + 6 * δ + 4 * α := by
    have h1 : dist (γ₀ • x) z = dist x (γ₀⁻¹ • z) := by
      rw [← dist_smul γ₀ x (γ₀⁻¹ • z), smul_inv_smul]
    have h_z_inv : dist (γ₀⁻¹ • z) z ≥ stableTranslationLength x γ₀ := by
      have h := mul_stableTranslationLength_le_dist_pow z γ₀⁻¹ 1
      rw [pow_one, stableTranslationLength_inv, ← stableTranslationLength_indep_basepoint x z γ₀,
        Nat.cast_one, one_mul, dist_comm] at h; exact h
    have h4 := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hgp_γz_inv hz
      (by linarith) (by linarith)
    have htri := dist_triangle (γ₀ • x) z y
    have hz_eq := hz; rw [_root_.Metric.gromovProduct_eq, dist_comm z x] at hz_eq; linarith
  have hγx_gp : _root_.Metric.gromovProduct (γ₀ • x) x y ≤ 20.5 * δ + 5 * α := by
    rw [_root_.Metric.gromovProduct_eq]; linarith
  have hq₁₂_gp : _root_.Metric.gromovProduct q₂ x q₁ ≤ 21 * δ + 5 * α := by
    have h4 := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hq₂_gp hq₁_gp
      (by linarith) (by linarith)
    rw [_root_.Metric.gromovProduct_eq, dist_comm q₂ x]; linarith
  have hq₃_iso : _root_.Metric.gromovProduct (γ₀ • q₂) (γ₀ • x) q₀ ≤ 21 * δ + 5 * α := by
    rw [hq₀_eq]; simpa only [_root_.Metric.gromovProduct_eq, dist_smul] using hq₁₂_gp
  have htr := PaperLib.Metric.gromovProduct_between_transfer hδ hq₃_iso hγx_gp hq₀_gp
  have hmax : max (20.5 * δ + 5 * α) (16 * δ + 5 * α) ≤ 20.5 * δ + 5 * α :=
    max_le (le_refl _) (by linarith)
  linarith

private lemma commutator_q3_gp_far {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] {δ d α s L : ℝ}
    (hδ : _root_.Metric.IsGromovHyperbolicWith δ X)
    (hs : 110 * δ + 25 * α < s) (hL : 300 * δ + 25 * α < L)
    {x y z : X} {τ₀ γ₀ : Γ} {m j : ℕ}
    (hτx : dist (τ₀ • x) x ≤ d) (hτy : dist (τ₀ • y) y ≤ d)
    (hγx : dist (γ₀ • x) x ≤ d) (hγy : dist (γ₀ • y) y ≤ d)
    (hz : _root_.Metric.gromovProduct z x y ≤ α)
    (hxz : (m + 2 : ℝ) * d + 21 * δ + 10 * α ≤ dist x z) (hzy : d + α + 2 * δ < dist z y)
    (hγ_z : dist x z + s < dist x (γ₀ • z)) (hℓ_γ : L < stableTranslationLength x γ₀) (hj : j ≤ m)
    (hq₀_gp : _root_.Metric.gromovProduct ((γ₀⁻¹ ^ j) • z) x y ≤ 16 * δ + 5 * α)
    (hq₁_gp : _root_.Metric.gromovProduct (γ₀⁻¹ • ((γ₀⁻¹ ^ j) • z)) x y ≤ 18 * δ + 5 * α)
    (hq₁y : d + 266 * δ + 14 * α < dist (γ₀⁻¹ • ((γ₀⁻¹ ^ j) • z)) y)
    (hq₂_gp : _root_.Metric.gromovProduct (τ₀⁻¹ • (γ₀⁻¹ • ((γ₀⁻¹ ^ j) • z))) x y ≤ 20 * δ + 5 * α)
    (hxq₁_lt : dist x (γ₀⁻¹ • ((γ₀⁻¹ ^ j) • z)) < dist x ((γ₀⁻¹ ^ j) • z) - (106 * δ + 9 * α))
    (hq₂_ord : dist x (τ₀⁻¹ • (γ₀⁻¹ • ((γ₀⁻¹ ^ j) • z))) <
      dist x (γ₀⁻¹ • ((γ₀⁻¹ ^ j) • z)) - (86 * δ + 21 * α))
    (hq₂y_big : d + 316 * δ + 25 * α < dist (τ₀⁻¹ • (γ₀⁻¹ • ((γ₀⁻¹ ^ j) • z))) y)
    (hr_bg : 35 * δ + 6 * α < d - stableTranslationLength x γ₀) :
    _root_.Metric.gromovProduct (γ₀ • (τ₀⁻¹ • (γ₀⁻¹ • ((γ₀⁻¹ ^ j) • z)))) x y ≤
      43.5 * δ + 10 * α := by
  have hα_nn : 0 ≤ α := (_root_.Metric.gromovProduct_nonneg z x y).trans hz
  have hδ_nn : 0 ≤ δ := hδ.nonneg
  set q₀ : X := (γ₀⁻¹ ^ j) • z; set q₁ : X := γ₀⁻¹ • q₀; set q₂ : X := τ₀⁻¹ • q₁
  have hq₁_eq : q₁ = (γ₀⁻¹ ^ (j + 1)) • z := by simp only [q₁, q₀, ← mul_smul, ← pow_succ']
  have hq₀_eq : q₀ = γ₀ • q₁ := by simp only [q₁, smul_inv_smul]
  have hq₂q₁_dist : 86 * δ + 21 * α < dist q₂ q₁ := by have := dist_triangle x q₂ q₁; linarith
  have hq₃y_big : 316 * δ + 25 * α < dist (γ₀ • q₂) y := by
    have htri := dist_triangle (γ₀ • q₂) y (γ₀ • y)
    rw [dist_smul γ₀ q₂ y, dist_comm y (γ₀ • y)] at htri; linarith
  have hxz_low : d + α + 2 * δ < dist x z := by
    have hmd : (2 : ℝ) * d ≤ (m + 2 : ℝ) * d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left 2 m) (by linarith)
    linarith
  have hmove_γz : s < dist z (γ₀ • z) := by have := dist_triangle x z (γ₀ • z); linarith
  have hopp_γz := gromovProduct_inv_smul_self_smul_le hδ hγx hγy hz hxz_low hzy hγ_z (by linarith)
  have hq₁_sub_q₂ : dist x q₁ - dist x q₂ ≤ d := by
    have htri := dist_triangle (τ₀⁻¹ • x) x (τ₀⁻¹ • q₁)
    rw [dist_smul τ₀⁻¹ x q₁] at htri; linarith [dist_inv_smul_self_le hτx]
  have hq₁_dist_z : dist q₁ z ≤ ((j + 1 : ℕ) : ℝ) * stableTranslationLength x γ₀ +
      10 * δ + 4 * α := by
    have h1 := dist_inv_pow_le_mul_stableTranslationLength hδ (C := 2 * α + 3 * δ)
      (by linarith) hopp_γz x (j + 1)
    rw [dist_comm z, ← hq₁_eq] at h1; linarith
  have h_st : stableTranslationLength x γ₀ ≤ dist q₁ q₀ := by
    have h := mul_stableTranslationLength_le_dist_pow q₁ γ₀ 1
    rw [pow_one, Nat.cast_one, one_mul, ← stableTranslationLength_indep_basepoint x q₁ γ₀,
      ← hq₀_eq] at h; exact h
  rcases eq_or_lt_of_le (Nat.zero_le m) with hm0 | hmpos
  · subst hm0
    have hj0 : j = 0 := by omega
    subst hj0
    have hq₀z : q₀ = z := by simp only [pow_zero, one_smul, q₀]
    have hq₁_0 : dist q₁ z ≤ stableTranslationLength x γ₀ + 10 * δ + 4 * α := by
      simpa only [zero_add, Nat.cast_one, one_mul] using hq₁_dist_z
    have hq₁_low0 : d + (d - stableTranslationLength x γ₀) + 11 * δ + 6 * α ≤ dist x q₁ := by
      have htri := dist_triangle x q₁ z; rw [Nat.cast_zero] at hxz; linarith
    have hq₂_low0 : (d - stableTranslationLength x γ₀) + 11 * δ + 6 * α ≤ dist x q₂ := by linarith
    have hq₁_gp0 : _root_.Metric.gromovProduct q₁ x y ≤ α + 2 * δ := by
      rw [show q₁ = γ₀⁻¹ • z by simp only [q₁, hq₀z]]
      exact gromovProduct_smul_le hδ (dist_inv_smul_self_le hγx) (dist_inv_smul_self_le hγy)
        hz hxz_low hzy
    have hq₂_gp0 : _root_.Metric.gromovProduct q₂ x y ≤ α + 4 * δ := by
      have := gromovProduct_smul_le hδ (dist_inv_smul_self_le hτx) (dist_inv_smul_self_le hτy)
        hq₁_gp0 (by linarith) (by linarith)
      linarith
    have hq₃_x0 : dist x (γ₀ • q₂) ≥
        dist x q₂ + stableTranslationLength x γ₀ - 16 * δ - 4 * α := by
      have h4 := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hq₁_gp0 hz
        (by rw [← hq₀z]; linarith) (by rw [← hq₀z]; linarith)
      have h4b := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hq₂_gp0 hq₁_gp0
        (by linarith) (by linarith)
      have htri := dist_triangle x (γ₀ • q₂) q₀
      have heq : dist (γ₀ • q₂) q₀ = dist q₂ q₁ := by rw [hq₀_eq, dist_smul]
      rw [hq₀z] at h_st htri heq; linarith
    have hsm := gromovProduct_smul_of_sum_gt hδ hγx hγy hq₂_gp0 (by linarith) (by linarith)
    linarith
  · have hq₁_low : d + 2 * (d - stableTranslationLength x γ₀) + 11 * δ + 6 * α ≤ dist x q₁ := by
      have htri := dist_triangle x q₁ z
      have hjm : ((j + 1 : ℕ) : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hj
      have h1 : (m + 1 : ℝ) * (d - stableTranslationLength x γ₀) ≥
          2 * (d - stableTranslationLength x γ₀) := by
        have : (2 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hmpos
        nlinarith
      have h2 : ((j + 1 : ℕ) : ℝ) * stableTranslationLength x γ₀ ≤
          (m + 1 : ℝ) * stableTranslationLength x γ₀ :=
        mul_le_mul_of_nonneg_right hjm (by linarith)
      linarith
    have hq₂_low : 2 * (d - stableTranslationLength x γ₀) + 11 * δ + 6 * α ≤ dist x q₂ := by
      linarith
    have hq₃_x : dist x (γ₀ • q₂) ≥
        dist x q₂ + stableTranslationLength x γ₀ - 80 * δ - 20 * α := by
      have h4a := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hq₁_gp hq₀_gp
        (by linarith) (by linarith)
      have h4b := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hq₂_gp hq₁_gp
        (by linarith) (by linarith)
      have htri := dist_triangle x (γ₀ • q₂) q₀
      have heq : dist (γ₀ • q₂) q₀ = dist q₂ q₁ := by rw [hq₀_eq, dist_smul]
      linarith only [h4a, h4b, htri, heq, h_st]
    have hsm := gromovProduct_smul_of_sum_gt hδ hγx hγy hq₂_gp
      (by linarith only [hq₂_low, hq₃_x, hr_bg, hα_nn, hδ_nn])
      (by linarith only [hq₂y_big, hq₃y_big, hα_nn, hδ_nn])
    linarith only [hsm, hα_nn, hδ_nn]

private lemma commutator_q3_y_bounds {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] {δ d α : ℝ}
    (hδ : _root_.Metric.IsGromovHyperbolicWith δ X) (hα_nn : 0 ≤ α) (hd : 120 * δ + 30 * α < d)
    {x y z : X} {τ₀ γ₀ : Γ} {j : ℕ} (hγy : dist (γ₀ • y) y ≤ d)
    (hγ_z_gp : _root_.Metric.gromovProduct (γ₀⁻¹ • z) x y ≤ α + 2 * δ)
    (hq₀y : d + α + 2 * δ < dist ((γ₀⁻¹ ^ j) • z) y)
    (hq₀y_pos : j ≠ 0 → d + 268 * δ + 14 * α < dist ((γ₀⁻¹ ^ j) • z) y)
    (hq₁_gp : _root_.Metric.gromovProduct (γ₀⁻¹ • ((γ₀⁻¹ ^ j) • z)) x y ≤ 18 * δ + 5 * α)
    (hq₁y : d + 266 * δ + 14 * α < dist (γ₀⁻¹ • ((γ₀⁻¹ ^ j) • z)) y)
    (hq₂_ord : dist x (τ₀⁻¹ • (γ₀⁻¹ • ((γ₀⁻¹ ^ j) • z))) <
      dist x (γ₀⁻¹ • ((γ₀⁻¹ ^ j) • z)) - (86 * δ + 21 * α))
    (hq₃_gp : _root_.Metric.gromovProduct (γ₀ • (τ₀⁻¹ • (γ₀⁻¹ • ((γ₀⁻¹ ^ j) • z)))) x y ≤
      43.5 * δ + 10 * α) :
    d + 60 * δ + 14 * α < dist (γ₀ • (τ₀⁻¹ • (γ₀⁻¹ • ((γ₀⁻¹ ^ j) • z)))) y ∧
      dist x (γ₀ • (τ₀⁻¹ • (γ₀⁻¹ • ((γ₀⁻¹ ^ j) • z)))) - dist x ((γ₀⁻¹ ^ j) • z) +
        dist ((γ₀⁻¹ ^ j) • z) (γ₀ • (τ₀⁻¹ • (γ₀⁻¹ • ((γ₀⁻¹ ^ j) • z)))) ≤
          127 * δ + 30 * α := by
  have hδ_nn : 0 ≤ δ := hδ.nonneg
  set q₀ : X := (γ₀⁻¹ ^ j) • z; set q₁ : X := γ₀⁻¹ • q₀
  set q₂ : X := τ₀⁻¹ • q₁; set q₃ : X := γ₀ • q₂
  have hq₀_eq : q₀ = γ₀ • q₁ := by simp only [q₁, smul_inv_smul]
  have hq₂q₁_dist : 86 * δ + 21 * α < dist q₂ q₁ := by have := dist_triangle x q₂ q₁; linarith
  have hq₃q₀_eq : dist q₃ q₀ = dist q₂ q₁ := by rw [hq₀_eq]; exact dist_smul γ₀ q₂ q₁
  have hhy_γy : 190 * δ + 20 * α < _root_.Metric.gromovProduct q₀ y (γ₀ • y) := by
    have h1 : dist q₀ (γ₀ • y) = dist q₁ y := by rw [hq₀_eq, dist_smul]
    rw [_root_.Metric.gromovProduct_eq, h1, dist_comm y (γ₀ • y)]; linarith
  have hq₃_y_from_gp : ∀ {α₁ : ℝ}, _root_.Metric.gromovProduct q₁ x y ≤ α₁ →
      2 * α₁ + 2 * δ < dist q₂ q₁ → α₁ + 2 * δ ≤ 190 * δ + 20 * α →
      dist q₃ y ≥ dist q₀ y + dist q₃ q₀ - 2 * α₁ - 4 * δ := by
    intro α₁ h1 hbig hlt
    have h4 := hδ.dist_add_dist_le x y q₁ q₂
    rw [dist_comm y q₂, dist_comm y q₁] at h4; rw [dist_comm q₂ q₁] at hbig
    have hq₁y_tri : dist q₁ q₂ + dist q₁ y - dist q₂ y ≤ 2 * α₁ + 2 * δ := by
      rcases le_max_iff.mp (sub_le_iff_le_add.mpr h4) with h | h
      · rw [_root_.Metric.gromovProduct_eq, dist_comm q₁ x] at h1; linarith
      · exfalso; rw [_root_.Metric.gromovProduct_eq, dist_comm q₁ x] at h1; linarith
    have hq₃_γy : _root_.Metric.gromovProduct q₀ q₃ (γ₀ • y) ≤ α₁ + δ := by
      have heq : _root_.Metric.gromovProduct q₀ q₃ (γ₀ • y) =
          _root_.Metric.gromovProduct q₁ q₂ y := by
        rw [hq₀_eq, show q₃ = γ₀ • q₂ from rfl]
        simp only [_root_.Metric.gromovProduct_eq, dist_smul]
      rw [heq, _root_.Metric.gromovProduct_eq]; linarith
    have hq₃y_gp : _root_.Metric.gromovProduct q₀ q₃ y ≤ α₁ + 2 * δ := by
      have htri' := hδ.le_gromovProduct q₀ q₃ y (γ₀ • y)
      by_contra! hgt
      linarith [lt_min hgt (by linarith : α₁ + 2 * δ < _root_.Metric.gromovProduct q₀ y (γ₀ • y))]
    rw [_root_.Metric.gromovProduct_eq, dist_comm q₀ q₃] at hq₃y_gp; linarith
  have hq₃y_gen := hq₃_y_from_gp hq₁_gp (by linarith) (by linarith)
  have hq₃_sum : dist x q₃ - dist x q₀ + dist q₀ q₃ ≤ 127 * δ + 30 * α := by
    have htri := dist_triangle x q₀ y
    have hgp3 := hq₃_gp; rw [_root_.Metric.gromovProduct_eq, dist_comm q₃ x] at hgp3
    rw [dist_comm q₀ q₃]; linarith
  have hq₃y_lb : d + 60 * δ + 14 * α < dist q₃ y := by
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · have hq₀z : q₀ = z := by simp only [pow_zero, one_smul, q₀]
      have hq₁_gp0 : _root_.Metric.gromovProduct q₁ x y ≤ α + 2 * δ := by
        rw [show q₁ = γ₀⁻¹ • z by simp only [q₁, hq₀z]]; exact hγ_z_gp
      have hq₃y0 := hq₃_y_from_gp hq₁_gp0 (by linarith) (by linarith)
      linarith
    · have := hq₀y_pos hjpos.ne'; linarith
  exact ⟨hq₃y_lb, hq₃_sum⟩

/-- Commutator displacement bound for two oriented loxodromic isometries $\tau_0, \gamma_0$ in a
$\delta$-hyperbolic space that move endpoints $x, y$ by at most $d$ and translate interior points
$p_0, z$ forward along the segment from $x$ to $y$: the commutator
$\tau_0 \gamma_0 \tau_0^{-1} \gamma_0^{-1}$ displaces every iterate $\gamma_0^{-j} \cdot z$
($0 \le j \le m$) by at most $262\delta + 60\alpha$. -/
theorem commutator_disp_le {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] {δ d α s L : ℝ}
    (hδ : _root_.Metric.IsGromovHyperbolicWith δ X)
    (hs : 110 * δ + 25 * α < s) (hL : 300 * δ + 25 * α < L) (hd : 120 * δ + 30 * α < d)
    {x y p₀ z : X} {τ₀ γ₀ : Γ} {m : ℕ}
    (hτx : dist (τ₀ • x) x ≤ d) (hτy : dist (τ₀ • y) y ≤ d)
    (hγx : dist (γ₀ • x) x ≤ d) (hγy : dist (γ₀ • y) y ≤ d)
    (hp₀ : _root_.Metric.gromovProduct p₀ x y ≤ α) (hz : _root_.Metric.gromovProduct z x y ≤ α)
    (hxp₀_low : d + α + 2 * δ < dist x p₀) (hxp₀_high : dist x p₀ ≤ d + 3 * δ + 2 * α)
    (hp₀y : d + α + 2 * δ < dist p₀ y)
    (hxz : (m + 2 : ℝ) * d + 21 * δ + 10 * α ≤ dist x z) (hzy : d + α + 2 * δ < dist z y)
    (hτ_p : dist x p₀ + s < dist x (τ₀ • p₀)) (hτ_z : dist x z + s < dist x (τ₀ • z))
    (hγ_p : dist x p₀ + s < dist x (γ₀ • p₀)) (hγ_z : dist x z + s < dist x (γ₀ • z))
    (hℓ_γ : L < stableTranslationLength x γ₀) {j : ℕ} (hj : j ≤ m) :
    dist ((τ₀ * γ₀ * τ₀⁻¹ * γ₀⁻¹) • ((γ₀⁻¹ ^ j) • z)) ((γ₀⁻¹ ^ j) • z) ≤
      262 * δ + 60 * α := by
  have hα_nn : 0 ≤ α := (_root_.Metric.gromovProduct_nonneg p₀ x y).trans hp₀
  have hδ_nn : 0 ≤ δ := hδ.nonneg
  have hxz_low : d + α + 2 * δ < dist x z := by
    have hmd : (2 : ℝ) * d ≤ (m + 2 : ℝ) * d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left 2 m) (by linarith)
    linarith
  have hgp_γz_inv := gromovProduct_smul_le hδ (dist_inv_smul_self_le hγx)
    (dist_inv_smul_self_le hγy) hz hxz_low hzy
  obtain ⟨hxq₀, hq₀_gp, hq₀y, hq₀y_pos, hord_q₀z⟩ :=
    commutator_q0_bounds hδ hs hL hd hγx hγy hp₀ hz hxp₀_low hxp₀_high hp₀y hxz hzy
      hγ_p hγ_z hℓ_γ hj
  obtain ⟨hxq₁, hxq₂, hq₁_gp, hq₁y, hq₂_gp, hxq₁_lt, hq₂_ord, hq₂y_big⟩ :=
    commutator_q1_q2_bounds hδ hs hL hd hτx hτy hγx hγy hp₀ hz hxp₀_low hxp₀_high hp₀y hxz hzy
      hτ_p hγ_p hγ_z hℓ_γ hj hxq₀ hq₀_gp hq₀y_pos hord_q₀z
  have hq₃_gp : _root_.Metric.gromovProduct
      (γ₀ • (τ₀⁻¹ • (γ₀⁻¹ • ((γ₀⁻¹ ^ j) • z)))) x y ≤ 43.5 * δ + 10 * α := by
    rcases le_or_gt (d - stableTranslationLength x γ₀) (35 * δ + 6 * α) with hr_sm | hr_bg
    · exact commutator_q3_gp_near hδ hs hL hγx hγy hz hxz_low hzy hγ_z hℓ_γ
        hq₀_gp hq₁_gp hq₂_gp hq₂_ord hr_sm
    · exact commutator_q3_gp_far hδ hs hL hτx hτy hγx hγy hz hxz hzy hγ_z hℓ_γ hj
        hq₀_gp hq₁_gp hq₁y hq₂_gp hxq₁_lt hq₂_ord hq₂y_big hr_bg
  obtain ⟨hq₃_y_gt, hq₃_sum⟩ := commutator_q3_y_bounds hδ hα_nn hd hγy
    hgp_γz_inv hq₀y hq₀y_pos hq₁_gp hq₁y hq₂_ord hq₃_gp
  set q₀ : X := (γ₀⁻¹ ^ j) • z; set q₁ : X := γ₀⁻¹ • q₀
  set q₂ : X := τ₀⁻¹ • q₁; set q₃ : X := γ₀ • q₂; set q₄ : X := τ₀ • q₃
  have hq₄_eq : (τ₀ * γ₀ * τ₀⁻¹ * γ₀⁻¹) • ((γ₀⁻¹ ^ j) • z) = q₄ := by
    simp only [q₄, q₃, q₂, q₁, q₀, mul_smul]
  rw [hq₄_eq]
  have hq₀_eq : q₀ = γ₀ • q₁ := by simp only [q₁, smul_inv_smul]
  have hq₁_eq_τ : q₁ = τ₀ • q₂ := by simp only [q₂, smul_inv_smul]
  have hq₂q₁_dist : 86 * δ + 21 * α < dist q₂ q₁ := by have := dist_triangle x q₂ q₁; linarith
  have hq₃q₀_eq : dist q₃ q₀ = dist q₂ q₁ := by rw [hq₀_eq]; exact dist_smul γ₀ q₂ q₁
  have h12_eq_03 : dist q₁ q₂ = dist q₀ q₃ := by
    rw [dist_comm q₁ q₂, dist_comm q₀ q₃, hq₃q₀_eq]
  have h14_eq_23 : dist q₁ q₄ = dist q₂ q₃ := by rw [hq₁_eq_τ]; exact dist_smul τ₀ q₂ q₃
  have hτ_q₀_fwd : dist x (τ₀ • q₀) ≥ dist x q₀ + s - 2 * α - 6 * δ := by
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · have hq₀z : q₀ = z := by simp only [pow_zero, one_smul, q₀]
      rw [hq₀z]; linarith [hτ_z]
    · have hq₀y_big := hq₀y_pos hjpos.ne'
      have hdpq₀ : d + 18 * δ + 8 * α ≤ dist p₀ q₀ := by have := dist_triangle x p₀ q₀; linarith
      have htr := dist_smul_endpoint_ge_of_shift_of_dist_gt hδ hτx hτy hp₀ hq₀_gp
        hxp₀_low hp₀y (by linarith) (by linarith) (by linarith)
        (by rw [max_eq_right (by linarith)]; linarith) hτ_p (by linarith)
      linarith
  have hq₂q₁_ub : dist q₂ q₁ ≤ d + 42 * δ + 10 * α := by
    have htri := dist_triangle (τ₀⁻¹ • x) x (τ₀⁻¹ • q₁)
    rw [dist_smul τ₀⁻¹ x q₁] at htri
    have hτ_invx := dist_inv_smul_self_le hτx
    have h4 := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hq₂_gp hq₁_gp
      (by linarith) (by linarith)
    linarith
  have hxq₃_low : d - 21 * δ ≤ dist x q₃ := by have := dist_triangle x q₃ q₀; linarith
  have hxq₄_low : d + 62 * δ + 19 * α < dist x q₄ := by
    have htri := dist_triangle x q₄ (τ₀ • q₀)
    have hiso : dist q₄ (τ₀ • q₀) = dist q₃ q₀ := dist_smul τ₀ q₃ q₀
    linarith
  have hq₄_gp : _root_.Metric.gromovProduct q₄ x y ≤ 45.5 * δ + 10 * α := by
    have hq₄y : 60 * δ + 14 * α < dist q₄ y := by
      have htri := dist_triangle q₄ y (τ₀ • y)
      rw [dist_smul τ₀ q₃ y, dist_comm y (τ₀ • y)] at htri; linarith
    have hsm := gromovProduct_smul_of_sum_gt hδ hτx hτy hq₃_gp (by linarith) (by linarith)
    linarith
  have hq₀q₁_big : L < dist q₀ q₁ := by
    have h := mul_stableTranslationLength_le_dist_pow q₁ γ₀ 1
    rw [pow_one, Nat.cast_one, one_mul, ← stableTranslationLength_indep_basepoint x q₁ γ₀,
      ← hq₀_eq, dist_comm] at h; linarith
  have hq₂q₃_big : L < dist q₂ q₃ := by
    have h := mul_stableTranslationLength_le_dist_pow q₂ γ₀ 1
    rw [pow_one, Nat.cast_one, one_mul, ← stableTranslationLength_indep_basepoint x q₂ γ₀] at h
    linarith
  have hq₂_lt_q₃ : dist x q₂ < dist x q₃ := by
    have h1 := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hq₁_gp hq₀_gp
      (by linarith) (by rw [dist_comm]; linarith)
    have h2 := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hq₂_gp hq₁_gp
      (by linarith) (by linarith)
    have htri := dist_triangle x q₃ q₀; rw [dist_comm q₁ q₀] at h1; linarith
  have h_12 : dist q₁ q₂ ≤ dist x q₁ - dist x q₂ + 42 * δ + 10 * α := by
    have h := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hq₂_gp hq₁_gp
      (by linarith) (by linarith)
    rw [dist_comm q₁ q₂]; linarith
  have h_23 : dist q₂ q₃ ≤ dist x q₃ - dist x q₂ + 42 * δ + 10 * α := by
    have h := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hq₂_gp hq₃_gp
      hq₂_lt_q₃.le (by linarith)
    linarith
  have h_14 : dist q₁ q₄ ≤ |dist x q₁ - dist x q₄| + 93 * δ + 20 * α := by
    have h := PaperLib.Metric.dist_le_of_gromovProduct_le hδ hq₁_gp hq₄_gp
    rw [max_eq_right (by linarith)] at h; linarith
  have hq₁_le_q₄ : dist x q₁ ≤ dist x q₄ := by
    by_contra! hflip
    have hgp_41 : _root_.Metric.gromovProduct q₄ x q₁ ≤ 46.5 * δ + 10 * α := by
      have h4 := PaperLib.Metric.dist_le_of_gromovProduct_le_of_le hδ hq₄_gp hq₁_gp hflip.le
        (by rw [dist_comm, h14_eq_23]; linarith)
      rw [_root_.Metric.gromovProduct_eq, dist_comm q₄ x]; linarith
    have hgp_4τx : 47.5 * δ + 10 * α < _root_.Metric.gromovProduct q₄ x (τ₀ • x) := by
      rw [_root_.Metric.gromovProduct_eq, dist_comm q₄ x, dist_smul τ₀ q₃ x, dist_comm q₃ x,
        dist_comm x (τ₀ • x)]; linarith
    have hgp_32 : 47.5 * δ + 10 * α < _root_.Metric.gromovProduct q₄ (τ₀ • x) q₁ := by
      have heq : _root_.Metric.gromovProduct q₄ (τ₀ • x) q₁ =
          _root_.Metric.gromovProduct q₃ x q₂ := by
        rw [hq₁_eq_τ, show q₄ = τ₀ • q₃ from rfl]
        simp only [_root_.Metric.gromovProduct_eq, dist_smul]
      rw [heq, _root_.Metric.gromovProduct_eq, dist_comm q₃ x, dist_comm q₃ q₂]; linarith
    have htri := hδ.le_gromovProduct q₄ x (τ₀ • x) q₁
    linarith [lt_min hgp_4τx hgp_32]
  have h_q₁_q₂_tri : dist x q₁ - dist x q₂ ≤ dist q₁ q₂ := by
    have := dist_triangle x q₂ q₁; rw [dist_comm q₂ q₁] at this; linarith
  have h_q₃_q₂_tri : dist x q₃ - dist x q₂ ≤ dist q₂ q₃ := by
    have := dist_triangle x q₂ q₃; linarith
  have h_q₀_q₃_tri : dist x q₀ - dist x q₃ ≤ dist q₀ q₃ := by
    have := dist_triangle x q₃ q₀; rw [dist_comm q₃ q₀] at this; linarith
  have h_q₄_q₁_tri : dist x q₄ - dist x q₁ ≤ dist q₁ q₄ := by
    have := dist_triangle x q₁ q₄; linarith
  have h_diff1 : dist x q₄ - dist x q₀ ≤ 169 * δ + 40 * α := by linarith
  have h_diff2 : dist x q₀ - dist x q₄ ≤ 135 * δ + 30 * α := by
    rw [abs_of_nonpos (sub_nonpos.mpr hq₁_le_q₄), neg_sub] at h_14; linarith
  have h04 : dist q₄ q₀ ≤ |dist x q₄ - dist x q₀| + 93 * δ + 20 * α := by
    have h := PaperLib.Metric.dist_le_of_gromovProduct_le hδ hq₄_gp hq₀_gp
    rw [max_eq_left (by linarith)] at h; linarith
  have habs04 : |dist x q₄ - dist x q₀| ≤ 169 * δ + 40 * α :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

end MulAction

end PaperLib
