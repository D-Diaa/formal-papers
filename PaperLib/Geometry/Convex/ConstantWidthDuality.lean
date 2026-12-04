/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.Epigraph.Inradius
public import PaperLib.Geometry.Convex.Jung
public import PaperLib.Geometry.Convex.PlanarCrofton
public import PaperLib.Geometry.Symmetrization.MeanWidthBounds

import PaperLib.Geometry.Convex.Tomography.ConstantWidthApprox

/-!
# Constant-Width Inradius–Circumradius Duality, Jung Ratio Bound, and Urysohn Volume Bound

This module develops circumradius and inradius attainment for convex bodies alongside constant-width
duality `R + r = a`, concentric inscribed and circumscribed balls around the Bruhat–Tits
circumcenter, the three-dimensional Jung ratio bound `√(8 / 3) - 1 ≤ r / R ≤ 1`, antipodal mean
radius evaluation `meanRadius = a / 2`, and the three-dimensional Urysohn constant-width volume
bound `volume.real K ≤ (4 * π / 3) * (a / 2) ^ 3`, all proved under standard Lean axioms.

## Main results

- `ConvexBody.circumcenter_mem_of_convexBody`, `ConvexBody.convex_circumradius_eq`,
  `ConvexBody.subset_closedBall_circumcenter_circumradius`: membership of the Bruhat–Tits
  circumcenter in `K`, identification of `Convex.circumradius` with `Metric.circumradius`, and
  enclosure `K ⊆ Metric.closedBall c (Convex.circumradius K)`.
- `ConvexBody.exists_closedBall_inradius_subset`: existence of an inscribed closed ball
  `Metric.closedBall c (Convex.inradius K) ⊆ K` centered at a point `c ∈ K`.
- `ConvexBody.diam_eq_of_hasConstantWidth`,
  `ConvexBody.closedBall_sub_circumradius_subset_of_hasConstantWidth`,
  `ConvexBody.circumradius_add_inradius_eq_of_hasConstantWidth`,
  `ConvexBody.closedBall_inradius_subset_of_hasConstantWidth`: constant-width diameter evaluation,
  concentric inner-ball inclusion, and duality `Convex.circumradius K + Convex.inradius K = a`.
- `ConvexBody.inradius_div_circumradius_ge_of_hasConstantWidth_fin_three`,
  `ConvexBody.meanRadius_eq_half_of_hasConstantWidth`,
  `ConvexBody.volume_real_le_urysohn_of_hasConstantWidth_fin_three`: 3D Jung ratio bound, spherical
  mean-radius identity, and 3D Urysohn volume inequality.
- `ConvexBody.constant_width_duality_unitBall_fin_three_witness`,
  `ConvexBody.not_circumradius_add_inradius_eq_diam_unitSquare`: spherical equality and planar
  square sharpness witnesses.

## References

- H. Martini, L. Montejano, and D. Oliveros, *Bodies of Constant Width*, Springer International
  Publishing, 2019, doi:10.1007/978-3-030-03868-7.
- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd expanded edition, Encyclopedia of
  Mathematics and its Applications 151, Cambridge University Press, Cambridge, 2014,
  doi:10.1017/CBO9781139003858, ISBN 978-1-107-60101-7.
- H. G. Eggleston, *Convexity*, Cambridge Tracts in Mathematics and Mathematical Physics, Cambridge
  University Press, 1958, doi:10.1017/CBO9780511566172.
- G. D. Chakerian, *Sets of constant width*, Pacific Journal of Mathematics 19 (1966), 13–21,
  doi:10.2140/pjm.1966.19.13.
- H. Jung, *Ueber die kleinste Kugel, die eine räumliche Figur einschliesst*, Journal für die reine
  und angewandte Mathematik 123 (1901), 241–257, doi:10.1515/crll.1901.123.241.

## Tags

convex body, constant width, inradius, circumradius, Bruhat–Tits circumcenter, Jung inequality,
mean radius, Urysohn inequality
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal RealInnerProductSpace

namespace ConvexBody

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

section ConstantWidthDuality

/-- In any complete real inner product space, the Bruhat–Tits circumcenter of a convex body `K`
lies inside `K`. -/
theorem circumcenter_mem_of_convexBody {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K : ConvexBody E) :
    Metric.circumcenter K.nonempty K.isBounded ∈ (K : Set E) := by
  have h := Metric.circumcenter_mem_closure_convexHull K.nonempty K.isBounded
  rwa [K.convex.convexHull_eq, K.isClosed.closure_eq] at h

/-- For any convex body `K` in a complete real inner product space, `Convex.circumradius` on
`(K : Set E)` equals the Bruhat–Tits circumradius `Metric.circumradius (K : Set E) c` around
`c = Metric.circumcenter K.nonempty K.isBounded`. -/
theorem convex_circumradius_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K : ConvexBody E) :
    Convex.circumradius (K : Set E) =
      Metric.circumradius (K : Set E) (Metric.circumcenter K.nonempty K.isBounded) := by
  let c := Metric.circumcenter K.nonempty K.isBounded
  let R := Metric.circumradius (K : Set E) c
  let S : Set ℝ := {R' : ℝ | 0 < R' ∧ ∃ x ∈ (K : Set E), (K : Set E) ⊆ Metric.ball x R'}
  have hc_mem : c ∈ (K : Set E) := circumcenter_mem_of_convexBody K
  have hS_ne : S.Nonempty := by
    refine ⟨Metric.diam (K : Set E) + 1, by linarith [Metric.diam_nonneg (s := (K : Set E))],
      c, hc_mem, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball]
    linarith [Metric.dist_le_diam_of_mem K.isBounded hy hc_mem]
  refine le_antisymm ?_ ?_
  · rw [Convex.circumradius_def]
    refine le_of_forall_pos_le_add fun ε hε ↦ csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ?_
    refine ⟨by linarith [Metric.circumradius_nonneg (K : Set E) c], c, hc_mem, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball, dist_comm]
    linarith [Metric.dist_le_circumradius K.isBounded hy c]
  · rw [Convex.circumradius_def]
    refine le_csInf hS_ne fun R' ⟨_, x, _, hsub⟩ ↦ ?_
    have hx_le : Metric.circumradius (K : Set E) x ≤ R' :=
      Metric.circumradius_le K.nonempty fun y hy ↦
        (dist_comm x y).trans_le (Metric.mem_ball.mp (hsub hy)).le
    have hc_le : R ≤ Metric.circumradius (K : Set E) x :=
      (Metric.isCircumcenter_iff.mp (Metric.isCircumcenter_circumcenter K.nonempty K.isBounded)) x
    exact hc_le.trans hx_le

/-- Every convex body `K` in a complete real inner product space is contained in the closed ball of
radius `Convex.circumradius (K : Set E)` centered at its Bruhat–Tits circumcenter. -/
theorem subset_closedBall_circumcenter_circumradius {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K : ConvexBody E) :
    (K : Set E) ⊆ Metric.closedBall (Metric.circumcenter K.nonempty K.isBounded)
      (Convex.circumradius (K : Set E)) := fun y hy ↦ by
  rw [Metric.mem_closedBall, dist_comm, convex_circumradius_eq K]
  exact Metric.dist_le_circumradius K.isBounded hy _

/-- Every convex body `K` in a real normed space contains a closed ball of radius
`Convex.inradius (K : Set E)` centered at some point `c ∈ K`. -/
theorem exists_closedBall_inradius_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ConvexBody E) :
    ∃ c ∈ (K : Set E), Metric.closedBall c (Convex.inradius (K : Set E)) ⊆ (K : Set E) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · obtain ⟨c, hc⟩ := K.nonempty
    exact ⟨c, hc, fun y _ ↦ (hsub.elim y c) ▸ hc⟩
  · have : Nontrivial E := hnt
    rcases (Convex.inradius_nonneg (K : Set E)).eq_or_lt with hr0 | hr_pos
    · obtain ⟨c, hc⟩ := K.nonempty
      refine ⟨c, hc, ?_⟩
      rw [← hr0, Metric.closedBall_zero, Set.singleton_subset_iff]
      exact hc
    · -- Step 1: Extract a sequence of inscribed open balls whose radii approach `r`.
      set r : ℝ := Convex.inradius (K : Set E)
      let S : Set ℝ := {s : ℝ | 0 < s ∧ ∃ x ∈ (K : Set E), Metric.ball x s ⊆ (K : Set E)}
      have hBdd : BddAbove S := ⟨Metric.diam (K : Set E) / 2, fun s ⟨_, _, _, hball⟩ ↦ by
        linarith [Convex.two_mul_le_diam_of_ball_subset K.isBounded hball]⟩
      have hSne : S.Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty] at h
        have hr_zero : r = 0 := by
          rw [show r = sSup S from Convex.inradius_def (K : Set E), h, Real.sSup_empty]
        linarith
      have hex : ∀ n : ℕ, ∃ s ∈ S, r - r / (n + 1 : ℝ) < s := fun n ↦
        exists_lt_of_lt_csSup hSne (by
          rw [← Convex.inradius_def]
          exact sub_lt_self r (by positivity))
      choose rn hrn_mem hrn_gt using hex
      have hrn_le : ∀ n, rn n ≤ r := fun n ↦ le_csSup hBdd (hrn_mem n)
      choose xn hxn_mem hxn_ball using fun n ↦ (hrn_mem n).2
      -- Step 2: Pass to a convergent subsequence of centers by compactness of `K`.
      obtain ⟨c, hc_mem, φ, hφ_strict, hc_lim⟩ := K.isCompact.tendsto_subseq hxn_mem
      have hr_lim : Tendsto (rn ∘ φ) atTop (𝓝 r) := by
        have hlow : Tendsto (fun n : ℕ ↦ r - r / (φ n + 1 : ℝ)) atTop (𝓝 r) := by
          have h0 : Tendsto (fun k : ℕ ↦ 1 / (k + 1 : ℝ)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have hdiv : Tendsto (fun n : ℕ ↦ r * (1 / (φ n + 1 : ℝ))) atTop (𝓝 (r * 0)) :=
            tendsto_const_nhds.mul (h0.comp hφ_strict.tendsto_atTop)
          simpa only [div_eq_mul_inv, one_mul, mul_zero, sub_zero] using tendsto_const_nhds.sub hdiv
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
          (fun n ↦ (hrn_gt (φ n)).le) (fun n ↦ hrn_le (φ n))
      -- Step 3: Show `Metric.ball c r ⊆ K`, then take closures using closedness of `K`.
      refine ⟨c, hc_mem, ?_⟩
      rw [← closure_ball c hr_pos.ne']
      refine closure_minimal (fun z hz ↦ ?_) K.isClosed
      rw [Metric.mem_ball] at hz
      have hev : ∀ᶠ n in atTop, dist z (xn (φ n)) < rn (φ n) :=
        (tendsto_const_nhds.dist hc_lim).eventually_lt hr_lim hz
      obtain ⟨n, hn⟩ := hev.exists
      exact hxn_ball (φ n) hn

private lemma width_eq_norm_mul_of_hasConstantWidth {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {K : ConvexBody V} {a : ℝ} (hw : K.HasConstantWidth a)
    (f : StrongDual ℝ V) : K.width f = ‖f‖ * a := by
  by_cases hf0 : f = 0
  · subst hf0
    simp
  · have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    let g : StrongDual ℝ V := ‖f‖⁻¹ • f
    have hg_norm : ‖g‖ = 1 := norm_smul_inv_norm hf0
    have hf_eq : f = ‖f‖ • g := (smul_inv_smul₀ hf_pos.ne' f).symm
    conv_lhs => rw [hf_eq]
    rw [width_def, supportFun_smul_of_nonneg _ _ hf_pos.le, ← smul_neg,
      supportFun_smul_of_nonneg _ _ hf_pos.le, ← mul_add, ← width_def,
      (hasConstantWidth_iff.mp hw) g hg_norm]

/-- In any nontrivial real normed space, the metric diameter of a convex body of constant width `a`
equals `a`. -/
theorem diam_eq_of_hasConstantWidth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] {K : ConvexBody V} {a : ℝ} (hw : K.HasConstantWidth a) :
    Metric.diam (K : Set V) = a := by
  have ha_nn : 0 ≤ a := hw.nonneg
  rw [K.diam_coe_eq_sSup_closedBall_width]
  have hupper : ∀ w ∈ K.width '' Metric.closedBall (0 : StrongDual ℝ V) 1, w ≤ a := by
    rintro _ ⟨f, hf, rfl⟩
    rw [width_eq_norm_mul_of_hasConstantWidth hw f]
    nlinarith [mem_closedBall_zero_iff.mp hf]
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨f, hf_norm, _⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
  refine le_antisymm (csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) hupper) ?_
  calc a = K.width f := ((hasConstantWidth_iff.mp hw) f hf_norm).symm
    _ ≤ sSup (K.width '' Metric.closedBall (0 : StrongDual ℝ V) 1) :=
      le_csSup ⟨a, hupper⟩ ⟨f, mem_closedBall_zero_iff.mpr hf_norm.le, rfl⟩

/-- For any convex body `K` of constant width `a` in a complete real inner product space,
the closed ball centered at `c = Metric.circumcenter K.nonempty K.isBounded` of radius
`a - Convex.circumradius (K : Set E)` is contained in `K`. -/
theorem closedBall_sub_circumradius_subset_of_hasConstantWidth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ConvexBody E} {a : ℝ}
    (hw : K.HasConstantWidth a) :
    Metric.closedBall (Metric.circumcenter K.nonempty K.isBounded)
        (a - Convex.circumradius (K : Set E)) ⊆ (K : Set E) := by
  let c := Metric.circumcenter K.nonempty K.isBounded
  let R := Convex.circumradius (K : Set E)
  have hR_eq : R = Metric.circumradius (K : Set E) c := convex_circumradius_eq K
  intro x hx
  rw [Metric.mem_closedBall] at hx
  -- Step 1: Bound every continuous linear functional at `x` by `K.supportFun f`.
  have hle : ∀ f : StrongDual ℝ E, f x ≤ K.supportFun f := fun f ↦ by
    by_cases hf0 : f = 0
    · subst hf0
      simp
    have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    let g : StrongDual ℝ E := ‖f‖⁻¹ • f
    have hg_norm : ‖g‖ = 1 := norm_smul_inv_norm hf0
    have hK_neg : K.supportFun (-g) ≤ -g c + R := by
      refine K.supportFun_le_iff.mpr fun y hy ↦ ?_
      have hcy : dist c y ≤ R := hR_eq ▸ Metric.dist_le_circumradius K.isBounded hy c
      have hnorm : (-g) (y - c) ≤ R := by
        calc (-g) (y - c) ≤ ‖(-g) (y - c)‖ := le_abs_self _
          _ ≤ ‖-g‖ * ‖y - c‖ := (-g).le_opNorm (y - c)
          _ = 1 * dist y c := by rw [norm_neg, hg_norm, ← dist_eq_norm]
          _ = dist c y := by rw [one_mul, dist_comm]
          _ ≤ R := hcy
      linarith [map_sub (-g) y c, neg_apply g c]
    have hw_g : K.supportFun g + K.supportFun (-g) = a :=
      K.width_def g ▸ (hasConstantWidth_iff.mp hw) g hg_norm
    have hgx_le : g x ≤ g c + (a - R) := by
      have hnorm : g (x - c) ≤ a - R := by
        calc g (x - c) ≤ ‖g (x - c)‖ := le_abs_self _
          _ ≤ ‖g‖ * ‖x - c‖ := g.le_opNorm (x - c)
          _ = dist x c := by rw [hg_norm, one_mul, ← dist_eq_norm]
          _ ≤ a - R := hx
      linarith [map_sub g x c]
    have hg_sup : g x ≤ K.supportFun g := by linarith
    have hf_eq : f = ‖f‖ • g := (smul_inv_smul₀ hf_pos.ne' f).symm
    rw [hf_eq, smul_apply, smul_eq_mul, K.supportFun_smul_of_nonneg g hf_pos.le]
    exact mul_le_mul_of_nonneg_left hg_sup hf_pos.le
  -- Step 2: Conclude `x ∈ K` by Hahn–Banach separation.
  by_contra hxK
  obtain ⟨f, u, hfK, hfx⟩ := geometric_hahn_banach_closed_point K.convex K.isClosed hxK
  have hsup_le : K.supportFun f ≤ u := K.supportFun_le_iff.mpr fun y hy ↦ (hfK y hy).le
  linarith [hle f]

private lemma circumradius_le_diam_sub_of_ball_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {K : ConvexBody E} {x : E} {r : ℝ} (hr_pos : 0 < r)
    (hball : Metric.ball x r ⊆ (K : Set E)) :
    Metric.circumradius (K : Set E) x ≤ Metric.diam (K : Set E) - r := by
  have hcb_sub : Metric.closedBall x r ⊆ (K : Set E) := by
    rw [← closure_ball x hr_pos.ne']
    exact closure_minimal hball K.isClosed
  refine Metric.circumradius_le K.nonempty fun y hy ↦ ?_
  by_cases hyx : y = x
  · subst hyx
    obtain ⟨u, hu_norm⟩ := exists_norm_eq (E := E) zero_le_one
    have h1 : y + r • u ∈ (K : Set E) := hcb_sub <| by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm,
        mul_one, Real.norm_of_nonneg hr_pos.le]
    have h2 : y - r • u ∈ (K : Set E) := hcb_sub <| by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        hu_norm, mul_one, Real.norm_of_nonneg hr_pos.le]
    have hd12 : dist (y + r • u) (y - r • u) = 2 * r := by
      rw [dist_eq_norm, show (y + r • u) - (y - r • u) = (2 * r) • u by module,
        norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith [Metric.dist_le_diam_of_mem K.isBounded h1 h2, dist_self y]
  · have hyx_ne : y - x ≠ 0 := sub_ne_zero.mpr hyx
    have hyx_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr hyx_ne
    let u : E := ‖y - x‖⁻¹ • (y - x)
    have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hyx_ne
    let z : E := x - r • u
    have hz_K : z ∈ (K : Set E) := hcb_sub <| by
      rw [Metric.mem_closedBall, dist_eq_norm]
      dsimp only [z]
      rw [sub_sub_cancel_left, norm_neg, norm_smul, hu_norm, mul_one,
        Real.norm_of_nonneg hr_pos.le]
    have hyz : y - z = (‖y - x‖ + r) • u := by
      calc y - z = (y - x) + r • u := by dsimp only [z]; abel
        _ = ‖y - x‖ • u + r • u := by rw [smul_inv_smul₀ hyx_pos.ne' (y - x)]
        _ = (‖y - x‖ + r) • u := (add_smul _ _ _).symm
    have hdist : dist y z = dist x y + r := by
      rw [dist_eq_norm, hyz, norm_smul, hu_norm, mul_one,
        Real.norm_of_nonneg (by positivity), dist_comm, dist_eq_norm]
    linarith [Metric.dist_le_diam_of_mem K.isBounded hy hz_K]

/-- **Constant-width inradius–circumradius duality**: in any finite-dimensional nontrivial real
inner product space, every convex body `K` of constant width `a` satisfies
`Convex.circumradius (K : Set E) + Convex.inradius (K : Set E) = a`. -/
theorem circumradius_add_inradius_eq_of_hasConstantWidth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ConvexBody E} {a : ℝ} (hw : K.HasConstantWidth a) :
    Convex.circumradius (K : Set E) + Convex.inradius (K : Set E) = a := by
  have ha_nn : 0 ≤ a := hw.nonneg
  have hdiam : Metric.diam (K : Set E) = a := diam_eq_of_hasConstantWidth hw
  let c := Metric.circumcenter K.nonempty K.isBounded
  set R : ℝ := Convex.circumradius (K : Set E)
  have hR_eq : R = Metric.circumradius (K : Set E) c := convex_circumradius_eq K
  rcases ha_nn.eq_or_lt with rfl | ha_pos
  · have hc_zero : R = 0 := le_antisymm
      (hdiam ▸ Convex.circumradius_le_diam K.nonempty K.isBounded)
      (Convex.circumradius_nonneg (K : Set E))
    have hr_zero : Convex.inradius (K : Set E) = 0 := le_antisymm
      (by linarith [hdiam ▸ Convex.two_mul_inradius_le_diam K.isBounded])
      (Convex.inradius_nonneg (K : Set E))
    rw [hc_zero, hr_zero, add_zero]
  · -- Step 1: Jung's inequality gives `R < a`, so `B(c, a - R) ⊆ K` witnesses `a - R ≤ inradius K`.
    have hR_lt : R < a := by
      have hjung := Metric.jung_sq_le K.nonempty K.isBounded
      rw [← hR_eq, hdiam] at hjung
      have hd_lt : (finrank ℝ E : ℝ) < 2 * ((finrank ℝ E : ℝ) + 1) := by
        have : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
        linarith
      have hR_sq_lt : R ^ 2 < a ^ 2 := by nlinarith [sq_pos_of_pos ha_pos]
      have hR_nn : 0 ≤ R := Convex.circumradius_nonneg (K : Set E)
      nlinarith
    have har_pos : 0 < a - R := sub_pos.mpr hR_lt
    let S : Set ℝ := {r : ℝ | 0 < r ∧ ∃ x ∈ (K : Set E), Metric.ball x r ⊆ (K : Set E)}
    have har_mem : a - R ∈ S :=
      ⟨har_pos, c, circumcenter_mem_of_convexBody K,
        Metric.ball_subset_closedBall.trans
          (closedBall_sub_circumradius_subset_of_hasConstantWidth hw)⟩
    -- Step 2: Every inscribed ball `B(x, r) ⊆ K` satisfies `R ≤ circumradius K x ≤ a - r`.
    have hS_upper : ∀ r ∈ S, r ≤ a - R := by
      rintro r ⟨hr_pos, x, _, hball⟩
      have hx_le : Metric.circumradius (K : Set E) x ≤ a - r :=
        hdiam ▸ circumradius_le_diam_sub_of_ball_subset hr_pos hball
      have hR_le : R ≤ Metric.circumradius (K : Set E) x :=
        hR_eq ▸ (Metric.isCircumcenter_iff.mp
          (Metric.isCircumcenter_circumcenter K.nonempty K.isBounded)) x
      linarith
    -- Step 3: Conclude `Convex.inradius K = a - R`.
    have hin_eq : Convex.inradius (K : Set E) = a - R :=
      le_antisymm (csSup_le ⟨a - R, har_mem⟩ hS_upper) (le_csSup ⟨a - R, hS_upper⟩ har_mem)
    linarith

/-- **Concentricity of inscribed and circumscribed balls for constant-width bodies**: for any
convex body `K` of constant width `a` in a finite-dimensional nontrivial real inner product space,
the closed ball of radius `Convex.inradius (K : Set E)` centered at the Bruhat–Tits circumcenter
`Metric.circumcenter K.nonempty K.isBounded` is contained in `K`. -/
theorem closedBall_inradius_subset_of_hasConstantWidth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ConvexBody E} {a : ℝ} (hw : K.HasConstantWidth a) :
    Metric.closedBall (Metric.circumcenter K.nonempty K.isBounded)
        (Convex.inradius (K : Set E)) ⊆ (K : Set E) := by
  have hin : Convex.inradius (K : Set E) = a - Convex.circumradius (K : Set E) := by
    linarith [circumradius_add_inradius_eq_of_hasConstantWidth hw]
  rw [hin]
  exact closedBall_sub_circumradius_subset_of_hasConstantWidth hw

/-- **Jung ratio lower bound in `ℝ³`**: for every convex body `K : ConvexBody E3` of positive
constant width `a > 0`, the ratio `c = Convex.inradius K / Convex.circumradius K` satisfies
`√(8 / 3) - 1 ≤ c ≤ 1`. -/
theorem inradius_div_circumradius_ge_of_hasConstantWidth_fin_three
    {K : ConvexBody E3} {a : ℝ} (hw : K.HasConstantWidth a) (ha : 0 < a) :
    Real.sqrt (8 / 3) - 1 ≤ Convex.inradius (K : Set E3) / Convex.circumradius (K : Set E3) ∧
      Convex.inradius (K : Set E3) / Convex.circumradius (K : Set E3) ≤ 1 := by
  set R : ℝ := Convex.circumradius (K : Set E3)
  set r : ℝ := Convex.inradius (K : Set E3)
  have hsum : R + r = a := circumradius_add_inradius_eq_of_hasConstantWidth hw
  have hdiam : Metric.diam (K : Set E3) = a := diam_eq_of_hasConstantWidth hw
  have hR_pos : 0 < R := by
    linarith [hdiam ▸ Convex.diam_le_two_mul_circumradius K.nonempty K.isBounded]
  -- Step 1: Apply Jung's inequality in `ℝ³` to bound `R ≤ √(3 / 8) * a`.
  have hjung := Metric.jung_sq_le K.nonempty K.isBounded
  rw [← convex_circumradius_eq K, finrank_euclideanSpace_fin, hdiam] at hjung
  norm_num at hjung
  have hR_sq_le : R ^ 2 ≤ (3 / 8 : ℝ) * a ^ 2 := by linarith
  have hR_le : R ≤ Real.sqrt (3 / 8) * a := by
    have hsq : R ^ 2 ≤ (Real.sqrt (3 / 8) * a) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      exact hR_sq_le
    have hs_nn : 0 ≤ Real.sqrt (3 / 8) * a := by positivity
    nlinarith
  -- Step 2: Convert `R ≤ √(3 / 8) * a` into `√(8 / 3) - 1 ≤ r / R` via `R + r = a`.
  have hsqrt_pos : 0 < Real.sqrt (3 / 8) := Real.sqrt_pos.mpr (by norm_num)
  have ha_div_R : Real.sqrt (8 / 3) ≤ a / R := by
    have hinv : Real.sqrt (8 / 3) = 1 / Real.sqrt (3 / 8) := by
      rw [one_div, ← Real.sqrt_inv]
      norm_num
    rw [hinv, div_le_div_iff₀ hsqrt_pos hR_pos, one_mul]
    linarith
  have hc_ge : Real.sqrt (8 / 3) - 1 ≤ r / R := by
    have hrR : r / R = a / R - 1 := by
      have hr_eq : r = a - R := by linarith
      rw [hr_eq, sub_div, div_self hR_pos.ne']
    linarith
  exact ⟨hc_ge, (div_le_one hR_pos).mpr (Convex.inradius_le_circumradius K.nonempty K.isBounded)⟩

/-- In any nontrivial finite-dimensional real inner product space, the mean radius of a convex
body of constant width `a` equals `a / 2`. -/
theorem meanRadius_eq_half_of_hasConstantWidth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {K : ConvexBody E} {a : ℝ} (hw : K.HasConstantWidth a) :
    K.meanRadius = a / 2 := by
  set σ : Measure (Metric.sphere (0 : E) 1) := TauCeti.Probability.uniformSphereMeasure E
  let g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    Subtype.map (LinearIsometryEquiv.neg ℝ (E := E)) fun x hx ↦
      mem_sphere_zero_iff_norm.mpr (by
        rw [LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.mp hx])
  have hg_meas : Measurable g :=
    (continuous_subtype_val.neg.subtype_mk fun x ↦
      mem_sphere_zero_iff_norm.mpr (by
        rw [Pi.neg_apply, norm_neg, mem_sphere_zero_iff_norm.mp x.2])).measurable
  have hg_map : σ.map g = σ := (LinearIsometryEquiv.neg ℝ (E := E)).map_uniformSphereMeasure
  have hf_meas : AEStronglyMeasurable (fun θ : Metric.sphere (0 : E) 1 ↦ K.innerSupportFun θ.1)
      (σ.map g) := hg_map.symm ▸ K.continuous_innerSupportFun_on_sphere.aestronglyMeasurable
  have hneg_int : ∫ θ : Metric.sphere (0 : E) 1, K.innerSupportFun (-θ.1) ∂σ = K.meanRadius := by
    rw [K.meanRadius_def]
    change _ = ∫ θ : Metric.sphere (0 : E) 1, K.innerSupportFun θ.1 ∂σ
    conv_rhs => rw [← hg_map]
    rw [integral_map hg_meas.aemeasurable hf_meas]
    rfl
  have hint1 : Integrable (fun θ : Metric.sphere (0 : E) 1 ↦ K.innerSupportFun θ.1) σ :=
    K.integrable_innerSupportFun_uniformSphereMeasure
  have hint2 : Integrable (fun θ : Metric.sphere (0 : E) 1 ↦ K.innerSupportFun (-θ.1)) σ :=
    (integrable_map_measure hf_meas hg_meas.aemeasurable).mp (hg_map.symm ▸ hint1)
  have hsum :
      K.meanRadius + K.meanRadius =
        ∫ θ : Metric.sphere (0 : E) 1, (K.innerSupportFun θ.1 + K.innerSupportFun (-θ.1)) ∂σ := by
    calc K.meanRadius + K.meanRadius
        = (∫ θ : Metric.sphere (0 : E) 1, K.innerSupportFun θ.1 ∂σ) +
            ∫ θ : Metric.sphere (0 : E) 1, K.innerSupportFun (-θ.1) ∂σ := by
          rw [← K.meanRadius_def, hneg_int]
      _ = ∫ θ : Metric.sphere (0 : E) 1,
            (K.innerSupportFun θ.1 + K.innerSupportFun (-θ.1)) ∂σ :=
          (integral_add hint1 hint2).symm
  have hfn :
      (fun θ : Metric.sphere (0 : E) 1 ↦ K.innerSupportFun θ.1 + K.innerSupportFun (-θ.1)) =
        fun _ ↦ a := funext fun θ ↦ by
    rw [hw.innerSupportFun_add_neg_eq θ.1, norm_eq_of_mem_sphere θ, mul_one]
  rw [hfn, integral_const, probReal_univ, one_smul] at hsum
  linarith

/-- **Urysohn constant-width volume bound in `ℝ³`**: every convex body `K : ConvexBody E3` of
constant width `a` satisfies `volume.real (K : Set E3) ≤ (4 * π / 3) * (a / 2) ^ 3`. -/
theorem volume_real_le_urysohn_of_hasConstantWidth_fin_three
    {K : ConvexBody E3} {a : ℝ} (hw : K.HasConstantWidth a) :
    volume.real (K : Set E3) ≤ (4 * Real.pi / 3) * (a / 2) ^ 3 := by
  have hury : K.volumeRadius ≤ a / 2 := by
    simpa only [meanRadius_eq_half_of_hasConstantWidth hw] using K.volumeRadius_le_meanRadius
  have hcube : K.volumeRadius ^ 3 ≤ (a / 2) ^ 3 :=
    pow_le_pow_left₀ K.volumeRadius_nonneg hury 3
  have hvol_unit : volume.real (Metric.closedBall (0 : E3) 1) = 4 * Real.pi / 3 :=
    (volume_real_closedBall_fin_three 0 zero_le_one).trans (by ring)
  have hvr_cube : K.volumeRadius ^ 3 = volume.real (K : Set E3) / (4 * Real.pi / 3) := by
    rw [K.volumeRadius_def, finrank_euclideanSpace_fin, hvol_unit, ← Real.rpow_natCast,
      ← Real.rpow_mul (div_nonneg measureReal_nonneg (by positivity))]
    norm_num
  rw [hvr_cube] at hcube
  exact ((div_le_iff₀ (by positivity)).mp hcube).trans_eq (by ring)

end ConstantWidthDuality

section Witnesses

private lemma circumradius_unitBall_fin_three :
    Convex.circumradius (Metric.closedBall (0 : E3) 1) = 1 := by
  have hcb0 : (0 : E3) ∈ Metric.closedBall (0 : E3) 1 := Metric.mem_closedBall_self zero_le_one
  have hsub2 : Metric.closedBall (0 : E3) 1 ⊆ Metric.ball (0 : E3) 2 := fun y hy ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [Metric.mem_closedBall.mp hy, dist_zero_right y]
  rw [Convex.circumradius_def]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ csInf_le ⟨0, fun _ h ↦ h.1.le⟩
      ⟨by linarith, 0, hcb0, fun y hy ↦ by
        rw [Metric.mem_ball, dist_zero_right]
        linarith [Metric.mem_closedBall.mp hy, dist_zero_right y]⟩)
    (le_csInf ⟨2, by norm_num, 0, hcb0, hsub2⟩ fun R' ⟨_, x, _, hsub⟩ ↦ by
      let y : E3 := if x = 0 then EuclideanSpace.single 0 1 else (-‖x‖⁻¹) • x
      have hy_mem : y ∈ Metric.closedBall (0 : E3) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        dsimp only [y]
        split_ifs with hx0
        · simp [PiLp.norm_single]
        · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
      have hxy : 1 ≤ dist y x := by
        dsimp only [y]
        split_ifs with hx0
        · subst hx0
          simp [dist_zero_right, PiLp.norm_single]
        · rw [dist_eq_norm, show (-‖x‖⁻¹) • x - x = (-(‖x‖⁻¹ + 1)) • x by module,
            norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
          have hinv : ‖x‖⁻¹ * ‖x‖ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)
          have hx_nn : 0 ≤ ‖x‖ := norm_nonneg x
          nlinarith [mul_nonneg (inv_nonneg.mpr hx_nn) hx_nn]
      exact le_of_lt (hxy.trans_lt (Metric.mem_ball.mp (hsub hy_mem))))

private lemma ball_subset_unitSquareBody :
    Metric.ball (planarPt (1 / 2) (1 / 2)) (1 / 4) ⊆ (unitSquareBody : Set E2) := fun p hp ↦ by
  rw [Metric.mem_ball, dist_eq_norm] at hp
  have h0 : |p 0 - 1 / 2| < 1 / 4 := by
    have hle := PiLp.norm_apply_le (p - planarPt (1 / 2) (1 / 2)) 0
    change ‖p 0 - 1 / 2‖ ≤ ‖p - planarPt (1 / 2) (1 / 2)‖ at hle
    rw [Real.norm_eq_abs] at hle
    linarith
  have h1 : |p 1 - 1 / 2| < 1 / 4 := by
    have hle := PiLp.norm_apply_le (p - planarPt (1 / 2) (1 / 2)) 1
    change ‖p 1 - 1 / 2‖ ≤ ‖p - planarPt (1 / 2) (1 / 2)‖ at hle
    rw [Real.norm_eq_abs] at hle
    linarith
  rw [coe_unitSquareBody, mem_closedRect]
  obtain ⟨h0a, h0b⟩ := abs_lt.mp h0
  obtain ⟨h1a, h1b⟩ := abs_lt.mp h1
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma circumradius_unitSquareBody_le :
    Convex.circumradius (unitSquareBody : Set E2) ≤ Real.sqrt 2 / 2 := by
  let c : E2 := planarPt (1 / 2) (1 / 2)
  have hc_mem : c ∈ (unitSquareBody : Set E2) := by
    rw [coe_unitSquareBody, mem_closedRect]
    simp only [c, planarPt_apply_zero, planarPt_apply_one]
    constructor <;> norm_num
  have hdist_c : ∀ p ∈ (unitSquareBody : Set E2), dist p c ≤ Real.sqrt 2 / 2 := fun p hp ↦ by
    rw [coe_unitSquareBody, mem_closedRect] at hp
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0 : ‖p 0 - 1 / 2‖ ^ 2 ≤ 1 / 4 := by
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith [hp.1, hp.2.1]
    have h1 : ‖p 1 - 1 / 2‖ ^ 2 ≤ 1 / 4 := by
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith [hp.2.2.1, hp.2.2.2]
    have hsum : ‖(p - c) 0‖ ^ 2 + ‖(p - c) 1‖ ^ 2 ≤ 1 / 2 := by
      have h01 : ‖p 0 - 1 / 2‖ ^ 2 + ‖p 1 - 1 / 2‖ ^ 2 ≤ 1 / 2 := by linarith
      simpa [c, planarPt_apply_zero, planarPt_apply_one] using h01
    calc Real.sqrt (‖(p - c) 0‖ ^ 2 + ‖(p - c) 1‖ ^ 2)
        ≤ Real.sqrt (1 / 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt 2 / 2 := by
          rw [show (1 / 2 : ℝ) = 2 / 2 ^ 2 by norm_num,
            Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [Convex.circumradius_def]
  refine le_of_forall_pos_le_add fun ε hε ↦ csInf_le ⟨0, fun _ h ↦ h.1.le⟩
    ⟨by positivity, c, hc_mem, fun p hp ↦ by rw [Metric.mem_ball]; linarith [hdist_c p hp]⟩

private lemma inradius_unitSquareBody_le :
    Convex.inradius (unitSquareBody : Set E2) ≤ 1 / 2 := by
  let c : E2 := planarPt (1 / 2) (1 / 2)
  have hc_mem : c ∈ (unitSquareBody : Set E2) := by
    rw [coe_unitSquareBody, mem_closedRect]
    simp only [c, planarPt_apply_zero, planarPt_apply_one]
    constructor <;> norm_num
  rw [Convex.inradius_def]
  refine csSup_le ⟨1 / 4, by norm_num, c, hc_mem, ball_subset_unitSquareBody⟩
    fun r ⟨_, x, _, hball⟩ ↦ ?_
  by_contra! hr_gt
  let s : ℝ := (1 / 2 + r) / 2
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have hs_lt : s < r := by dsimp only [s]; linarith
  let e₀ : E2 := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hmem1 : x + s • e₀ ∈ (unitSquareBody : Set E2) := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he₀_norm, mul_one,
      Real.norm_of_nonneg hs_pos.le]
    exact hs_lt
  have hmem2 : x - s • e₀ ∈ (unitSquareBody : Set E2) := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, he₀_norm,
      mul_one, Real.norm_of_nonneg hs_pos.le]
    exact hs_lt
  rw [coe_unitSquareBody, mem_closedRect] at hmem1 hmem2
  have hx1 : x 0 + s ≤ 1 := by simpa [e₀] using hmem1.2.1
  have hx2 : 0 ≤ x 0 - s := by simpa [e₀] using hmem2.1
  dsimp only [s] at hx1 hx2
  linarith

/-- Positive witness for constant-width duality, Jung ratio, and Urysohn volume bound in `ℝ³`:
the closed unit ball `closedBall 0 1` has constant width `2`, `Convex.circumradius = 1`,
`Convex.inradius = 1`, `meanRadius = 1`, and `volume.real = 4 * π / 3`. -/
theorem constant_width_duality_unitBall_fin_three_witness :
    let B : ConvexBody E3 := closedBall (0 : E3) 1 zero_le_one
    B.HasConstantWidth 2 ∧
      Convex.circumradius (B : Set E3) = 1 ∧
      Convex.inradius (B : Set E3) = 1 ∧
      B.meanRadius = 1 ∧
      volume.real (B : Set E3) = (4 * Real.pi / 3) * (2 / 2 : ℝ) ^ 3 := by
  intro B
  have hw : B.HasConstantWidth 2 := hasConstantWidth_iff.mpr fun f hf ↦ by
    change (closedBall (0 : E3) 1 zero_le_one).width f = 2
    rw [width_def, supportFun_closedBall, supportFun_closedBall, map_zero, map_zero, norm_neg, hf]
    ring
  have hR : Convex.circumradius (B : Set E3) = 1 := by
    rw [show (B : Set E3) = Metric.closedBall (0 : E3) 1 from coe_closedBall 0 1 zero_le_one]
    exact circumradius_unitBall_fin_three
  have hr : Convex.inradius (B : Set E3) = 1 := by
    have hdual := circumradius_add_inradius_eq_of_hasConstantWidth hw
    linarith
  have hm : B.meanRadius = 1 := by
    simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using meanRadius_eq_half_of_hasConstantWidth hw
  have hv : volume.real (B : Set E3) = (4 * Real.pi / 3) * (2 / 2 : ℝ) ^ 3 := by
    rw [show (B : Set E3) = Metric.closedBall (0 : E3) 1 from coe_closedBall 0 1 zero_le_one,
      volume_real_closedBall_fin_three 0 zero_le_one]
    ring
  exact ⟨hw, hR, hr, hm, hv⟩

/-- Negative witness showing that constant width cannot be dropped in
`Convex.circumradius + Convex.inradius = diam`: the closed unit square `unitSquareBody = [0, 1]^2`
in `ℝ²` has `Convex.circumradius + Convex.inradius < Metric.diam unitSquareBody`, so
`Convex.circumradius + Convex.inradius ≠ diam`. -/
theorem not_circumradius_add_inradius_eq_diam_unitSquare :
    Convex.circumradius (unitSquareBody : Set E2) + Convex.inradius (unitSquareBody : Set E2) <
        Metric.diam (unitSquareBody : Set E2) ∧
      Convex.circumradius (unitSquareBody : Set E2) + Convex.inradius (unitSquareBody : Set E2) ≠
        Metric.diam (unitSquareBody : Set E2) := by
  have hR_le : Convex.circumradius (unitSquareBody : Set E2) ≤ Real.sqrt 2 / 2 :=
    circumradius_unitSquareBody_le
  have hr_le : Convex.inradius (unitSquareBody : Set E2) ≤ 1 / 2 :=
    inradius_unitSquareBody_le
  have hdiam_ge : Real.sqrt 2 ≤ Metric.diam (unitSquareBody : Set E2) := by
    have hp0 : planarPt 0 0 ∈ (unitSquareBody : Set E2) := by
      rw [coe_unitSquareBody, mem_closedRect]
      simp only [planarPt_apply_zero, planarPt_apply_one]
      constructor <;> norm_num
    have hp1 : planarPt 1 1 ∈ (unitSquareBody : Set E2) := by
      rw [coe_unitSquareBody, mem_closedRect]
      simp only [planarPt_apply_zero, planarPt_apply_one]
      constructor <;> norm_num
    have hd : dist (planarPt 0 0) (planarPt 1 1) = Real.sqrt 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      norm_num [planarPt_def]
    exact hd ▸ Metric.dist_le_diam_of_mem unitSquareBody.isBounded hp0 hp1
  have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt :
      Convex.circumradius (unitSquareBody : Set E2) +
        Convex.inradius (unitSquareBody : Set E2) <
      Metric.diam (unitSquareBody : Set E2) := by linarith
  exact ⟨hlt, hlt.ne⟩

end Witnesses

end ConvexBody
