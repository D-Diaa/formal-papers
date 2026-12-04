module

public import PaperLib.Geometry.Convex.SupportFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Three-Dimensional Planar-Section Ball Characterization

This module proves the three-dimensional planar-section rigidity theorem for convex bodies: if a
convex body `K : ConvexBody (EuclideanSpace ℝ (Fin 3))` with nonempty interior intersects almost
every affine plane meeting its relative interior in a closed planar disk, then `K` itself is a
closed Euclidean ball of positive radius.

## Main declarations

- `ConvexBody.planeSlice`, `ConvexBody.planeSlice_def`, `ConvexBody.mem_planeSlice_iff`:
  the affine plane `{x : E3 | ⟪(v : E3), x⟫ = t}` orthogonal to unit vector `v` at signed
  offset `t`.
- `ConvexBody.isClosed_planeSlice`, `ConvexBody.convex_planeSlice`: closedness and convexity of
  `ConvexBody.planeSlice v t`.
- `ConvexBody.isClosedBall_of_ae_plane_section_isClosedBall`: ball characterization of 3D convex
  bodies whose nonempty-relative-interior planar sections are almost everywhere closed disks.
- `ConvexBody.ball_from_ae_plane_sections_unitBall_witness`: positive witness verifying the
  section hypothesis on the 3D closed unit ball.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal RealInnerProductSpace

namespace ConvexBody

local notation "E3" => EuclideanSpace ℝ (Fin 3)

section PlaneSectionRigidity

/-- The affine hyperplane `{x : E3 | ⟪(v : E3), x⟫ = t}` orthogonal to unit vector `v` at
signed offset `t : ℝ`. -/
def planeSlice (v : Metric.sphere (0 : E3) 1) (t : ℝ) : AffineSubspace ℝ E3 :=
  AffineSubspace.mk' (t • (v : E3)) (ℝ ∙ (v : E3))ᗮ

/-- Definitional unfolding of `ConvexBody.planeSlice`. -/
theorem planeSlice_def (v : Metric.sphere (0 : E3) 1) (t : ℝ) :
    planeSlice v t = AffineSubspace.mk' (t • (v : E3)) (ℝ ∙ (v : E3))ᗮ := (rfl)

/-- Membership characterization for `ConvexBody.planeSlice`: `x ∈ planeSlice v t` if and only if
`⟪(v : E3), x⟫ = t`. -/
@[simp, grind =]
theorem mem_planeSlice_iff {v : Metric.sphere (0 : E3) 1} {t : ℝ} {x : E3} :
    x ∈ planeSlice v t ↔ ⟪(v : E3), x⟫ = t := by
  rw [planeSlice_def, AffineSubspace.mem_mk', vsub_eq_sub,
    Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere v, one_pow, mul_one, sub_eq_zero]

/-- Every `ConvexBody.planeSlice v t` is closed in `E3`. -/
theorem isClosed_planeSlice (v : Metric.sphere (0 : E3) 1) (t : ℝ) :
    IsClosed (planeSlice v t : Set E3) := by
  have hEq : (planeSlice v t : Set E3) = {x : E3 | ⟪(v : E3), x⟫ = t} := by
    ext x; exact mem_planeSlice_iff
  rw [hEq]; exact isClosed_eq (continuous_const.inner continuous_id) continuous_const

/-- Every `ConvexBody.planeSlice v t` is convex in `E3`. -/
theorem convex_planeSlice (v : Metric.sphere (0 : E3) 1) (t : ℝ) :
    Convex ℝ (planeSlice v t : Set E3) :=
  (planeSlice v t).convex

private lemma norm_eq_one_of_sq {x : E3} (h : ‖x‖ ^ 2 = 1) : ‖x‖ = 1 := by
  nlinarith [norm_nonneg x]

private lemma exists_unit_orthogonal_two (u₁ u₂ : E3) :
    ∃ v : Metric.sphere (0 : E3) 1, ⟪(v : E3), u₁⟫ = 0 ∧ ⟪(v : E3), u₂⟫ = 0 := by
  let S : Submodule ℝ E3 := Submodule.span ℝ ({u₁, u₂} : Set E3)
  have hS_le : finrank ℝ S ≤ 2 := by
    classical
    have h1 := finrank_span_le_card (R := ℝ) ({u₁, u₂} : Set E3)
    have h2 : (({u₁, u₂} : Set E3)).toFinset.card ≤ 2 := by
      simpa using (Finset.card_le_two : ({u₁, u₂} : Finset E3).card ≤ 2)
    exact h1.trans (by simpa using h2)
  have hS_ne_top : S ≠ ⊤ := fun htop ↦ by
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at hS_le; omega
  have hbot : Sᗮ ≠ ⊥ := fun h0 ↦ hS_ne_top <| by
    have := congrArg Submodule.orthogonal h0; simpa [Submodule.orthogonal_orthogonal] using this
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hv_orth : ‖v₀‖⁻¹ • v₀ ∈ Sᗮ := Sᗮ.smul_mem _ hv₀_mem
  refine ⟨⟨‖v₀‖⁻¹ • v₀, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hv₀_ne)⟩, ?_, ?_⟩
  · rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_insert u₁ _)) hv_orth
  · rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_insert_of_mem u₁ (Set.mem_singleton u₂))) hv_orth

private lemma exists_unit_orthogonal_one (u : E3) : ∃ w : E3, ‖w‖ = 1 ∧ ⟪u, w⟫ = 0 := by
  obtain ⟨v, hv, _⟩ := exists_unit_orthogonal_two u 0
  exact ⟨(v : E3), norm_eq_of_mem_sphere v, by rw [real_inner_comm]; exact hv⟩

private lemma ae_planeSlice_dense {P : Metric.sphere (0 : E3) 1 × ℝ → Prop}
    (hP : ∀ᵐ p : Metric.sphere (0 : E3) 1 × ℝ
      ∂((volume : Measure E3).toSphere.prod volume), P p) :
    Dense {p : Metric.sphere (0 : E3) 1 × ℝ | P p} := by
  let σ : Measure (Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere
  rw [dense_iff_inter_open]
  intro W hW ⟨⟨v₀, t₀⟩, hvt⟩
  obtain ⟨U, V, hU, hV, hv₀U, ht₀V, hUV⟩ := isOpen_prod_iff.mp hW v₀ t₀ hvt
  have hpos : 0 < (σ.prod volume) (U ×ˢ V) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (hU.measure_pos σ ⟨v₀, hv₀U⟩).ne'
      (hV.measure_pos volume ⟨t₀, ht₀V⟩).ne'
  by_contra hdisj
  have hsub : U ×ˢ V ⊆ {p | P p}ᶜ := fun p hp hPp ↦ hdisj ⟨p, hUV hp, hPp⟩
  exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hP))

private lemma plane_shift_mem_and_tendsto {v : Metric.sphere (0 : E3) 1} {t : ℝ} {y : E3}
    (hy : y ∈ planeSlice v t) {vn : ℕ → Metric.sphere (0 : E3) 1} {tn : ℕ → ℝ}
    (hvn : Tendsto vn atTop (𝓝 v)) (htn : Tendsto tn atTop (𝓝 t)) :
    let yn : ℕ → E3 := fun n ↦ y + (tn n - ⟪(vn n : E3), y⟫) • (vn n : E3)
    (∀ n, yn n ∈ planeSlice (vn n) (tn n)) ∧ Tendsto yn atTop (𝓝 y) := by
  intro yn
  refine ⟨fun n ↦ ?_, ?_⟩
  · rw [mem_planeSlice_iff]; dsimp only [yn]
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere (vn n), one_pow, mul_one]; ring
  · have h0 : y = y + (t - ⟪(v : E3), y⟫) • (v : E3) := by simp [mem_planeSlice_iff.mp hy]
    conv_rhs => rw [h0]
    have hinner_lim : Tendsto (fun n ↦ ⟪(vn n : E3), y⟫) atTop (𝓝 ⟪(v : E3), y⟫) :=
      (continuous_subtype_val.inner continuous_const).continuousAt.tendsto.comp hvn
    exact tendsto_const_nhds.add
      ((htn.sub hinner_lim).smul (continuous_subtype_val.continuousAt.tendsto.comp hvn))

private lemma tendsto_combo_atTop (x y : E3) :
    Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) • x + (1 / ((k : ℝ) + 2)) • y)
      atTop (𝓝 x) := by
  have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    push_cast; ring
  have hcomb :
      Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) • x + (1 / ((k : ℝ) + 2)) • y)
        atTop (𝓝 ((1 - (0 : ℝ)) • x + (0 : ℝ) • y)) :=
    ((tendsto_const_nhds.sub h0).smul tendsto_const_nhds).add (h0.smul tendsto_const_nhds)
  rwa [sub_zero, one_smul, zero_smul, add_zero] at hcomb

private lemma closedBall_inter_planeSlice_subset_of_limit (K : ConvexBody E3)
    {v : Metric.sphere (0 : E3) 1} {t : ℝ} {c : E3} {r : ℝ}
    (hc_mem : c ∈ (K : Set E3)) (hc_plane : c ∈ planeSlice v t)
    {vn : ℕ → Metric.sphere (0 : E3) 1} {tn cn_r : ℕ → ℝ} {cn : ℕ → E3}
    (hv_sub : Tendsto vn atTop (𝓝 v)) (hc_lim : Tendsto cn atTop (𝓝 c))
    (hr_lim : Tendsto cn_r atTop (𝓝 r)) (hcn_plane : ∀ n, cn n ∈ planeSlice (vn n) (tn n))
    (hK_eq : ∀ n, (K : Set E3) ∩ (planeSlice (vn n) (tn n) : Set E3) =
      Metric.closedBall (cn n) (cn_r n) ∩ (planeSlice (vn n) (tn n) : Set E3)) :
    Metric.closedBall c r ∩ (planeSlice v t : Set E3) ⊆
      (K : Set E3) ∩ (planeSlice v t : Set E3) := by
  rintro x ⟨hx_cb, hx_pl⟩
  refine ⟨?_, hx_pl⟩
  by_cases hr0 : r ≤ 0
  · have hx_eq : x = c := dist_le_zero.mp ((Metric.mem_closedBall.mp hx_cb).trans hr0)
    exact hx_eq ▸ hc_mem
  · push Not at hr0
    have hball_sub : Metric.ball c r ∩ (planeSlice v t : Set E3) ⊆ (K : Set E3) := by
      rintro z ⟨hz_b, hz_pl⟩
      rw [Metric.mem_ball] at hz_b
      let zn : ℕ → E3 := fun n ↦ cn n + (ℝ ∙ (vn n : E3))ᗮ.starProjection (z - c)
      have hzn_pl : ∀ n, zn n ∈ planeSlice (vn n) (tn n) := fun n ↦ by
        rw [mem_planeSlice_iff]; dsimp only [zn]
        rw [inner_add_right, Submodule.inner_right_of_mem_orthogonal
            (Submodule.mem_span_singleton_self _) (Submodule.starProjection_apply_mem _ _),
          add_zero]
        exact mem_planeSlice_iff.mp (hcn_plane n)
      have hzn_K : ∀ᶠ n in atTop, zn n ∈ (K : Set E3) := by
        filter_upwards [hr_lim.eventually (le_mem_nhds hz_b)] with n hnr
        have hdist_le : dist (zn n) (cn n) ≤ cn_r n := by
          dsimp only [zn]; rw [dist_eq_norm, add_sub_cancel_left]
          exact ((ℝ ∙ (vn n : E3))ᗮ.norm_starProjection_apply_le (z - c)).trans
            (by rwa [← dist_eq_norm])
        exact ((Set.ext_iff.mp (hK_eq n) (zn n)).mpr
          ⟨Metric.mem_closedBall.mpr hdist_le, hzn_pl n⟩).1
      have hproj_eq : ∀ n, (ℝ ∙ (vn n : E3))ᗮ.starProjection (z - c) =
          (z - c) - ⟪(vn n : E3), z - c⟫ • (vn n : E3) := fun n ↦ by
        have horth : (ℝ ∙ (vn n : E3))ᗮ.starProjection (z - c) =
            (z - c) - (ℝ ∙ (vn n : E3)).starProjection (z - c) :=
          eq_sub_of_add_eq' (Submodule.starProjection_add_starProjection_orthogonal
            (K := ℝ ∙ (vn n : E3)) (z - c))
        have hspan : (ℝ ∙ (vn n : E3)).starProjection (z - c) =
            ⟪(vn n : E3), z - c⟫ • (vn n : E3) := by
          refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
            (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩) fun u hu ↦ ?_
          obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hu
          rw [inner_sub_left, real_inner_smul_right, real_inner_smul_left,
            real_inner_smul_right, real_inner_self_eq_norm_sq,
            norm_eq_of_mem_sphere (vn n), one_pow, mul_one, real_inner_comm (z - c)]
          ring
        rw [horth, hspan]
      have hzn_lim : Tendsto zn atTop (𝓝 z) := by
        have h0 : z = c + ((z - c) - ⟪(v : E3), z - c⟫ • (v : E3)) := by
          have hvzc : ⟪(v : E3), z - c⟫ = 0 := by
            rw [inner_sub_right, mem_planeSlice_iff.mp hz_pl, mem_planeSlice_iff.mp hc_plane,
              sub_self]
          simp [hvzc]
        conv_rhs => rw [h0]
        simp_rw [zn, hproj_eq]
        exact hc_lim.add (tendsto_const_nhds.sub
          (((continuous_subtype_val.inner continuous_const).continuousAt.tendsto.comp hv_sub).smul
            (continuous_subtype_val.continuousAt.tendsto.comp hv_sub)))
      exact K.isClosed.mem_of_tendsto hzn_lim hzn_K
    refine K.isClosed.mem_of_tendsto (tendsto_combo_atTop x c) (Eventually.of_forall fun k ↦ ?_)
    let θ : ℝ := 1 / ((k : ℝ) + 2)
    have hθ0 : 0 < θ := by positivity
    have hθ1 : θ < 1 := by dsimp only [θ]; rw [div_lt_one (by positivity)]; linarith
    refine hball_sub ⟨?_, (convex_planeSlice v t) hx_pl hc_plane (by linarith) hθ0.le (by ring)⟩
    rw [Metric.mem_ball, dist_eq_norm,
      show (1 - θ) • x + θ • c - c = (1 - θ) • (x - c) by module,
      norm_smul, Real.norm_of_nonneg (by linarith)]
    have hxc : ‖x - c‖ ≤ r := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx_cb
    nlinarith

private lemma section_isClosedBall_of_meets_interior (K : ConvexBody E3)
    (hsec : ∀ᵐ p : Metric.sphere (0 : E3) 1 × ℝ
        ∂((volume : Measure E3).toSphere.prod volume),
      (interior (Subtype.val ⁻¹' (K : Set E3) : Set (planeSlice p.1 p.2))).Nonempty →
        ∃ (c : E3) (r : ℝ), c ∈ planeSlice p.1 p.2 ∧ 0 ≤ r ∧
          (K : Set E3) ∩ (planeSlice p.1 p.2 : Set E3) =
            Metric.closedBall c r ∩ (planeSlice p.1 p.2 : Set E3))
    {v : Metric.sphere (0 : E3) 1} {t : ℝ}
    (hint : (interior (K : Set E3) ∩ (planeSlice v t : Set E3)).Nonempty) :
    ∃ (c : E3) (r : ℝ), c ∈ planeSlice v t ∧ 0 ≤ r ∧
      (K : Set E3) ∩ (planeSlice v t : Set E3) =
        Metric.closedBall c r ∩ (planeSlice v t : Set E3) := by
  obtain ⟨p₀, hp₀_int, hp₀_plane⟩ := hint
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.isOpen_iff.mp isOpen_interior p₀ hp₀_int
  have hdense := ae_planeSlice_dense hsec
  have htend : ∀ n : ℕ, ∃ p : Metric.sphere (0 : E3) 1 × ℝ,
      ((interior (Subtype.val ⁻¹' (K : Set E3) : Set (planeSlice p.1 p.2))).Nonempty →
        ∃ (c : E3) (r : ℝ), c ∈ planeSlice p.1 p.2 ∧ 0 ≤ r ∧
          (K : Set E3) ∩ (planeSlice p.1 p.2 : Set E3) =
            Metric.closedBall c r ∩ (planeSlice p.1 p.2 : Set E3)) ∧
      dist p (v, t) < 1 / (n + 1 : ℝ) := fun n ↦ by
    obtain ⟨p, hp_mem, hp_dist⟩ :=
      Metric.mem_closure_iff.mp (hdense (v, t)) (1 / (n + 1 : ℝ)) (by positivity)
    exact ⟨p, hp_mem, by rwa [dist_comm]⟩
  obtain ⟨seq, hseq_good, hseq_dist⟩ :
      ∃ seq : ℕ → Metric.sphere (0 : E3) 1 × ℝ,
        (∀ n, (interior (Subtype.val ⁻¹' (K : Set E3) :
            Set (planeSlice (seq n).1 (seq n).2))).Nonempty →
          ∃ (c : E3) (r : ℝ), c ∈ planeSlice (seq n).1 (seq n).2 ∧ 0 ≤ r ∧
            (K : Set E3) ∩ (planeSlice (seq n).1 (seq n).2 : Set E3) =
              Metric.closedBall c r ∩ (planeSlice (seq n).1 (seq n).2 : Set E3)) ∧
        ∀ n, dist (seq n) (v, t) < 1 / (n + 1 : ℝ) := by
    choose s hs1 hs2 using htend; exact ⟨s, hs1, hs2⟩
  have hlim_seq : Tendsto seq atTop (𝓝 (v, t)) :=
    tendsto_iff_dist_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hseq_dist n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_v : Tendsto (fun n ↦ (seq n).1) atTop (𝓝 v) :=
    continuous_fst.continuousAt.tendsto.comp hlim_seq
  have hlim_t : Tendsto (fun n ↦ (seq n).2) atTop (𝓝 t) :=
    continuous_snd.continuousAt.tendsto.comp hlim_seq
  obtain ⟨hpn_plane, hpn_lim⟩ := plane_shift_mem_and_tendsto hp₀_plane hlim_v hlim_t
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hpn_lim.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀)))
  obtain ⟨vn, hvn_def⟩ : ∃ vn : ℕ → Metric.sphere (0 : E3) 1, ∀ n, vn n = (seq (n + N)).1 :=
    ⟨fun n ↦ (seq (n + N)).1, fun _ ↦ rfl⟩
  obtain ⟨tn, htn_def⟩ : ∃ tn : ℕ → ℝ, ∀ n, tn n = (seq (n + N)).2 :=
    ⟨fun n ↦ (seq (n + N)).2, fun _ ↦ rfl⟩
  have hgood : ∀ n, ∃ (c : E3) (r : ℝ), c ∈ planeSlice (vn n) (tn n) ∧ 0 ≤ r ∧
      (K : Set E3) ∩ (planeSlice (vn n) (tn n) : Set E3) =
        Metric.closedBall c r ∩ (planeSlice (vn n) (tn n) : Set E3) := fun n ↦ by
    rw [hvn_def n, htn_def n]
    refine hseq_good (n + N) ⟨⟨_, hpn_plane (n + N)⟩, mem_interior.mpr
      ⟨Subtype.val ⁻¹' interior (K : Set E3), Set.preimage_mono interior_subset,
        isOpen_interior.preimage continuous_subtype_val,
        hball₀ (hN (n + N) (Nat.le_add_left N n))⟩⟩
  obtain ⟨cn, rn, hcn_plane, hrn_nn, hK_eq⟩ :
      ∃ (cn : ℕ → E3) (rn : ℕ → ℝ),
        (∀ n, cn n ∈ planeSlice (vn n) (tn n)) ∧ (∀ n, 0 ≤ rn n) ∧
        ∀ n, (K : Set E3) ∩ (planeSlice (vn n) (tn n) : Set E3) =
          Metric.closedBall (cn n) (rn n) ∩ (planeSlice (vn n) (tn n) : Set E3) := by
    choose c r hc hr heq using hgood; exact ⟨c, r, hc, hr, heq⟩
  have hcn_memK : ∀ n, cn n ∈ (K : Set E3) := fun n ↦
    ((Set.ext_iff.mp (hK_eq n) (cn n)).mpr
      ⟨Metric.mem_closedBall_self (hrn_nn n), hcn_plane n⟩).1
  have hrn_le : ∀ n, rn n ≤ Metric.diam (K : Set E3) := fun n ↦ by
    obtain ⟨w, hw_norm, hw_orth⟩ := exists_unit_orthogonal_one (vn n)
    have hpt_K : cn n + rn n • w ∈ (K : Set E3) := by
      have hpl : cn n + rn n • w ∈ planeSlice (vn n) (tn n) := by
        rw [mem_planeSlice_iff, inner_add_right, real_inner_smul_right, hw_orth, mul_zero,
          add_zero]; exact mem_planeSlice_iff.mp (hcn_plane n)
      have hb : cn n + rn n • w ∈ Metric.closedBall (cn n) (rn n) := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hw_norm, mul_one,
          Real.norm_of_nonneg (hrn_nn n)]
      exact ((Set.ext_iff.mp (hK_eq n) _).mpr ⟨hb, hpl⟩).1
    have hdist : dist (cn n + rn n • w) (cn n) = rn n := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hw_norm, mul_one,
        Real.norm_of_nonneg (hrn_nn n)]
    exact hdist ▸ Metric.dist_le_diam_of_mem K.isBounded hpt_K (hcn_memK n)
  obtain ⟨⟨c, r⟩, ⟨hc_memK, hr_Icc⟩, φ, hφ_strict, hφ_lim⟩ :=
    (K.isCompact.prod
      (isCompact_Icc (a := (0 : ℝ)) (b := Metric.diam (K : Set E3)))).tendsto_subseq
      (x := fun n ↦ (cn n, rn n)) fun n ↦ ⟨hcn_memK n, ⟨hrn_nn n, hrn_le n⟩⟩
  have hc_lim : Tendsto (cn ∘ φ) atTop (𝓝 c) := continuous_fst.continuousAt.tendsto.comp hφ_lim
  have hr_lim : Tendsto (rn ∘ φ) atTop (𝓝 r) := continuous_snd.continuousAt.tendsto.comp hφ_lim
  have hv_sub : Tendsto (vn ∘ φ) atTop (𝓝 v) :=
    ((hlim_v.comp (tendsto_add_atTop_nat N)).comp hφ_strict.tendsto_atTop).congr
      fun n ↦ (hvn_def (φ n)).symm
  have ht_sub : Tendsto (tn ∘ φ) atTop (𝓝 t) :=
    ((hlim_t.comp (tendsto_add_atTop_nat N)).comp hφ_strict.tendsto_atTop).congr
      fun n ↦ (htn_def (φ n)).symm
  have hc_plane : c ∈ planeSlice v t := by
    rw [mem_planeSlice_iff]
    have h1 : Tendsto (fun n ↦ ⟪(vn (φ n) : E3), cn (φ n)⟫) atTop (𝓝 ⟪(v : E3), c⟫) :=
      (continuous_subtype_val.continuousAt.tendsto.comp hv_sub).inner hc_lim
    exact tendsto_nhds_unique
      (h1.congr fun n ↦ mem_planeSlice_iff.mp (hcn_plane (φ n))) ht_sub
  have hint_ball : ∀ y ∈ interior (K : Set E3) ∩ (planeSlice v t : Set E3), dist y c ≤ r := by
    rintro y ⟨hy_int, hy_pl⟩
    obtain ⟨δy, hδy, hby⟩ := Metric.isOpen_iff.mp isOpen_interior y hy_int
    obtain ⟨hyn_pl, hyn_lim⟩ := plane_shift_mem_and_tendsto hy_pl hv_sub ht_sub
    have hev_le : ∀ᶠ n in atTop,
        dist (y + (tn (φ n) - ⟪(vn (φ n) : E3), y⟫) • (vn (φ n) : E3))
          (cn (φ n)) ≤ rn (φ n) := by
      filter_upwards [hyn_lim.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδy))]
        with n hyn
      exact Metric.mem_closedBall.mp
        (((Set.ext_iff.mp (hK_eq (φ n)) _).mp ⟨interior_subset (hby hyn), hyn_pl n⟩).1)
    exact le_of_tendsto_of_tendsto (hyn_lim.dist hc_lim) hr_lim hev_le
  have hsub_K_cb :
      (K : Set E3) ∩ (planeSlice v t : Set E3) ⊆
        Metric.closedBall c r ∩ (planeSlice v t : Set E3) := by
    rintro y ⟨hyK, hy_pl⟩
    refine ⟨Metric.mem_closedBall.mpr ?_, hy_pl⟩
    refine le_of_tendsto ((tendsto_combo_atTop y p₀).dist tendsto_const_nhds)
      (Eventually.of_forall fun k ↦ ?_)
    let θ : ℝ := 1 / ((k : ℝ) + 2)
    have hθ0 : 0 < θ := by positivity
    have hθ1 : θ < 1 := by dsimp only [θ]; rw [div_lt_one (by positivity)]; linarith
    exact hint_ball ((1 - θ) • y + θ • p₀)
      ⟨K.convex.combo_self_interior_mem_interior hyK hp₀_int (by linarith) hθ0 (by ring),
        (convex_planeSlice v t) hy_pl hp₀_plane (by linarith) hθ0.le (by ring)⟩
  exact ⟨c, r, hc_plane, hr_Icc.1, Subset.antisymm hsub_K_cb
    (closedBall_inter_planeSlice_subset_of_limit K hc_memK hc_plane hv_sub hc_lim hr_lim
      (fun n ↦ hcn_plane (φ n)) (fun n ↦ hK_eq (φ n)))⟩

private lemma exists_diam_pair_of_nonempty_interior (K : ConvexBody E3)
    (hK_int : (interior (K : Set E3)).Nonempty) :
    ∃ (p q : E3), p ∈ (K : Set E3) ∧ q ∈ (K : Set E3) ∧
      0 < dist p q ∧ dist p q = Metric.diam (K : Set E3) := by
  have hf_cont : Continuous (fun z : E3 × E3 ↦ dist z.1 z.2) := continuous_fst.dist continuous_snd
  obtain ⟨⟨p, q⟩, ⟨hp, hq⟩, hmax⟩ :=
    (K.isCompact.prod K.isCompact).exists_isMaxOn (K.nonempty.prod K.nonempty) hf_cont.continuousOn
  have hdiam : dist p q = Metric.diam (K : Set E3) :=
    le_antisymm (Metric.dist_le_diam_of_mem K.isBounded hp hq)
      (Metric.diam_le_of_forall_dist_le dist_nonneg
        fun x hx y hy ↦ isMaxOn_iff.mp hmax (x, y) ⟨hx, hy⟩)
  obtain ⟨x₀, hx₀⟩ := hK_int
  obtain ⟨δ₀, hδ₀, hb₀⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  let u : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hu : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
  have hx₁ : x₀ + (δ₀ / 2) • u ∈ (K : Set E3) := interior_subset <| hb₀ <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
      Real.norm_of_nonneg (by positivity)]; linarith
  have hd : dist (x₀ + (δ₀ / 2) • u) x₀ = δ₀ / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
      Real.norm_of_nonneg (by positivity)]
  have hpos_diam : 0 < Metric.diam (K : Set E3) := by
    linarith [Metric.dist_le_diam_of_mem K.isBounded hx₁ (interior_subset hx₀)]
  exact ⟨p, q, hp, hq, hdiam.symm ▸ hpos_diam, hdiam⟩

private lemma section_eq_closedBall_mid_halfDiam (K : ConvexBody E3)
    {p q : E3} (hpK : p ∈ (K : Set E3)) (hqK : q ∈ (K : Set E3))
    (hdiam : dist p q = Metric.diam (K : Set E3))
    {v : Metric.sphere (0 : E3) 1} {t : ℝ}
    (hp_pl : p ∈ planeSlice v t) (hq_pl : q ∈ planeSlice v t)
    {c : E3} {r : ℝ} (hc_pl : c ∈ planeSlice v t) (hr : 0 ≤ r)
    (hsec : (K : Set E3) ∩ (planeSlice v t : Set E3) =
      Metric.closedBall c r ∩ (planeSlice v t : Set E3)) :
    c = (1 / 2 : ℝ) • (p + q) ∧ r = dist p q / 2 := by
  let R : ℝ := dist p q / 2
  let c₀ : E3 := (1 / 2 : ℝ) • (p + q)
  have hp_cb : dist p c ≤ r :=
    Metric.mem_closedBall.mp (((Set.ext_iff.mp hsec p).mp ⟨hpK, hp_pl⟩).1)
  have hq_cb : dist q c ≤ r :=
    Metric.mem_closedBall.mp (((Set.ext_iff.mp hsec q).mp ⟨hqK, hq_pl⟩).1)
  have hR_le_r : R ≤ r := by dsimp only [R]; linarith [dist_triangle p c q, dist_comm c q]
  have hr_le_R : r ≤ R := by
    obtain ⟨w, hw_norm, hw_orth⟩ := exists_unit_orthogonal_one (v : E3)
    have hpt1_K : c + r • w ∈ (K : Set E3) :=
      ((Set.ext_iff.mp hsec (c + r • w)).mpr
        ⟨by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hw_norm,
              mul_one, Real.norm_of_nonneg hr],
         SetLike.mem_coe.mpr <| mem_planeSlice_iff.mpr <| by
           rw [inner_add_right, real_inner_smul_right, hw_orth, mul_zero, add_zero]
           exact mem_planeSlice_iff.mp hc_pl⟩).1
    have hpt2_K : c - r • w ∈ (K : Set E3) :=
      ((Set.ext_iff.mp hsec (c - r • w)).mpr
        ⟨by rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
              hw_norm, mul_one, Real.norm_of_nonneg hr],
         SetLike.mem_coe.mpr <| mem_planeSlice_iff.mpr <| by
           rw [inner_sub_right, real_inner_smul_right, hw_orth, mul_zero, sub_zero]
           exact mem_planeSlice_iff.mp hc_pl⟩).1
    have hdist12 : dist (c + r • w) (c - r • w) = 2 * r := by
      rw [dist_eq_norm, show (c + r • w) - (c - r • w) = (2 * r) • w by module,
        norm_smul, hw_norm, mul_one, Real.norm_of_nonneg (by linarith)]
    dsimp only [R]
    linarith [hdiam ▸ Metric.dist_le_diam_of_mem K.isBounded hpt1_K hpt2_K]
  have hr_eq : r = R := le_antisymm hr_le_R hR_le_r
  have hpc_eq : p - c = (c₀ - c) + (1 / 2 : ℝ) • (p - q) := by
    dsimp only [c₀]; module
  have hqc_eq : q - c = (c₀ - c) - (1 / 2 : ℝ) • (p - q) := by
    dsimp only [c₀]; module
  have hpara : dist p c ^ 2 + dist q c ^ 2 = 2 * dist c₀ c ^ 2 + 2 * R ^ 2 := by
    have h1 := norm_add_sq_real (c₀ - c) ((1 / 2 : ℝ) • (p - q))
    have h2 := norm_sub_sq_real (c₀ - c) ((1 / 2 : ℝ) • (p - q))
    have hhalf : ‖(1 / 2 : ℝ) • (p - q)‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm]; dsimp only [R]; ring
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hpc_eq, hqc_eq]
    rw [hhalf] at h1 h2
    linarith
  have hsq_le : dist p c ^ 2 + dist q c ^ 2 ≤ 2 * R ^ 2 := by
    nlinarith [pow_le_pow_left₀ dist_nonneg (hr_eq ▸ hp_cb) 2,
      pow_le_pow_left₀ dist_nonneg (hr_eq ▸ hq_cb) 2]
  have hc_dist : dist c₀ c = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  exact ⟨(eq_of_dist_eq_zero hc_dist).symm, hr_eq⟩

/-- **All-planar-sections-are-disks ball characterization**: if a 3D convex body
`K : ConvexBody E3` with nonempty interior satisfies that for almost every plane `(v, t)` (with
respect to `(volume : Measure E3).toSphere.prod volume`) on which `K ∩ planeSlice v t` has
nonempty relative interior inside `planeSlice v t`, that section equals
`Metric.closedBall c r ∩ planeSlice v t` for some `c ∈ planeSlice v t` and `r ≥ 0`, then `K` is
a closed ball `Metric.closedBall c₀ R` with `0 < R`. -/
theorem isClosedBall_of_ae_plane_section_isClosedBall (K : ConvexBody E3)
    (hK_int : (interior (K : Set E3)).Nonempty)
    (hsec : ∀ᵐ p : Metric.sphere (0 : E3) 1 × ℝ
        ∂((volume : Measure E3).toSphere.prod volume),
      (interior (Subtype.val ⁻¹' (K : Set E3) : Set (planeSlice p.1 p.2))).Nonempty →
        ∃ (c : E3) (r : ℝ), c ∈ planeSlice p.1 p.2 ∧ 0 ≤ r ∧
          (K : Set E3) ∩ (planeSlice p.1 p.2 : Set E3) =
            Metric.closedBall c r ∩ (planeSlice p.1 p.2 : Set E3)) :
    ∃ (c₀ : E3) (R : ℝ), 0 < R ∧ (K : Set E3) = Metric.closedBall c₀ R := by
  obtain ⟨p, q, hpK, hqK, hpq_pos, hdiam⟩ := exists_diam_pair_of_nonempty_interior K hK_int
  obtain ⟨R, hR_def⟩ : ∃ R : ℝ, R = dist p q / 2 := ⟨_, rfl⟩
  have hR_pos : 0 < R := hR_def ▸ half_pos hpq_pos
  obtain ⟨c₀, hc₀_def⟩ : ∃ c₀ : E3, c₀ = (1 / 2 : ℝ) • (p + q) := ⟨_, rfl⟩
  have hc₀_K : c₀ ∈ (K : Set E3) := by
    rw [hc₀_def, smul_add]
    exact K.convex hpK hqK (by norm_num) (by norm_num) (by norm_num)
  have hsec_all : ∀ {v : Metric.sphere (0 : E3) 1} {t : ℝ},
      p ∈ planeSlice v t → q ∈ planeSlice v t →
      (interior (K : Set E3) ∩ (planeSlice v t : Set E3)).Nonempty →
      (K : Set E3) ∩ (planeSlice v t : Set E3) =
        Metric.closedBall c₀ R ∩ (planeSlice v t : Set E3) := by
    intro v t hp_pl hq_pl hint
    obtain ⟨c, r, hc_pl, hr_nn, hK_cb⟩ := section_isClosedBall_of_meets_interior K hsec hint
    obtain ⟨hc_eq, hr_eq⟩ :=
      section_eq_closedBall_mid_halfDiam K hpK hqK hdiam hp_pl hq_pl hc_pl hr_nn hK_cb
    rwa [hc_eq, hr_eq, ← hc₀_def, ← hR_def] at hK_cb
  have hpair_plane : ∀ {v : Metric.sphere (0 : E3) 1},
      ⟪(v : E3), q - p⟫ = 0 →
      p ∈ planeSlice v ⟪(v : E3), c₀⟫ ∧ q ∈ planeSlice v ⟪(v : E3), c₀⟫ := by
    intro v hv_orth
    have hpc₀ : p - c₀ = -(1 / 2 : ℝ) • (q - p) := by rw [hc₀_def]; module
    have hqc₀ : q - c₀ = (1 / 2 : ℝ) • (q - p) := by rw [hc₀_def]; module
    refine ⟨mem_planeSlice_iff.mpr ?_, mem_planeSlice_iff.mpr ?_⟩
    · have h0 : ⟪(v : E3), p - c₀⟫ = 0 := by rw [hpc₀, real_inner_smul_right, hv_orth, mul_zero]
      rwa [inner_sub_right, sub_eq_zero] at h0
    · have h0 : ⟪(v : E3), q - c₀⟫ = 0 := by rw [hqc₀, real_inner_smul_right, hv_orth, mul_zero]
      rwa [inner_sub_right, sub_eq_zero] at h0
  have hz_iff_of_int_plane : ∀ (z x_int : E3), x_int ∈ interior (K : Set E3) →
      (∀ v : Metric.sphere (0 : E3) 1, ⟪(v : E3), q - p⟫ = 0 →
        ⟪(v : E3), z - c₀⟫ = 0 → ⟪(v : E3), x_int - c₀⟫ = 0) →
      (z ∈ (K : Set E3) ↔ z ∈ Metric.closedBall c₀ R) := by
    intro z x_int hx_int hpl
    obtain ⟨v, hv_qp, hv_zc⟩ := exists_unit_orthogonal_two (q - p) (z - c₀)
    let t : ℝ := ⟪(v : E3), c₀⟫
    have ⟨hp_pl, hq_pl⟩ := hpair_plane hv_qp
    have hz_pl : z ∈ planeSlice v t := by
      rw [mem_planeSlice_iff]; have h0 : ⟪(v : E3), z - c₀⟫ = 0 := hv_zc
      rwa [inner_sub_right, sub_eq_zero] at h0
    have hx_pl : x_int ∈ planeSlice v t := by
      rw [mem_planeSlice_iff]; have h0 := hpl v hv_qp hv_zc
      rwa [inner_sub_right, sub_eq_zero] at h0
    have hsec_eq := hsec_all hp_pl hq_pl ⟨x_int, hx_int, hx_pl⟩
    exact ⟨fun hzK ↦ ((Set.ext_iff.mp hsec_eq z).mp ⟨hzK, hz_pl⟩).1,
      fun hzB ↦ ((Set.ext_iff.mp hsec_eq z).mpr ⟨hzB, hz_pl⟩).1⟩
  have hc₀_int : c₀ ∈ interior (K : Set E3) := by
    obtain ⟨x₀, hx₀_int⟩ := hK_int
    obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
    set ℓ : Submodule ℝ E3 := ℝ ∙ (q - p)
    set y₀ : E3 := (ℓᗮ.starProjection (x₀ - c₀) : E3)
    have hx₀_decomp : (x₀ - c₀) - y₀ ∈ ℓ := by
      have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := ℓ) (x₀ - c₀)
      have heq : (x₀ - c₀) - y₀ = (ℓ.starProjection (x₀ - c₀) : E3) := by
        dsimp only [y₀]
        conv_lhs => enter [1]; rw [← hsum]
        exact add_sub_cancel_right _ _
      rw [heq]
      exact Submodule.starProjection_apply_mem ℓ (x₀ - c₀)
    by_cases hy₀ : y₀ = 0
    · have hx₀_ℓ : x₀ - c₀ ∈ ℓ := by simpa [hy₀] using hx₀_decomp
      have hcb_sub : Metric.closedBall c₀ R ⊆ (K : Set E3) := fun z hz ↦
        (hz_iff_of_int_plane z x₀ hx₀_int fun v hv_qp _ ↦ by
          obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hx₀_ℓ
          rw [← hα, real_inner_smul_right, hv_qp, mul_zero]).mpr hz
      exact interior_mono hcb_sub (Metric.ball_subset_interior_closedBall
        (Metric.mem_ball_self hR_pos))
    · have hy₀_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀
      obtain ⟨e₁, he₁_def⟩ : ∃ e₁ : E3, e₁ = ‖y₀‖⁻¹ • y₀ := ⟨_, rfl⟩
      have he₁_norm : ‖e₁‖ = 1 := he₁_def ▸ norm_smul_inv_norm hy₀
      have he₁_orth : e₁ ∈ ℓᗮ := he₁_def ▸ ℓᗮ.smul_mem _ (Submodule.starProjection_apply_mem _ _)
      have he₁_qp : ⟪e₁, q - p⟫ = 0 :=
        Submodule.inner_left_of_mem_orthogonal
          (Submodule.subset_span (Set.mem_singleton _)) he₁_orth
      have he₁_x₀ : ⟪e₁, x₀ - c₀⟫ = ‖y₀‖ := by
        have h0 : ⟪e₁, (x₀ - c₀) - y₀⟫ = 0 :=
          Submodule.inner_left_of_mem_orthogonal hx₀_decomp he₁_orth
        rw [inner_sub_right, sub_eq_zero] at h0
        rw [h0, he₁_def, real_inner_smul_left, real_inner_self_eq_norm_sq, sq]
        field_simp [hy₀_pos.ne']
      obtain ⟨e₂_sp, he₂_qp, he₂_e₁⟩ := exists_unit_orthogonal_two (q - p) e₁
      set e₂ : E3 := (e₂_sp : E3)
      have he₂_norm : ‖e₂‖ = 1 := norm_eq_of_mem_sphere e₂_sp
      have he₂_orth : e₂ ∈ ℓᗮ := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr he₂_qp
      have he₂_x₀ : ⟪e₂, x₀ - c₀⟫ = 0 := by
        have h0 : ⟪e₂, (x₀ - c₀) - y₀⟫ = 0 :=
          Submodule.inner_left_of_mem_orthogonal hx₀_decomp he₂_orth
        have hy₀_eq : y₀ = ‖y₀‖ • e₁ := by
          rw [he₁_def, smul_smul, mul_inv_cancel₀ hy₀_pos.ne', one_smul]
        rwa [inner_sub_right, hy₀_eq, real_inner_smul_right, he₂_e₁, mul_zero, sub_zero] at h0
      set ε : ℝ := min (Real.pi / 4) (δ₀ / (2 * ‖y₀‖))
      have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
      have hε_lt_pi : ε < Real.pi := (min_le_left _ _).trans_lt (by linarith [Real.pi_pos])
      have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε_pos hε_lt_pi
      have hsin_mul_lt : Real.sin ε * ‖y₀‖ < δ₀ := by
        have hsin_le : Real.sin ε ≤ ε := Real.sin_le hε_pos.le
        have h1 : ε * ‖y₀‖ ≤ (δ₀ / (2 * ‖y₀‖)) * ‖y₀‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hy₀_pos.le
        have h2 : (δ₀ / (2 * ‖y₀‖)) * ‖y₀‖ = δ₀ / 2 := by field_simp [hy₀_pos.ne']
        nlinarith [hy₀_pos]
      have hK_e₁ : c₀ + R • e₁ ∈ (K : Set E3) ∧ c₀ - R • e₁ ∈ (K : Set E3) := by
        let t₀ : ℝ := ⟪e₂, c₀⟫
        have ⟨hp_pl, hq_pl⟩ := hpair_plane he₂_qp
        have hx₀_pl : x₀ ∈ planeSlice e₂_sp t₀ := by
          rw [mem_planeSlice_iff]; have h0 := he₂_x₀
          rwa [inner_sub_right, sub_eq_zero] at h0
        have hsec0 := hsec_all hp_pl hq_pl ⟨x₀, hx₀_int, hx₀_pl⟩
        exact ⟨((Set.ext_iff.mp hsec0 (c₀ + R • e₁)).mpr ⟨by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, he₁_norm,
              mul_one, Real.norm_of_nonneg hR_pos.le],
            SetLike.mem_coe.mpr (mem_planeSlice_iff.mpr (by
              change ⟪e₂, c₀ + R • e₁⟫ = t₀
              rw [inner_add_right, real_inner_smul_right, he₂_e₁, mul_zero, add_zero]))⟩).1,
          ((Set.ext_iff.mp hsec0 (c₀ - R • e₁)).mpr ⟨by
            rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
              he₁_norm, mul_one, Real.norm_of_nonneg hR_pos.le],
            SetLike.mem_coe.mpr (mem_planeSlice_iff.mpr (by
              change ⟪e₂, c₀ - R • e₁⟫ = t₀
              rw [inner_sub_right, real_inner_smul_right, he₂_e₁, mul_zero, sub_zero]))⟩).1⟩
      obtain ⟨v₁_vec, hv₁_def⟩ : ∃ v₁_vec : E3,
          v₁_vec = Real.cos ε • e₂ + Real.sin ε • e₁ := ⟨_, rfl⟩
      have hv₁_norm : ‖v₁_vec‖ = 1 := norm_eq_one_of_sq <| by
        rw [hv₁_def, norm_add_sq_real, norm_smul, norm_smul, he₂_norm, he₁_norm, mul_one, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
          real_inner_smul_right, he₂_e₁, mul_zero, mul_zero, mul_zero, add_zero,
          Real.cos_sq_add_sin_sq]
      let v₁ : Metric.sphere (0 : E3) 1 := ⟨v₁_vec, mem_sphere_zero_iff_norm.mpr hv₁_norm⟩
      obtain ⟨w₁, hw₁_def⟩ : ∃ w₁ : E3,
          w₁ = (-Real.sin ε) • e₂ + Real.cos ε • e₁ := ⟨_, rfl⟩
      have hw₁_norm : ‖w₁‖ = 1 := norm_eq_one_of_sq <| by
        rw [hw₁_def, norm_add_sq_real, norm_smul, norm_smul, he₂_norm, he₁_norm, mul_one, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, sq_abs, sq_abs, real_inner_smul_left,
          real_inner_smul_right, he₂_e₁, mul_zero, mul_zero, mul_zero, add_zero]
        linear_combination Real.sin_sq_add_cos_sq ε
      have hv₁_w₁ : ⟪v₁_vec, w₁⟫ = 0 := by
        have he₁_e₂ : ⟪e₁, e₂⟫ = 0 := by rw [real_inner_comm]; exact he₂_e₁
        simp only [hv₁_def, hw₁_def, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_self_eq_norm_sq, he₂_norm, he₁_norm, he₂_e₁, he₁_e₂]
        ring
      have hv₁_qp : ⟪(v₁ : E3), q - p⟫ = 0 := by
        change ⟪v₁_vec, q - p⟫ = 0
        rw [hv₁_def, inner_add_left, real_inner_smul_left, real_inner_smul_left, he₂_qp, he₁_qp,
          mul_zero, mul_zero, add_zero]
      have hK_w₁ : c₀ + R • w₁ ∈ (K : Set E3) ∧ c₀ - R • w₁ ∈ (K : Set E3) := by
        let t₁ : ℝ := ⟪v₁_vec, c₀⟫
        have ⟨hp_pl, hq_pl⟩ := hpair_plane hv₁_qp
        let x' : E3 := x₀ - (Real.sin ε * ‖y₀‖) • v₁_vec
        have hx'_int : x' ∈ interior (K : Set E3) := hball₀ <| by
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hv₁_norm,
            mul_one, Real.norm_of_nonneg (mul_nonneg hsin_pos.le hy₀_pos.le)]; exact hsin_mul_lt
        have hx'_pl : x' ∈ planeSlice v₁ t₁ := by
          rw [mem_planeSlice_iff]; change ⟪v₁_vec, x'⟫ = t₁
          have hsub0 : ⟪v₁_vec, x' - c₀⟫ = 0 := by
            rw [show x' - c₀ = (x₀ - c₀) - (Real.sin ε * ‖y₀‖) • v₁_vec by dsimp [x']; abel,
              inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq v₁_vec, hv₁_norm,
              one_pow, mul_one, hv₁_def, inner_add_left, real_inner_smul_left,
              real_inner_smul_left, he₂_x₀, he₁_x₀]; ring
          rwa [inner_sub_right, sub_eq_zero] at hsub0
        have hsec1 := hsec_all hp_pl hq_pl ⟨x', hx'_int, hx'_pl⟩
        exact ⟨((Set.ext_iff.mp hsec1 (c₀ + R • w₁)).mpr ⟨by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hw₁_norm,
              mul_one, Real.norm_of_nonneg hR_pos.le],
            SetLike.mem_coe.mpr (mem_planeSlice_iff.mpr (by
              change ⟪v₁_vec, c₀ + R • w₁⟫ = t₁
              rw [inner_add_right, real_inner_smul_right, hv₁_w₁, mul_zero, add_zero]))⟩).1,
          ((Set.ext_iff.mp hsec1 (c₀ - R • w₁)).mpr ⟨by
            rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
              hw₁_norm, mul_one, Real.norm_of_nonneg hR_pos.le],
            SetLike.mem_coe.mpr (mem_planeSlice_iff.mpr (by
              change ⟪v₁_vec, c₀ - R • w₁⟫ = t₁
              rw [inner_sub_right, real_inner_smul_right, hv₁_w₁, mul_zero, sub_zero]))⟩).1⟩
      let b : Fin 3 → E3 := ![(1 / 2 : ℝ) • (p - q), R • e₁, R • w₁]
      have hK_pm : ∀ i : Fin 3, c₀ + b i ∈ (K : Set E3) ∧ c₀ - b i ∈ (K : Set E3) := fun i ↦ by
        fin_cases i
        · have hp_eq : c₀ + (1 / 2 : ℝ) • (p - q) = p := by rw [hc₀_def]; module
          have hq_eq : c₀ - (1 / 2 : ℝ) • (p - q) = q := by rw [hc₀_def]; module
          exact ⟨hp_eq.symm ▸ hpK, hq_eq.symm ▸ hqK⟩
        · exact hK_e₁
        · exact hK_w₁
      have hli : LinearIndependent ℝ b := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hg_exp : g 0 • ((1 / 2 : ℝ) • (p - q)) + g 1 • (R • e₁) + g 2 • (R • w₁) = 0 := by
          simpa [Fin.sum_univ_three, b, add_assoc] using hg
        have hqp_pos : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
          rw [h, dist_self] at hpq_pos; exact lt_irrefl 0 hpq_pos)
        have hg0 : g 0 = 0 := by
          have h0 := congrArg (inner ℝ (q - p)) hg_exp
          have he₁_qp' : ⟪q - p, e₁⟫ = 0 := by rw [real_inner_comm, he₁_qp]
          have he₂_qp' : ⟪q - p, e₂⟫ = 0 := by rw [real_inner_comm]; exact he₂_qp
          have hw₁_qp : ⟪q - p, w₁⟫ = 0 := by
            simp only [hw₁_def, inner_add_right, real_inner_smul_right, he₂_qp', he₁_qp']; ring
          have hpq_inner : ⟪q - p, p - q⟫ = -‖q - p‖ ^ 2 := by
            rw [show p - q = -(q - p) by abel, inner_neg_right, real_inner_self_eq_norm_sq]
          simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
            he₁_qp', hw₁_qp, hpq_inner] at h0
          nlinarith [sq_pos_of_pos hqp_pos]
        have hg2 : g 2 = 0 := by
          have h0 := congrArg (inner ℝ e₂) hg_exp
          have he₂_pq : ⟪e₂, p - q⟫ = 0 := by
            rw [show p - q = -(q - p) by abel, inner_neg_right, he₂_qp, neg_zero]
          have he₂_w₁ : ⟪e₂, w₁⟫ = -Real.sin ε := by
            simp only [hw₁_def, inner_add_right, real_inner_smul_right,
              real_inner_self_eq_norm_sq, he₂_norm, he₂_e₁]; ring
          simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
            he₂_pq, he₂_e₁, he₂_w₁] at h0
          nlinarith [mul_pos hR_pos hsin_pos]
        have hg1 : g 1 = 0 := by
          rw [hg0, hg2, zero_smul, zero_smul, zero_add, add_zero] at hg_exp
          exact (smul_eq_zero.mp hg_exp).resolve_right (smul_ne_zero hR_pos.ne' fun h ↦ by
            rw [h, norm_zero] at he₁_norm; norm_num at he₁_norm)
        intro i; fin_cases i <;> assumption
      let T : (Fin 3 → ℝ) →ₗ[ℝ] E3 :=
        { toFun := fun α ↦ ∑ i : Fin 3, α i • b i
          map_add' := fun α β ↦ by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun r α ↦ by simp [mul_smul, Finset.smul_sum] }
      have hT_inj : Function.Injective T := fun α β hαβ ↦ by
        have hsub : ∑ i : Fin 3, (α - β) i • b i = 0 := by
          simpa [T, sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using hαβ
        ext i
        exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (α - β) hsub i)
      have hdim : Module.finrank ℝ (Fin 3 → ℝ) = Module.finrank ℝ E3 := by simp
      let e : (Fin 3 → ℝ) ≃ₗ[ℝ] E3 :=
        LinearEquiv.ofBijective T
          ⟨hT_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hT_inj⟩
      have he_cont : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
      let U : Set E3 := (fun z : E3 ↦ e.symm (z - c₀)) ⁻¹'
        Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Ioo (-(1 / 3 : ℝ)) (1 / 3))
      have hU_open : IsOpen U := (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
        (he_cont.comp (continuous_id.sub continuous_const))
      have hc₀_U : c₀ ∈ U := by
        simp only [U, Set.mem_preimage, sub_self, map_zero, Set.mem_pi, Set.mem_univ,
          forall_true_left, Pi.zero_apply, Set.mem_Ioo]; intro _; constructor <;> norm_num
      have hU_sub : U ⊆ (K : Set E3) := fun z hz ↦ by
        simp only [U, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
          Set.mem_Ioo] at hz
        let α : Fin 3 → ℝ := e.symm (z - c₀)
        have hα_abs : ∀ i : Fin 3, |α i| < 1 / 3 := fun i ↦ abs_lt.mpr (hz i)
        have hsum_lt : ∑ i : Fin 3, |α i| < 1 := by
          rw [Fin.sum_univ_three]; linarith [hα_abs 0, hα_abs 1, hα_abs 2]
        let pts : Option (Fin 3) → E3 := fun j ↦ match j with
          | none => c₀ | some i => c₀ + (if 0 ≤ α i then b i else -b i)
        let w : Option (Fin 3) → ℝ := fun j ↦ match j with
          | none => 1 - ∑ i : Fin 3, |α i| | some i => |α i|
        have hw_nn : ∀ j ∈ (Finset.univ : Finset (Option (Fin 3))), 0 ≤ w j := fun j _ ↦ by
          rcases j with _ | i <;> [exact sub_nonneg.mpr hsum_lt.le; exact abs_nonneg _]
        have hw_sum : ∑ j : Option (Fin 3), w j = 1 := by rw [Fintype.sum_option]; dsimp [w]; ring
        have hpts_mem : ∀ j ∈ (Finset.univ : Finset (Option (Fin 3))), pts j ∈ (K : Set E3) :=
          fun j _ ↦ by
            rcases j with _ | i
            · exact hc₀_K
            · dsimp only [pts]; split_ifs
              · exact (hK_pm i).1
              · rw [← sub_eq_add_neg]; exact (hK_pm i).2
        have hz_eq : ∑ j : Option (Fin 3), w j • pts j = z := by
          rw [Fintype.sum_option]; dsimp only [w, pts]
          have hterm : ∀ i : Fin 3, |α i| • (c₀ + (if 0 ≤ α i then b i else -b i)) =
              |α i| • c₀ + α i • b i := fun i ↦ by
            rw [smul_add]; congr 1; split_ifs with h
            · rw [abs_of_nonneg h]
            · push Not at h; rw [abs_of_neg h, smul_neg, neg_smul, neg_neg]
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_smul]
          have hbasis : ∑ i : Fin 3, α i • b i = z - c₀ := e.apply_symm_apply (z - c₀)
          rw [hbasis, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, add_sub_cancel]
        exact hz_eq ▸ K.convex.sum_mem hw_nn hw_sum hpts_mem
      exact mem_interior.mpr ⟨U, hU_sub, hU_open, hc₀_U⟩
  exact ⟨c₀, R, hR_pos, Set.ext fun z ↦ hz_iff_of_int_plane z c₀ hc₀_int fun v _ _ ↦ by simp⟩

end PlaneSectionRigidity

section Witnesses

/-- Positive witness for `ConvexBody.isClosedBall_of_ae_plane_section_isClosedBall`: the 3D closed
unit ball has nonempty interior and every plane meeting its interior intersects it in a closed
planar disk. -/
theorem ball_from_ae_plane_sections_unitBall_witness :
    let B : ConvexBody E3 := closedBall (0 : E3) 1 zero_le_one
    (interior (B : Set E3)).Nonempty ∧
      ∀ p : Metric.sphere (0 : E3) 1 × ℝ,
        (interior (Subtype.val ⁻¹' (B : Set E3) : Set (planeSlice p.1 p.2))).Nonempty →
          ∃ (c : E3) (r : ℝ), c ∈ planeSlice p.1 p.2 ∧ 0 ≤ r ∧
            (B : Set E3) ∩ (planeSlice p.1 p.2 : Set E3) =
              Metric.closedBall c r ∩ (planeSlice p.1 p.2 : Set E3) := by
  intro B
  have hB_coe : (B : Set E3) = Metric.closedBall (0 : E3) 1 := coe_closedBall 0 1 zero_le_one
  refine ⟨⟨0, by
    rw [hB_coe]
    exact Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)⟩, ?_⟩
  rintro ⟨v, t⟩ ⟨⟨x, hx_pl⟩, hx_int⟩
  have hx_B : x ∈ (B : Set E3) :=
    interior_subset (s := (Subtype.val ⁻¹' (B : Set E3) : Set (planeSlice v t))) hx_int
  rw [hB_coe, Metric.mem_closedBall, dist_zero_right] at hx_B
  have hvt : ⟪(v : E3), x⟫ = t := mem_planeSlice_iff.mp hx_pl
  have ht_abs : |t| ≤ 1 := by
    rw [← hvt]
    calc |⟪(v : E3), x⟫| ≤ ‖(v : E3)‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ = ‖x‖ := by rw [norm_eq_of_mem_sphere v, one_mul]
      _ ≤ 1 := hx_B
  have ht_sq : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  refine ⟨t • (v : E3), Real.sqrt (1 - t ^ 2), ?_, Real.sqrt_nonneg _, ?_⟩
  · rw [mem_planeSlice_iff, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere v, one_pow, mul_one]
  · ext y
    rw [Set.mem_inter_iff, Set.mem_inter_iff, hB_coe, Metric.mem_closedBall, dist_zero_right,
      Metric.mem_closedBall, dist_eq_norm]
    refine and_congr_left fun hy_pl ↦ ?_
    have hy_v : ⟪(v : E3), y⟫ = t := mem_planeSlice_iff.mp hy_pl
    have horth : ⟪t • (v : E3), y - t • (v : E3)⟫ = 0 := by
      rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere v, hy_v]; ring
    have hpyth : ‖y‖ ^ 2 = t ^ 2 + ‖y - t • (v : E3)‖ ^ 2 := by
      conv_lhs => rw [show y = t • (v : E3) + (y - t • (v : E3)) by abel]
      rw [norm_add_sq_real, horth, norm_smul, norm_eq_of_mem_sphere v, mul_one, Real.norm_eq_abs,
        sq_abs]; ring
    exact ⟨fun hy1 ↦ Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg y]), fun hyr ↦ by
      have hsq : ‖y - t • (v : E3)‖ ^ 2 ≤ 1 - t ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hyr 2).trans_eq (Real.sq_sqrt (sub_nonneg.mpr ht_sq))
      nlinarith [norm_nonneg y]⟩

end Witnesses

end ConvexBody
