module

public import PaperLib.Geometry.Convex.Schmuckenschlager.PolarDomination

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Schmuckenschläger's Distribution-Function Limit Theorem for Convex Autoconvolutions

This module completes the proof of Schmuckenschläger's distribution-function limit theorem
`Convex.exists_tendsto_volume_sublevel_autoconvolution` and the global sublevel bound
`Convex.exists_volume_sublevel_autoconvolution_le` for an arbitrary bounded convex set
$\Omega \subseteq E$ in a finite-dimensional real inner product space, handling subsingleton and
empty-interior degeneracies, the $1$-dimensional interval reduction, parabolic rescaling at
twice Alexandrov-differentiable boundary points, and dominated convergence on $S^{n-1}$.

## Main declarations

- **Schmuckenschläger's limit theorem & sublevel bound**:
  `Convex.exists_tendsto_volume_sublevel_autoconvolution`,
  `Convex.exists_volume_sublevel_autoconvolution_le`.
-/

@[expose] public section

open MeasureTheory Metric Module Set Filter
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Convex

section GoodDir

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private structure GoodDir (K : Set E) (r₀ : ℝ) (u : sphere (0 : E) 1) where
  u₀ : E
  hu₀ : ‖u₀‖ = 1
  F : (ℝ ∙ u₀)ᗮ → ℝ
  g_u : (ℝ ∙ u₀)ᗮ
  A_u : (ℝ ∙ u₀)ᗮ →L[ℝ] (ℝ ∙ u₀)ᗮ
  hx_u : (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E)) ∈
    ball (0 : (ℝ ∙ u₀)ᗮ) (r₀ / 4)
  hF_x : F ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E))) =
    -⟪u₀, radialRadius K u • (u : E)⟫
  hp_dec : radialRadius K u • (u : E) =
    ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E)) : E) -
      F ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E))) • u₀
  hF_conv : ConvexOn ℝ univ F
  hF_eq : EqOn F (chartFn K u₀) (ball (0 : (ℝ ∙ u₀)ᗮ) (r₀ / 2))
  hd : DifferentiableAt ℝ F ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E)))
  hg : gradient F ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E))) = g_u
  hA_pos : A_u.IsPositive
  hlo : (fun x' ↦ F x' -
      F ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E))) -
      ⟪g_u, x' - (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E))⟫ -
      ⟪A_u (x' - (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E))),
        x' - (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E))⟫ / 2)
    =o[𝓝 ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E)))]
    fun x' ↦ ‖x' - (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E))‖ ^ 2

private noncomputable def GoodDir.x_u {K : Set E} {r₀ : ℝ} {u : sphere (0 : E) 1}
    (G : GoodDir K r₀ u) : (ℝ ∙ G.u₀)ᗮ :=
  (ℝ ∙ G.u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E))

private noncomputable def GoodDir.u_H {K : Set E} {r₀ : ℝ} {u : sphere (0 : E) 1}
    (G : GoodDir K r₀ u) : (ℝ ∙ G.u₀)ᗮ :=
  (ℝ ∙ G.u₀)ᗮ.orthogonalProjectionOnto (u : E)

private noncomputable def GoodDir.c_u {K : Set E} {r₀ : ℝ} {u : sphere (0 : E) 1}
    (G : GoodDir K r₀ u) : ℝ :=
  ⟪G.u₀, (u : E)⟫ + ⟪G.g_u, G.u_H⟫

private noncomputable def GoodDir.E_σ {K : Set E} {r₀ : ℝ} {u : sphere (0 : E) 1}
    (G : GoodDir K r₀ u) (σ : ℝ) : Set ((ℝ ∙ G.u₀)ᗮ × ℝ) :=
  {p | (radialRadius K u - σ) • (u : E) +
      (((√σ • p.1 : (ℝ ∙ G.u₀)ᗮ) : E) + (σ * p.2 - ⟪G.g_u, √σ • p.1⟫) • G.u₀) ∈ K ∧
    (radialRadius K u - σ) • (u : E) -
      (((√σ • p.1 : (ℝ ∙ G.u₀)ᗮ) : E) + (σ * p.2 - ⟪G.g_u, √σ • p.1⟫) • G.u₀) ∈ K}

end GoodDir

section Schmuckenschlager

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma exists_tendsto_of_subsingleton [Subsingleton E] (Ω : Set E) :
    ∃ C : ℝ, 0 ≤ C ∧
      Tendsto (fun t : ℝ ↦
        volume.real {x ∈ Ω + Ω | autoconvolution Ω x < t} /
          t ^ (2 / ((Module.finrank ℝ E : ℝ) + 1))) (𝓝[>] 0) (𝓝 C) := by
  refine ⟨0, le_rfl, ?_⟩
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨a, ha⟩; · simp
  have hΩ_eq : Ω = {a} := Set.eq_singleton_iff_unique_mem.mpr ⟨ha, fun _ _ ↦ Subsingleton.elim _ _⟩
  have hadd_eq : Ω + Ω = {a + a} := by rw [hΩ_eq]; ext x; simp [Subsingleton.elim x (a + a)]
  have hω : autoconvolution Ω (a + a) = 1 := by
    have hinter : Ω ∩ {y : E | (a + a) - y ∈ Ω} = {a} := by
      ext y; simp only [hΩ_eq, mem_inter_iff, mem_singleton_iff, mem_ofPred_eq]
      exact ⟨fun ⟨hy, _⟩ ↦ hy, fun hy ↦ ⟨hy, Subsingleton.elim _ _⟩⟩
    rw [autoconvolution_def, hinter, measureReal_def,
      TauCeti.volume_eq_one_of_subsingleton (singleton_nonempty a), ENNReal.toReal_one]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hemp : {x ∈ Ω + Ω | autoconvolution Ω x < t} = ∅ := by
    rw [hadd_eq]; ext x
    simp only [mem_ofPred_eq, mem_singleton_iff, mem_empty_iff_false, iff_false]
    rintro ⟨rfl, hlt⟩; linarith [ht.2]
  rw [hemp, measureReal_empty, zero_div]

private lemma exists_tendsto_of_interior_eq_empty {Ω : Set E} (hΩ_conv : Convex ℝ Ω)
    (hΩ_int : interior Ω = ∅) :
    ∃ C : ℝ, 0 ≤ C ∧
      Tendsto (fun t : ℝ ↦
        volume.real {x ∈ Ω + Ω | autoconvolution Ω x < t} /
          t ^ (2 / ((Module.finrank ℝ E : ℝ) + 1))) (𝓝[>] 0) (𝓝 C) := by
  refine ⟨0, le_rfl, ?_⟩
  have hvol0 : volume (Ω + Ω) = 0 := by
    rcases Ω.eq_empty_or_nonempty with rfl | ⟨p, hp⟩; · simp
    have hspan_ne : affineSpan ℝ Ω ≠ ⊤ := fun htop ↦ by
      obtain ⟨q, hq⟩ := hΩ_conv.interior_nonempty_iff_affineSpan_eq_top.mpr htop
      rw [hΩ_int] at hq; exact hq
    have hvec_ne : vectorSpan ℝ Ω ≠ ⊤ := fun htop ↦ hspan_ne <| AffineSubspace.ext fun z ↦ by
      simp only [AffineSubspace.mem_top, iff_true]
      simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction
        (by rw [direction_affineSpan, htop]; exact Submodule.mem_top :
          z -ᵥ p ∈ (affineSpan ℝ Ω).direction) (subset_affineSpan ℝ Ω hp)
    have hsub : Ω + Ω ⊆ (p + p) +ᵥ (vectorSpan ℝ Ω : Set E) := by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact ⟨(x - p) + (y - p), Submodule.add_mem _ (vsub_mem_vectorSpan ℝ hx hp)
        (vsub_mem_vectorSpan ℝ hy hp), by change (p + p) + ((x - p) + (y - p)) = x + y; abel⟩
    have hpre : ((p + p) +ᵥ (vectorSpan ℝ Ω : Set E)) =
        (fun z ↦ -(p + p) + z) ⁻¹' (vectorSpan ℝ Ω : Set E) := by
      ext z; simp [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    refine measure_mono_null hsub ?_
    rw [hpre, measure_preimage_add, Measure.addHaar_submodule volume (vectorSpan ℝ Ω) hvec_ne]
  have hsub_zero (t : ℝ) : volume.real {x ∈ Ω + Ω | autoconvolution Ω x < t} = 0 := by
    rw [measureReal_def,
      measure_mono_null (s := {x ∈ Ω + Ω | autoconvolution Ω x < t}) (fun _ hx ↦ hx.1) hvol0,
      ENNReal.toReal_zero]
  simp_rw [hsub_zero, zero_div]; exact tendsto_const_nhds

private lemma exists_tendsto_of_finrank_eq_one (hdim : Module.finrank ℝ E = 1)
    {K : Set E} (hK_conv : Convex ℝ K) (hK_closed : IsClosed K) {r₀ R₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ball (0 : E) r₀ ⊆ K) (hK_bdd : K ⊆ closedBall (0 : E) R₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      Tendsto (fun t : ℝ ↦
        volume.real {x ∈ K + K | autoconvolution K x < t} /
          t ^ (2 / ((Module.finrank ℝ E : ℝ) + 1))) (𝓝[>] 0) (𝓝 C) := by
  let v₀ : E := stdOrthonormalBasis ℝ E ⟨0, hdim ▸ zero_lt_one⟩
  have hv₀ : ‖v₀‖ = 1 := (stdOrthonormalBasis ℝ E).orthonormal.1 ⟨0, hdim ▸ zero_lt_one⟩
  have hsp : Submodule.span ℝ {v₀} = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((finrank_span_singleton (norm_pos_iff.mp (hv₀ ▸ one_pos))).trans hdim.symm)
  let e : ℝ ≃ₗᵢ[ℝ] E :=
    { toFun := fun t ↦ t • v₀, invFun := fun x ↦ ⟪v₀, x⟫,
      map_add' := fun a b ↦ add_smul a b v₀,
      map_smul' := fun c a ↦ by simp [smul_smul],
      left_inv := fun t ↦ by simp [inner_smul_right, hv₀],
      right_inv := fun x ↦ by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hsp ▸ Submodule.mem_top (x := x))
        rw [← hc]; simp [inner_smul_right, hv₀]
      norm_map' := fun t ↦ by simp [norm_smul, hv₀] }
  let S : Set ℝ := e ⁻¹' K
  have hS_conv : Convex ℝ S := hK_conv.linear_preimage e.toLinearEquiv.toLinearMap
  have hS_comp : IsCompact S := e.toHomeomorph.isCompact_preimage.mpr
    (isCompact_of_isClosed_isBounded hK_closed (isBounded_closedBall.subset hK_bdd))
  have hS_ne : S.Nonempty := ⟨0, by simpa [S] using hball (mem_ball_self hr₀)⟩
  let a : ℝ := sInf S; let b : ℝ := sSup S
  have ha_mem : a ∈ S := hS_comp.isClosed.csInf_mem hS_ne hS_comp.bddBelow
  have hb_mem : b ∈ S := hS_comp.isClosed.csSup_mem hS_ne hS_comp.bddAbove
  have hS_eq : S = Icc a b := Set.Subset.antisymm
    (fun s hs ↦ ⟨csInf_le hS_comp.bddBelow hs, le_csSup hS_comp.bddAbove hs⟩)
    (hS_conv.ordConnected.out ha_mem hb_mem)
  have hr₀_mem : r₀ / 2 ∈ S := hball <| by
    rw [mem_ball_zero_iff, e.norm_map, Real.norm_of_nonneg (by positivity)]; linarith
  have hnr₀_mem : -(r₀ / 2) ∈ S := hball <| by
    rw [mem_ball_zero_iff, e.norm_map, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    linarith
  have ha_le : a ≤ -(r₀ / 2) := csInf_le hS_comp.bddBelow hnr₀_mem
  have hb_ge : r₀ / 2 ≤ b := le_csSup hS_comp.bddAbove hr₀_mem
  let L : ℝ := b - a; have hL_pos : 0 < L := by dsimp [L]; linarith
  let m : ℝ := (a + b) / 2
  have ha_eq : a = m - L / 2 := by dsimp [m, L]; ring
  have hb_eq : b = m + L / 2 := by dsimp [m, L]; ring
  have hS_add : S + S = Icc (2 * a) (2 * b) := by
    rw [hS_eq]; ext y; simp only [Set.mem_add]
    exact ⟨fun ⟨u, hu, v, hv, huv⟩ ↦ ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩,
      fun hy ↦ ⟨y / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩,
        y / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by ring⟩⟩
  have hω_S (y : ℝ) : autoconvolution S y = max (L - |y - 2 * m|) 0 := by
    have hS_ae : S =ᵐ[volume] Ioo a b := by rw [hS_eq]; exact Ioo_ae_eq_Icc.symm
    rw [congrFun (autoconvolution_congr_ae hS_ae) y]
    have hset : Ioo a b = m +ᵥ (L • Ioo (-1 / 2 : ℝ) (1 / 2)) := by
      ext z; simp only [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
        mem_smul_set_iff_inv_smul_mem₀ hL_pos.ne', smul_eq_mul]
      have hL : L * (L⁻¹ * (-m + z)) = -m + z := by field_simp [hL_pos.ne']
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith [ha_eq, hb_eq, hL]
    rw [hset, autoconvolution_vadd_apply,
      show y - 2 • m = L • (L⁻¹ * (y - 2 * m)) by
        rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul, two_smul]; ring,
      autoconvolution_smul hL_pos, Module.finrank_self, pow_one,
      autoconvolution_Ioo_neg_half_half, mul_max_of_nonneg _ _ hL_pos.le, mul_zero]
    congr 1; rw [mul_sub, mul_one, abs_mul, abs_of_pos (inv_pos.mpr hL_pos), ← mul_assoc,
      mul_inv_cancel₀ hL_pos.ne', one_mul]
  have hω_K (x : E) : autoconvolution K x = autoconvolution S (e.symm x) := by
    have hinter : K ∩ {z : E | x - z ∈ K} = e '' (S ∩ {w : ℝ | e.symm x - w ∈ S}) := by
      ext z; obtain ⟨w, rfl⟩ := e.surjective z
      simp only [mem_inter_iff, mem_ofPred_eq, e.injective.mem_set_image, S, mem_preimage]
      constructor <;> intro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> simpa [map_sub] using h2
    have hm_S : MeasurableSet (S ∩ {w : ℝ | e.symm x - w ∈ S}) :=
      hS_comp.measurableSet.inter
        (hS_comp.measurableSet.preimage (continuous_const.sub continuous_id).measurable)
    rw [autoconvolution_def, autoconvolution_def, hinter, measureReal_def, measureReal_def,
      show e '' (S ∩ {w : ℝ | e.symm x - w ∈ S}) =
        e.toEquiv '' (S ∩ {w : ℝ | e.symm x - w ∈ S}) from rfl,
      e.toEquiv.image_eq_preimage_symm,
      show (⇑e.toEquiv.symm : E → ℝ) = ⇑e.symm from rfl,
      e.symm.measurePreserving.measure_preimage hm_S.nullMeasurableSet]
  refine ⟨2, by norm_num, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hL_pos] with t ht
  have hpre :
      {x ∈ K + K | autoconvolution K x < t} = e '' {y ∈ S + S | autoconvolution S y < t} := by
    ext x; obtain ⟨y, rfl⟩ := e.surjective x
    simp only [mem_ofPred_eq, e.injective.mem_set_image, hω_K, e.symm_apply_apply]
    refine and_congr_left fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨x₁, hx₁, x₂, hx₂, hxy⟩; change x₁ + x₂ = e y at hxy
      exact ⟨e.symm x₁, by simpa [S] using hx₁, e.symm x₂, by simpa [S] using hx₂,
        by change e.symm x₁ + e.symm x₂ = y; rw [← map_add, hxy, e.symm_apply_apply]⟩
    · rintro ⟨y₁, hy₁, y₂, hy₂, hy⟩; change y₁ + y₂ = y at hy
      exact ⟨e y₁, hy₁, e y₂, hy₂, by change e y₁ + e y₂ = e y; rw [← map_add, hy]⟩
  have hsub_eq : {y ∈ S + S | autoconvolution S y < t} =
      Ico (2 * a) (2 * a + t) ∪ Ioc (2 * b - t) (2 * b) := by
    ext y; simp only [mem_ofPred_eq, hS_add, hω_S, mem_union]
    rw [show 2 * a = 2 * m - L by dsimp [m, L]; ring,
      show 2 * b = 2 * m + L by dsimp [m, L]; ring]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hlt⟩
      have hmax : L - |y - 2 * m| < t := (le_max_left _ _).trans_lt hlt
      rcases lt_or_ge y (2 * m) with hy | hy
      · rw [abs_of_neg (sub_neg.mpr hy), neg_sub] at hmax; exact Or.inl ⟨hlo, by linarith⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr hy)] at hmax; exact Or.inr ⟨by linarith, hhi⟩
    · rintro (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩)
      · refine ⟨⟨hlo, by linarith [ht.2]⟩, max_lt ?_ ht.1⟩
        rw [abs_of_neg (by linarith [ht.2] : y - 2 * m < 0)]; linarith
      · refine ⟨⟨by linarith [ht.2], hhi⟩, max_lt ?_ ht.1⟩
        rw [abs_of_nonneg (by linarith [ht.2] : 0 ≤ y - 2 * m)]; linarith
  have hdisj : Disjoint (Ico (2 * a) (2 * a + t)) (Ioc (2 * b - t) (2 * b)) :=
    Set.disjoint_left.mpr fun y h1 h2 ↦ by dsimp [L] at ht; linarith [h1.2, h2.1, ht.2]
  have hm_sub : MeasurableSet {y ∈ S + S | autoconvolution S y < t} := by
    rw [hsub_eq]; exact measurableSet_Ico.union measurableSet_Ioc
  have hvol_t : volume.real {x ∈ K + K | autoconvolution K x < t} = 2 * t := by
    rw [hpre, measureReal_def,
      show e '' {y ∈ S + S | autoconvolution S y < t} =
        e.toEquiv '' {y ∈ S + S | autoconvolution S y < t} from rfl,
      e.toEquiv.image_eq_preimage_symm,
      show (⇑e.toEquiv.symm : E → ℝ) = ⇑e.symm from rfl,
      e.symm.measurePreserving.measure_preimage hm_sub.nullMeasurableSet,
      ← measureReal_def, hsub_eq, measureReal_union hdisj measurableSet_Ioc
        measure_Ico_lt_top.ne measure_Ioc_lt_top.ne, Real.volume_real_Ico, Real.volume_real_Ioc,
      max_eq_left (by linarith [ht.1]), max_eq_left (by linarith [ht.1])]
    ring
  rw [hvol_t, hdim, Nat.cast_one, show (2 : ℝ) / (1 + 1) = 1 by norm_num, Real.rpow_one]
  field_simp [ht.1.ne']

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma proj_coe_add_smul {u₀ : E} (x : (ℝ ∙ u₀)ᗮ) (s : ℝ) :
    (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto ((x : E) + s • u₀) = x := by
  rw [map_add, map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
      (Submodule.le_orthogonal_orthogonal _ (Submodule.subset_span (mem_singleton u₀))),
    smul_zero, add_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma decomp_orthogonal_span_singleton {u₀ : E} (hu₀ : ‖u₀‖ = 1) (z : E) :
    z = (((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto z : (ℝ ∙ u₀)ᗮ) : E) + ⟪u₀, z⟫ • u₀ := by
  have hmem : z - ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto z : E) ∈ (ℝ ∙ u₀)ᗮᗮ := by
    simpa only [Submodule.coe_orthogonalProjectionOnto_apply] using
      Submodule.sub_starProjection_mem_orthogonal z
  rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hc_eq : c = ⟪u₀, z⟫ := by
    have hi := congrArg (fun w ↦ ⟪u₀, w⟫) hc
    have h0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto z).2
    rwa [inner_smul_right, real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one,
      inner_sub_right, h0, sub_zero] at hi
  rw [← hc_eq, hc]; abel

private lemma volume_real_two_smul_sub_eq_scaled (hdim : 2 ≤ Module.finrank ℝ E)
    {K : Set E} (hK_closed : IsClosed K) {R₀ : ℝ} (hK_bdd : K ⊆ closedBall (0 : E) R₀)
    {u₀ : E} (hu₀ : ‖u₀‖ = 1) (g_u : (ℝ ∙ u₀)ᗮ) (q : E) {σ : ℝ} (hσ : 0 < σ) :
    let E_σ : Set ((ℝ ∙ u₀)ᗮ × ℝ) :=
      {p | q + (((√σ • p.1 : (ℝ ∙ u₀)ᗮ) : E) + (σ * p.2 - ⟪g_u, √σ • p.1⟫) • u₀) ∈ K ∧
           q - (((√σ • p.1 : (ℝ ∙ u₀)ᗮ) : E) + (σ * p.2 - ⟪g_u, √σ • p.1⟫) • u₀) ∈ K}
    MeasurableSet E_σ ∧ volume E_σ ≠ ⊤ ∧
      autoconvolution K ((2 : ℝ) • q) =
        σ ^ (((Module.finrank ℝ E : ℝ) + 1) / 2) * volume.real E_σ := by
  intro E_σ; set n : ℕ := Module.finrank ℝ E
  have hn_dim : Module.finrank ℝ (ℝ ∙ u₀)ᗮ = n - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u₀)
    rw [finrank_span_singleton (fun h ↦ by simp [h] at hu₀)] at hadd; omega
  let S : Set E := {z : E | q + z ∈ K ∧ q - z ∈ K}
  have hS_meas : MeasurableSet S :=
    (hK_closed.preimage (continuous_const.add continuous_id)).measurableSet.inter
      (hK_closed.preimage (continuous_const.sub continuous_id)).measurableSet
  have hE_meas : MeasurableSet E_σ := hS_meas.preimage
    (by fun_prop : Continuous fun p : (ℝ ∙ u₀)ᗮ × ℝ ↦
      ((√σ • p.1 : (ℝ ∙ u₀)ᗮ) : E) + (σ * p.2 - ⟪g_u, √σ • p.1⟫) • u₀).measurable
  have hω_eq : autoconvolution K ((2 : ℝ) • q) = volume.real S := by
    have hset : K ∩ {y : E | (2 : ℝ) • q - y ∈ K} = q +ᵥ S := by
      ext y; simp only [mem_inter_iff, mem_ofPred_eq, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, S]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rwa [add_neg_cancel_left],
        by rwa [show q - (-q + y) = (2 : ℝ) • q - y by rw [two_smul]; module]⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by simpa [add_neg_cancel_left] using h1,
          by rwa [show (2 : ℝ) • q - y = q - (-q + y) by rw [two_smul]; module]⟩⟩
    rw [autoconvolution_def, hset, measureReal_def, measureReal_def,
      show q +ᵥ S = (fun y ↦ -q + y) ⁻¹' S by
        ext y; simp [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add],
      measure_preimage_add]
  have hS_fin : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top ((isBounded_closedBall.subset hK_bdd).vadd (-q)).measure_lt_top.ne
      (measure_mono fun z hz ↦ ⟨q + z, hz.1, by simp [vadd_eq_add]⟩)
  have hσ_sqrt : 0 < √σ := Real.sqrt_pos.mpr hσ
  have hinner (w : (ℝ ∙ u₀)ᗮ) :
      volume {t : ℝ | (w : E) + t • u₀ ∈ S} =
        ENNReal.ofReal σ * ∫⁻ τ : ℝ, E_σ.indicator (1 : (ℝ ∙ u₀)ᗮ × ℝ → ℝ≥0∞) ((√σ)⁻¹ • w, τ) := by
    have hset_w : {t : ℝ | (w : E) + t • u₀ ∈ S} =
        (fun t : ℝ ↦ t + ⟪g_u, w⟫) ⁻¹' {t : ℝ | (w : E) + (t - ⟪g_u, w⟫) • u₀ ∈ S} := by
      ext t; simp [add_sub_cancel_right]
    rw [hset_w, measure_preimage_add_right, ← lintegral_indicator_one]
    swap
    · exact hS_meas.preimage (continuous_const.add ((continuous_id.sub continuous_const).smul
        continuous_const)).measurable
    have hscal := Measure.lintegral_comp_smul (volume : Measure ℝ)
      (fun t : ℝ ↦ {t : ℝ | (w : E) + (t - ⟪g_u, w⟫) • u₀ ∈ S}.indicator (1 : ℝ → ℝ≥0∞) t) hσ.ne'
    simp only [Module.finrank_self, pow_one, smul_eq_mul, abs_of_pos (inv_pos.mpr hσ)] at hscal
    have hmul := congrArg (ENNReal.ofReal σ * ·) hscal
    rw [← mul_assoc, ← ENNReal.ofReal_mul hσ.le, mul_inv_cancel₀ hσ.ne', ENNReal.ofReal_one,
      one_mul] at hmul
    rw [← hmul]; congr 1; refine lintegral_congr fun τ ↦ ?_
    have hw_eq : √σ • ((√σ)⁻¹ • w) = w := smul_inv_smul₀ hσ_sqrt.ne' w
    by_cases hmem : ((√σ)⁻¹ • w, τ) ∈ E_σ
    · have hmem' : σ * τ ∈ {t : ℝ | (w : E) + (t - ⟪g_u, w⟫) • u₀ ∈ S} := by
        change q + (((√σ • ((√σ)⁻¹ • w) : (ℝ ∙ u₀)ᗮ) : E) +
            (σ * τ - ⟪g_u, √σ • ((√σ)⁻¹ • w)⟫) • u₀) ∈ K ∧
          q - (((√σ • ((√σ)⁻¹ • w) : (ℝ ∙ u₀)ᗮ) : E) +
            (σ * τ - ⟪g_u, √σ • ((√σ)⁻¹ • w)⟫) • u₀) ∈ K at hmem
        rwa [hw_eq] at hmem
      rw [Set.indicator_of_mem hmem, Pi.one_apply, Set.indicator_of_mem hmem', Pi.one_apply]
    · have hmem' : σ * τ ∉ {t : ℝ | (w : E) + (t - ⟪g_u, w⟫) • u₀ ∈ S} := by
        intro hcontra; apply hmem
        change q + (((√σ • ((√σ)⁻¹ • w) : (ℝ ∙ u₀)ᗮ) : E) +
            (σ * τ - ⟪g_u, √σ • ((√σ)⁻¹ • w)⟫) • u₀) ∈ K ∧
          q - (((√σ • ((√σ)⁻¹ • w) : (ℝ ∙ u₀)ᗮ) : E) +
            (σ * τ - ⟪g_u, √σ • ((√σ)⁻¹ • w)⟫) • u₀) ∈ K
        rwa [hw_eq]
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
  have houter := Measure.lintegral_comp_smul (volume : Measure (ℝ ∙ u₀)ᗮ)
    (fun w : (ℝ ∙ u₀)ᗮ ↦
      ∫⁻ τ : ℝ, E_σ.indicator (1 : (ℝ ∙ u₀)ᗮ × ℝ → ℝ≥0∞) ((√σ)⁻¹ • w, τ)) hσ_sqrt.ne'
  simp only [hn_dim, abs_of_pos (inv_pos.mpr (pow_pos hσ_sqrt _))] at houter
  have hmul_out := congrArg (ENNReal.ofReal (√σ ^ (n - 1)) * ·) houter
  rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hσ_sqrt.le _),
    mul_inv_cancel₀ (pow_pos hσ_sqrt _).ne', ENNReal.ofReal_one, one_mul] at hmul_out
  have hvol_E : volume S = ENNReal.ofReal (σ ^ (((n : ℝ) + 1) / 2)) * volume E_σ := by
    rw [TauCeti.volume_eq_lintegral_volume_lineSection u₀ hu₀ hS_meas.nullMeasurableSet]
    simp_rw [hinner]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne, ← hmul_out, mul_left_comm,
      ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hσ_sqrt.le _)]
    have hpow_eq : √σ ^ (n - 1) * σ = σ ^ (((n : ℝ) + 1) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ (n - 1), ← Real.rpow_mul hσ.le,
        Nat.cast_sub (Nat.one_le_of_lt hdim), Nat.cast_one]
      conv_lhs => rhs; rw [← Real.rpow_one σ]
      rw [← Real.rpow_add hσ]; congr 1; ring
    simp_rw [inv_smul_smul₀ hσ_sqrt.ne']
    rw [hpow_eq, Measure.volume_eq_prod, ← lintegral_indicator_one hE_meas,
      lintegral_prod (E_σ.indicator (1 : (ℝ ∙ u₀)ᗮ × ℝ → ℝ≥0∞))
        (measurable_const.indicator hE_meas).aemeasurable]
  have hE_fin : volume E_σ ≠ ⊤ := fun htop ↦ hS_fin <| by
    rw [hvol_E, htop, ENNReal.mul_top]
    exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hσ _)).ne'
  refine ⟨hE_meas, hE_fin, ?_⟩
  rw [hω_eq, measureReal_def, hvol_E, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hσ.le _), measureReal_def]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma GoodDir.c_u_pos {K : Set E} (hK_conv : Convex ℝ K) (hK_closed : IsClosed K)
    {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) (hball : ball (0 : E) r₀ ⊆ K) (hK_bdd : K ⊆ closedBall (0 : E) R₀)
    {u : sphere (0 : E) 1} (G : GoodDir K r₀ u) : 0 < G.c_u := by
  dsimp [GoodDir.c_u, GoodDir.u_H]; rw [← G.hg]
  exact good_dir_c_pos hK_conv hK_closed hr₀ hball hK_bdd G.hu₀ G.hF_conv G.hF_eq G.hF_x G.hd

private lemma GoodDir.measurableSet_E_σ {K : Set E} (hK_closed : IsClosed K) {r₀ : ℝ}
    {u : sphere (0 : E) 1} (G : GoodDir K r₀ u) (σ : ℝ) : MeasurableSet (G.E_σ σ) :=
  ((hK_closed.preimage (continuous_const.add (by fun_prop : Continuous fun p : (ℝ ∙ G.u₀)ᗮ × ℝ ↦
    ((√σ • p.1 : (ℝ ∙ G.u₀)ᗮ) : E) + (σ * p.2 - ⟪G.g_u, √σ • p.1⟫) • G.u₀))).inter
   (hK_closed.preimage (continuous_const.sub (by fun_prop : Continuous fun p : (ℝ ∙ G.u₀)ᗮ × ℝ ↦
    ((√σ • p.1 : (ℝ ∙ G.u₀)ᗮ) : E) + (σ * p.2 - ⟪G.g_u, √σ • p.1⟫) • G.u₀)))).measurableSet

omit [MeasurableSpace E] [BorelSpace E] in
private lemma GoodDir.mem_eventually_iff {K : Set E} (hK_conv : Convex ℝ K) (hK_closed : IsClosed K)
    {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) (hball : ball (0 : E) r₀ ⊆ K) (hK_bdd : K ⊆ closedBall (0 : E) R₀)
    {u : sphere (0 : E) 1} (G : GoodDir K r₀ u) (v : (ℝ ∙ G.u₀)ᗮ) (τ : ℝ) :
    (|τ| < G.c_u - ⟪G.A_u v, v⟫ / 2 → ∀ᶠ σ in 𝓝[>] 0, (v, τ) ∈ G.E_σ σ) ∧
      (G.c_u - ⟪G.A_u v, v⟫ / 2 < |τ| → ∀ᶠ σ in 𝓝[>] 0, (v, τ) ∉ G.E_σ σ) :=
  mem_chartSection_eventually_iff hK_conv hK_closed hr₀ hball hK_bdd G.hu₀ G.hF_eq
    G.hx_u G.hp_dec G.hlo v τ

private lemma tendsto_scaled_vol_of_ker_eq_bot {K : Set E} (hK_conv : Convex ℝ K)
    (hK_closed : IsClosed K) {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) (hball : ball (0 : E) r₀ ⊆ K)
    (hK_bdd : K ⊆ closedBall (0 : E) R₀) {u : sphere (0 : E) 1} (G : GoodDir K r₀ u)
    (hker : LinearMap.ker (G.A_u : (ℝ ∙ G.u₀)ᗮ →ₗ[ℝ] (ℝ ∙ G.u₀)ᗮ) = ⊥) :
    ∃ L > 0, Tendsto (fun σ : ℝ ↦ volume.real (G.E_σ σ)) (𝓝[>] 0) (𝓝 L) := by
  set ρ := radialRadius K u; set x_u := G.x_u; set u_H := G.u_H; set c_u := G.c_u
  have hc_pos : 0 < c_u := G.c_u_pos hK_conv hK_closed hr₀ hball hK_bdd
  obtain ⟨c_A, hc_A_pos, hc_A_le⟩ :=
    ((ContinuousLinearMap.isPositive_toLinearMap_iff G.A_u).2
      G.hA_pos).exists_pos_mul_norm_sq_le_re_inner hker
  have hc_A (v : (ℝ ∙ G.u₀)ᗮ) : c_A * ‖v‖ ^ 2 ≤ ⟪G.A_u v, v⟫ := by simpa using hc_A_le v
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ :=
    Metric.eventually_nhds_iff_ball.mp (G.hlo.bound (by positivity : 0 < c_A / 4))
  let δ := min δ₂ (r₀ / 4); have hδ_pos : 0 < δ := lt_min hδ₂_pos (by positivity)
  have hquad_lb (h : (ℝ ∙ G.u₀)ᗮ) (hh : ‖h‖ < δ) :
      (c_A / 4) * ‖h‖ ^ 2 ≤ G.F (x_u + h) - G.F x_u - ⟪G.g_u, h⟫ := by
    have hx_eq : x_u = (ℝ ∙ G.u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E)) := rfl
    have hb := hδ₂_sub (x_u + h) (by
      rw [mem_ball, dist_eq_norm, ← hx_eq, add_sub_cancel_left]
      exact hh.trans_le (min_le_left _ _))
    rw [← hx_eq, add_sub_cancel_left] at hb
    simp only [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ‖h‖), abs_le] at hb
    linarith [hb.1, hc_A h]
  have hx_u_norm : ‖x_u‖ < r₀ / 4 := mem_ball_zero_iff.mp G.hx_u
  have h_sum_ineq {σ : ℝ} (hσ : 0 < σ) {z : E} (hz1 : (ρ - σ) • (u : E) + z ∈ K)
      (hz2 : (ρ - σ) • (u : E) - z ∈ K) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
      {w' : (ℝ ∙ G.u₀)ᗮ} (hw'_eq : (ℝ ∙ G.u₀)ᗮ.orthogonalProjectionOnto z = w')
      (hθ_ball : x_u + θ • (w' - σ • u_H) ∈ ball (0 : (ℝ ∙ G.u₀)ᗮ) (r₀ / 2) ∧
        x_u + θ • (-w' - σ • u_H) ∈ ball (0 : (ℝ ∙ G.u₀)ᗮ) (r₀ / 2)) :
      (G.F (x_u + θ • (w' - σ • u_H)) - G.F x_u - ⟪G.g_u, θ • (w' - σ • u_H)⟫) +
        (G.F (x_u + θ • (-w' - σ • u_H)) - G.F x_u - ⟪G.g_u, θ • (-w' - σ • u_H)⟫) ≤
        2 * θ * σ * c_u := by
    have hu_dec := decomp_orthogonal_span_singleton G.hu₀ u
    have hz_dec := decomp_orthogonal_span_singleton G.hu₀ z; rw [hw'_eq] at hz_dec
    have hmem_F (s : ℝ) (hsz : (ρ - σ) • (u : E) + s • z ∈ K)
        (hb : x_u + θ • (s • w' - σ • u_H) ∈ ball (0 : (ℝ ∙ G.u₀)ᗮ) (r₀ / 2)) :
        G.F (x_u + θ • (s • w' - σ • u_H)) ≤
          G.F x_u + θ * σ * ⟪G.u₀, (u : E)⟫ - s * θ * ⟪G.u₀, z⟫ := by
      have hcomb := hK_conv (radialRadius_smul_mem hK_closed hr₀ hball hK_bdd u.2) hsz
        (sub_nonneg.mpr hθ1) hθ0.le (sub_add_cancel 1 θ)
      have heq : (1 - θ) • (ρ • (u : E)) + θ • ((ρ - σ) • (u : E) + s • z) =
          ((x_u + θ • (s • w' - σ • u_H) : (ℝ ∙ G.u₀)ᗮ) : E) -
            (G.F x_u + θ * σ * ⟪G.u₀, (u : E)⟫ - s * θ * ⟪G.u₀, z⟫) • G.u₀ := by
        have hstep : (1 - θ) • (ρ • (u : E)) + θ • ((ρ - σ) • (u : E) + s • z) =
            (ρ • (u : E) - (θ * σ) • (u : E)) + (θ * s) • z := by
          rw [smul_add, smul_smul, smul_smul]; module
        rw [hstep, G.hp_dec]; conv_lhs => left; rhs; rw [hu_dec]
        conv_lhs => right; rw [hz_dec]
        dsimp only [x_u, u_H, GoodDir.x_u, GoodDir.u_H]
        simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, smul_add,
          smul_sub, smul_smul]; module
      rw [heq] at hcomb; rw [G.hF_eq hb]; exact chartFn_le_of_mem hK_bdd G.hu₀ hcomb
    have hF1 := hmem_F 1 (by simpa using hz1) (by simpa using hθ_ball.1)
    have hF2 := hmem_F (-1) (by simpa [sub_eq_add_neg] using hz2) (by simpa using hθ_ball.2)
    simp only [one_smul, neg_one_smul, one_mul, neg_mul] at hF1 hF2
    have hlin : ⟪G.g_u, θ • (w' - σ • u_H)⟫ + ⟪G.g_u, θ • (-w' - σ • u_H)⟫ =
        -(2 * θ * σ * ⟪G.g_u, u_H⟫) := by
      rw [← inner_add_right,
        show θ • (w' - σ • u_H) + θ • (-w' - σ • u_H) = (-(2 * θ * σ)) • u_H by
          rw [smul_sub, smul_sub]; module, inner_smul_right]; ring
    have h1 : G.F (x_u + θ • (w' - σ • u_H)) - G.F x_u ≤
        θ * σ * ⟪G.u₀, (u : E)⟫ - θ * ⟪G.u₀, z⟫ := by linarith [hF1]
    have h2 : G.F (x_u + θ • (-w' - σ • u_H)) - G.F x_u ≤
        θ * σ * ⟪G.u₀, (u : E)⟫ + θ * ⟪G.u₀, z⟫ := by linarith [hF2]
    have h1' : -⟪G.g_u, θ • (w' - σ • u_H)⟫ + -⟪G.g_u, θ • (-w' - σ • u_H)⟫ =
        2 * θ * σ * ⟪G.g_u, u_H⟫ := by linarith [hlin]
    have hc : c_u = ⟪G.u₀, (u : E)⟫ + ⟪G.g_u, u_H⟫ := rfl
    rw [hc]; calc
      (G.F (x_u + θ • (w' - σ • u_H)) - G.F x_u - ⟪G.g_u, θ • (w' - σ • u_H)⟫) +
          (G.F (x_u + θ • (-w' - σ • u_H)) - G.F x_u - ⟪G.g_u, θ • (-w' - σ • u_H)⟫)
          = (G.F (x_u + θ • (w' - σ • u_H)) - G.F x_u) +
              (G.F (x_u + θ • (-w' - σ • u_H)) - G.F x_u) +
              (-⟪G.g_u, θ • (w' - σ • u_H)⟫ + -⟪G.g_u, θ • (-w' - σ • u_H)⟫) := by ring
      _ ≤ (θ * σ * ⟪G.u₀, (u : E)⟫ - θ * ⟪G.u₀, z⟫) +
            (θ * σ * ⟪G.u₀, (u : E)⟫ + θ * ⟪G.u₀, z⟫) + 2 * θ * σ * ⟪G.g_u, u_H⟫ := by
            linarith [h1, h2, h1']
      _ = 2 * θ * σ * (⟪G.u₀, (u : E)⟫ + ⟪G.g_u, u_H⟫) := by ring
  let R_v : ℝ := √(4 * c_u / c_A)
  let box : Set ((ℝ ∙ G.u₀)ᗮ × ℝ) := closedBall (0 : (ℝ ∙ G.u₀)ᗮ) R_v ×ˢ Icc (-c_u) c_u
  let σ₀ : ℝ := min (δ / 4) ((c_A * δ ^ 2) / (128 * c_u))
  have hu_H_le : ‖u_H‖ ≤ 1 := by
    rw [← Submodule.norm_coe]; dsimp [u_H, GoodDir.u_H]
    exact ((ℝ ∙ G.u₀)ᗮ.norm_starProjection_apply_le _).trans_eq (norm_eq_of_mem_sphere u)
  have h_in_box : ∀ᶠ σ in 𝓝[>] (0 : ℝ), G.E_σ σ ⊆ box := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < σ₀)] with σ ⟨hσ, hσ_lt⟩
    rintro ⟨v, τ⟩ ⟨hmem1, hmem2⟩
    let w : (ℝ ∙ G.u₀)ᗮ := √σ • v; let z : E := (w : E) + (σ * τ - ⟪G.g_u, w⟫) • G.u₀
    have hz_proj : (ℝ ∙ G.u₀)ᗮ.orthogonalProjectionOnto z = w := proj_coe_add_smul w _
    have hσ_le1 : σ * ‖u_H‖ ≤ δ / 4 := calc
      σ * ‖u_H‖ ≤ σ * 1 := mul_le_mul_of_nonneg_left hu_H_le hσ.le
      _ ≤ σ₀ := by linarith
      _ ≤ δ / 4 := min_le_left _ _
    have h_arm {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hθw : θ * ‖w‖ ≤ δ / 2)
        (w' : (ℝ ∙ G.u₀)ᗮ) (hw' : ‖w'‖ = ‖w‖) :
        ‖θ • (w' - σ • u_H)‖ < δ ∧ x_u + θ • (w' - σ • u_H) ∈ ball (0 : (ℝ ∙ G.u₀)ᗮ) (r₀ / 2) := by
      have hn : ‖θ • (w' - σ • u_H)‖ < δ := calc
        ‖θ • (w' - σ • u_H)‖ ≤ θ * (‖w'‖ + ‖σ • u_H‖) := by
          rw [norm_smul, Real.norm_of_nonneg hθ0.le]
          exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hθ0.le
        _ = θ * ‖w‖ + θ * (σ * ‖u_H‖) := by
          rw [hw', norm_smul σ u_H, Real.norm_of_nonneg hσ.le]; ring
        _ ≤ δ / 2 + 1 * (δ / 4) :=
          add_le_add hθw (mul_le_mul hθ1 hσ_le1 (by positivity) zero_le_one)
        _ < δ := by linarith
      refine ⟨hn, mem_ball_zero_iff.mpr ?_⟩
      calc ‖x_u + θ • (w' - σ • u_H)‖ ≤ ‖x_u‖ + ‖θ • (w' - σ • u_H)‖ := norm_add_le _ _
        _ < r₀ / 4 + δ := add_lt_add hx_u_norm hn
        _ ≤ r₀ / 2 := by linarith [min_le_right δ₂ (r₀ / 4)]
    have hw_small : ‖w‖ ≤ δ / 2 := by
      by_contra hgt; push Not at hgt
      let θ : ℝ := (δ / 2) / ‖w‖
      have hθ0 : 0 < θ := div_pos (by positivity) (by linarith)
      have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr hgt
      have hθw : θ * ‖w‖ = δ / 2 := div_mul_cancel₀ _ (by linarith)
      have a1 := h_arm hθ0 hθ1.le hθw.le w rfl
      have a2 := h_arm hθ0 hθ1.le hθw.le (-w) (norm_neg w)
      have hsum := h_sum_ineq hσ hmem1 hmem2 hθ0 hθ1.le hz_proj ⟨a1.2, a2.2⟩
      have h_ge (w' : (ℝ ∙ G.u₀)ᗮ) (hw' : ‖w'‖ = ‖w‖) : δ / 4 ≤ ‖θ • (w' - σ • u_H)‖ := by
        have htri := norm_sub_le (θ • w' - θ • (σ • u_H)) (-(θ • (σ • u_H)))
        rw [sub_neg_eq_add, sub_add_cancel, norm_neg, ← smul_sub] at htri
        have h1 : ‖θ • w'‖ = δ / 2 := by rw [norm_smul, Real.norm_of_nonneg hθ0.le, hw']; exact hθw
        have h2 : ‖θ • (σ • u_H)‖ ≤ δ / 4 := by
          rw [norm_smul, Real.norm_of_nonneg hθ0.le, norm_smul, Real.norm_of_nonneg hσ.le]
          calc θ * (σ * ‖u_H‖) ≤ 1 * (δ / 4) := mul_le_mul hθ1.le hσ_le1 (by positivity) zero_le_one
            _ = δ / 4 := one_mul _
        linarith
      have hq1 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (h_ge w rfl) 2)
        (by positivity : 0 ≤ c_A / 4)).trans (hquad_lb _ a1.1)
      have hq2 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (h_ge (-w) (norm_neg w)) 2) (by positivity : 0 ≤ c_A / 4)).trans (hquad_lb _ a2.1)
      have hσ_ub : σ < (c_A * δ ^ 2) / (128 * c_u) := hσ_lt.trans_le (min_le_right _ _)
      have h128 : 2 * θ * σ * c_u < c_A * δ ^ 2 / 32 := calc
        2 * θ * σ * c_u ≤ 2 * 1 * σ * c_u := by gcongr
        _ = 2 * σ * c_u := by ring
        _ < 2 * (c_A * δ ^ 2 / (128 * c_u)) * c_u := by gcongr
        _ = c_A * δ ^ 2 / 64 := by field_simp [hc_pos.ne']; ring
        _ < c_A * δ ^ 2 / 32 := by linarith [show 0 < c_A * δ ^ 2 by positivity]
      linarith [hq1, hq2, hsum, show c_A / 4 * (δ / 4) ^ 2 + c_A / 4 * (δ / 4) ^ 2 =
        c_A * δ ^ 2 / 32 by ring]
    have a1 := h_arm zero_lt_one le_rfl (by simpa using hw_small) w rfl
    have a2 := h_arm zero_lt_one le_rfl (by simpa using hw_small) (-w) (norm_neg w)
    have hsum := h_sum_ineq hσ hmem1 hmem2 zero_lt_one le_rfl hz_proj ⟨a1.2, a2.2⟩
    simp only [one_smul] at hsum a1 a2
    have hsq_sum : 2 * ‖w‖ ^ 2 ≤ ‖w - σ • u_H‖ ^ 2 + ‖-w - σ • u_H‖ ^ 2 := by
      rw [@norm_sub_sq_real, @norm_sub_sq_real, norm_neg, inner_neg_left]
      linarith [sq_nonneg ‖σ • u_H‖]
    have hw_sq : ‖w‖ ^ 2 = σ * ‖v‖ ^ 2 := by
      dsimp [w]
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg σ), mul_pow, Real.sq_sqrt hσ.le]
    have hv_le : ‖v‖ ≤ R_v := Real.le_sqrt_of_sq_le <| by
      have h_ineq : (c_A / 2) * (σ * ‖v‖ ^ 2) ≤ 2 * σ * c_u := calc
        (c_A / 2) * (σ * ‖v‖ ^ 2) = (c_A / 4) * (2 * ‖w‖ ^ 2) := by rw [hw_sq]; ring
          _ ≤ (c_A / 4) * (‖w - σ • u_H‖ ^ 2 + ‖-w - σ • u_H‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hsq_sum (by positivity)
          _ ≤ 2 * 1 * σ * c_u :=
              (mul_add (c_A / 4) _ _ ▸ add_le_add (hquad_lb _ a1.1) (hquad_lb _ a2.1)).trans hsum
          _ = 2 * σ * c_u := by ring
      rw [le_div_iff₀ hc_A_pos]; exact le_of_mul_le_mul_left (by nlinarith) hσ
    have hτ_le : |τ| ≤ c_u := by
      have hu_dec := decomp_orthogonal_span_singleton G.hu₀ u
      have h_F_s (s : ℝ) (hmem_s : (ρ - σ) • (u : E) + s • z ∈ K)
          (hb_s : x_u + (s • w - σ • u_H) ∈ ball (0 : (ℝ ∙ G.u₀)ᗮ) (r₀ / 2)) :
          G.F (x_u + (s • w - σ • u_H)) ≤
            G.F x_u + σ * ⟪G.u₀, (u : E)⟫ - s * (σ * τ - ⟪G.g_u, w⟫) := by
        have hdec : (ρ - σ) • (u : E) + s • z =
            ((x_u + (s • w - σ • u_H) : (ℝ ∙ G.u₀)ᗮ) : E) -
              (G.F x_u + σ * ⟪G.u₀, (u : E)⟫ - s * (σ * τ - ⟪G.g_u, w⟫)) • G.u₀ := by
          rw [sub_smul, G.hp_dec]; conv_lhs => left; rhs; rw [hu_dec]
          dsimp only [z, x_u, u_H, GoodDir.x_u, GoodDir.u_H]
          simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, smul_add, smul_smul]
          module
        rw [hdec] at hmem_s; rw [G.hF_eq hb_s]; exact chartFn_le_of_mem hK_bdd G.hu₀ hmem_s
      have hF1 := h_F_s 1 (by dsimp [z] at hmem1; rw [one_smul]; exact hmem1) (by simpa using a1.2)
      have hF2 := h_F_s (-1)
        (by dsimp [z] at hmem2 ⊢; rw [neg_one_smul, ← sub_eq_add_neg]; exact hmem2)
        (by simpa using a2.2)
      have ht1 := G.hF_conv.inner_gradient_sub_le G.hd (x_u + (w - σ • u_H))
      have ht2 := G.hF_conv.inner_gradient_sub_le G.hd (x_u + (-w - σ • u_H))
      have hx_eq : (ℝ ∙ G.u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E)) = x_u := rfl
      rw [G.hg, hx_eq, add_sub_cancel_left] at ht1 ht2
      rw [inner_sub_right] at ht1
      rw [inner_sub_right, inner_neg_right] at ht2
      simp only [one_smul, neg_one_smul, one_mul, neg_one_mul] at hF1 hF2
      simp only [inner_smul_right] at ht1 ht2 hF1 hF2
      have hc : c_u = ⟪G.u₀, (u : E)⟫ + ⟪G.g_u, u_H⟫ := rfl
      rw [hc]
      exact abs_le.mpr ⟨le_of_mul_le_mul_left (by nlinarith) hσ,
        le_of_mul_le_mul_left (by nlinarith) hσ⟩
    exact ⟨mem_closedBall_zero_iff.mpr hv_le, abs_le.mp hτ_le⟩
  let E_lim : Set ((ℝ ∙ G.u₀)ᗮ × ℝ) := {p | |p.2| < c_u - ⟪G.A_u p.1, p.1⟫ / 2}
  have hE_lim_open : IsOpen E_lim :=
    isOpen_lt (by fun_prop : Continuous fun p : (ℝ ∙ G.u₀)ᗮ × ℝ ↦ |p.2|)
      (by fun_prop : Continuous fun p : (ℝ ∙ G.u₀)ᗮ × ℝ ↦ c_u - ⟪G.A_u p.1, p.1⟫ / 2)
  have hE_lim_sub : E_lim ⊆ box := fun ⟨v, τ⟩ hmem ↦ by
    change |τ| < c_u - ⟪G.A_u v, v⟫ / 2 at hmem
    have hnn : 0 ≤ |τ| := abs_nonneg τ
    have hQ_le : ⟪G.A_u v, v⟫ / 2 < c_u := by linarith
    have hv_le : ‖v‖ ≤ R_v := Real.le_sqrt_of_sq_le <| by
      rw [le_div_iff₀ hc_A_pos]; linarith [hc_A v]
    have hQ_nn : 0 ≤ ⟪G.A_u v, v⟫ := G.hA_pos.inner_nonneg_left v
    exact ⟨mem_closedBall_zero_iff.mpr hv_le, abs_le.mp (le_trans hmem.le (by linarith))⟩
  have hbox_meas : MeasurableSet box := measurableSet_closedBall.prod measurableSet_Icc
  have hbox_fin : volume box ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne (by simp)
  have hL_pos : 0 < volume.real E_lim :=
    ENNReal.toReal_pos (hE_lim_open.measure_pos volume ⟨(0, 0), by simpa [E_lim] using hc_pos⟩).ne'
      (ne_top_of_le_ne_top hbox_fin (measure_mono hE_lim_sub))
  have h_bd_null : volume {p : (ℝ ∙ G.u₀)ᗮ × ℝ | |p.2| = c_u - ⟪G.A_u p.1, p.1⟫ / 2} = 0 := by
    have hm : MeasurableSet {p : (ℝ ∙ G.u₀)ᗮ × ℝ | |p.2| = c_u - ⟪G.A_u p.1, p.1⟫ / 2} :=
      (isClosed_eq (by fun_prop : Continuous fun p : (ℝ ∙ G.u₀)ᗮ × ℝ ↦ |p.2|)
        (by fun_prop :
          Continuous fun p : (ℝ ∙ G.u₀)ᗮ × ℝ ↦ c_u - ⟪G.A_u p.1, p.1⟫ / 2)).measurableSet
    rw [Measure.volume_eq_prod, Measure.prod_apply hm,
      lintegral_eq_zero_iff' (measurable_measure_prodMk_left hm).aemeasurable]
    refine ae_of_all _ fun v ↦ ?_
    change volume (Prod.mk v ⁻¹' {p : (ℝ ∙ G.u₀)ᗮ × ℝ | |p.2| = c_u - ⟪G.A_u p.1, p.1⟫ / 2}) = 0
    exact measure_mono_null (t := {c_u - ⟪G.A_u v, v⟫ / 2, -(c_u - ⟪G.A_u v, v⟫ / 2)})
      (fun τ hτ ↦ by
        rw [mem_preimage, mem_ofPred_eq] at hτ
        change |τ| = c_u - ⟪G.A_u v, v⟫ / 2 at hτ
        rcases abs_eq (by linarith [abs_nonneg τ] : 0 ≤ c_u - ⟪G.A_u v, v⟫ / 2) |>.mp hτ with
          hpos | hneg
        · exact Or.inl hpos
        · exact Or.inr hneg)
      (((Set.finite_singleton _).insert _).measure_zero volume)
  have h_ae_lim : ∀ᵐ p : (ℝ ∙ G.u₀)ᗮ × ℝ ∂volume,
      Tendsto (fun σ : ℝ ↦ (G.E_σ σ).indicator (fun _ ↦ (1 : ℝ)) p) (𝓝[>] 0)
        (𝓝 (E_lim.indicator (fun _ ↦ (1 : ℝ)) p)) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h_bd_null] with ⟨v, τ⟩ hnbd
    have hmem_iff := G.mem_eventually_iff hK_conv hK_closed hr₀ hball hK_bdd v τ
    rcases lt_trichotomy |τ| (c_u - ⟪G.A_u v, v⟫ / 2) with hlt | heq | hgt
    · simp only [Set.indicator_of_mem (show (v, τ) ∈ E_lim from hlt)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hmem_iff.1 hlt] with σ hσ; rw [Set.indicator_of_mem hσ]
    · exact absurd heq hnbd
    · simp only [Set.indicator_of_notMem (show (v, τ) ∉ E_lim from hgt.not_gt)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hmem_iff.2 hgt] with σ hσ; rw [Set.indicator_of_notMem hσ]
  have h_dct := tendsto_integral_filter_of_dominated_convergence
    (box.indicator (fun _ ↦ (1 : ℝ)))
    (Eventually.of_forall fun σ ↦
      (measurable_const.indicator (G.measurableSet_E_σ hK_closed σ)).aestronglyMeasurable)
    (by filter_upwards [h_in_box] with σ hsub
        refine ae_of_all _ fun p ↦ ?_
        by_cases hp : p ∈ G.E_σ σ
        · simp [hp, hsub hp]
        · simp only [hp, not_false_eq_true, indicator_of_notMem, norm_zero]
          exact indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    ((integrable_indicator_iff hbox_meas).mpr (integrableOn_const hbox_fin)) h_ae_lim
  refine ⟨volume.real E_lim, hL_pos, h_dct.congr' ?_ |>.trans ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with σ _
    rw [integral_indicator_const _ (G.measurableSet_E_σ hK_closed σ),
      smul_eq_mul, mul_one, measureReal_def]
  · rw [integral_indicator_const _ hE_lim_open.measurableSet,
      smul_eq_mul, mul_one, measureReal_def]

private lemma tendsto_scaled_vol_of_ker_ne_bot (hdim : 2 ≤ Module.finrank ℝ E)
    {K : Set E} (hK_conv : Convex ℝ K) (hK_closed : IsClosed K) {r₀ R₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ball (0 : E) r₀ ⊆ K) (hK_bdd : K ⊆ closedBall (0 : E) R₀)
    {u : sphere (0 : E) 1} (G : GoodDir K r₀ u)
    (hker : LinearMap.ker (G.A_u : (ℝ ∙ G.u₀)ᗮ →ₗ[ℝ] (ℝ ∙ G.u₀)ᗮ) ≠ ⊥) :
    Tendsto (fun σ : ℝ ↦ volume.real (G.E_σ σ)) (𝓝[>] 0) atTop := by
  set c_u := G.c_u
  have hc_pos : 0 < c_u := G.c_u_pos hK_conv hK_closed hr₀ hball hK_bdd
  obtain ⟨v₀, hv₀_ker, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hv₀_norm : ‖v₀‖ ≠ 0 := norm_ne_zero_iff.mpr hv₀_ne
  let e₀ : (ℝ ∙ G.u₀)ᗮ := ‖v₀‖⁻¹ • v₀
  have he₀ : ‖e₀‖ = 1 := by
    dsimp [e₀]
    rw [norm_smul, norm_inv, norm_norm, Submodule.norm_coe, inv_mul_cancel₀ hv₀_norm]
  have hAe₀ : G.A_u e₀ = 0 := by
    change (G.A_u : (ℝ ∙ G.u₀)ᗮ →ₗ[ℝ] (ℝ ∙ G.u₀)ᗮ) (‖v₀‖⁻¹ • v₀) = 0
    rw [map_smul, LinearMap.mem_ker.mp hv₀_ker, smul_zero]
  have hsym : ∀ x y : (ℝ ∙ G.u₀)ᗮ, ⟪G.A_u x, y⟫ = ⟪x, G.A_u y⟫ :=
    ((ContinuousLinearMap.isPositive_toLinearMap_iff G.A_u).2 G.hA_pos).isSymmetric
  have hA_orth (v : (ℝ ∙ G.u₀)ᗮ) : ⟪G.A_u v, v⟫ =
      ⟪G.A_u ((ℝ ∙ e₀)ᗮ.orthogonalProjectionOnto v : (ℝ ∙ G.u₀)ᗮ),
        ((ℝ ∙ e₀)ᗮ.orthogonalProjectionOnto v : (ℝ ∙ G.u₀)ᗮ)⟫ := by
    conv_lhs => rw [decomp_orthogonal_span_singleton he₀ v]
    rw [map_add, map_smul, hAe₀, smul_zero, add_zero, inner_add_right, inner_smul_right,
      hsym _ e₀, hAe₀, inner_zero_right, mul_zero, add_zero]
  let δ_w : ℝ := √(c_u / (‖G.A_u‖ + 1)); have hδ_w_pos : 0 < δ_w := by positivity
  let B_w : Set (ℝ ∙ e₀)ᗮ := ball (0 : (ℝ ∙ e₀)ᗮ) δ_w
  have hBw_pos : 0 < volume.real B_w :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 hδ_w_pos).ne' measure_ball_ne_top
  rw [Filter.tendsto_atTop]; intro M
  let L_s : ℝ := (|M| + 1) / (2 * volume.real B_w * c_u) + 1
  have hLs_pos : 0 < L_s := by positivity
  let e_me : ((ℝ ∙ e₀)ᗮ × ℝ) ≃ᵐ (ℝ ∙ G.u₀)ᗮ :=
    (TauCeti.orthogonalLineEquiv e₀ he₀).toHomeomorph.toMeasurableEquiv
  let C_cyl : Set (ℝ ∙ G.u₀)ᗮ := TauCeti.orthogonalLineEquiv e₀ he₀ '' (B_w ×ˢ Ioo (-L_s) L_s)
  have hC_cyl_eq : C_cyl = e_me.symm ⁻¹' (B_w ×ˢ Ioo (-L_s) L_s) :=
    e_me.toEquiv.image_eq_preimage_symm _
  have hC_cyl_meas : MeasurableSet C_cyl := by
    rw [hC_cyl_eq]; exact (measurableSet_ball.prod measurableSet_Ioo).preimage e_me.symm.measurable
  let C_M : Set ((ℝ ∙ G.u₀)ᗮ × ℝ) := C_cyl ×ˢ Ioo (-(c_u / 2)) (c_u / 2)
  have hCM_meas : MeasurableSet C_M := hC_cyl_meas.prod measurableSet_Ioo
  have hC_cyl_vol : volume C_cyl = volume (B_w ×ˢ Ioo (-L_s) L_s) := by
    rw [hC_cyl_eq]
    exact (MeasurePreserving.symm e_me
      (TauCeti.measurePreserving_orthogonalLineEquiv e₀ he₀)).measure_preimage
      (measurableSet_ball.prod measurableSet_Ioo).nullMeasurableSet
  have hCM_fin : volume C_M ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, hC_cyl_vol,
      Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top measure_ball_ne_top (by simp)) (by simp)
  have hCM_vol : M + 1 ≤ volume.real C_M := by
    have hvol_cyl : volume.real C_cyl = volume.real B_w * (2 * L_s) := by
      rw [measureReal_def, hC_cyl_vol, Measure.volume_eq_prod, Measure.prod_prod,
        ENNReal.toReal_mul, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
        ← measureReal_def]; ring
    have hvol_CM : volume.real C_M = volume.real C_cyl * c_u := by
      rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
        Real.volume_Ioo, show c_u / 2 - -(c_u / 2) = c_u by ring, ENNReal.toReal_ofReal hc_pos.le,
        ← measureReal_def]
    rw [hvol_CM, hvol_cyl, show volume.real B_w * (2 * L_s) * c_u =
      |M| + 1 + 2 * volume.real B_w * c_u by dsimp [L_s]; field_simp [hBw_pos.ne', hc_pos.ne']]
    linarith [le_abs_self M, show 0 ≤ 2 * volume.real B_w * c_u by positivity]
  have h_ae_lim : ∀ᵐ p : (ℝ ∙ G.u₀)ᗮ × ℝ ∂volume,
      Tendsto (fun σ : ℝ ↦ (G.E_σ σ ∩ C_M).indicator (fun _ ↦ (1 : ℝ)) p) (𝓝[>] 0)
        (𝓝 (C_M.indicator (fun _ ↦ (1 : ℝ)) p)) := by
    refine ae_of_all _ fun ⟨v, τ⟩ ↦ ?_
    by_cases hp : (v, τ) ∈ C_M
    · simp only [Set.indicator_of_mem hp]
      obtain ⟨⟨w', s⟩, ⟨hw', _⟩, hv_eq⟩ := hp.1
      have hproj_v : (ℝ ∙ e₀)ᗮ.orthogonalProjectionOnto v = w' := by
        dsimp only at hv_eq; rw [hv_eq.symm, TauCeti.orthogonalLineEquiv_apply]
        exact proj_coe_add_smul w' s
      have hw'_sq : ‖w'‖ ^ 2 < c_u / (‖G.A_u‖ + 1) := by
        have := pow_lt_pow_left₀ (mem_ball_zero_iff.mp hw') (norm_nonneg w') two_ne_zero
        rwa [Real.sq_sqrt (by positivity)] at this
      have hQ_lt : ⟪G.A_u v, v⟫ / 2 < c_u / 2 := by
        rw [hA_orth v, hproj_v]
        have h1 : ⟪G.A_u (w' : (ℝ ∙ G.u₀)ᗮ), (w' : (ℝ ∙ G.u₀)ᗮ)⟫ ≤ ‖G.A_u‖ * ‖w'‖ ^ 2 := calc
          ⟪G.A_u (w' : (ℝ ∙ G.u₀)ᗮ), (w' : (ℝ ∙ G.u₀)ᗮ)⟫
              ≤ ‖G.A_u (w' : (ℝ ∙ G.u₀)ᗮ)‖ * ‖(w' : (ℝ ∙ G.u₀)ᗮ)‖ := real_inner_le_norm _ _
          _ ≤ (‖G.A_u‖ * ‖(w' : (ℝ ∙ G.u₀)ᗮ)‖) * ‖(w' : (ℝ ∙ G.u₀)ᗮ)‖ :=
              mul_le_mul_of_nonneg_right (G.A_u.le_opNorm _) (norm_nonneg _)
          _ = ‖G.A_u‖ * ‖w'‖ ^ 2 := by rw [Submodule.norm_coe]; ring
        have h2 : ‖G.A_u‖ * ‖w'‖ ^ 2 < c_u := calc
          ‖G.A_u‖ * ‖w'‖ ^ 2 ≤ (‖G.A_u‖ + 1) * ‖w'‖ ^ 2 := by nlinarith [sq_nonneg ‖w'‖]
          _ < (‖G.A_u‖ + 1) * (c_u / (‖G.A_u‖ + 1)) := mul_lt_mul_of_pos_left hw'_sq (by positivity)
          _ = c_u := mul_div_cancel₀ _ (by positivity)
        linarith
      have hτ_lt : |τ| < c_u - ⟪G.A_u v, v⟫ / 2 := by
        have := abs_lt.mpr (Set.mem_Ioo.mp hp.2); linarith
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(G.mem_eventually_iff hK_conv hK_closed hr₀ hball hK_bdd v τ).1 hτ_lt] with
        σ hσ
      rw [Set.indicator_of_mem (show (v, τ) ∈ G.E_σ σ ∩ C_M from ⟨hσ, hp⟩)]
    · simp only [Set.indicator_of_notMem hp]
      exact tendsto_const_nhds.congr fun σ ↦ by simp [hp]
  have h_dct := tendsto_integral_filter_of_dominated_convergence
    (C_M.indicator (fun _ ↦ (1 : ℝ)))
    (Eventually.of_forall fun σ ↦
      (measurable_const.indicator
        ((G.measurableSet_E_σ hK_closed σ).inter hCM_meas)).aestronglyMeasurable)
    (Eventually.of_forall fun σ ↦ ae_of_all _ fun p ↦ by
      by_cases h1 : p ∈ G.E_σ σ <;> by_cases h2 : p ∈ C_M <;> simp [h1, h2])
    ((integrable_indicator_iff hCM_meas).mpr (integrableOn_const hCM_fin)) h_ae_lim
  have h_int_CM : ∫ p, C_M.indicator (fun _ ↦ (1 : ℝ)) p = volume.real C_M := by
    rw [integral_indicator_const _ hCM_meas, smul_eq_mul, mul_one, measureReal_def]
  filter_upwards [self_mem_nhdsWithin,
    h_dct.eventually
      (lt_mem_nhds (by linarith : M < ∫ p, C_M.indicator (fun _ ↦ (1 : ℝ)) p))]
    with σ (hσ : 0 < σ) hgt
  rw [integral_indicator_const _ ((G.measurableSet_E_σ hK_closed σ).inter hCM_meas),
    smul_eq_mul, mul_one, measureReal_def] at hgt
  exact hgt.le.trans (measureReal_mono inter_subset_left
    (volume_real_two_smul_sub_eq_scaled hdim hK_closed hK_bdd G.hu₀ G.g_u
      ((radialRadius K u - σ) • (u : E)) hσ).2.1)

private lemma tendsto_sublevel_integrand_at_good_dir (hdim : 2 ≤ Module.finrank ℝ E)
    {K : Set E} (hK_conv : Convex ℝ K) (hK_closed : IsClosed K) {r₀ R₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ball (0 : E) r₀ ⊆ K) (hK_bdd : K ⊆ closedBall (0 : E) R₀)
    {u : sphere (0 : E) 1} (G : GoodDir K r₀ u) :
    ∃ L_u ≥ 0, Tendsto (fun t : ℝ ↦
      t ^ (-(2 / ((Module.finrank ℝ E : ℝ) + 1))) *
        ((radialRadius K u ^ Module.finrank ℝ E - sublevelRadius K t u ^ Module.finrank ℝ E) /
          (Module.finrank ℝ E : ℝ))) (𝓝[>] 0) (𝓝 L_u) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.lt_of_lt_of_le (by norm_num) hdim)
  set n : ℕ := Module.finrank ℝ E; set ρ : ℝ := radialRadius K u
  have hω0 : 0 < autoconvolution K 0 :=
    autoconvolution_zero_pos hK_conv (isBounded_closedBall.subset hK_bdd) hr₀ hball
  have hR₀ : 0 < R₀ := hr₀.trans_le
    ((radialRadius_bounds hr₀ hball hK_bdd u.2).1.trans
      (radialRadius_bounds hr₀ hball hK_bdd u.2).2)
  let σ : ℝ → ℝ := fun t ↦ ρ - sublevelRadius K t u
  let c_cone : ℝ := volume.real (ball (0 : E) 1) * (r₀ / R₀) ^ n
  have hc_cone_pos : 0 < c_cone :=
    mul_pos (ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_ne_top)
      (by positivity)
  have hσ_gt : Tendsto σ (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
    · have h_ub : Tendsto (fun t : ℝ ↦ (t / c_cone) ^ (1 / (n : ℝ))) (𝓝[>] 0) (𝓝 0) := by
        have hc0 : ContinuousAt (fun t : ℝ ↦ (t / c_cone) ^ (1 / (n : ℝ))) 0 :=
          ((continuous_id.div_const c_cone).rpow_const
            (fun _ ↦ Or.inr (div_nonneg zero_le_one (Nat.cast_nonneg n)))).continuousAt
        simpa [zero_div, Real.zero_rpow (inv_ne_zero (by positivity : (n : ℝ) ≠ 0))] using
          hc0.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_ub ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT hω0] with t ht
        exact (sub_pos.mpr
          (sublevelRadius_props hK_conv hK_closed hr₀ hball hK_bdd ht.1 ht.2 u.2).2.1).le
      · filter_upwards [Ioo_mem_nhdsGT hω0] with t ht
        have hp := sublevelRadius_props hK_conv hK_closed hr₀ hball hK_bdd ht.1 ht.2 u.2
        have hcone := autoconvolution_two_smul_ge_cone hK_conv hr₀ hball hK_bdd hK_closed u.2
          (sub_pos.mpr hp.2.1) (sub_lt_self ρ hp.1)
        rw [show ρ - σ t = sublevelRadius K t u by dsimp [σ]; ring, hp.2.2.1] at hcone
        calc σ t = (σ t ^ n) ^ (1 / (n : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_pos.mpr hp.2.1).le,
                mul_one_div_cancel (by positivity : (n : ℝ) ≠ 0), Real.rpow_one]
          _ ≤ (t / c_cone) ^ (1 / (n : ℝ)) :=
              Real.rpow_le_rpow (pow_nonneg (sub_pos.mpr hp.2.1).le _)
                ((le_div_iff₀' hc_cone_pos).mpr hcone) (by positivity)
    · filter_upwards [Ioo_mem_nhdsGT hω0] with t ht
      exact sub_pos.mpr (sublevelRadius_props hK_conv hK_closed hr₀ hball hK_bdd ht.1 ht.2 u.2).2.1
  have hr_lim : Tendsto (fun t : ℝ ↦ sublevelRadius K t u) (𝓝[>] 0) (𝓝 ρ) := by
    simpa [σ] using (tendsto_const_nhds (x := ρ)).sub (hσ_gt.mono_right nhdsWithin_le_nhds)
  have hpoly_lim : Tendsto (fun t : ℝ ↦ (ρ ^ n - sublevelRadius K t u ^ n) / ((n : ℝ) * σ t))
      (𝓝[>] 0) (𝓝 (ρ ^ (n - 1))) := by
    have h0 : (∑ k ∈ Finset.range n, ρ ^ k * ρ ^ (n - 1 - k)) / (n : ℝ) = ρ ^ (n - 1) := by
      have hterm : ∀ k ∈ Finset.range n, ρ ^ k * ρ ^ (n - 1 - k) = ρ ^ (n - 1) := fun k hk ↦ by
        rw [← pow_add, show k + (n - 1 - k) = n - 1 by have := Finset.mem_range.mp hk; omega]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_div_cancel_left₀ _ (by positivity : (n : ℝ) ≠ 0)]
    refine (h0 ▸ (tendsto_finsetSum _ fun k _ ↦
      tendsto_const_nhds.mul (hr_lim.pow _)).div_const _).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hω0] with t ht
    have hσ_ne := (sub_pos.mpr
      (sublevelRadius_props hK_conv hK_closed hr₀ hball hK_bdd ht.1 ht.2 u.2).2.1).ne'
    have hg := geom_sum₂_mul ρ (sublevelRadius K t u) n
    change (∑ k ∈ Finset.range n, ρ ^ k * sublevelRadius K t u ^ (n - 1 - k)) * σ t =
      ρ ^ n - sublevelRadius K t u ^ n at hg
    rw [← hg, mul_div_mul_right _ (n : ℝ) hσ_ne]
  have hσ_ratio : (fun t ↦ t ^ (-(2 / ((n : ℝ) + 1))) * σ t) =ᶠ[𝓝[>] 0]
      fun t ↦ (volume.real (G.E_σ (σ t))) ^ (-(2 / ((n : ℝ) + 1))) := by
    filter_upwards [Ioo_mem_nhdsGT hω0] with t ht
    have hp := sublevelRadius_props hK_conv hK_closed hr₀ hball hK_bdd ht.1 ht.2 u.2
    have hσ_pos : 0 < σ t := sub_pos.mpr hp.2.1
    have hsc := (volume_real_two_smul_sub_eq_scaled hdim hK_closed hK_bdd G.hu₀ G.g_u
      ((ρ - σ t) • (u : E)) hσ_pos).2.2
    rw [show (2 : ℝ) • ((ρ - σ t) • (u : E)) = (2 * sublevelRadius K t u) • (u : E) by
      rw [smul_smul]; congr 1; dsimp [σ]; ring, hp.2.2.1] at hsc
    change t = σ t ^ (((n : ℝ) + 1) / 2) * volume.real (G.E_σ (σ t)) at hsc
    have hV_pos : 0 < volume.real (G.E_σ (σ t)) := by
      by_contra hle; push Not at hle
      rw [le_antisymm hle measureReal_nonneg, mul_zero] at hsc; linarith [ht.1]
    have htp : t ^ (-(2 / ((n : ℝ) + 1))) =
        (σ t)⁻¹ * (volume.real (G.E_σ (σ t))) ^ (-(2 / ((n : ℝ) + 1))) := by
      conv_lhs => rw [hsc]
      rw [Real.mul_rpow (Real.rpow_nonneg hσ_pos.le _) hV_pos.le, ← Real.rpow_mul hσ_pos.le,
        show (((n : ℝ) + 1) / 2) * (-(2 / ((n : ℝ) + 1))) = -1 by field_simp, Real.rpow_neg_one]
    rw [htp]; field_simp [hσ_pos.ne']
  have h_final_eq :
      (fun t ↦ t ^ (-(2 / ((n : ℝ) + 1))) *
          ((ρ ^ n - sublevelRadius K t u ^ n) / (n : ℝ))) =ᶠ[𝓝[>] 0]
      fun t ↦ (t ^ (-(2 / ((n : ℝ) + 1))) * σ t) *
        ((ρ ^ n - sublevelRadius K t u ^ n) / ((n : ℝ) * σ t)) := by
    filter_upwards [Ioo_mem_nhdsGT hω0] with t ht
    have hσ_ne := (sub_pos.mpr
      (sublevelRadius_props hK_conv hK_closed hr₀ hball hK_bdd ht.1 ht.2 u.2).2.1).ne'
    calc t ^ (-(2 / ((n : ℝ) + 1))) * ((ρ ^ n - sublevelRadius K t u ^ n) / (n : ℝ))
        = t ^ (-(2 / ((n : ℝ) + 1))) *
            ((σ t * (ρ ^ n - sublevelRadius K t u ^ n)) / (σ t * (n : ℝ))) := by
          rw [mul_div_mul_left _ _ hσ_ne]
      _ = (t ^ (-(2 / ((n : ℝ) + 1))) * σ t) *
            ((ρ ^ n - sublevelRadius K t u ^ n) / ((n : ℝ) * σ t)) := by ring
  have hρ_nn : 0 ≤ ρ := radialRadius_nonneg _ _
  by_cases hker : LinearMap.ker (G.A_u : (ℝ ∙ G.u₀)ᗮ →ₗ[ℝ] (ℝ ∙ G.u₀)ᗮ) = ⊥
  · obtain ⟨L, hL_pos, hL_lim⟩ :=
      tendsto_scaled_vol_of_ker_eq_bot hK_conv hK_closed hr₀ hball hK_bdd G hker
    refine ⟨L ^ (-(2 / ((n : ℝ) + 1))) * ρ ^ (n - 1), by positivity, ?_⟩
    have hV_lim : Tendsto (fun t ↦ (volume.real (G.E_σ (σ t))) ^ (-(2 / ((n : ℝ) + 1))))
        (𝓝[>] 0) (𝓝 (L ^ (-(2 / ((n : ℝ) + 1))))) :=
      ((continuousAt_id.rpow_const (Or.inl hL_pos.ne')).tendsto).comp (hL_lim.comp hσ_gt)
    exact ((hV_lim.congr' hσ_ratio.symm).mul hpoly_lim).congr' h_final_eq.symm
  · have hV_top := (tendsto_scaled_vol_of_ker_ne_bot hdim hK_conv hK_closed hr₀ hball hK_bdd
      G hker).comp hσ_gt
    have hV_lim : Tendsto (fun t ↦ (volume.real (G.E_σ (σ t))) ^ (-(2 / ((n : ℝ) + 1))))
        (𝓝[>] 0) (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by positivity : 0 < 2 / ((n : ℝ) + 1))).comp hV_top
    refine ⟨0, le_rfl, ?_⟩
    simpa using ((hV_lim.congr' hσ_ratio.symm).mul hpoly_lim).congr' h_final_eq.symm

/-- **Schmuckenschläger's distribution-function limit theorem**: for every bounded convex set
`Ω ⊆ E` in a finite-dimensional real inner product space `E`, the limit
`lim_{t → 0⁺} volume.real {x ∈ Ω + Ω | autoconvolution Ω x < t} / t ^ (2 / (dim E + 1))`
exists and is nonnegative. -/
theorem exists_tendsto_volume_sublevel_autoconvolution {Ω : Set E} (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) :
    ∃ C : ℝ, 0 ≤ C ∧
      Tendsto (fun t : ℝ ↦
        volume.real {x ∈ Ω + Ω | autoconvolution Ω x < t} /
          t ^ (2 / ((Module.finrank ℝ E : ℝ) + 1))) (𝓝[>] 0) (𝓝 C) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · exact exists_tendsto_of_subsingleton Ω
  rcases (interior Ω).eq_empty_or_nonempty with hemp | ⟨c, hc⟩
  · exact exists_tendsto_of_interior_eq_empty hΩ_conv hemp
  obtain ⟨hK_conv, hK_closed, ⟨r₀, R₀, hr₀, hball, hK_bdd⟩, hvol_eq⟩ :=
    volume_real_sublevel_eq_reduced hΩ_conv hΩ_bdd hc
  set K : Set E := (-c) +ᵥ closure Ω
  suffices h : ∃ C : ℝ, 0 ≤ C ∧ Tendsto (fun t : ℝ ↦
      volume.real {x ∈ K + K | autoconvolution K x < t} /
        t ^ (2 / ((Module.finrank ℝ E : ℝ) + 1))) (𝓝[>] 0) (𝓝 C) by
    obtain ⟨C, hC, hlim⟩ := h; exact ⟨C, hC, hlim.congr fun t ↦ by rw [hvol_eq t]⟩
  have hn_pos : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  rcases Nat.eq_or_lt_of_le hn_pos with h1 | h2
  · exact exists_tendsto_of_finrank_eq_one h1.symm hK_conv hK_closed hr₀ hball hK_bdd
  have hdim : 2 ≤ Module.finrank ℝ E := h2; set n : ℕ := Module.finrank ℝ E
  have hω0 : 0 < autoconvolution K 0 :=
    autoconvolution_zero_pos hK_conv (isBounded_closedBall.subset hK_bdd) hr₀ hball
  obtain ⟨C_dom, _, hdom⟩ :=
    sublevel_radial_integrand_le_innerBallRadius hdim hK_conv hK_closed hr₀ hball hK_bdd
  obtain ⟨hae_pos, hint_rpow⟩ :=
    integrable_innerBallRadius_rpow hdim hK_conv hK_closed hr₀ hball hK_bdd
  let g (t : ℝ) (u : sphere (0 : E) 1) : ℝ :=
    t ^ (-(2 / ((n : ℝ) + 1))) * ((radialRadius K u ^ n - sublevelRadius K t u ^ n) / (n : ℝ))
  have hae_lim : ∀ᵐ u : sphere (0 : E) 1 ∂volume.toSphere,
      ∃ L_u ≥ 0, Tendsto (fun t ↦ g t u) (𝓝[>] 0) (𝓝 L_u) := by
    filter_upwards [ae_chart_expansion_on_sphere hdim hK_conv hK_closed hr₀ hball hK_bdd] with
      u ⟨u₀, hu₀, F, g_u, A_u, _, _, hx_u, hF_x, hp_dec, hF_conv, hF_eq, hd, hg, hA_pos, hlo⟩
    exact tendsto_sublevel_integrand_at_good_dir hdim hK_conv hK_closed hr₀ hball hK_bdd
      ⟨u₀, hu₀, F, g_u, A_u, hx_u, hF_x, hp_dec, hF_conv, hF_eq, hd, hg, hA_pos, hlo⟩
  classical
  let g_lim (u : sphere (0 : E) 1) : ℝ :=
    if h : ∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun t ↦ g t u) (𝓝[>] 0) (𝓝 L) then h.choose else 0
  have hg_lim_nonneg (u : sphere (0 : E) 1) : 0 ≤ g_lim u := by
    dsimp [g_lim]; split_ifs with h; exacts [h.choose_spec.1, le_rfl]
  have hg_lim_ae : ∀ᵐ u : sphere (0 : E) 1 ∂volume.toSphere,
      Tendsto (fun t ↦ g t u) (𝓝[>] 0) (𝓝 (g_lim u)) := by
    filter_upwards [hae_lim] with u hu
    dsimp [g_lim]; split_ifs with h; exacts [h.choose_spec.2, absurd hu h]
  have hcont_ρ : Continuous (fun u : sphere (0 : E) 1 ↦ radialRadius K u) :=
    continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_radialRadius hK_conv hK_closed hr₀ hball hK_bdd)
  have h_meas_g : ∀ᶠ t in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (g t) volume.toSphere := by
    filter_upwards [Ioo_mem_nhdsGT hω0] with t ht
    exact (measurable_const.mul (((hcont_ρ.measurable.pow_const n).sub
      ((measurable_sublevelRadius hK_conv hK_closed hr₀ hball hK_bdd ht.1 ht.2).pow_const n))
        |>.div_const (n : ℝ))).aestronglyMeasurable
  let bound (u : sphere (0 : E) 1) : ℝ :=
    C_dom * (innerBallRadius K (radialRadius K u • (u : E))) ^ (-(((n : ℝ) - 1) / ((n : ℝ) + 1)))
  have h_dom_ae : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ u : sphere (0 : E) 1 ∂volume.toSphere,
      ‖g t u‖ ≤ bound u := by
    filter_upwards [Ioo_mem_nhdsGT hω0] with t ht
    filter_upwards [hae_pos] with u hu
    have hp := sublevelRadius_props hK_conv hK_closed hr₀ hball hK_bdd ht.1 ht.2 u.2
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _)
      (div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hp.1.le hp.2.1.le n)) (Nat.cast_nonneg n)))]
    exact hdom ht.1 ht.2 u hu
  have h_dct := tendsto_integral_filter_of_dominated_convergence bound h_meas_g h_dom_ae
    (hint_rpow.const_mul C_dom) hg_lim_ae
  refine ⟨(2 : ℝ) ^ n * ∫ u : sphere (0 : E) 1, g_lim u ∂volume.toSphere,
    mul_nonneg (by positivity) (integral_nonneg hg_lim_nonneg),
    (tendsto_const_nhds.mul h_dct).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hω0] with t ht
  rw [show {x ∈ K + K | autoconvolution K x < t} =
      {x : E | x ∈ K + K ∧ autoconvolution K x < t} from rfl,
    volume_real_sublevel_autoconvolution_eq_integral_toSphere hK_conv hK_closed hr₀ hball hK_bdd
      ht.1 ht.2,
    div_eq_mul_inv, ← Real.rpow_neg ht.1.le, show Module.finrank ℝ E = n from rfl,
    mul_assoc, mul_comm _ (t ^ (-(2 / ((n : ℝ) + 1)))), ← mul_assoc,
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only [g]; ring

/-- **Global sublevel bound**: for any bounded convex set `Ω ⊆ E`, there exists `K > 0` such
that `volume.real {x ∈ Ω + Ω | autoconvolution Ω x < t} ≤ K * t ^ (2 / (dim E + 1))` for all
`t > 0`. -/
theorem exists_volume_sublevel_autoconvolution_le {Ω : Set E} (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 < t →
      volume.real {x ∈ Ω + Ω | autoconvolution Ω x < t} ≤
        K * t ^ (2 / ((Module.finrank ℝ E : ℝ) + 1)) := by
  obtain ⟨C, hC, hlim⟩ := exists_tendsto_volume_sublevel_autoconvolution hΩ_conv hΩ_bdd
  let p : ℝ := 2 / ((Module.finrank ℝ E : ℝ) + 1); have hp_pos : 0 < p := by positivity
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.mem_nhdsWithin_iff.mp
    (hlim.eventually (gt_mem_nhds (by linarith : C < C + 1)))
  let K : ℝ := max (C + 1) (volume.real (Ω + Ω) / δ ^ p + 1)
  refine ⟨K, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun t ht ↦ ?_⟩
  rcases lt_or_ge t δ with hlt | hge
  · have h1 : volume.real {x ∈ Ω + Ω | autoconvolution Ω x < t} / t ^ p < C + 1 :=
      hδ_lt ⟨by simpa [Real.dist_eq, abs_of_pos ht] using hlt, ht⟩
    rw [← div_le_iff₀ (Real.rpow_pos_of_pos ht p)]
    exact h1.le.trans (le_max_left _ _)
  · calc volume.real {x ∈ Ω + Ω | autoconvolution Ω x < t}
        ≤ volume.real (Ω + Ω) :=
          measureReal_mono (fun _ hx ↦ hx.1) (hΩ_bdd.add hΩ_bdd).measure_lt_top.ne
      _ = (volume.real (Ω + Ω) / δ ^ p) * δ ^ p := by
          field_simp [(Real.rpow_pos_of_pos hδ p).ne']
      _ ≤ K * t ^ p := mul_le_mul ((by linarith : volume.real (Ω + Ω) / δ ^ p ≤
            volume.real (Ω + Ω) / δ ^ p + 1).trans (le_max_right _ _))
          (Real.rpow_le_rpow hδ.le hge hp_pos.le) (Real.rpow_nonneg hδ.le _)
          (by linarith [le_max_left (C + 1) (volume.real (Ω + Ω) / δ ^ p + 1)])

end Schmuckenschlager

end Convex
