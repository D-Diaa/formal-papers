module

public import PaperLib.LinearAlgebra.Projectivization.Proximal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Tits' Proximality Criterion, Perturbation Stability, and Benoist's Product Estimate

Tits' `(2r, 2ε)`-proximality criterion, one-sided and two-sided near-identity perturbation
stability, Benoist's proximal product theorem (with explicit cross-projection term `ν₁` and error
constant `C(r, ε)`), strong `(r, ε)`-Schottky sets, and concrete `EuclideanSpace ℝ (Fin 2)`
witnesses.

## Main declarations

- **Tits' criterion & perturbation stability**: `isREpsProximal_of_tits_criterion`,
  `IsREpsProximal.mul_of_norm_sub_one_le`, `IsREpsProximal.mul_left_right_of_norm_sub_one_le`.
- **Cross-projections & Benoist product**: `proximalAlphaAbs`,
  `proximalAlphaAbs_eq_div_abs_inner`, `proximalNuOne`, `proximalNuOne_def`,
  `benoistProximalConst`, `benoistProximalConst_def`, `tendsto_benoistProximalConst_zero`,
  `benoist_proximal_product`.
- **Schottky sets & concrete witnesses**: `IsStrongREpsSchottky`, `isStrongREpsSchottky_def`,
  `isStrongREpsSchottky_iff`, `isProximal_diag_two_half`, `not_isProximal_one_finTwo`.
-/

public section

open scoped LinearAlgebra.Projectivization InnerProductSpace Projectivization.Chordal

namespace Projectivization

section PrivateHelpers

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma norm_inv_smul_self {v : V} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

omit [InnerProductSpace ℝ V] in
private lemma ne_zero_of_norm_eq_one {v : V} (hv : ‖v‖ = 1) : v ≠ 0 :=
  norm_ne_zero_iff.mp (hv.symm ▸ one_ne_zero)

private lemma mk_smul_eq {c : ℝ} (hc : c ≠ 0) {v : V} (hv : v ≠ 0) :
    mk ℝ (c • v) (smul_ne_zero hc hv) = mk ℝ v hv := (mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨c, rfl⟩

private lemma sqrt_two_lt_two : Real.sqrt 2 < 2 :=
  Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma mem_biproximal_of_dist_le {x y : ℙ ℝ V} {W : Submodule ℝ V} {r d ε : ℝ}
    (hW : (W.projectivization : Set (ℙ ℝ V)).Nonempty)
    (hx : r ≤ Metric.infDist x (W.projectivization : Set (ℙ ℝ V)))
    (hxy : dist y x ≤ d) (h : ε + d ≤ r) : y ∈ biproximalDomainSubspace W ε := by
  rw [mem_biproximalDomainSubspace_iff, Metric.le_infDist hW]; intro z hz
  linarith [hx.trans (Metric.infDist_le_dist_of_mem hz), dist_triangle x y z, dist_comm y x]

private lemma sub_inner_smul_mem_orth {u n : V} (hn : ‖n‖ = 1) :
    u - ⟪u, n⟫_ℝ • n ∈ (ℝ ∙ n)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  simp [inner_sub_left, inner_smul_left, hn]

private lemma norm_add_sq_of_orth {a : ℝ} {e w : V} (he : ‖e‖ = 1) (hw : ⟪w, e⟫_ℝ = 0) :
    ‖a • e + w‖ ^ 2 = a ^ 2 + ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_left, conj_trivial, real_inner_comm, hw, mul_zero, mul_zero,
    add_zero, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]

private lemma abs_le_norm_add_of_orth {a : ℝ} {e w : V} (he : ‖e‖ = 1) (hw : ⟪w, e⟫_ℝ = 0) :
    |a| ≤ ‖a • e + w‖ := by
  nlinarith [norm_add_sq_of_orth (a := a) he hw, sq_abs a, norm_nonneg (a • e + w),
    sq_nonneg ‖w‖]

private lemma norm_le_norm_add_of_orth {a : ℝ} {e w : V} (he : ‖e‖ = 1) (hw : ⟪w, e⟫_ℝ = 0) :
    ‖w‖ ≤ ‖a • e + w‖ := by
  nlinarith [norm_add_sq_of_orth (a := a) he hw, norm_nonneg w, norm_nonneg (a • e + w),
    sq_nonneg a]

private lemma ne_bot_of_finrank_add_one {W : Submodule ℝ V}
    (hW : Module.finrank ℝ W + 1 = Module.finrank ℝ V) (hdim : 2 ≤ Module.finrank ℝ V) :
    W ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hW; omega

private lemma inner_ne_zero_of_isCompl {vp n : V} (hv : vp ≠ 0) {W : Submodule ℝ V}
    (hc : IsCompl (ℝ ∙ vp) W) (hW : W = (ℝ ∙ n)ᗮ) : ⟪vp, n⟫_ℝ ≠ 0 := fun h0 ↦ hv <|
  (Submodule.mem_bot ℝ).mp <| hc.inf_eq_bot ▸ ⟨Submodule.mem_span_singleton_self vp,
    hW.symm ▸ (Submodule.mem_orthogonal_singleton_iff_inner_left).mpr h0⟩

private lemma exists_unit_normal_of_codim_one [FiniteDimensional ℝ V] {W : Submodule ℝ V}
    (hW : Module.finrank ℝ W + 1 = Module.finrank ℝ V) :
    ∃ n : V, ‖n‖ = 1 ∧ n ≠ 0 ∧ W = (ℝ ∙ n)ᗮ := by
  have hdim : Module.finrank ℝ Wᗮ = 1 := by have := W.finrank_add_finrank_orthogonal; omega
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun (hbot : Wᗮ = ⊥) ↦ by rw [hbot, finrank_bot] at hdim; omega)
  let n := ‖v‖⁻¹ • v; have hn1 := norm_inv_smul_self hv0; have hn0 := ne_zero_of_norm_eq_one hn1
  exact ⟨n, hn1, hn0, by rw [Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.smul_mem _ _ hv_mem)))
    (by rw [finrank_span_singleton hn0, hdim]), W.orthogonal_orthogonal]⟩

private lemma exists_unique_decomp_of_isCompl {vp : V} (hvp : vp ≠ 0) {W : Submodule ℝ V}
    (hcompl : IsCompl (ℝ ∙ vp) W) (u : V) : ∃! c : ℝ, u - c • vp ∈ W := by
  obtain ⟨_, hy, w, hw, hsum⟩ := Submodule.mem_sup.mp
    (hcompl.sup_eq_top.symm ▸ Submodule.mem_top : u ∈ (ℝ ∙ vp) ⊔ W)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  refine ⟨c, by rw [← hsum]; simpa using hw, fun c' hc' ↦ ?_⟩
  have hsub : (c - c') • vp ∈ (ℝ ∙ vp) ⊓ W :=
    ⟨Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self vp), by
      rw [show (c - c') • vp = (u - c' • vp) - w by rw [← hsum, sub_smul]; abel]
      exact W.sub_mem hc' hw⟩
  rw [hcompl.inf_eq_bot, Submodule.mem_bot, smul_eq_zero] at hsub
  linarith [hsub.resolve_right hvp]

private lemma pow_apply_eigen (g : V ≃L[ℝ] V) {v : V} {α : ℝ} (hv : g v = α • v) (n : ℕ) :
    (g ^ n) v = α ^ n • v := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_smul]; rfl
  | succ n ih =>
    rw [pow_succ', show (g * g ^ n) v = g ((g ^ n) v) from rfl, ih, map_smul, hv, smul_smul,
      pow_succ', mul_comm]

private lemma pow_mem_invariant (g : V ≃L[ℝ] V) {W : Submodule ℝ V}
    (hW : W.map g.toLinearMap ≤ W) {w : V} (hw : w ∈ W) (n : ℕ) : (g ^ n) w ∈ W := by
  induction n with
  | zero => exact hw
  | succ n ih => rw [pow_succ']; exact hW ⟨(g ^ n) w, ih, rfl⟩

private lemma norm_apply_le_opNorm_subtypeL (f : V →L[ℝ] V) {W : Submodule ℝ V} {w : V}
    (hw : w ∈ W) : ‖f w‖ ≤ ‖f.comp W.subtypeL‖ * ‖w‖ := by
  simpa using (f.comp W.subtypeL).le_opNorm ⟨w, hw⟩

end PrivateHelpers

/-! ### Tits' `(2r, 2ε)`-proximality criterion and perturbation stability -/

section TitsCriterion

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma compactSpace_projectivization [FiniteDimensional ℝ V] : CompactSpace (ℙ ℝ V) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have : CompactSpace (Metric.sphere (0 : V) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : V) 1)
  let f : Metric.sphere (0 : V) 1 → ℙ ℝ V :=
    fun u ↦ mk ℝ u.1 (ne_zero_of_norm_eq_one (mem_sphere_zero_iff_norm.mp u.2))
  have hf_cont : Continuous f := (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ by
    have hu := mem_sphere_zero_iff_norm.mp u.2; have hv := mem_sphere_zero_iff_norm.mp v.2
    simpa [f, Subtype.dist_eq, dist_eq_norm, Chordal.dist_eq_chordalDist] using
      chordalDist_mk_le_of_norm_eq_one (K := ℝ)
        (ne_zero_of_norm_eq_one hu) (ne_zero_of_norm_eq_one hv) hu hv).continuous
  have hf_surj : Function.Surjective f := fun x ↦
    ⟨⟨x.unitRep, mem_sphere_zero_iff_norm.mpr x.norm_unitRep⟩, x.mk_unitRep⟩
  exact isCompact_univ_iff.mp (hf_surj.range_eq ▸ isCompact_range hf_cont)

private lemma tits_compression_bound {r ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ r) {x xp : ℙ ℝ V}
    {W : Submodule ℝ V} (hWp_ne : (W.projectivization : Set (ℙ ℝ V)).Nonempty)
    (hdist : 6 * r ≤ Metric.infDist x (W.projectivization : Set (ℙ ℝ V)))
    (g : V ≃L[ℝ] V) (hxp_cb : xp ∈ Metric.closedBall x ε) (hxp_fix : projAction g xp = xp)
    (hlip : LipschitzOnWith (Real.toNNReal ε) (projAction g) (biproximalDomainSubspace W ε))
    {α : ℝ} (hα0 : α ≠ 0) (heig : g xp.unitRep = α • xp.unitRep)
    {w : V} (hw : w ∈ (ℝ ∙ xp.unitRep)ᗮ) :
    ‖α⁻¹ • g w - ⟪α⁻¹ • g w, xp.unitRep⟫_ℝ • xp.unitRep‖ ≤ ε * ‖w‖ := by
  set vp := xp.unitRep; have hv1 : ‖vp‖ = 1 := xp.norm_unitRep; have hv0 := xp.unitRep_ne_zero
  set lam := ⟪α⁻¹ • g w, vp⟫_ℝ; set z := α⁻¹ • g w - lam • vp
  have hz_orth : ⟪z, vp⟫_ℝ = 0 := by simp [z, lam, inner_sub_left, inner_smul_left, hv1]
  have hw_orth := (Submodule.mem_orthogonal_singleton_iff_inner_left).mp hw
  have ht0 : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ge_of_tendsto (by
    have ha : Filter.Tendsto (fun k : ℕ ↦ 1 + ((k : ℝ) + 1)⁻¹ * lam) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (ht0.mul_const lam)
    simpa [hv1] using (by simpa using (ha.smul_const vp).add (ht0.smul_const z) :
      Filter.Tendsto _ Filter.atTop (nhds vp)).norm.const_mul (ε * ‖w‖)) ?_
  filter_upwards [(by simpa using ht0.mul_const |lam| :
        Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * |lam|) Filter.atTop (nhds 0)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    (by simpa using ht0.mul_const ‖w‖ :
        Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * ‖w‖) Filter.atTop (nhds 0)).eventually
      (gt_mem_nhds (by linarith : (0 : ℝ) < 4 * r))] with k hk1 hk2
  set t := ((k : ℝ) + 1)⁻¹; have ht_pos : 0 < t := by positivity
  have ha_pos : 0 < 1 + t * lam := by
    linarith [mul_le_mul_of_nonneg_left (neg_abs_le lam) ht_pos.le]
  have hvw1 : 1 ≤ ‖vp + t • w‖ := by
    simpa using abs_le_norm_add_of_orth (a := 1) hv1 (w := t • w) (by
      rw [inner_smul_left, conj_trivial, hw_orth, mul_zero])
  have hvw0 : vp + t • w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hd_in : dist (mk ℝ (vp + t • w) hvw0) xp ≤ t * ‖w‖ := by
    rw [← xp.mk_unitRep, Chordal.dist_eq_chordalDist]
    exact (chordalDist_mk_le_norm_sub_of_one_le_norm hvw0 hv0 hvw1 (by linarith)).trans_eq
      (by rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos])
  have hlip_app : dist (projAction g (mk ℝ (vp + t • w) hvw0)) xp ≤ ε * t * ‖w‖ := by
    have hle := (lipschitzOnWith_iff_dist_le_mul.mp hlip) _
      (mem_biproximal_of_dist_le hWp_ne hdist (d := t * ‖w‖ + ε)
        ((dist_triangle _ xp x).trans (by linarith [Metric.mem_closedBall.mp hxp_cb]))
        (by linarith))
      xp (mem_biproximal_of_dist_le hWp_ne hdist (Metric.mem_closedBall.mp hxp_cb) (by linarith))
    rw [hxp_fix, Real.coe_toNNReal _ hε.le] at hle; exact hle.trans (by nlinarith)
  set q := (1 + t * lam) • vp + t • z
  have hq_pos : 0 < ‖q‖ := lt_of_lt_of_le (abs_pos.mpr ha_pos.ne') <|
    abs_le_norm_add_of_orth (a := 1 + t * lam) hv1 (w := t • z)
      (by rw [inner_smul_left, conj_trivial, hz_orth, mul_zero])
  have hq0 : q ≠ 0 := norm_pos_iff.mp hq_pos
  have hmk_q : projAction g (mk ℝ (vp + t • w) hvw0) = mk ℝ q hq0 := by
    rw [projAction_mk]; refine (mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨α, ?_⟩
    have hgw' : g w = α • (lam • vp + z) := by
      rw [show lam • vp + z = α⁻¹ • g w by simp [z], smul_smul, mul_inv_cancel₀ hα0, one_smul]
    rw [map_add, map_smul, heig, hgw']; simp only [q]; module
  let q₁ := ‖q‖⁻¹ • q; have hq₁1 := norm_inv_smul_self hq0
  obtain ⟨ζ, hζ1, hdz⟩ := exists_unit_scalar_chordalDist_eq_of_norm_eq_one (K := ℝ)
    (ne_zero_of_norm_eq_one hq₁1) hv0 hq₁1 hv1
  have hlb : t * ‖z‖ / ‖q‖ ≤ dist (mk ℝ q hq0) xp := by
    rw [← mk_smul_eq (inv_ne_zero hq_pos.ne') hq0, ← xp.mk_unitRep, Chordal.dist_eq_chordalDist,
      hdz]
    have hle := norm_le_norm_add_of_orth (a := ζ * ‖q‖⁻¹ * (1 + t * lam) - 1) hv1
      (w := (ζ * ‖q‖⁻¹ * t) • z) (by rw [inner_smul_left, conj_trivial, hz_orth, mul_zero])
    rw [show (ζ * ‖q‖⁻¹ * (1 + t * lam) - 1) • vp + (ζ * ‖q‖⁻¹ * t) • z = ζ • q₁ - vp by
      simp only [q₁, q]; module, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      ← Real.norm_eq_abs, hζ1, one_mul, abs_inv, abs_of_pos hq_pos, abs_of_pos ht_pos] at hle
    exact (by ring : t * ‖z‖ / ‖q‖ = ‖q‖⁻¹ * t * ‖z‖).trans_le hle
  exact le_of_mul_le_mul_left (by
    have := (div_le_iff₀ hq_pos).mp (hlb.trans (hmk_q ▸ hlip_app)); linarith) ht_pos

/-- Tits' `(2r, 2ε)`-proximality criterion. -/
theorem isREpsProximal_of_tits_criterion [Nontrivial V] [FiniteDimensional ℝ V]
    {r ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ r) {x : ℙ ℝ V} {W : Submodule ℝ V}
    (hW : Module.finrank ℝ W + 1 = Module.finrank ℝ V) (hdim : 2 ≤ Module.finrank ℝ V)
    (hdist : 6 * r ≤ Metric.infDist x (W.projectivization : Set (ℙ ℝ V)))
    (g : V ≃L[ℝ] V)
    (hmaps : Set.MapsTo (projAction g) (biproximalDomainSubspace W ε) (Metric.ball x ε))
    (hlip : LipschitzOnWith (Real.toNNReal ε) (projAction g) (biproximalDomainSubspace W ε)) :
    IsREpsProximal (2 * r) (2 * ε) g ∧ attractivePt g ∈ Metric.ball x ε ∧
    repulsiveHyperplane g ⊆ Metric.thickening ε (W.projectivization : Set (ℙ ℝ V)) := by
  have hWne := ne_bot_of_finrank_add_one hW hdim
  have hWp_ne := (Submodule.projectivization_nonempty_iff W).mpr hWne
  have hε_lt1 : ε < 1 := by
    obtain ⟨y, hy⟩ := hWp_ne
    linarith [(hdist.trans (Metric.infDist_le_dist_of_mem hy)).trans (chordalDist_le_sqrt_two _ _),
      sqrt_two_lt_two]
  have hcb_sub : Metric.closedBall x ε ⊆ biproximalDomainSubspace W ε := fun y hy ↦
    mem_biproximal_of_dist_le hWp_ne hdist (Metric.mem_closedBall.mp hy) (by linarith)
  have hmaps_cb : Set.MapsTo (projAction g) (Metric.closedBall x ε) (Metric.closedBall x ε) :=
    (hmaps.mono_left hcb_sub).mono_right Metric.ball_subset_closedBall
  have : CompactSpace (ℙ ℝ V) := compactSpace_projectivization
  have hcontr : ContractingWith (Real.toNNReal ε) (hmaps_cb.restrict (projAction g) _ _) :=
    ⟨by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hε.le]; exact hε_lt1,
     LipschitzWith.of_dist_le_mul fun a b ↦
       (lipschitzOnWith_iff_dist_le_mul.mp (hlip.mono hcb_sub)) a.1 a.2 b.1 b.2⟩
  have hcb_comp : IsComplete (Metric.closedBall x ε) :=
    Metric.isClosed_closedBall.isCompact.isComplete
  obtain ⟨xp, hxp_cb, hxp_fix, -, -⟩ := hcontr.exists_fixedPoint' hcb_comp hmaps_cb
    (Metric.mem_closedBall_self hε.le) (edist_ne_top _ _)
  have hxp_ball : xp ∈ Metric.ball x ε := hxp_fix.eq ▸ hmaps (hcb_sub hxp_cb)
  set vp := xp.unitRep; have hv1 : ‖vp‖ = 1 := xp.norm_unitRep; have hv0 := xp.unitRep_ne_zero
  obtain ⟨α, hα_eq⟩ := (mk_eq_mk_iff' ℝ (g vp) vp (map_zero g.toLinearMap ▸ g.injective.ne hv0)
    hv0).mp (show mk ℝ (g vp) _ = mk ℝ vp hv0 by
      rw [← projAction_mk g hv0, xp.mk_unitRep, hxp_fix.eq])
  have heig : g vp = α • vp := hα_eq.symm
  have hα0 : α ≠ 0 := fun h0 ↦ (map_zero g.toLinearMap ▸ g.injective.ne hv0)
    (heig.trans (by simp [h0]))
  let V0 : Submodule ℝ V := (ℝ ∙ vp)ᗮ
  let P : V →ₗ[ℝ] V0 :=
    { toFun := fun v ↦ ⟨v - ⟪v, vp⟫_ℝ • vp, sub_inner_smul_mem_orth hv1⟩
      map_add' := fun u v ↦ Subtype.ext (by simp [inner_add_left, add_smul]; abel)
      map_smul' := fun c v ↦ Subtype.ext (by simp [inner_smul_left, smul_sub, smul_smul]) }
  let gV0 : V0 →ₗ[ℝ] V := α⁻¹ • (g.toLinearMap.comp V0.subtype)
  let φ : V0 →ₗ[ℝ] ℝ := (innerSL ℝ vp).toLinearMap.comp gV0; let T : V0 →ₗ[ℝ] V0 := P.comp gV0
  have hT_bound : ∀ w : V0, ‖T w‖ ≤ ε * ‖w‖ := fun w ↦ by
    simpa [T, P, gV0, real_inner_comm] using
      tits_compression_bound hε hεr hWp_ne hdist g hxp_cb hxp_fix.eq hlip hα0 heig w.2
  let S : V0 →ₗ[ℝ] V0 := LinearMap.id - T
  have hS_inj : Function.Injective S :=
    LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun w hw ↦ by
      change w - T w = 0 at hw
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg w,
        (congrArg norm (sub_eq_zero.mp hw)).trans_le (hT_bound w)]))
  let e : V0 ≃ₗ[ℝ] V0 :=
    LinearEquiv.ofBijective S ⟨hS_inj, LinearMap.injective_iff_surjective.mp hS_inj⟩
  let ψ : V0 →ₗ[ℝ] ℝ := -(φ.comp e.symm.toLinearMap)
  have hψ_eq : ∀ w : V0, ψ w + φ w = ψ (T w) := fun w ↦ by
    have h1 : ψ (w - T w) = -φ w := by change -φ (e.symm (e w)) = -φ w; rw [e.symm_apply_apply]
    rw [map_sub] at h1; linarith
  let L : V →ₗ[ℝ] ℝ := (innerSL ℝ vp).toLinearMap - ψ.comp P
  have hP_orth : ∀ (c : ℝ) (w : V0), P (c • vp + w.1) = w := fun c w ↦ Subtype.ext <| by
    have hw := (Submodule.mem_orthogonal_singleton_iff_inner_left).mp w.2
    change (c • vp + w.1) - ⟪c • vp + w.1, vp⟫_ℝ • vp = w.1
    rw [inner_add_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hv1,
      one_pow, mul_one, hw, add_zero]; abel
  have hL_orth : ∀ (c : ℝ) (w : V0), L (c • vp + w.1) = c - ψ w := fun c w ↦ by
    have hw := (Submodule.mem_orthogonal_singleton_iff_inner_left).mp w.2
    change ⟪vp, c • vp + w.1⟫_ℝ - ψ (P (c • vp + w.1)) = c - ψ w
    rw [hP_orth, real_inner_comm, inner_add_left, inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq, hv1, one_pow, mul_one, hw, add_zero]
  let Wg : Submodule ℝ V := LinearMap.ker L
  have hcompl : IsCompl (ℝ ∙ vp) Wg := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]; constructor
    · rintro v ⟨hv1', hv2'⟩; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv1'
      have h0 := hL_orth c 0
      simp only [ZeroMemClass.coe_zero, add_zero, map_zero, sub_zero] at h0
      rw [LinearMap.mem_ker.mp hv2'] at h0; simp [h0.symm]
    · intro v _; rw [show v = L v • vp + (ψ (P v) • vp + (P v).1) by
        change v = (⟪vp, v⟫_ℝ - ψ (P v)) • vp + (ψ (P v) • vp + (v - ⟪v, vp⟫_ℝ • vp))
        rw [real_inner_comm]; module]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self vp))
        (by rw [LinearMap.mem_ker, hL_orth, sub_self])
  have hWg_repr : ∀ v ∈ Wg, v = ψ (P v) • vp + (P v).1 := fun v hv ↦ by
    have h0 : ⟪v, vp⟫_ℝ = ψ (P v) := by
      have := sub_eq_zero.mp (LinearMap.mem_ker.mp hv); change ⟪vp, v⟫_ℝ = _ at this
      rwa [real_inner_comm] at this
    change v = ψ (P v) • vp + (v - ⟪v, vp⟫_ℝ • vp); rw [h0]; abel
  have hWg_step : ∀ w : V0, g (ψ w • vp + w.1) = α • (ψ (T w) • vp + (T w).1) := fun w ↦ by
    have hgw : g w.1 = α • (φ w • vp + (T w).1) := by
      have : α⁻¹ • g w.1 = φ w • vp + (T w).1 := by
        change _ = ⟪vp, α⁻¹ • g w.1⟫_ℝ • vp + (α⁻¹ • g w.1 - ⟪α⁻¹ • g w.1, vp⟫_ℝ • vp)
        rw [real_inner_comm]; abel
      rw [← this, smul_smul, mul_inv_cancel₀ hα0, one_smul]
    rw [map_add, map_smul, heig, hgw, ← hψ_eq w]; module
  have hWg_inv : Wg.map g.toLinearMap ≤ Wg := by
    rintro _ ⟨v, hv, rfl⟩; change g v ∈ Wg
    rw [hWg_repr v hv, hWg_step (P v), LinearMap.mem_ker, map_smul, hL_orth, sub_self, smul_zero]
  have hWg_pow : ∀ (n : ℕ) (w : V0),
      (g ^ n) (ψ w • vp + w.1) = α ^ n • (ψ (T^[n] w) • vp + (T^[n] w).1) := fun n ↦ by
    induction n with
    | zero => intro w; rw [pow_zero, pow_zero, one_smul, Function.iterate_zero_apply]; rfl
    | succ n ih =>
      intro w; rw [pow_succ', show (g * g ^ n) _ = g ((g ^ n) _) from rfl, ih w, map_smul,
        hWg_step, smul_smul, mul_comm (α ^ n) α, ← pow_succ', Function.iterate_succ_apply']
  have hTn_norm : ∀ (n : ℕ) (w : V0), ‖T^[n] w‖ ≤ ε ^ n * ‖w‖ := fun n ↦ by
    induction n with
    | zero => intro w; simp
    | succ n ih =>
      intro w; rw [Function.iterate_succ_apply']
      exact ((hT_bound _).trans (mul_le_mul_of_nonneg_left (ih w) hε.le)).trans_eq
        (by rw [pow_succ']; ring)
  let ψL : V0 →L[ℝ] ℝ := ψ.toContinuousLinearMap
  have hWg_tend : Filter.Tendsto (fun n : ℕ ↦ ‖((g ^ n : V ≃L[ℝ] V) : V →L[ℝ] V).comp Wg.subtypeL‖ /
      |α| ^ n) Filter.atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ by positivity) (fun n ↦ by
      have hop : ‖((g ^ n : V ≃L[ℝ] V) : V →L[ℝ] V).comp Wg.subtypeL‖ ≤
          (‖ψL‖ + 1) * ε ^ n * |α| ^ n :=
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ⟨v, hv⟩ ↦ by
          change ‖(g ^ n) v‖ ≤ (‖ψL‖ + 1) * ε ^ n * |α| ^ n * ‖v‖
          have hv_repr := hWg_repr v hv
          have hPv_le : ‖P v‖ ≤ ‖v‖ := by
            simpa [← hv_repr] using norm_le_norm_add_of_orth (a := ψ (P v)) hv1
              ((Submodule.mem_orthogonal_singleton_iff_inner_left).mp (P v).2)
          rw [hv_repr, hWg_pow n (P v), norm_smul, Real.norm_eq_abs, abs_pow]
          have h1 : ‖ψ (T^[n] (P v)) • vp + (T^[n] (P v)).1‖ ≤ (‖ψL‖ + 1) * ‖T^[n] (P v)‖ :=
            (norm_add_le _ _).trans (by
              rw [norm_smul, hv1, mul_one, Real.norm_eq_abs]
              have hle : |ψ (T^[n] (P v))| ≤ ‖ψL‖ * ‖T^[n] (P v)‖ := ψL.le_opNorm (T^[n] (P v))
              change |ψ (T^[n] (P v))| + ‖T^[n] (P v)‖ ≤ _; linarith)
          have h3 : (‖ψL‖ + 1) * ‖T^[n] (P v)‖ ≤ (‖ψL‖ + 1) * (ε ^ n * ‖v‖) := by
            gcongr
            exact (hTn_norm n (P v)).trans (mul_le_mul_of_nonneg_left hPv_le (by positivity))
          rw [← hv_repr]; nlinarith [pow_nonneg (abs_nonneg α) n]
      exact (div_le_div_of_nonneg_right hop (by positivity)).trans_eq
        (mul_div_cancel_right₀ _ (pow_ne_zero n (abs_pos.mpr hα0).ne')))
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hε.le hε_lt1).const_mul (‖ψL‖ + 1))
  obtain ⟨hprox, hattr, hrep, -⟩ := IsProximal.invariants_eq hv1 hα0 heig hcompl hWg_inv hWg_tend
  rw [xp.mk_unitRep] at hattr
  have hWg_dim := hrep ▸ hprox.finrank_repulsiveSubspace_add_one
  have hWg_ne := ne_bot_of_finrank_add_one hWg_dim hdim
  have hWg_thick : (Wg.projectivization : Set (ℙ ℝ V)) ⊆
      Metric.thickening ε (W.projectivization : Set (ℙ ℝ V)) := fun z hz ↦ by
    by_contra hnot
    have hz_dom : z ∈ biproximalDomainSubspace W ε := by
      rwa [biproximalDomainSubspace_eq_compl_thickening hWne]
    obtain ⟨xp', hxp'_cb, hxp'_fix, hxp'_tend, -⟩ := hcontr.exists_fixedPoint' hcb_comp hmaps_cb
      (Metric.ball_subset_closedBall (hmaps hz_dom)) (edist_ne_top _ _)
    have hxp'_eq : xp' = xp := by
      have := (lipschitzOnWith_iff_dist_le_mul.mp (hlip.mono hcb_sub)) xp' hxp'_cb xp hxp_cb
      rw [hxp'_fix.eq, hxp_fix.eq, Real.coe_toNNReal _ hε.le] at this
      exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := xp') (y := xp)])
    obtain ⟨nWg, hnWg1, -, hWgeq⟩ := exists_unit_normal_of_codim_one hWg_dim
    have hxp_pos : 0 < Metric.infDist xp (Wg.projectivization : Set (ℙ ℝ V)) := by
      have hlb := abs_inner_le_infDist_orthogonal_projectivization hnWg1 hv1 hv0 (hWgeq ▸ hWg_ne)
      rw [xp.mk_unitRep, ← hWgeq] at hlb
      exact lt_of_lt_of_le (abs_pos.mpr (inner_ne_zero_of_isCompl hv0 hcompl hWgeq)) hlb
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp (hxp'_eq ▸ hxp'_tend) _ hxp_pos
    have hzk : (projAction g)^[k] (projAction g z) ∈ (Wg.projectivization : Set (ℙ ℝ V)) := by
      rw [← projAction_pow, ← projAction_mul, ← pow_succ, ← z.mk_unitRep, projAction_mk,
        SetLike.mem_coe, Submodule.mk_mem_projectivization_iff]
      exact pow_mem_invariant g hWg_inv
        ((Submodule.mk_mem_projectivization_iff Wg _).mp (z.mk_unitRep.symm ▸ hz)) (k + 1)
    linarith [Metric.infDist_le_dist_of_mem (x := xp) hzk,
      dist_comm xp ((projAction g)^[k] (projAction g z)), hk k (le_refl k)]
  have hW_thick_Wg := (projectivization_subset_thickening_iff_comm hWg_dim hW hdim hε).mp hWg_thick
  have hdom_sub : biproximalDomainSubspace Wg (2 * ε) ⊆ biproximalDomainSubspace W ε :=
    fun z hz ↦ by
      rw [mem_biproximalDomainSubspace_iff, Metric.le_infDist hWp_ne]; intro y hy
      obtain ⟨w, hw, hyw⟩ := Metric.mem_thickening_iff.mp (hW_thick_Wg hy)
      linarith [((mem_biproximalDomainSubspace_iff Wg (2 * ε) z).mp hz).trans
        (Metric.infDist_le_dist_of_mem hw), dist_triangle z y w]
  refine ⟨(isREpsProximal_iff (2 * r) (2 * ε) g).mpr ⟨by linarith, by linarith, hprox, ?_, ?_, ?_⟩,
    hattr ▸ hxp_ball, by simpa [repulsiveHyperplane_def, hrep] using hWg_thick⟩
  · rw [hattr, repulsiveHyperplane_def, hrep,
      Metric.le_infDist ((Submodule.projectivization_nonempty_iff Wg).mpr hWg_ne)]
    intro z hz; obtain ⟨y, hy, hzy⟩ := Metric.mem_thickening_iff.mp (hWg_thick hz)
    linarith [hdist.trans (Metric.infDist_le_dist_of_mem hy), dist_triangle x xp z,
      dist_triangle x z y, Metric.mem_ball.mp hxp_ball, dist_comm xp x]
  · rw [hattr, hrep]; intro z hz; rw [Metric.mem_ball]
    linarith [Metric.mem_ball.mp (hmaps (hdom_sub hz)), Metric.mem_ball.mp hxp_ball,
      dist_triangle (projAction g z) x xp, dist_comm xp x]
  · rw [hrep]; exact (hlip.mono hdom_sub).weaken (Real.toNNReal_le_toNNReal (by linarith))

/-- Right perturbation stability of `(r, ε)`-proximality. -/
theorem IsREpsProximal.mul_of_norm_sub_one_le [Nontrivial V] [FiniteDimensional ℝ V]
    {r ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ r) (hdim : 2 ≤ Module.finrank ℝ V)
    {g h : V ≃L[ℝ] V} (hg : IsREpsProximal r (ε / 2) g)
    (hdist : 7 * r ≤ Metric.infDist (attractivePt g) (repulsiveHyperplane g))
    (hh : ‖(h : V →L[ℝ] V) - 1‖ ≤ ε / 2) :
    IsREpsProximal (2 * r) (2 * ε) (g * h) ∧
    attractivePt (g * h) ∈ Metric.ball (attractivePt g) ε := by
  obtain ⟨-, -, hprox_g, -, hmaps_g, hlip_g⟩ := (isREpsProximal_iff r (ε / 2) g).mp hg
  set δ := ‖(h : V →L[ℝ] V) - 1‖
  have hWg_ne := (Submodule.projectivization_nonempty_iff _).mpr hg.r_le_sqrt_two_div_two.1
  have hδ_le : δ ≤ 1 / 3 := by
    obtain ⟨y, hy⟩ := hWg_ne
    rw [repulsiveHyperplane_def] at hdist
    linarith [(hdist.trans (Metric.infDist_le_dist_of_mem hy)).trans (chordalDist_le_sqrt_two _ _),
      sqrt_two_lt_two]
  have hδ0 : 0 ≤ δ := norm_nonneg _; have h1δ : 0 < 1 - δ := by linarith
  obtain ⟨hnh, hns, hd, -⟩ := chordalDist_projAction_self_le_of_norm_sub_one_lt_one h (by linarith)
  let W := (repulsiveSubspace g).map h.symm.toLinearMap
  have hW_dim : Module.finrank ℝ W + 1 = Module.finrank ℝ V := by
    rw [LinearEquiv.finrank_map_eq h.symm.toLinearEquiv]
    exact hprox_g.finrank_repulsiveSubspace_add_one
  have hW_img : (W.projectivization : Set (ℙ ℝ V)) = projAction h.symm '' (repulsiveHyperplane g) :=
    by rw [repulsiveHyperplane_def, projAction_def]
       exact (Submodule.image_map_projectivization h.symm.toLinearEquiv (repulsiveSubspace g)).symm
  have hdist_W : 6 * r ≤ Metric.infDist (attractivePt g) (W.projectivization : Set (ℙ ℝ V)) := by
    rw [Metric.le_infDist ((Submodule.projectivization_nonempty_iff W).mpr
      (ne_bot_of_finrank_add_one hW_dim hdim)), hW_img]; rintro _ ⟨y, hy, rfl⟩
    have hyh1 : dist (projAction h.symm y) y ≤ δ / (1 - δ) := by
      simpa [dist_comm] using hd (projAction h.symm y)
    have hyh2 : δ / (1 - δ) ≤ r := ((div_le_iff₀ h1δ).mpr (by nlinarith)).trans hεr
    linarith [hdist.trans (Metric.infDist_le_dist_of_mem hy),
      dist_triangle (attractivePt g) (projAction h.symm y) y]
  have hlip_h : ‖(h : V →L[ℝ] V)‖ * ‖(h.symm : V →L[ℝ] V)‖ ≤ 2 :=
    (mul_le_mul hnh hns (norm_nonneg _) (by linarith)).trans
      (by rw [← div_eq_mul_inv, div_le_iff₀ h1δ]; linarith)
  have hmaps_dom : Set.MapsTo (projAction h) (biproximalDomainSubspace W ε)
      (biproximalDomainSubspace (repulsiveSubspace g) (ε / 2)) := fun z hz ↦ by
    rw [mem_biproximalDomainSubspace_iff, Metric.le_infDist hWg_ne]; intro y hy
    have h1 := ((mem_biproximalDomainSubspace_iff W ε z).mp hz).trans
      (Metric.infDist_le_dist_of_mem (hW_img ▸ Set.mem_image_of_mem (projAction h.symm)
        (repulsiveHyperplane_def g ▸ hy) :
          projAction h.symm y ∈ (W.projectivization : Set (ℙ ℝ V))))
    have h2 : dist z (projAction h.symm y) ≤ 2 * dist (projAction h z) y := by
      have := chordalDist_projAction_le h.symm (projAction h z) y
      rw [projAction_symm_projAction, ContinuousLinearEquiv.symm_symm,
        mul_comm ‖(h.symm : V →L[ℝ] V)‖ ‖(h : V →L[ℝ] V)‖] at this
      exact this.trans (mul_le_mul_of_nonneg_right hlip_h dist_nonneg)
    linarith
  obtain ⟨hprox_gh, hattr_gh, -⟩ := isREpsProximal_of_tits_criterion hε hεr hW_dim hdim hdist_W
    (g * h) (fun z hz ↦ by
      rw [projAction_mul]
      exact Metric.ball_subset_ball (by linarith) (hmaps_g (hmaps_dom hz)))
    (lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ by
      rw [Real.coe_toNNReal _ hε.le, projAction_mul, projAction_mul]
      have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hlip_g) _ (hmaps_dom hx) _ (hmaps_dom hy)
      rw [Real.coe_toNNReal _ (by linarith)] at h1
      have h2 := (chordalDist_projAction_le h x y).trans
        (mul_le_mul_of_nonneg_right hlip_h dist_nonneg)
      linarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ ε / 2 by linarith)])
  exact ⟨hprox_gh, hattr_gh⟩

/-- Two-sided perturbation stability of `(r, ε)`-proximality. -/
theorem IsREpsProximal.mul_left_right_of_norm_sub_one_le [Nontrivial V] [FiniteDimensional ℝ V]
    {r ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ r) (hdim : 2 ≤ Module.finrank ℝ V)
    {g h₁ h₂ : V ≃L[ℝ] V} (hg : IsREpsProximal r (ε / 4) g)
    (hdist : 7 * r ≤ Metric.infDist (attractivePt g) (repulsiveHyperplane g))
    (hh₁ : ‖(h₁ : V →L[ℝ] V) - 1‖ ≤ ε / 4) (hh₂ : ‖(h₂ : V →L[ℝ] V) - 1‖ ≤ ε / 4) :
    IsREpsProximal (2 * r) (2 * ε) (h₁ * g * h₂) ∧
    attractivePt (h₁ * g * h₂) ∈ Metric.ball (attractivePt g) ε := by
  obtain ⟨-, -, hprox_g, -, hmaps_g, hlip_g⟩ := (isREpsProximal_iff r (ε / 4) g).mp hg
  set δ₁ := ‖(h₁ : V →L[ℝ] V) - 1‖; set δ₂ := ‖(h₂ : V →L[ℝ] V) - 1‖
  have hWg_ne := (Submodule.projectivization_nonempty_iff _).mpr hg.r_le_sqrt_two_div_two.1
  have hr_lt : 7 * r < 2 := by
    obtain ⟨y, hy⟩ := hWg_ne
    rw [repulsiveHyperplane_def] at hdist
    linarith [(hdist.trans (Metric.infDist_le_dist_of_mem hy)).trans (chordalDist_le_sqrt_two _ _),
      sqrt_two_lt_two]
  have hδ₁0 : 0 ≤ δ₁ := norm_nonneg _; have hδ₂0 : 0 ≤ δ₂ := norm_nonneg _
  have hδ₁_le : δ₁ ≤ 1 / 3 := by linarith
  have hδ₂_le : δ₂ ≤ 1 / 3 := by linarith
  have h1δ₁ : 0 < 1 - δ₁ := by linarith
  have h1δ₂ : 0 < 1 - δ₂ := by linarith
  obtain ⟨hnh₁, hns₁, hd₁, -⟩ :=
    chordalDist_projAction_self_le_of_norm_sub_one_lt_one h₁ (by linarith)
  obtain ⟨hnh₂, hns₂, hd₂, -⟩ :=
    chordalDist_projAction_self_le_of_norm_sub_one_lt_one h₂ (by linarith)
  have hlip_h₁ : ‖(h₁ : V →L[ℝ] V)‖ * ‖(h₁.symm : V →L[ℝ] V)‖ ≤ 2 :=
    (mul_le_mul hnh₁ hns₁ (norm_nonneg _) (by linarith)).trans
      (by rw [← div_eq_mul_inv, div_le_iff₀ h1δ₁]; linarith)
  have hlip_h₂ : ‖(h₂ : V →L[ℝ] V)‖ * ‖(h₂.symm : V →L[ℝ] V)‖ ≤ 2 :=
    (mul_le_mul hnh₂ hns₂ (norm_nonneg _) (by linarith)).trans
      (by rw [← div_eq_mul_inv, div_le_iff₀ h1δ₂]; linarith)
  have hdisp₁ : ∀ x : ℙ ℝ V, dist (projAction h₁ x) x ≤ ε / 2 := fun x ↦
    (hd₁ x).trans ((div_le_iff₀ h1δ₁).mpr (by nlinarith))
  let W := (repulsiveSubspace g).map h₂.symm.toLinearMap
  have hW_dim : Module.finrank ℝ W + 1 = Module.finrank ℝ V := by
    rw [LinearEquiv.finrank_map_eq h₂.symm.toLinearEquiv]
    exact hprox_g.finrank_repulsiveSubspace_add_one
  have hW_img : (W.projectivization : Set (ℙ ℝ V)) =
      projAction h₂.symm '' (repulsiveHyperplane g) := by
    rw [repulsiveHyperplane_def, projAction_def]
    exact (Submodule.image_map_projectivization h₂.symm.toLinearEquiv (repulsiveSubspace g)).symm
  have hdist_W : 6 * r ≤ Metric.infDist (attractivePt g) (W.projectivization : Set (ℙ ℝ V)) := by
    rw [Metric.le_infDist ((Submodule.projectivization_nonempty_iff W).mpr
      (ne_bot_of_finrank_add_one hW_dim hdim)), hW_img]; rintro _ ⟨y, hy, rfl⟩
    have hyh1 : dist (projAction h₂.symm y) y ≤ δ₂ / (1 - δ₂) := by
      simpa [dist_comm] using hd₂ (projAction h₂.symm y)
    have hyh2 : δ₂ / (1 - δ₂) ≤ r := ((div_le_iff₀ h1δ₂).mpr (by nlinarith)).trans hεr
    linarith [hdist.trans (Metric.infDist_le_dist_of_mem hy),
      dist_triangle (attractivePt g) (projAction h₂.symm y) y]
  have hmaps_dom : Set.MapsTo (projAction h₂) (biproximalDomainSubspace W ε)
      (biproximalDomainSubspace (repulsiveSubspace g) (ε / 4)) := fun z hz ↦ by
    rw [mem_biproximalDomainSubspace_iff, Metric.le_infDist hWg_ne]; intro y hy
    have h1 := ((mem_biproximalDomainSubspace_iff W ε z).mp hz).trans
      (Metric.infDist_le_dist_of_mem (hW_img ▸ Set.mem_image_of_mem (projAction h₂.symm)
        (repulsiveHyperplane_def g ▸ hy) :
          projAction h₂.symm y ∈ (W.projectivization : Set (ℙ ℝ V))))
    have h2 : dist z (projAction h₂.symm y) ≤ 2 * dist (projAction h₂ z) y := by
      have := chordalDist_projAction_le h₂.symm (projAction h₂ z) y
      rw [projAction_symm_projAction, ContinuousLinearEquiv.symm_symm,
        mul_comm ‖(h₂.symm : V →L[ℝ] V)‖ ‖(h₂ : V →L[ℝ] V)‖] at this
      exact this.trans (mul_le_mul_of_nonneg_right hlip_h₂ dist_nonneg)
    linarith
  obtain ⟨hprox_hgh, hattr_hgh, -⟩ := isREpsProximal_of_tits_criterion hε hεr hW_dim hdim hdist_W
    (h₁ * g * h₂) (fun z hz ↦ by
      rw [projAction_mul, projAction_mul, Metric.mem_ball]
      have hgz := Metric.mem_ball.mp (hmaps_g (hmaps_dom hz))
      have hh1 := hdisp₁ (projAction g (projAction h₂ z))
      linarith [dist_triangle (projAction h₁ (projAction g (projAction h₂ z)))
        (projAction g (projAction h₂ z)) (attractivePt g)])
    (lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ by
      rw [Real.coe_toNNReal _ hε.le, projAction_mul, projAction_mul, projAction_mul,
        projAction_mul]
      have hstep1 := (chordalDist_projAction_le h₁ (projAction g (projAction h₂ x))
        (projAction g (projAction h₂ y))).trans (mul_le_mul_of_nonneg_right hlip_h₁ dist_nonneg)
      have hstep2 := (lipschitzOnWith_iff_dist_le_mul.mp hlip_g) _ (hmaps_dom hx) _ (hmaps_dom hy)
      rw [Real.coe_toNNReal _ (by linarith)] at hstep2
      have hstep3 := (chordalDist_projAction_le h₂ x y).trans
        (mul_le_mul_of_nonneg_right hlip_h₂ dist_nonneg)
      nlinarith)
  exact ⟨hprox_hgh, hattr_hgh⟩

end TitsCriterion

/-! ### Cross-projections, Benoist's product estimate, strong Schottky sets, and witnesses -/

section BenoistProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Absolute cross-projection coefficient `|α(g, h)|` for proximal `g, h`. -/
noncomputable def proximalAlphaAbs [Nontrivial V] (g h : V ≃L[ℝ] V) : ℝ := by
  classical exact if hg : IsProximal g then if hh : IsProximal h then
    |(exists_unique_decomp_of_isCompl (ne_zero_of_norm_eq_one hg.exists_decomp.choose_spec.choose)
      hg.exists_decomp.choose_spec.choose_spec.choose_spec.2.2.2.2.1
      (attractivePt h).unitRep).choose| else 0 else 0

/-- Formula `proximalAlphaAbs g h = |⟪uh, n⟫| / |⟪ug, n⟫|` via a normal `n` to `V_-(g)`. -/
theorem proximalAlphaAbs_eq_div_abs_inner [Nontrivial V] {g h : V ≃L[ℝ] V}
    (hg : IsProximal g) (hh : IsProximal h) {n ug uh : V}
    (hW : repulsiveSubspace g = (ℝ ∙ n)ᗮ) (hug1 : ‖ug‖ = 1) (huh1 : ‖uh‖ = 1)
    (hug0 : ug ≠ 0) (huh0 : uh ≠ 0)
    (hug : mk ℝ ug hug0 = attractivePt g) (huh : mk ℝ uh huh0 = attractivePt h) :
    proximalAlphaAbs g h = |⟪uh, n⟫_ℝ| / |⟪ug, n⟫_ℝ| := by
  classical
  simp only [proximalAlphaAbs, hg, hh, ↓reduceDIte]
  set vp := hg.exists_decomp.choose; have hv1 : ‖vp‖ = 1 := hg.exists_decomp.choose_spec.choose
  have hspec := hg.exists_decomp.choose_spec.choose_spec.choose_spec
  set c := (exists_unique_decomp_of_isCompl (ne_zero_of_norm_eq_one hv1) hspec.2.2.2.2.1
    (attractivePt h).unitRep).choose
  have horth : ⟪(attractivePt h).unitRep - c • vp, n⟫_ℝ = 0 := by
    rw [← Submodule.mem_orthogonal_singleton_iff_inner_left, ← hW]
    exact (exists_unique_decomp_of_isCompl (ne_zero_of_norm_eq_one hv1) hspec.2.2.2.2.1
      (attractivePt h).unitRep).choose_spec.1
  rw [inner_sub_left, inner_smul_left, conj_trivial, sub_eq_zero] at horth
  obtain ⟨ζg, hζg1, hζg⟩ := exists_unit_norm_smul_eq (ne_zero_of_norm_eq_one hv1) hug0 hv1 hug1
    (hspec.2.2.1.trans hug.symm)
  obtain ⟨ζh, hζh1, hζh⟩ := exists_unit_norm_smul_eq (attractivePt h).unitRep_ne_zero huh0
    (attractivePt h).norm_unitRep huh1 ((attractivePt h).mk_unitRep.trans huh.symm)
  have hng_ne := inner_ne_zero_of_isCompl (ne_zero_of_norm_eq_one hv1) hspec.2.2.2.2.1 hW
  have heq_g : |⟪ug, n⟫_ℝ| = |⟪vp, n⟫_ℝ| := by
    rw [← hζg, inner_smul_left, conj_trivial, abs_mul, ← Real.norm_eq_abs, hζg1, one_mul]
  have heq_h : |⟪uh, n⟫_ℝ| = |⟪(attractivePt h).unitRep, n⟫_ℝ| := by
    rw [← hζh, inner_smul_left, conj_trivial, abs_mul, ← Real.norm_eq_abs, hζh1, one_mul]
  rw [heq_g, heq_h, horth, abs_mul, mul_div_cancel_right₀ _ (abs_pos.mpr hng_ne).ne']

/-- Cyclic log-cross-projection sum `ν₁(g) = ∑ i, log |α(g i, g (i - 1))|`. -/
noncomputable def proximalNuOne [Nontrivial V] {l : ℕ} (g : Fin l → V ≃L[ℝ] V) : ℝ :=
  ∑ i : Fin l, Real.log (proximalAlphaAbs (g i)
    (g ⟨(i.1 + l - 1) % l, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩))

/-- Unfolding equation for `Projectivization.proximalNuOne`. -/
theorem proximalNuOne_def [Nontrivial V] {l : ℕ} (g : Fin l → V ≃L[ℝ] V) :
    proximalNuOne g = ∑ i : Fin l, Real.log (proximalAlphaAbs (g i)
      (g ⟨(i.1 + l - 1) % l, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)) := by rfl

/-- Explicit Benoist error constant `C(r, ε) = log ((1 + ε / (3√2 r)) / (1 - ε / (√2 r)))`. -/
noncomputable def benoistProximalConst (r ε : ℝ) : ℝ :=
  Real.log ((1 + ε / (3 * Real.sqrt 2 * r)) / (1 - ε / (Real.sqrt 2 * r)))

/-- Unfolding equation for `Projectivization.benoistProximalConst`. -/
theorem benoistProximalConst_def (r ε : ℝ) :
    benoistProximalConst r ε =
      Real.log ((1 + ε / (3 * Real.sqrt 2 * r)) / (1 - ε / (Real.sqrt 2 * r))) := by rfl

/-- For every `r > 0`, `benoistProximalConst r ε → 0` as `ε → 0`. -/
theorem tendsto_benoistProximalConst_zero {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun ε : ℝ ↦ benoistProximalConst r ε) (nhds 0) (nhds 0) := by
  have hc_pos : 0 < 3 * Real.sqrt 2 * r := by positivity
  have h1 : Filter.Tendsto (fun ε : ℝ ↦ 3 * Real.sqrt 2 * r + ε) (nhds 0)
      (nhds (3 * Real.sqrt 2 * r)) := by
    simpa using (tendsto_const_nhds (x := 3 * Real.sqrt 2 * r)).add
      (Filter.tendsto_id (x := nhds (0 : ℝ)))
  have h2 : Filter.Tendsto (fun ε : ℝ ↦ 3 * Real.sqrt 2 * r - 3 * ε) (nhds 0)
      (nhds (3 * Real.sqrt 2 * r)) := by
    simpa using (tendsto_const_nhds (x := 3 * Real.sqrt 2 * r)).sub
      ((Filter.tendsto_id (x := nhds (0 : ℝ))).const_mul 3)
  have hdiv : Filter.Tendsto
      (fun ε : ℝ ↦ (3 * Real.sqrt 2 * r + ε) / (3 * Real.sqrt 2 * r - 3 * ε))
      (nhds 0) (nhds 1) := by
    simpa [Pi.div_def, div_self hc_pos.ne'] using h1.div h2 hc_pos.ne'
  have hlog : Filter.Tendsto
      (fun ε : ℝ ↦ Real.log ((3 * Real.sqrt 2 * r + ε) / (3 * Real.sqrt 2 * r - 3 * ε)))
      (nhds 0) (nhds 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
  refine hlog.congr' ?_
  have hr2_pos : 0 < Real.sqrt 2 * r := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr2_pos] with ε hε
  have hε_abs : |ε| < Real.sqrt 2 * r := by simpa [Metric.mem_ball, Real.dist_eq] using hε
  have hden1 : 3 * Real.sqrt 2 * r - 3 * ε ≠ 0 := by linarith [(abs_lt.mp hε_abs).2]
  have hden2 : 1 - ε / (Real.sqrt 2 * r) ≠ 0 := by
    intro h0
    have h1 : ε / (Real.sqrt 2 * r) = 1 := by linarith
    have h2 : ε = Real.sqrt 2 * r := (div_eq_one_iff_eq hr2_pos.ne').mp h1
    linarith [(abs_lt.mp hε_abs).2]
  rw [benoistProximalConst_def]
  congr 1
  field_simp [hc_pos.ne', hr2_pos.ne', hden1, hden2]

private lemma abs_inner_ratio_bounds {u v n : V} {ε L : ℝ} (hn1 : ‖n‖ = 1) (hε : 0 < ε)
    (hL : 0 < L) (hduv : ‖u - v‖ < ε) (hv_lb : L ≤ |⟪v, n⟫_ℝ|) :
    1 - ε / L ≤ |⟪u, n⟫_ℝ| / |⟪v, n⟫_ℝ| ∧ |⟪u, n⟫_ℝ| / |⟪v, n⟫_ℝ| ≤ 1 + ε / L := by
  have hv_pos : 0 < |⟪v, n⟫_ℝ| := lt_of_lt_of_le hL hv_lb
  have hdiff : |⟪u, n⟫_ℝ - ⟪v, n⟫_ℝ| ≤ ε :=
    le_trans (by simpa [← inner_sub_left, hn1] using abs_real_inner_le_norm (u - v) n) hduv.le
  have hεL : ε ≤ (ε / L) * |⟪v, n⟫_ℝ| := by
    have := mul_le_mul_of_nonneg_left hv_lb (div_nonneg hε.le hL.le)
    rwa [div_mul_cancel₀ _ hL.ne'] at this
  exact ⟨(le_div_iff₀ hv_pos).mpr (by
      linarith [abs_sub_abs_le_abs_sub ⟪v, n⟫_ℝ ⟪u, n⟫_ℝ, abs_sub_comm ⟪v, n⟫_ℝ ⟪u, n⟫_ℝ]),
    (div_le_iff₀ hv_pos).mpr (by linarith [abs_sub_abs_le_abs_sub ⟪u, n⟫_ℝ ⟪v, n⟫_ℝ])⟩

private lemma benoist_step_log_bound [Nontrivial V] [FiniteDimensional ℝ V]
    {r ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ r) {gi gh : V ≃L[ℝ] V} {ni : ℕ} (hni : 1 ≤ ni)
    (hgi : IsREpsProximal r ε gi) (hgh : IsREpsProximal r ε gh)
    (hsep : 6 * r ≤ Metric.infDist (attractivePt gh) (repulsiveHyperplane gi))
    {yi : ℙ ℝ V} (hy_ball : yi ∈ Metric.ball (attractivePt gh) ε) :
    |Real.log ‖(gi ^ ni) yi.unitRep‖ - (ni : ℝ) * Real.log (leadingEigenModulus gi) -
        Real.log (proximalAlphaAbs gi gh)| ≤ benoistProximalConst r ε := by
  have hr : 0 < r := lt_of_lt_of_le hε hεr
  obtain ⟨-, -, hgi_prox, hgi_sep, -, -⟩ := (isREpsProximal_iff r ε gi).mp hgi
  obtain ⟨-, -, hgh_prox, -, -, -⟩ := (isREpsProximal_iff r ε gh).mp hgh
  obtain ⟨vgi, hvgi1, αi, -, heigi, hmk_gi, hmod_gi, -, hinv_gi, -⟩ := hgi_prox.exists_decomp
  obtain ⟨vhi, hvhi1, -, -, -, hmk_hi, -, -, -, -⟩ := hgh_prox.exists_decomp
  obtain ⟨nW, hnW1, -, hWeq⟩ :=
    exists_unit_normal_of_codim_one hgi_prox.finrank_repulsiveSubspace_add_one
  have hWne : (ℝ ∙ nW)ᗮ ≠ ⊥ := hWeq ▸ hgi.r_le_sqrt_two_div_two.1
  obtain ⟨ζu, hζu1, hdu⟩ := exists_unit_scalar_chordalDist_eq yi (attractivePt gh)
  obtain ⟨ζv, hζv1, hζv⟩ :=
    exists_unit_norm_smul_eq_unitRep (ne_zero_of_norm_eq_one hvhi1) hvhi1 hmk_hi
  set u := (ζv⁻¹ * ζu) • yi.unitRep; have hu1 : ‖u‖ = 1 := by simp [u, norm_smul, hζv1, hζu1]
  have hdu_lt : ‖u - vhi‖ < ε := by
    have h1 : ‖u - vhi‖ = dist yi (attractivePt gh) := by
      rw [Chordal.dist_eq_chordalDist, hdu, ← hζv,
        show ζu • yi.unitRep - ζv • vhi = ζv • (u - vhi) by
          rw [smul_sub]; simp [u, smul_smul, mul_inv_cancel_left₀ (ne_zero_of_norm_eq_one hζv1)],
        norm_smul, hζv1, one_mul]
    exact h1.trans_lt (Metric.mem_ball.mp hy_ball)
  have hnorm_u : ‖(gi ^ ni) u‖ = ‖(gi ^ ni) yi.unitRep‖ := by
    simp [u, map_smul, norm_smul, hζv1, hζu1]
  have hlb_n : ∀ {v : V} (hv1 : ‖v‖ = 1) {c : ℝ},
      c ≤ Metric.infDist (mk ℝ v (ne_zero_of_norm_eq_one hv1)) (repulsiveHyperplane gi) →
      c * Real.sqrt 2 / 2 ≤ |⟪v, nW⟫_ℝ| := fun {v} hv1 {c} hc ↦ by
    have h1 := infDist_orthogonal_projectivization_le_sqrt_two_mul_abs_inner hnW1 hv1
      (ne_zero_of_norm_eq_one hv1) hWne
    rw [← hWeq, ← repulsiveHyperplane_def] at h1
    have h2 := mul_le_mul_of_nonneg_left (hc.trans h1) (Real.sqrt_nonneg 2)
    rw [← mul_assoc (Real.sqrt 2) (Real.sqrt 2),
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h2; linarith
  have hvhi_lb : 3 * Real.sqrt 2 * r ≤ |⟪vhi, nW⟫_ℝ| := by
    linarith [hlb_n hvhi1 (hmk_hi.symm ▸ hsep)]
  have hvgi_lb : Real.sqrt 2 * r ≤ |⟪vgi, nW⟫_ℝ| := by
    linarith [hlb_n hvgi1 (hmk_gi.symm ▸ hgi_sep)]
  have hvhi_pos : 0 < |⟪vhi, nW⟫_ℝ| := lt_of_lt_of_le (by positivity) hvhi_lb
  have hvgi_pos : 0 < |⟪vgi, nW⟫_ℝ| := lt_of_lt_of_le (by positivity) hvgi_lb
  obtain ⟨hrat1_lb, hrat1_ub⟩ := abs_inner_ratio_bounds hnW1 hε (by positivity) hdu_lt hvhi_lb
  have hgun0 : (gi ^ ni) u ≠ 0 :=
    map_zero (gi ^ ni).toLinearMap ▸ (gi ^ ni).injective.ne (ne_zero_of_norm_eq_one hu1)
  let u' := ‖(gi ^ ni) u‖⁻¹ • (gi ^ ni) u; have hu'1 := norm_inv_smul_self hgun0
  have hu'_mk : mk ℝ u' (ne_zero_of_norm_eq_one hu'1) = projAction (gi ^ ni) yi := by
    rw [mk_smul_eq (inv_ne_zero (norm_ne_zero_iff.mpr hgun0)) hgun0]
    have hmk_u : mk ℝ u (ne_zero_of_norm_eq_one hu1) = yi := by
      rw [← yi.mk_unitRep]; exact (mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨ζv⁻¹ * ζu, rfl⟩
    rw [← hmk_u, projAction_mk]
  have hu'_ball : projAction (gi ^ ni) yi ∈ Metric.ball (attractivePt gi) ε := by
    obtain ⟨-, hattr_p, hrep_p, -⟩ := hgi_prox.pow hni
    obtain ⟨-, -, -, -, hpow_maps, -⟩ := (isREpsProximal_iff r ε (gi ^ ni)).mp (hgi.pow hni)
    have hy_dom : yi ∈ biproximalDomainSubspace (repulsiveSubspace gi) ε :=
      mem_biproximal_of_dist_le
        ((Submodule.projectivization_nonempty_iff _).mpr hgi.r_le_sqrt_two_div_two.1)
        (repulsiveHyperplane_def gi ▸ hsep) (Metric.mem_ball.mp hy_ball).le (by linarith)
    simpa [hattr_p, hrep_p] using hpow_maps (by rwa [hrep_p])
  obtain ⟨ζ', hζ'1, hdu'⟩ := exists_unit_scalar_chordalDist_eq_of_norm_eq_one (K := ℝ)
    (ne_zero_of_norm_eq_one hu'1) (ne_zero_of_norm_eq_one hvgi1) hu'1 hvgi1
  rw [hu'_mk, hmk_gi] at hdu'
  obtain ⟨hrat2_lb', hrat2_ub'⟩ := abs_inner_ratio_bounds hnW1 hε (by positivity)
    (show ‖ζ' • u' - vgi‖ < ε by
      rw [← hdu', ← Chordal.dist_eq_chordalDist]; exact Metric.mem_ball.mp hu'_ball) hvgi_lb
  have hζ'_eq : |⟪ζ' • u', nW⟫_ℝ| = |⟪u', nW⟫_ℝ| := by
    rw [inner_smul_left, conj_trivial, abs_mul, ← Real.norm_eq_abs, hζ'1, one_mul]
  rw [hζ'_eq] at hrat2_lb' hrat2_ub'
  set a := ε / (3 * Real.sqrt 2 * r); set b := ε / (Real.sqrt 2 * r)
  have hab : a ≤ b := div_le_div_of_nonneg_left hε.le (by positivity)
    (by nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)])
  have h1b : 0 < 1 - b := sub_pos.mpr <| (div_lt_one (by positivity)).mpr <| by
    have : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith
  have hα_val := proximalAlphaAbs_eq_div_abs_inner hgi_prox hgh_prox hWeq hvgi1 hvhi1
    (ne_zero_of_norm_eq_one hvgi1) (ne_zero_of_norm_eq_one hvhi1) hmk_gi hmk_hi
  have hgn_inner : ⟪(gi ^ ni) u, nW⟫_ℝ = αi ^ ni * ⟪u, nW⟫_ℝ := by
    let cu := ⟪u, nW⟫_ℝ / ⟪vgi, nW⟫_ℝ; let wu := u - cu • vgi
    have hwuW : wu ∈ repulsiveSubspace gi := by
      rw [hWeq, Submodule.mem_orthogonal_singleton_iff_inner_left]
      simp [wu, cu, inner_sub_left, inner_smul_left, div_mul_cancel₀ _ (abs_pos.mp hvgi_pos)]
    have hgn_w : ⟪(gi ^ ni) wu, nW⟫_ℝ = 0 := (Submodule.mem_orthogonal_singleton_iff_inner_left).mp
      (hWeq ▸ pow_mem_invariant gi hinv_gi hwuW ni)
    have hgn : (gi ^ ni) u = (cu * αi ^ ni) • vgi + (gi ^ ni) wu := by
      have h := congrArg (gi ^ ni) (show u = cu • vgi + wu by simp [wu])
      conv at h => rhs; rw [map_add, map_smul, pow_apply_eigen gi heigi ni, ← mul_smul]
      exact h
    rw [hgn, inner_add_left, inner_smul_left, conj_trivial, hgn_w, add_zero]
    simp only [cu]; field_simp [abs_pos.mp hvgi_pos]
  have hratio_eq : ‖(gi ^ ni) u‖ / (leadingEigenModulus gi ^ ni * proximalAlphaAbs gi gh) =
      (|⟪u, nW⟫_ℝ| / |⟪vhi, nW⟫_ℝ|) / (|⟪u', nW⟫_ℝ| / |⟪vgi, nW⟫_ℝ|) := by
    have h1 : |⟪u', nW⟫_ℝ| = ‖(gi ^ ni) u‖⁻¹ * (leadingEigenModulus gi ^ ni * |⟪u, nW⟫_ℝ|) := by
      rw [show u' = ‖(gi ^ ni) u‖⁻¹ • (gi ^ ni) u from rfl, inner_smul_left, conj_trivial,
        hgn_inner, abs_mul, abs_mul, abs_inv, abs_of_pos (norm_pos_iff.mpr hgun0), abs_pow,
        hmod_gi]
    have hlu_pos : 0 < |⟪u, nW⟫_ℝ| := by
      linarith [mul_pos (show 0 < 1 - a by linarith) hvhi_pos, (le_div_iff₀ hvhi_pos).mp hrat1_lb]
    rw [hα_val, h1]; field_simp [(norm_pos_iff.mpr hgun0).ne',
      (pow_pos hgi_prox.leadingEigenModulus_pos ni).ne', hvhi_pos.ne', hvgi_pos.ne', hlu_pos.ne']
  have hα_pos : 0 < proximalAlphaAbs gi gh := hα_val ▸ div_pos hvhi_pos hvgi_pos
  have hden_pos := mul_pos (pow_pos hgi_prox.leadingEigenModulus_pos ni) hα_pos
  have hlog_eq : Real.log ‖(gi ^ ni) yi.unitRep‖ - (ni : ℝ) * Real.log (leadingEigenModulus gi) -
      Real.log (proximalAlphaAbs gi gh) =
      Real.log (‖(gi ^ ni) u‖ / (leadingEigenModulus gi ^ ni * proximalAlphaAbs gi gh)) := by
    rw [← hnorm_u, Real.log_div (norm_pos_iff.mpr hgun0).ne' hden_pos.ne',
      Real.log_mul (pow_pos hgi_prox.leadingEigenModulus_pos ni).ne' hα_pos.ne', Real.log_pow]
    ring
  rw [hlog_eq, abs_le, benoistProximalConst]
  refine ⟨?_, Real.log_le_log (div_pos (norm_pos_iff.mpr hgun0) hden_pos)
      (hratio_eq ▸ div_le_div₀ (by positivity) hrat1_ub h1b hrat2_lb')⟩
  rw [← Real.log_inv]
  refine Real.log_le_log (inv_pos.mpr (div_pos (by positivity) h1b)) ?_
  rw [hratio_eq, inv_div]
  exact ((div_le_div_iff₀ (by linarith) (by linarith)).mpr
    (by nlinarith [sq_nonneg a, sq_nonneg b]) : (1 - b) / (1 + a) ≤ (1 - a) / (1 + b)).trans
    (div_le_div₀ (by linarith) hrat1_lb (by linarith) hrat2_ub')

/-- Benoist's proximal product theorem. -/
theorem benoist_proximal_product [Nontrivial V] [FiniteDimensional ℝ V] {l : ℕ} [NeZero l]
    {r ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ r) (hdim : 2 ≤ Module.finrank ℝ V)
    (g : Fin l → V ≃L[ℝ] V) (n : Fin l → ℕ) (hn : ∀ i : Fin l, 1 ≤ n i)
    (hg : ∀ i : Fin l, IsREpsProximal r ε (g i))
    (hsep : ∀ i : Fin l,
      6 * r ≤ Metric.infDist (attractivePt (g (i - 1))) (repulsiveHyperplane (g i))) :
    let G_prod : V ≃L[ℝ] V := (List.ofFn fun i : Fin l ↦ g i ^ n i).reverse.prod
    (IsREpsProximal (2 * r) (2 * ε) G_prod ∧
      attractivePt G_prod ∈
        Metric.ball (attractivePt (g ⟨l - 1, Nat.sub_lt (NeZero.pos l) one_pos⟩)) ε ∧
      repulsiveHyperplane G_prod ⊆
        Metric.thickening ε (repulsiveHyperplane (g ⟨0, NeZero.pos l⟩))) ∧
    |Real.log (leadingEigenModulus G_prod) -
        ∑ i : Fin l, (n i : ℝ) * Real.log (leadingEigenModulus (g i)) - proximalNuOne g| ≤
      (l : ℝ) * benoistProximalConst r ε := by
  intro G_prod; have hl_pos : 0 < l := NeZero.pos l
  have hprev : ∀ i : Fin l,
      (⟨(i.1 + l - 1) % l, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ : Fin l) = i - 1 := fun i ↦ by
    apply Fin.ext; rw [Fin.sub_def]
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hl_pos) with rfl | hl2
    · simp
    · simp only [show (1 : Fin l).1 = 1 from Nat.mod_eq_of_lt hl2]; congr 1; omega
  have hpred_pos : ∀ {k : ℕ} (hk0 : 0 < k) (hkl : k < l),
      (⟨k, hkl⟩ : Fin l) - 1 = ⟨k - 1, by omega⟩ := fun {k} hk0 hkl ↦ by
    rw [← hprev]; apply Fin.ext
    simp [show k + l - 1 = l + (k - 1) by omega, Nat.mod_eq_of_lt (show k - 1 < l by omega)]
  have hpred0 : (⟨0, hl_pos⟩ : Fin l) - 1 = ⟨l - 1, Nat.sub_lt hl_pos one_pos⟩ := by
    rw [← hprev]; apply Fin.ext; simp [Nat.mod_eq_of_lt (Nat.sub_lt hl_pos one_pos)]
  have hball_sub : ∀ i : Fin l, Metric.ball (attractivePt (g (i - 1))) ε ⊆
      biproximalDomainSubspace (repulsiveSubspace (g i)) ε := fun i y hy ↦
    mem_biproximal_of_dist_le
      ((Submodule.projectivization_nonempty_iff _).mpr (hg i).r_le_sqrt_two_div_two.1)
      (repulsiveHyperplane_def (g i) ▸ hsep i) (Metric.mem_ball.mp hy).le (by linarith)
  let pref : ∀ k : ℕ, k ≤ l → V ≃L[ℝ] V := fun k hk ↦
    (List.ofFn fun i : Fin k ↦
      g ⟨i.1, lt_of_lt_of_le i.2 hk⟩ ^ n ⟨i.1, lt_of_lt_of_le i.2 hk⟩).reverse.prod
  have hpref_succ : ∀ (k : ℕ) (hk : k + 1 ≤ l),
      pref (k + 1) hk = (g ⟨k, hk⟩ ^ n ⟨k, hk⟩) * pref k (Nat.le_of_succ_le hk) := fun k hk ↦ by
    dsimp only [pref]; rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append,
      List.prod_append]; simp
  have hind : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkl : k ≤ l),
      Set.MapsTo (projAction (pref k hkl))
        (biproximalDomainSubspace (repulsiveSubspace (g ⟨0, hl_pos⟩)) ε)
        (Metric.ball (attractivePt (g ⟨k - 1, by omega⟩)) ε) ∧
      LipschitzOnWith (Real.toNNReal ε) (projAction (pref k hkl))
        (biproximalDomainSubspace (repulsiveSubspace (g ⟨0, hl_pos⟩)) ε) := fun k hk1 hkl ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · obtain ⟨-, -, hgp_prox, -, hgp_maps, hgp_lip⟩ :=
          (isREpsProximal_iff r ε _).mp ((hg ⟨0, hl_pos⟩).pow (hn ⟨0, hl_pos⟩))
        obtain ⟨-, -, h0_prox, -, -, -⟩ := (isREpsProximal_iff r ε _).mp (hg ⟨0, hl_pos⟩)
        obtain ⟨-, hattr, hrep, -⟩ := h0_prox.pow (hn ⟨0, hl_pos⟩)
        rw [show pref 1 hkl = g ⟨0, hl_pos⟩ ^ n ⟨0, hl_pos⟩ by simp [pref]]
        exact ⟨hattr ▸ hrep ▸ hgp_maps, hrep ▸ hgp_lip⟩
      · obtain ⟨hm, hl⟩ := ih (Nat.succ_le_succ (Nat.zero_le k)) (Nat.le_of_succ_le hkl)
        obtain ⟨-, -, -, -, hgp_maps, hgp_lip⟩ :=
          (isREpsProximal_iff r ε _).mp ((hg ⟨k + 1, hkl⟩).pow (hn ⟨k + 1, hkl⟩))
        obtain ⟨-, -, hk_prox, -, -, -⟩ := (isREpsProximal_iff r ε _).mp (hg ⟨k + 1, hkl⟩)
        obtain ⟨-, hattr, hrep, -⟩ := hk_prox.pow (hn ⟨k + 1, hkl⟩)
        have hsub : Metric.ball (attractivePt (g ⟨k, by omega⟩)) ε ⊆
            biproximalDomainSubspace (repulsiveSubspace (g ⟨k + 1, hkl⟩)) ε := by
          simpa [hpred_pos (Nat.succ_pos k) hkl] using hball_sub ⟨k + 1, hkl⟩
        rw [show projAction (pref (k + 2) hkl) = projAction (g ⟨k + 1, hkl⟩ ^ n ⟨k + 1, hkl⟩) ∘
              projAction (pref (k + 1) (Nat.le_of_succ_le hkl)) from
          funext fun x ↦ by rw [hpref_succ (k + 1) hkl, projAction_mul]; rfl]
        refine ⟨(hattr ▸ hrep ▸ hgp_maps).comp (hm.mono_right hsub),
          ((hrep ▸ hgp_lip).comp hl (hm.mono_right hsub)).weaken ?_⟩
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hε.le]
        nlinarith [(hg ⟨k + 1, hkl⟩).eps_lt_one]
  obtain ⟨hmaps_G, hlip_G⟩ := hind l hl_pos (le_refl l)
  obtain ⟨-, -, h0_prox, -, -, -⟩ := (isREpsProximal_iff r ε _).mp (hg ⟨0, hl_pos⟩)
  obtain ⟨hprox_G, hattr_G, hrep_G⟩ := isREpsProximal_of_tits_criterion hε hεr
    h0_prox.finrank_repulsiveSubspace_add_one hdim
    (repulsiveHyperplane_def (g ⟨0, hl_pos⟩) ▸ hpred0 ▸ hsep ⟨0, hl_pos⟩) G_prod hmaps_G hlip_G
  refine ⟨⟨hprox_G, hattr_G, repulsiveHyperplane_def (g ⟨0, hl_pos⟩) ▸ hrep_G⟩, ?_⟩
  let y : ∀ k : ℕ, k ≤ l → ℙ ℝ V := fun k hk ↦ projAction (pref k hk) (attractivePt G_prod)
  have hy_ball : ∀ i : Fin l, y i.1 i.2.le ∈ Metric.ball (attractivePt (g (i - 1))) ε := fun i ↦ by
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · have hi : i = ⟨0, hl_pos⟩ := Fin.ext hi0; subst hi
      rw [hpred0]; simpa [y, pref] using hattr_G
    · rw [show i - 1 = ⟨i.1 - 1, by omega⟩ from hpred_pos hipos i.2]
      exact (hind i.1 hipos i.2.le).1 (hball_sub ⟨0, hl_pos⟩ (by rw [hpred0]; exact hattr_G))
  have hnorm_prod : ∀ k : ℕ, ∀ hk : k ≤ l, ‖(pref k hk) (attractivePt G_prod).unitRep‖ =
      ∏ j : Fin k, ‖(g ⟨j.1, lt_of_lt_of_le j.2 hk⟩ ^ n ⟨j.1, lt_of_lt_of_le j.2 hk⟩)
        (y j.1 (lt_of_lt_of_le j.2 hk).le).unitRep‖ := fun k hk ↦ by
    induction k with
    | zero => exact (attractivePt G_prod).norm_unitRep
    | succ k ih =>
      rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih (Nat.le_of_succ_le hk), hpref_succ k hk]
      set w := (pref k (Nat.le_of_succ_le hk)) (attractivePt G_prod).unitRep
      have hw0 : w ≠ 0 := map_zero (pref k (Nat.le_of_succ_le hk)).toLinearMap ▸
        (pref k (Nat.le_of_succ_le hk)).injective.ne (attractivePt G_prod).unitRep_ne_zero
      obtain ⟨ζ, hζ1, hζ⟩ := exists_unit_norm_smul_eq_unitRep _ (norm_inv_smul_self hw0)
        (show mk ℝ (‖w‖⁻¹ • w) _ = y k (Nat.le_of_succ_le hk) by
          rw [mk_smul_eq (inv_ne_zero (norm_ne_zero_iff.mpr hw0)) hw0]; dsimp only [y, w]
          rw [← projAction_mk (pref k (Nat.le_of_succ_le hk)) (attractivePt G_prod).unitRep_ne_zero,
            (attractivePt G_prod).mk_unitRep])
      have hw_eq : w = (ζ⁻¹ * ‖w‖) • (y k (Nat.le_of_succ_le hk)).unitRep := by
        rw [← hζ, smul_smul, smul_smul, show ζ⁻¹ * ‖w‖ * ζ * ‖w‖⁻¹ = 1 by
          field_simp [ne_zero_of_norm_eq_one hζ1, norm_ne_zero_iff.mpr hw0], one_smul]
      change ‖(g ⟨k, hk⟩ ^ n ⟨k, hk⟩) w‖ = _; conv_lhs => rw [hw_eq]
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, ← Real.norm_eq_abs, hζ1,
        inv_one, one_mul, abs_of_nonneg (norm_nonneg w), mul_comm]
  have hlead_eq : leadingEigenModulus G_prod =
      ∏ i : Fin l, ‖(g i ^ n i) (y i.1 i.2.le).unitRep‖ := by
    obtain ⟨-, -, hG_prox, -, -, -⟩ := (isREpsProximal_iff (2 * r) (2 * ε) G_prod).mp hprox_G
    obtain ⟨vpG, hvG1, αG, -, heigG, hmkG, hmodG, -, -, -⟩ := hG_prox.exists_decomp
    obtain ⟨ζ, hζ1, hζ⟩ := exists_unit_norm_smul_eq_unitRep (ne_zero_of_norm_eq_one hvG1) hvG1 hmkG
    have hnormG : ‖G_prod (attractivePt G_prod).unitRep‖ = leadingEigenModulus G_prod := by
      rw [← hζ, map_smul, heigG, smul_comm, norm_smul, norm_smul, Real.norm_eq_abs, hζ1, hvG1,
        hmodG]; ring
    exact hnormG ▸ hnorm_prod l (le_refl l)
  rw [hlead_eq, Real.log_prod fun i _ ↦ norm_ne_zero_iff.mpr
      (map_zero (g i ^ n i).toLinearMap ▸ (g i ^ n i).injective.ne (y i.1 i.2.le).unitRep_ne_zero),
    show proximalNuOne g = ∑ i : Fin l, Real.log (proximalAlphaAbs (g i) (g (i - 1))) by
      simp only [proximalNuOne, hprev], ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun i _ ↦
      benoist_step_log_bound hε hεr (hn i) (hg i) (hg (i - 1)) (hsep i) (hy_ball i)).trans_eq
      (by simp)

/-- Strong `(r, ε)`-Schottky sets of continuous linear automorphisms. -/
def IsStrongREpsSchottky [Nontrivial V] (r ε : ℝ) (S : Set (V ≃L[ℝ] V)) : Prop :=
  0 < ε ∧ ε ≤ r ∧ (∀ h ∈ S, IsREpsProximal r ε h) ∧
  (∀ h ∈ S, ∀ h' ∈ S, 6 * r ≤ Metric.infDist (attractivePt h) (repulsiveHyperplane h'))

/-- Unfolding equation for `Projectivization.IsStrongREpsSchottky`. -/
theorem isStrongREpsSchottky_def [Nontrivial V] (r ε : ℝ) (S : Set (V ≃L[ℝ] V)) :
    IsStrongREpsSchottky r ε S ↔ 0 < ε ∧ ε ≤ r ∧ (∀ h ∈ S, IsREpsProximal r ε h) ∧
      (∀ h ∈ S, ∀ h' ∈ S, 6 * r ≤ Metric.infDist (attractivePt h) (repulsiveHyperplane h')) := by
  rfl

/-- Characterization of `Projectivization.IsStrongREpsSchottky`. -/
@[simp, grind =]
theorem isStrongREpsSchottky_iff [Nontrivial V] (r ε : ℝ) (S : Set (V ≃L[ℝ] V)) :
    IsStrongREpsSchottky r ε S ↔ 0 < ε ∧ ε ≤ r ∧ (∀ h ∈ S, IsREpsProximal r ε h) ∧
      (∀ h ∈ S, ∀ h' ∈ S, 6 * r ≤ Metric.infDist (attractivePt h) (repulsiveHyperplane h')) := by
  rfl

/-- Positive witness: `diag(2, 1/2)` on `EuclideanSpace ℝ (Fin 2)` is proximal with `λ₁ = 2`. -/
theorem isProximal_diag_two_half :
    let g : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ({ toFun := fun v ↦ WithLp.toLp 2 ![2 * v 0, (1 / 2 : ℝ) * v 1]
         invFun := fun v ↦ WithLp.toLp 2 ![(1 / 2 : ℝ) * v 0, 2 * v 1]
         map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
         map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring
         left_inv := fun v ↦ by ext i; fin_cases i <;> simp
         right_inv := fun v ↦ by ext i; fin_cases i <;> simp } :
        EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).toContinuousLinearEquiv
    IsProximal g ∧ leadingEigenModulus g = 2 := by
  intro g
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀1 : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁1 : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have heig₀ : g e₀ = (2 : ℝ) • e₀ := by ext i; fin_cases i <;> simp [g, e₀]
  have heig₁ : g e₁ = (1 / 2 : ℝ) • e₁ := by ext i; fin_cases i <;> simp [g, e₁]
  have hcompl : IsCompl (ℝ ∙ e₀) (ℝ ∙ e₁) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]; constructor
    · rintro v ⟨h0, h1⟩; obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp h0
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp h1
      simp [show a = 0 by
        simpa [e₀, e₁] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hb.symm]
    · intro v _; rw [show v = v 0 • e₀ + v 1 • e₁ by ext i; fin_cases i <;> simp [e₀, e₁]]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hinv : (ℝ ∙ e₁).map g.toLinearMap ≤ ℝ ∙ e₁ := by
    rintro _ ⟨_, hv, rfl⟩; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [show g.toLinearMap (c • e₁) = (c * (1 / 2)) • e₁ by
      change g (c • e₁) = _; rw [map_smul, heig₁, smul_smul]]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  let E2 := EuclideanSpace ℝ (Fin 2)
  have htend : Filter.Tendsto (fun n : ℕ ↦
      ‖((g ^ n : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2).comp (ℝ ∙ e₁).subtypeL‖ / |(2 : ℝ)| ^ n)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1))
    have hop : ‖((g ^ n : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2).comp (ℝ ∙ e₁).subtypeL‖ ≤ (1 / 2 : ℝ) ^ n :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ⟨v, hv⟩ ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
        change ‖(g ^ n) (c • e₁)‖ ≤ (1 / 2 : ℝ) ^ n * ‖c • e₁‖
        rw [map_smul, pow_apply_eigen g heig₁ n, smul_comm, norm_smul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity), he₁1, mul_one]
    exact (div_le_div_of_nonneg_right hop (by positivity)).trans_eq
      (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), ← div_pow]; norm_num)
  obtain ⟨hprox, -, -, hlead⟩ := IsProximal.invariants_eq he₀1 (by norm_num) heig₀ hcompl hinv htend
  exact ⟨hprox, by simpa using hlead⟩

/-- Negative witness: the identity automorphism on `EuclideanSpace ℝ (Fin 2)` is not proximal. -/
theorem not_isProximal_one_finTwo :
    ¬ IsProximal (1 : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  intro h; obtain ⟨vp, α, W, hv1, -, heig, hcompl, -, htend⟩ := (isProximal_def _).mp h
  have hα : α = 1 := sub_eq_zero.mp ((smul_eq_zero.mp (by
    rw [sub_smul, one_smul, ← heig]; exact sub_self vp)).resolve_right (ne_zero_of_norm_eq_one hv1))
  have hWne : W ≠ ⊥ := fun hbot ↦ by
    have h1 := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [hbot, finrank_bot, finrank_span_singleton (ne_zero_of_norm_eq_one hv1),
      finrank_euclideanSpace_fin] at h1; omega
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
  have hge : (1 : ℝ) ≤ 0 := ge_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ by
    have hop := norm_apply_le_opNorm_subtypeL
      ((((1 : E2 ≃L[ℝ] E2) ^ n : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2)) hwW
    rw [show (((1 : E2 ≃L[ℝ] E2) ^ n : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2) w = w by simp] at hop
    have h1 : (1 : ℝ) ≤
        ‖(((1 : E2 ≃L[ℝ] E2) ^ n : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2).comp W.subtypeL‖ := by
      nlinarith [norm_pos_iff.mpr hw0]
    simpa [hα] using h1)
  linarith

end BenoistProduct

end Projectivization
