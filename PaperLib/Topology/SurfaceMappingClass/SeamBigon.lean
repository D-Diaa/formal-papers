module

public import PaperLib.LowDimTopology.MappingClassGroup.SeamInnermostBigon

import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.FilledHull

/-!
# Step B: Innermost-Bigon Elimination for Transverse Orthogeodesic Seams

This module completes **Step B** of the orthogeodesic seam straightening pipeline:

- `TauCeti.UpperHalfPlane.exists_equivariant_isotopy_no_seamCrossings`: given a discrete
  subgroup `G ≤ PSL(2, ℝ)`, a `G`-invariant collar extension `P_ext ⊆ ℍ` whose Klein interior is
  convex, a closed `G`-invariant escaping obstacle `M ⊆ ℍ`, a seam axis `m` with `G`-disjoint
  extended seam `m̂ = seamArc m (-w₀) (L_m + w₀)` disjoint from `M`, and a transverse seam map
  `f : ℍ ≃ₜ ℍ` satisfying `IsTransverseSeamMap G P_ext M m L_m w₀ η f`, constructs a
  `G`-equivariant ambient isotopy `Φ` fixing `(interior P_ext)ᶜ`, `M`, and the outer stubs
  pointwise such that `f' = f.trans Φ.finalHomeomorph` still satisfies `IsTransverseSeamMap` and
  has `seamCrossings G m L_m w₀ η f' = ∅`.
-/

public section

noncomputable section

open Filter Function Metric Set Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TauCeti.UpperHalfPlane

/-! ### 1. Vertical-Coordinate Planar Bigon Push Helpers -/

section SeamBigonPushHelpers

private lemma strictMonoOn_Icc_of_injOn {φ : ℝ → ℝ} {u v : ℝ}
    (hcont : ContinuousOn φ (Icc u v)) (hinj : Set.InjOn φ (Icc u v))
    {p q : ℝ} (hp : p ∈ Icc u v) (hq : q ∈ Icc u v) (hpq : p < q) (hφpq : φ p < φ q) :
    StrictMonoOn φ (Icc u v) := by
  intro x hx y hy hxy
  by_contra hge; push Not at hge
  set ψ : ℝ → ℝ := fun s ↦ φ ((1 - s) * q + s * y) - φ ((1 - s) * p + s * x)
  have hcont_ψ : ContinuousOn ψ (Icc 0 1) := by
    refine (hcont.comp (by fun_prop) fun s hs ↦ ⟨?_, ?_⟩).sub
      (hcont.comp (by fun_prop) fun s hs ↦ ⟨?_, ?_⟩)
    · nlinarith [hs.1, hs.2, hq.1, hy.1]
    · nlinarith [hs.1, hs.2, hq.2, hy.2]
    · nlinarith [hs.1, hs.2, hp.1, hx.1]
    · nlinarith [hs.1, hs.2, hp.2, hx.2]
  have hψ0 : 0 < ψ 0 := by simp [ψ]; linarith
  have hψ1 : ψ 1 ≤ 0 := by simp [ψ]; linarith
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le_one hcont_ψ ⟨hψ1, hψ0.le⟩
  have heq : (1 - s) * p + s * x = (1 - s) * q + s * y := hinj
    ⟨by nlinarith [hs.1, hs.2, hp.1, hx.1], by nlinarith [hs.1, hs.2, hp.2, hx.2]⟩
    ⟨by nlinarith [hs.1, hs.2, hq.1, hy.1], by nlinarith [hs.1, hs.2, hq.2, hy.2]⟩
    (sub_eq_zero.mp hs0).symm
  have hlt : (1 - s) * p + s * x < (1 - s) * q + s * y := by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simpa using hpq
    · nlinarith [hs.2, hpq, hxy]
  linarith

private lemma strictAntiOn_Icc_of_injOn {φ : ℝ → ℝ} {u v : ℝ}
    (hcont : ContinuousOn φ (Icc u v)) (hinj : Set.InjOn φ (Icc u v))
    {p q : ℝ} (hp : p ∈ Icc u v) (hq : q ∈ Icc u v) (hpq : p < q) (hφpq : φ q < φ p) :
    StrictAntiOn φ (Icc u v) := by
  have hm := strictMonoOn_Icc_of_injOn (φ := fun t ↦ -φ t) hcont.neg
    (fun x hx y hy h ↦ hinj hx hy (neg_inj.mp h)) hp hq hpq (neg_lt_neg hφpq)
  exact fun x hx y hy hxy ↦ neg_lt_neg_iff.mp (hm hx hy hxy)

private lemma mem_segment_re_eq {u v w : ℂ} (hw : w ∈ segment ℝ u v) (huv : u.re ≠ v.re) :
    w = u + ((w.re - u.re) / (v.re - u.re)) • (v - u) := by
  obtain ⟨s, -, hsEq⟩ := segment_eq_image' ℝ u v ▸ hw
  dsimp only at hsEq
  have hre : w.re = u.re + s * (v.re - u.re) := by
    rw [← hsEq]; simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hs : s = (w.re - u.re) / (v.re - u.re) :=
    eq_div_of_mul_eq (sub_ne_zero.mpr huv.symm) (by linarith)
  calc w = u + s • (v - u) := hsEq.symm
    _ = u + ((w.re - u.re) / (v.re - u.re)) • (v - u) := by rw [hs]

private lemma mem_segment_between_of_re {u v x y z : ℂ} {ε : ℝ} (hε : 0 < ε) (huv : u.re ≠ v.re)
    (hx : x ∈ segment ℝ u v) (hy : y ∈ segment ℝ u v) (hz : z ∈ segment ℝ u v)
    (hxre : x.re = -ε) (hyre : y.re = 0) (hzlo : -ε ≤ z.re) (hzhi : z.re ≤ 0) :
    z ∈ segment ℝ x y := by
  rw [segment_eq_image']
  refine ⟨(z.re + ε) / ε, ⟨div_nonneg (by linarith) hε.le,
    (div_le_one hε).mpr (by linarith)⟩, ?_⟩
  dsimp only
  have h1 := mem_segment_re_eq hx huv
  have h2 := mem_segment_re_eq hy huv
  have h3 := mem_segment_re_eq hz huv
  rw [hxre] at h1; rw [hyre] at h2
  have hne : ((v.re : ℂ) - u.re) ≠ 0 := by
    rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr huv.symm)
  have hεℂ : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  calc x + ((z.re + ε) / ε) • (y - x)
      = (u + ((-ε - u.re) / (v.re - u.re)) • (v - u)) +
          ((z.re + ε) / ε) • ((u + ((0 - u.re) / (v.re - u.re)) • (v - u)) -
            (u + ((-ε - u.re) / (v.re - u.re)) • (v - u))) := by rw [← h1, ← h2]
    _ = u + ((z.re - u.re) / (v.re - u.re)) • (v - u) := by
        simp only [Complex.real_smul]; push_cast; field_simp [hne, hεℂ]; ring
    _ = z := h3.symm

private lemma exists_local_stub_ball_unit {γ_c : ℝ → ℂ} (hγc_cont : Continuous γ_c)
    (hγc_clamp : ∀ t : ℝ, γ_c (clampUnit t : ℝ) = γ_c t)
    {u v : ℂ} {U : Set ℂ} (hU : IsOpen U) {t_ep t_0 lo hi r_loc ε : ℝ}
    (hr_loc : 0 < r_loc) (hε : 0 < ε) (hdist : dist (γ_c t_ep) (γ_c t_0) < r_loc / 2)
    (hep_U : γ_c t_ep ∈ U) (hre_ep : (γ_c t_ep).re = -ε) (hre_0 : (γ_c t_0).re = 0)
    (hseg_ep : γ_c t_ep ∈ segment ℝ u v) (hseg_0 : γ_c t_0 ∈ segment ℝ u v)
    (hloc : ball (γ_c t_0) r_loc ∩ Set.range γ_c = ball (γ_c t_0) r_loc ∩ segment ℝ u v)
    {S_sub S_rest : Set ℝ} (hS_cpt : IsCompact S_rest) (hS_ne : S_rest.Nonempty)
    (hep_not_rest : γ_c t_ep ∉ γ_c '' S_rest)
    (hseg_in : ∀ t ∈ S_sub, t ∉ S_rest → γ_c t ∈ segment ℝ (γ_c t_ep) (γ_c t_0))
    (hU_out : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo lo hi → γ_c t ∉ U)
    (hre_out : ∀ t ∈ Ioo lo hi, t ∉ S_sub → (γ_c t).re < -ε) :
    ∃ r₁ > (0 : ℝ),
      ball (γ_c t_ep) r₁ ∩ (γ_c '' S_sub) =
        ball (γ_c t_ep) r₁ ∩ segment ℝ (γ_c t_ep) (γ_c t_0) := by
  obtain ⟨rU, hrU, hrU_sub⟩ := Metric.isOpen_iff.mp hU (γ_c t_ep) hep_U
  have hr_rest : 0 < Metric.infDist (γ_c t_ep) (γ_c '' S_rest) :=
    ((hS_cpt.image hγc_cont).isClosed.notMem_iff_infDist_pos (hS_ne.image γ_c)).mp hep_not_rest
  set r₁ := min (min (r_loc / 2) rU) (Metric.infDist (γ_c t_ep) (γ_c '' S_rest))
  refine ⟨r₁, lt_min (lt_min (half_pos hr_loc) hrU) hr_rest, ?_⟩
  ext w; simp only [mem_inter_iff]; constructor
  · rintro ⟨hwB, ⟨t, ht, rfl⟩⟩
    have hnot : t ∉ S_rest := fun htR ↦ by
      have h1 := Metric.infDist_le_dist_of_mem (x := γ_c t_ep)
        (show γ_c t ∈ γ_c '' S_rest from ⟨t, htR, rfl⟩)
      have h2 : dist (γ_c t) (γ_c t_ep) < Metric.infDist (γ_c t_ep) (γ_c '' S_rest) :=
        lt_of_lt_of_le (mem_ball.mp hwB) (min_le_right _ _)
      rw [dist_comm] at h2; linarith
    exact ⟨hwB, hseg_in t ht hnot⟩
  · rintro ⟨hwB, hwS⟩
    have hw_loc : w ∈ ball (γ_c t_0) r_loc := by
      rw [mem_ball] at hwB ⊢
      have h1 : r₁ ≤ r_loc / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith [dist_triangle w (γ_c t_ep) (γ_c t_0)]
    have hw_uv : w ∈ segment ℝ u v := (convex_segment u v).segment_subset hseg_ep hseg_0 hwS
    obtain ⟨t_raw, rfl⟩ := ((Set.ext_iff.mp hloc w).mpr ⟨hw_loc, hw_uv⟩).2
    set t : ℝ := (clampUnit t_raw : ℝ)
    have ht_eq : γ_c t = γ_c t_raw := hγc_clamp t_raw
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := (clampUnit t_raw).2
    have ht_U : t ∈ Ioo lo hi := by_contra fun hnot ↦
      hU_out t ht_Icc hnot (ht_eq ▸ hrU_sub
        (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hwB))
    have hre_ge : -ε ≤ (γ_c t).re := by
      obtain ⟨s, hs, hsEq⟩ := segment_eq_image ℝ (γ_c t_ep) (γ_c t_0) ▸ hwS
      have hre_s : ((1 - s) • γ_c t_ep + s • γ_c t_0).re = (1 - s) * (-ε) + s * 0 := by
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, hre_ep, hre_0]
      rw [ht_eq, ← hsEq, hre_s]; nlinarith [hs.1, hs.2]
    have ht_sub : t ∈ S_sub := by_contra fun hnot ↦ by linarith [hre_out t ht_U hnot]
    exact ⟨hwB, t, ht_sub, ht_eq⟩

private lemma exists_bigon_push_of_endpoints_unit {γ_c : ℝ → ℂ} (hγc_cont : Continuous γ_c)
    (hγc_inj : Set.InjOn γ_c (Icc (0 : ℝ) 1)) {U : Set ℂ} (hU : IsOpen U)
    {a b δ₁ ε a' b' r₁ r₂ : ℝ}
    (hε : 0 < ε) (hlo_pos : 0 < a - δ₁) (ha'_gt : a - δ₁ < a') (ha'_lt : a' < a) (hab : a < b)
    (hb'_gt : b < b') (hb'_lt : b' < b + δ₁) (hhi_lt : b + δ₁ < 1)
    (hre_a : (γ_c a).re = 0) (hre_b : (γ_c b).re = 0)
    (hre_a' : (γ_c a').re = -ε) (hre_b' : (γ_c b').re = -ε)
    (him_ne' : (γ_c a').im ≠ (γ_c b').im)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hloc₁ : ball (γ_c a') r₁ ∩ (γ_c '' Icc a' b') =
      ball (γ_c a') r₁ ∩ segment ℝ (γ_c a') (γ_c a))
    (hloc₂ : ball (γ_c b') r₂ ∩ (γ_c '' Icc a' b') =
      ball (γ_c b') r₂ ∩ segment ℝ (γ_c b') (γ_c b))
    (hBD_sub_U : TauCeti.filledHull (γ_c '' Icc a' b' ∪ segment ℝ (γ_c a') (γ_c b')) ⊆ U)
    (hre_open_ab' : ∀ t ∈ Ioo a' b', -ε < (γ_c t).re)
    (hre_out_Icc : ∀ t ∈ Ioo (a - δ₁) (b + δ₁), t ∉ Icc a' b' → (γ_c t).re < -ε)
    (hU_out : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo (a - δ₁) (b + δ₁) → γ_c t ∉ U) :
    ∃ (a' b' : ℝ) (J_big : Set ℂ) (_ : TauCeti.IsJordanCurve J_big)
      (Φ_J : TauCeti.AmbientIsotopy (TauCeti.filledHull J_big)),
      a - δ₁ < a' ∧ a' < a ∧ b < b' ∧ b' < b + δ₁ ∧
      TauCeti.filledHull J_big ⊆ U ∧
      (∀ t ∈ Icc a' b', γ_c t ∈ TauCeti.filledHull J_big) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc a' b' → γ_c t ∉ TauCeti.filledHull J_big) ∧
      (∀ s : I, ∀ u : TauCeti.filledHull J_big, (u : ℂ) ∈ J_big →
        Φ_J.toContinuousMap (s, u) = u) ∧
      (∀ t ∈ Icc a' b', ∀ ht : γ_c t ∈ TauCeti.filledHull J_big,
        (Φ_J.finalHomeomorph ⟨γ_c t, ht⟩ : ℂ).re < 0) := by
  have hab'_lt : a' < b' := ha'_lt.trans (hab.trans hb'_gt)
  have hIcc_sub : Icc a' b' ⊆ Icc (0 : ℝ) 1 := fun _ hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hfinish {y₁ y₂ : ℝ} (hy : y₁ < y₂) (β : Path (⟨0 - ε, y₁⟩ : ℂ) ⟨0 - ε, y₂⟩)
      (hβi : Injective β) (hβ_rng : Set.range β = γ_c '' Icc a' b')
      (hβ_right : ∀ s ∈ Ioo (0 : I) 1, 0 - ε < (β s).re)
      (hseg_eq : segment ℝ (⟨0 - ε, y₁⟩ : ℂ) ⟨0 - ε, y₂⟩ = segment ℝ (γ_c a') (γ_c b'))
      {q₁ q₂ : ℂ} {r₁' r₂' : ℝ} (hr₁' : 0 < r₁') (hr₂' : 0 < r₂')
      (hq₁ : 0 - ε < q₁.re) (hq₂ : 0 - ε < q₂.re)
      (hl₁ : ball (⟨0 - ε, y₁⟩ : ℂ) r₁' ∩ Set.range β =
        ball (⟨0 - ε, y₁⟩ : ℂ) r₁' ∩ segment ℝ (⟨0 - ε, y₁⟩ : ℂ) q₁)
      (hl₂ : ball (⟨0 - ε, y₂⟩ : ℂ) r₂' ∩ Set.range β =
        ball (⟨0 - ε, y₂⟩ : ℂ) r₂' ∩ segment ℝ (⟨0 - ε, y₂⟩ : ℂ) q₂) :
      ∃ (a' b' : ℝ) (J_big : Set ℂ) (_ : TauCeti.IsJordanCurve J_big)
        (Φ_J : TauCeti.AmbientIsotopy (TauCeti.filledHull J_big)),
        a - δ₁ < a' ∧ a' < a ∧ b < b' ∧ b' < b + δ₁ ∧
        TauCeti.filledHull J_big ⊆ U ∧
        (∀ t ∈ Icc a' b', γ_c t ∈ TauCeti.filledHull J_big) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc a' b' → γ_c t ∉ TauCeti.filledHull J_big) ∧
        (∀ s : I, ∀ u : TauCeti.filledHull J_big, (u : ℂ) ∈ J_big →
          Φ_J.toContinuousMap (s, u) = u) ∧
        (∀ t ∈ Icc a' b', ∀ ht : γ_c t ∈ TauCeti.filledHull J_big,
          (Φ_J.finalHomeomorph ⟨γ_c t, ht⟩ : ℂ).re < 0) := by
    obtain ⟨J_big, hJ_big, γ_rep, Φ_J, hJ_U, hJ_ge, -, -, hβ_in, -, -, hΦ_fix, hΦ_β, hγ_lt⟩ :=
      TauCeti.exists_ambientIsotopy_bigon_push (x₀ := 0) hε hy β hβi hβ_right hr₁' hr₂' hq₁ hq₂
        hl₁ hl₂ hU (by rw [hβ_rng, hseg_eq]; exact hBD_sub_U)
    refine ⟨a', b', J_big, hJ_big, Φ_J, ha'_gt, ha'_lt, hb'_gt, hb'_lt, hJ_U,
      fun t ht ↦ hβ_in (hβ_rng.symm ▸ ⟨t, ht, rfl⟩),
      fun t htI ht hmem ↦ ?_, hΦ_fix, fun t ht htJ ↦ ?_⟩
    · by_cases htU : t ∈ Ioo (a - δ₁) (b + δ₁)
      · linarith [hre_out_Icc t htU ht, hJ_ge _ hmem]
      · exact hU_out t htI htU (hJ_U hmem)
    · obtain ⟨s, hsEq⟩ : γ_c t ∈ Set.range β := hβ_rng.symm ▸ ⟨t, ht, rfl⟩
      have h1 := hΦ_β s (hsEq ▸ htJ)
      have hsub : (⟨γ_c t, htJ⟩ : TauCeti.filledHull J_big) = ⟨β s, hsEq ▸ htJ⟩ :=
        Subtype.ext hsEq.symm
      rw [hsub, h1]; exact (hγ_lt s).2
  have ha'_eq : (⟨0 - ε, (γ_c a').im⟩ : ℂ) = γ_c a' := Complex.ext (by simp [hre_a']) rfl
  have hb'_eq : (⟨0 - ε, (γ_c b').im⟩ : ℂ) = γ_c b' := Complex.ext (by simp [hre_b']) rfl
  rcases lt_or_gt_of_ne him_ne' with hy | hy
  · let β : Path (⟨0 - ε, (γ_c a').im⟩ : ℂ) ⟨0 - ε, (γ_c b').im⟩ :=
      { toFun := fun s ↦ γ_c ((1 - (s : ℝ)) * a' + (s : ℝ) * b')
        continuous_toFun := hγc_cont.comp (by fun_prop)
        source' := by
          simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]; exact ha'_eq.symm
        target' := by
          simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]; exact hb'_eq.symm }
    have hβ_rng : Set.range β = γ_c '' Icc a' b' := by
      ext w; simp only [mem_range, mem_image, β, Path.coe_mk_mk]; constructor
      · rintro ⟨s, rfl⟩
        exact ⟨_, ⟨by nlinarith [s.2.1, s.2.2], by nlinarith [s.2.1, s.2.2]⟩, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        refine ⟨⟨(t - a') / (b' - a'), div_nonneg (by linarith [ht.1]) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith [ht.2])⟩, ?_⟩
        congr 1; field_simp [(sub_pos.mpr hab'_lt).ne']; ring
    exact hfinish (q₁ := γ_c a) (q₂ := γ_c b) hy β
      (fun s t hst ↦ Subtype.ext <| by
        have h1 := hγc_inj
          (hIcc_sub ⟨by nlinarith [s.2.1, s.2.2], by nlinarith [s.2.1, s.2.2]⟩)
          (hIcc_sub ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩) hst
        nlinarith [hab'_lt]) hβ_rng
      (fun s hs ↦ by
        dsimp only [β, Path.coe_mk_mk]; rw [zero_sub]
        have hs1 : (0 : ℝ) < s := hs.1; have hs2 : (s : ℝ) < 1 := hs.2
        exact hre_open_ab' _ ⟨by nlinarith [hab'_lt], by nlinarith [hab'_lt]⟩)
      (by rw [ha'_eq, hb'_eq]) hr₁ hr₂ (by linarith [hre_a]) (by linarith [hre_b])
      (by rw [hβ_rng, ha'_eq]; exact hloc₁) (by rw [hβ_rng, hb'_eq]; exact hloc₂)
  · let β : Path (⟨0 - ε, (γ_c b').im⟩ : ℂ) ⟨0 - ε, (γ_c a').im⟩ :=
      { toFun := fun s ↦ γ_c ((1 - (s : ℝ)) * b' + (s : ℝ) * a')
        continuous_toFun := hγc_cont.comp (by fun_prop)
        source' := by
          simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]; exact hb'_eq.symm
        target' := by
          simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]; exact ha'_eq.symm }
    have hβ_rng : Set.range β = γ_c '' Icc a' b' := by
      ext w; simp only [mem_range, mem_image, β, Path.coe_mk_mk]; constructor
      · rintro ⟨s, rfl⟩
        exact ⟨_, ⟨by nlinarith [s.2.1, s.2.2], by nlinarith [s.2.1, s.2.2]⟩, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        refine ⟨⟨(b' - t) / (b' - a'), div_nonneg (by linarith [ht.2]) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith [ht.1])⟩, ?_⟩
        congr 1; field_simp [(sub_pos.mpr hab'_lt).ne']; ring
    exact hfinish (q₁ := γ_c b) (q₂ := γ_c a) hy β
      (fun s t hst ↦ Subtype.ext <| by
        have h1 := hγc_inj
          (hIcc_sub ⟨by nlinarith [s.2.1, s.2.2], by nlinarith [s.2.1, s.2.2]⟩)
          (hIcc_sub ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩) hst
        nlinarith [hab'_lt]) hβ_rng
      (fun s hs ↦ by
        dsimp only [β, Path.coe_mk_mk]; rw [zero_sub]
        have hs1 : (0 : ℝ) < s := hs.1; have hs2 : (s : ℝ) < 1 := hs.2
        exact hre_open_ab' _ ⟨by nlinarith [hab'_lt], by nlinarith [hab'_lt]⟩)
      (by rw [hb'_eq, ha'_eq, segment_symm]) hr₂ hr₁ (by linarith [hre_b]) (by linarith [hre_a])
      (by rw [hβ_rng, hb'_eq]; exact hloc₂) (by rw [hβ_rng, ha'_eq]; exact hloc₁)

private lemma exists_seam_bigon_push_in_vertical_coords {G : Subgroup PSL(2, ℝ)}
    {P_ext M : Set ℍ} (hP_convex : Convex ℝ (kleinVal '' interior P_ext))
    (hM_inv : ∀ g : G, g • M = M)
    (hM_escape : ∀ z ∈ M, ∃ C : Set ℍ, IsConnected C ∧ C ⊆ M ∧ z ∈ C ∧
      (C ∩ (interior P_ext)ᶜ).Nonempty)
    {m : PSL(2, ℝ)} {L_m w₀ η : ℝ} (hL : 0 < L_m) (hη : 0 < η) (hηw : η < w₀)
    (hm_in : geodesicLine m '' Ioo (-w₀) (L_m + w₀) ⊆ interior P_ext)
    (hM_disj : Disjoint M (seamArc m (-w₀) (L_m + w₀)))
    {f : ℍ ≃ₜ ℍ} (hf : IsTransverseSeamMap G P_ext M m L_m w₀ η f)
    {g₀ : G} {t₁ t₂ : I} {flip : Bool}
    (hB : IsSeamWeakBigon G m L_m w₀ η f g₀ t₁ t₂)
    (hT_open : ∀ t ∈ Ioo t₁ t₂,
      0 < (chordToVertical ((g₀ : PSL(2, ℝ)) * m) flip
        (kleinVal (f (seamParam m (-η) (L_m + η) t)))).re)
    {u_a v_a u_b v_b : ℂ} {r_a r_b δ₁ : ℝ}
    (hr_a : 0 < r_a) (hr_b : 0 < r_b) (hδ₁ : 0 < δ₁)
    (hlo_pos : 0 < (t₁ : ℝ) - δ₁) (hhi_lt : (t₂ : ℝ) + δ₁ < 1)
    (hδ₁_ab : δ₁ < ((t₂ : ℝ) - (t₁ : ℝ)) / 2)
    (hu_a : u_a.re < 0) (hv_a : 0 < v_a.re) (hu_b : u_b.re < 0) (hv_b : 0 < v_b.re)
    (hloc_a : ball (chordToVertical ((g₀ : PSL(2, ℝ)) * m) flip
        (kleinVal (f (seamParam m (-η) (L_m + η) t₁)))) r_a ∩
        Set.range (fun t : I ↦ chordToVertical ((g₀ : PSL(2, ℝ)) * m) flip
          (kleinVal (f (seamParam m (-η) (L_m + η) t)))) =
      ball (chordToVertical ((g₀ : PSL(2, ℝ)) * m) flip
        (kleinVal (f (seamParam m (-η) (L_m + η) t₁)))) r_a ∩ segment ℝ u_a v_a)
    (hloc_b : ball (chordToVertical ((g₀ : PSL(2, ℝ)) * m) flip
        (kleinVal (f (seamParam m (-η) (L_m + η) t₂)))) r_b ∩
        Set.range (fun t : I ↦ chordToVertical ((g₀ : PSL(2, ℝ)) * m) flip
          (kleinVal (f (seamParam m (-η) (L_m + η) t)))) =
      ball (chordToVertical ((g₀ : PSL(2, ℝ)) * m) flip
        (kleinVal (f (seamParam m (-η) (L_m + η) t₂)))) r_b ∩ segment ℝ u_b v_b)
    (himg_a : ∀ t : I, (t : ℝ) ∈ Icc ((t₁ : ℝ) - δ₁) ((t₁ : ℝ) + δ₁) →
      chordToVertical ((g₀ : PSL(2, ℝ)) * m) flip
        (kleinVal (f (seamParam m (-η) (L_m + η) t))) ∈
        ball (chordToVertical ((g₀ : PSL(2, ℝ)) * m) flip
          (kleinVal (f (seamParam m (-η) (L_m + η) t₁)))) r_a)
    (himg_b : ∀ t : I, (t : ℝ) ∈ Icc ((t₂ : ℝ) - δ₁) ((t₂ : ℝ) + δ₁) →
      chordToVertical ((g₀ : PSL(2, ℝ)) * m) flip
        (kleinVal (f (seamParam m (-η) (L_m + η) t))) ∈
        ball (chordToVertical ((g₀ : PSL(2, ℝ)) * m) flip
          (kleinVal (f (seamParam m (-η) (L_m + η) t₂)))) r_b)
    {U : Set ℂ} (hU : IsOpen U)
    (hD_U : chordToVertical ((g₀ : PSL(2, ℝ)) * m) flip '' seamBigonDisk m L_m η f t₁ t₂ ⊆ U)
    (hU_out : ∀ t : I, (t : ℝ) ∉ Ioo ((t₁ : ℝ) - δ₁) ((t₂ : ℝ) + δ₁) →
      chordToVertical ((g₀ : PSL(2, ℝ)) * m) flip
        (kleinVal (f (seamParam m (-η) (L_m + η) t))) ∉ U) :
    ∃ (a' b' : ℝ) (J_big : Set ℂ) (_ : TauCeti.IsJordanCurve J_big)
      (Φ_J : TauCeti.AmbientIsotopy (TauCeti.filledHull J_big)),
      (t₁ : ℝ) - δ₁ < a' ∧ a' < (t₁ : ℝ) ∧ (t₂ : ℝ) < b' ∧ b' < (t₂ : ℝ) + δ₁ ∧
      TauCeti.filledHull J_big ⊆ U ∧
      (∀ t : I, (t : ℝ) ∈ Icc a' b' → chordToVertical ((g₀ : PSL(2, ℝ)) * m) flip
        (kleinVal (f (seamParam m (-η) (L_m + η) t))) ∈ TauCeti.filledHull J_big) ∧
      (∀ t : I, (t : ℝ) ∉ Icc a' b' → chordToVertical ((g₀ : PSL(2, ℝ)) * m) flip
        (kleinVal (f (seamParam m (-η) (L_m + η) t))) ∉ TauCeti.filledHull J_big) ∧
      (∀ s : I, ∀ u : TauCeti.filledHull J_big, (u : ℂ) ∈ J_big →
        Φ_J.toContinuousMap (s, u) = u) ∧
      (∀ t : I, (t : ℝ) ∈ Icc a' b' →
        ∀ ht : chordToVertical ((g₀ : PSL(2, ℝ)) * m) flip
          (kleinVal (f (seamParam m (-η) (L_m + η) t))) ∈ TauCeti.filledHull J_big,
        (Φ_J.finalHomeomorph ⟨chordToVertical ((g₀ : PSL(2, ℝ)) * m) flip
          (kleinVal (f (seamParam m (-η) (L_m + η) t))), ht⟩ : ℂ).re < 0) := by
  classical
  set k₀ : PSL(2, ℝ) := (g₀ : PSL(2, ℝ)) * m
  set T : ℂ ≃ₜ ℂ := chordToVertical k₀ flip
  set a : ℝ := (t₁ : ℝ); set b : ℝ := (t₂ : ℝ)
  set α : I → ℍ := fun t ↦ f (seamParam m (-η) (L_m + η) t)
  set γ_c : ℝ → ℂ := fun t ↦ T (kleinVal (α (clampUnit t)))
  have hγc_cont : Continuous γ_c :=
    T.continuous.comp ((continuous_kleinVal_seamArc m L_m η f).comp continuous_clampUnit)
  have hγc_clamp : ∀ t : ℝ, γ_c (clampUnit t : ℝ) = γ_c t := fun t ↦ by
    simp only [γ_c, clampUnit_coe]
  have hγc_inj : Set.InjOn γ_c (Icc (0 : ℝ) 1) := fun s hs t ht hst ↦ by
    have h1 := injective_kleinVal_seamArc m hL hη f (T.injective hst)
    have h2 := congrArg Subtype.val h1
    rwa [clampUnit_of_mem hs, clampUnit_of_mem ht] at h2
  have hrange_eq : Set.range γ_c = Set.range (fun t : I ↦ T (kleinVal (α t))) := by
    ext w; simp only [mem_range, γ_c]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨clampUnit t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨(t : ℝ), by simpa using ht⟩⟩
  have hloc_a' : ball (γ_c a) r_a ∩ Set.range γ_c = ball (γ_c a) r_a ∩ segment ℝ u_a v_a := by
    simpa only [γ_c, a, clampUnit_coe, hrange_eq] using hloc_a
  have hloc_b' : ball (γ_c b) r_b ∩ Set.range γ_c = ball (γ_c b) r_b ∩ segment ℝ u_b v_b := by
    simpa only [γ_c, b, clampUnit_coe, hrange_eq] using hloc_b
  obtain ⟨hJ, -, -, -, -⟩ :=
    seamBigon_jordan_and_compact hP_convex hM_inv hM_escape hL hη hηw hm_in hM_disj hf hB
  rcases (isSeamWeakBigon_def ..).mp hB with ⟨-, ht12, -, ht1m, ht2m, -⟩
  have hab : a < b := ht12
  have hT_zero (z : ℍ) (hz : z ∈ g₀ • seamArc m (-w₀) (L_m + w₀)) : (T (kleinVal z)).re = 0 := by
    rw [chordToVertical_re]
    have hL_z : z ∈ Set.range (geodesicLine k₀) := by
      rw [← smul_geodesicLine_range]; obtain ⟨y, hy, hyEq⟩ := hz; dsimp only at hyEq
      rw [seamArc_def] at hy; obtain ⟨s, -, rfl⟩ := hy; exact ⟨geodesicLine m s, ⟨s, rfl⟩, hyEq⟩
    rw [(mem_range_geodesicLine_iff_cross2_kleinVal k₀ z).mp hL_z, mul_zero]
  have hre_a : (γ_c a).re = 0 := by simpa [γ_c, a] using hT_zero (α t₁) ht1m
  have hre_b : (γ_c b).re = 0 := by simpa [γ_c, b] using hT_zero (α t₂) ht2m
  have him_ne : (γ_c a).im ≠ (γ_c b).im := fun h ↦
    hab.ne (hγc_inj t₁.2 t₂.2 (Complex.ext (hre_a.trans hre_b.symm) h))
  have hIcc_a_sub : Icc (a - δ₁) (a + δ₁) ⊆ Icc (0 : ℝ) 1 := fun _ ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIcc_b_sub : Icc (b - δ₁) (b + δ₁) ⊆ Icc (0 : ℝ) 1 := fun _ ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hseg_a (t : ℝ) (ht : t ∈ Icc (a - δ₁) (a + δ₁)) : γ_c t ∈ segment ℝ u_a v_a := by
    have hmem : γ_c t ∈ ball (γ_c a) r_a := by
      have h1 := himg_a (clampUnit t) (by rw [clampUnit_of_mem (hIcc_a_sub ht)]; exact ht)
      simpa [γ_c, a] using h1
    exact ((Set.ext_iff.mp hloc_a' (γ_c t)).mp ⟨hmem, ⟨t, rfl⟩⟩).2
  have hseg_b (t : ℝ) (ht : t ∈ Icc (b - δ₁) (b + δ₁)) : γ_c t ∈ segment ℝ u_b v_b := by
    have hmem : γ_c t ∈ ball (γ_c b) r_b := by
      have h1 := himg_b (clampUnit t) (by rw [clampUnit_of_mem (hIcc_b_sub ht)]; exact ht)
      simpa [γ_c, b] using h1
    exact ((Set.ext_iff.mp hloc_b' (γ_c t)).mp ⟨hmem, ⟨t, rfl⟩⟩).2
  have hT_open_real : ∀ t ∈ Ioo a b, 0 < (γ_c t).re := fun t ht ↦ by
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmem : clampUnit t ∈ Ioo t₁ t₂ :=
      ⟨Subtype.mk_lt_mk.mpr (by
         change (t₁ : ℝ) < (clampUnit t : ℝ); rw [clampUnit_of_mem htI]; exact ht.1),
       Subtype.mk_lt_mk.mpr (by
         change (clampUnit t : ℝ) < (t₂ : ℝ); rw [clampUnit_of_mem htI]; exact ht.2)⟩
    exact hT_open (clampUnit t) hmem
  have hmono_a : StrictMonoOn (fun t ↦ (γ_c t).re) (Icc (a - δ₁) (a + δ₁)) :=
    strictMonoOn_Icc_of_injOn (p := a) (q := a + δ₁)
      (Complex.continuous_re.comp hγc_cont).continuousOn
      (fun x hx y hy hxy ↦ hγc_inj (hIcc_a_sub hx) (hIcc_a_sub hy) <| by
        rw [mem_segment_re_eq (hseg_a x hx) (ne_of_lt (hu_a.trans hv_a)),
          mem_segment_re_eq (hseg_a y hy) (ne_of_lt (hu_a.trans hv_a)), hxy])
      ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      (by rw [hre_a]; exact hT_open_real (a + δ₁) ⟨by linarith, by linarith⟩)
  have hanti_b : StrictAntiOn (fun t ↦ (γ_c t).re) (Icc (b - δ₁) (b + δ₁)) :=
    strictAntiOn_Icc_of_injOn (p := b - δ₁) (q := b)
      (Complex.continuous_re.comp hγc_cont).continuousOn
      (fun x hx y hy hxy ↦ hγc_inj (hIcc_b_sub hx) (hIcc_b_sub hy) <| by
        rw [mem_segment_re_eq (hseg_b x hx) (ne_of_lt (hu_b.trans hv_b)),
          mem_segment_re_eq (hseg_b y hy) (ne_of_lt (hu_b.trans hv_b)), hxy])
      ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      (by rw [hre_b]; exact hT_open_real (b - δ₁) ⟨by linarith, by linarith⟩)
  have hre_aL : (γ_c (a - δ₁)).re < 0 := hre_a ▸ hmono_a ⟨le_rfl, by linarith⟩
    ⟨by linarith, by linarith⟩ (by linarith)
  have hre_bR : (γ_c (b + δ₁)).re < 0 := hre_b ▸ hanti_b ⟨by linarith, by linarith⟩
    ⟨by linarith, le_rfl⟩ (by linarith)
  set D_T : Set ℂ := T '' seamBigonDisk m L_m η f t₁ t₂
  have hJT : TauCeti.IsJordanCurve (T '' seamBigonBoundary m L_m η f t₁ t₂) := hJ.image_homeomorph T
  have hDT_eq : D_T = TauCeti.filledHull (T '' seamBigonBoundary m L_m η f t₁ t₂) :=
    TauCeti.homeomorph_image_filledHull_of_jordanCurve T hJ
  obtain ⟨E, -, -, hED⟩ := hJT.exists_homeomorph_image_sphere
  obtain ⟨δρ, hδρ, hthickρ⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (hU.preimage E.continuous) (fun z hz ↦ hD_U (hDT_eq.symm ▸ hED ▸ ⟨z, hz, rfl⟩))
  set ρ : ℝ := 1 + δρ / 2
  have hρ_gt : 1 < ρ := by dsimp only [ρ]; linarith
  have hEρ_sub : E '' closedBall (0 : ℂ) ρ ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩; refine hthickρ (Metric.mem_thickening_iff.mpr ?_)
    by_cases h1 : ‖z‖ ≤ 1
    · exact ⟨z, mem_closedBall_zero_iff.mpr h1, by simpa using hδρ⟩
    · push Not at h1; set u : ℂ := (‖z‖⁻¹ : ℝ) • z
      refine ⟨u, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
          inv_mul_cancel₀ (by linarith)]), ?_⟩
      rw [Complex.dist_eq, show z - u = (1 - ‖z‖⁻¹) • z by simp only [u, sub_smul, one_smul],
        norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1.le)),
        sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
      have hzle : ‖z‖ ≤ 1 + δρ / 2 := mem_closedBall_zero_iff.mp hz
      linarith
  have hDT_cpt : IsCompact D_T :=
    (isCompact_closedBall (0 : ℂ) 1).image E.continuous |> fun h ↦ by rwa [hED, ← hDT_eq] at h
  obtain ⟨r_E, hr_E, hr_E_sub⟩ := hDT_cpt.exists_thickening_subset_open
    (E.isOpenMap _ isOpen_ball) (by
      rw [hDT_eq, ← hED]; exact image_mono (closedBall_subset_ball hρ_gt))
  have hua_pos : 0 < -u_a.re := neg_pos.mpr hu_a
  have hub_pos : 0 < -u_b.re := neg_pos.mpr hu_b
  have hka_pos : 0 < ‖u_a - γ_c a‖ / (-u_a.re) + 1 := by positivity
  have hkb_pos : 0 < ‖u_b - γ_c b‖ / (-u_b.re) + 1 := by positivity
  set r_goal : ℝ := min (min (r_a / 2) (r_b / 2))
    (min (r_E / 2) (|(γ_c a).im - (γ_c b).im| / 3))
  have hr_goal : 0 < r_goal := lt_min (lt_min (half_pos hr_a) (half_pos hr_b))
    (lt_min (half_pos hr_E) (div_pos (abs_pos.mpr (sub_ne_zero.mpr him_ne)) (by norm_num)))
  set ε : ℝ := min (min (-(γ_c (a - δ₁)).re / 2) (-(γ_c (b + δ₁)).re / 2))
    (min (r_goal / (‖u_a - γ_c a‖ / (-u_a.re) + 1)) (r_goal / (‖u_b - γ_c b‖ / (-u_b.re) + 1)))
  have hε : 0 < ε := lt_min (lt_min (by linarith) (by linarith))
    (lt_min (div_pos hr_goal hka_pos) (div_pos hr_goal hkb_pos))
  have hε_aL : (γ_c (a - δ₁)).re < -ε := by
    have h1 : ε ≤ -(γ_c (a - δ₁)).re / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hε_bR : (γ_c (b + δ₁)).re < -ε := by
    have h1 : ε ≤ -(γ_c (b + δ₁)).re / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨a', ha'I, hre_a'⟩ := intermediate_value_Icc (show a - δ₁ ≤ a by linarith)
    (Complex.continuous_re.comp hγc_cont).continuousOn
    ⟨show (Complex.re ∘ γ_c) (a - δ₁) ≤ -ε from hε_aL.le,
     show -ε ≤ (Complex.re ∘ γ_c) a from by change -ε ≤ (γ_c a).re; linarith [hre_a]⟩
  obtain ⟨b', hb'I, hre_b'⟩ := intermediate_value_Icc' (show b ≤ b + δ₁ by linarith)
    (Complex.continuous_re.comp hγc_cont).continuousOn
    ⟨show (Complex.re ∘ γ_c) (b + δ₁) ≤ -ε from hε_bR.le,
     show -ε ≤ (Complex.re ∘ γ_c) b from by change -ε ≤ (γ_c b).re; linarith [hre_b]⟩
  change (γ_c a').re = -ε at hre_a'; change (γ_c b').re = -ε at hre_b'
  have ha'_lt : a' < a := lt_of_le_of_ne ha'I.2 fun h ↦ by rw [h] at hre_a'; linarith
  have ha'_gt : a - δ₁ < a' := lt_of_le_of_ne ha'I.1 fun h ↦ by rw [← h] at hre_a'; linarith
  have hb'_gt : b < b' := lt_of_le_of_ne hb'I.1 fun h ↦ by rw [← h] at hre_b'; linarith
  have hb'_lt : b' < b + δ₁ := lt_of_le_of_ne hb'I.2 fun h ↦ by rw [h] at hre_b'; linarith
  have hseg_sub_a : ∀ t ∈ Icc a' a, γ_c t ∈ segment ℝ (γ_c a') (γ_c a) := fun t ht ↦ by
    have hta : t ∈ Icc (a - δ₁) (a + δ₁) := ⟨ha'I.1.trans ht.1, ht.2.trans (by linarith)⟩
    have ha'a : a' ∈ Icc (a - δ₁) (a + δ₁) := ⟨ha'I.1, ha'I.2.trans (by linarith)⟩
    exact mem_segment_between_of_re hε (ne_of_lt (hu_a.trans hv_a)) (hseg_a a' ha'a)
      (hseg_a a ⟨by linarith, by linarith⟩) (hseg_a t hta) hre_a' hre_a
      (hre_a' ▸ hmono_a.monotoneOn ha'a hta ht.1)
      (hre_a ▸ hmono_a.monotoneOn hta ⟨by linarith, by linarith⟩ ht.2)
  have hseg_sub_b : ∀ t ∈ Icc b b', γ_c t ∈ segment ℝ (γ_c b') (γ_c b) := fun t ht ↦ by
    have htb : t ∈ Icc (b - δ₁) (b + δ₁) :=
      ⟨(by linarith : b - δ₁ ≤ b).trans ht.1, ht.2.trans hb'I.2⟩
    have hb'b : b' ∈ Icc (b - δ₁) (b + δ₁) :=
      ⟨(by linarith : b - δ₁ ≤ b).trans hb'I.1, hb'I.2⟩
    exact mem_segment_between_of_re hε (ne_of_lt (hu_b.trans hv_b)) (hseg_b b' hb'b)
      (hseg_b b ⟨by linarith, by linarith⟩) (hseg_b t htb) hre_b' hre_b
      (hre_b' ▸ hanti_b.antitoneOn htb hb'b ht.2)
      (hre_b ▸ hanti_b.antitoneOn ⟨by linarith, by linarith⟩ htb ht.1)
  have hdist_a' : dist (γ_c a') (γ_c a) < r_goal := by
    have h1 := mem_segment_re_eq (hseg_a a' ⟨ha'I.1, ha'I.2.trans (by linarith)⟩)
      (ne_of_lt (hu_a.trans hv_a))
    have h2 := mem_segment_re_eq (hseg_a a ⟨by linarith, by linarith⟩) (ne_of_lt (hu_a.trans hv_a))
    have hdiff : γ_c a' - γ_c a = (ε / (-u_a.re)) • (u_a - γ_c a) := by
      have hne : ((v_a.re : ℂ) - u_a.re) ≠ 0 := by
        rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (by linarith)
      have huℂ : (u_a.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_a.ne
      rw [h1, h2, hre_a', hre_a]; simp only [Complex.real_smul]; push_cast
      field_simp [hne, huℂ]; ring
    rw [Complex.dist_eq, hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hmul : ε * (‖u_a - γ_c a‖ / (-u_a.re) + 1) ≤ r_goal :=
      (le_div_iff₀ hka_pos).mp ((min_le_right _ _).trans (min_le_left _ _))
    have hrew : ε / (-u_a.re) * ‖u_a - γ_c a‖ = ε * (‖u_a - γ_c a‖ / (-u_a.re)) := by ring
    linarith
  have hdist_b' : dist (γ_c b') (γ_c b) < r_goal := by
    have h1 := mem_segment_re_eq
      (hseg_b b' ⟨(by linarith : b - δ₁ ≤ b).trans hb'I.1, hb'I.2⟩) (ne_of_lt (hu_b.trans hv_b))
    have h2 := mem_segment_re_eq (hseg_b b ⟨by linarith, by linarith⟩) (ne_of_lt (hu_b.trans hv_b))
    have hdiff : γ_c b' - γ_c b = (ε / (-u_b.re)) • (u_b - γ_c b) := by
      have hne : ((v_b.re : ℂ) - u_b.re) ≠ 0 := by
        rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (by linarith)
      have huℂ : (u_b.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_b.ne
      rw [h1, h2, hre_b', hre_b]; simp only [Complex.real_smul]; push_cast
      field_simp [hne, huℂ]; ring
    rw [Complex.dist_eq, hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hmul : ε * (‖u_b - γ_c b‖ / (-u_b.re) + 1) ≤ r_goal :=
      (le_div_iff₀ hkb_pos).mp ((min_le_right _ _).trans (min_le_right _ _))
    have hrew : ε / (-u_b.re) * ‖u_b - γ_c b‖ = ε * (‖u_b - γ_c b‖ / (-u_b.re)) := by ring
    linarith
  have hDT_mem_c (t : ℝ) (ht : t ∈ Icc a b) : γ_c t ∈ D_T := by
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨kleinVal (α (clampUnit t)), TauCeti.subset_filledHull (Or.inl ⟨clampUnit t, ?_, rfl⟩),
      rfl⟩
    exact ⟨Subtype.mk_le_mk.mpr (by
        change (t₁ : ℝ) ≤ (clampUnit t : ℝ); rw [clampUnit_of_mem htI]; exact ht.1),
      Subtype.mk_le_mk.mpr (by
        change (clampUnit t : ℝ) ≤ (t₂ : ℝ); rw [clampUnit_of_mem htI]; exact ht.2)⟩
  have hDT_mem_seg : segment ℝ (γ_c a) (γ_c b) ⊆ D_T := by
    have h1 : segment ℝ (γ_c a) (γ_c b) =
        T '' segment ℝ (kleinVal (α t₁)) (kleinVal (α t₂)) := by
      simpa [γ_c, a, b] using (chordToVertical_image_segment k₀ flip
        (kleinVal (α t₁)) (kleinVal (α t₂))).symm
    rw [h1]; rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, TauCeti.subset_filledHull (Or.inr hw), rfl⟩
  have hBD_sub_U :
      TauCeti.filledHull (γ_c '' Icc a' b' ∪ segment ℝ (γ_c a') (γ_c b')) ⊆ U := by
    have hbd_thick : γ_c '' Icc a' b' ∪ segment ℝ (γ_c a') (γ_c b') ⊆
        Metric.thickening r_E D_T := by
      have hrE_le : r_goal ≤ r_E / 2 := (min_le_right _ _).trans (min_le_left _ _)
      refine union_subset ?_ ?_
      · rintro _ ⟨t, ht, rfl⟩
        by_cases h1 : t ≤ a
        · obtain ⟨s, hs, hsEq⟩ := segment_eq_image ℝ (γ_c a') (γ_c a) ▸ hseg_sub_a t ⟨ht.1, h1⟩
          refine Metric.mem_thickening_iff.mpr ⟨γ_c a, hDT_mem_c a (left_mem_Icc.mpr hab.le), ?_⟩
          rw [← hsEq, Complex.dist_eq, show ((1 - s) • γ_c a' + s • γ_c a) - γ_c a =
              (1 - s) • (γ_c a' - γ_c a) by simp only [Complex.real_smul]; push_cast; ring,
            norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2), ← Complex.dist_eq]
          have hda_nn : 0 ≤ dist (γ_c a') (γ_c a) := dist_nonneg
          have hle1 : (1 - s) * dist (γ_c a') (γ_c a) ≤ r_goal := by
            nlinarith only [hs.1, hs.2, hdist_a', hda_nn]
          linarith only [hle1, hrE_le, hr_E]
        · by_cases h2 : b ≤ t
          · obtain ⟨s, hs, hsEq⟩ := segment_eq_image ℝ (γ_c b') (γ_c b) ▸ hseg_sub_b t ⟨h2, ht.2⟩
            refine Metric.mem_thickening_iff.mpr ⟨γ_c b, hDT_mem_c b (right_mem_Icc.mpr hab.le), ?_⟩
            rw [← hsEq, Complex.dist_eq, show ((1 - s) • γ_c b' + s • γ_c b) - γ_c b =
                (1 - s) • (γ_c b' - γ_c b) by simp only [Complex.real_smul]; push_cast; ring,
              norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2), ← Complex.dist_eq]
            have hdb_nn : 0 ≤ dist (γ_c b') (γ_c b) := dist_nonneg
            have hle1 : (1 - s) * dist (γ_c b') (γ_c b) ≤ r_goal := by
              nlinarith only [hs.1, hs.2, hdist_b', hdb_nn]
            linarith only [hle1, hrE_le, hr_E]
          · exact Metric.self_subset_thickening hr_E _
              (hDT_mem_c t ⟨le_of_not_ge h1, le_of_not_ge h2⟩)
      · rintro w hw
        obtain ⟨s, hs, rfl⟩ := segment_eq_image ℝ (γ_c a') (γ_c b') ▸ hw
        refine Metric.mem_thickening_iff.mpr
          ⟨(1 - s) • γ_c a + s • γ_c b,
            hDT_mem_seg ((segment_eq_image ℝ (γ_c a) (γ_c b)).symm ▸ ⟨s, hs, rfl⟩), ?_⟩
        rw [Complex.dist_eq, show ((1 - s) • γ_c a' + s • γ_c b') - ((1 - s) • γ_c a + s • γ_c b) =
            (1 - s) • (γ_c a' - γ_c a) + s • (γ_c b' - γ_c b) by
              simp only [Complex.real_smul]; push_cast; ring]
        have htri := norm_add_le ((1 - s) • (γ_c a' - γ_c a)) (s • (γ_c b' - γ_c b))
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2),
          Real.norm_of_nonneg hs.1, ← Complex.dist_eq, ← Complex.dist_eq] at htri
        have hle1 : (1 - s) * dist (γ_c a') (γ_c a) + s * dist (γ_c b') (γ_c b) ≤ r_goal := by
          nlinarith only [hs.1, hs.2, hdist_a', hdist_b']
        linarith only [htri, hle1, hrE_le, hr_E]
    exact (TauCeti.filledHull_subset_image_closedBall_pos E (by linarith only [hρ_gt])
      (hbd_thick.trans (hr_E_sub.trans (image_mono ball_subset_closedBall)))).trans hEρ_sub
  have hre_open_ab' : ∀ t ∈ Ioo a' b', -ε < (γ_c t).re := fun t ht ↦ by
    by_cases h1 : t < a
    · exact hre_a' ▸ hmono_a ⟨ha'I.1, ha'I.2.trans (by linarith)⟩
        ⟨ha'I.1.trans ht.1.le, h1.le.trans (by linarith)⟩ ht.1
    · by_cases h2 : b < t
      · exact hre_b' ▸ hanti_b ⟨(by linarith : b - δ₁ ≤ b).trans h2.le, ht.2.le.trans hb'I.2⟩
          ⟨(by linarith : b - δ₁ ≤ b).trans hb'I.1, hb'I.2⟩ ht.2
      · rcases eq_or_lt_of_le (not_lt.mp h1) with rfl | h1'
        · linarith [hre_a]
        · rcases eq_or_lt_of_le (not_lt.mp h2) with rfl | h2'
          · linarith [hre_b]
          · linarith [hT_open_real t ⟨h1', h2'⟩]
  have hre_out_Icc : ∀ t ∈ Ioo (a - δ₁) (b + δ₁), t ∉ Icc a' b' → (γ_c t).re < -ε :=
    fun t ht hnot ↦ by
      by_cases h1 : t < a'
      · exact hre_a' ▸ hmono_a ⟨ht.1.le, (h1.trans ha'_lt).le.trans (by linarith)⟩
          ⟨ha'I.1, ha'I.2.trans (by linarith)⟩ h1
      · have h2 : b' < t := lt_of_le_of_ne (not_le.mp fun hle ↦ hnot ⟨not_lt.mp h1, hle⟩).le
          (fun h ↦ hnot ⟨not_lt.mp h1, h.symm.le⟩)
        exact hre_b' ▸ hanti_b ⟨(by linarith : b - δ₁ ≤ b).trans hb'I.1, hb'I.2⟩
          ⟨(by linarith : b - δ₁ ≤ b).trans (hb'_gt.trans h2).le, ht.2.le⟩ h2
  have hU_out_real : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo (a - δ₁) (b + δ₁) → γ_c t ∉ U :=
    fun t htI ht ↦ by
      have h1 := hU_out (clampUnit t) (by rw [clampUnit_of_mem htI]; exact ht)
      exact h1
  have hab'_lt : a' < b' := ha'_lt.trans (hab.trans hb'_gt)
  obtain ⟨r₁, hr₁, hloc₁⟩ := exists_local_stub_ball_unit
    (S_sub := Icc a' b') (S_rest := Icc a b') hγc_cont hγc_clamp hU hr_a hε
    (hdist_a'.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    (hBD_sub_U (TauCeti.subset_filledHull (Or.inl ⟨a', left_mem_Icc.mpr hab'_lt.le, rfl⟩)))
    hre_a' hre_a (hseg_a a' ⟨ha'I.1, ha'I.2.trans (by linarith)⟩)
    (hseg_a a ⟨by linarith, by linarith⟩) hloc_a'
    isCompact_Icc ⟨a, left_mem_Icc.mpr (hab.trans hb'_gt).le⟩
    (by rintro ⟨t, ht, hEq⟩
        have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have ha'01 : a' ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        linarith [hγc_inj htI ha'01 hEq, ha'_lt, ht.1])
    (fun t ht hnot ↦ hseg_sub_a t ⟨ht.1, le_of_not_ge fun hge ↦ hnot ⟨hge, ht.2⟩⟩)
    hU_out_real hre_out_Icc
  obtain ⟨r₂, hr₂, hloc₂⟩ := exists_local_stub_ball_unit
    (S_sub := Icc a' b') (S_rest := Icc a' b) hγc_cont hγc_clamp hU hr_b hε
    (hdist_b'.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    (hBD_sub_U (TauCeti.subset_filledHull (Or.inl ⟨b', right_mem_Icc.mpr hab'_lt.le, rfl⟩)))
    hre_b' hre_b (hseg_b b' ⟨(by linarith : b - δ₁ ≤ b).trans hb'I.1, hb'I.2⟩)
    (hseg_b b ⟨by linarith, by linarith⟩) hloc_b'
    isCompact_Icc ⟨b, right_mem_Icc.mpr (ha'_lt.trans hab).le⟩
    (by rintro ⟨t, ht, hEq⟩
        have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hb'01 : b' ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        linarith [hγc_inj htI hb'01 hEq, hb'_gt, ht.2])
    (fun t ht hnot ↦ hseg_sub_b t ⟨le_of_not_ge fun hle ↦ hnot ⟨ht.1, hle⟩, ht.2⟩)
    hU_out_real hre_out_Icc
  have him_ne' : (γ_c a').im ≠ (γ_c b').im := by
    intro hEq
    have h1 := (Complex.abs_im_le_norm (γ_c a' - γ_c a)).trans_lt (by rwa [← Complex.dist_eq])
    have h2 := (Complex.abs_im_le_norm (γ_c b' - γ_c b)).trans_lt (by rwa [← Complex.dist_eq])
    have h1' : |(γ_c a').im - (γ_c a).im| < |(γ_c a).im - (γ_c b).im| / 3 :=
      h1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h2' : |(γ_c b').im - (γ_c b).im| < |(γ_c a).im - (γ_c b).im| / 3 :=
      h2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have htri : |(γ_c a).im - (γ_c b).im| ≤
        |(γ_c a').im - (γ_c a).im| + |(γ_c b').im - (γ_c b).im| := by
      have : (γ_c a).im - (γ_c b).im =
          ((γ_c b').im - (γ_c b).im) - ((γ_c a').im - (γ_c a).im) := by linarith
      rw [this]; linarith [abs_sub ((γ_c b').im - (γ_c b).im) ((γ_c a').im - (γ_c a).im)]
    linarith [abs_pos.mpr (sub_ne_zero.mpr him_ne)]
  obtain ⟨a'', b'', J_big, hJ_big, Φ_J, ha1, ha2, hb1, hb2, hJU, hin, hout, hfix, hlt⟩ :=
    exists_bigon_push_of_endpoints_unit hγc_cont hγc_inj hU hε hlo_pos ha'_gt ha'_lt hab hb'_gt
      hb'_lt hhi_lt hre_a hre_b hre_a' hre_b' him_ne' hr₁ hr₂ hloc₁ hloc₂ hBD_sub_U
      hre_open_ab' hre_out_Icc hU_out_real
  refine ⟨a'', b'', J_big, hJ_big, Φ_J, ha1, ha2, hb1, hb2, hJU,
    fun t ht ↦ by simpa [γ_c] using hin (t : ℝ) ht,
    fun t ht ↦ by simpa [γ_c] using hout (t : ℝ) t.2 ht,
    hfix, fun t ht htJ ↦ by simpa [γ_c] using hlt (t : ℝ) ht (by simpa [γ_c] using htJ)⟩

end SeamBigonPushHelpers

/-! ### 2. Safe Neighborhood, Single-Step Crossing Reduction, and Step B Main Theorem -/

section SeamBigonElimination

private lemma exists_safe_open_nbhd_seam_bigon {G : Subgroup PSL(2, ℝ)} [DiscreteTopology G]
    {P_ext M : Set ℍ} (hM_closed : IsClosed M)
    {m : PSL(2, ℝ)} {L_m w₀ η : ℝ} (f : ℍ ≃ₜ ℍ)
    {g₀ : G} {t₁ t₂ : I} {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hH_cpt : IsCompact (seamBigonDiskH m L_m η f t₁ t₂))
    (hH_intP : seamBigonDiskH m L_m η f t₁ t₂ ⊆ interior P_ext)
    (hH_M : Disjoint (seamBigonDiskH m L_m η f t₁ t₂) M)
    (hH_other_m : ∀ h : G, h ≠ g₀ →
      Disjoint (seamBigonDiskH m L_m η f t₁ t₂) (h • seamArc m (-w₀) (L_m + w₀)))
    (hH_stubs : ∀ h : G, Disjoint (seamBigonDiskH m L_m η f t₁ t₂)
      (h • (geodesicLine m '' (Icc (-w₀) (-η) ∪ Icc (L_m + η) (L_m + w₀)))))
    (hH_other_C : ∀ h : G, h ≠ 1 → Disjoint (seamBigonDiskH m L_m η f t₁ t₂)
      (h • Set.range (fun t : I ↦ f (seamParam m (-η) (L_m + η) t))))
    (hH_out_α : ∀ t : I, t ∉ Icc t₁ t₂ →
      f (seamParam m (-η) (L_m + η) t) ∉ seamBigonDiskH m L_m η f t₁ t₂)
    (hH_trans : ∀ h : G, h ≠ 1 →
      Disjoint (h • seamBigonDiskH m L_m η f t₁ t₂) (seamBigonDiskH m L_m η f t₁ t₂)) :
    ∃ W : Set ℍ, IsOpen W ∧ seamBigonDiskH m L_m η f t₁ t₂ ⊆ W ∧
      W ⊆ interior P_ext ∧ Disjoint W M ∧
      (∀ h : G, h ≠ g₀ → Disjoint W (h • seamArc m (-w₀) (L_m + w₀))) ∧
      (∀ h : G, Disjoint W
        (h • (geodesicLine m '' (Icc (-w₀) (-η) ∪ Icc (L_m + η) (L_m + w₀))))) ∧
      (∀ h : G, h ≠ 1 →
        Disjoint W (h • Set.range (fun t : I ↦ f (seamParam m (-η) (L_m + η) t)))) ∧
      (∀ t : I, (t : ℝ) ∉ Ioo ((t₁ : ℝ) - δ₁) ((t₂ : ℝ) + δ₁) →
        f (seamParam m (-η) (L_m + η) t) ∉ W) ∧
      (∀ h : G, h ≠ 1 → Disjoint (h • W) W) := by
  set B := seamBigonDiskH m L_m η f t₁ t₂
  set α : I → ℍ := fun t ↦ f (seamParam m (-η) (L_m + η) t)
  have hα_cont : Continuous α := f.continuous.comp (continuous_seamParam m (-η) (L_m + η))
  have hmhat_cpt : IsCompact (seamArc m (-w₀) (L_m + w₀)) :=
    seamArc_def m (-w₀) (L_m + w₀) ▸ isCompact_Icc.image (isometry_geodesicLine m).continuous
  have hstubs_cpt :
      IsCompact (geodesicLine m '' (Icc (-w₀) (-η) ∪ Icc (L_m + η) (L_m + w₀))) :=
    (isCompact_Icc.union isCompact_Icc).image (isometry_geodesicLine m).continuous
  have hrange_cpt : IsCompact (Set.range α) := isCompact_range hα_cont
  -- Closed bad sets disjoint from `B`.
  set F_trans : Set ℍ := ⋃ (h : G) (_ : h ≠ 1), h • B
  have hF_trans_cl : IsClosed F_trans := isClosed_iUnion_ne_one G hH_cpt
  have hF_trans_disj : Disjoint B F_trans := by
    rw [Set.disjoint_iUnion_right]; intro h; rw [Set.disjoint_iUnion_right]
    intro hh; exact (hH_trans h hh).symm
  obtain ⟨r_tr, hr_tr, hr_tr_le⟩ :=
    exists_pos_le_dist_compact_closed hH_cpt hF_trans_cl hF_trans_disj
  set F_mhat : Set ℍ := ⋃ (h : G) (_ : h ≠ g₀), h • seamArc m (-w₀) (L_m + w₀)
  have hF_mhat_cl : IsClosed F_mhat := by
    have h1 : F_mhat = g₀ • (⋃ (h : G) (_ : h ≠ 1), h • seamArc m (-w₀) (L_m + w₀)) := by
      ext z; simp only [F_mhat, mem_iUnion, mem_smul_set, exists_prop]; constructor
      · rintro ⟨h, hne, u, hu, rfl⟩
        exact ⟨(g₀⁻¹ * h) • u, ⟨g₀⁻¹ * h, fun heq ↦ hne (inv_mul_eq_one.mp heq).symm,
          u, hu, rfl⟩, by simp [mul_smul]⟩
      · rintro ⟨_, ⟨h, hne, u, hu, rfl⟩, rfl⟩
        exact ⟨g₀ * h, fun heq ↦ hne (mul_left_cancel (heq.trans (mul_one g₀).symm)),
          u, hu, by simp [mul_smul]⟩
    rw [h1]
    exact (Homeomorph.smul g₀).isClosedMap _ (isClosed_iUnion_ne_one G hmhat_cpt)
  set F_stubs : Set ℍ :=
    ⋃ h : G, h • (geodesicLine m '' (Icc (-w₀) (-η) ∪ Icc (L_m + η) (L_m + w₀)))
  have hF_stubs_cl : IsClosed F_stubs :=
    (locallyFinite_smul_compact_seam G hstubs_cpt).isClosed_iUnion fun h ↦
      (hstubs_cpt.image (continuous_const_smul h)).isClosed
  set F_C : Set ℍ := ⋃ (h : G) (_ : h ≠ 1), h • Set.range α
  have hF_C_cl : IsClosed F_C := isClosed_iUnion_ne_one G hrange_cpt
  set S_out : Set I := {t : I | (t : ℝ) ∉ Ioo ((t₁ : ℝ) - δ₁) ((t₂ : ℝ) + δ₁)}
  have hS_out_cl : IsClosed S_out := isOpen_Ioo.isClosed_compl.preimage continuous_subtype_val
  have hF_outα_cl : IsClosed (α '' S_out) := (hS_out_cl.isCompact.image hα_cont).isClosed
  set F_bad : Set ℍ := (interior P_ext)ᶜ ∪ M ∪ F_mhat ∪ F_stubs ∪ F_C ∪ (α '' S_out)
  have hF_bad_cl : IsClosed F_bad :=
    ((((isOpen_interior.isClosed_compl.union hM_closed).union hF_mhat_cl).union
      hF_stubs_cl).union hF_C_cl).union hF_outα_cl
  have hF_bad_disj : Disjoint B F_bad := by
    refine (((((Set.disjoint_compl_right_iff_subset.mpr hH_intP).union_right hH_M).union_right
      ?_).union_right ?_).union_right ?_).union_right ?_
    · rw [Set.disjoint_iUnion_right]; intro h; rw [Set.disjoint_iUnion_right]; exact hH_other_m h
    · rw [Set.disjoint_iUnion_right]; exact hH_stubs
    · rw [Set.disjoint_iUnion_right]; intro h; rw [Set.disjoint_iUnion_right]; exact hH_other_C h
    · rw [Set.disjoint_left]; rintro z hzB ⟨t, htOut, rfl⟩
      exact hH_out_α t (fun htIcc ↦ htOut ⟨by linarith [show (t₁ : ℝ) ≤ t from htIcc.1],
        by linarith [show (t : ℝ) ≤ t₂ from htIcc.2]⟩) hzB
  obtain ⟨r_b, hr_b, hr_b_le⟩ := exists_pos_le_dist_compact_closed hH_cpt hF_bad_cl hF_bad_disj
  set r := min (r_tr / 3) r_b
  have hr : 0 < r := lt_min (by linarith) hr_b
  set W : Set ℍ := Metric.thickening r B
  have hW_disj_bad : Disjoint W F_bad := by
    rw [Set.disjoint_left]; intro z hzW hzF
    obtain ⟨x, hxB, hdx⟩ := Metric.mem_thickening_iff.mp hzW
    have h1 := hr_b_le x hxB z hzF
    rw [dist_comm] at hdx; linarith [min_le_right (r_tr / 3) r_b]
  refine ⟨W, Metric.isOpen_thickening, Metric.self_subset_thickening hr B, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · exact Set.disjoint_compl_right_iff_subset.mp
      (hW_disj_bad.mono_right (by intro _ h; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
  · exact hW_disj_bad.mono_right (by intro _ h; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  · exact fun h hh ↦ hW_disj_bad.mono_right fun _ hz ↦
      Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨h, hh, hz⟩))))
  · exact fun h ↦ hW_disj_bad.mono_right fun _ hz ↦
      Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨h, hz⟩)))
  · exact fun h hh ↦ hW_disj_bad.mono_right fun _ hz ↦
      Or.inl (Or.inr (mem_iUnion₂.mpr ⟨h, hh, hz⟩))
  · exact fun t ht hmem ↦ Set.disjoint_left.mp hW_disj_bad hmem (Or.inr ⟨t, ht, rfl⟩)
  · intro h hh; rw [Set.disjoint_left]; rintro z ⟨y, hyW, rfl⟩ hhzW
    obtain ⟨x₁, hx₁, hd₁⟩ := Metric.mem_thickening_iff.mp hyW
    obtain ⟨x₂, hx₂, hd₂⟩ := Metric.mem_thickening_iff.mp hhzW
    have h1 : dist (h • y) (h • x₁) < r := by
      have : dist ((h : PSL(2, ℝ)) • y) ((h : PSL(2, ℝ)) • x₁) = dist y x₁ :=
        (isometry_smul (X := ℍ) (h : PSL(2, ℝ))).dist_eq y x₁
      simpa [Subgroup.smul_def, this] using hd₁
    have h2 : r_tr ≤ dist x₂ (h • x₁) :=
      hr_tr_le x₂ hx₂ (h • x₁) (mem_iUnion₂.mpr ⟨h, hh, ⟨x₁, hx₁, rfl⟩⟩)
    have htri := dist_triangle x₂ (h • y) (h • x₁)
    rw [dist_comm x₂ (h • y)] at htri
    linarith [min_le_left (r_tr / 3) r_b]

private lemma local_range_eq_of_notMem_iUnion_smul {G : Subgroup PSL(2, ℝ)} [DiscreteTopology G]
    {K : Set ℍ} (hK_cpt : IsCompact K) (Φ_fin : ℍ ≃ₜ ℍ)
    (hΦ_out : ∀ z : ℍ, z ∉ ⋃ h : G, h • K → Φ_fin z = z)
    {α : I → ℍ} {p : ℍ} (hp : p ∉ ⋃ h : G, h • K) {r : ℝ} (hr : 0 < r) {S : Set ℂ}
    (hloc : ball (kleinVal p) r ∩ Set.range (kleinVal ∘ α) = ball (kleinVal p) r ∩ S) :
    ∃ r' > (0 : ℝ),
      ball (kleinVal p) r' ∩ Set.range (kleinVal ∘ (Φ_fin ∘ α)) = ball (kleinVal p) r' ∩ S := by
  have hcl : IsClosed (⋃ h : G, h • K) :=
    (locallyFinite_smul_compact_seam G hK_cpt).isClosed_iUnion fun h ↦
      (hK_cpt.image (continuous_const_smul h)).isClosed
  have hopen_ℂ : IsOpen ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ''
      (kleinHomeomorph '' (⋃ h : G, h • K)ᶜ)) :=
    isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _
      (kleinHomeomorph.isOpenMap _ hcl.isOpen_compl)
  obtain ⟨r_a, hr_a, hball_a⟩ := Metric.isOpen_iff.mp hopen_ℂ (kleinVal p)
    ⟨kleinHomeomorph p, ⟨p, hp, rfl⟩, rfl⟩
  have hfix_ball : ∀ w ∈ ball (kleinVal p) r_a, ∃ z : ℍ, kleinVal z = w ∧
      z ∉ ⋃ h : G, h • K := fun w hw ↦ by
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hball_a hw
    exact ⟨z, rfl, hz⟩
  have hsymm_out : ∀ z : ℍ, z ∉ ⋃ h : G, h • K → Φ_fin.symm z = z := fun z hz ↦
    Φ_fin.symm_apply_eq.mpr (hΦ_out z hz).symm
  refine ⟨min r r_a, lt_min hr hr_a, ?_⟩
  ext w; simp only [mem_inter_iff]; constructor
  · rintro ⟨hwB, ⟨t, rfl⟩⟩
    obtain ⟨z, hzEq, hzOut⟩ := hfix_ball _ (ball_subset_ball (min_le_right _ _) hwB)
    have hzeq : Φ_fin (α t) = z := kleinHomeomorph.injective (Subtype.ext hzEq.symm)
    have hαt_eq : α t = z := by
      have := congrArg Φ_fin.symm hzeq
      simpa [hsymm_out z hzOut] using this
    have hw_in : kleinVal (Φ_fin (α t)) ∈ ball (kleinVal p) r ∩ Set.range (kleinVal ∘ α) :=
      ⟨ball_subset_ball (min_le_left _ _) hwB, ⟨t, congrArg kleinVal (hαt_eq.trans hzeq.symm)⟩⟩
    exact ⟨hwB, ((Set.ext_iff.mp hloc _).mp hw_in).2⟩
  · rintro ⟨hwB, hwS⟩
    obtain ⟨t, htEq⟩ := ((Set.ext_iff.mp hloc w).mpr ⟨ball_subset_ball (min_le_left _ _) hwB,
      hwS⟩).2
    obtain ⟨z, hzEq, hzOut⟩ := hfix_ball w (ball_subset_ball (min_le_right _ _) hwB)
    have hαz : α t = z := kleinHomeomorph.injective (Subtype.ext (htEq.trans hzEq.symm))
    exact ⟨hwB, ⟨t, by change kleinVal (Φ_fin (α t)) = w; rw [hαz, hΦ_out z hzOut, hzEq]⟩⟩

private lemma exists_equivariant_isotopy_reduce_seamCrossings
    {G : Subgroup PSL(2, ℝ)} [DiscreteTopology G]
    {P_ext M : Set ℍ} (hP_inv : ∀ g : G, g • P_ext = P_ext)
    (hP_convex : Convex ℝ (kleinVal '' interior P_ext))
    (hM_closed : IsClosed M) (hM_inv : ∀ g : G, g • M = M)
    (hM_escape : ∀ z ∈ M, ∃ C : Set ℍ, IsConnected C ∧ C ⊆ M ∧ z ∈ C ∧
      (C ∩ (interior P_ext)ᶜ).Nonempty)
    {m : PSL(2, ℝ)} {L_m w₀ η : ℝ} (hL : 0 < L_m) (hη : 0 < η) (hηw : η < w₀)
    (hm_in : geodesicLine m '' Ioo (-w₀) (L_m + w₀) ⊆ interior P_ext)
    (hm_ends : geodesicLine m (-w₀) ∉ interior P_ext ∧ geodesicLine m (L_m + w₀) ∉ interior P_ext)
    (hm_line : Set.range (geodesicLine m) ∩ interior P_ext ⊆ seamArc m (-w₀) (L_m + w₀))
    (hm_disj : ∀ g : G, g ≠ 1 → Disjoint (g • seamArc m (-w₀) (L_m + w₀))
      (seamArc m (-w₀) (L_m + w₀)))
    (hM_disj : Disjoint M (seamArc m (-w₀) (L_m + w₀)))
    {f : ℍ ≃ₜ ℍ} (hf : IsTransverseSeamMap G P_ext M m L_m w₀ η f)
    (hne : (seamCrossings G m L_m w₀ η f).Nonempty) :
    ∃ Φ : TauCeti.AmbientIsotopy ℍ,
      IsEquivariantAmbientIsotopy G Φ ∧
      (∀ (t : I) (z : ℍ), z ∉ interior P_ext → Φ.toContinuousMap (t, z) = z) ∧
      (∀ (t : I) (z : ℍ), z ∈ M → Φ.toContinuousMap (t, z) = z) ∧
      (∀ (t : I), ∀ s ∈ Icc (-w₀) (-η) ∪ Icc (L_m + η) (L_m + w₀),
        Φ.toContinuousMap (t, geodesicLine m s) = geodesicLine m s) ∧
      IsTransverseSeamMap G P_ext M m L_m w₀ η (f.trans Φ.finalHomeomorph) ∧
      (seamCrossings G m L_m w₀ η (f.trans Φ.finalHomeomorph)).ncard <
        (seamCrossings G m L_m w₀ η f).ncard := by
  classical
  set α : I → ℍ := fun t ↦ f (seamParam m (-η) (L_m + η) t)
  rcases (isTransverseSeamMap_def ..).mp hf with
    ⟨hf_eq, hf_out, hf_M, hf_stubs, ⟨u₀, hu₀B, r₀, hr₀, hcru₀, hst₀⟩,
     ⟨u₁, hu₁B, r₁, hr₁, hcru₁, hst₁⟩, hX_fin, hf_loc⟩
  let hdom : PaperLib.LowDimTopology.MappingClassGroup.IsEquivariantSeamDomain
      G P_ext M m L_m w₀ η :=
    ⟨hL, hη, hηw, hP_inv, hP_convex, hM_inv, hM_escape, hm_in, hm_ends, hm_line, hm_disj, hM_disj⟩
  obtain ⟨g₀, t₁, t₂, flip, hinnermost⟩ :=
    PaperLib.LowDimTopology.MappingClassGroup.exists_innermost_seam_bigon hdom hf hne
  rcases hinnermost with ⟨hB, hT_open, hH_intP, hH_M, hH_other_m, hH_stubs, hH_other_C,
    hH_out_α, hH_trans⟩
  obtain ⟨-, -, hH_cpt, -, -⟩ :=
    seamBigon_jordan_and_compact hP_convex hM_inv hM_escape hL hη hηw hm_in hM_disj hf hB
  rcases (isSeamWeakBigon_def ..).mp hB with ⟨ht₁0, ht12, ht₂1, ht1m, ht2m, -⟩
  set k₀ : PSL(2, ℝ) := (g₀ : PSL(2, ℝ)) * m
  set T : ℂ ≃ₜ ℂ := chordToVertical k₀ flip
  obtain ⟨r_a0, hr_a0, u_a0, v_a0, -, -, hcru_a0, hcrv_a0, hloc_a0⟩ :=
    hf_loc t₁ ⟨ht₁0, ht12.trans ht₂1⟩ g₀ ht1m
  obtain ⟨r_b0, hr_b0, u_b0, v_b0, -, -, hcru_b0, hcrv_b0, hloc_b0⟩ :=
    hf_loc t₂ ⟨ht₁0.trans ht12, ht₂1⟩ g₀ ht2m
  -- Transform local transverse segments into `T`-coordinates.
  have hT_seg (p u v : ℂ) {r : ℝ} (hr : 0 < r)
      (hcru : TauCeti.cross2 (chordEnd k₀ - chordStart k₀) (u - chordStart k₀) < 0)
      (hcrv : 0 < TauCeti.cross2 (chordEnd k₀ - chordStart k₀) (v - chordStart k₀))
      (hloc : ball p r ∩ Set.range (kleinVal ∘ α) = ball p r ∩ segment ℝ u v) :
      ∃ r' > (0 : ℝ), ∃ u' v' : ℂ, u'.re < 0 ∧ 0 < v'.re ∧
        ball (T p) r' ∩ Set.range (fun t : I ↦ T (kleinVal (α t))) =
          ball (T p) r' ∩ segment ℝ u' v' := by
    obtain ⟨r', hr', hball'⟩ := Metric.isOpen_iff.mp (T.isOpenMap _ isOpen_ball) (T p)
      ⟨p, mem_ball_self hr, rfl⟩
    have hhd : 0 < ‖chordEnd k₀ - chordStart k₀‖⁻¹ :=
      inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (chordStart_ne_chordEnd k₀).symm))
    have hlocT : ball (T p) r' ∩ Set.range (fun t : I ↦ T (kleinVal (α t))) =
        ball (T p) r' ∩ segment ℝ (T u) (T v) := by
      ext w; simp only [mem_inter_iff]; constructor
      · rintro ⟨hwB, ⟨t, rfl⟩⟩
        obtain ⟨q, hqB, hqEq⟩ := hball' hwB
        have hqp : kleinVal (α t) = q := T.injective hqEq.symm
        have hS := ((Set.ext_iff.mp hloc q).mp ⟨hqB, ⟨t, hqp⟩⟩).2
        exact ⟨hwB, chordToVertical_image_segment k₀ flip u v ▸ ⟨q, hS, hqEq⟩⟩
      · rintro ⟨hwB, hwS⟩
        obtain ⟨q, hqB, hqEq⟩ := hball' hwB
        rw [← chordToVertical_image_segment k₀ flip u v] at hwS
        obtain ⟨q', hq'S, hq'Eq⟩ := hwS
        have hqq' : q = q' := T.injective (hqEq.trans hq'Eq.symm)
        obtain ⟨t, htEq⟩ := ((Set.ext_iff.mp hloc q).mpr ⟨hqB, hqq' ▸ hq'S⟩).2
        exact ⟨hwB, ⟨t, by
          change T (kleinVal (α t)) = w; rw [show kleinVal (α t) = q from htEq, hqEq]⟩⟩
    cases flip
    · refine ⟨r', hr', T u, T v, ?_, ?_, hlocT⟩
      · rw [chordToVertical_re]; simpa using mul_neg_of_pos_of_neg hhd hcru
      · rw [chordToVertical_re]; simpa using mul_pos hhd hcrv
    · refine ⟨r', hr', T v, T u, ?_, ?_, by rw [segment_symm]; exact hlocT⟩
      · rw [chordToVertical_re]; simpa using mul_pos hhd hcrv
      · rw [chordToVertical_re]; simpa using mul_neg_of_pos_of_neg hhd hcru
  obtain ⟨r_a, hr_a, u_a, v_a, hu_a, hv_a, hloc_a⟩ := hT_seg _ _ _ hr_a0 hcru_a0 hcrv_a0 hloc_a0
  obtain ⟨r_b, hr_b, u_b, v_b, hu_b, hv_b, hloc_b⟩ := hT_seg _ _ _ hr_b0 hcru_b0 hcrv_b0 hloc_b0
  have hTα_cont : Continuous (fun t : I ↦ T (kleinVal (α t))) :=
    T.continuous.comp (continuous_kleinVal_seamArc m L_m η f)
  obtain ⟨δ_a, hδ_a, hδ_a_b⟩ :=
    Metric.continuousAt_iff.mp (hTα_cont.continuousAt (x := t₁)) r_a hr_a
  obtain ⟨δ_b, hδ_b, hδ_b_b⟩ :=
    Metric.continuousAt_iff.mp (hTα_cont.continuousAt (x := t₂)) r_b hr_b
  set δ₁ : ℝ := min (min (δ_a / 2) (δ_b / 2))
    (min (((t₂ : ℝ) - (t₁ : ℝ)) / 3) (min ((t₁ : ℝ) / 2) ((1 - (t₂ : ℝ)) / 2)))
  have hδ₁ : 0 < δ₁ := lt_min (lt_min (half_pos hδ_a) (half_pos hδ_b))
    (lt_min (div_pos (sub_pos.mpr (show (t₁ : ℝ) < t₂ from ht12)) (by norm_num))
      (lt_min (half_pos (show (0 : ℝ) < t₁ from ht₁0))
        (half_pos (sub_pos.mpr (show (t₂ : ℝ) < 1 from ht₂1)))))
  have hlo_pos : 0 < (t₁ : ℝ) - δ₁ := by
    have : δ₁ ≤ (t₁ : ℝ) / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith [show (0 : ℝ) < t₁ from ht₁0]
  have hhi_lt : (t₂ : ℝ) + δ₁ < 1 := by
    have : δ₁ ≤ (1 - (t₂ : ℝ)) / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith [show (t₂ : ℝ) < 1 from ht₂1]
  have hδ₁_ab : δ₁ < ((t₂ : ℝ) - (t₁ : ℝ)) / 2 := by
    have : δ₁ ≤ ((t₂ : ℝ) - (t₁ : ℝ)) / 3 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [show (t₁ : ℝ) < t₂ from ht12]
  have himg_a : ∀ t : I, (t : ℝ) ∈ Icc ((t₁ : ℝ) - δ₁) ((t₁ : ℝ) + δ₁) →
      T (kleinVal (α t)) ∈ ball (T (kleinVal (α t₁))) r_a := fun t ht ↦ hδ_a_b <| by
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    have hle : δ₁ ≤ δ_a / 2 := (min_le_left _ _).trans (min_le_left _ _)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have himg_b : ∀ t : I, (t : ℝ) ∈ Icc ((t₂ : ℝ) - δ₁) ((t₂ : ℝ) + δ₁) →
      T (kleinVal (α t)) ∈ ball (T (kleinVal (α t₂))) r_b := fun t ht ↦ hδ_b_b <| by
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    have hle : δ₁ ≤ δ_b / 2 := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨W, hW_open, hB_sub_W, hW_intP, hW_M, hW_other_m, hW_stubs, hW_other_C, hW_out_α,
    hW_trans⟩ := exists_safe_open_nbhd_seam_bigon hM_closed f hδ₁ hH_cpt hH_intP hH_M hH_other_m
      hH_stubs hH_other_C hH_out_α hH_trans
  set U : Set ℂ := T '' ((Subtype.val : ball (0 : ℂ) 1 → ℂ) '' (kleinHomeomorph '' W))
  have hU_open : IsOpen U := T.isOpenMap _
    (isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _ (kleinHomeomorph.isOpenMap _ hW_open))
  have hU_mem_iff (z : ℍ) : T (kleinVal z) ∈ U ↔ z ∈ W := by
    simp only [U, mem_image, kleinVal_def]; constructor
    · rintro ⟨_, ⟨_, ⟨y, hyW, rfl⟩, rfl⟩, hEq⟩
      exact (kleinHomeomorph.injective (Subtype.ext (T.injective hEq))) ▸ hyW
    · exact fun hzW ↦ ⟨kleinVal z, ⟨kleinHomeomorph z, ⟨z, hzW, rfl⟩, rfl⟩, rfl⟩
  have hD_U : T '' seamBigonDisk m L_m η f t₁ t₂ ⊆ U := by
    rintro _ ⟨w, hwD, rfl⟩
    have hwB : w ∈ ball (0 : ℂ) 1 := (seamBigon_jordan_and_compact hP_convex hM_inv hM_escape
      hL hη hηw hm_in hM_disj hf hB).2.1 hwD
    let z : ℍ := kleinHomeomorph.symm ⟨w, hwB⟩
    have hkz : kleinVal z = w := by simp [z, kleinVal_def]
    exact hkz ▸ (hU_mem_iff z).mpr (hB_sub_W (by simpa [hkz] using hwD))
  have hU_out : ∀ t : I, (t : ℝ) ∉ Ioo ((t₁ : ℝ) - δ₁) ((t₂ : ℝ) + δ₁) →
      T (kleinVal (α t)) ∉ U := fun t ht hmem ↦ hW_out_α t ht ((hU_mem_iff (α t)).mp hmem)
  obtain ⟨a', b', J_big, hJ_big, Φ_J, ha'_gt, ha'_lt, hb'_gt, hb'_lt, hJ_U, hγ_in_J, hγ_out_J,
    hΦ_J_fix, hΦ_J_lt⟩ := exists_seam_bigon_push_in_vertical_coords hP_convex hM_inv hM_escape
      hL hη hηw hm_in hM_disj hf hB hT_open hr_a hr_b hδ₁ hlo_pos hhi_lt hδ₁_ab hu_a hv_a
      hu_b hv_b hloc_a hloc_b himg_a himg_b hU_open hD_U hU_out
  -- Pull back `Φ_J` from `filledHull J_big ⊆ U` into `W ⊆ ℍ` and extend `G`-equivariantly.
  have hJ_ball : ∀ u : TauCeti.filledHull J_big, T.symm (u : ℂ) ∈ ball (0 : ℂ) 1 := fun u ↦ by
    obtain ⟨w, ⟨v, -, rfl⟩, hwEq⟩ := hJ_U u.2
    have : T.symm (u : ℂ) = (v : ℂ) := by rw [← hwEq, T.symm_apply_apply]
    rw [this]; exact v.2
  let ι : TauCeti.filledHull J_big → ℍ := fun u ↦ kleinHomeomorph.symm ⟨T.symm (u : ℂ), hJ_ball u⟩
  have hι_cont : Continuous ι :=
    kleinHomeomorph.symm.continuous.comp
      ((T.symm.continuous.comp continuous_subtype_val).subtype_mk hJ_ball)
  have hι_inj : Injective ι := fun u v huv ↦ Subtype.ext <| T.symm.injective <|
    congrArg Subtype.val (kleinHomeomorph.symm.injective huv)
  have hT_ι (u : TauCeti.filledHull J_big) : T (kleinVal (ι u)) = (u : ℂ) := by
    simp [ι, kleinVal_def]
  have hJ_cpt : IsCompact (TauCeti.filledHull J_big) :=
    Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨hJ_big.isClosed.isClosed_filledHull, TauCeti.isBounded_filledHull.mpr
        hJ_big.isCompact.isBounded⟩
  have : CompactSpace (TauCeti.filledHull J_big) := isCompact_iff_compactSpace.mp hJ_cpt
  have hι_open : IsOpen (ι '' ((Subtype.val ⁻¹' J_big : Set (TauCeti.filledHull J_big))ᶜ)) := by
    have h1 : ι '' ((Subtype.val ⁻¹' J_big : Set (TauCeti.filledHull J_big))ᶜ) =
        (fun z : ℍ ↦ T (kleinVal z)) ⁻¹' (TauCeti.filledHull J_big \ J_big) := by
      ext z; simp only [mem_image, mem_compl_iff, mem_preimage, Set.mem_sdiff]; constructor
      · rintro ⟨u, hu, rfl⟩; rw [hT_ι]; exact ⟨u.2, hu⟩
      · intro hz; refine ⟨⟨T (kleinVal z), hz.1⟩, hz.2, ?_⟩
        exact kleinHomeomorph.injective (Subtype.ext (by simp [ι, kleinVal_def]))
    rw [h1]
    exact hJ_big.isClosed.isOpen_filledHull_sdiff.preimage
      (T.continuous.comp (continuous_subtype_val.comp kleinHomeomorph.continuous))
  set Φ_H : TauCeti.AmbientIsotopy ℍ :=
    extendAmbientIsotopyFromCompact ι hι_cont hι_inj hι_open Φ_J hΦ_J_fix
  set K : Set ℍ := Set.range ι
  have hK_cpt : IsCompact K := isCompact_range hι_cont
  have hK_iff (z : ℍ) : z ∈ K ↔ T (kleinVal z) ∈ TauCeti.filledHull J_big := by
    constructor
    · rintro ⟨u, rfl⟩; rw [hT_ι]; exact u.2
    · intro hz; exact ⟨⟨T (kleinVal z), hz⟩,
        kleinHomeomorph.injective (Subtype.ext (by simp [ι, kleinVal_def]))⟩
  have hK_sub_W : K ⊆ W := fun z hz ↦ (hU_mem_iff z).mp (hJ_U ((hK_iff z).mp hz))
  have hK_disj_trans : ∀ h : G, h ≠ 1 → Disjoint (h • K) K := fun h hh ↦
    (hW_trans h hh).mono (smul_set_mono hK_sub_W) hK_sub_W
  have hΦ_H_out : ∀ (t : I) (z : ℍ), z ∉ K → Φ_H.toContinuousMap (t, z) = z := fun t z hz ↦
    extendAmbientIsotopyFromCompact_apply_out ι hι_cont hι_inj hι_open Φ_J hΦ_J_fix t hz
  set Φ_eq : TauCeti.AmbientIsotopy ℍ :=
    disjointTranslatesEquivariantIsotopy G hK_cpt hK_disj_trans Φ_H hΦ_H_out
  have hΦ_eq_equiv : IsEquivariantAmbientIsotopy G Φ_eq :=
    disjointTranslatesEquivariantIsotopy_isEquivariant G hK_cpt hK_disj_trans Φ_H hΦ_H_out
  have hΦ_eq_notMem : ∀ (t : I) (z : ℍ), z ∉ ⋃ h : G, h • K → Φ_eq.toContinuousMap (t, z) = z :=
    fun t z hz ↦ disjointTranslatesEquivariantIsotopy_apply_not_mem G hK_cpt hK_disj_trans
      Φ_H hΦ_H_out t hz
  have hint_inv : ∀ h : G, h • interior P_ext = interior P_ext := fun h ↦ by
    simpa [Set.image_smul, hP_inv h] using (Homeomorph.smul h).image_interior P_ext
  have hΦ_eq_out : ∀ (t : I) (z : ℍ), z ∉ interior P_ext → Φ_eq.toContinuousMap (t, z) = z := by
    intro t z hz; refine hΦ_eq_notMem t z ?_
    rw [mem_iUnion]; rintro ⟨h, w, hwK, rfl⟩
    exact hz (hint_inv h ▸ ⟨w, hW_intP (hK_sub_W hwK), rfl⟩)
  have hΦ_eq_M : ∀ (t : I) (z : ℍ), z ∈ M → Φ_eq.toContinuousMap (t, z) = z := by
    intro t z hzM; refine hΦ_eq_notMem t z ?_
    rw [mem_iUnion]; rintro ⟨h, w, hwK, rfl⟩
    have hwM : w ∈ M := by
      have : h⁻¹ • (h • w) ∈ h⁻¹ • M := ⟨_, hzM, rfl⟩
      rwa [inv_smul_smul, hM_inv h⁻¹] at this
    exact Set.disjoint_left.mp hW_M (hK_sub_W hwK) hwM
  have hstub_notMem : ∀ s ∈ Icc (-w₀) (-η) ∪ Icc (L_m + η) (L_m + w₀),
      geodesicLine m s ∉ ⋃ h : G, h • K := fun s hs hmem ↦ by
    obtain ⟨h, w, hwK, hwEq⟩ := mem_iUnion.mp hmem
    have h1 : w ∈ h⁻¹ • (geodesicLine m '' (Icc (-w₀) (-η) ∪ Icc (L_m + η) (L_m + w₀))) :=
      ⟨geodesicLine m s, ⟨s, hs, rfl⟩, by dsimp only at hwEq ⊢; rw [← hwEq, inv_smul_smul]⟩
    exact Set.disjoint_left.mp (hW_stubs h⁻¹) (hK_sub_W hwK) h1
  have hΦ_eq_stubs : ∀ (t : I), ∀ s ∈ Icc (-w₀) (-η) ∪ Icc (L_m + η) (L_m + w₀),
      Φ_eq.toContinuousMap (t, geodesicLine m s) = geodesicLine m s :=
    fun t s hs ↦ hΦ_eq_notMem t _ (hstub_notMem s hs)
  have hfin_eq (h : G) (z : ℍ) : Φ_eq.finalHomeomorph (h • z) = h • Φ_eq.finalHomeomorph z := by
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      (isEquivariantAmbientIsotopy_def G Φ_eq).mp hΦ_eq_equiv 1 h z,
      ← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply]
  have hfin_out (z : ℍ) (hz : z ∉ ⋃ h : G, h • K) : Φ_eq.finalHomeomorph z = z := by
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    exact hΦ_eq_notMem 1 z hz
  set f' : ℍ ≃ₜ ℍ := f.trans Φ_eq.finalHomeomorph
  -- Show `seamCrossings f' ⊂ seamCrossings f` and every crossing of `f'` avoids `⋃ h, h • K`.
  have hcross_prop : ∀ t ∈ seamCrossings G m L_m w₀ η f',
      t ∈ seamCrossings G m L_m w₀ η f ∧ α t ∉ ⋃ h : G, h • K := by
    intro t ht
    rw [seamCrossings_def] at ht ⊢
    rcases ht with ⟨htIoo, g, hg_mem⟩
    have hnot_iUnion : α t ∉ ⋃ h : G, h • K := by
      intro hmem
      obtain ⟨h, w, hwK, hwEq⟩ := mem_iUnion.mp hmem
      have hh1 : h = 1 := by_contra fun hne ↦
        Set.disjoint_left.mp (hW_other_C h⁻¹ (inv_ne_one.mpr hne)) (hK_sub_W hwK)
          ⟨α t, ⟨t, rfl⟩, by dsimp only at hwEq ⊢; rw [← hwEq, inv_smul_smul]⟩
      subst hh1; dsimp only at hwEq; rw [one_smul] at hwEq
      have hαt_K : α t ∈ K := hwEq ▸ hwK
      have ht_Icc : (t : ℝ) ∈ Icc a' b' := by_contra fun hnot ↦
        hγ_out_J t hnot ((hK_iff (α t)).mp hαt_K)
      have hαt_img : Φ_eq.finalHomeomorph (α t) =
          ι (Φ_J.finalHomeomorph ⟨T (kleinVal (α t)), hγ_in_J t ht_Icc⟩) := by
        rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
          TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
          disjointTranslatesEquivariantIsotopy_apply_mem G hK_cpt hK_disj_trans Φ_H hΦ_H_out
            1 hαt_K]
        have hι_pt : ι ⟨T (kleinVal (α t)), hγ_in_J t ht_Icc⟩ = α t :=
          kleinHomeomorph.injective (Subtype.ext (by simp [ι, kleinVal_def]))
        conv_lhs => rw [← hι_pt]
        exact extendAmbientIsotopyFromCompact_apply_in ι hι_cont hι_inj hι_open Φ_J hΦ_J_fix 1 _
      set y := Φ_eq.finalHomeomorph (α t)
      have hy_K : y ∈ K := hαt_img ▸ mem_range_self _
      have hy_re : (T (kleinVal y)).re < 0 := by
        rw [hαt_img, hT_ι]; exact hΦ_J_lt t ht_Icc (hγ_in_J t ht_Icc)
      have hgg₀ : g = g₀ := by_contra fun hne ↦
        Set.disjoint_left.mp (hW_other_m g hne) (hK_sub_W hy_K) hg_mem
      subst hgg₀
      have hy_re0 : (T (kleinVal y)).re = 0 := by
        rw [chordToVertical_re]
        have hL_y : y ∈ Set.range (geodesicLine k₀) := by
          rw [← smul_geodesicLine_range]; obtain ⟨q, hq, hqEq⟩ := hg_mem; dsimp only at hqEq
          rw [seamArc_def] at hq; obtain ⟨s, -, rfl⟩ := hq; exact ⟨geodesicLine m s, ⟨s, rfl⟩, hqEq⟩
        rw [(mem_range_geodesicLine_iff_cross2_kleinVal k₀ y).mp hL_y, mul_zero]
      linarith
    exact ⟨⟨htIoo, g, by simpa [f', α, hfin_out (α t) hnot_iUnion] using hg_mem⟩, hnot_iUnion⟩
  have hcross_sub : seamCrossings G m L_m w₀ η f' ⊆ seamCrossings G m L_m w₀ η f :=
    fun t ht ↦ (hcross_prop t ht).1
  have ht₁_in : t₁ ∈ seamCrossings G m L_m w₀ η f := ⟨⟨ht₁0, ht12.trans ht₂1⟩, g₀, ht1m⟩
  have ht₁_not : t₁ ∉ seamCrossings G m L_m w₀ η f' := fun hmem ↦
    (hcross_prop t₁ hmem).2 (mem_iUnion.mpr ⟨1, α t₁, (hK_iff (α t₁)).mpr
      (hγ_in_J t₁ ⟨ha'_lt.le, (show (t₁ : ℝ) < t₂ from ht12).le.trans hb'_gt.le⟩), one_smul ..⟩)
  have hncard_lt : (seamCrossings G m L_m w₀ η f').ncard < (seamCrossings G m L_m w₀ η f).ncard :=
    Set.ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨hcross_sub, fun hEq ↦ ht₁_not (hEq ▸ ht₁_in)⟩)
      hX_fin
  -- Verify `IsTransverseSeamMap` for `f'`.
  have hf'_trans : IsTransverseSeamMap G P_ext M m L_m w₀ η f' := by
    rw [isTransverseSeamMap_def]
    refine ⟨fun g z ↦ by simp [f', hf_eq, hfin_eq],
      fun z hz ↦ by
        simp only [f', Homeomorph.trans_apply, hf_out z hz]
        rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
        exact hΦ_eq_out 1 z hz,
      fun z hzM ↦ by
        simp only [f', Homeomorph.trans_apply, hf_M z hzM]
        rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
        exact hΦ_eq_M 1 z hzM,
      fun s hs ↦ by
        simp only [f', Homeomorph.trans_apply, hf_stubs s hs]
        rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
        exact hΦ_eq_stubs 1 s hs,
      ?_, ?_, hX_fin.subset hcross_sub, ?_⟩
    · obtain ⟨r₀', hr₀', hst₀'⟩ := local_range_eq_of_notMem_iUnion_smul hK_cpt Φ_eq.finalHomeomorph
        hfin_out (hstub_notMem (-η) (Or.inl ⟨by linarith, le_rfl⟩)) hr₀ hst₀
      exact ⟨u₀, hu₀B, r₀', hr₀', hcru₀, hst₀'⟩
    · obtain ⟨r₁', hr₁', hst₁'⟩ := local_range_eq_of_notMem_iUnion_smul hK_cpt Φ_eq.finalHomeomorph
        hfin_out (hstub_notMem (L_m + η) (Or.inr ⟨le_rfl, by linarith⟩)) hr₁ hst₁
      exact ⟨u₁, hu₁B, r₁', hr₁', hcru₁, hst₁'⟩
    · intro t ht g hmem
      have hnot := (hcross_prop t ⟨ht, g, hmem⟩).2
      have hαt_fix : f' (seamParam m (-η) (L_m + η) t) = α t := hfin_out (α t) hnot
      have hmem' : f (seamParam m (-η) (L_m + η) t) ∈ g • seamArc m (-w₀) (L_m + w₀) := by
        change α t ∈ _; rw [← hαt_fix]; exact hmem
      obtain ⟨r_l, hr_l, u, v, huB, hvB, hcru, hcrv, hloc⟩ := hf_loc t ht g hmem'
      obtain ⟨r_l', hr_l', hloc'⟩ := local_range_eq_of_notMem_iUnion_smul hK_cpt
        Φ_eq.finalHomeomorph hfin_out hnot hr_l hloc
      refine ⟨r_l', hr_l', u, v, huB, hvB, hcru, hcrv, ?_⟩
      dsimp only; rw [hαt_fix]; exact hloc'
  exact ⟨Φ_eq, hΦ_eq_equiv, hΦ_eq_out, hΦ_eq_M, hΦ_eq_stubs, hf'_trans, hncard_lt⟩

/-- **Step B (Innermost-Bigon Elimination for Transverse Orthogeodesic Seams)**:
given a transverse seam map `f : ℍ ≃ₜ ℍ`, produces a `G`-equivariant ambient isotopy `Φ` fixing
`(interior P_ext)ᶜ`, `M`, and the outer stubs pointwise such that `f.trans Φ.finalHomeomorph`
remains a transverse seam map and has `seamCrossings = ∅`. -/
theorem exists_equivariant_isotopy_no_seamCrossings
    {G : Subgroup PSL(2, ℝ)} [DiscreteTopology G]
    {P_ext M : Set ℍ} (hP_inv : ∀ g : G, g • P_ext = P_ext)
    (hP_convex : Convex ℝ (kleinVal '' interior P_ext))
    (hM_closed : IsClosed M) (hM_inv : ∀ g : G, g • M = M)
    (hM_escape : ∀ z ∈ M, ∃ C : Set ℍ, IsConnected C ∧ C ⊆ M ∧ z ∈ C ∧
      (C ∩ (interior P_ext)ᶜ).Nonempty)
    {m : PSL(2, ℝ)} {L_m w₀ η : ℝ} (hL : 0 < L_m) (hη : 0 < η) (hηw : η < w₀)
    (hm_in : geodesicLine m '' Ioo (-w₀) (L_m + w₀) ⊆ interior P_ext)
    (hm_ends : geodesicLine m (-w₀) ∉ interior P_ext ∧ geodesicLine m (L_m + w₀) ∉ interior P_ext)
    (hm_line : Set.range (geodesicLine m) ∩ interior P_ext ⊆ seamArc m (-w₀) (L_m + w₀))
    (hm_disj : ∀ g : G, g ≠ 1 → Disjoint (g • seamArc m (-w₀) (L_m + w₀))
      (seamArc m (-w₀) (L_m + w₀)))
    (hM_disj : Disjoint M (seamArc m (-w₀) (L_m + w₀)))
    {f : ℍ ≃ₜ ℍ} (hf : IsTransverseSeamMap G P_ext M m L_m w₀ η f) :
    ∃ Φ : TauCeti.AmbientIsotopy ℍ,
      IsEquivariantAmbientIsotopy G Φ ∧
      (∀ (t : I) (z : ℍ), z ∉ interior P_ext → Φ.toContinuousMap (t, z) = z) ∧
      (∀ (t : I) (z : ℍ), z ∈ M → Φ.toContinuousMap (t, z) = z) ∧
      (∀ (t : I), ∀ s ∈ Icc (-w₀) (-η) ∪ Icc (L_m + η) (L_m + w₀),
        Φ.toContinuousMap (t, geodesicLine m s) = geodesicLine m s) ∧
      IsTransverseSeamMap G P_ext M m L_m w₀ η (f.trans Φ.finalHomeomorph) ∧
      seamCrossings G m L_m w₀ η (f.trans Φ.finalHomeomorph) = ∅ := by
  have hrefl_tr (g : ℍ ≃ₜ ℍ) :
      g.trans (TauCeti.AmbientIsotopy.refl ℍ).finalHomeomorph = g := by
    ext z; simp [TauCeti.AmbientIsotopy.finalHomeomorph_refl]
  suffices h : ∀ (n : ℕ) (f : ℍ ≃ₜ ℍ), IsTransverseSeamMap G P_ext M m L_m w₀ η f →
      (seamCrossings G m L_m w₀ η f).ncard ≤ n →
      ∃ Φ : TauCeti.AmbientIsotopy ℍ,
        IsEquivariantAmbientIsotopy G Φ ∧
        (∀ (t : I) (z : ℍ), z ∉ interior P_ext → Φ.toContinuousMap (t, z) = z) ∧
        (∀ (t : I) (z : ℍ), z ∈ M → Φ.toContinuousMap (t, z) = z) ∧
        (∀ (t : I), ∀ s ∈ Icc (-w₀) (-η) ∪ Icc (L_m + η) (L_m + w₀),
          Φ.toContinuousMap (t, geodesicLine m s) = geodesicLine m s) ∧
        IsTransverseSeamMap G P_ext M m L_m w₀ η (f.trans Φ.finalHomeomorph) ∧
        seamCrossings G m L_m w₀ η (f.trans Φ.finalHomeomorph) = ∅ from h _ f hf le_rfl
  intro n; induction n with
  | zero =>
    intro f hf hn0
    have hfin := ((isTransverseSeamMap_def ..).mp hf).2.2.2.2.2.2.1
    have hemp := (Set.ncard_eq_zero hfin).mp (Nat.eq_zero_of_le_zero hn0)
    exact ⟨TauCeti.AmbientIsotopy.refl ℍ, isEquivariantAmbientIsotopy_refl G,
      fun _ _ _ ↦ TauCeti.AmbientIsotopy.refl_apply _,
      fun _ _ _ ↦ TauCeti.AmbientIsotopy.refl_apply _,
      fun _ _ _ ↦ TauCeti.AmbientIsotopy.refl_apply _,
      (hrefl_tr f).symm ▸ hf, (hrefl_tr f).symm ▸ hemp⟩
  | succ k ih =>
    intro f hf hle
    rcases (seamCrossings G m L_m w₀ η f).eq_empty_or_nonempty with hemp | hne
    · exact ⟨TauCeti.AmbientIsotopy.refl ℍ, isEquivariantAmbientIsotopy_refl G,
        fun _ _ _ ↦ TauCeti.AmbientIsotopy.refl_apply _,
        fun _ _ _ ↦ TauCeti.AmbientIsotopy.refl_apply _,
        fun _ _ _ ↦ TauCeti.AmbientIsotopy.refl_apply _,
        (hrefl_tr f).symm ▸ hf, (hrefl_tr f).symm ▸ hemp⟩
    · obtain ⟨Φ₁, hΦ₁_eq, hΦ₁_out, hΦ₁_M, hΦ₁_stubs, hf₁, hlt⟩ :=
        exists_equivariant_isotopy_reduce_seamCrossings hP_inv hP_convex hM_closed hM_inv
          hM_escape hL hη hηw hm_in hm_ends hm_line hm_disj hM_disj hf hne
      obtain ⟨Φ₂, hΦ₂_eq, hΦ₂_out, hΦ₂_M, hΦ₂_stubs, hf₂, hemp₂⟩ :=
        ih (f.trans Φ₁.finalHomeomorph) hf₁ (Nat.le_of_lt_succ (hlt.trans_le hle))
      have hfix (z : ℍ) (h1 : ∀ t : I, Φ₁.toContinuousMap (t, z) = z)
          (h2 : ∀ t : I, Φ₂.toContinuousMap (t, z) = z) (t : I) :
          (Φ₁.trans Φ₂).toContinuousMap (t, z) = z := by
        rw [TauCeti.AmbientIsotopy.trans_apply, h1 t, h2 t]
      have hcomp : f.trans (Φ₁.trans Φ₂).finalHomeomorph =
          (f.trans Φ₁.finalHomeomorph).trans Φ₂.finalHomeomorph := by
        ext z; simp [TauCeti.AmbientIsotopy.finalHomeomorph_trans]
      refine ⟨Φ₁.trans Φ₂, hΦ₁_eq.trans hΦ₂_eq,
        fun t z hz ↦ hfix z (fun s ↦ hΦ₁_out s z hz) (fun s ↦ hΦ₂_out s z hz) t,
        fun t z hzM ↦ hfix z (fun s ↦ hΦ₁_M s z hzM) (fun s ↦ hΦ₂_M s z hzM) t,
        fun t s hs ↦ hfix _ (fun u ↦ hΦ₁_stubs u s hs) (fun u ↦ hΦ₂_stubs u s hs) t,
        hcomp.symm ▸ hf₂, hcomp.symm ▸ hemp₂⟩

end SeamBigonElimination
end TauCeti.UpperHalfPlane
end
