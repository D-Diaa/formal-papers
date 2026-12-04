module

public import PaperLib.Geometry.Riemannian.NashKuiperStage

import Mathlib.Analysis.SpecificLimits.Basic

public section

open Bundle Filter Function
open PaperLib.Geometry.Riemannian
open scoped ContDiff Manifold Topology

namespace TauCeti.NashKuiper

private theorem exists_sep_pos {M F : Type*} [TopologicalSpace M] [CompactSpace M]
    [NormedAddCommGroup F] {f g : M → F} (hf : Continuous f) (hg : Continuous g)
    (hi : Injective g) (j : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ r ≤ b ∧
      ∀ x y, ((1 : ℝ) / 2) ^ j ≤ dist (f x) (f y) → 8 * r ≤ dist (g x) (g y) := by
  by_cases h : {q : M × M | ((1 : ℝ) / 2) ^ j ≤ dist (f q.1) (f q.2)}.Nonempty
  · obtain ⟨q, hq, hm⟩ :=
      (isClosed_le continuous_const
        (continuous_dist.comp (hf.prodMap hf))).isCompact.exists_isMinOn
        h (continuous_dist.comp (hg.prodMap hg)).continuousOn
    let s := dist (g q.1) (g q.2)
    have : 0 < s := dist_pos.mpr fun h ↦
      (by positivity : (0 : ℝ) < ((1 : ℝ) / 2) ^ j).not_ge (by simpa [hi h] using hq)
    exact ⟨min b (s / 8), lt_min hb (by positivity), min_le_left _ _, fun x y h ↦ by
      linarith [min_le_right b (s / 8), show s ≤ dist (g x) (g y) from hm (a := (x, y)) h]⟩
  · exact ⟨b, hb, le_rfl, fun x y hx ↦ (h ⟨(x, y), hx⟩).elim⟩

theorem nashKuiper_c1_isometricEmbedding
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {N : ℕ} (hN : Module.finrank ℝ E + 1 ≤ N)
    {f₀ : M → EuclideanSpace ℝ (Fin N)}
    (hf₀ : IsStrictlyShortEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 f₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : M → EuclideanSpace ℝ (Fin N),
      IsIsometricEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 f ∧
        ∀ x : M, dist (f x) (f₀ x) < ε := by
  rcases isEmpty_or_nonempty M with _ | _
  · exact ⟨f₀, isIsometricEmbedding_iff.mpr ⟨hf₀.isSmoothEmbedding, isEmptyElim⟩, isEmptyElim⟩
  let n := Module.finrank ℝ E
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · have hs := Module.finrank_zero_iff.mp h0
    exact ⟨f₀, isIsometricEmbedding_iff.mpr ⟨hf₀.isSmoothEmbedding, fun x v w ↦ by
      have : Subsingleton (TangentSpace I x) := hs
      simp [Subsingleton.elim v 0, Subsingleton.elim w 0]⟩, fun _ ↦ by simpa using hε⟩
  obtain ⟨u, hu, hus, hud⟩ := exists_contMDiff_isStrictlyShortEmbedding_approx hf₀ (half_pos hε)
  obtain ⟨c, _, hc, _, hcb⟩ := exists_strictlyShort_constants hus
  obtain ⟨A⟩ := exists_adaptedAtlas (n := n) rfl hn hu hus
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn1
  have : (1 : ℝ) ≤ ((2 : ℝ) ^ n) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  let t : ℝ := min (1 / 2) (c ^ 2 / (9216 * ((n : ℝ) ^ 3 * ((2 : ℝ) ^ n) ^ 2)))
  have htp : 0 < t := lt_min (by norm_num) (by positivity)
  have htl : t ≤ 1 / 2 := min_le_left _ _
  have := (le_div_iff₀ (by positivity)).mp (min_le_right _ _ : t ≤ _)
  have h1t : 0 ≤ 1 - t := by linarith
  have h1t2 : 0 ≤ 1 - t / 2 := by linarith
  let S (k : ℕ) :=
    { p : (M → EuclideanSpace ℝ (Fin N)) × ℝ //
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ p.1 ∧ Injective p.1 ∧
      (∀ x (v : TangentSpace I x),
        |defectQuad I p.1 x v - (1 - t) ^ k * defectQuad I u x v| ≤
          (t * (1 - t) ^ k / (32 * (n : ℝ))) * defectQuad I u x v) ∧
      0 < p.2 ∧ ∀ x y, ((1 : ℝ) / 2) ^ k ≤ dist (u x) (u y) → 8 * p.2 ≤ dist (p.1 x) (p.1 y) }
  have hui := hus.isSmoothEmbedding.isEmbedding.injective
  obtain ⟨r0, hr0, h0, hs0⟩ :=
    exists_sep_pos hu.continuous hu.continuous hui 0 (by positivity : 0 < ε / 8)
  have hnext k (st : S k) : ∃ st' : S (k + 1),
      (∀ x, ‖st'.1.1 x - st.1.1 x‖ ≤ st.1.2) ∧
      (∀ x (v : TangentSpace I x), ‖mvfderiv I st'.1.1 x v - mvfderiv I st.1.1 x v‖ ≤
        ((A.m : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ n * 6 + 2)) * (1 - t / 2) ^ k * ‖v‖) ∧
      st'.1.2 ≤ st.1.2 / 2 := by
    obtain ⟨⟨f, r⟩, hm, hi, hv, hr, _⟩ := st
    obtain ⟨f', h1, h2, h3, h4, h5⟩ := exists_nashKuiperStage hn hN hu hus A hc
      (fun x v ↦ (hcb x v).1) htp htl
      (by field_simp; have : (1 : ℝ) ≤ (n : ℝ) ^ 3 * ((2 : ℝ) ^ n) ^ 2 := by nlinarith
          nlinarith)
      (Real.sqrt_le_iff.mpr ⟨by positivity, by
        rw [div_pow, div_pow]; field_simp
        nlinarith [show 0 ≤ t * ((2 : ℝ) ^ n) ^ 2 by positivity]⟩)
      (by field_simp; nlinarith [show 0 ≤ t * (n : ℝ) ^ 3 by positivity])
      k hm hi hv hr
    have : Real.sqrt (t * (1 - t) ^ k) ≤ (1 - t / 2) ^ k :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by
        rw [pow_right_comm, ← one_mul (((1 - t / 2) ^ 2) ^ k)]; gcongr <;> nlinarith⟩
    obtain ⟨r', h6, h7, h8⟩ :=
      exists_sep_pos hu.continuous h1.continuous h2 (k + 1) (half_pos hr)
    exact ⟨⟨⟨f', r'⟩, h1, h2, h5, h6, h8⟩, fun x ↦ (h3 x).le,
      fun x v ↦ (h4 x v).trans (by gcongr), h7⟩
  let seq : (k : ℕ) → S k := Nat.rec
    ⟨⟨u, r0⟩, hu, hui, fun x v ↦ by
      have := defectQuad_nonneg_of_short I hus x v
      exact le_trans (b := 0) (by simp) (by positivity), hr0, hs0⟩
    fun k st ↦ (hnext k st).choose
  let f k := (seq k).1.1
  let r k := (seq k).1.2
  have hs k := (hnext k (seq k)).choose_spec
  have hrk (m) : ∀ k, r (k + m) ≤ r m * ((1 : ℝ) / 2) ^ k := Nat.rec (by simp) fun k ih ↦ by
    rw [Nat.succ_add, pow_succ]
    linarith [((hs (k + m)).2.2 : r (k + m + 1) ≤ r (k + m) / 2)]
  have hra : Summable r := Summable.of_nonneg_of_le
    (fun k ↦ (seq k).2.2.2.2.1.le) (fun k ↦ hrk 0 k) (summable_geometric_two.mul_left _)
  obtain ⟨g, gc1, gt, gl⟩ := exists_contMDiff_one_limit_of_summable (f := f)
    (fun k ↦ (seq k).2.1.of_le (by simp)) (fun k ↦ (seq k).2.2.2.2.1.le) hra (fun _ ↦ by positivity)
    ((summable_geometric_of_lt_one h1t2 (by linarith)).mul_left _)
    (fun k ↦ (hs k).1) (fun k ↦ (hs k).2.1)
  have ht (m x) : dist (g x) (f m x) ≤ r m * 2 := (dist_eq_norm _ _).trans_le <| (gt m x).trans <|
    ((hra.comp_injective (add_left_injective m)).tsum_le_tsum (hrk m)
      (summable_geometric_two.mul_left _)).trans_eq (by rw [tsum_mul_left, tsum_geometric_two])
  have hq x (v : TangentSpace I x) : ‖v‖ ^ 2 - ‖mvfderiv I g x v‖ ^ 2 = 0 := abs_nonpos_iff.mp <|
    le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub ((gl x v).norm.pow 2)).abs
      ((summable_geometric_of_lt_one h1t (by linarith)).mul_left
        (2 * defectQuad I u x v)).tendsto_atTop_zero
      fun k ↦ by
        have := abs_le.mp ((seq k).2.2.2.1 x v)
        have := defectQuad_nonneg_of_short I hus x v
        have : t * (1 - t) ^ k / (32 * (n : ℝ)) ≤ (1 - t) ^ k := by
          field_simp; nlinarith [show 0 ≤ (1 - t) ^ k by positivity]
        rw [← defectQuad_apply, abs_le]; simp only [f]; constructor <;> nlinarith
  refine ⟨g, isIsometricEmbedding_of_isIsometricImmersion_of_injective
    ((isIsometricImmersion_iff_contMDiff_inner_mfderiv le_rfl).mpr ⟨gc1, fun x v w ↦ by
      have h1 := hq x (v + w)
      simp only [map_add, norm_add_sq_real] at h1
      rw [inner_mfderiv_eq_inner_mvfderiv]; linarith [hq x v, hq x w]⟩)
    (fun x y hxy ↦ by_contra fun hne ↦ by
      obtain ⟨j, hj⟩ := (summable_geometric_two.tendsto_atTop_zero.eventually (gt_mem_nhds
        (dist_pos.mpr fun h ↦ hne (hui h)))).exists
      have hy := ht j y; rw [← hxy] at hy
      linarith [(seq j).2.2.2.2.1, (seq j).2.2.2.2.2 x y hj.le, ht j x,
        dist_triangle_left (f j x) (f j y) (g x)]), fun x ↦ ?_⟩
  have : dist (g x) (u x) ≤ r0 * 2 := ht 0 x
  linarith [dist_triangle (g x) (u x) (f₀ x), hud x]

end TauCeti.NashKuiper
