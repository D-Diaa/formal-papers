module

public import PaperLib.Analysis.QuantitativeRectifiability.ChristCubes
public import PaperLib.Analysis.QuantitativeRectifiability.ReflectionSymmetry
public import PaperLib.Analysis.QuantitativeRectifiability.LayerPotential

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Symmetry-Implies-Flatness and the Bilateral Weak Geometric Lemma
-/

@[expose] public section

open Set Metric MeasureTheory Measure Filter
open ENNReal (ofReal ofReal_mul ofReal_le_ofReal)
open scoped ENNReal NNReal Topology ContDiff

namespace MeasureTheory

variable {m : ℕ}

/-- Bilateral $\varepsilon$-flatness of $E$ near $p + V$ in $B(x_0, A t)$. -/
def IsBilateralFlat (m d : ℕ) (E : Set (EuclideanSpace ℝ (Fin m)))
    (x₀ : EuclideanSpace ℝ (Fin m)) (t A ε : ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (V : Submodule ℝ (EuclideanSpace ℝ (Fin m))) : Prop :=
  Module.finrank ℝ V = d ∧
    (∀ y ∈ E, dist y x₀ < A * t → ∃ z ∈ V, dist y (p + z) ≤ ε * t) ∧
    (∀ z ∈ V, dist (p + z) x₀ < A * t → ∃ y ∈ E, dist (p + z) y ≤ ε * t)

private lemma sym_flat {d : ℕ} {C A ε : ℝ} (hC : 0 < C) (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ R δ, 2 * A ≤ R ∧ 0 < δ ∧
      ∀ E x₀ t, IsADRegularSetWith d C E → x₀ ∈ E → 0 < t → ofReal (4 * R * t) ≤ ediam E →
        (∀ x ∈ E, dist x x₀ < R * t → ∀ y ∈ E, dist y x₀ < R * t →
          ∃ w ∈ E, dist ((2 : ℝ) • x - y) w ≤ δ * t) →
        ∃ V, IsBilateralFlat m d E x₀ t A ε x₀ V := by
  classical
  by_contra hfail
  push Not at hfail
  choose E x₀ t hE hx₀ ht hd hsym hnf using
    fun n : ℕ ↦ hfail (2 * A + n) ((n : ℝ) + 1)⁻¹ (by linarith) (by positivity)
  let σ n u := x₀ n + t n • u
  have hdσ n u v : dist (σ n u) (σ n v) = t n * dist u v := by
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg (ht n).le]
  have hd0 n u : dist (σ n u) (x₀ n) = t n * dist u 0 := by simpa [σ] using hdσ n u 0
  have hσi n y : σ n ((t n)⁻¹ • (y - x₀ n)) = y := by simp [σ, smul_smul, (ht n).ne']
  let E' n := {u | σ n u ∈ E n}
  have hcl n : IsClosed (E' n) := (hE n).isClosed.preimage (by fun_prop)
  have h0 n : 0 ∈ E' n := by simpa [E', σ] using hx₀ n
  let fn n u := infDist u (E' n)
  have hfl n x y : dist (fn n x) (fn n y) ≤ dist x y := by
    simpa using (lipschitz_infDist_pt (E' n)).dist_le_mul x y
  have hfb n u : fn n u ≤ dist u 0 := infDist_le_dist_of_mem (h0 n)
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq (EuclideanSpace ℝ (Fin m))
  obtain ⟨L, -, φ, hφ, hL⟩ :=
    (isCompact_univ_pi fun k ↦ isCompact_Icc (a := 0) (b := dist (q k) 0)).tendsto_subseq
      (x := fun n k ↦ fn n (q k)) fun n k _ ↦ ⟨infDist_nonneg, hfb n (q k)⟩
  have hCau x : CauchySeq (fun n ↦ fn (φ n) x) := Metric.cauchySeq_iff.mpr fun δ hδ ↦ by
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hq x (δ / 3) (by positivity)
    obtain ⟨N, hN⟩ :=
      Metric.cauchySeq_iff.mp (tendsto_pi_nhds.mp hL k).cauchySeq (δ / 3) (by positivity)
    exact ⟨N, fun n hn l hl ↦ by
      have h3 : dist (fn (φ n) (q k)) (fn (φ l) (q k)) < δ / 3 := hN n hn l hl
      linarith [dist_triangle4 (fn (φ n) x) (fn (φ n) (q k)) (fn (φ l) (q k)) (fn (φ l) x),
        dist_comm (fn (φ l) (q k)) (fn (φ l) x), hfl (φ n) x (q k), hfl (φ l) x (q k)]⟩
  choose g hg using fun x ↦ cauchySeq_tendsto_of_complete (hCau x)
  have hgl x y : dist (g x) (g y) ≤ dist x y :=
    le_of_tendsto ((hg x).dist (hg y)) (Eventually.of_forall fun n ↦ hfl (φ n) x y)
  have hgn x : 0 ≤ g x := ge_of_tendsto (hg x) (Eventually.of_forall fun _ ↦ infDist_nonneg)
  have hg0 : g 0 = 0 := tendsto_nhds_unique (hg 0) (by simp [fn, infDist_zero_of_mem (h0 _)])
  have hU M δ (hδ : 0 < δ) :
      ∀ᶠ n in atTop, ∀ x ∈ closedBall 0 M, |fn (φ n) x - g x| < δ := by
    obtain ⟨S, -, hS⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) M).elim_nhds_subcover
      (fun x ↦ ball x (δ / 3)) fun x _ ↦ ball_mem_nhds x (by positivity)
    refine ((Filter.eventually_all_finset S).mpr fun p _ ↦
      (hg p).eventually (ball_mem_nhds (g p) (by positivity : 0 < δ / 3))).mono fun n hn x hx ↦ ?_
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hS hx)
    rw [← Real.dist_eq]
    linarith [dist_triangle4 (fn (φ n) x) (fn (φ n) p) (g p) (g x), dist_comm (g p) (g x),
      hfl (φ n) x p, hgl x p, mem_ball.mp (hn p hp), mem_ball.mp hxp]
  have hφt : Tendsto (fun j ↦ (φ j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have hex n u : ∃ y ∈ E' n, fn n u = dist u y := (hcl n).exists_infDist_eq_dist ⟨0, h0 n⟩ u
  let F := {u | g u = 0}
  have hatt u : ∃ z ∈ F, dist u z = g u := by
    choose y hyE hyd using fun j ↦ hex (φ j) u
    have hyb j : y j ∈ closedBall 0 (2 * dist u 0) := mem_closedBall.mpr (by
      linarith [dist_triangle (y j) u 0, dist_comm (y j) u, hyd j ▸ hfb (φ j) u])
    obtain ⟨z, -, ψ, hψ, hψt⟩ := (isCompact_closedBall 0 (2 * dist u 0)).tendsto_subseq hyb
    exact ⟨z, le_antisymm (le_of_tendsto_of_tendsto ((hg z).comp hψ.tendsto_atTop)
        (by simpa using (tendsto_const_nhds (x := z)).dist hψt)
        (Eventually.of_forall fun j ↦ infDist_le_dist_of_mem (hyE (ψ j)))) (hgn z),
      tendsto_nhds_unique (tendsto_const_nhds.dist hψt)
        (by simpa [Function.comp_def, hyd] using (hg u).comp hψ.tendsto_atTop)⟩
  have hFE j M δ (hj : ∀ x ∈ closedBall 0 M, |fn (φ j) x - g x| < δ)
      {p} (hp : p ∈ F) (hM : p ∈ closedBall 0 M) : ∃ p' ∈ E' (φ j), dist p p' < δ := by
    obtain ⟨p', hp', hd⟩ := hex (φ j) p
    exact ⟨p', hp', hd ▸ by
      simpa [fn, show g p = 0 from hp, abs_of_nonneg (infDist_nonneg (x := p))] using hj p hM⟩
  have hEF j M δ (hj : ∀ x ∈ closedBall 0 M, |fn (φ j) x - g x| < δ)
      {y} (hy : y ∈ E (φ j)) (hb : dist y (x₀ (φ j)) ≤ M * t (φ j)) :
      ∃ z ∈ F, dist z 0 ≤ M + δ ∧ dist y (σ (φ j) z) < δ * t (φ j) := by
    let u := (t (φ j))⁻¹ • (y - x₀ (φ j))
    have hub : u ∈ closedBall 0 M :=
      mem_closedBall.mpr (by rw [← hσi (φ j) y, hd0] at hb; nlinarith [ht (φ j)])
    have hgu : g u < δ := by
      simpa [fn, infDist_zero_of_mem (show u ∈ E' (φ j) by simpa [E', u, hσi] using hy),
        abs_of_nonneg (hgn u)] using hj u hub
    obtain ⟨z, hz, hd⟩ := hatt u
    exact ⟨z, hz, by linarith [dist_triangle z u 0, dist_comm z u, mem_closedBall.mp hub], by
      rw [← hσi (φ j) y, hdσ, hd]; nlinarith [ht (φ j)]⟩
  have hFs : ∀ u ∈ F, ∀ v ∈ F, (2 : ℝ) • u - v ∈ F := by
    intro u hu v hv
    have hu0 : g u = 0 := hu
    have hv0 : g v = 0 := hv
    choose u' hu' hdu using fun j ↦ hex (φ j) u
    choose v' hv' hdv using fun j ↦ hex (φ j) v
    have h0' : Tendsto (fun j ↦ 2 * fn (φ j) u + fn (φ j) v + ((φ j : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [hu0, hv0] using (((hg u).const_mul 2).add (hg v)).add
        (tendsto_inv_atTop_zero.comp (hφt.atTop_add tendsto_const_nhds))
    refine le_antisymm (le_of_tendsto_of_tendsto (hg _) h0' ?_) (hgn _)
    filter_upwards [(hg u).eventually (Iio_mem_nhds (hu0.trans_lt zero_lt_one)),
      (hg v).eventually (Iio_mem_nhds (hv0.trans_lt zero_lt_one)),
      hφt.eventually_gt_atTop (max (dist u 0) (dist v 0) + 1)] with j hju hjv hjM
    have hbu {p p'} (hp : dist p 0 + 1 < φ j) (hd : dist p p' < 1) :
        dist (σ (φ j) p') (x₀ (φ j)) < (2 * A + φ j) * t (φ j) := by
      rw [hd0]; nlinarith [ht (φ j), dist_triangle p' p 0, dist_comm p' p]
    obtain ⟨w, hw, hdw⟩ := hsym (φ j) _ (hu' j)
      (hbu (by linarith [le_max_left (dist u 0) (dist v 0)]) (hdu j ▸ hju)) _ (hv' j)
      (hbu (by linarith [le_max_right (dist u 0) (dist v 0)]) (hdv j ▸ hjv))
    have hdw' : dist ((2 : ℝ) • u' j - v' j) ((t (φ j))⁻¹ • (w - x₀ (φ j))) ≤
        ((φ j : ℝ) + 1)⁻¹ := by
      rw [show (2 : ℝ) • σ (φ j) (u' j) - σ (φ j) (v' j) = σ (φ j) ((2 : ℝ) • u' j - v' j) by
        simp [σ, two_smul, smul_add, smul_sub]; abel, ← hσi (φ j) w, hdσ] at hdw
      nlinarith [ht (φ j)]
    have hdiff := (dist_sub_sub_le ((2 : ℝ) • u) v ((2 : ℝ) • u' j) (v' j)).trans_eq
      (by rw [dist_smul₀, Real.norm_ofNat])
    linarith [infDist_le_dist_of_mem (x := (2 : ℝ) • u - v)
        (show (t (φ j))⁻¹ • (w - x₀ (φ j)) ∈ E' (φ j) by simpa [E', hσi] using hw),
      dist_triangle ((2 : ℝ) • u - v) ((2 : ℝ) • u' j - v' j) ((t (φ j))⁻¹ • (w - x₀ (φ j))),
      hdu j, hdv j]
  have hFp : ∀ R r : ℝ, 0 < r → r ≤ R → ∀ S : Finset _, (∀ s ∈ S, s ∈ F ∧ s ∈ ball 0 R) →
      (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → r ≤ dist s₁ s₂) →
      (S.card : ℝ) ≤ (C ^ 2 * (6 : ℝ) ^ d) * (R / r) ^ d := by
    intro R r hr hrR S hSF hSs
    have hR : 0 < R := by linarith
    obtain ⟨j, hjU, hjR⟩ := ((hU R (r / 4) (by positivity)).and (hφt.eventually_gt_atTop R)).exists
    have htj := ht (φ j)
    let r' := (r / 2) * t (φ j)
    let R' := (R + r / 4) * t (φ j)
    choose u huE hcl using fun s : S ↦
      hFE j R (r / 4) hjU (hSF s.1 s.2).1 (ball_subset_closedBall (hSF s.1 s.2).2)
    let pt (s : S) := σ (φ j) (u s)
    have hsep (s₁ s₂ : S) (hne : s₁ ≠ s₂) : r' ≤ dist (pt s₁) (pt s₂) := by
      rw [hdσ]; dsimp [r']
      nlinarith [hSs s₁.1 s₁.2 s₂.1 s₂.2 (mt Subtype.ext hne), hcl s₁, hcl s₂,
        dist_triangle4 s₁.1 (u s₁) (u s₂) s₂.1, dist_comm (u s₂) s₂.1]
    have hinj : Function.Injective pt := fun s₁ s₂ h ↦ by_contra fun hne ↦ by
      linarith [h ▸ hsep s₁ s₂ hne, dist_self (pt s₂), show 0 < r' by positivity]
    have hbd := card_separated_inter_ball_le (hE (φ j)) (hx₀ (φ j)) (R := R') (r := r')
      (by positivity) (by positivity)
      ((ofReal_le_ofReal (by dsimp [R', r']; nlinarith)).trans (hd (φ j)))
      (S := Finset.univ.image pt) (fun w hw ↦ by
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hw
        exact ⟨huE s, mem_ball.mpr (by
          rw [hd0]; dsimp [R']
          nlinarith [dist_triangle (u s) s.1 0, dist_comm (u s) s.1,
            mem_ball.mp (hSF s.1 s.2).2, hcl s])⟩)
      (fun w₁ hw₁ w₂ hw₂ hne ↦ by
        obtain ⟨s₁, -, rfl⟩ := Finset.mem_image.mp hw₁
        obtain ⟨s₂, -, rfl⟩ := Finset.mem_image.mp hw₂
        exact hsep s₁ s₂ (ne_of_apply_ne pt hne))
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe,
      show (R' + r' / 2) / (r' / 2) = 4 * (R / r) + 2 by
        dsimp [R', r']; field_simp [hr.ne', htj.ne']; ring] at hbd
    calc (S.card : ℝ) ≤ C ^ 2 * (4 * (R / r) + 2) ^ d := hbd
      _ ≤ C ^ 2 * (6 * (R / r)) ^ d := by gcongr; linarith [(one_le_div hr).mpr hrR]
      _ = C ^ 2 * 6 ^ d * (R / r) ^ d := by rw [mul_pow]; ring
  have hFc : ∀ R r : ℝ, 0 < r → 4 * r ≤ R → ∀ S : Finset _, F ∩ closedBall 0 R ⊆ ⋃ p ∈ S, ball p r →
      (C⁻¹ * C⁻¹ * (1 / 8 : ℝ) ^ d) * (R / r) ^ d ≤ (S.card : ℝ) := by
    intro R r hr h4r S hSc
    have hR : 0 < R := by linarith
    obtain ⟨j, hjU, hjR⟩ := ((hU (R / 2) (min r (R / 2)) (lt_min hr (by linarith))).and
      (hφt.eventually_gt_atTop R)).exists
    have htj := ht (φ j)
    have hlow := card_cover_inter_closedBall_ge (hE (φ j)) (hx₀ (φ j))
      (R := (R / 2) * t (φ j)) (r := 2 * r * t (φ j)) (by positivity) (by positivity)
      ((ofReal_le_ofReal (by nlinarith)).trans (hd (φ j)))
      ((ofReal_le_ofReal (by nlinarith)).trans (hd (φ j)))
      (S := S.image (σ (φ j))) fun y ⟨hy, hb⟩ ↦ by
        obtain ⟨z, hz, hzb, hdyz⟩ := hEF j (R / 2) _ hjU hy (mem_closedBall.mp hb)
        obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp (hSc ⟨hz, mem_closedBall.mpr
          (by linarith [min_le_right r (R / 2)])⟩)
        exact mem_iUnion₂.mpr ⟨σ (φ j) p, Finset.mem_image_of_mem _ hp, mem_ball.mpr (by
          nlinarith [dist_triangle y (σ (φ j) z) (σ (φ j) p), hdσ (φ j) z p, mem_ball.mp hzp,
            min_le_left r (R / 2)])⟩
    rw [show (R / 2) * t (φ j) / (2 * (2 * r * t (φ j))) = 1 / 8 * (R / r) by
      field_simp [hr.ne', htj.ne']; ring, mul_pow, ← mul_assoc] at hlow
    exact hlow.trans (Nat.cast_le.mpr Finset.card_image_le)
  obtain ⟨V, hVd, hVe⟩ := exists_submodule_eq_of_reflectionSymmetric
    (c₁ := C⁻¹ * C⁻¹ * (1 / 8 : ℝ) ^ d) (C₁ := C ^ 2 * (6 : ℝ) ^ d) (by positivity) (by positivity)
    (isClosed_eq (Metric.continuous_iff.mpr fun x δ hδ ↦ ⟨δ, hδ, fun y hy ↦ (hgl y x).trans_lt hy⟩)
      continuous_const) hg0 hFs hFp hFc
  obtain ⟨j, hj⟩ := (hU A ε hε).exists
  refine hnf (φ j) V ⟨hVd, fun y hy hb ↦ ?_, fun z hz hb ↦ ?_⟩
  · obtain ⟨z, hz, -, hdyz⟩ := hEF j A ε hj hy hb.le
    exact ⟨t (φ j) • z, V.smul_mem _ (by rwa [← SetLike.mem_coe, hVe]), hdyz.le⟩
  · let u := (t (φ j))⁻¹ • z
    have hru : σ (φ j) u = x₀ (φ j) + z := by simp [σ, u, smul_smul, (ht (φ j)).ne']
    have hu : u ∈ F := by have h := V.smul_mem ((t (φ j))⁻¹) hz; rwa [← SetLike.mem_coe, hVe] at h
    obtain ⟨y', hy', hdu⟩ := hFE j A ε hj hu (mem_closedBall.mpr (by
      rw [← hru, hd0] at hb; nlinarith [ht (φ j)]))
    exact ⟨σ (φ j) y', hy', by rw [← hru, hdσ]; nlinarith [ht (φ j)]⟩

/-- Bilateral Weak Geometric Lemma: Carleson packing of non-bilaterally-flat Christ dyadic cubes. -/
theorem exists_bwgl_carleson_packing {d : ℕ} {C A ε : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin m))}
    (hE : IsADRegularSetWith d C E)
    (hLP : SatisfiesDiscreteLittlewoodPaleyBound d E)
    (T : DyadicCubeTree m E)
    (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ (R_diam M_bad : ℝ), 10 ≤ R_diam ∧ 0 < M_bad ∧
      ∀ (k₀ : ℤ) (x₀ : EuclideanSpace ℝ (Fin m)), x₀ ∈ T.net k₀ →
        ENNReal.ofReal (R_diam * christScale k₀) ≤ Metric.ediam E →
        ∀ (K : ℕ) (B : ℕ → Finset (EuclideanSpace ℝ (Fin m))),
          (∀ n ≤ K, ∀ z ∈ B n, z ∈ T.net (k₀ + n) ∧ T.anc k₀ n z = x₀ ∧
            ¬ ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin m)),
              IsBilateralFlat m d E z (christScale (k₀ + n)) A ε z V) →
          (∑ n ∈ Finset.range (K + 1), ∑ z ∈ B n, μH[d] (T.cube (k₀ + n) z)) ≤
            ENNReal.ofReal M_bad * μH[d] (T.cube k₀ x₀) := by
  classical
  have hC : 0 < C := hE.pos_constant
  obtain ⟨R, δ, hR_ge, hδ, hSF⟩ := sym_flat (m := m) (d := d) hC hA hε
  let ρ := δ / 8
  have hρ : 0 < ρ := by positivity
  obtain ⟨W, hWs, hWc⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) (2 * R)).diff
    (isOpen_ball (x := 0) (ε := 4 * ρ))).elim_nhds_subcover (fun w ↦ ball w ρ)
    fun w _ ↦ ball_mem_nhds w hρ
  let bm (w : W) : ContDiffBump w.1 := ⟨2 * ρ, 3 * ρ, by positivity, by linarith⟩
  let ψ (w : W) z := bm w z - bm w (-z)
  have hψk (w : W) : IsSmoothCompactOddKernel (ψ w) := isSmoothCompactOddKernel_iff.mpr
    ⟨(bm w).contDiff.sub ((bm w).contDiff.comp contDiff_neg),
      (bm w).hasCompactSupport.sub (by simpa [Function.comp_def] using
        (bm w).hasCompactSupport.comp_homeomorph (Homeomorph.neg _)),
      fun z ↦ by simp [ψ]⟩
  choose Cw hCp hCb using fun w : W ↦ (satisfiesDiscreteLittlewoodPaleyBound_iff.mp hLP).2 (hψk w)
  let Cs := ∑ w : W, Cw w
  have hCs : 0 ≤ Cs := Finset.sum_nonneg fun w _ ↦ (hCp w).le
  have hR : 0 < R := by linarith
  let Rd := max 10 (5 * R + 4 * ρ + 5)
  have hRd : 0 < Rd := by positivity
  have hRdg : 5 * R + 4 * ρ + 5 ≤ Rd := le_max_right _ _
  let Nov := C ^ 2 * (4 * R + 2 * ρ + 1) ^ d
  have hN : 0 < Nov := by positivity
  let cv := C⁻¹ * (ρ / 2) ^ d
  have hcv : 0 < cv := by positivity
  let cb := cv ^ 3 / (C * (2 : ℝ) ^ d)
  have hcb : 0 < cb := by positivity
  let Mb := Nov * (Cs + 1) * C ^ 2 * (4 * Rd) ^ d / cb
  refine ⟨Rd, Mb, le_max_left _ _, by positivity, fun k₀ x₀ hx₀ hsc K B hB ↦ ?_⟩
  let t₀ := christScale k₀
  have ht₀ : 0 < t₀ := christScale_pos k₀
  have hso {r : ℝ} (hr : r ≤ Rd * t₀) : ofReal r ≤ ediam E := (ofReal_le_ofReal hr).trans hsc
  have h2p (k : ℤ) : (2 : ℝ) ^ (-(-(4 * k))) = (christScale k)⁻¹ := by
    rw [neg_neg, christScale_eq_two_zpow, zpow_neg, inv_inv]
  let μE := μH[d].restrict E
  have hμb p r : μE (ball p r) = μH[d] (E ∩ ball p r) := by
    rw [Measure.restrict_apply measurableSet_ball, inter_comm]
  let B₂ := ball x₀ (Rd * t₀)
  let f := B₂.indicator (fun _ ↦ (1 : ℝ))
  have hfL : MemLp f 2 μE := memLp_indicator_const 2 measurableSet_ball.nullMeasurableSet 1
    (Or.inr (hE.measure_restrict_lt_top_of_isBounded isBounded_ball).ne)
  have hf2 : ∫⁻ y, ofReal (f y ^ 2) ∂μE ≤ ofReal (C * (Rd * t₀) ^ d) := by
    rw [show (fun y ↦ ofReal (f y ^ 2)) = B₂.indicator 1 from funext fun y ↦ by
        by_cases h : y ∈ B₂ <;> simp [f, h],
      lintegral_indicator_one measurableSet_ball, hμb]
    exact hE.upper_bound (T.net_subset k₀ hx₀) (by positivity) hsc
  let S (w : W) (j : ℤ) x := ∫ y, dyadicScaledKernel d (ψ w) j (x - y) * f y ∂μE
  let sq (w : W) (j : ℤ) x := ofReal (S w j x ^ 2)
  have hlv : ∀ n ≤ K, ofReal cb * (∑ z ∈ B n, μH[d] (T.cube (k₀ + n) z)) ≤
      ofReal Nov * ∑ w : W, ∫⁻ x', sq w (-(4 * (k₀ + n))) x' ∂μE := by
    intro n hnK
    let k : ℤ := k₀ + n
    let t := christScale k
    let ro := (R + ρ / 2) * t
    have ht : 0 < t := christScale_pos k
    have htl : t ≤ t₀ := christScale_anti (by omega)
    have hdi (a b : EuclideanSpace ℝ (Fin m)) : t * dist (t⁻¹ • a) (t⁻¹ • b) = dist a b := by
      rw [dist_smul₀, Real.norm_of_nonneg (inv_pos.mpr ht).le, mul_inv_cancel_left₀ ht.ne']
    have hρs : ofReal ((ρ / 2) * t) ≤ ediam E := hso (by nlinarith)
    have hst1 : ofReal cb * (∑ z ∈ B n, μH[d] (T.cube k z)) ≤
        ∑ z ∈ B n, ∑ w : W, ∫⁻ x' in ball z ro, sq w (-(4 * k)) x' ∂μE := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz ↦ ?_
      obtain ⟨hzn, hanc, hbad⟩ := hB n hnK z hz
      have hfs : ∃ x ∈ E, dist x z < R * t ∧ ∃ y ∈ E, dist y z < R * t ∧
          ∀ u ∈ E, δ * t < dist ((2 : ℝ) • x - y) u := by
        by_contra h; push Not at h
        exact hbad (hSF E z t hE (T.net_subset k hzn) ht (hso (by nlinarith)) h)
      obtain ⟨x, hxE, hxz, y, hyE, hyz, hfar⟩ := hfs
      let v := t⁻¹ • (x - y)
      have hdv : t * dist v 0 = dist x y := by
        simpa [v, dist_zero_right, dist_eq_norm] using hdi (x - y) 0
      obtain ⟨w₀, hw₀, hvw₀⟩ := mem_iUnion₂.mp (hWc ⟨mem_closedBall.mpr (by
        nlinarith [hdv, dist_triangle x z y, dist_comm z y]),
        by
          rw [mem_ball, not_lt]
          have h1 := hfar y hyE
          rw [dist_eq_norm, show (2 : ℝ) • x - y - y = (2 : ℝ) • (x - y) by
            rw [smul_sub, two_smul, two_smul]; abel, norm_smul, Real.norm_ofNat,
            ← dist_eq_norm] at h1
          dsimp [ρ]; nlinarith [hdv]⟩)
      let w : W := ⟨w₀, hw₀⟩
      have hvw : dist v w.1 < ρ := mem_ball.mp hvw₀
      have hwn : 4 * ρ ≤ ‖w.1‖ := by simpa [mem_ball] using (hWs w₀ hw₀).2
      have h2w : dist w.1 (-w.1) = 2 * ‖w.1‖ := by
        rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_ofNat]
      have h2x : (2 : ℝ) • x - y = x + t • v := by
        rw [smul_inv_smul₀ ht.ne', two_smul]; abel
      have hzx₀ : dist z x₀ ≤ 16 / 15 * t₀ := hanc ▸ T.dist_anc_le_const hzn
      refine le_trans ?_ (Finset.single_le_sum (f := fun w : W ↦
        ∫⁻ x' in ball z ro, sq w (-(4 * k)) x' ∂μE) (fun _ _ ↦ zero_le) (Finset.mem_univ w))
      have hpt : ∀ x' ∈ ball x ((ρ / 2) * t), cv ≤ S w (-(4 * k)) x' := by
        intro x' hx'b
        have hnn y' (hy' : y' ∈ E) :
            0 ≤ dyadicScaledKernel d (ψ w) (-(4 * k)) (x' - y') * f y' := by
          refine mul_nonneg ?_ (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y')
          rw [dyadicScaledKernel_apply, h2p]
          refine mul_nonneg (by positivity) ?_
          dsimp [ψ]
          rw [(bm w).zero_of_le_dist (x := -(t⁻¹ • (x' - y'))) (by
            have h1 := hdi (x' - y') (-(t • w.1))
            rw [smul_neg, inv_smul_smul₀ ht.ne', show dist (x' - y') (-(t • w.1)) =
              dist (x' + t • w.1) y' by rw [dist_eq_norm, dist_eq_norm]; congr 1; abel] at h1
            have h2 := dist_add_add_le x (t • v) x' (t • w.1)
            rw [dist_smul₀, Real.norm_of_nonneg ht.le, ← h2x] at h2
            rw [← dist_neg_neg _ w.1, neg_neg]; dsimp [bm, ρ] at hvw hx'b ⊢
            nlinarith [hfar y' hy', dist_triangle ((2 : ℝ) • x - y) (x' + t • w.1) y',
              dist_comm x x', mem_ball.mp hx'b]), sub_zero]
          exact (bm w).nonneg
        have hBy y' (hy'b : y' ∈ ball y ((ρ / 2) * t)) :
            dyadicScaledKernel d (ψ w) (-(4 * k)) (x' - y') * f y' = t⁻¹ ^ d := by
          let q := t⁻¹ • (x' - y')
          have h1 : dist q v < ρ := by
            nlinarith [hdi (x' - y') (x - y), dist_sub_sub_le x' y' x y,
              mem_ball.mp hx'b, mem_ball.mp hy'b]
          have hzw : dist q w.1 ≤ 2 * ρ := by linarith [dist_triangle q v w.1]
          have hb0 : bm w (-q) = 0 := (bm w).zero_of_le_dist (by
            rw [← dist_neg_neg _ w.1, neg_neg]; dsimp [bm]
            linarith [dist_triangle w.1 q (-w.1), dist_comm w.1 q])
          rw [show f y' = 1 from indicator_of_mem (mem_ball.mpr (by
              nlinarith [mem_ball.mp hy'b, dist_triangle y' y z, dist_triangle y' z x₀])) _,
            mul_one, dyadicScaledKernel_apply, h2p]
          dsimp [ψ]
          rw [(bm w).one_of_mem_closedBall (mem_closedBall.mpr hzw), hb0, sub_zero, mul_one]
        have hge := setIntegral_le_integral (s := ball y ((ρ / 2) * t))
          ((isADRegularSet_iff.mpr ⟨C, hE⟩).integrableOn_dyadicScaledKernel_mul
            (hψk w) hfL (-(4 * k)) x')
          (ae_restrict_of_forall_mem hE.isClosed.measurableSet hnn)
        rw [setIntegral_congr_fun measurableSet_ball hBy, setIntegral_const, smul_eq_mul,
          Measure.real, hμb] at hge
        have hlow := ENNReal.toReal_mono
          (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hE.upper_bound hyE (by positivity) hρs))
          (hE.lower_bound hyE (by positivity) hρs)
        rw [ENNReal.toReal_ofReal (by positivity)] at hlow
        exact ((show cv = C⁻¹ * ((ρ / 2) * t) ^ d * t⁻¹ ^ d by
          dsimp [cv]
          rw [mul_pow, inv_pow, ← mul_assoc, mul_inv_cancel_right₀ (by positivity)]).trans_le
          (mul_le_mul_of_nonneg_right hlow (by positivity))).trans hge
      have hEq : cb * (C * (2 * t) ^ d) = cv ^ 2 * (C⁻¹ * ((ρ / 2) * t) ^ d) := by
        dsimp [cb, cv]; rw [mul_pow, mul_pow]; field_simp [hC.ne']; ring
      calc ofReal cb * μH[d] (T.cube k z)
          ≤ ofReal cb * ofReal (C * (2 * t) ^ d) := by
            gcongr; exact (T.measure_cube_bounds hE hzn (hso (by nlinarith))).2
        _ = ofReal (cv ^ 2) * ofReal (C⁻¹ * ((ρ / 2) * t) ^ d) := by
            rw [← ofReal_mul hcb.le, hEq, ofReal_mul (by positivity)]
        _ ≤ ofReal (cv ^ 2) * μE (ball x ((ρ / 2) * t)) := by
            gcongr; rw [hμb]; exact hE.lower_bound hxE (by positivity) hρs
        _ = ∫⁻ _ in ball x ((ρ / 2) * t), ofReal (cv ^ 2) ∂μE := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x' in ball x ((ρ / 2) * t), sq w (-(4 * k)) x' ∂μE :=
            setLIntegral_mono' measurableSet_ball fun x' hx' ↦
              ofReal_le_ofReal (pow_le_pow_left₀ hcv.le (hpt x' hx') 2)
        _ ≤ ∫⁻ x' in ball z ro, sq w (-(4 * k)) x' ∂μE := lintegral_mono_set fun x' hx' ↦
            mem_ball.mpr (by dsimp [ro]; linarith [mem_ball.mp hx', dist_triangle x' x z])
    have hν : (∑ z ∈ B n, μE.restrict (ball z ro)) ≤ ofReal Nov • μE := by
      refine Measure.le_iff.mpr fun s hs ↦ ?_
      rw [sum_apply, smul_apply, smul_eq_mul]
      simp_rw [Measure.restrict_apply hs, inter_comm s, ← Measure.restrict_apply measurableSet_ball,
        ← lintegral_indicator_one measurableSet_ball]
      rw [← lintegral_finsetSum _ fun _ _ ↦ measurable_one.indicator measurableSet_ball]
      refine (lintegral_mono fun x' ↦ ?_).trans_eq (setLIntegral_const _ _)
      simp_rw [indicator_apply, Pi.one_apply]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← ENNReal.ofReal_natCast]
      refine ofReal_le_ofReal ?_
      let Sx := (B n).filter fun z ↦ x' ∈ ball z ro
      have hnet {z} (hz : z ∈ Sx) := (hB n hnK z (Finset.mem_filter.mp hz).1).1
      rcases Sx.eq_empty_or_nonempty with hemp | ⟨z₀, hz₀⟩
      · change (Sx.card : ℝ) ≤ Nov; simp [hemp, hN.le]
      · have hpk := card_separated_inter_ball_le hE (T.net_subset k (hnet hz₀))
          (R := (2 * R + ρ) * t) (r := t) (by positivity) ht (hso (by nlinarith))
          (S := Sx) (fun z hz ↦ ⟨T.net_subset k (hnet hz), by
            rw [mem_ball]; dsimp [Sx, ro] at hz hz₀
            linarith [mem_ball.mp (Finset.mem_filter.mp hz).2,
              mem_ball.mp (Finset.mem_filter.mp hz₀).2, dist_triangle z x' z₀, dist_comm z x']⟩)
          (fun z₁ hz₁ z₂ hz₂ ↦ T.net_separated k z₁ z₂ (hnet hz₁) (hnet hz₂))
        rwa [show ((2 * R + ρ) * t + t / 2) / (t / 2) = 4 * R + 2 * ρ + 1 by
          field_simp [ht.ne']; ring] at hpk
    refine hst1.trans ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ ↦ by
      rw [← lintegral_finsetSum_measure]
      exact (lintegral_mono' hν le_rfl).trans_eq (lintegral_smul_measure _ _)
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hcb).ne'
    ENNReal.ofReal_ne_top).mp ?_
  calc ofReal cb * (∑ n ∈ Finset.range (K + 1), ∑ z ∈ B n, μH[d] (T.cube (k₀ + n) z))
      ≤ ∑ n ∈ Finset.range (K + 1), ofReal Nov * ∑ w : W, ∫⁻ x', sq w (-(4 * (k₀ + n))) x' ∂μE :=
        by rw [Finset.mul_sum]
           exact Finset.sum_le_sum fun n hn ↦ hlv n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
    _ = ofReal Nov * ∑ w : W, ∑ n ∈ Finset.range (K + 1), ∫⁻ x', sq w (-(4 * (k₀ + n))) x' ∂μE :=
        by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ofReal Nov * ∑ w : W, ∑' j : ℤ, ∫⁻ x', sq w j x' ∂μE := by
        gcongr with w _
        rw [← Finset.sum_image (f := fun j ↦ ∫⁻ x', sq w j x' ∂μE)
          (g := fun n : ℕ ↦ -(4 * (k₀ + (n : ℤ)))) (fun a _ b _ h ↦ by dsimp at h; omega)]
        exact sum_le_tsum _
    _ ≤ ofReal Nov * ∑ w : W, (ofReal (Cw w) * ∫⁻ y, ofReal (f y ^ 2) ∂μE) := by
        gcongr with w _; exact hCb w hfL
    _ = ofReal Nov * ofReal Cs * ∫⁻ y, ofReal (f y ^ 2) ∂μE := by
        rw [← Finset.sum_mul, mul_assoc, ENNReal.ofReal_sum_of_nonneg fun w _ ↦ (hCp w).le]
    _ ≤ ofReal (Nov * Cs * (C * (Rd * t₀) ^ d)) := by
        rw [← ofReal_mul hN.le, ofReal_mul (by positivity : 0 ≤ Nov * Cs)]; gcongr
    _ ≤ ofReal ((cb * Mb) * (C⁻¹ * (t₀ / 4) ^ d)) := ofReal_le_ofReal (by
        rw [show cb * Mb = Nov * (Cs + 1) * C ^ 2 * (4 * Rd) ^ d from mul_div_cancel₀ _ hcb.ne',
          show Rd * t₀ = 4 * Rd * (t₀ / 4) by ring, mul_pow,
          show Nov * (Cs + 1) * C ^ 2 * (4 * Rd) ^ d * (C⁻¹ * (t₀ / 4) ^ d) =
            Nov * (Cs + 1) * (C * ((4 * Rd) ^ d * (t₀ / 4) ^ d)) by field_simp [hC.ne']]
        gcongr; linarith)
    _ ≤ ofReal cb * (ofReal Mb * μH[d] (T.cube k₀ x₀)) := by
        rw [ofReal_mul (by positivity), ofReal_mul hcb.le, mul_assoc]
        gcongr; exact (T.measure_cube_bounds hE hx₀ (hso (by nlinarith))).1

end MeasureTheory
