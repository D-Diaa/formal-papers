module

public import PaperLib.Analysis.QuantitativeRectifiability.LpCoronaTree

/-!
# David–Semmes Corona Decomposition
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory

variable {m d : ℕ}

/-- Uniform finite-depth Carleson packing bound for the David–Semmes Corona stopping cubes. -/
theorem exists_corona_carleson_packing (hd : 1 ≤ d) {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin m))}
    (hE : IsADRegularSetWith d C E)
    (hLP : SatisfiesDiscreteLittlewoodPaleyBound d E)
    (T : DyadicCubeTree m E) :
    ∃ (ε R_diam M_tot : ℝ)
      (plane : ℤ → EuclideanSpace ℝ (Fin m) → Submodule ℝ (EuclideanSpace ℝ (Fin m))),
      0 < ε ∧ ε ≤ 1 / 1000 ∧ 10 ≤ R_diam ∧ 0 < M_tot ∧
      (let isGood := fun k x ↦
        ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin m)),
          IsBilateralFlat m d E x (christScale k) 32 ε x V
      (∀ k x, isGood k x → IsBilateralFlat m d E x (christScale k) 32 ε x (plane k x)) ∧
      (∀ (k₀ : ℤ) (x₀ : EuclideanSpace ℝ (Fin m)), x₀ ∈ T.net k₀ →
        ENNReal.ofReal (R_diam * christScale k₀) ≤ Metric.ediam E →
        ∀ (K : ℕ) (B : ℕ → Finset (EuclideanSpace ℝ (Fin m))),
          (∀ n ≤ K, ∀ z ∈ B n, z ∈ T.descFinset k₀ n x₀ ∧
            isStoppingCube T isGood plane (1 / 16) k₀ n z) →
          (∑ n ∈ Finset.range (K + 1), ∑ z ∈ B n, μH[d] (T.cube (k₀ + n) z)) ≤
            ENNReal.ofReal M_tot * μH[d] (T.cube k₀ x₀))) := by
  classical
  have hC := hE.pos_constant
  let η : ℝ := 1 / 16
  let c_lo := C⁻¹ * (1 / 16 : ℝ) ^ d
  let c_hi := (12 : ℝ) ^ d * C
  let ε_bdry := (η ^ 2 / 4) * c_lo / c_hi
  obtain ⟨τ₀, hτ₀, _, hbdry⟩ := T.exists_boundary_scale hE (by positivity : 0 < ε_bdry)
  obtain ⟨m_τ, hm_τ⟩ :=
    exists_pow_lt_of_lt_one (by positivity : 0 < τ₀ / 5) (by norm_num : (1 / 16 : ℝ) < 1)
  let ε := min (1 / 1000) ((1 / 16 : ℝ) ^ m_τ / 40)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 1000 := min_le_left _ _
  have hε2 : ε ≤ (1 / 16 : ℝ) ^ m_τ / 40 := min_le_right _ _
  obtain ⟨R_diam, M_bad, hR, hMb, hBWGL⟩ :=
    exists_bwgl_carleson_packing hE hLP T (A := 32) (ε := ε) (by norm_num) hε
  let isGood k x := ∃ V, IsBilateralFlat m d E x (christScale k) 32 ε x V
  let plane k x := if h : isGood k x then Classical.choose h else ⊥
  have hplane : ∀ k x, isGood k x → IsBilateralFlat m d E x (christScale k) 32 ε x (plane k x) :=
    fun k x h ↦ by simp only [plane, h, ↓reduceDIte]; exact Classical.choose_spec h
  let M_cor := c_hi * (M_bad + 1) / ((η ^ 2 / 4) * c_lo)
  refine ⟨ε, R_diam, M_cor + M_bad, plane, hε, hε1, hR, by positivity, hplane, ?_⟩
  intro k₀ x₀ hx₀ hscale K B hB
  let cTop := coronaTop T isGood plane η k₀
  have h10_d (r : ℕ) : ENNReal.ofReal (10 * christScale (k₀ + r)) ≤ Metric.ediam E :=
    (ENNReal.ofReal_le_ofReal <| by
      nlinarith only [hR, christScale_anti (show k₀ ≤ k₀ + r by omega),
        christScale_pos k₀]).trans hscale
  have h2_d (r : ℕ) : ENNReal.ofReal (2 * christScale (k₀ + r)) ≤ Metric.ediam E :=
    (ENNReal.ofReal_le_ofReal (by linarith [christScale_pos (k₀ + r)])).trans (h10_d r)
  let ω : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω0 : ω ≠ 0 :=
    (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
  have hvol3 : ∀ {k : ℤ} {z : EuclideanSpace ℝ (Fin m)} (u : EuclideanSpace ℝ (Fin d)),
      z ∈ T.net k → ENNReal.ofReal (2 * christScale k) ≤ Metric.ediam E →
      volume (Metric.ball u (3 * christScale k)) ≤
        ENNReal.ofReal c_hi * ω * μH[d] (T.cube k z) := by
    intro k z u hz h2s
    have hk := christScale_pos k
    have hEq : (3 * christScale k) ^ d = c_hi * (C⁻¹ * (christScale k / 4) ^ d) := by
      dsimp [c_hi]
      rw [mul_assoc, ← mul_assoc C, mul_inv_cancel₀ hC.ne', one_mul, ← mul_pow]
      congr 1; ring
    rw [Measure.addHaar_ball_of_pos volume u (by positivity), finrank_euclideanSpace_fin, hEq,
      ENNReal.ofReal_mul (by positivity), mul_right_comm]
    gcongr; exact (T.measure_cube_bounds hE hz h2s).1
  have hof_eq : ∀ {a b c e : ℝ} {x : ℝ≥0∞}, 0 ≤ a → 0 ≤ c → a * b = c * e →
      ENNReal.ofReal a * ω * (ENNReal.ofReal b * x) =
        ENNReal.ofReal c * (ENNReal.ofReal e * ω * x) := fun ha hc h ↦ by
    rw [mul_right_comm _ ω, ← mul_assoc, mul_right_comm _ ω, ← ENNReal.ofReal_mul ha, h,
      ENNReal.ofReal_mul hc]; ring
  let safeProj (k : ℤ) x (hV : Module.finrank ℝ (plane k x) = d) : Set (EuclideanSpace ℝ (Fin d)) :=
    {w | ∃ y ∈ T.cube k x, dist w (coordProj hV x y) < 25 * ε * christScale k}
  have hball3 : ∀ {V : Submodule ℝ (EuclideanSpace ℝ (Fin m))} (hV : Module.finrank ℝ V = d)
      {k : ℤ} {x z y : EuclideanSpace ℝ (Fin m)} {u : EuclideanSpace ℝ (Fin d)},
      y ∈ T.cube k z → dist u (coordProj hV x y) ≤ christScale k →
      u ∈ Metric.ball (coordProj hV x z) (3 * christScale k) := fun hV _ x z y u hy huy ↦
    Metric.mem_ball.mpr <| by
      linarith [Metric.mem_ball.mp (T.cube_subset_ball _ _ hy),
        dist_triangle u (coordProj hV x y) (coordProj hV x z), dist_coordProj_le hV x y z]
  let Bad n := (T.descFinset k₀ n x₀).filter fun z ↦ ¬ isGood (k₀ + n) z
  let Tops n := (T.descFinset k₀ n x₀).filter fun z ↦ cTop n z = some (n, z)
  have hBad_sum := hBWGL k₀ x₀ hx₀ hscale K Bad fun n _ z hz ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hz
    exact ⟨(T.mem_descFinset.mp h1).1, (T.mem_descFinset.mp h1).2, h2⟩
  let Dvol (p : Σ _ : ℕ, EuclideanSpace ℝ (Fin m)) :=
    if h : isGood (k₀ + p.1) p.2 then volume (safeProj (k₀ + p.1) p.2 (hplane _ _ h).1) else 0
  let F_K := (Finset.range (K + 1)).sigma Tops
  let BadAll := (Finset.range (K + 1)).sigma Bad
  have hDvol : ∀ p ∈ F_K, ENNReal.ofReal c_lo * ω * μH[d] (T.cube (k₀ + p.1) p.2) ≤ Dvol p ∧
      Dvol p < ⊤ := by
    rintro ⟨n, z⟩ hp
    simp only [F_K, Finset.mem_sigma, Tops, Finset.mem_filter] at hp
    obtain ⟨_, hz_d, hz_top⟩ := hp
    have hg := coronaTop_isGood_of_eq_some T isGood plane η k₀ hz_top
    have hz_net := (T.mem_descFinset.mp hz_d).1
    have hkn := christScale_pos (k₀ + n)
    have hfl := hplane _ _ hg
    simp only [Dvol, hg, ↓reduceDIte]
    refine ⟨?_, (measure_mono <| by
      rintro w ⟨y, hyQ, hwy⟩
      exact coordProj_self hfl.1 z ▸ hball3 hfl.1 hyQ (by nlinarith only [hwy, hε1, hkn])).trans_lt
      measure_ball_lt_top⟩
    have hEq : c_lo * (C * (2 * christScale (k₀ + n)) ^ d) = (christScale (k₀ + n) / 8) ^ d := by
      dsimp [c_lo]
      rw [← mul_assoc, mul_right_comm C⁻¹, inv_mul_cancel₀ hC.ne', one_mul, ← mul_pow]
      congr 1; ring
    calc ENNReal.ofReal c_lo * ω * μH[d] (T.cube (k₀ + n) z)
        ≤ ENNReal.ofReal c_lo * ω * ENNReal.ofReal (C * (2 * christScale (k₀ + n)) ^ d) := by
          gcongr; exact (T.measure_cube_bounds hE hz_net (h2_d n)).2
      _ = ENNReal.ofReal ((christScale (k₀ + n) / 8) ^ d) * ω := by
          conv_rhs => rw [← hEq, ENNReal.ofReal_mul (by positivity)]
          ring
      _ = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (christScale (k₀ + n) / 8)) := by
          rw [Measure.addHaar_ball_of_pos volume _ (by positivity), finrank_euclideanSpace_fin]
      _ ≤ _ := measure_mono fun w hw ↦ by
          have hzx : dist (z + subspaceEmbed hfl.1 w) z < christScale (k₀ + n) / 8 := by
            simpa [Metric.mem_ball, dist_eq_norm, (subspaceEmbed hfl.1).norm_map] using hw
          obtain ⟨y, hyE, hdy⟩ := hfl.2.2 _ (subspaceEmbed_mem hfl.1 w) (by linarith)
          refine ⟨y, T.ball_inter_subset_cube hE.isClosed hz_net
            ⟨hyE, Metric.mem_ball.mpr ?_⟩, ?_⟩
          · nlinarith only [hε1, hkn, hzx, hdy,
              dist_triangle y (z + subspaceEmbed hfl.1 w) z,
              dist_comm y (z + subspaceEmbed hfl.1 w)]
          · rw [← coordProj_subspaceEmbed hfl.1 z w]
            exact (dist_coordProj_le hfl.1 z _ y).trans_lt (by linarith [mul_pos hε hkn])
  let isChild (S R : Σ _ : ℕ, EuclideanSpace ℝ (Fin m)) := S.1 < R.1 ∧
    cTop (R.1 - 1) (T.parent (k₀ + (R.1 - 1 : ℕ)) R.2) = some (S.1, S.2)
  let StopAng S := F_K.filter (isChild S)
  let StopBad S := BadAll.filter (isChild S)
  let StopLeaf (S : Σ _ : ℕ, EuclideanSpace ℝ (Fin m)) :=
    (T.descFinset k₀ K x₀).filter fun z ↦ cTop K z = some (S.1, S.2)
  have htree : ∀ S ∈ F_K,
      Dvol S ≤ ENNReal.ofReal (η ^ 2 / 4) * Dvol S +
        ENNReal.ofReal (1 - η ^ 2 / 2) * ∑ R ∈ StopAng S, Dvol R +
        ENNReal.ofReal c_hi * ω *
          ((∑ R ∈ StopBad S, μH[d] (T.cube (k₀ + R.1) R.2)) +
            ∑ z ∈ StopLeaf S, μH[d] (T.cube (k₀ + K) z)) := by
    rintro ⟨nS, xS⟩ hS
    have hS' := hS
    simp only [F_K, Finset.mem_sigma, Finset.mem_range, Tops, Finset.mem_filter] at hS'
    obtain ⟨hnS_lt, hxS, htopS⟩ := hS'
    have hgS := coronaTop_isGood_of_eq_some T isGood plane η k₀ htopS
    have hflatS := hplane _ _ hgS
    have hxS_net := (T.mem_descFinset.mp hxS).1
    let kS : ℤ := k₀ + nS
    have hkS := christScale_pos kS
    let U₀ : Set (EuclideanSpace ℝ (Fin d)) :=
      {w | ∃ y ∈ T.cubeBdry kS xS (40 * ε),
        dist w (coordProj hflatS.1 xS y) < 25 * ε * christScale kS}
    let U₁ := ⋃ R ∈ StopAng ⟨nS, xS⟩, ⋃ (h : isGood (k₀ + R.1) R.2),
      transitionAffine hflatS.1 (hplane _ _ h).1 xS R.2 ''
        safeProj (k₀ + R.1) R.2 (hplane _ _ h).1
    let U₂ := ⋃ R ∈ StopBad ⟨nS, xS⟩,
      Metric.ball (coordProj hflatS.1 xS R.2) (3 * christScale (k₀ + R.1))
    let U₃ := ⋃ z ∈ StopLeaf ⟨nS, xS⟩,
      Metric.ball (coordProj hflatS.1 xS z) (3 * christScale (k₀ + K))
    have hcov : safeProj kS xS hflatS.1 ⊆ U₀ ∪ (U₁ ∪ (U₂ ∪ U₃)) := by
      intro u ⟨y₀, hy₀S, huy₀⟩
      by_cases hub : u ∈ U₀
      · exact Or.inl hub
      refine Or.inr ?_
      have hy₀_safe : ∀ w ∈ E, dist y₀ w < 40 * ε * christScale kS → w ∈ T.cube kS xS :=
        fun w hw hdw ↦ by
          obtain ⟨x', hx', hwx'⟩ := mem_iUnion₂.mp ((T.iUnion_cube_eq hE.isClosed kS).symm ▸ hw)
          exact by_contra fun h ↦ hub
            ⟨y₀, ⟨hy₀S, w, mem_iUnion₂.mpr ⟨x', ⟨hx', fun e ↦ h (e ▸ hwx')⟩, hwx'⟩, hdw⟩, huy₀⟩
      have hlift : ∀ {kR : ℤ} {zR y : EuclideanSpace ℝ (Fin m)} {c : ℝ}
          (hgR : isGood kR zR), y ∈ T.cube kR zR →
          subspaceAngle (plane kR zR) (plane kS xS) ≤ 1 / 8 →
          dist u (coordProj hflatS.1 xS y) ≤ c * ε * christScale kR → c ≤ 25 →
          ∃ w, coordProj hflatS.1 xS (zR + subspaceEmbed (hplane _ _ hgR).1 w) = u ∧
            dist w (coordProj (hplane _ _ hgR).1 zR y) ≤ (8 / 7) * (c + 1) * ε * christScale kR ∧
            ∃ y' ∈ E, dist y' y ≤ ((8 / 7) * (c + 1) + 2) * ε * christScale kR ∧
              dist u (coordProj hflatS.1 xS y') ≤ ε * christScale kR := by
        intro kR zR y c hgR hy hang hu hc
        have hfl := hplane _ _ hgR
        have hℓ := christScale_pos kR
        have hyb := Metric.mem_ball.mp (T.cube_subset_ball _ _ hy)
        obtain ⟨w, hw⟩ := exists_lift_coordProj_eq hflatS.1 hfl.1 (by linarith) xS zR u
        set p := zR + subspaceEmbed hfl.1 w
        set yp := zR + (plane kR zR).starProjection (y - zR)
        obtain ⟨z, hz, hdz⟩ := hfl.2.1 y (T.cube_subset_set hE.isClosed _ _ hy) (by linarith)
        have hf : dist y yp ≤ ε * christScale kR := by
          rw [dist_eq_norm, sub_add_eq_sub_sub]
          exact (norm_sub_starProjection_le_of_mem _ (y - zR) hz).trans
            (by rwa [← sub_add_eq_sub_sub, ← dist_eq_norm])
        have hsub : p - yp = subspaceEmbed hfl.1 (w - coordProj hfl.1 zR y) := by
          dsimp [p, yp]; rw [(subspaceEmbed hfl.1).map_sub, subspaceEmbed_coordProj]; abel
        have hd1 : dist (coordProj hflatS.1 xS p) (coordProj hflatS.1 xS yp) ≤
            (c + 1) * ε * christScale kR := by
          rw [hw]
          linarith [dist_triangle u (coordProj hflatS.1 xS y) (coordProj hflatS.1 xS yp),
            dist_coordProj_le hflatS.1 xS y yp]
        have hge := norm_transitionLinear_ge hflatS.1 hfl.1 (w - coordProj hfl.1 zR y)
        rw [norm_transitionLinear_eq, ← hsub, ← norm_coordProj_sub hflatS.1 xS p yp,
          ← dist_eq_norm, ← dist_eq_norm] at hge
        have hw1 : dist w (coordProj hfl.1 zR y) ≤ (8 / 7) * (c + 1) * ε * christScale kR := by
          nlinarith only [hge, hd1, hang, dist_nonneg (x := w) (y := coordProj hfl.1 zR y)]
        have hpy : dist p y ≤ ((8 / 7) * (c + 1) + 1) * ε * christScale kR := by
          have hp : dist p yp = dist w (coordProj hfl.1 zR y) := by
            rw [dist_eq_norm, hsub, (subspaceEmbed hfl.1).norm_map, ← dist_eq_norm]
          linarith [dist_triangle p yp y, dist_comm yp y]
        obtain ⟨y', hy'E, hdy'⟩ := hfl.2.2 _ (subspaceEmbed_mem hfl.1 w) <| by
          have h1 : ((8 / 7) * (c + 1) + 1) * (ε * christScale kR) ≤
              31 * (ε * christScale kR) := by nlinarith only [hc, mul_pos hε hℓ]
          linarith [dist_triangle p y zR, mul_le_mul_of_nonneg_right hε1 hℓ.le]
        refine ⟨w, hw, hw1, y', hy'E, by linarith [dist_triangle y' p y, dist_comm y' p], ?_⟩
        rw [← hw]; exact (dist_coordProj_le hflatS.1 xS p y').trans hdy'
      have hstop_mem : ∀ (dlen : ℕ) (zEnd : EuclideanSpace ℝ (Fin m)), nS + dlen ≤ K →
          zEnd ∈ T.descFinset kS dlen xS → cTop (nS + dlen) zEnd ≠ some (nS, xS) →
          ∀ y ∈ T.cube (kS + dlen) zEnd,
            dist u (coordProj hflatS.1 xS y) ≤ 16 * ε * christScale (kS + dlen) →
            u ∈ U₁ ∪ (U₂ ∪ U₃) := by
        intro dlen
        induction dlen with
        | zero =>
          intro z _ h1 h2 _ _ _
          exact absurd ((T.mem_descFinset.mp h1).2 ▸ htopS) h2
        | succ dl ih =>
          intro z hdK h1 h2 y hy huy
          obtain ⟨hz1, hz2⟩ := T.mem_descFinset.mp h1
          have hsh1 : kS + ((dl + 1 : ℕ) : ℤ) = (kS + dl) + 1 := by omega
          have hsh3 : kS + ((dl + 1 : ℕ) : ℤ) = k₀ + ((nS + dl + 1 : ℕ) : ℤ) := by omega
          let p := T.parent (kS + dl) z
          have hp_net : p ∈ T.net (kS + dl) := T.parent_mem _ z (hsh1 ▸ hz1)
          by_cases hp : cTop (nS + dl) p = some (nS, xS)
          · set r := nS + dl
            have hpar : cTop r (T.parent (k₀ + r) z) = some (nS, xS) := by
              rwa [← show kS + (dl : ℤ) = k₀ + r by omega]
            have hzR : z ∈ T.descFinset k₀ (r + 1) x₀ := T.mem_descFinset.mpr
              ⟨hsh3 ▸ hz1, by rw [show r + 1 = nS + (dl + 1) by omega, T.anc_add, hz2,
                (T.mem_descFinset.mp hxS).2]⟩
            have hyR : y ∈ T.cube (k₀ + (r + 1 : ℕ)) z := hsh3 ▸ hy
            have hkR := christScale_pos (k₀ + (r + 1 : ℕ))
            by_cases hgR : isGood (k₀ + (r + 1 : ℕ)) z
            · have htop_r : cTop (r + 1) z = some (r + 1, z) := by
                by_cases hang : subspaceAngle (plane (k₀ + (r + 1 : ℕ)) z) (plane kS xS) ≤ η
                · exact absurd (coronaTop_succ_of_good_some_le T isGood plane η k₀ r nS
                    hgR hpar hang) h2
                · exact coronaTop_succ_of_good_some_gt T isGood plane η k₀ r nS hgR hpar hang
              have hgP := coronaTop_isGood_of_eq_some T isGood plane η k₀ hpar
              have hang_PS :=
                (coronaTop_le_and_anc T isGood plane η k₀ hpar).2.2.2 (by norm_num [η])
              have hsh4 : (k₀ + (r : ℤ)) + 1 = k₀ + ((r + 1 : ℕ) : ℤ) := by omega
              have hang_RP := subspaceAngle_le_of_bilateralFlat (T.net_subset _ (hsh3 ▸ hz1)) hkR
                (by rw [← hsh4, christScale_succ]; ring)
                (by linarith [T.dist_parent_lt (k₀ + r) z (hsh4 ▸ hsh3 ▸ hz1),
                  christScale_pos (k₀ + r)])
                le_rfl hε (by linarith) (hplane _ _ hgP) (hplane _ _ hgR)
              obtain ⟨w, hw, hw_le, _⟩ := hlift hgR hyR (by
                dsimp [η] at hang_PS
                linarith [subspaceAngle_triangle (plane (k₀ + (r + 1 : ℕ)) z)
                  (plane (k₀ + r) (T.parent (k₀ + r) z)) (plane kS xS)]) (hsh3 ▸ huy) (by norm_num)
              refine Or.inl (mem_iUnion₂.mpr ⟨⟨r + 1, z⟩, ?_,
                mem_iUnion.mpr ⟨hgR, w, ⟨y, hyR,
                  hw_le.trans_lt (by linarith [mul_pos hε hkR])⟩, hw⟩⟩)
              simp only [StopAng, isChild, F_K, Tops, Finset.mem_filter, Finset.mem_sigma,
                Finset.mem_range, add_tsub_cancel_right]
              exact ⟨⟨by omega, hzR, htop_r⟩, by omega, hpar⟩
            · refine Or.inr (Or.inl (mem_iUnion₂.mpr ⟨⟨r + 1, z⟩, ?_,
                hball3 hflatS.1 hyR (by nlinarith only [hsh3 ▸ huy, hε1, hkR])⟩))
              simp only [StopBad, isChild, BadAll, Bad, Finset.mem_filter, Finset.mem_sigma,
                Finset.mem_range, add_tsub_cancel_right]
              exact ⟨⟨by omega, hzR, hgR⟩, by omega, hpar⟩
          · refine ih p (by omega) (T.mem_descFinset.mpr ⟨hp_net, hz2⟩) hp y ?_
              (huy.trans (mul_le_mul_of_nonneg_left (christScale_anti (by omega)) (by positivity)))
            rw [T.cube_eq_biUnion_descFinset 1 hp_net]
            exact mem_iUnion₂.mpr ⟨z, T.mem_descFinset.mpr
              ⟨by simpa only [Nat.cast_one] using hsh1 ▸ hz1, by simp [p, T.anc_succ]⟩,
              by simpa only [Nat.cast_one] using hsh1 ▸ hy⟩
      have hind : ∀ j ≤ K - nS, u ∈ U₁ ∪ (U₂ ∪ U₃) ∨ ∃ y ∈ T.cube kS xS,
          dist u (coordProj hflatS.1 xS y) ≤ ε * christScale (kS + j) ∧
          dist y y₀ ≤ (34 - 2 * (1 / 16 : ℝ) ^ j) * (ε * christScale kS) := by
        intro j
        induction j with
        | zero =>
          intro _
          have hangS := (coronaTop_le_and_anc T isGood plane η k₀ htopS).2.2.2 (by norm_num [η])
          obtain ⟨_, _, _, y₁, hy₁E, hd10, huy₁⟩ :=
            hlift hgS hy₀S (hangS.trans (by norm_num [η])) huy₀.le le_rfl
          exact Or.inr ⟨y₁, hy₀_safe y₁ hy₁E (by rw [dist_comm]; linarith [mul_pos hε hkS]),
            by simpa only [Nat.cast_zero, add_zero] using huy₁,
            by norm_num; linarith [mul_pos hε hkS]⟩
        | succ j ih =>
          intro hjK
          rcases ih (by omega) with h | ⟨yj, hyjS, huyj, hdyj⟩
          · exact Or.inl h
          obtain ⟨z1, hz1, hyjz1⟩ :=
            mem_iUnion₂.mp ((T.cube_eq_biUnion_descFinset (j + 1) hxS_net) ▸ hyjS)
          have hsh : kS + ((j + 1 : ℕ) : ℤ) = k₀ + ((nS + (j + 1) : ℕ) : ℤ) := by omega
          have hrel : christScale (kS + j) = 16 * christScale (kS + ((j + 1 : ℕ) : ℤ)) := by
            rw [show kS + ((j + 1 : ℕ) : ℤ) = (kS + j) + 1 by omega, christScale_succ]; ring
          by_cases hstay : cTop (nS + (j + 1)) z1 = some (nS, xS)
          · right
            have hg1 := coronaTop_isGood_of_eq_some T isGood plane η k₀ hstay
            have hang1 := (coronaTop_le_and_anc T isGood plane η k₀ hstay).2.2.2 (by norm_num [η])
            obtain ⟨_, _, _, yn, hynE, hstep, huyn⟩ := hlift hg1 (hsh ▸ hyjz1)
              (hang1.trans (by norm_num [η]))
              (huyj.trans_eq (show ε * christScale (kS + j) =
                16 * ε * christScale (k₀ + ((nS + (j + 1) : ℕ) : ℤ)) by rw [hrel, hsh]; ring))
              (by norm_num)
            rw [← hsh, christScale_add_nat, ← one_div] at hstep
            have hp : (1 / 16 : ℝ) ^ (j + 1) = (1 / 16 : ℝ) ^ j * (1 / 16) := pow_succ _ _
            have hnn : 0 < (1 / 16 : ℝ) ^ j := by positivity
            have hdrift : dist yn y₀ ≤
                (34 - 2 * (1 / 16 : ℝ) ^ (j + 1)) * (ε * christScale kS) := by
              nlinarith only [hstep, hdyj, hp, hnn, dist_triangle yn yj y₀, mul_pos hε hkS]
            exact ⟨yn, hy₀_safe yn hynE (by
              rw [dist_comm]; nlinarith only [hdrift, hp, hnn, mul_pos hε hkS]),
              hsh.symm ▸ huyn, hdrift⟩
          · exact Or.inl (hstop_mem (j + 1) z1 (by omega) hz1 hstay yj hyjz1
              (huyj.trans_eq (by rw [hrel]; ring)))
      rcases hind (K - nS) le_rfl with h | ⟨yK, hyKS, huyK, _⟩
      · exact h
      obtain ⟨zK, hzK, hyKzK⟩ :=
        mem_iUnion₂.mp ((T.cube_eq_biUnion_descFinset (K - nS) hxS_net) ▸ hyKS)
      have hshK : kS + ((K - nS : ℕ) : ℤ) = k₀ + K := by omega
      by_cases hleaf : cTop K zK = some (nS, xS)
      · have hzK_desc : zK ∈ T.descFinset k₀ K x₀ := T.mem_descFinset.mpr
          ⟨hshK ▸ (T.mem_descFinset.mp hzK).1, by
            rw [show K = nS + (K - nS) by omega, T.anc_add,
              (T.mem_descFinset.mp hzK).2, (T.mem_descFinset.mp hxS).2]⟩
        exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨zK, Finset.mem_filter.mpr ⟨hzK_desc, hleaf⟩,
          hball3 hflatS.1 (hshK ▸ hyKzK)
            (by rw [hshK] at huyK; nlinarith only [huyK, hε1, christScale_pos (k₀ + K)])⟩))
      · exact hstop_mem (K - nS) zK (by omega) hzK (by rwa [show nS + (K - nS) = K by omega])
          yK hyKzK (by linarith [mul_pos hε (christScale_pos (kS + (K - nS : ℕ)))])
    conv_lhs => simp only [Dvol, hgS, ↓reduceDIte]
    rw [mul_add, add_assoc]
    refine (measure_mono hcov).trans <| (measure_union_le _ _).trans <| add_le_add ?_ <|
      (measure_union_le _ _).trans <| add_le_add ?_ <| (measure_union_le _ _).trans <|
        add_le_add ?_ ?_
    · have hsq : christScale (kS + m_τ) = (1 / 16 : ℝ) ^ m_τ * christScale kS := by
        rw [christScale_add_nat, mul_comm, one_div]
      let Bm := (T.descFinset kS m_τ xS).filter fun z' ↦
        (T.cube (kS + m_τ) z' ∩ T.cubeBdry kS xS (40 * ε)).Nonempty
      have hBm : ∀ z' ∈ Bm, T.cube (kS + m_τ) z' ⊆ T.cubeBdry kS xS τ₀ := by
        intro z' hz' y' hy'
        obtain ⟨hz1, y₀, hy0, _, w, hw, hdw⟩ := Finset.mem_filter.mp hz'
        refine ⟨(T.cube_eq_biUnion_descFinset m_τ hxS_net).symm ▸ mem_iUnion₂.mpr ⟨z', hz1, hy'⟩,
          w, hw, ?_⟩
        have h1 := Metric.mem_ball.mp (T.cube_subset_ball _ z' hy')
        have h2 := Metric.mem_ball.mp (T.cube_subset_ball _ z' hy0)
        rw [hsq] at h1 h2
        nlinarith only [h1, h2, hdw, hε2, hm_τ, hkS,
          dist_triangle y' z' y₀, dist_triangle y' y₀ w, dist_comm z' y₀]
      have hbcov : U₀ ⊆
          ⋃ z' ∈ Bm, Metric.ball (coordProj hflatS.1 xS z') (3 * christScale (kS + m_τ)) := by
        rintro u ⟨y, hyb, huy⟩
        obtain ⟨z', hz1, hyz⟩ := mem_iUnion₂.mp ((T.cube_eq_biUnion_descFinset m_τ hxS_net) ▸ hyb.1)
        exact mem_iUnion₂.mpr ⟨z', Finset.mem_filter.mpr ⟨hz1, y, hyz, hyb⟩,
          hball3 hflatS.1 hyz (by rw [hsq]; nlinarith only [huy, hε, hε2, hkS])⟩
      refine (measure_mono hbcov).trans <| (measure_biUnion_finset_le Bm _).trans <|
        (Finset.sum_le_sum fun z' hz' ↦ hvol3 _ (T.mem_descFinset.mp (Finset.mem_filter.mp hz').1).1
          (by rw [show kS + m_τ = k₀ + ((nS + m_τ : ℕ) : ℤ) by omega]
              exact h2_d (nS + m_τ))).trans ?_
      rw [← Finset.mul_sum]
      have hBm_sum := (T.sum_measure_subset_descFinset_le hE m_τ (h10_d nS)
        (Finset.filter_subset _ _) hBm).trans (hbdry _ _ hxS_net (h10_d nS))
      refine (by gcongr : _ ≤
          ENNReal.ofReal c_hi * ω * (ENNReal.ofReal ε_bdry * μH[d] (T.cube kS xS))).trans ?_
      rw [hof_eq (by positivity) (by positivity) (mul_div_cancel₀ _ (by positivity))]
      gcongr; exact (hDvol _ hS).1
    · refine (measure_biUnion_finset_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ⟨n, z⟩ hR ↦ ?_
      simp only [StopAng, isChild, F_K, Finset.mem_filter, Finset.mem_sigma, Tops] at hR
      obtain ⟨⟨_, _, hz_top⟩, hn_pos, hpar⟩ := hR
      have hgR := coronaTop_isGood_of_eq_some T isGood plane η k₀ hz_top
      have hang : η < subspaceAngle (plane (k₀ + n) z) (plane kS xS) := by
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        by_contra hle
        have hstep := coronaTop_succ_of_good_some_le T isGood plane η k₀ n' nS hgR
          (by simpa only [add_tsub_cancel_right] using hpar) (not_lt.mp hle)
        exact absurd (Prod.mk.inj (Option.some.inj (hz_top.symm.trans hstep))).1 (by omega)
      conv_rhs => simp only [Dvol, hgR, ↓reduceDIte]
      exact (measure_mono (iUnion_subset fun _ ↦ Subset.rfl)).trans <|
        volume_image_transitionAffine_le hd hflatS.1 (hplane _ _ hgR).1 (by norm_num [η])
          (by norm_num [η]) hang xS z (safeProj (k₀ + n) z (hplane _ _ hgR).1)
    · exact (measure_biUnion_finset_le _ _).trans <| (Finset.sum_le_sum fun ⟨n, z⟩ hR ↦
        hvol3 _ (T.mem_descFinset.mp (Finset.mem_filter.mp
          (Finset.mem_sigma.mp (Finset.mem_filter.mp hR).1).2).1).1 (h2_d n)).trans_eq
        (Finset.mul_sum ..).symm
    · exact (measure_biUnion_finset_le _ _).trans <| (Finset.sum_le_sum fun z hz ↦
        hvol3 _ (T.mem_descFinset.mp (Finset.mem_filter.mp hz).1).1 (h2_d K)).trans_eq
        (Finset.mul_sum ..).symm
  have hsum_filt : ∀ {β : Type} (t : Finset β)
      (P : (Σ _ : ℕ, EuclideanSpace ℝ (Fin m)) → β → Prop) [∀ S, DecidablePred (P S)]
      (f : β → ℝ≥0∞), (∀ a b c, P a c → P b c → a = b) →
      ∑ S ∈ F_K, ∑ x ∈ t.filter (P S), f x ≤ ∑ x ∈ t, f x := fun t P _ f hP ↦ by
    rw [← Finset.sum_biUnion fun a _ b _ hne ↦ Finset.disjoint_left.mpr fun x h1 h2 ↦
      hne (hP a b x (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)]
    exact Finset.sum_le_sum_of_subset
      (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
  have hsum_Ang := hsum_filt F_K isChild Dvol
    fun ⟨_, _⟩ ⟨_, _⟩ _ h1 h2 ↦ by simpa using h1.2.symm.trans h2.2
  have hsum_Bad := (hsum_filt BadAll isChild (fun R ↦ μH[d] (T.cube (k₀ + R.1) R.2))
    fun ⟨_, _⟩ ⟨_, _⟩ _ h1 h2 ↦ by simpa using h1.2.symm.trans h2.2).trans
    ((Finset.sum_sigma ..).trans_le hBad_sum)
  have hsum_Leaf := (hsum_filt (T.descFinset k₀ K x₀) (fun S z ↦ cTop K z = some (S.1, S.2))
    (fun z ↦ μH[d] (T.cube (k₀ + K) z))
    fun ⟨_, _⟩ ⟨_, _⟩ _ h1 h2 ↦ by simpa using h1.symm.trans h2).trans <|
    T.sum_measure_subset_descFinset_le hE K (by simpa using h10_d 0) Subset.rfl fun z hz ↦
      (T.cube_eq_biUnion_descFinset K hx₀).symm ▸ subset_biUnion_of_mem hz
  have hTops_sum : ∑ n ∈ Finset.range (K + 1), ∑ z ∈ Tops n, μH[d] (T.cube (k₀ + n) z) ≤
      ENNReal.ofReal M_cor * μH[d] (T.cube k₀ x₀) := by
    set totalD := ∑ S ∈ F_K, Dvol S
    have hs := Finset.sum_le_sum htree
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    have htot_le : ENNReal.ofReal (η ^ 2 / 4) * totalD ≤
        ENNReal.ofReal c_hi * ω * (ENNReal.ofReal (M_bad + 1) * μH[d] (T.cube k₀ x₀)) := by
      refine (ENNReal.add_le_add_iff_left (a := ENNReal.ofReal (1 - η ^ 2 / 4) * totalD)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.sum_lt_top.mpr fun S hS ↦ (hDvol S hS).2).ne)).mp ?_
      rw [← add_mul, ← ENNReal.ofReal_add (by norm_num [η]) (by positivity),
        show (1 - η ^ 2 / 4) + η ^ 2 / 4 = 1 by ring, ENNReal.ofReal_one, one_mul]
      refine hs.trans ?_
      rw [show ENNReal.ofReal (1 - η ^ 2 / 4) * totalD =
          ENNReal.ofReal (η ^ 2 / 4) * totalD + ENNReal.ofReal (1 - η ^ 2 / 2) * totalD by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by norm_num [η])]; congr 2; ring]
      gcongr
      rw [ENNReal.ofReal_add hMb.le zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
      exact add_le_add hsum_Bad hsum_Leaf
    rw [← Finset.sum_sigma (s := Finset.range (K + 1)) (t := Tops)
      (f := fun p ↦ μH[d] (T.cube (k₀ + p.1) p.2))]
    refine (ENNReal.mul_le_mul_iff_right
      (mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity : 0 < (η ^ 2 / 4) * c_lo)).ne' hω0)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)).mp ?_
    calc ENNReal.ofReal ((η ^ 2 / 4) * c_lo) * ω * ∑ S ∈ F_K, μH[d] (T.cube (k₀ + S.1) S.2)
        = ENNReal.ofReal (η ^ 2 / 4) *
            (ENNReal.ofReal c_lo * ω * ∑ S ∈ F_K, μH[d] (T.cube (k₀ + S.1) S.2)) := by
          conv_lhs => rw [ENNReal.ofReal_mul (by positivity)]
          ring
      _ ≤ ENNReal.ofReal (η ^ 2 / 4) * totalD := by
          gcongr; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun S hS ↦ (hDvol S hS).1
      _ ≤ ENNReal.ofReal c_hi * ω * (ENNReal.ofReal (M_bad + 1) * μH[d] (T.cube k₀ x₀)) := htot_le
      _ = ENNReal.ofReal ((η ^ 2 / 4) * c_lo) * ω *
            (ENNReal.ofReal M_cor * μH[d] (T.cube k₀ x₀)) := by
          rw [hof_eq (a := c_hi) (c := (η ^ 2 / 4) * c_lo) (by positivity) (by positivity)
            (mul_div_cancel₀ _ (by positivity)).symm]; ring
  refine (Finset.sum_le_sum fun n hn ↦
    (Finset.sum_le_sum_of_subset (t := Bad n ∪ Tops n) fun z hz ↦ ?_).trans
      ((le_add_right le_rfl).trans_eq Finset.sum_union_inter)).trans ?_
  · obtain ⟨hd1, hst⟩ := hB n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) z hz
    exact hst.elim (fun h ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd1, h⟩))
      fun h ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hd1, h⟩)
  · rw [Finset.sum_add_distrib, add_comm M_cor, ENNReal.ofReal_add hMb.le (by positivity), add_mul]
    exact add_le_add hBad_sum hTops_sum

end MeasureTheory
