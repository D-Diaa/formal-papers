module

public import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceLp.BallInflation

/-!
# Terminal Hölder Bound and Ball-Inflation Scale Telescoping

This module derives the terminal Hölder estimate `hardBallMultiPow_terminal_le` and iterates
`ball_inflation_step` across dyadic scales `levelScale K lvl` (`lvl = 0, ..., steps`) to obtain
`ball_inflation_telescope`, gaining an arbitrarily large negative power
`K ^ (-(steps + 4) * ε * p)` with a uniform prefactor independent of `steps`, `K`, `δ`, and
`C_dec`.

## Main declarations

* `MeasureTheory.hardBallMultiPow_terminal_le`: terminal Hölder estimate bounding
  `hardBallMultiPow p (levelScale K lvl)` via rescaled decoupling at `δ * (levelScale K lvl) ^ 2`.
* `MeasureTheory.ball_inflation_telescope`: iterated Bourgain–Demeter ball-inflation telescope at
  `p = 2 * (m + 2) / m`, yielding the decay factor `K ^ (-(steps + 4) * ε * p)`.
-/

open scoped ENNReal NNReal RealInnerProductSpace FourierTransform Pointwise SchwartzMap

@[expose] public section

namespace MeasureTheory

/-! ### Terminal Hölder Bound and Scale Telescoping -/

section TerminalAndTelescope

/-- Volume of a closed ball of radius `R > 0` in `ℝ^d` is at most `(2 * R)^d`. -/
private lemma volume_closedBall_le_two_mul_pow {d : ℕ} (w : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) :
    volume (Metric.closedBall w R) ≤ ENNReal.ofReal ((2 * R) ^ d) := by
  let box : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ i : Fin d, w i - R ≤ x i ∧ x i ≤ w i + R}
  have hsub : Metric.closedBall w R ⊆ box := fun x hx i ↦ by
    have hnorm : ‖x - w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hc : |x i - w i| ≤ R := by
      calc |x i - w i| = ‖(x - w) i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖x - w‖ := PiLp.norm_apply_le _ i
        _ ≤ R := hnorm
    exact ⟨by linarith [(abs_le.mp hc).1], by linarith [(abs_le.mp hc).2]⟩
  let eLp := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving eLp volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let boxPi : Set (Fin d → ℝ) := Set.univ.pi fun i : Fin d ↦ Set.Icc (w i - R) (w i + R)
  have hboxPi_meas : MeasurableSet boxPi := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hpre : eLp ⁻¹' boxPi = box := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc, box, boxPi, eLp,
      MeasurableEquiv.toLp_symm_apply]
    rfl
  calc volume (Metric.closedBall w R)
      ≤ volume box := measure_mono hsub
    _ = volume (eLp ⁻¹' boxPi) := by rw [hpre]
    _ = volume boxPi := hmp.measure_preimage hboxPi_meas.nullMeasurableSet
    _ = ∏ i : Fin d, ENNReal.ofReal ((w i + R) - (w i - R)) := by
        rw [volume_pi_pi]; simp_rw [Real.volume_Icc]
    _ = ENNReal.ofReal ((2 * R) ^ d) := by
        have hd : ∀ i : Fin d, (w i + R) - (w i - R) = 2 * R := fun i ↦ by ring
        simp_rw [hd]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ENNReal.ofReal_pow (by positivity)]

/-- **Terminal Hölder bound** at dyadic level `lvl` (`M = levelScale K lvl`) and critical
exponent `p = 2 * (m + 2) / m` for `m ≥ 1`: there exists `C_term > 0` depending only on `m`
such that whenever `1 ≤ K`, `0 < δ`, `0 ≤ D`, `2 * A * Real.sqrt δ ≤ (M : ℝ)⁻¹`, `𝓢` is a
`Real.sqrt δ`-quadratic packing, `f` satisfies `IsQuadSupported m s δ A 𝓢 f`, and global
$\ell^p(L^p)$ decoupling holds at the rescaled parameter `δ * M ^ 2` with constant `D`, the
multilinear quantity `hardBallMultiPow p M` is bounded by `C_term * (levelRatio K lvl) ^ 2 *
D ^ p` times the geometric mean of the bucket $L^p$ energies. -/
theorem hardBallMultiPow_terminal_le {m : ℕ} (hm : 1 ≤ m) :
    ∃ C_term : ℝ, 0 < C_term ∧ ∀ {s K lvl : ℕ} (hK : 1 ≤ K),
      ∀ {δ A D : ℝ}, 0 < δ → 0 ≤ D →
      2 * A * Real.sqrt δ ≤ (levelScale K lvl : ℝ)⁻¹ →
      ∀ {𝓢 : Finset (EuclideanSpace ℝ (Fin m))}, IsQuadPacking m (Real.sqrt δ) 𝓢 →
      ∀ {f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)},
        IsQuadSupported m s δ A 𝓢 f →
      ∀ (αc : Fin (m + 1) → (Fin m → Fin (2 * K))),
      let p : ℝ := 2 * ((m : ℝ) + 2) / (m : ℝ)
      (∀ (𝓢' : Finset (EuclideanSpace ℝ (Fin m))),
        IsQuadPacking m (Real.sqrt (δ * (levelScale K lvl : ℝ) ^ 2)) 𝓢' →
        ∀ g : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
          IsQuadSupported m s (δ * (levelScale K lvl : ℝ) ^ 2) A 𝓢' g →
          (∫⁻ x, ‖∑ c ∈ 𝓢', (g c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
            ENNReal.ofReal D *
              (∑ c ∈ 𝓢', ∫⁻ x, ‖(g c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p)) →
      hardBallMultiPow p (levelScale K lvl : ℝ)
          (fun j ↦ levelChildren m K lvl (αc j))
          (fun θ ↦ (gridPiece m (levelScale K lvl) (levelScale_pos (by omega : 0 < K) lvl)
            (A * Real.sqrt δ) 𝓢 f θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ≤
        ENNReal.ofReal (C_term * (levelRatio K lvl : ℝ) ^ 2 * D ^ p) *
          ∏ j : Fin (m + 1),
            (∑ c ∈ gridBucket m K (by omega : 0 < K) (A * Real.sqrt δ) 𝓢 (αc j),
              ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^
                (1 / ((m + 1 : ℕ) : ℝ)) := by
  let p : ℝ := 2 * ((m : ℝ) + 2) / (m : ℝ)
  let γ : ℝ := p / (2 * ((m + 1 : ℕ) : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have h2p_pos : 0 < 2 / p := by positivity
  have h1m2p_pos : 0 < 1 - 2 / p := by
    have hp2 : 2 < p := by dsimp [p]; rw [lt_div_iff₀ hm_pos]; linarith
    have : 2 / p < 1 := (div_lt_one hp_pos).mpr hp2
    linarith
  have h2p_add : 2 / p + (1 - 2 / p) = 1 := by ring
  let C_term : ℝ := ((2 : ℝ) ^ (m + 1)) ^ (p / 2)
  refine ⟨C_term, by dsimp [C_term]; positivity, ?_⟩
  intro s K lvl hK δ A D hδ hD hscale 𝓢 hpack f hf αc p' hdec
  have hK_pos : 0 < K := by omega
  set M : ℕ := levelScale K lvl
  have hM : 0 < M := levelScale_pos hK_pos lvl
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let g := fun θ ↦ (gridPiece m M hM (A * Real.sqrt δ) 𝓢 f θ :
    EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
  refine iSup_le fun v ↦ ?_
  -- Step 1: On each ball `B(w, M)`, Hölder (`2/p + (1 - 2/p) = 1`) bounds `ballL2Avg`
  -- by `LpAvg^(2/p)`.
  have hball_lp : ∀ (w : EuclideanSpace ℝ (Fin (m + 1))) (θ : Fin m → Fin (2 * M)),
      ballL2Avg (M : ℝ) w (g θ) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) ^ (1 - 2 / p) *
          (ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) *
            ∫⁻ x in Metric.closedBall w (M : ℝ), ‖g θ x‖ₑ ^ p) ^ (2 / p) := fun w θ ↦ by
    have hsplit : ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
        ‖g θ x‖ₑ ^ (2 : ℝ) = (‖g θ x‖ₑ ^ p) ^ (2 / p) * (1 : ℝ≥0∞) ^ (1 - 2 / p) := fun x ↦ by
      rw [ENNReal.one_rpow, mul_one, ← ENNReal.rpow_mul, mul_div_cancel₀ _ hp_pos.ne']
    have hhol := ennreal_lintegral_rpow_mul_rpow_le
      (μ := volume.restrict (Metric.closedBall w (M : ℝ)))
      (G := fun _ ↦ (1 : ℝ≥0∞))
      h2p_pos h1m2p_pos h2p_add
      ((gridPiece m M hM (A * Real.sqrt δ) 𝓢 f θ).continuous.measurable.eNorm.pow_const
        p).aemeasurable
      aemeasurable_const
    simp only [lintegral_const, Measure.restrict_apply_univ, one_mul] at hhol
    have hvol : ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) * volume (Metric.closedBall w (M : ℝ)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) := by
      calc ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) * volume (Metric.closedBall w (M : ℝ))
          ≤ ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) * ENNReal.ofReal ((2 * (M : ℝ)) ^ (m + 1)) :=
            mul_le_mul_right (volume_closedBall_le_two_mul_pow w hM_pos) _
        _ = ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) := by
            rw [← ENNReal.ofReal_mul (by positivity), mul_pow]
            congr 1; field_simp [(by positivity : (M : ℝ) ^ (m + 1) ≠ 0)]
    have hM_split : ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) =
        ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) ^ (2 / p) *
          ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) ^ (1 - 2 / p) := by
      rw [← ENNReal.rpow_add_of_nonneg (2 / p) (1 - 2 / p) h2p_pos.le h1m2p_pos.le,
        h2p_add, ENNReal.rpow_one]
    calc ballL2Avg (M : ℝ) w (g θ)
        = ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) *
            ∫⁻ x in Metric.closedBall w (M : ℝ),
              (‖g θ x‖ₑ ^ p) ^ (2 / p) * (1 : ℝ≥0∞) ^ (1 - 2 / p) := by
          change ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) * _ = _
          congr 1; exact lintegral_congr hsplit
      _ ≤ ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) *
            ((∫⁻ x in Metric.closedBall w (M : ℝ), ‖g θ x‖ₑ ^ p) ^ (2 / p) *
              volume (Metric.closedBall w (M : ℝ)) ^ (1 - 2 / p)) :=
          mul_le_mul_right hhol _
      _ = (ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) *
            volume (Metric.closedBall w (M : ℝ))) ^ (1 - 2 / p) *
          (ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) *
            ∫⁻ x in Metric.closedBall w (M : ℝ), ‖g θ x‖ₑ ^ p) ^ (2 / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ h1m2p_pos.le,
            ENNReal.mul_rpow_of_nonneg _ _ h2p_pos.le]
          conv_lhs => rw [hM_split]
          ring
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) ^ (1 - 2 / p) *
            (ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) *
              ∫⁻ x in Metric.closedBall w (M : ℝ), ‖g θ x‖ₑ ^ p) ^ (2 / p) :=
          mul_le_mul_left (ENNReal.rpow_le_rpow hvol h1m2p_pos.le) _
  -- Step 2: Sum over `θ ∈ levelChildren m K lvl (αc j)` using `(2/p, 1 - 2/p)` Hölder.
  let Bpj : EuclideanSpace ℝ (Fin (m + 1)) → Fin (m + 1) → ℝ≥0∞ := fun y j ↦
    ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) *
      ∑ θ ∈ levelChildren m K lvl (αc j),
        ∫⁻ x in Metric.closedBall (y + v j) (M : ℝ), ‖g θ x‖ₑ ^ p
  have hsum_j : ∀ y j, ∑ θ ∈ levelChildren m K lvl (αc j), ballL2Avg (M : ℝ) (y + v j) (g θ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (m + 1) * ((levelRatio K lvl : ℝ) ^ m)) ^ (1 - 2 / p) *
        Bpj y j ^ (2 / p) := fun y j ↦ by
    have hhol := ennreal_sum_rpow_mul_rpow_le (levelChildren m K lvl (αc j))
      h2p_pos h1m2p_pos h2p_add
      (fun θ ↦ ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) *
        ∫⁻ x in Metric.closedBall (y + v j) (M : ℝ), ‖g θ x‖ₑ ^ p)
      (fun _ ↦ (1 : ℝ≥0∞))
    have hcard : (∑ _θ ∈ levelChildren m K lvl (αc j), (1 : ℝ≥0∞)) =
        ENNReal.ofReal ((levelRatio K lvl : ℝ) ^ m) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_levelChildren hK_pos,
        ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, Nat.cast_pow]
    simp only [ENNReal.one_rpow, mul_one, hcard] at hhol
    calc ∑ θ ∈ levelChildren m K lvl (αc j), ballL2Avg (M : ℝ) (y + v j) (g θ)
        ≤ ∑ θ ∈ levelChildren m K lvl (αc j),
            ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) ^ (1 - 2 / p) *
              (ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) *
                ∫⁻ x in Metric.closedBall (y + v j) (M : ℝ), ‖g θ x‖ₑ ^ p) ^ (2 / p) :=
          Finset.sum_le_sum fun θ _ ↦ hball_lp (y + v j) θ
      _ = ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) ^ (1 - 2 / p) *
            ∑ θ ∈ levelChildren m K lvl (αc j),
              (ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) *
                ∫⁻ x in Metric.closedBall (y + v j) (M : ℝ), ‖g θ x‖ₑ ^ p) ^ (2 / p) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) ^ (1 - 2 / p) *
            ((∑ θ ∈ levelChildren m K lvl (αc j), ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) *
                ∫⁻ x in Metric.closedBall (y + v j) (M : ℝ), ‖g θ x‖ₑ ^ p) ^ (2 / p) *
              ENNReal.ofReal ((levelRatio K lvl : ℝ) ^ m) ^ (1 - 2 / p)) :=
          mul_le_mul_right hhol _
      _ = ENNReal.ofReal ((2 : ℝ) ^ (m + 1) * ((levelRatio K lvl : ℝ) ^ m)) ^ (1 - 2 / p) *
            Bpj y j ^ (2 / p) := by
          dsimp [Bpj]
          rw [← Finset.mul_sum, ENNReal.ofReal_mul (by positivity),
            ENNReal.mul_rpow_of_nonneg _ _ h1m2p_pos.le]
          ring
  -- Step 3: Raise to `γ`, take `∏_j`, integrate over `y` using `(m + 1)`-fold Hölder + Tonelli.
  have h2pγ : (2 / p) * γ = 1 / ((m + 1 : ℕ) : ℝ) := by
    dsimp [γ]; field_simp [hp_pos.ne', (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0)]
  have h1m2p_exp : (1 - 2 / p) * (((m + 1 : ℕ) : ℝ) * γ) = p / 2 - 1 := by
    dsimp [γ]; field_simp [hp_pos.ne', (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0)]
  have hrat_exp : (m : ℝ) * (p / 2 - 1) = 2 := by
    dsimp [p]; field_simp [hm_pos.ne']; ring
  have hBpj_meas : ∀ j, Measurable fun y ↦ Bpj y j := fun j ↦ by
    refine (Finset.measurable_sum _ fun θ _ ↦ ?_).const_mul _
    have heq : (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
          ∫⁻ x in Metric.closedBall (y + v j) (M : ℝ), ‖g θ x‖ₑ ^ p) =
        fun y ↦ ∫⁻ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (M : ℝ),
          ‖g θ (u + (y + v j))‖ₑ ^ p := by
      ext y
      have hpre : (fun u : EuclideanSpace ℝ (Fin (m + 1)) ↦ u + (y + v j)) ⁻¹'
          Metric.closedBall (y + v j) (M : ℝ) =
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (M : ℝ) := by
        ext u; simp [Metric.mem_closedBall, dist_eq_norm]
      rw [← hpre]
      exact ((measurePreserving_add_right volume (y + v j)).setLIntegral_comp_preimage_emb
        (measurableEmbedding_addRight _) (fun x ↦ ‖g θ x‖ₑ ^ p) _).symm
    rw [heq]
    have hm : Measurable fun p0 : EuclideanSpace ℝ (Fin (m + 1)) ×
        EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖g θ (p0.2 + (p0.1 + v j))‖ₑ ^ p :=
      (((gridPiece m M hM (A * Real.sqrt δ) 𝓢 f θ).continuous.comp
        (continuous_snd.add (continuous_fst.add continuous_const))).measurable.eNorm.pow_const p)
    exact hm.lintegral_prod_right'
  have hBpj_int : ∀ j : Fin (m + 1), ∫⁻ y, Bpj y j ≤
      ENNReal.ofReal ((2 : ℝ) ^ (m + 1) * D ^ p) *
        ∑ c ∈ gridBucket m K hK_pos (A * Real.sqrt δ) 𝓢 (αc j),
          ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := fun j ↦ by
    have hθ_ton : ∀ θ ∈ levelChildren m K lvl (αc j),
        ∫⁻ y, ∫⁻ x in Metric.closedBall (y + v j) (M : ℝ), ‖g θ x‖ₑ ^ p ≤
          ENNReal.ofReal ((2 * (M : ℝ)) ^ (m + 1)) * ∫⁻ x, ‖g θ x‖ₑ ^ p := fun θ _ ↦ by
      have hrew : (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
            ∫⁻ x in Metric.closedBall (y + v j) (M : ℝ), ‖g θ x‖ₑ ^ p) =
          fun y ↦ ∫⁻ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (M : ℝ),
            ‖g θ (u + (y + v j))‖ₑ ^ p := by
        ext y
        have hpre : (fun u : EuclideanSpace ℝ (Fin (m + 1)) ↦ u + (y + v j)) ⁻¹'
            Metric.closedBall (y + v j) (M : ℝ) =
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (M : ℝ) := by
          ext u; simp [Metric.mem_closedBall, dist_eq_norm]
        rw [← hpre]
        exact ((measurePreserving_add_right volume (y + v j)).setLIntegral_comp_preimage_emb
          (measurableEmbedding_addRight _) (fun x ↦ ‖g θ x‖ₑ ^ p) _).symm
      rw [hrew]
      have hm_prod : AEMeasurable (fun p0 : EuclideanSpace ℝ (Fin (m + 1)) ×
          EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖g θ (p0.2 + (p0.1 + v j))‖ₑ ^ p)
          (volume.prod
            (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (M : ℝ)))) :=
        (((gridPiece m M hM (A * Real.sqrt δ) 𝓢 f θ).continuous.comp
          (continuous_snd.add (continuous_fst.add continuous_const))).measurable.eNorm.pow_const
            p).aemeasurable
      rw [lintegral_lintegral_swap hm_prod]
      have hinner : ∀ u : EuclideanSpace ℝ (Fin (m + 1)),
          ∫⁻ y, ‖g θ (u + (y + v j))‖ₑ ^ p = ∫⁻ x, ‖g θ x‖ₑ ^ p := fun u ↦ by
        have heq : (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖g θ (u + (y + v j))‖ₑ ^ p) =
            fun y ↦ ‖g θ (y + (u + v j))‖ₑ ^ p := by ext y; congr 2; abel_nf
        rw [heq]
        exact lintegral_add_right_eq_self (fun x ↦ ‖g θ x‖ₑ ^ p) (u + v j)
      simp_rw [hinner, lintegral_const, Measure.restrict_apply_univ, mul_comm _ (volume _)]
      exact mul_le_mul_left (volume_closedBall_le_two_mul_pow 0 hM_pos) _
    have hθ_dec : ∀ θ ∈ levelChildren m K lvl (αc j),
        ∫⁻ x, ‖g θ x‖ₑ ^ p ≤ ENNReal.ofReal (D ^ p) *
          ∑ c ∈ gridBucket m M hM (A * Real.sqrt δ) 𝓢 θ,
            ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := fun θ _ ↦ by
      have hd := gridPiece_eLpNorm_le_of_decoupling hM hδ hp_pos hscale hpack hf θ hdec
      have hpow := ENNReal.rpow_le_rpow hd hp_pos.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one, ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg hD hp_pos.le] at hpow
      exact hpow
    have hmeas_θ : ∀ θ ∈ levelChildren m K lvl (αc j),
        Measurable fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
          ∫⁻ x in Metric.closedBall (y + v j) (M : ℝ), ‖g θ x‖ₑ ^ p := fun θ _ ↦ by
      have heq : (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
            ∫⁻ x in Metric.closedBall (y + v j) (M : ℝ), ‖g θ x‖ₑ ^ p) =
          fun y ↦ ∫⁻ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (M : ℝ),
            ‖g θ (u + (y + v j))‖ₑ ^ p := by
        ext y
        have hpre : (fun u : EuclideanSpace ℝ (Fin (m + 1)) ↦ u + (y + v j)) ⁻¹'
            Metric.closedBall (y + v j) (M : ℝ) =
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (M : ℝ) := by
          ext u; simp [Metric.mem_closedBall, dist_eq_norm]
        rw [← hpre]
        exact ((measurePreserving_add_right volume (y + v j)).setLIntegral_comp_preimage_emb
          (measurableEmbedding_addRight _) (fun x ↦ ‖g θ x‖ₑ ^ p) _).symm
      rw [heq]
      exact (((gridPiece m M hM (A * Real.sqrt δ) 𝓢 f θ).continuous.comp
        (continuous_snd.add (continuous_fst.add continuous_const))).measurable.eNorm.pow_const
          p).lintegral_prod_right'
    dsimp [Bpj]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ hmeas_θ]
    calc ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) *
          ∑ θ ∈ levelChildren m K lvl (αc j),
            ∫⁻ y, ∫⁻ x in Metric.closedBall (y + v j) (M : ℝ), ‖g θ x‖ₑ ^ p
        ≤ ENNReal.ofReal (((M : ℝ) ^ (m + 1))⁻¹) *
            ∑ θ ∈ levelChildren m K lvl (αc j),
              ENNReal.ofReal ((2 * (M : ℝ)) ^ (m + 1)) * ∫⁻ x, ‖g θ x‖ₑ ^ p :=
          mul_le_mul_right (Finset.sum_le_sum hθ_ton) _
      _ = ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) *
            ∑ θ ∈ levelChildren m K lvl (αc j), ∫⁻ x, ‖g θ x‖ₑ ^ p := by
          rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_pow]
          congr 2; field_simp [(by positivity : (M : ℝ) ^ (m + 1) ≠ 0)]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) *
            ∑ θ ∈ levelChildren m K lvl (αc j), ENNReal.ofReal (D ^ p) *
              ∑ c ∈ gridBucket m M hM (A * Real.sqrt δ) 𝓢 θ,
                ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p :=
          mul_le_mul_right (Finset.sum_le_sum hθ_dec) _
      _ = ENNReal.ofReal ((2 : ℝ) ^ (m + 1) * D ^ p) *
            ∑ c ∈ gridBucket m K hK_pos (A * Real.sqrt δ) 𝓢 (αc j),
              ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := by
          rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            sum_levelChildren_bucket hK_pos (A * Real.sqrt δ) 𝓢 (αc j) _ lvl]
  have hrat_pos : (0 : ℝ) < (levelRatio K lvl : ℝ) := Nat.cast_pos.mpr (levelRatio_pos hK_pos lvl)
  have hpt_y : ∀ y,
      (∏ j : Fin (m + 1), ∑ θ ∈ levelChildren m K lvl (αc j), ballL2Avg (M : ℝ) (y + v j) (g θ)) ^
          γ ≤
        ENNReal.ofReal (((2 : ℝ) ^ (m + 1)) ^ (p / 2 - 1) * (levelRatio K lvl : ℝ) ^ 2) *
          (∏ j : Fin (m + 1), Bpj y j) ^ (1 / ((m + 1 : ℕ) : ℝ)) := fun y ↦ by
    calc (∏ j : Fin (m + 1), ∑ θ ∈ levelChildren m K lvl (αc j),
            ballL2Avg (M : ℝ) (y + v j) (g θ)) ^ γ
        ≤ (∏ j : Fin (m + 1),
            ENNReal.ofReal ((2 : ℝ) ^ (m + 1) * (levelRatio K lvl : ℝ) ^ m) ^ (1 - 2 / p) *
              Bpj y j ^ (2 / p)) ^ γ :=
          ENNReal.rpow_le_rpow (Finset.prod_le_prod fun j _ ↦ hsum_j y j) hγ_pos.le
      _ = ENNReal.ofReal (((2 : ℝ) ^ (m + 1)) ^ (p / 2 - 1) * (levelRatio K lvl : ℝ) ^ 2) *
            (∏ j : Fin (m + 1), Bpj y j) ^ (1 / ((m + 1 : ℕ) : ℝ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ENNReal.mul_rpow_of_nonneg _ _ hγ_pos.le,
            ← hpEnnreal_finsetProdRpow _ _ h2p_pos.le, ← ENNReal.rpow_mul, h2pγ]
          congr 1
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            h1m2p_exp, ENNReal.ofReal_rpow_of_pos (by positivity)]
          congr 1
          rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast (levelRatio K lvl : ℝ), ← Real.rpow_mul hrat_pos.le, hrat_exp,
            Real.rpow_two]
  have hhol_m1 := ennreal_lintegral_prod_rpow_inv_le (μ := volume) Finset.univ
    Finset.univ_nonempty (fun j y ↦ Bpj y j) (fun j _ ↦ (hBpj_meas j).aemeasurable)
  simp only [Finset.card_univ, Fintype.card_fin] at hhol_m1
  calc ∫⁻ y, (∏ j : Fin (m + 1), ∑ θ ∈ levelChildren m K lvl (αc j),
          ballL2Avg (M : ℝ) (y + v j) (g θ)) ^ γ
      ≤ ∫⁻ y, ENNReal.ofReal (((2 : ℝ) ^ (m + 1)) ^ (p / 2 - 1) * (levelRatio K lvl : ℝ) ^ 2) *
          (∏ j : Fin (m + 1), Bpj y j) ^ (1 / ((m + 1 : ℕ) : ℝ)) :=
        lintegral_mono hpt_y
    _ = ENNReal.ofReal (((2 : ℝ) ^ (m + 1)) ^ (p / 2 - 1) * (levelRatio K lvl : ℝ) ^ 2) *
          ∫⁻ y, (∏ j : Fin (m + 1), Bpj y j) ^ (1 / ((m + 1 : ℕ) : ℝ)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (m + 1)) ^ (p / 2 - 1) * (levelRatio K lvl : ℝ) ^ 2) *
          ∏ j : Fin (m + 1), (∫⁻ y, Bpj y j) ^ (1 / ((m + 1 : ℕ) : ℝ)) :=
        mul_le_mul_right hhol_m1 _
    _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (m + 1)) ^ (p / 2 - 1) * (levelRatio K lvl : ℝ) ^ 2) *
          ∏ j : Fin (m + 1),
            (ENNReal.ofReal ((2 : ℝ) ^ (m + 1) * D ^ p) *
              ∑ c ∈ gridBucket m K hK_pos (A * Real.sqrt δ) 𝓢 (αc j),
                ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^
                  (1 / ((m + 1 : ℕ) : ℝ)) :=
        mul_le_mul_right (Finset.prod_le_prod fun j _ ↦
          ENNReal.rpow_le_rpow (hBpj_int j) (by positivity)) _
    _ = ENNReal.ofReal (C_term * (levelRatio K lvl : ℝ) ^ 2 * D ^ p) *
          ∏ j : Fin (m + 1),
            (∑ c ∈ gridBucket m K hK_pos (A * Real.sqrt δ) 𝓢 (αc j),
              ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^
                (1 / ((m + 1 : ℕ) : ℝ)) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity :
          (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ))]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          one_div_mul_cancel (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0), ENNReal.rpow_one,
          ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        dsimp [C_term]
        have h2p_eq : ((2 : ℝ) ^ (m + 1)) ^ (p / 2 - 1) * (2 : ℝ) ^ (m + 1) =
            ((2 : ℝ) ^ (m + 1)) ^ (p / 2) := by
          conv_lhs => rhs; rw [← Real.rpow_one ((2 : ℝ) ^ (m + 1))]
          rw [← Real.rpow_add (by positivity)]; congr 1; ring
        calc ((2 : ℝ) ^ (m + 1)) ^ (p / 2 - 1) * (levelRatio K lvl : ℝ) ^ 2 *
              ((2 : ℝ) ^ (m + 1) * D ^ p)
            = (((2 : ℝ) ^ (m + 1)) ^ (p / 2 - 1) * (2 : ℝ) ^ (m + 1)) *
                (levelRatio K lvl : ℝ) ^ 2 * D ^ p := by ring
          _ = ((2 : ℝ) ^ (m + 1)) ^ (p / 2) * (levelRatio K lvl : ℝ) ^ 2 * D ^ p := by
              rw [h2p_eq]

/-- **Iterated Bourgain–Demeter ball-inflation telescope** at `p = 2 * (m + 2) / m`: for `m ≥ 1`,
`ν > 0`, `ε > 0`, and `A ≥ 1`, there exists `C_tel > 0` depending only on `m`, `ν`, `ε`, and `A`
such that for any `s`, `K ≥ 1`, `steps`, `δ > 0`, `C_dec > 0` with
`2 * A * Real.sqrt δ ≤ (levelScale K steps : ℝ)⁻¹`, any `ν`-transverse `(m + 1)`-tuple of
level-`K` grid cubes `αc`, and any `IsQuadSupported m s δ A 𝓢 f` over a `Real.sqrt δ`-packing
`𝓢` assuming the inductive decoupling bound at all scales `δ' ∈ [δ * K ^ 2, 1)`, iterating
`steps` ball-inflation steps yields a gain `K ^ (-(steps + 4) * ε * p)` at scale `K ^ 2`. -/
theorem ball_inflation_telescope {m : ℕ} (hm : 1 ≤ m) {ν ε A : ℝ}
    (hν : 0 < ν) (hε : 0 < ε) (hA : 1 ≤ A) :
    ∃ C_tel : ℝ, 0 < C_tel ∧ ∀ {s K steps : ℕ} (hK : 1 ≤ K),
      ∀ {δ C_dec : ℝ}, 0 < δ → 0 < C_dec →
      2 * A * Real.sqrt δ ≤ (levelScale K steps : ℝ)⁻¹ →
      ∀ {𝓢 : Finset (EuclideanSpace ℝ (Fin m))}, IsQuadPacking m (Real.sqrt δ) 𝓢 →
      ∀ {f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)},
        IsQuadSupported m s δ A 𝓢 f →
      ∀ (αc : Fin (m + 1) → (Fin m → Fin (2 * K))),
        (∀ c : Fin (m + 1) → EuclideanSpace ℝ (Fin m),
          (∀ j, c j ∈ hypersurfaceCube (gridCenter m K (αc j)) (K : ℝ)⁻¹) →
          ν ≤ |(Matrix.of fun i j ↦ modelQuadNormal m s (c j) i).det|) →
      let p : ℝ := 2 * ((m : ℝ) + 2) / (m : ℝ)
      (∀ (δ' : ℝ), δ * (K : ℝ) ^ 2 ≤ δ' → δ' < 1 →
        ∀ (𝓢' : Finset (EuclideanSpace ℝ (Fin m))), IsQuadPacking m (Real.sqrt δ') 𝓢' →
        ∀ g : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
          IsQuadSupported m s δ' A 𝓢' g →
          (∫⁻ x, ‖∑ c ∈ 𝓢', (g c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
            ENNReal.ofReal (C_dec * δ' ^ (-ε) * δ' ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p)))) *
              (∑ c ∈ 𝓢', ∫⁻ x, ‖(g c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p)) →
      hardBallMultiPow p ((K * K : ℕ) : ℝ)
          (fun j ↦ gridChildren m K K (αc j))
          (fun θ ↦ (gridPiece m (K * K) (mul_pos (by omega : 0 < K) (by omega : 0 < K))
            (A * Real.sqrt δ) 𝓢 f θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ≤
        ENNReal.ofReal (C_tel * (K : ℝ) ^ (-(((steps : ℝ) + 4) * ε * p)) *
            (C_dec * δ ^ (-ε) * δ ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p)))) ^ p) *
          ∏ j : Fin (m + 1),
            (∑ c ∈ gridBucket m K (by omega : 0 < K) (A * Real.sqrt δ) 𝓢 (αc j),
              ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^
                (1 / ((m + 1 : ℕ) : ℝ)) := by
  let p : ℝ := 2 * ((m : ℝ) + 2) / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hε_mk : 0 < ε * p / 2 := by positivity
  obtain ⟨C_step, hCs_pos, hstep⟩ := ball_inflation_step hm hν hε_mk hA
  obtain ⟨C_term, hCt_pos, hterm⟩ := hardBallMultiPow_terminal_le hm
  let C_b : ℝ := max 1 C_step
  let C_t : ℝ := max 1 C_term
  let C_tel : ℝ := C_b ^ 2 * C_t
  have hCb_ge1 : 1 ≤ C_b := le_max_left _ _
  have hCt_ge1 : 1 ≤ C_t := le_max_left _ _
  have hCs_le : C_step ≤ C_b := le_max_right _ _
  have hCt_le : C_term ≤ C_t := le_max_right _ _
  refine ⟨C_tel, by dsimp [C_tel]; positivity, ?_⟩
  intro s K steps hK δ C_dec hδ hCdec hscale_s 𝓢 hpack f hf αc htrans_cube p' hdec
  have hK_pos : 0 < K := by omega
  have hKr_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hKr_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  let D₀ : ℝ := C_dec * δ ^ (-ε) * δ ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p)))
  have hD₀_pos : 0 < D₀ := by dsimp [D₀]; positivity
  let E : ℝ≥0∞ := ENNReal.ofReal (D₀ ^ p) *
    ∏ j : Fin (m + 1),
      (∑ c ∈ gridBucket m K hK_pos (A * Real.sqrt δ) 𝓢 (αc j),
        ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^
          (1 / ((m + 1 : ℕ) : ℝ))
  let X : ℕ → ℝ≥0∞ := fun lvl ↦
    hardBallMultiPow p (levelScale K lvl : ℝ)
      (fun j ↦ levelChildren m K lvl (αc j))
      (fun θ ↦ (gridPiece m (levelScale K lvl) (levelScale_pos hK_pos lvl)
        (A * Real.sqrt δ) 𝓢 f θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ))
  -- Key exponent identity: `(m / 2) * (1/2 - 1/p) * p = 1`.
  have hcrit : (m : ℝ) / 2 * (1 / 2 - 1 / p) * p = 1 := by
    dsimp [p]; field_simp [hm_pos.ne', (by positivity : (m : ℝ) + 2 ≠ 0)]; ring
  -- Decoupling constant `D(δ * M^2)` relates to `D₀` by `M^(-2/p) * M^(-2ε)`.
  have hD_scale : ∀ lvl : ℕ, lvl ≤ steps →
      let M : ℕ := levelScale K lvl
      let D : ℝ := C_dec * (δ * (M : ℝ) ^ 2) ^ (-ε) *
        (δ * (M : ℝ) ^ 2) ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p)))
      0 ≤ D ∧ D ^ p = D₀ ^ p * (M : ℝ) ^ (-2 : ℝ) * (M : ℝ) ^ (-(2 * ε * p)) ∧
        δ * (K : ℝ) ^ 2 ≤ δ * (M : ℝ) ^ 2 ∧ δ * (M : ℝ) ^ 2 < 1 := fun lvl hlvl ↦ by
    intro M D
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (levelScale_pos hK_pos lvl)
    have hM_geK : (K : ℝ) ≤ (M : ℝ) := by
      have h1 : K ≤ K * K := Nat.le_mul_self K
      have h2 : levelScale K 0 ≤ M := levelScale_mono hK (Nat.zero_le lvl)
      exact_mod_cast h1.trans h2
    have hM_le_s : (M : ℝ) ≤ (levelScale K steps : ℝ) := by
      exact_mod_cast levelScale_mono hK hlvl
    have hδM_lt1 : δ * (M : ℝ) ^ 2 < 1 := by
      have h1 : 2 * A * Real.sqrt δ ≤ (M : ℝ)⁻¹ :=
        hscale_s.trans (inv_anti₀ hM_pos hM_le_s)
      have h2 : Real.sqrt δ * (M : ℝ) ≤ 1 / 2 := by
        have h3 : 2 * Real.sqrt δ ≤ (M : ℝ)⁻¹ := by nlinarith [Real.sqrt_nonneg δ]
        have h4 := mul_le_mul_of_nonneg_right h3 hM_pos.le
        rw [inv_mul_cancel₀ hM_pos.ne'] at h4
        linarith
      calc δ * (M : ℝ) ^ 2 = (Real.sqrt δ * (M : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hδ.le]
        _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
        _ < 1 := by norm_num
    refine ⟨by dsimp [D]; positivity, ?_,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hKr_pos.le hM_geK 2) hδ.le, hδM_lt1⟩
    have hD_eq : D = D₀ * (((M : ℝ) ^ 2) ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p))) *
        ((M : ℝ) ^ 2) ^ (-ε)) := by
      dsimp [D, D₀]
      rw [Real.mul_rpow hδ.le (by positivity), Real.mul_rpow hδ.le (by positivity)]
      ring
    have hM_pow : (((M : ℝ) ^ 2) ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p))) *
        ((M : ℝ) ^ 2) ^ (-ε)) ^ p = (M : ℝ) ^ (-2 : ℝ) * (M : ℝ) ^ (-(2 * ε * p)) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (M : ℝ) 2,
        ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul hM_pos.le,
        ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul hM_pos.le]
      congr 1
      · congr 1
        have : ((2 : ℕ) : ℝ) * -((m : ℝ) / 2 * (1 / 2 - 1 / p)) * p =
            -2 * ((m : ℝ) / 2 * (1 / 2 - 1 / p) * p) := by push_cast; ring
        rw [this, hcrit]; ring
      · congr 1; push_cast; ring
    rw [hD_eq, Real.mul_rpow hD₀_pos.le (by positivity), hM_pow, ← mul_assoc]
  -- Helper: ratio cancellation `(levelRatio K lvl : ℝ) ≤ (levelScale K lvl : ℝ)`.
  have hrat_le : ∀ lvl : ℕ, (levelRatio K lvl : ℝ) ≤ (levelScale K lvl : ℝ) := fun lvl ↦ by
    rw [levelScale_eq_ratio_mul, Nat.cast_mul]
    nlinarith [Nat.cast_nonneg (α := ℝ) (levelRatio K lvl)]
  -- Backward induction on `n ≤ steps`:
  -- `X (steps - n) ≤ ofReal (C_tel * K ^ (-(2^(steps - n) * ((n : ℝ) + 4) * ε * p))) * E`.
  have hind : ∀ n : ℕ, n ≤ steps →
      X (steps - n) ≤
        ENNReal.ofReal (C_tel * (K : ℝ) ^ (-((2 ^ (steps - n) : ℕ) * (((n : ℝ) + 4) * ε * p)))) *
          E := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [Nat.sub_zero, CharP.cast_eq_zero, zero_add]
      obtain ⟨hD_nn, hDp, hge, hlt⟩ := hD_scale steps le_rfl
      set M := levelScale K steps
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (levelScale_pos hK_pos steps)
      have hterm_app := hterm hK hδ hD_nn hscale_s hpack hf αc (hdec _ hge hlt)
      refine hterm_app.trans ?_
      dsimp [E]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      rw [hDp]
      have hM2_cancel : (levelRatio K steps : ℝ) ^ 2 * (M : ℝ) ^ (-2 : ℝ) ≤ 1 := by
        rw [Real.rpow_neg hM_pos.le, Real.rpow_two, ← div_eq_mul_inv, div_le_one (by positivity)]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hrat_le steps) 2
      have hM_pow : (M : ℝ) ^ (-(2 * ε * p)) =
          (K : ℝ) ^ (-((2 ^ steps : ℕ) * (4 * ε * p))) := by
        dsimp [M]
        rw [levelScale_eq_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hKr_pos.le]
        congr 1
        have h2pow : ((2 ^ (steps + 1) : ℕ) : ℝ) = 2 * ((2 ^ steps : ℕ) : ℝ) := by
          rw [pow_succ]; push_cast; ring
        rw [h2pow]; ring
      have hCt_tel : C_term ≤ C_tel := by
        have hCb_sq : 1 ≤ C_b ^ 2 := one_le_pow₀ hCb_ge1
        dsimp [C_tel]
        nlinarith [hCt_le, hCt_ge1]
      calc C_term * (levelRatio K steps : ℝ) ^ 2 *
            (D₀ ^ p * (M : ℝ) ^ (-2 : ℝ) * (M : ℝ) ^ (-(2 * ε * p)))
          = C_term * ((levelRatio K steps : ℝ) ^ 2 * (M : ℝ) ^ (-2 : ℝ)) *
              (M : ℝ) ^ (-(2 * ε * p)) * D₀ ^ p := by ring
        _ ≤ C_tel * 1 * (K : ℝ) ^ (-((2 ^ steps : ℕ) * (4 * ε * p))) * D₀ ^ p := by
            rw [hM_pow]
            have h1 : C_term * ((levelRatio K steps : ℝ) ^ 2 * (M : ℝ) ^ (-2 : ℝ)) ≤ C_tel * 1 := by
              nlinarith
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
        _ = C_tel * (K : ℝ) ^ (-((2 ^ steps : ℕ) * (4 * ε * p))) * D₀ ^ p := by ring
    | succ n ih =>
      intro hn_le
      set lvl : ℕ := steps - (n + 1)
      have hlvl_succ : lvl + 1 = steps - n := by omega
      have hlvl_le : lvl ≤ steps := by omega
      have hscale_next : 2 * A * Real.sqrt δ ≤ (levelScale K (lvl + 1) : ℝ)⁻¹ :=
        hscale_s.trans (inv_anti₀ (Nat.cast_pos.mpr (levelScale_pos hK_pos (lvl + 1)))
          (by exact_mod_cast levelScale_mono hK (by omega : lvl + 1 ≤ steps)))
      obtain ⟨hD_nn, hDp, hge, hlt⟩ := hD_scale lvl hlvl_le
      set M := levelScale K lvl
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (levelScale_pos hK_pos lvl)
      have htrans_lvl : ∀ θ : Fin (m + 1) → (Fin m → Fin (2 * M)),
          (∀ j, θ j ∈ levelChildren m K lvl (αc j)) →
          ν ≤ |(Matrix.of fun i j ↦ modelQuadNormal m s (gridCenter m M (θ j)) i).det| := by
        intro θ hθ
        refine htrans_cube (fun j ↦ gridCenter m M (θ j)) fun j i ↦ ?_
        have h1 := levelChildren_center_mem_cube hK_pos (hθ j) i
        have h2 : (K : ℝ)⁻¹ / 2 - (M : ℝ)⁻¹ / 2 ≤ (K : ℝ)⁻¹ / 2 := by
          have : 0 < (M : ℝ)⁻¹ := inv_pos.mpr hM_pos
          linarith
        exact h1.trans h2
      have hst := hstep hK hδ hD_nn hscale_next hpack hf αc htrans_lvl (hdec _ hge hlt)
      have hih_step := ih (by omega)
      rw [← hlvl_succ] at hih_step
      have hih_sqrt := ENNReal.rpow_le_rpow hih_step (by positivity : (0 : ℝ) ≤ 1 / 2)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_pos (by positivity)] at hih_sqrt
      have hE_sqrt : E ^ (1 / 2 : ℝ) = ENNReal.ofReal (D₀ ^ (p / 2)) *
          (∏ j : Fin (m + 1),
            (∑ c ∈ gridBucket m K hK_pos (A * Real.sqrt δ) 𝓢 (αc j),
              ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^
                (1 / ((m + 1 : ℕ) : ℝ))) ^ (1 / 2 : ℝ) := by
        dsimp [E]
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul hD₀_pos.le,
          show p * (1 / 2 : ℝ) = p / 2 by ring]
      have hDp2 : (C_dec * (δ * (M : ℝ) ^ 2) ^ (-ε) *
            (δ * (M : ℝ) ^ 2) ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p)))) ^ (p / 2) =
          D₀ ^ (p / 2) * (M : ℝ) ^ (-1 : ℝ) * (M : ℝ) ^ (-(ε * p)) := by
        calc (C_dec * (δ * (M : ℝ) ^ 2) ^ (-ε) *
              (δ * (M : ℝ) ^ 2) ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p)))) ^ (p / 2)
            = ((C_dec * (δ * (M : ℝ) ^ 2) ^ (-ε) *
                (δ * (M : ℝ) ^ 2) ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p)))) ^ p) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_mul hD_nn, show p * (1 / 2 : ℝ) = p / 2 by ring]
          _ = (D₀ ^ p * (M : ℝ) ^ (-2 : ℝ) * (M : ℝ) ^ (-(2 * ε * p))) ^ (1 / 2 : ℝ) := by
              rw [hDp]
          _ = D₀ ^ (p / 2) * (M : ℝ) ^ (-1 : ℝ) * (M : ℝ) ^ (-(ε * p)) := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_mul hD₀_pos.le, ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul hM_pos.le,
                show p * (1 / 2 : ℝ) = p / 2 by ring,
                show (-2 : ℝ) * (1 / 2 : ℝ) = -1 by norm_num,
                show -(2 * ε * p) * (1 / 2 : ℝ) = -(ε * p) by ring]
      have hconst_le : C_step * (M : ℝ) ^ (ε * p / 2) * (levelRatio K lvl : ℝ) *
            ((M : ℝ) ^ (-1 : ℝ) * (M : ℝ) ^ (-(ε * p))) *
            (C_tel * (K : ℝ) ^ (-((2 ^ (lvl + 1) : ℕ) * (((n : ℝ) + 4) * ε * p)))) ^ (1 / 2 : ℝ) ≤
          C_tel * (K : ℝ) ^ (-((2 ^ lvl : ℕ) * (((((n + 1 : ℕ) : ℝ) + 4) * ε * p)))) := by
        have hM_cancel : (levelRatio K lvl : ℝ) * (M : ℝ) ^ (-1 : ℝ) ≤ 1 := by
          rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one hM_pos]
          exact hrat_le lvl
        have hC_step_tel : C_step * C_tel ^ (1 / 2 : ℝ) ≤ C_tel := by
          have hCb2 : (C_b ^ 2) ^ (1 / 2 : ℝ) = C_b := by
            rw [← Real.rpow_natCast C_b 2, ← Real.rpow_mul (by positivity),
              show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
          have hCt_sq : C_t ^ (1 / 2 : ℝ) ≤ C_t := by
            calc C_t ^ (1 / 2 : ℝ) ≤ C_t ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hCt_ge1 (by norm_num)
              _ = C_t := Real.rpow_one C_t
          dsimp [C_tel]
          rw [Real.mul_rpow (by positivity) (by positivity), hCb2]
          calc C_step * (C_b * C_t ^ (1 / 2 : ℝ))
              ≤ C_b * (C_b * C_t) := by
                have h1 : C_b * C_t ^ (1 / 2 : ℝ) ≤ C_b * C_t :=
                  mul_le_mul_of_nonneg_left hCt_sq (by positivity)
                exact mul_le_mul hCs_le h1 (by positivity) (by positivity)
            _ = C_b ^ 2 * C_t := by ring
        have hM_eps : (M : ℝ) ^ (ε * p / 2) * (M : ℝ) ^ (-(ε * p)) =
            (K : ℝ) ^ (-((2 ^ lvl : ℕ) * (ε * p))) := by
          rw [← Real.rpow_add hM_pos, show ε * p / 2 + -(ε * p) = -(ε * p / 2) by ring]
          dsimp [M]
          rw [levelScale_eq_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hKr_pos.le]
          congr 1
          have h2pow : ((2 ^ (lvl + 1) : ℕ) : ℝ) = 2 * ((2 ^ lvl : ℕ) : ℝ) := by
            rw [pow_succ]; push_cast; ring
          rw [h2pow]; ring
        have hK_half : ((K : ℝ) ^ (-((2 ^ (lvl + 1) : ℕ) * (((n : ℝ) + 4) * ε * p)))) ^
              (1 / 2 : ℝ) =
            (K : ℝ) ^ (-((2 ^ lvl : ℕ) * (((n : ℝ) + 4) * ε * p))) := by
          rw [← Real.rpow_mul hKr_pos.le]
          congr 1
          have h2pow : ((2 ^ (lvl + 1) : ℕ) : ℝ) = 2 * ((2 ^ lvl : ℕ) : ℝ) := by
            rw [pow_succ]; push_cast; ring
          rw [h2pow]; ring
        rw [Real.mul_rpow (by positivity) (by positivity), hK_half]
        calc C_step * (M : ℝ) ^ (ε * p / 2) * (levelRatio K lvl : ℝ) *
              ((M : ℝ) ^ (-1 : ℝ) * (M : ℝ) ^ (-(ε * p))) *
              (C_tel ^ (1 / 2 : ℝ) *
                (K : ℝ) ^ (-((2 ^ lvl : ℕ) * (((n : ℝ) + 4) * ε * p))))
            = (C_step * C_tel ^ (1 / 2 : ℝ)) *
                ((levelRatio K lvl : ℝ) * (M : ℝ) ^ (-1 : ℝ)) *
                (((M : ℝ) ^ (ε * p / 2) * (M : ℝ) ^ (-(ε * p))) *
                  (K : ℝ) ^ (-((2 ^ lvl : ℕ) * (((n : ℝ) + 4) * ε * p)))) := by ring
          _ ≤ C_tel * 1 *
                ((K : ℝ) ^ (-((2 ^ lvl : ℕ) * (ε * p))) *
                  (K : ℝ) ^ (-((2 ^ lvl : ℕ) * (((n : ℝ) + 4) * ε * p)))) := by
              rw [hM_eps]
              have h1 : (C_step * C_tel ^ (1 / 2 : ℝ)) *
                  ((levelRatio K lvl : ℝ) * (M : ℝ) ^ (-1 : ℝ)) ≤ C_tel * 1 :=
                mul_le_mul hC_step_tel hM_cancel (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = C_tel * (K : ℝ) ^ (-((2 ^ lvl : ℕ) * (((((n + 1 : ℕ) : ℝ) + 4) * ε * p)))) := by
              rw [mul_one, ← Real.rpow_add hKr_pos]
              congr 2; push_cast; ring
      calc X lvl
          ≤ ENNReal.ofReal (C_step * (M : ℝ) ^ (ε * p / 2) * (levelRatio K lvl : ℝ) *
              (C_dec * (δ * (M : ℝ) ^ 2) ^ (-ε) *
                (δ * (M : ℝ) ^ 2) ^ (-((m : ℝ) / 2 * (1 / 2 - 1 / p)))) ^ (p / 2)) *
              X (lvl + 1) ^ (1 / 2 : ℝ) *
              (∏ j : Fin (m + 1),
                (∑ c ∈ gridBucket m K hK_pos (A * Real.sqrt δ) 𝓢 (αc j),
                  ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^
                    (1 / ((m + 1 : ℕ) : ℝ))) ^ (1 / 2 : ℝ) := hst
        _ ≤ ENNReal.ofReal (C_step * (M : ℝ) ^ (ε * p / 2) * (levelRatio K lvl : ℝ) *
              (D₀ ^ (p / 2) * (M : ℝ) ^ (-1 : ℝ) * (M : ℝ) ^ (-(ε * p)))) *
              (ENNReal.ofReal ((C_tel *
                (K : ℝ) ^ (-((2 ^ (lvl + 1) : ℕ) * (((n : ℝ) + 4) * ε * p)))) ^ (1 / 2 : ℝ)) *
                E ^ (1 / 2 : ℝ)) *
              (∏ j : Fin (m + 1),
                (∑ c ∈ gridBucket m K hK_pos (A * Real.sqrt δ) 𝓢 (αc j),
                  ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^
                    (1 / ((m + 1 : ℕ) : ℝ))) ^ (1 / 2 : ℝ) := by
            rw [hDp2]
            exact mul_le_mul_left (mul_le_mul_right hih_sqrt _) _
        _ = ENNReal.ofReal (C_step * (M : ℝ) ^ (ε * p / 2) * (levelRatio K lvl : ℝ) *
              ((M : ℝ) ^ (-1 : ℝ) * (M : ℝ) ^ (-(ε * p))) *
              (C_tel * (K : ℝ) ^ (-((2 ^ (lvl + 1) : ℕ) * (((n : ℝ) + 4) * ε * p)))) ^
                (1 / 2 : ℝ)) * E := by
            rw [hE_sqrt]
            have hE_mul : (∏ j : Fin (m + 1),
                  (∑ c ∈ gridBucket m K hK_pos (A * Real.sqrt δ) 𝓢 (αc j),
                    ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^
                      (1 / ((m + 1 : ℕ) : ℝ))) ^ (1 / 2 : ℝ) *
                (∏ j : Fin (m + 1),
                  (∑ c ∈ gridBucket m K hK_pos (A * Real.sqrt δ) 𝓢 (αc j),
                    ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^
                      (1 / ((m + 1 : ℕ) : ℝ))) ^ (1 / 2 : ℝ) =
                ∏ j : Fin (m + 1),
                  (∑ c ∈ gridBucket m K hK_pos (A * Real.sqrt δ) 𝓢 (αc j),
                    ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^
                      (1 / ((m + 1 : ℕ) : ℝ)) := by
              rw [← ENNReal.rpow_add_of_nonneg (1 / 2) (1 / 2) (by norm_num) (by norm_num)]
              norm_num
            have hD₀_mul : ENNReal.ofReal (D₀ ^ (p / 2)) * ENNReal.ofReal (D₀ ^ (p / 2)) =
                ENNReal.ofReal (D₀ ^ p) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hD₀_pos]
              congr 2; ring
            dsimp only [E]
            have hfac : ENNReal.ofReal (C_step * (M : ℝ) ^ (ε * p / 2) * (levelRatio K lvl : ℝ) *
                  (D₀ ^ (p / 2) * (M : ℝ) ^ (-1 : ℝ) * (M : ℝ) ^ (-(ε * p)))) =
                ENNReal.ofReal (C_step * (M : ℝ) ^ (ε * p / 2) * (levelRatio K lvl : ℝ) *
                  ((M : ℝ) ^ (-1 : ℝ) * (M : ℝ) ^ (-(ε * p)))) *
                ENNReal.ofReal (D₀ ^ (p / 2)) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
            rw [hfac]
            calc _ = (ENNReal.ofReal (C_step * (M : ℝ) ^ (ε * p / 2) * (levelRatio K lvl : ℝ) *
                    ((M : ℝ) ^ (-1 : ℝ) * (M : ℝ) ^ (-(ε * p)))) *
                  ENNReal.ofReal ((C_tel *
                    (K : ℝ) ^ (-((2 ^ (lvl + 1) : ℕ) * (((n : ℝ) + 4) * ε * p)))) ^
                      (1 / 2 : ℝ))) *
                ((ENNReal.ofReal (D₀ ^ (p / 2)) * ENNReal.ofReal (D₀ ^ (p / 2))) *
                  ((∏ j : Fin (m + 1),
                    (∑ c ∈ gridBucket m K hK_pos (A * Real.sqrt δ) 𝓢 (αc j),
                      ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^
                        (1 / ((m + 1 : ℕ) : ℝ))) ^ (1 / 2 : ℝ) *
                  (∏ j : Fin (m + 1),
                    (∑ c ∈ gridBucket m K hK_pos (A * Real.sqrt δ) 𝓢 (αc j),
                      ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^
                        (1 / ((m + 1 : ℕ) : ℝ))) ^ (1 / 2 : ℝ))) := by ring
              _ = ENNReal.ofReal (C_step * (M : ℝ) ^ (ε * p / 2) * (levelRatio K lvl : ℝ) *
                    ((M : ℝ) ^ (-1 : ℝ) * (M : ℝ) ^ (-(ε * p))) *
                    (C_tel * (K : ℝ) ^ (-((2 ^ (lvl + 1) : ℕ) * (((n : ℝ) + 4) * ε * p)))) ^
                      (1 / 2 : ℝ)) *
                  (ENNReal.ofReal (D₀ ^ p) *
                    ∏ j : Fin (m + 1),
                      (∑ c ∈ gridBucket m K hK_pos (A * Real.sqrt δ) 𝓢 (αc j),
                        ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^
                          (1 / ((m + 1 : ℕ) : ℝ))) := by
                  rw [← ENNReal.ofReal_mul (by positivity), hD₀_mul, hE_mul]
        _ ≤ ENNReal.ofReal (C_tel *
              (K : ℝ) ^ (-((2 ^ lvl : ℕ) * (((((n + 1 : ℕ) : ℝ) + 4) * ε * p))))) * E :=
            mul_le_mul_left (ENNReal.ofReal_le_ofReal hconst_le) _
  have hfinal := hind steps le_rfl
  simp only [Nat.sub_self, pow_zero, Nat.cast_one, one_mul] at hfinal
  dsimp only [X, E] at hfinal
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at hfinal
  exact hfinal

end TerminalAndTelescope

end MeasureTheory
