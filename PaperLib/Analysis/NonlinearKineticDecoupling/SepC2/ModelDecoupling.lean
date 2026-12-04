module

public import PaperLib.Analysis.NonlinearKineticDecoupling.SepC2.BroadTower

/-!
# Critical-Exponent Model Hypersurface Decoupling

Proves `MeasureTheory.modelDecoupling_critical : ∀ k : ℕ, ModelDecouplingProp k` in Lean with
standard axioms via
Bourgain–Demeter broad–narrow induction across dimensions `k : ℕ`, combining
`narrowHyperplane_decoupling`, `broad_tower_bound`, `exists_narrow_hyperplane_or_broad_tuple`, and
scale induction.

## Main declarations

- `MeasureTheory.modelDecoupling_critical`: critical-exponent $\ell^{p_c}(L^{p_c})$ decoupling for
  all `(k + 1)`-dimensional separable model hypersurfaces `modelPhase η σ`.
-/

@[expose] public section

namespace MeasureTheory

open PaperLib.MeasureTheory

open FourierTransform
open scoped ENNReal ContDiff SchwartzMap RealInnerProductSpace

/-! ### Broad–Narrow Step and Critical-Exponent Model Decoupling -/

section ModelDecouplingProof

private lemma ennreal_add_rpow_le (a b : ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) :
    (a + b) ^ p ≤ ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) * (a ^ p + b ^ p) := by
  have h := ennreal_sum_rpow_le_card_rpow_mul_sum (Finset.univ : Finset (Fin 2))
    (fun i : Fin 2 ↦ if i = 0 then a else b) hp
  simpa [Fin.sum_univ_two] using h

private lemma exists_nat_rpow_neg_le {C α : ℝ} (hC : 0 < C) (hα : 0 < α) :
    ∃ N : ℕ, 2 ≤ N ∧ C * (N : ℝ) ^ (-α) ≤ 1 / 4 := by
  let N : ℕ := max 2 ⌈(4 * C) ^ (1 / α)⌉₊
  have hN2 : 2 ≤ N := le_max_left _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hceil : (4 * C) ^ (1 / α) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 ⌈(4 * C) ^ (1 / α)⌉₊)
  have hpow : 4 * C ≤ (N : ℝ) ^ α := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hceil hα.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at h1
  refine ⟨N, hN2, ?_⟩
  rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, div_le_div_iff₀ (Real.rpow_pos_of_pos hN_pos α)
    (by norm_num : (0 : ℝ) < 4)]
  linarith

private lemma exists_tower_steps_le {N₀ : ℕ} (hN₀ : 2 ≤ N₀) {C α : ℝ} (hC : 0 < C) (hα : 0 < α) :
    ∃ s : ℕ, 1 ≤ s ∧ C * (N₀ : ℝ) ^ (-((s : ℝ) * α)) ≤ 1 / 4 := by
  have hN₀_gt1 : (1 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 1 < N₀)
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by linarith
  have hlt1 : (N₀ : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hN₀_gt1 (by linarith)
  obtain ⟨s₀, hs₀⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < (4 * C)⁻¹) hlt1
  let s : ℕ := max 1 s₀
  refine ⟨s, le_max_left _ _, ?_⟩
  have hpow_le : ((N₀ : ℝ) ^ (-α)) ^ s ≤ ((N₀ : ℝ) ^ (-α)) ^ s₀ :=
    pow_le_pow_of_le_one (Real.rpow_nonneg hN₀_pos.le _) hlt1.le (le_max_right 1 s₀)
  have heq : ((N₀ : ℝ) ^ (-α)) ^ s = (N₀ : ℝ) ^ (-((s : ℝ) * α)) := by
    rw [← Real.rpow_natCast ((N₀ : ℝ) ^ (-α)) s, ← Real.rpow_mul hN₀_pos.le]
    congr 1; ring
  have hlt : (N₀ : ℝ) ^ (-((s : ℝ) * α)) < (4 * C)⁻¹ := heq ▸ lt_of_le_of_lt hpow_le hs₀
  have h4C : (0 : ℝ) < 4 * C := by positivity
  have h1 : C * (N₀ : ℝ) ^ (-((s : ℝ) * α)) ≤ C * (4 * C)⁻¹ :=
    mul_le_mul_of_nonneg_left hlt.le hC.le
  refine h1.trans_eq ?_
  field_simp [hC.ne']

/-- Broad-term global sum estimate in the single-scale broad–narrow induction step. -/
private lemma modelDecoupling_broad_tsum (k : ℕ)
    {ε M c_eta A C_B C_tower B δ : ℝ} (hM : 0 ≤ M) (hCB : 0 < C_B)
    (hCtower : 0 < C_tower) (hB : 0 < B) (hδ : 0 < δ)
    {K N₀ s_min : ℕ} (hK2 : 2 ≤ K) (hK_le_N₀ : K ≤ N₀) (hs_min1 : 1 ≤ s_min)
    (hNs_lt1 : ((N₀ ^ (2 ^ s_min) : ℕ) : ℝ) ^ 2 * δ < 1)
    (hN₀_det : (k + 2 : ℝ) * ((k + 2).factorial : ℝ) *
      ((M + 1) * Real.sqrt (k + 1 : ℝ) * (N₀ : ℝ)⁻¹) ≤
        (1 / 2 : ℝ) * (K : ℝ) ^ (-((k + 1 : ℕ) : ℝ)))
    (hs_min_le : ((4 * (N₀ : ℝ)) ^ (k + 1)) ^ (2 * critExp k + (k + 2 : ℝ)) * C_B * C_tower *
      (N₀ : ℝ) ^ (-((s_min : ℝ) * ((critExp k - 1) * ε))) ≤ 1 / 4)
    (htower : ∀ (N_t s_t : ℕ), 1 ≤ N_t → 1 ≤ s_t →
      ∀ {B_t δ_t : ℝ}, 0 < B_t → 0 < δ_t → ((N_t ^ (2 ^ s_t) : ℕ) : ℝ) ^ 2 * δ_t < 1 →
        ∀ (η_t : ℝ → ℝ), IsModelCurve η_t M c_eta →
          ∀ (σ_t : Fin k → ℝ), IsSignTuple σ_t →
            (∀ (N' : ℕ), N_t ≤ N' → (N' : ℝ) ^ 2 * δ_t < 1 →
              ∀ (η' : ℝ → ℝ), IsModelCurve η' M c_eta →
                ∀ (S' : Finset (EuclideanSpace ℝ (Fin (k + 1)))),
                  IsPartialCubeTiling (k + 1) (Real.sqrt ((N' : ℝ) ^ 2 * δ_t)) S' →
                  ∀ (g : EuclideanSpace ℝ (Fin (k + 1)) →
                    𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)),
                    (∀ c' ∈ S', tsupport (𝓕 (g c' : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
                      hypersurfaceVerticalNbhd (modelPhase η' σ_t) ((N' : ℝ) ^ 2 * δ_t)
                        (hypersurfaceCube c' (A * Real.sqrt ((N' : ℝ) ^ 2 * δ_t)))) →
                    HypersurfaceDecouplingBound S' g (critExp k) (critExp k)
                      (B_t * ((N' : ℝ) ^ 2 * δ_t) ^ (-ε) *
                        modelDecouplingScale k (critExp k) ((N' : ℝ) ^ 2 * δ_t))) →
            ∀ (S : Fin (k + 2) → Finset (EuclideanSpace ℝ (Fin (k + 1)))),
              (∀ j, IsPartialCubeTiling (k + 1) (Real.sqrt δ_t) (S j)) →
              (∀ t ≤ s_t, ∀ θ : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 1)),
                (∀ j, θ j ∈ (S j).image (boxGrid (k + 1) (N_t ^ (2 ^ t)))) →
                (1 / 2 : ℝ) * (K : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ≤
                  |(Matrix.of fun i j ↦ modelUnitNormal η_t σ_t (θ j) i).det|) →
              ∀ (f_t : EuclideanSpace ℝ (Fin (k + 1)) →
                𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)),
                (∀ j, ∀ c ∈ S j, tsupport (𝓕 (f_t c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
                  hypersurfaceVerticalNbhd (modelPhase η_t σ_t) δ_t
                    (hypersurfaceCube c (A * Real.sqrt δ_t))) →
                globalMultilinAvg (N_t : ℝ) (midExp k)
                  (fun j ↦ (S j).image (boxGrid (k + 1) N_t))
                  (fun j θ ↦ ∑ c ∈ (S j).filter (fun c ↦ boxGrid (k + 1) N_t c = θ), f_t c) ≤
                  ENNReal.ofReal
                    (C_tower * (N_t : ℝ) ^ (-((s_t : ℝ) * (critExp k - 1) * ε)) *
                      (B_t * δ_t ^ (-ε) * modelDecouplingScale k (critExp k) δ_t) ^ critExp k) *
                    (Finset.univ.sup fun j : Fin (k + 2) ↦
                      ∑ c ∈ S j, eLpNorm (f_t c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
                        (ENNReal.ofReal (critExp k)) volume ^ critExp k))
    (hdec : ∀ (N : ℕ), K ≤ N → (N : ℝ) ^ 2 * δ < 1 →
      ∀ (η' : ℝ → ℝ), IsModelCurve η' M c_eta →
        ∀ (σ : Fin k → ℝ), IsSignTuple σ →
          ∀ (S' : Finset (EuclideanSpace ℝ (Fin (k + 1)))),
            IsPartialCubeTiling (k + 1) (Real.sqrt ((N : ℝ) ^ 2 * δ)) S' →
            ∀ (g : EuclideanSpace ℝ (Fin (k + 1)) →
              𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)),
              (∀ c' ∈ S', tsupport (𝓕 (g c' : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
                hypersurfaceVerticalNbhd (modelPhase η' σ) ((N : ℝ) ^ 2 * δ)
                  (hypersurfaceCube c' (A * Real.sqrt ((N : ℝ) ^ 2 * δ)))) →
              HypersurfaceDecouplingBound S' g (critExp k) (critExp k)
                (B * ((N : ℝ) ^ 2 * δ) ^ (-ε) *
                  modelDecouplingScale k (critExp k) ((N : ℝ) ^ 2 * δ)))
    {η : ℝ → ℝ} (hη : IsModelCurve η M c_eta) {σ : Fin k → ℝ} (hσ : IsSignTuple σ)
    {𝓣 : Finset (EuclideanSpace ℝ (Fin (k + 1)))}
    (h𝓣 : IsPartialCubeTiling (k + 1) (Real.sqrt δ) 𝓣)
    {f : EuclideanSpace ℝ (Fin (k + 1)) → 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)}
    (hsupp : ∀ c ∈ 𝓣, tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
      hypersurfaceVerticalNbhd (modelPhase η σ) δ (hypersurfaceCube c (A * Real.sqrt δ))) :
    let p : ℝ := critExp k
    let E : ℝ := ballDecayExp k
    let β_exp : ℝ := p / (2 * (k + 2 : ℝ))
    let D : ℝ := B * δ ^ (-ε) * modelDecouplingScale k p δ
    let 𝒜 : Finset (EuclideanSpace ℝ (Fin (k + 1))) := 𝓣.image (boxGrid (k + 1) N₀)
    let F : EuclideanSpace ℝ (Fin (k + 1)) → 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ) :=
      fun β ↦ ∑ c ∈ 𝓣.filter (fun c ↦ boxGrid (k + 1) N₀ c = β), f c
    let 𝓑_broad : Finset (Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 1))) :=
      (Fintype.piFinset fun _ : Fin (k + 2) ↦ 𝒜).filter fun β ↦
        (K : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ≤
          |Matrix.det (Matrix.of fun i j : Fin (k + 2) ↦ modelUnitNormal η σ (β j) i)|
    let U_tot : ℝ≥0∞ :=
      ∑ c ∈ 𝓣, eLpNorm (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ) (ENNReal.ofReal p) volume ^ p
    let M_0 : ℝ≥0∞ := ENNReal.ofReal (D ^ p) * U_tot
    ∑' m : Fin (k + 2) → ℤ,
        ENNReal.ofReal ((𝒜.card : ℝ) ^ (2 * p) * C_B * (N₀ : ℝ) ^ (k + 2)) *
          ∑ β ∈ 𝓑_broad, ∏ j : Fin (k + 2),
            (weightedCubeAvg E (sepGridCtr (N₀ : ℝ) m) (N₀ : ℝ) (midExp k)
              (F (β j)) ^ (2 : ℝ)) ^ β_exp ≤
      ENNReal.ofReal (1 / 4) * M_0 := by
  intro p E β_exp D 𝒜 F 𝓑_broad U_tot M_0
  have hN₀2 : 2 ≤ N₀ := hK2.trans hK_le_N₀
  have hN₀_pos_nat : 0 < N₀ := by omega
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀_pos_nat
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hp_pos : 0 < p := by linarith [critExp_gt_two k]
  have hD_pos : 0 < D := mul_pos (mul_pos hB (Real.rpow_pos_of_pos hδ _))
    (modelDecouplingScale_pos k p hδ)
  have h𝒜_card_le : (𝒜.card : ℝ) ≤ (4 * (N₀ : ℝ)) ^ (k + 1) := by
    have h1 := (isPartialCubeTiling_image_boxGrid hN₀_pos_nat 𝓣).card_le_four_div_pow
    simpa [div_inv_eq_mul] using h1
  let ν : ℝ := (1 / 2 : ℝ) * (K : ℝ) ^ (-((k + 1 : ℕ) : ℝ))
  have htuple : ∀ β ∈ 𝓑_broad,
      ENNReal.ofReal ((N₀ : ℝ) ^ (k + 2)) *
          ∑' m : Fin (k + 2) → ℤ, ∏ j : Fin (k + 2),
            (weightedCubeAvg E (sepGridCtr (N₀ : ℝ) m) (N₀ : ℝ) (midExp k)
              (F (β j)) ^ (2 : ℝ)) ^ β_exp ≤
        ENNReal.ofReal
          (C_tower * (N₀ : ℝ) ^ (-((s_min : ℝ) * (p - 1) * ε))) * M_0 := fun β hβ ↦ by
    let S_β : Fin (k + 2) → Finset (EuclideanSpace ℝ (Fin (k + 1))) :=
      fun j ↦ 𝓣.filter fun c ↦ boxGrid (k + 1) N₀ c = β j
    have hβ_𝒜 : ∀ j, β j ∈ 𝒜 := fun j ↦
      Fintype.mem_piFinset.mp (Finset.mem_filter.mp hβ).1 j
    have hβ_det_ge : (K : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ≤
        |Matrix.det (Matrix.of fun i j : Fin (k + 2) ↦ modelUnitNormal η σ (β j) i)| :=
      (Finset.mem_filter.mp hβ).2
    have himg_eq : ∀ j, (S_β j).image (boxGrid (k + 1) N₀) = {β j} := fun j ↦ by
      obtain ⟨c₀, hc₀𝓣, hc₀_eq⟩ := Finset.mem_image.mp (hβ_𝒜 j)
      ext x
      simp only [Finset.mem_image, Finset.mem_singleton, S_β, Finset.mem_filter]
      constructor
      · rintro ⟨c, ⟨_, hc1⟩, hc2⟩; rw [← hc2, hc1]
      · rintro rfl; exact ⟨c₀, ⟨hc₀𝓣, hc₀_eq⟩, hc₀_eq⟩
    have hdet_t : ∀ t ≤ s_min, ∀ θ : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 1)),
        (∀ j, θ j ∈ (S_β j).image (boxGrid (k + 1) (N₀ ^ (2 ^ t)))) →
        ν ≤ |(Matrix.of fun i j ↦ modelUnitNormal η σ (θ j) i).det| := fun t _ θ hθ ↦ by
      have hNt_pos : 0 < N₀ ^ (2 ^ t) := pow_pos hN₀_pos_nat _
      have hN₀_dvd_Nt : N₀ ∣ N₀ ^ (2 ^ t) :=
        dvd_pow_self N₀ (Nat.one_le_two_pow.trans' (by norm_num) |> Nat.pos_iff_ne_zero.mp)
      have hnu_diff : ∀ j, ‖modelUnitNormal η σ (θ j) - modelUnitNormal η σ (β j)‖ ≤
          (M + 1) * Real.sqrt (k + 1 : ℝ) * (N₀ : ℝ)⁻¹ := fun j ↦ by
        obtain ⟨c, hcS, hc_eq⟩ := Finset.mem_image.mp (hθ j)
        rw [← hc_eq]
        have hbox_eq : boxGrid (k + 1) N₀ (boxGrid (k + 1) (N₀ ^ (2 ^ t)) c) = β j := by
          rw [boxGrid_comp_of_dvd hN₀_pos_nat hNt_pos hN₀_dvd_Nt c]
          exact (Finset.mem_filter.mp hcS).2
        have hθ2 : ∀ i, |boxGrid (k + 1) (N₀ ^ (2 ^ t)) c i| ≤ 2 := fun i ↦
          boxGrid_cube_subset_two hNt_pos c
            (mem_hypersurfaceCube_iff.mpr fun l ↦ by rw [sub_self, abs_zero]; positivity) i
        have hcoord : ∀ i, |boxGrid (k + 1) (N₀ ^ (2 ^ t)) c i - β j i| ≤ (N₀ : ℝ)⁻¹ / 2 := by
          rw [← hbox_eq]
          exact fun i ↦
            mem_hypersurfaceCube_iff.mp (mem_hypersurfaceCube_boxGrid hN₀_pos_nat hθ2) i
        have hnorm : ‖boxGrid (k + 1) (N₀ ^ (2 ^ t)) c - β j‖ ≤
            Real.sqrt (k + 1 : ℝ) * ((N₀ : ℝ)⁻¹ / 2) := by
          have hsq : ‖boxGrid (k + 1) (N₀ ^ (2 ^ t)) c - β j‖ ^ 2 ≤
              (Real.sqrt (k + 1 : ℝ) * ((N₀ : ℝ)⁻¹ / 2)) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
            calc ∑ i : Fin (k + 1), ‖(boxGrid (k + 1) (N₀ ^ (2 ^ t)) c - β j) i‖ ^ 2
                ≤ ∑ _ : Fin (k + 1), ((N₀ : ℝ)⁻¹ / 2) ^ 2 :=
                  Finset.sum_le_sum fun i _ ↦ by
                    simpa [Real.norm_eq_abs] using
                      pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
              _ = (k + 1 : ℝ) * ((N₀ : ℝ)⁻¹ / 2) ^ 2 := by
                  simp [Finset.sum_const, nsmul_eq_mul]
          exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)
        calc ‖modelUnitNormal η σ (boxGrid (k + 1) (N₀ ^ (2 ^ t)) c) -
                modelUnitNormal η σ (β j)‖
            ≤ 2 * (M + 1) * ‖boxGrid (k + 1) (N₀ ^ (2 ^ t)) c - β j‖ :=
              norm_modelUnitNormal_sub_le hη hσ _ _
          _ ≤ 2 * (M + 1) * (Real.sqrt (k + 1 : ℝ) * ((N₀ : ℝ)⁻¹ / 2)) :=
              mul_le_mul_of_nonneg_left hnorm (by positivity)
          _ = (M + 1) * Real.sqrt (k + 1 : ℝ) * (N₀ : ℝ)⁻¹ := by ring
      have hdet_diff := abs_det_cols_sub_le (fun j ↦ modelUnitNormal η σ (θ j))
        (fun j ↦ modelUnitNormal η σ (β j))
        (fun j ↦ (norm_modelUnitNormal η σ (θ j)).le)
        (fun j ↦ (norm_modelUnitNormal η σ (β j)).le) (by positivity) hnu_diff
      have hdiff_le : |(Matrix.of fun i j ↦ modelUnitNormal η σ (θ j) i).det -
          (Matrix.of fun i j ↦ modelUnitNormal η σ (β j) i).det| ≤ ν := by
        have hdet_diff' : |(Matrix.of fun i j ↦ modelUnitNormal η σ (θ j) i).det -
            (Matrix.of fun i j ↦ modelUnitNormal η σ (β j) i).det| ≤
            (k + 2 : ℝ) * ((k + 2).factorial : ℝ) *
              ((M + 1) * Real.sqrt (k + 1 : ℝ) * (N₀ : ℝ)⁻¹) := by
          simpa only [Nat.cast_add, Nat.cast_ofNat] using hdet_diff
        exact hdet_diff'.trans hN₀_det
      have habs_sub := abs_sub_abs_le_abs_sub
        (Matrix.of fun i j ↦ modelUnitNormal η σ (β j) i).det
        (Matrix.of fun i j ↦ modelUnitNormal η σ (θ j) i).det
      rw [abs_sub_comm] at habs_sub
      have h2ν : 2 * ν = (K : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by dsimp [ν]; ring
      linarith
    have htw := htower N₀ s_min (by omega) hs_min1 hB hδ hNs_lt1 η hη σ hσ
      (fun N hN hNδ η' hη' S' hS' g hg ↦ hdec N (hK_le_N₀.trans hN) hNδ η' hη' σ hσ S' hS' g hg)
      S_β (fun j ↦ h𝓣.subset (Finset.filter_subset _ _)) hdet_t f
      (fun j c hc ↦ hsupp c (Finset.mem_filter.mp hc).1)
    have hlhs_eq :
        ENNReal.ofReal ((N₀ : ℝ) ^ (k + 2)) *
            ∑' m : Fin (k + 2) → ℤ, ∏ j : Fin (k + 2),
              (weightedCubeAvg E (sepGridCtr (N₀ : ℝ) m) (N₀ : ℝ) (midExp k)
                (F (β j)) ^ (2 : ℝ)) ^ β_exp =
          globalMultilinAvg (N₀ : ℝ) (midExp k)
            (fun j ↦ (S_β j).image (boxGrid (k + 1) N₀))
            (fun j θ ↦ ∑ c ∈ (S_β j).filter (fun c ↦ boxGrid (k + 1) N₀ c = θ), f c) := by
      rw [globalMultilinAvg_apply]
      congr 1
      refine tsum_congr fun m ↦ Finset.prod_congr rfl fun j _ ↦ ?_
      rw [himg_eq j, Finset.sum_singleton]
      congr 4
      dsimp only [F, S_β]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext c; simp
    have hU_le : (Finset.univ.sup fun j : Fin (k + 2) ↦
        ∑ c ∈ S_β j, eLpNorm (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
          (ENNReal.ofReal p) volume ^ p) ≤ U_tot :=
      Finset.sup_le fun j _ ↦ Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    rw [hlhs_eq]
    refine htw.trans ?_
    dsimp only [M_0]
    rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
    exact mul_le_mul_right (mul_le_mul_right hU_le _) _
  have hcard_broad : (𝓑_broad.card : ℝ) ≤ ((4 * (N₀ : ℝ)) ^ (k + 1)) ^ (k + 2) := by
    have h1 : 𝓑_broad.card ≤ (Fintype.piFinset fun _ : Fin (k + 2) ↦ 𝒜).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (Fintype.piFinset fun _ : Fin (k + 2) ↦ 𝒜).card = 𝒜.card ^ (k + 2) := by
      simp [Fintype.card_piFinset]
    have h3 : (𝓑_broad.card : ℝ) ≤ (𝒜.card : ℝ) ^ (k + 2) := by
      exact_mod_cast h2 ▸ h1
    exact h3.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h𝒜_card_le (k + 2))
  have hcoeff : (𝒜.card : ℝ) ^ (2 * p) * C_B * (𝓑_broad.card : ℝ) *
      (C_tower * (N₀ : ℝ) ^ (-((s_min : ℝ) * (p - 1) * ε))) ≤ 1 / 4 := by
    have h𝒜2p : (𝒜.card : ℝ) ^ (2 * p) ≤ ((4 * (N₀ : ℝ)) ^ (k + 1)) ^ (2 * p) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) h𝒜_card_le (by positivity)
    have hprod_le : (𝒜.card : ℝ) ^ (2 * p) * (𝓑_broad.card : ℝ) ≤
        ((4 * (N₀ : ℝ)) ^ (k + 1)) ^ (2 * p + (k + 2 : ℝ)) := by
      calc (𝒜.card : ℝ) ^ (2 * p) * (𝓑_broad.card : ℝ)
          ≤ ((4 * (N₀ : ℝ)) ^ (k + 1)) ^ (2 * p) * ((4 * (N₀ : ℝ)) ^ (k + 1)) ^ (k + 2) :=
            mul_le_mul h𝒜2p hcard_broad (Nat.cast_nonneg _) (by positivity)
        _ = ((4 * (N₀ : ℝ)) ^ (k + 1)) ^ (2 * p + (k + 2 : ℝ)) := by
            rw [← Real.rpow_natCast ((4 * (N₀ : ℝ)) ^ (k + 1)) (k + 2),
              ← Real.rpow_add (by positivity)]
            push_cast; rfl
    calc (𝒜.card : ℝ) ^ (2 * p) * C_B * (𝓑_broad.card : ℝ) *
          (C_tower * (N₀ : ℝ) ^ (-((s_min : ℝ) * (p - 1) * ε)))
        = ((𝒜.card : ℝ) ^ (2 * p) * (𝓑_broad.card : ℝ)) *
            (C_B * C_tower * (N₀ : ℝ) ^ (-((s_min : ℝ) * (p - 1) * ε))) := by ring
      _ ≤ ((4 * (N₀ : ℝ)) ^ (k + 1)) ^ (2 * p + (k + 2 : ℝ)) *
            (C_B * C_tower * (N₀ : ℝ) ^ (-((s_min : ℝ) * (p - 1) * ε))) :=
          mul_le_mul_of_nonneg_right hprod_le (by positivity)
      _ = ((4 * (N₀ : ℝ)) ^ (k + 1)) ^ (2 * p + (k + 2 : ℝ)) * C_B * C_tower *
            (N₀ : ℝ) ^ (-((s_min : ℝ) * ((p - 1) * ε))) := by
          have hexp : -((s_min : ℝ) * (p - 1) * ε) = -((s_min : ℝ) * ((p - 1) * ε)) := by ring
          rw [hexp]; ring
      _ ≤ 1 / 4 := hs_min_le
  have h𝒜CB_nn : 0 ≤ (𝒜.card : ℝ) ^ (2 * p) * C_B :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hCB.le
  have hcard_nn : 0 ≤ (𝓑_broad.card : ℝ) := Nat.cast_nonneg _
  calc ∑' m : Fin (k + 2) → ℤ,
        ENNReal.ofReal ((𝒜.card : ℝ) ^ (2 * p) * C_B * (N₀ : ℝ) ^ (k + 2)) *
          ∑ β ∈ 𝓑_broad, ∏ j : Fin (k + 2),
            (weightedCubeAvg E (sepGridCtr (N₀ : ℝ) m) (N₀ : ℝ) (midExp k)
              (F (β j)) ^ (2 : ℝ)) ^ β_exp
      = ENNReal.ofReal ((𝒜.card : ℝ) ^ (2 * p) * C_B) *
          ∑ β ∈ 𝓑_broad, ENNReal.ofReal ((N₀ : ℝ) ^ (k + 2)) *
            ∑' m : Fin (k + 2) → ℤ, ∏ j : Fin (k + 2),
              (weightedCubeAvg E (sepGridCtr (N₀ : ℝ) m) (N₀ : ℝ) (midExp k)
                (F (β j)) ^ (2 : ℝ)) ^ β_exp := by
        rw [ENNReal.tsum_mul_left, sepC2_tsum_finset_sum,
          ENNReal.ofReal_mul h𝒜CB_nn, mul_assoc, Finset.mul_sum]
    _ ≤ ENNReal.ofReal ((𝒜.card : ℝ) ^ (2 * p) * C_B) *
          ∑ _ ∈ 𝓑_broad,
            (ENNReal.ofReal (C_tower * (N₀ : ℝ) ^ (-((s_min : ℝ) * (p - 1) * ε))) * M_0) :=
        mul_le_mul_right (Finset.sum_le_sum htuple) _
    _ = ENNReal.ofReal ((𝒜.card : ℝ) ^ (2 * p) * C_B * (𝓑_broad.card : ℝ) *
          (C_tower * (N₀ : ℝ) ^ (-((s_min : ℝ) * (p - 1) * ε)))) * M_0 := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul h𝒜CB_nn, ← ENNReal.ofReal_mul (mul_nonneg h𝒜CB_nn hcard_nn)]
    _ ≤ ENNReal.ofReal (1 / 4) * M_0 := mul_le_mul_left (ENNReal.ofReal_le_ofReal hcoeff) M_0

/-- Single-scale broad–narrow induction step for model decoupling at `critExp k`. -/
private theorem modelDecoupling_step (k : ℕ) (hIH : ∀ m < k, ModelDecouplingProp m)
    {ε M c_eta A : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (hc_eta : 0 < c_eta) (hA : 1 ≤ A) :
    ∃ (K N₀ s_min : ℕ), 2 ≤ K ∧ K ∣ N₀ ∧ K ≤ N₀ ∧ 1 ≤ s_min ∧
      ∀ {B δ : ℝ}, 0 < B → 0 < δ → (((N₀ ^ (2 ^ s_min) : ℕ) : ℝ) ^ 2 * δ < 1 / 2) →
        (∀ (N : ℕ), K ≤ N → (N : ℝ) ^ 2 * δ < 1 →
          ∀ (η' : ℝ → ℝ), IsModelCurve η' M c_eta →
            ∀ (σ : Fin k → ℝ), IsSignTuple σ →
              ∀ (S' : Finset (EuclideanSpace ℝ (Fin (k + 1)))),
                IsPartialCubeTiling (k + 1) (Real.sqrt ((N : ℝ) ^ 2 * δ)) S' →
                ∀ (g : EuclideanSpace ℝ (Fin (k + 1)) →
                  𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)),
                  (∀ c' ∈ S', tsupport (𝓕 (g c' : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
                    hypersurfaceVerticalNbhd (modelPhase η' σ) ((N : ℝ) ^ 2 * δ)
                      (hypersurfaceCube c' (A * Real.sqrt ((N : ℝ) ^ 2 * δ)))) →
                  HypersurfaceDecouplingBound S' g (critExp k) (critExp k)
                    (B * ((N : ℝ) ^ 2 * δ) ^ (-ε) *
                      modelDecouplingScale k (critExp k) ((N : ℝ) ^ 2 * δ))) →
        ∀ (η : ℝ → ℝ), IsModelCurve η M c_eta →
          ∀ (σ : Fin k → ℝ), IsSignTuple σ →
            ∀ (𝓣 : Finset (EuclideanSpace ℝ (Fin (k + 1)))),
              IsPartialCubeTiling (k + 1) (Real.sqrt δ) 𝓣 →
              ∀ (f : EuclideanSpace ℝ (Fin (k + 1)) →
                𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)),
                (∀ c ∈ 𝓣,
                  tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
                    hypersurfaceVerticalNbhd (modelPhase η σ) δ
                      (hypersurfaceCube c (A * Real.sqrt δ))) →
                HypersurfaceDecouplingBound 𝓣 f (critExp k) (critExp k)
                  (B * δ ^ (-ε) * modelDecouplingScale k (critExp k) δ) := by
  let p : ℝ := critExp k
  let E_p : ℝ := (1 : ℝ) / 2 - 1 / p
  let E : ℝ := ballDecayExp k
  let β_exp : ℝ := p / (2 * (k + 2 : ℝ))
  have hp_gt2 : 2 < p := critExp_gt_two k
  have hp_pos : 0 < p := critExp_pos k
  have hp_ge1 : 1 ≤ p := by linarith
  have hEp_pos : 0 < E_p := by
    have h1 : 1 / p < (1 : ℝ) / 2 := one_div_lt_one_div_of_lt zero_lt_two hp_gt2
    dsimp [E_p]; linarith
  have hβ_pos : 0 < β_exp := by positivity
  obtain ⟨C_grid, hCgrid, hgrid⟩ := tsum_polyWeight_grid_le (n := k + 2)
    (by simpa using dim_lt_ballDecayExp k)
  obtain ⟨C_bump, hCbump, hbump⟩ := exists_spatialCubeBump (k + 2) (ballDecayExp_pos k).le hp_pos
  let C_ang : ℝ := 1 + (M + 1) * Real.sqrt (k + 1 : ℝ)
  have hCang_nn : 0 ≤ C_ang := by positivity
  obtain ⟨C_nar, hCnar, hnar⟩ := narrowHyperplane_decoupling k hIH hε hM hc_eta
    (by linarith : 1 ≤ A + 2) hCang_nn
  obtain ⟨K₁, hK₁2, hK₁_small⟩ := exists_nat_rpow_neg_le
    (C := (2 : ℝ) ^ (p - 1)) (α := (k + 1 : ℝ) * p * E_p) (by positivity) (by positivity)
  obtain ⟨K₂, hK₂2, hK₂_nar⟩ := exists_nat_rpow_neg_le
    (C := (2 : ℝ) ^ (p - 1) * C_nar ^ p * C_bump * C_grid) (α := (3 / 2 : ℝ) * p * ε)
    (by positivity) (by positivity)
  let K : ℕ := max K₁ K₂
  have hK2 : 2 ≤ K := hK₁2.trans (le_max_left _ _)
  have hK_pos_nat : 0 < K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos_nat
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have hK_small : (2 : ℝ) ^ (p - 1) * (K : ℝ) ^ (-((k + 1 : ℝ) * p * E_p)) ≤ 1 / 4 := by
    have hle : (K₁ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_left K₁ K₂
    have hrp : (K : ℝ) ^ (-((k + 1 : ℝ) * p * E_p)) ≤ (K₁ : ℝ) ^ (-((k + 1 : ℝ) * p * E_p)) :=
      Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega)) hle
        (neg_nonpos.mpr (by positivity))
    exact (mul_le_mul_of_nonneg_left hrp (by positivity)).trans hK₁_small
  have hK_nar : (2 : ℝ) ^ (p - 1) * C_nar ^ p * C_bump * C_grid *
      (K : ℝ) ^ (-((3 / 2 : ℝ) * p * ε)) ≤ 1 / 4 := by
    have hle : (K₂ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right K₁ K₂
    have hrp : (K : ℝ) ^ (-((3 / 2 : ℝ) * p * ε)) ≤ (K₂ : ℝ) ^ (-((3 / 2 : ℝ) * p * ε)) :=
      Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega)) hle
        (neg_nonpos.mpr (by positivity))
    exact (mul_le_mul_of_nonneg_left hrp (by positivity)).trans hK₂_nar
  let C_det_req : ℝ := 2 * (k + 2 : ℝ) * ((k + 2).factorial : ℝ) *
    (M + 1) * Real.sqrt (k + 1 : ℝ) * (K : ℝ) ^ (k + 1)
  let C_grad_req : ℝ := (2 + (M + 1) * (A + 4) * (k + 1 : ℝ)) * (K : ℝ)
  let m₀ : ℕ := max 1 (max ⌈C_grad_req⌉₊ ⌈C_det_req⌉₊)
  have hm₀1 : 1 ≤ m₀ := le_max_left _ _
  let N₀ : ℕ := m₀ * K
  have hK_dvd_N₀ : K ∣ N₀ := ⟨m₀, mul_comm m₀ K⟩
  have hK_le_N₀ : K ≤ N₀ := by
    calc K = 1 * K := (one_mul K).symm
      _ ≤ m₀ * K := Nat.mul_le_mul_right K hm₀1
  have hN₀2 : 2 ≤ N₀ := hK2.trans hK_le_N₀
  have hN₀_pos_nat : 0 < N₀ := by omega
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀_pos_nat
  have hN₀_ge1 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ N₀)
  have hN₀_grad : (2 + (M + 1) * (A + 4) * (k + 1 : ℝ)) * (K : ℝ) ^ 2 ≤ (N₀ : ℝ) := by
    have hm_ge : C_grad_req ≤ (m₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right 1 _))
    have hmul := mul_le_mul_of_nonneg_right hm_ge hK_pos.le
    have hN₀_cast : (N₀ : ℝ) = (m₀ : ℝ) * (K : ℝ) := by simp [N₀]
    rw [hN₀_cast]
    calc (2 + (M + 1) * (A + 4) * (k + 1 : ℝ)) * (K : ℝ) ^ 2
        = C_grad_req * (K : ℝ) := by dsimp [C_grad_req]; ring
      _ ≤ (m₀ : ℝ) * (K : ℝ) := hmul
  let ν : ℝ := (1 / 2 : ℝ) * (K : ℝ) ^ (-((k + 1 : ℕ) : ℝ))
  have hν_pos : 0 < ν := by positivity
  have hN₀_det : (k + 2 : ℝ) * ((k + 2).factorial : ℝ) *
      ((M + 1) * Real.sqrt (k + 1 : ℝ) * (N₀ : ℝ)⁻¹) ≤ ν := by
    have hm_ge : C_det_req ≤ (m₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right 1 _))
    have hN₀_ge : C_det_req ≤ (N₀ : ℝ) :=
      hm_ge.trans (by exact_mod_cast (by
        calc m₀ = m₀ * 1 := (mul_one m₀).symm
          _ ≤ m₀ * K := Nat.mul_le_mul_left m₀ (by omega) : m₀ ≤ N₀))
    have hK_pow_pos : (0 : ℝ) < (K : ℝ) ^ (k + 1) := pow_pos hK_pos (k + 1)
    have hν_eq : ν = (2 * (K : ℝ) ^ (k + 1))⁻¹ := by
      dsimp only [ν]
      rw [Real.rpow_neg hK_pos.le, Real.rpow_natCast, mul_inv, one_div]
    rw [hν_eq]
    have hmul_le : (k + 2 : ℝ) * ((k + 2).factorial : ℝ) *
        ((M + 1) * Real.sqrt (k + 1 : ℝ)) * (2 * (K : ℝ) ^ (k + 1)) ≤ (N₀ : ℝ) := by
      calc _ = C_det_req := by dsimp [C_det_req]; ring
        _ ≤ (N₀ : ℝ) := hN₀_ge
    rw [← div_eq_mul_inv, ← mul_div_assoc, div_le_iff₀ hN₀_pos]
    calc (k + 2 : ℝ) * ((k + 2).factorial : ℝ) * ((M + 1) * Real.sqrt (k + 1 : ℝ))
        = ((k + 2 : ℝ) * ((k + 2).factorial : ℝ) * ((M + 1) * Real.sqrt (k + 1 : ℝ)) *
            (2 * (K : ℝ) ^ (k + 1))) * (2 * (K : ℝ) ^ (k + 1))⁻¹ := by
          rw [mul_inv_cancel_right₀ (by positivity)]
      _ ≤ (N₀ : ℝ) * (2 * (K : ℝ) ^ (k + 1))⁻¹ :=
          mul_le_mul_of_nonneg_right hmul_le (by positivity)
      _ = (2 * (K : ℝ) ^ (k + 1))⁻¹ * (N₀ : ℝ) := mul_comm _ _
  obtain ⟨C_B, hCB, hbern⟩ := lintegral_cube_rpow_le_weightedCubeAvg k (c_eta := c_eta) hM
    (by linarith : 1 ≤ A + 1) (by linarith [midExp_gt_two k] : 1 ≤ midExp k)
    (midExp_lt_critExp k).le (ballDecayExp_pos k).le
  obtain ⟨C_tower, hCtower, htower⟩ := broad_tower_bound k hε hM hc_eta hA hν_pos
  let C_broad_pre : ℝ := ((4 * (N₀ : ℝ)) ^ (k + 1)) ^ (2 * p + (k + 2 : ℝ)) * C_B * C_tower
  have hCbroad_pos : 0 < C_broad_pre := by positivity
  obtain ⟨s_min, hs_min1, hs_min_le⟩ := exists_tower_steps_le hN₀2 hCbroad_pos
    (mul_pos (by linarith : 0 < p - 1) hε)
  refine ⟨K, N₀, s_min, hK2, hK_dvd_N₀, hK_le_N₀, hs_min1,
    fun {B δ} hB hδ hδ_small hdec η hη σ hσ 𝓣 h𝓣 f hsupp ↦ ?_⟩
  rcases 𝓣.eq_empty_or_nonempty with rfl | h𝓣_ne
  · simp [hypersurfaceDecouplingBound_iff, eLpNorm_zero]
  let D : ℝ := B * δ ^ (-ε) * modelDecouplingScale k p δ
  have hD_pos : 0 < D := mul_pos (mul_pos hB (Real.rpow_pos_of_pos hδ _))
    (modelDecouplingScale_pos k p hδ)
  have hN₀_le_Ns : N₀ ≤ N₀ ^ (2 ^ s_min) := by
    have h1 : 1 ≤ 2 ^ s_min := Nat.one_le_two_pow
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ N₀) h1
  have hNs_lt1 : (((N₀ ^ (2 ^ s_min) : ℕ) : ℝ) ^ 2 * δ < 1) := by linarith
  have hN₀2δ : (N₀ : ℝ) ^ 2 * δ < 1 := by
    have hle : (N₀ : ℝ) ≤ ((N₀ ^ (2 ^ s_min) : ℕ) : ℝ) := by exact_mod_cast hN₀_le_Ns
    calc (N₀ : ℝ) ^ 2 * δ ≤ ((N₀ ^ (2 ^ s_min) : ℕ) : ℝ) ^ 2 * δ := by gcongr
      _ < 1 := hNs_lt1
  have hK2δ_half : (K : ℝ) ^ 2 * δ < 1 / 2 := by
    have hle : (K : ℝ) ≤ ((N₀ ^ (2 ^ s_min) : ℕ) : ℝ) :=
      by exact_mod_cast hK_le_N₀.trans hN₀_le_Ns
    calc (K : ℝ) ^ 2 * δ ≤ ((N₀ ^ (2 ^ s_min) : ℕ) : ℝ) ^ 2 * δ := by gcongr
      _ < 1 / 2 := hδ_small
  have hK2δ : (K : ℝ) ^ 2 * δ < 1 := by linarith
  have hδ_le_K2 : δ ≤ (1 / 2 : ℝ) * (K : ℝ)⁻¹ ^ 2 := by
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hK_pos 2), mul_comm]
    exact hK2δ_half.le
  let 𝒜 : Finset (EuclideanSpace ℝ (Fin (k + 1))) := 𝓣.image (boxGrid (k + 1) N₀)
  let ℬ : Finset (EuclideanSpace ℝ (Fin (k + 1))) := 𝓣.image (boxGrid (k + 1) K)
  have h𝒜_ne : 𝒜.Nonempty := h𝓣_ne.image _
  have h𝒜_card_pos : (0 : ℝ) < (𝒜.card : ℝ) := Nat.cast_pos.mpr h𝒜_ne.card_pos
  have h𝒜_card_le : (𝒜.card : ℝ) ≤ (4 * (N₀ : ℝ)) ^ (k + 1) := by
    have h1 := (isPartialCubeTiling_image_boxGrid hN₀_pos_nat 𝓣).card_le_four_div_pow
    simpa [div_inv_eq_mul] using h1
  let F : EuclideanSpace ℝ (Fin (k + 1)) → 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ) :=
    fun β ↦ ∑ c ∈ 𝓣.filter (fun c ↦ boxGrid (k + 1) N₀ c = β), f c
  let H_piece : EuclideanSpace ℝ (Fin (k + 1)) → 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ) :=
    fun α ↦ ∑ c ∈ 𝓣.filter (fun c ↦ boxGrid (k + 1) K c = α), f c
  have hsum_F : ∑ c ∈ 𝓣, f c = ∑ β ∈ 𝒜, F β := by
    exact (Finset.sum_fiberwise_of_maps_to (g := boxGrid (k + 1) N₀)
      (fun c hc ↦ Finset.mem_image_of_mem _ hc) f).symm
  have hH_eq_sumF : ∀ α : EuclideanSpace ℝ (Fin (k + 1)),
      H_piece α = ∑ β ∈ 𝒜.filter (fun β ↦ boxGrid (k + 1) K β = α), F β := fun α ↦ by
    dsimp only [H_piece, F]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext c
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · intro ⟨hc𝓣, hcK⟩
        refine ⟨boxGrid (k + 1) N₀ c, ⟨Finset.mem_image_of_mem _ hc𝓣, ?_⟩, hc𝓣, rfl⟩
        rw [boxGrid_comp_of_dvd hK_pos_nat hN₀_pos_nat hK_dvd_N₀ c, hcK]
      · rintro ⟨β, ⟨_, hβK⟩, hc𝓣, rfl⟩
        exact ⟨hc𝓣, by rwa [boxGrid_comp_of_dvd hK_pos_nat hN₀_pos_nat hK_dvd_N₀ c] at hβK⟩
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro c hca hcb
      exact hab ((Finset.mem_filter.mp hca).2.symm.trans (Finset.mem_filter.mp hcb).2)
  let U_tot : ℝ≥0∞ := ∑ c ∈ 𝓣,
    eLpNorm (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ) (ENNReal.ofReal p) volume ^ p
  let M_0 : ℝ≥0∞ := ENNReal.ofReal (D ^ p) * U_tot
  let Q : (Fin (k + 2) → ℤ) → Set (EuclideanSpace ℝ (Fin (k + 2))) :=
    fun m ↦ hypersurfaceCube (sepGridCtr (N₀ : ℝ) m) (N₀ : ℝ)
  let I : (Fin (k + 2) → ℤ) → EuclideanSpace ℝ (Fin (k + 1)) → ℝ≥0∞ :=
    fun m β ↦ ∫⁻ x in Q m, ‖F β x‖ₑ ^ p
  let 𝓑_broad : Finset (Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 1))) :=
    (Fintype.piFinset fun _ : Fin (k + 2) ↦ 𝒜).filter fun β ↦
      (K : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ≤
        |Matrix.det (Matrix.of fun i j : Fin (k + 2) ↦ modelUnitNormal η σ (β j) i)|
  let Small : (Fin (k + 2) → ℤ) → ℝ≥0∞ :=
    fun m ↦ ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) * ∑ β ∈ 𝒜, I m β
  let Narrow : (Fin (k + 2) → ℤ) → ℝ≥0∞ := fun m ↦
    ENNReal.ofReal ((2 : ℝ) ^ (p - 1) * C_nar ^ p * C_bump *
      (K : ℝ) ^ ((k + 1 : ℝ) * p * E_p + p * ε / 2)) *
      ∑ α ∈ ℬ, ∫⁻ x, ‖H_piece α x‖ₑ ^ p *
        ENNReal.ofReal (sepPolyWt E (sepGridCtr (N₀ : ℝ) m) (N₀ : ℝ) x)
  let Broad : (Fin (k + 2) → ℤ) → ℝ≥0∞ := fun m ↦
    ENNReal.ofReal ((𝒜.card : ℝ) ^ (2 * p) * C_B * (N₀ : ℝ) ^ (k + 2)) *
      ∑ β ∈ 𝓑_broad, ∏ j : Fin (k + 2),
        (weightedCubeAvg E (sepGridCtr (N₀ : ℝ) m) (N₀ : ℝ) (midExp k) (F (β j)) ^ (2 : ℝ)) ^
          β_exp
  have hQ_bound : ∀ m : Fin (k + 2) → ℤ,
      ∫⁻ x in Q m, ‖(∑ c ∈ 𝓣, f c : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) x‖ₑ ^ p ≤
        Small m + Narrow m + Broad m := fun m ↦ by
    let M_m : ℝ≥0∞ := 𝒜.sup (I m)
    let 𝒜_sig : Finset (EuclideanSpace ℝ (Fin (k + 1))) :=
      𝒜.filter fun β ↦ M_m ≤ ENNReal.ofReal ((𝒜.card : ℝ) ^ p) * I m β
    have hMm_le_sum : M_m ≤ ∑ β ∈ 𝒜, I m β :=
      Finset.sup_le fun β hβ ↦ Finset.single_le_sum (f := I m) (fun _ _ ↦ zero_le) hβ
    rcases exists_narrow_hyperplane_or_broad_tuple 𝒜_sig (modelUnitNormal η σ)
        (fun β _ ↦ norm_modelUnitNormal η σ β) hK_ge1 with
      ⟨H, hH_norm, hH_nar⟩ | ⟨β, hβ_sig, hβ_det⟩
    · -- Narrow case on cube `Q m`
      let ℬ_m : Finset (EuclideanSpace ℝ (Fin (k + 1))) := 𝒜_sig.image (boxGrid (k + 1) K)
      let 𝒜_in : Finset (EuclideanSpace ℝ (Fin (k + 1))) :=
        𝒜.filter fun β ↦ boxGrid (k + 1) K β ∈ ℬ_m
      have h𝒜in_sub : 𝒜_in ⊆ 𝒜 := Finset.filter_subset _ _
      have h𝒜sig_sub : 𝒜_sig ⊆ 𝒜_in := fun β hβ ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hβ).1, Finset.mem_image_of_mem _ hβ⟩
      have hℬm_sub : ℬ_m ⊆ ℬ := fun α hα ↦ by
        obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hα
        obtain ⟨c, hc𝓣, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hβ).1
        rw [boxGrid_comp_of_dvd hK_pos_nat hN₀_pos_nat hK_dvd_N₀ c]
        exact Finset.mem_image_of_mem _ hc𝓣
      have hsum_in : ∑ β ∈ 𝒜_in, F β = ∑ α ∈ ℬ_m, H_piece α := by
        calc ∑ β ∈ 𝒜_in, F β
            = ∑ α ∈ ℬ_m, ∑ β ∈ 𝒜_in.filter (fun β ↦ boxGrid (k + 1) K β = α), F β :=
              (Finset.sum_fiberwise_of_maps_to (g := boxGrid (k + 1) K)
                (fun β hβ ↦ (Finset.mem_filter.mp hβ).2) F).symm
          _ = ∑ α ∈ ℬ_m, H_piece α := by
              refine Finset.sum_congr rfl fun α hα ↦ ?_
              rw [hH_eq_sumF α]
              refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext β
              simp only [𝒜_in, Finset.mem_filter]
              exact ⟨fun ⟨⟨hβ𝒜, _⟩, hβeq⟩ ↦ ⟨hβ𝒜, hβeq⟩,
                fun ⟨hβ𝒜, hβeq⟩ ↦ ⟨⟨hβ𝒜, hβeq.symm ▸ hα⟩, hβeq⟩⟩
      have hsplit : ∑ c ∈ 𝓣, f c = (∑ β ∈ 𝒜 \ 𝒜_in, F β) + ∑ α ∈ ℬ_m, H_piece α := by
        rw [hsum_F, ← hsum_in, Finset.sum_sdiff h𝒜in_sub]
      have hpt : ∀ x, ‖(∑ c ∈ 𝓣, f c : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) x‖ₑ ^ p ≤
          ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
            (‖(∑ β ∈ 𝒜 \ 𝒜_in, F β : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) x‖ₑ ^ p +
              ‖(∑ α ∈ ℬ_m, H_piece α : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) x‖ₑ ^ p) := fun x ↦ by
        rw [hsplit]
        have htri : ‖((∑ β ∈ 𝒜 \ 𝒜_in, F β) + ∑ α ∈ ℬ_m, H_piece α :
            𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) x‖ₑ ≤
            ‖(∑ β ∈ 𝒜 \ 𝒜_in, F β : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) x‖ₑ +
              ‖(∑ α ∈ ℬ_m, H_piece α : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) x‖ₑ :=
          eNorm_add_le _ _
        exact (ENNReal.rpow_le_rpow htri hp_pos.le).trans (ennreal_add_rpow_le _ _ hp_ge1)
      have hsmall_part :
          ∫⁻ x in Q m, ‖(∑ β ∈ 𝒜 \ 𝒜_in, F β : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) x‖ₑ ^ p ≤
            ∑ β ∈ 𝒜, I m β := by
        have hpt_s : ∀ x, ‖(∑ β ∈ 𝒜 \ 𝒜_in, F β : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) x‖ₑ ^ p ≤
            ENNReal.ofReal (((𝒜 \ 𝒜_in).card : ℝ) ^ (p - 1)) *
              ∑ β ∈ 𝒜 \ 𝒜_in, ‖F β x‖ₑ ^ p := fun x ↦ by
          have htri : ‖(∑ β ∈ 𝒜 \ 𝒜_in, F β : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) x‖ₑ ≤
              ∑ β ∈ 𝒜 \ 𝒜_in, ‖F β x‖ₑ := by
            simpa using eNorm_sum_le (𝒜 \ 𝒜_in) (fun β ↦ F β x)
          exact (ENNReal.rpow_le_rpow htri hp_pos.le).trans
            (ennreal_sum_rpow_le_card_rpow_mul_sum (𝒜 \ 𝒜_in) (fun β ↦ ‖F β x‖ₑ) hp_ge1)
        have hnot_sig : ∀ β ∈ 𝒜 \ 𝒜_in,
            I m β ≤ ENNReal.ofReal ((𝒜.card : ℝ) ^ (-p)) * M_m := fun β hβ ↦ by
          have hβ𝒜 : β ∈ 𝒜 := (Finset.mem_sdiff.mp hβ).1
          have hβ_nin : β ∉ 𝒜_sig := fun h ↦ (Finset.mem_sdiff.mp hβ).2 (h𝒜sig_sub h)
          have hlt : ENNReal.ofReal ((𝒜.card : ℝ) ^ p) * I m β < M_m := by
            by_contra hge
            push Not at hge
            exact hβ_nin (Finset.mem_filter.mpr ⟨hβ𝒜, hge⟩)
          have hinv : ENNReal.ofReal ((𝒜.card : ℝ) ^ (-p)) *
              ENNReal.ofReal ((𝒜.card : ℝ) ^ p) = 1 := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h𝒜_card_pos.le _),
              ← Real.rpow_add h𝒜_card_pos, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
          calc I m β = (ENNReal.ofReal ((𝒜.card : ℝ) ^ (-p)) *
                  ENNReal.ofReal ((𝒜.card : ℝ) ^ p)) * I m β := by rw [hinv, one_mul]
            _ = ENNReal.ofReal ((𝒜.card : ℝ) ^ (-p)) *
                  (ENNReal.ofReal ((𝒜.card : ℝ) ^ p) * I m β) := mul_assoc _ _ _
            _ ≤ ENNReal.ofReal ((𝒜.card : ℝ) ^ (-p)) * M_m := mul_le_mul_right hlt.le _
        have hcard_sdiff : ((𝒜 \ 𝒜_in).card : ℝ) ≤ (𝒜.card : ℝ) := by
          exact_mod_cast Finset.card_le_card Finset.sdiff_subset
        calc ∫⁻ x in Q m, ‖(∑ β ∈ 𝒜 \ 𝒜_in, F β : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) x‖ₑ ^ p
            ≤ ∫⁻ x in Q m, ENNReal.ofReal (((𝒜 \ 𝒜_in).card : ℝ) ^ (p - 1)) *
                ∑ β ∈ 𝒜 \ 𝒜_in, ‖F β x‖ₑ ^ p := lintegral_mono hpt_s
          _ = ENNReal.ofReal (((𝒜 \ 𝒜_in).card : ℝ) ^ (p - 1)) *
                ∑ β ∈ 𝒜 \ 𝒜_in, I m β := by
              rw [lintegral_const_mul _ (Finset.measurable_sum _ fun β _ ↦
                (F β).continuous.eNorm.measurable.pow_const p),
                lintegral_finsetSum _ fun β _ ↦
                  (F β).continuous.eNorm.measurable.pow_const p]
          _ ≤ ENNReal.ofReal ((𝒜.card : ℝ) ^ (p - 1)) *
                ∑ _ ∈ 𝒜 \ 𝒜_in, (ENNReal.ofReal ((𝒜.card : ℝ) ^ (-p)) * M_m) := by
              refine mul_le_mul' (ENNReal.ofReal_le_ofReal
                (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_sdiff (by linarith))) ?_
              exact Finset.sum_le_sum hnot_sig
          _ ≤ ENNReal.ofReal ((𝒜.card : ℝ) ^ (p - 1)) *
                (ENNReal.ofReal (𝒜.card : ℝ) *
                  (ENNReal.ofReal ((𝒜.card : ℝ) ^ (-p)) * M_m)) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
              exact mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcard_sdiff) _) _
          _ = M_m := by
              have hcard_one : (𝒜.card : ℝ) ^ (p - 1) * (𝒜.card : ℝ) * (𝒜.card : ℝ) ^ (-p) = 1 := by
                calc (𝒜.card : ℝ) ^ (p - 1) * (𝒜.card : ℝ) * (𝒜.card : ℝ) ^ (-p)
                    = (𝒜.card : ℝ) ^ (p - 1) * (𝒜.card : ℝ) ^ (1 : ℝ) * (𝒜.card : ℝ) ^ (-p) := by
                        rw [Real.rpow_one]
                  _ = (𝒜.card : ℝ) ^ (p - 1 + 1 + -p) := by
                        rw [← Real.rpow_add h𝒜_card_pos, ← Real.rpow_add h𝒜_card_pos]
                  _ = 1 := by rw [show p - 1 + 1 + -p = 0 by ring, Real.rpow_zero]
              rw [← mul_assoc, ← mul_assoc,
                ← ENNReal.ofReal_mul (Real.rpow_nonneg h𝒜_card_pos.le _),
                ← ENNReal.ofReal_mul (by positivity), hcard_one, ENNReal.ofReal_one, one_mul]
          _ ≤ ∑ β ∈ 𝒜, I m β := hMm_le_sum
      have hnar_part :
          ∫⁻ x in Q m, ‖(∑ α ∈ ℬ_m, H_piece α : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) x‖ₑ ^ p ≤
            ENNReal.ofReal (C_nar ^ p * C_bump *
              (K : ℝ) ^ ((k + 1 : ℝ) * p * E_p + p * ε / 2)) *
              ∑ α ∈ ℬ, ∫⁻ x, ‖H_piece α x‖ₑ ^ p *
                ENNReal.ofReal (sepPolyWt E (sepGridCtr (N₀ : ℝ) m) (N₀ : ℝ) x) := by
        obtain ⟨ψ_m, hψ_ge1, hψ_supp, hψ_decay⟩ := hbump (sepGridCtr (N₀ : ℝ) m) hN₀_pos
        have hℬm_nar : ∀ α ∈ ℬ_m, |⟪modelUnitNormal η σ α, H⟫| ≤ C_ang * (K : ℝ)⁻¹ :=
          fun α hα ↦ by
            obtain ⟨β, hβ_in, rfl⟩ := Finset.mem_image.mp hα
            obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hβ_in).1
            have hβ2 : ∀ i, |boxGrid (k + 1) N₀ c i| ≤ 2 := fun i ↦
              boxGrid_cube_subset_two hN₀_pos_nat c
                (mem_hypersurfaceCube_iff.mpr fun j ↦ by rw [sub_self, abs_zero]; positivity) i
            have hdiff_coord : ∀ i, |boxGrid (k + 1) N₀ c i -
                boxGrid (k + 1) K (boxGrid (k + 1) N₀ c) i| ≤ (K : ℝ)⁻¹ / 2 := fun i ↦
              mem_hypersurfaceCube_iff.mp (mem_hypersurfaceCube_boxGrid hK_pos_nat hβ2) i
            have hnorm_diff : ‖boxGrid (k + 1) K (boxGrid (k + 1) N₀ c) -
                boxGrid (k + 1) N₀ c‖ ≤ Real.sqrt (k + 1 : ℝ) * ((K : ℝ)⁻¹ / 2) := by
              rw [norm_sub_rev]
              have hsq : ‖boxGrid (k + 1) N₀ c -
                  boxGrid (k + 1) K (boxGrid (k + 1) N₀ c)‖ ^ 2 ≤
                  (Real.sqrt (k + 1 : ℝ) * ((K : ℝ)⁻¹ / 2)) ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
                calc ∑ i : Fin (k + 1),
                      ‖(boxGrid (k + 1) N₀ c -
                        boxGrid (k + 1) K (boxGrid (k + 1) N₀ c)) i‖ ^ 2
                    ≤ ∑ _ : Fin (k + 1), ((K : ℝ)⁻¹ / 2) ^ 2 :=
                      Finset.sum_le_sum fun i _ ↦ by
                        simpa [Real.norm_eq_abs] using
                          pow_le_pow_left₀ (abs_nonneg _) (hdiff_coord i) 2
                  _ = (k + 1 : ℝ) * ((K : ℝ)⁻¹ / 2) ^ 2 := by
                      simp [Finset.sum_const, nsmul_eq_mul]
              exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)
            have hnu_diff := (norm_modelUnitNormal_sub_le hη hσ
              (boxGrid (k + 1) K (boxGrid (k + 1) N₀ c)) (boxGrid (k + 1) N₀ c)).trans
              (mul_le_mul_of_nonneg_left hnorm_diff (by positivity))
            have hinner_diff : |⟪modelUnitNormal η σ (boxGrid (k + 1) K (boxGrid (k + 1) N₀ c)) -
                modelUnitNormal η σ (boxGrid (k + 1) N₀ c), H⟫| ≤
                (M + 1) * Real.sqrt (k + 1 : ℝ) * (K : ℝ)⁻¹ := by
              calc _ ≤ ‖modelUnitNormal η σ (boxGrid (k + 1) K (boxGrid (k + 1) N₀ c)) -
                    modelUnitNormal η σ (boxGrid (k + 1) N₀ c)‖ * ‖H‖ := abs_real_inner_le_norm _ _
                _ = ‖modelUnitNormal η σ (boxGrid (k + 1) K (boxGrid (k + 1) N₀ c)) -
                    modelUnitNormal η σ (boxGrid (k + 1) N₀ c)‖ := by rw [hH_norm, mul_one]
                _ ≤ 2 * (M + 1) * (Real.sqrt (k + 1 : ℝ) * ((K : ℝ)⁻¹ / 2)) := hnu_diff
                _ = (M + 1) * Real.sqrt (k + 1 : ℝ) * (K : ℝ)⁻¹ := by ring
            calc |⟪modelUnitNormal η σ (boxGrid (k + 1) K (boxGrid (k + 1) N₀ c)), H⟫|
                = |⟪modelUnitNormal η σ (boxGrid (k + 1) K (boxGrid (k + 1) N₀ c)) -
                      modelUnitNormal η σ (boxGrid (k + 1) N₀ c), H⟫ +
                    ⟪modelUnitNormal η σ (boxGrid (k + 1) N₀ c), H⟫| := by
                  rw [inner_sub_left]; congr 1; ring
              _ ≤ |⟪modelUnitNormal η σ (boxGrid (k + 1) K (boxGrid (k + 1) N₀ c)) -
                      modelUnitNormal η σ (boxGrid (k + 1) N₀ c), H⟫| +
                    |⟪modelUnitNormal η σ (boxGrid (k + 1) N₀ c), H⟫| := abs_add_le _ _
              _ ≤ (M + 1) * Real.sqrt (k + 1 : ℝ) * (K : ℝ)⁻¹ + (K : ℝ)⁻¹ :=
                  add_le_add hinner_diff (hH_nar _ hβ_in)
              _ = C_ang * (K : ℝ)⁻¹ := by dsimp [C_ang]; ring
        have hmul_supp : ∀ α ∈ ℬ_m,
            tsupport (𝓕 (sepSchMul ψ_m (H_piece α) : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
              hypersurfaceVerticalNbhd (modelPhase η σ) ((K : ℝ)⁻¹ ^ 2)
                (hypersurfaceCube α ((A + 2) * (K : ℝ)⁻¹)) := fun α hα ↦ by
          have hα2 : ∀ i, |α i| ≤ 2 := by
            obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (hℬm_sub hα)
            exact fun i ↦ boxGrid_cube_subset_two hK_pos_nat c
              (mem_hypersurfaceCube_iff.mpr fun j ↦ by rw [sub_self, abs_zero]; positivity) i
          exact tsupport_fourier_schwartzMul_modelPhase hK_ge1 hA hδ_le_K2 hN₀_grad hη hσ hα2
            ψ_m (H_piece α) hψ_supp
            (tsupport_fourier_fiber_boxGrid_subset hK_pos_nat (by linarith) hδ hK2δ.le 𝓣 h𝓣 f
              hsupp α)
        have hdec_nar := hnar (by exact_mod_cast hK2 : (2 : ℝ) ≤ (K : ℝ)) η hη σ hσ H hH_norm
          ℬ_m ((isPartialCubeTiling_image_boxGrid hK_pos_nat 𝓣).subset hℬm_sub) hℬm_nar
          (fun α ↦ sepSchMul ψ_m (H_piece α)) hmul_supp
        rw [hypersurfaceDecouplingBound_iff] at hdec_nar
        have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
        have hnar_pow := ENNReal.rpow_le_rpow hdec_nar hp_pos.le
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
          ENNReal.ofReal_rpow_of_pos (mul_pos hCnar (Real.rpow_pos_of_pos hK_pos _)),
          ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hnar_pow
        have hCnar_pow : (C_nar * (K : ℝ) ^ ((k + 1 : ℝ) * E_p + ε / 2)) ^ p =
            C_nar ^ p * (K : ℝ) ^ ((k + 1 : ℝ) * p * E_p + p * ε / 2) := by
          rw [Real.mul_rpow hCnar.le (Real.rpow_nonneg hK_pos.le _),
            ← Real.rpow_mul hK_pos.le]
          congr 2; ring
        have hlhs_le :
            ∫⁻ x in Q m, ‖(∑ α ∈ ℬ_m, H_piece α : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) x‖ₑ ^ p ≤
              eLpNorm (∑ α ∈ ℬ_m,
                (sepSchMul ψ_m (H_piece α) : EuclideanSpace ℝ (Fin (k + 2)) → ℂ))
                (ENNReal.ofReal p) volume ^ p := by
          have hfn_meas : AEStronglyMeasurable
              (∑ α ∈ ℬ_m, (sepSchMul ψ_m (H_piece α) : EuclideanSpace ℝ (Fin (k + 2)) → ℂ))
              volume :=
            Finset.aestronglyMeasurable_sum ℬ_m fun α _ ↦
              (sepSchMul ψ_m (H_piece α)).continuous.aestronglyMeasurable
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hfn_meas,
            ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
          refine (setLIntegral_mono_ae' (isClosed_hypersurfaceCube _ _).measurableSet
            (Filter.Eventually.of_forall fun x hx ↦ ?_)).trans (setLIntegral_le_lintegral _ _)
          have hsum_x : (∑ α ∈ ℬ_m,
              (sepSchMul ψ_m (H_piece α) : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) x =
              ψ_m x * (∑ α ∈ ℬ_m, H_piece α : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) x := by
            simp [sepSchMul_apply, Finset.mul_sum]
          rw [hsum_x, eNorm_mul]
          have h1 : (1 : ℝ≥0∞) ≤ ‖ψ_m x‖ₑ := by
            rw [← ofReal_norm, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (hψ_ge1 x hx)
          exact ENNReal.rpow_le_rpow (by simpa using mul_le_mul_left h1 _) hp_pos.le
        have hterm_le : ∀ α ∈ ℬ_m,
            eLpNorm (sepSchMul ψ_m (H_piece α) : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
              (ENNReal.ofReal p) volume ^ p ≤
            ENNReal.ofReal C_bump * ∫⁻ x, ‖H_piece α x‖ₑ ^ p *
              ENNReal.ofReal (sepPolyWt E (sepGridCtr (N₀ : ℝ) m) (N₀ : ℝ) x) := fun α _ ↦ by
          have hm_α : Measurable (fun x ↦ ‖H_piece α x‖ₑ ^ p *
              ENNReal.ofReal (sepPolyWt E (sepGridCtr (N₀ : ℝ) m) (N₀ : ℝ) x)) :=
            ((H_piece α).continuous.eNorm.measurable.pow_const p).mul
              (measurable_ofReal_polyWeight hN₀_pos _)
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
              (sepSchMul ψ_m (H_piece α)).continuous.aestronglyMeasurable,
            ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
            ← lintegral_const_mul (ENNReal.ofReal C_bump) hm_α]
          refine lintegral_mono fun x ↦ ?_
          rw [sepSchMul_apply, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
          calc ‖ψ_m x‖ₑ ^ p * ‖H_piece α x‖ₑ ^ p
              ≤ (ENNReal.ofReal C_bump *
                  ENNReal.ofReal (sepPolyWt E (sepGridCtr (N₀ : ℝ) m) (N₀ : ℝ) x)) *
                  ‖H_piece α x‖ₑ ^ p := mul_le_mul_left (hψ_decay x) _
            _ = ENNReal.ofReal C_bump * (‖H_piece α x‖ₑ ^ p *
                  ENNReal.ofReal (sepPolyWt E (sepGridCtr (N₀ : ℝ) m) (N₀ : ℝ) x)) := by ring
        calc ∫⁻ x in Q m, ‖(∑ α ∈ ℬ_m, H_piece α : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) x‖ₑ ^ p
            ≤ ENNReal.ofReal (C_nar ^ p * (K : ℝ) ^ ((k + 1 : ℝ) * p * E_p + p * ε / 2)) *
                ∑ α ∈ ℬ_m, eLpNorm
                  (sepSchMul ψ_m (H_piece α) : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
                  (ENNReal.ofReal p) volume ^ p := hlhs_le.trans (hCnar_pow ▸ hnar_pow)
          _ ≤ ENNReal.ofReal (C_nar ^ p * (K : ℝ) ^ ((k + 1 : ℝ) * p * E_p + p * ε / 2)) *
                (ENNReal.ofReal C_bump * ∑ α ∈ ℬ_m, ∫⁻ x, ‖H_piece α x‖ₑ ^ p *
                  ENNReal.ofReal (sepPolyWt E (sepGridCtr (N₀ : ℝ) m) (N₀ : ℝ) x)) := by
              refine mul_le_mul_right ((Finset.sum_le_sum hterm_le).trans_eq ?_) _
              rw [Finset.mul_sum]
          _ ≤ ENNReal.ofReal (C_nar ^ p * C_bump *
                (K : ℝ) ^ ((k + 1 : ℝ) * p * E_p + p * ε / 2)) *
                ∑ α ∈ ℬ, ∫⁻ x, ‖H_piece α x‖ₑ ^ p *
                  ENNReal.ofReal (sepPolyWt E (sepGridCtr (N₀ : ℝ) m) (N₀ : ℝ) x) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                show C_nar ^ p * (K : ℝ) ^ ((k + 1 : ℝ) * p * E_p + p * ε / 2) * C_bump =
                  C_nar ^ p * C_bump * (K : ℝ) ^ ((k + 1 : ℝ) * p * E_p + p * ε / 2) by ring]
              exact mul_le_mul_right (Finset.sum_le_sum_of_subset hℬm_sub) _
      calc ∫⁻ x in Q m, ‖(∑ c ∈ 𝓣, f c : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) x‖ₑ ^ p
          ≤ ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
              ((∫⁻ x in Q m,
                  ‖(∑ β ∈ 𝒜 \ 𝒜_in, F β : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) x‖ₑ ^ p) +
                ∫⁻ x in Q m,
                  ‖(∑ α ∈ ℬ_m, H_piece α : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) x‖ₑ ^ p) := by
            refine (lintegral_mono hpt).trans_eq ?_
            let g1 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞ := fun x ↦
              ‖(∑ β ∈ 𝒜 \ 𝒜_in, F β : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) x‖ₑ ^ p
            let g2 : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞ := fun x ↦
              ‖(∑ α ∈ ℬ_m, H_piece α : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) x‖ₑ ^ p
            have hm1 : Measurable g1 :=
              (∑ β ∈ 𝒜 \ 𝒜_in, F β : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)).continuous.eNorm
                |>.measurable.pow_const p
            have hm2 : Measurable g2 :=
              (∑ α ∈ ℬ_m, H_piece α : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)).continuous.eNorm
                |>.measurable.pow_const p
            have hm12 : Measurable fun x ↦ g1 x + g2 x := hm1.add hm2
            change ∫⁻ x in Q m, ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) * (g1 x + g2 x) =
              ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) * ((∫⁻ x in Q m, g1 x) + ∫⁻ x in Q m, g2 x)
            rw [lintegral_const_mul _ hm12, lintegral_add_left hm1]
        _ ≤ Small m + Narrow m := by
            rw [mul_add]
            refine add_le_add (mul_le_mul_right hsmall_part _) ?_
            refine (mul_le_mul_right hnar_part _).trans_eq ?_
            dsimp only [Narrow]
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
        _ ≤ Small m + Narrow m + Broad m := le_self_add
    · -- Broad case on cube `Q m`
      have hβ_mem : β ∈ 𝓑_broad := by
        rw [Finset.mem_filter]
        exact ⟨Fintype.mem_piFinset.mpr fun j ↦ (Finset.mem_filter.mp (hβ_sig j)).1, hβ_det⟩
      have hsum_le_Mm :
          ∫⁻ x in Q m, ‖(∑ c ∈ 𝓣, f c : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) x‖ₑ ^ p ≤
            ENNReal.ofReal ((𝒜.card : ℝ) ^ p) * M_m := by
        have hpt_a : ∀ x, ‖(∑ c ∈ 𝓣, f c : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) x‖ₑ ^ p ≤
            ENNReal.ofReal ((𝒜.card : ℝ) ^ (p - 1)) * ∑ β' ∈ 𝒜, ‖F β' x‖ₑ ^ p := fun x ↦ by
          rw [hsum_F]
          have htri : ‖(∑ β' ∈ 𝒜, F β' : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) x‖ₑ ≤
              ∑ β' ∈ 𝒜, ‖F β' x‖ₑ := by simpa using eNorm_sum_le 𝒜 (fun β' ↦ F β' x)
          exact (ENNReal.rpow_le_rpow htri hp_pos.le).trans
            (ennreal_sum_rpow_le_card_rpow_mul_sum 𝒜 (fun β' ↦ ‖F β' x‖ₑ) hp_ge1)
        calc ∫⁻ x in Q m, ‖(∑ c ∈ 𝓣, f c : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) x‖ₑ ^ p
            ≤ ENNReal.ofReal ((𝒜.card : ℝ) ^ (p - 1)) * ∑ β' ∈ 𝒜, I m β' := by
              refine (lintegral_mono hpt_a).trans_eq ?_
              rw [lintegral_const_mul _ (Finset.measurable_sum _ fun β' _ ↦
                (F β').continuous.eNorm.measurable.pow_const p),
                lintegral_finsetSum _ fun β' _ ↦
                  (F β').continuous.eNorm.measurable.pow_const p]
          _ ≤ ENNReal.ofReal ((𝒜.card : ℝ) ^ (p - 1)) * ∑ _ ∈ 𝒜, M_m :=
              mul_le_mul_right (Finset.sum_le_sum fun β' hβ' ↦ Finset.le_sup hβ') _
          _ = ENNReal.ofReal ((𝒜.card : ℝ) ^ p) * M_m := by
              rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← mul_assoc,
                ← ENNReal.ofReal_mul (Real.rpow_nonneg h𝒜_card_pos.le _)]
              congr 2
              calc (𝒜.card : ℝ) ^ (p - 1) * (𝒜.card : ℝ)
                  = (𝒜.card : ℝ) ^ (p - 1) * (𝒜.card : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = (𝒜.card : ℝ) ^ p := by rw [← Real.rpow_add h𝒜_card_pos, sub_add_cancel]
      have hMm_le_prod : M_m ≤ ENNReal.ofReal ((𝒜.card : ℝ) ^ p * C_B * (N₀ : ℝ) ^ (k + 2)) *
          ∏ j : Fin (k + 2),
            (weightedCubeAvg E (sepGridCtr (N₀ : ℝ) m) (N₀ : ℝ) (midExp k)
              (F (β j)) ^ (2 : ℝ)) ^ β_exp := by
        have hk2_pos : (0 : ℝ) < (k + 2 : ℝ) := by positivity
        have hj : ∀ j : Fin (k + 2),
            M_m ^ (1 / (k + 2 : ℝ)) ≤
              ENNReal.ofReal (((𝒜.card : ℝ) ^ p * (C_B * (N₀ : ℝ) ^ (k + 2))) ^
                (1 / (k + 2 : ℝ))) *
              (weightedCubeAvg E (sepGridCtr (N₀ : ℝ) m) (N₀ : ℝ) (midExp k)
                (F (β j)) ^ (2 : ℝ)) ^ β_exp := fun j ↦ by
          have hβj2 : ∀ i, |β j i| ≤ 2 := by
            obtain ⟨c, _, hc_eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (hβ_sig j)).1
            rw [← hc_eq]
            exact fun i ↦ boxGrid_cube_subset_two hN₀_pos_nat c
              (mem_hypersurfaceCube_iff.mpr fun l ↦ by rw [sub_self, abs_zero]; positivity) i
          have hF_supp_j : tsupport (𝓕 (F (β j) : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
              hypersurfaceVerticalNbhd (modelPhase η σ) ((N₀ : ℝ)⁻¹ ^ 2)
                (hypersurfaceCube (β j) ((A + 1) * (N₀ : ℝ)⁻¹)) := by
            have hδ_le_N₀ : δ ≤ (N₀ : ℝ)⁻¹ ^ 2 := by
              rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos hN₀_pos 2), mul_comm]
              exact hN₀2δ.le
            refine (tsupport_fourier_fiber_boxGrid_subset hN₀_pos_nat (by linarith) hδ hN₀2δ.le
              𝓣 h𝓣 f hsupp (β j)).trans fun ξ hξ ↦ ?_
            rw [mem_hypersurfaceVerticalNbhd_iff] at hξ ⊢
            exact ⟨hξ.1, hξ.2.trans hδ_le_N₀⟩
          have hI_le := hbern hN₀_ge1 η hη σ hσ (β j) hβj2 (F (β j)) hF_supp_j
            (sepGridCtr (N₀ : ℝ) m)
          have hM1 : M_m ≤ ENNReal.ofReal ((𝒜.card : ℝ) ^ p * (C_B * (N₀ : ℝ) ^ (k + 2))) *
              weightedCubeAvg E (sepGridCtr (N₀ : ℝ) m) (N₀ : ℝ) (midExp k) (F (β j)) ^ p := by
            refine ((Finset.mem_filter.mp (hβ_sig j)).2).trans ?_
            refine (mul_le_mul_right hI_le _).trans_eq ?_
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg h𝒜_card_pos.le _)]
          have hpow := ENNReal.rpow_le_rpow hM1 (by positivity : (0 : ℝ) ≤ 1 / (k + 2 : ℝ))
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos h𝒜_card_pos _)
              (mul_pos hCB (pow_pos hN₀_pos _))),
            ← ENNReal.rpow_mul] at hpow
          refine hpow.trans_eq ?_
          congr 1
          rw [← ENNReal.rpow_mul, show (2 : ℝ) * β_exp = p * (1 / (k + 2 : ℝ)) by
            dsimp only [β_exp]; field_simp [hk2_pos.ne']]
        calc M_m = ∏ _ : Fin (k + 2), M_m ^ (1 / (k + 2 : ℝ)) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
                show (1 / (k + 2 : ℝ)) * ((k + 2 : ℕ) : ℝ) = 1 by
                  push_cast; field_simp [hk2_pos.ne'], ENNReal.rpow_one]
          _ ≤ ∏ j : Fin (k + 2),
                (ENNReal.ofReal (((𝒜.card : ℝ) ^ p * (C_B * (N₀ : ℝ) ^ (k + 2))) ^
                  (1 / (k + 2 : ℝ))) *
                (weightedCubeAvg E (sepGridCtr (N₀ : ℝ) m) (N₀ : ℝ) (midExp k)
                  (F (β j)) ^ (2 : ℝ)) ^ β_exp) := Finset.prod_le_prod fun j _ ↦ hj j
          _ = ENNReal.ofReal ((𝒜.card : ℝ) ^ p * C_B * (N₀ : ℝ) ^ (k + 2)) *
                ∏ j : Fin (k + 2),
                  (weightedCubeAvg E (sepGridCtr (N₀ : ℝ) m) (N₀ : ℝ) (midExp k)
                    (F (β j)) ^ (2 : ℝ)) ^ β_exp := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast,
                ← Real.rpow_mul (by positivity),
                show (1 / (k + 2 : ℝ)) * ((k + 2 : ℕ) : ℝ) = 1 by
                  push_cast; field_simp [hk2_pos.ne'], Real.rpow_one, mul_assoc]
      have hbroad_le :
          ∫⁻ x in Q m, ‖(∑ c ∈ 𝓣, f c : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) x‖ₑ ^ p ≤
            Broad m := by
        calc ∫⁻ x in Q m, ‖(∑ c ∈ 𝓣, f c : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) x‖ₑ ^ p
            ≤ ENNReal.ofReal ((𝒜.card : ℝ) ^ p) *
                (ENNReal.ofReal ((𝒜.card : ℝ) ^ p * C_B * (N₀ : ℝ) ^ (k + 2)) *
                  ∏ j : Fin (k + 2),
                    (weightedCubeAvg E (sepGridCtr (N₀ : ℝ) m) (N₀ : ℝ) (midExp k)
                      (F (β j)) ^ (2 : ℝ)) ^ β_exp) :=
              hsum_le_Mm.trans (mul_le_mul_right hMm_le_prod _)
          _ = ENNReal.ofReal ((𝒜.card : ℝ) ^ (2 * p) * C_B * (N₀ : ℝ) ^ (k + 2)) *
                ∏ j : Fin (k + 2),
                  (weightedCubeAvg E (sepGridCtr (N₀ : ℝ) m) (N₀ : ℝ) (midExp k)
                    (F (β j)) ^ (2 : ℝ)) ^ β_exp := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              congr 2
              have hsq : (𝒜.card : ℝ) ^ p * (𝒜.card : ℝ) ^ p = (𝒜.card : ℝ) ^ (2 * p) := by
                rw [← Real.rpow_add h𝒜_card_pos]; congr 1; ring
              calc (𝒜.card : ℝ) ^ p * ((𝒜.card : ℝ) ^ p * C_B * (N₀ : ℝ) ^ (k + 2))
                  = ((𝒜.card : ℝ) ^ p * (𝒜.card : ℝ) ^ p) * C_B * (N₀ : ℝ) ^ (k + 2) := by ring
                _ = _ := by rw [hsq]
          _ ≤ Broad m :=
              mul_le_mul_right (Finset.single_le_sum (f := fun τ : Fin (k + 2) → _ ↦
                ∏ j : Fin (k + 2), (weightedCubeAvg E (sepGridCtr (N₀ : ℝ) m) (N₀ : ℝ)
                  (midExp k) (F (τ j)) ^ (2 : ℝ)) ^ β_exp) (fun _ _ ↦ zero_le) hβ_mem) _
      exact hbroad_le.trans le_add_self
  have htsum_small : ∑' m : Fin (k + 2) → ℤ, Small m ≤ ENNReal.ofReal (1 / 4) * M_0 := by
    have hfib := fiber_sum_eLpNorm_le_of_hdec hN₀_pos_nat hB hδ hN₀2δ hη
      (fun η' hη' S' hS' g hg ↦ hdec N₀ hK_le_N₀ hN₀2δ η' hη' σ hσ S' hS' g hg) 𝓣 h𝓣 f hsupp
    have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
    have hI_sum : ∀ β ∈ 𝒜, ∑' m : Fin (k + 2) → ℤ, I m β ≤
        eLpNorm (F β : EuclideanSpace ℝ (Fin (k + 2)) → ℂ) (ENNReal.ofReal p) volume ^ p :=
      fun β _ ↦ by
        refine (tsum_setLIntegral_gridCenter_le hN₀_pos _).trans_eq ?_
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
            (F β).continuous.aestronglyMeasurable,
          ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    have hcoeff : (2 : ℝ) ^ (p - 1) *
        (N₀ : ℝ) ^ (-(2 * p * ε) - (k + 1 : ℝ) * p * E_p) ≤ 1 / 4 := by
      have h2pε_nn : 0 ≤ 2 * p * ε := by positivity
      have h1 : (N₀ : ℝ) ^ (-(2 * p * ε) - (k + 1 : ℝ) * p * E_p) ≤
          (N₀ : ℝ) ^ (-((k + 1 : ℝ) * p * E_p)) :=
        Real.rpow_le_rpow_of_exponent_le hN₀_ge1 (by linarith)
      have h2 : (N₀ : ℝ) ^ (-((k + 1 : ℝ) * p * E_p)) ≤
          (K : ℝ) ^ (-((k + 1 : ℝ) * p * E_p)) :=
        Real.rpow_le_rpow_of_nonpos hK_pos (by exact_mod_cast hK_le_N₀)
          (neg_nonpos.mpr (by positivity))
      exact (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)).trans hK_small
    calc ∑' m : Fin (k + 2) → ℤ, Small m
        = ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) * ∑ β ∈ 𝒜, ∑' m : Fin (k + 2) → ℤ, I m β := by
          dsimp only [Small]
          rw [ENNReal.tsum_mul_left, sepC2_tsum_finset_sum]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
            ∑ β ∈ 𝒜, eLpNorm (F β : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
              (ENNReal.ofReal p) volume ^ p :=
          mul_le_mul_right (Finset.sum_le_sum hI_sum) _
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
            (ENNReal.ofReal ((N₀ : ℝ) ^ (-(2 * p * ε) - (k + 1 : ℝ) * p * E_p) * D ^ p) *
              U_tot) := mul_le_mul_right hfib _
      _ = ENNReal.ofReal ((2 : ℝ) ^ (p - 1) *
            (N₀ : ℝ) ^ (-(2 * p * ε) - (k + 1 : ℝ) * p * E_p)) * M_0 := by
          dsimp only [M_0]
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg hN₀_pos.le _), ← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ ≤ ENNReal.ofReal (1 / 4) * M_0 := mul_le_mul_left (ENNReal.ofReal_le_ofReal hcoeff) M_0
  have htsum_narrow : ∑' m : Fin (k + 2) → ℤ, Narrow m ≤ ENNReal.ofReal (1 / 4) * M_0 := by
    let c₀ : EuclideanSpace ℝ (Fin (k + 2)) := WithLp.toLp 2 fun _ ↦ (N₀ : ℝ) / 2
    have hcenter_eq : ∀ m : Fin (k + 2) → ℤ,
        sepGridCtr (N₀ : ℝ) m = c₀ + (N₀ : ℝ) • sepIV m := fun m ↦ by
      ext i; simp only [sepGridCtr_apply, c₀, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, sepIV_apply]; ring
    have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
    have hH_sum : ∀ α ∈ ℬ,
        ∑' m : Fin (k + 2) → ℤ, ∫⁻ x, ‖H_piece α x‖ₑ ^ p *
            ENNReal.ofReal (sepPolyWt E (sepGridCtr (N₀ : ℝ) m) (N₀ : ℝ) x) ≤
          ENNReal.ofReal C_grid * eLpNorm (H_piece α : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
            (ENNReal.ofReal p) volume ^ p := fun α _ ↦ by
      have hmt : ∀ m : Fin (k + 2) → ℤ, AEMeasurable (fun x ↦
          ‖H_piece α x‖ₑ ^ p *
            ENNReal.ofReal (sepPolyWt E (sepGridCtr (N₀ : ℝ) m) (N₀ : ℝ) x)) volume := fun m ↦
        (((H_piece α).continuous.eNorm.measurable.pow_const p).mul
          (measurable_ofReal_polyWeight hN₀_pos _)).aemeasurable
      calc ∑' m : Fin (k + 2) → ℤ, _
          = ∫⁻ x, ‖H_piece α x‖ₑ ^ p *
              ∑' m : Fin (k + 2) → ℤ,
                ENNReal.ofReal (sepPolyWt E (sepGridCtr (N₀ : ℝ) m) (N₀ : ℝ) x) := by
            rw [← lintegral_tsum hmt]
            exact lintegral_congr fun x ↦ ENNReal.tsum_mul_left
        _ ≤ ∫⁻ x, ‖H_piece α x‖ₑ ^ p * ENNReal.ofReal C_grid :=
            lintegral_mono fun x ↦
              mul_le_mul_right (by simpa only [hcenter_eq] using hgrid c₀ x hN₀_pos) _
        _ = ENNReal.ofReal C_grid * eLpNorm (H_piece α : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
              (ENNReal.ofReal p) volume ^ p := by
            rw [lintegral_mul_const _ ((H_piece α).continuous.eNorm.measurable.pow_const p),
              mul_comm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
                (H_piece α).continuous.aestronglyMeasurable,
              ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul,
              one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    have hfibK := fiber_sum_eLpNorm_le_of_hdec hK_pos_nat hB hδ hK2δ hη
      (fun η' hη' S' hS' g hg ↦ hdec K le_rfl hK2δ η' hη' σ hσ S' hS' g hg) 𝓣 h𝓣 f hsupp
    have hK_cancel : (K : ℝ) ^ ((k + 1 : ℝ) * p * E_p + p * ε / 2) *
        (K : ℝ) ^ (-(2 * p * ε) - (k + 1 : ℝ) * p * E_p) =
        (K : ℝ) ^ (-((3 / 2 : ℝ) * p * ε)) := by
      rw [← Real.rpow_add hK_pos]; congr 1; ring
    calc ∑' m : Fin (k + 2) → ℤ, Narrow m
        = ENNReal.ofReal ((2 : ℝ) ^ (p - 1) * C_nar ^ p * C_bump *
            (K : ℝ) ^ ((k + 1 : ℝ) * p * E_p + p * ε / 2)) *
            ∑ α ∈ ℬ, ∑' m : Fin (k + 2) → ℤ, ∫⁻ x, ‖H_piece α x‖ₑ ^ p *
              ENNReal.ofReal (sepPolyWt E (sepGridCtr (N₀ : ℝ) m) (N₀ : ℝ) x) := by
          dsimp only [Narrow]
          rw [ENNReal.tsum_mul_left, sepC2_tsum_finset_sum]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (p - 1) * C_nar ^ p * C_bump *
            (K : ℝ) ^ ((k + 1 : ℝ) * p * E_p + p * ε / 2)) *
            (ENNReal.ofReal C_grid * ∑ α ∈ ℬ,
              eLpNorm (H_piece α : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)
                (ENNReal.ofReal p) volume ^ p) := by
          refine mul_le_mul_right ((Finset.sum_le_sum hH_sum).trans_eq ?_) _
          rw [Finset.mul_sum]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (p - 1) * C_nar ^ p * C_bump *
            (K : ℝ) ^ ((k + 1 : ℝ) * p * E_p + p * ε / 2)) *
            (ENNReal.ofReal C_grid *
              (ENNReal.ofReal ((K : ℝ) ^ (-(2 * p * ε) - (k + 1 : ℝ) * p * E_p) * D ^ p) *
                U_tot)) := mul_le_mul_right (mul_le_mul_right hfibK _) _
      _ = ENNReal.ofReal ((2 : ℝ) ^ (p - 1) * C_nar ^ p * C_bump * C_grid *
            (K : ℝ) ^ (-((3 / 2 : ℝ) * p * ε))) * M_0 := by
          dsimp only [M_0]
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg hK_pos.le _),
            ← mul_assoc, ← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_assoc]
          congr 2
          calc (2 : ℝ) ^ (p - 1) * C_nar ^ p * C_bump *
                (K : ℝ) ^ ((k + 1 : ℝ) * p * E_p + p * ε / 2) * C_grid *
                (K : ℝ) ^ (-(2 * p * ε) - (k + 1 : ℝ) * p * E_p)
              = (2 : ℝ) ^ (p - 1) * C_nar ^ p * C_bump * C_grid *
                  ((K : ℝ) ^ ((k + 1 : ℝ) * p * E_p + p * ε / 2) *
                    (K : ℝ) ^ (-(2 * p * ε) - (k + 1 : ℝ) * p * E_p)) := by ring
            _ = _ := by rw [hK_cancel]
      _ ≤ ENNReal.ofReal (1 / 4) * M_0 := mul_le_mul_left (ENNReal.ofReal_le_ofReal hK_nar) M_0
  have htsum_broad : ∑' m : Fin (k + 2) → ℤ, Broad m ≤ ENNReal.ofReal (1 / 4) * M_0 :=
    modelDecoupling_broad_tsum k hM hCB hCtower hB hδ hK2 hK_le_N₀ hs_min1 hNs_lt1 hN₀_det
      hs_min_le htower hdec hη hσ h𝓣 hsupp
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
  have hfn_sum : (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) =
      ((∑ c ∈ 𝓣, f c : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) :
        EuclideanSpace ℝ (Fin (k + 2)) → ℂ) := by
    ext x; simp
  have htot_p : eLpNorm (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ))
      (ENNReal.ofReal p) volume ^ p ≤ M_0 := by
    rw [hfn_sum, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
        (∑ c ∈ 𝓣, f c : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)).continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    calc ∫⁻ x, ‖(∑ c ∈ 𝓣, f c : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) x‖ₑ ^ p
        ≤ ∑' m : Fin (k + 2) → ℤ,
            ∫⁻ x in Q m, ‖(∑ c ∈ 𝓣, f c : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) x‖ₑ ^ p :=
          lintegral_le_tsum_gridCenter hN₀_pos _
      _ ≤ ∑' m : Fin (k + 2) → ℤ, (Small m + Narrow m + Broad m) := tsum_le_tsum hQ_bound
      _ = (∑' m, Small m) + (∑' m, Narrow m) + ∑' m, Broad m := by
          rw [tsum_add, tsum_add]
      _ ≤ ENNReal.ofReal (1 / 4) * M_0 + ENNReal.ofReal (1 / 4) * M_0 +
            ENNReal.ofReal (1 / 4) * M_0 :=
          add_le_add (add_le_add htsum_small htsum_narrow) htsum_broad
      _ = ENNReal.ofReal (3 / 4) * M_0 := by
          rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          norm_num
      _ ≤ ENNReal.ofReal 1 * M_0 :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal (by norm_num)) M_0
      _ = M_0 := by simp
  rw [hypersurfaceDecouplingBound_iff]
  have hpow := ENNReal.rpow_le_rpow htot_p (by positivity : (0 : ℝ) ≤ 1 / p)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
  refine hpow.trans_eq ?_
  dsimp only [M_0, U_tot]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hD_pos p),
    ← Real.rpow_mul hD_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Inductive upgrade: `ModelDecouplingProp m` for all `m < k` implies `ModelDecouplingProp k`. -/
private theorem modelDecoupling_of_lt (k : ℕ) (hIH : ∀ m < k, ModelDecouplingProp m) :
    ModelDecouplingProp k := by
  intro ε M c_eta A hε hM hc_eta hA
  let p : ℝ := critExp k
  have hp_gt2 : 2 < p := critExp_gt_two k
  have hp_pos : 0 < p := critExp_pos k
  obtain ⟨K, N₀, s_min, hK2, _, _, hs_min1, hstep⟩ := modelDecoupling_step k hIH hε hM hc_eta hA
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
  have hNs_pos : (0 : ℝ) < ((N₀ ^ (2 ^ s_min) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (pow_pos (by omega) _)
  let δ_min : ℝ := (1 / 2 : ℝ) * (((N₀ ^ (2 ^ s_min) : ℕ) : ℝ) ^ 2)⁻¹
  have hδmin_pos : 0 < δ_min := by positivity
  let B : ℝ := max 1 ((4 : ℝ) ^ ((k + 1 : ℝ) * (1 - 1 / p)) *
    (Real.sqrt δ_min) ^ (-((k + 1 : ℝ) / 2)))
  have hB_ge1 : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := by linarith
  have hind : ∀ n : ℕ, ∀ {δ : ℝ}, (K : ℝ) ^ (-(2 * (n : ℝ))) ≤ δ → δ < 1 →
      ∀ (η : ℝ → ℝ), IsModelCurve η M c_eta →
        ∀ (σ : Fin k → ℝ), IsSignTuple σ →
          ∀ (𝓣 : Finset (EuclideanSpace ℝ (Fin (k + 1)))),
            IsPartialCubeTiling (k + 1) (Real.sqrt δ) 𝓣 →
            ∀ (f : EuclideanSpace ℝ (Fin (k + 1)) →
              𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)),
              (∀ c ∈ 𝓣,
                tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
                  hypersurfaceVerticalNbhd (modelPhase η σ) δ
                    (hypersurfaceCube c (A * Real.sqrt δ))) →
              HypersurfaceDecouplingBound 𝓣 f p p
                (B * δ ^ (-ε) * modelDecouplingScale k p δ) := by
    intro n
    induction n with
    | zero =>
      intro δ hδ_ge hδ_lt
      simp only [Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero] at hδ_ge
      linarith
    | succ n ih =>
      intro δ hδ_ge hδ_lt η hη σ hσ 𝓣 h𝓣 f hsupp
      have hδ_pos : 0 < δ := lt_of_lt_of_le (Real.rpow_pos_of_pos hK_pos _) hδ_ge
      by_cases hbase : δ_min ≤ δ
      · have htriv := hypersurfaceDecouplingBound_trivial 𝓣 f (by linarith : 1 ≤ p)
        refine hypersurfaceDecouplingBound_mono ?_ htriv
        have hcard := h𝓣.card_le_four_div_pow
        have h1mp : 0 ≤ 1 - 1 / p := by
          have : 1 / p ≤ 1 := (div_le_one hp_pos).mpr (by linarith)
          linarith
        have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
        have hsqrt_min_pos : 0 < Real.sqrt δ_min := Real.sqrt_pos.mpr hδmin_pos
        have hδ_neg_ge1 : 1 ≤ δ ^ (-ε) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ_pos hδ_lt.le (by linarith)
        have hcard_rpow : (𝓣.card : ℝ) ^ (1 - 1 / p) ≤
            (4 : ℝ) ^ ((k + 1 : ℝ) * (1 - 1 / p)) *
              (Real.sqrt δ) ^ (-((k + 1 : ℝ) / 2)) * modelDecouplingScale k p δ := by
          calc (𝓣.card : ℝ) ^ (1 - 1 / p)
              ≤ ((4 / Real.sqrt δ) ^ (k + 1)) ^ (1 - 1 / p) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hcard h1mp
            _ = (4 / Real.sqrt δ) ^ ((k + 1 : ℝ) * (1 - 1 / p)) := by
                rw [← Real.rpow_natCast (4 / Real.sqrt δ) (k + 1),
                  ← Real.rpow_mul (by positivity)]
                push_cast; rfl
            _ = (4 : ℝ) ^ ((k + 1 : ℝ) * (1 - 1 / p)) *
                  (Real.sqrt δ) ^ (-((k + 1 : ℝ) * (1 - 1 / p))) := by
                rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
                  Real.inv_rpow hsqrt_pos.le, ← Real.rpow_neg hsqrt_pos.le]
            _ = (4 : ℝ) ^ ((k + 1 : ℝ) * (1 - 1 / p)) *
                  (Real.sqrt δ) ^ (-((k + 1 : ℝ) / 2)) * modelDecouplingScale k p δ := by
                rw [modelDecouplingScale_apply, mul_assoc, ← Real.rpow_add hsqrt_pos]
                congr 2; ring
        have hsqrt_mono : (Real.sqrt δ) ^ (-((k + 1 : ℝ) / 2)) ≤
            (Real.sqrt δ_min) ^ (-((k + 1 : ℝ) / 2)) :=
          Real.rpow_le_rpow_of_nonpos hsqrt_min_pos (Real.sqrt_le_sqrt hbase)
            (neg_nonpos.mpr (by positivity))
        have hB_ge : (4 : ℝ) ^ ((k + 1 : ℝ) * (1 - 1 / p)) *
            (Real.sqrt δ) ^ (-((k + 1 : ℝ) / 2)) ≤ B :=
          (mul_le_mul_of_nonneg_left hsqrt_mono (by positivity)).trans (le_max_right _ _)
        calc (𝓣.card : ℝ) ^ (1 - 1 / p)
            ≤ ((4 : ℝ) ^ ((k + 1 : ℝ) * (1 - 1 / p)) *
                (Real.sqrt δ) ^ (-((k + 1 : ℝ) / 2))) * modelDecouplingScale k p δ := hcard_rpow
          _ ≤ (B * δ ^ (-ε)) * modelDecouplingScale k p δ := by
              refine mul_le_mul_of_nonneg_right ?_ (modelDecouplingScale_pos k p hδ_pos).le
              calc _ ≤ B * 1 := by linarith
                _ ≤ B * δ ^ (-ε) := mul_le_mul_of_nonneg_left hδ_neg_ge1 hB_pos.le
      · push Not at hbase
        have hδ_small : ((N₀ ^ (2 ^ s_min) : ℕ) : ℝ) ^ 2 * δ < 1 / 2 := by
          have h1 := mul_lt_mul_of_pos_left hbase (pow_pos hNs_pos 2)
          have h2 : ((N₀ ^ (2 ^ s_min) : ℕ) : ℝ) ^ 2 * δ_min = 1 / 2 := by
            dsimp only [δ_min]
            rw [← mul_assoc, mul_comm _ (1 / 2 : ℝ), mul_assoc,
              mul_inv_cancel₀ (pow_pos hNs_pos 2).ne', mul_one]
          linarith
        refine hstep hB_pos hδ_pos hδ_small ?_ η hη σ hσ 𝓣 h𝓣 f hsupp
        intro N hKN hN2δ η' hη' σ' hσ' S' hS' g hg
        have hN_ge_K : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hKN
        have hN2δ_ge : (K : ℝ) ^ (-(2 * (n : ℝ))) ≤ (N : ℝ) ^ 2 * δ := by
          calc (K : ℝ) ^ (-(2 * (n : ℝ)))
              = (K : ℝ) ^ 2 * (K : ℝ) ^ (-(2 * ((n + 1 : ℕ) : ℝ))) := by
                rw [← Real.rpow_natCast (K : ℝ) 2, ← Real.rpow_add hK_pos]
                congr 1; push_cast; ring
            _ ≤ (N : ℝ) ^ 2 * δ :=
                mul_le_mul (pow_le_pow_left₀ hK_pos.le hN_ge_K 2) hδ_ge
                  (Real.rpow_nonneg hK_pos.le _) (sq_nonneg _)
        exact ih hN2δ_ge hN2δ η' hη' σ' hσ' S' hS' g hg
  refine ⟨B, hB_pos, fun {δ} hδ hδ1 η hη σ hσ 𝓣 h𝓣 f hsupp ↦ ?_⟩
  have hK1 : (1 : ℝ) < (K : ℝ) := by linarith [hK_ge2]
  have hK2_gt1 : (1 : ℝ) < (K : ℝ) ^ 2 := by
    rw [sq]; exact one_lt_mul_of_lt_of_le hK1 hK1.le
  have hKinv_lt1 : ((K : ℝ) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hK2_gt1
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ hKinv_lt1
  have hge : (K : ℝ) ^ (-(2 * (n : ℝ))) ≤ δ := by
    refine le_of_lt (lt_of_eq_of_lt ?_ hn)
    rw [inv_pow, ← Real.rpow_natCast ((K : ℝ) ^ 2) n, ← Real.rpow_neg (sq_nonneg _),
      ← Real.rpow_natCast (K : ℝ) 2, ← Real.rpow_mul hK_pos.le]
    congr 1; push_cast; ring
  exact hind n hge hδ1 η hη σ hσ 𝓣 h𝓣 f hsupp

/-- **Critical-exponent Bourgain–Demeter model hypersurface decoupling** for all `k : ℕ`:
for every `(k + 1)`-dimensional separable model hypersurface `modelPhase η σ` (`η` a nonvanishing
`C²` model curve, `σ ∈ {±1}^k`), $\ell^{p_c}(L^{p_c})$ decoupling holds at the sharp critical
exponent `p_c = 2(k + 3) / (k + 1)` on every partial `√δ`-cube tiling of `[-2, 2]^{k + 1}` for
`0 < δ < 1`. -/
theorem modelDecoupling_critical : ∀ k : ℕ, ModelDecouplingProp k :=
  Nat.strongRec fun k hIH ↦ modelDecoupling_of_lt k hIH

end ModelDecouplingProof

end MeasureTheory
