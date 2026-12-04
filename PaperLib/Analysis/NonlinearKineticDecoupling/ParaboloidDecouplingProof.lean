module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ParaboloidBump

/-!
# Bourgain–Demeter $\ell^2(L^p)$ Decoupling for the Standard Elliptic Paraboloid

Completes the Bourgain–Guth broad–narrow induction on scales and dimension for the standard
elliptic paraboloid in $\mathbb{R}^{m+1}$ (`m ≥ 1`, `2 ≤ p ≤ 2(m + 2)/m`), yielding
`stdParabDecoupling_bound` for all $\varepsilon > 0$, scales $N \ge 1$, and apertures $A \ge 1$.

## Main declarations

* `MeasureTheory.stdParabDecoupling_bound`: full Bourgain–Demeter $\ell^2(L^p)$ decoupling for
  the standard elliptic paraboloid in $\mathbb{R}^{m+1}$ (`m ≥ 1`, `2 ≤ p ≤ 2(m + 2)/m`,
  `ε > 0`, `A ≥ 1`, all scales `N ≥ 1`).
-/

@[expose] public section

namespace MeasureTheory

open FourierTransform
open scoped ENNReal NNReal SchwartzMap RealInnerProductSpace

/-! ### Section 4: Infimum-Exponent Contradiction and Main Decoupling Theorem -/

section MainParaboloidDecoupling

private lemma exists_pow_two_rpow_le {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η) {B : ℝ} (hB : 0 < B) :
    ∃ k : ℕ, 1 ≤ k ∧ A * ((2 ^ k : ℕ) : ℝ) ^ (-η) ≤ B := by
  have h1 : ∃ k : ℕ, (A / B) ^ (1 / η) < (2 : ℝ) ^ k := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((A / B) ^ (1 / η))
    exact ⟨n, hn.trans (by exact_mod_cast Nat.lt_two_pow_self)⟩
  obtain ⟨k, hk⟩ := h1
  refine ⟨max 1 k, le_max_left _ _, ?_⟩
  have h2k : (A / B) ^ (1 / η) ≤ ((2 ^ max 1 k : ℕ) : ℝ) := by
    have hpow : (2 : ℝ) ^ k ≤ ((2 ^ max 1 k : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right zero_lt_two (le_max_right 1 k)
    exact hk.le.trans hpow
  have hpow := Real.rpow_le_rpow (by positivity) h2k hη.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hη.ne', Real.rpow_one] at hpow
  have hpos : (0 : ℝ) < ((2 ^ max 1 k : ℕ) : ℝ) ^ η := by positivity
  rw [Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv, div_le_iff₀ hpos]
  have h2 := (div_le_iff₀ hB).mp hpow
  linarith

private lemma parabGrid_sum_filter_coarse {m M K : ℕ}
    (coarse : ParabGridIdx m K → ParabGridIdx m M)
    (F : ParabGridIdx m K → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (G : ParabGridIdx m M → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (hG : ∀ α : ParabGridIdx m M,
      G α = ∑ τ ∈ Finset.univ.filter (fun τ : ParabGridIdx m K ↦ coarse τ = α), F τ)
    (U : Finset (ParabGridIdx m M)) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (∑ α ∈ U, (G α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x =
      (∑ τ ∈ Finset.univ.filter (fun τ : ParabGridIdx m K ↦ coarse τ ∈ U),
        (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x := by
  simp only [Finset.sum_apply, hG, sum_apply]
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter fun τ : ParabGridIdx m K ↦ coarse τ ∈ U)
    (t := U) (g := coarse) (fun τ hτ ↦ (Finset.mem_filter.mp hτ).2) (fun τ ↦ F τ x)]
  refine Finset.sum_congr rfl fun α hα ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ ⟨by rw [h]; exact hα, h⟩, fun h ↦ h.2⟩

private lemma parabGrid_cube_split_bound {m M K : ℕ} {p K_r : ℝ} (hp0 : 0 < p)
    (coarse : ParabGridIdx m K → ParabGridIdx m M)
    (F : ParabGridIdx m K → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (G : ParabGridIdx m M → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (hG : ∀ α : ParabGridIdx m M,
      G α = ∑ τ ∈ Finset.univ.filter (fun τ : ParabGridIdx m K ↦ coarse τ = α), F τ)
    (n : Fin (m + 1) → ℤ) (S : Finset (ParabGridIdx m K)) (isBroad : Prop)
    (U : Finset (ParabGridIdx m M)) (hU_nar : ¬ isBroad → U = S.image coarse)
    (tailBound : ℝ≥0∞)
    (htail : ∀ T : Finset (ParabGridIdx m K), (∀ τ ∈ T, τ ∉ S) →
      ∫⁻ x in latticeCube K_r n,
        ‖(∑ τ ∈ T, (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p ≤ tailBound) :
    ∫⁻ x in latticeCube K_r n,
      ‖(∑ τ : ParabGridIdx m K, (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p ≤
    ENNReal.ofReal ((2 : ℝ) ^ p) *
      ((⨆ (_ : isBroad),
          ∫⁻ x in latticeCube K_r n,
            ‖(∑ τ ∈ S, (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p) +
       (∫⁻ x in latticeCube K_r n,
          ‖(∑ α ∈ U, (G α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p) +
       tailBound) := by
  classical
  have hmeas : MeasurableSet (latticeCube K_r n) := measurableSet_euclidIco _ _
  by_cases hbr : isBroad
  · let T := Finset.univ.filter fun τ : ParabGridIdx m K ↦ τ ∉ S
    have hpt : ∀ x, ‖(∑ τ : ParabGridIdx m K,
          (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p ≤
        ENNReal.ofReal ((2 : ℝ) ^ p) *
          (‖(∑ τ ∈ S, (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p +
           ‖(∑ τ ∈ T, (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p) := fun x ↦ by
      have hsp : (∑ τ : ParabGridIdx m K, (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x =
          (∑ τ ∈ S, (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x +
          (∑ τ ∈ T, (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x := by
        simp only [Finset.sum_apply, T]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun τ ↦ τ ∈ S)]
        congr 1; exact Finset.sum_congr (by ext τ; simp) fun _ _ ↦ rfl
      rw [hsp]
      exact (ENNReal.rpow_le_rpow (eNorm_add_le _ _) hp0.le).trans (enorm_add_rpow_le hp0.le)
    refine (setLIntegral_mono' hmeas fun x _ ↦ hpt x).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left (by
        have hc : Continuous (∑ τ ∈ S, (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) := by
          convert continuous_finsetSum S fun τ _ ↦ (F τ).continuous using 1
          ext x; simp
        exact hc.eNorm.measurable.pow_const p)]
    refine mul_le_mul_right ?_ _
    rw [ciSup_pos hbr]
    have hT : ∀ τ ∈ T, τ ∉ S := fun τ hτ ↦ (Finset.mem_filter.mp hτ).2
    exact (add_le_add le_rfl (htail T hT)).trans (add_le_add le_self_add le_rfl)
  · let T := Finset.univ.filter fun τ : ParabGridIdx m K ↦ coarse τ ∉ U
    have hpt : ∀ x, ‖(∑ τ : ParabGridIdx m K,
          (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p ≤
        ENNReal.ofReal ((2 : ℝ) ^ p) *
          (‖(∑ α ∈ U, (G α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p +
           ‖(∑ τ ∈ T, (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p) := fun x ↦ by
      have hsp : (∑ τ : ParabGridIdx m K, (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x =
          (∑ α ∈ U, (G α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x +
          (∑ τ ∈ T, (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x := by
        rw [parabGrid_sum_filter_coarse coarse F G hG U x]; simp only [Finset.sum_apply, T]
        exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun τ ↦ coarse τ ∈ U) _).symm
      rw [hsp]
      exact (ENNReal.rpow_le_rpow (eNorm_add_le _ _) hp0.le).trans (enorm_add_rpow_le hp0.le)
    refine (setLIntegral_mono' hmeas fun x _ ↦ hpt x).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left (by
        have hc : Continuous (∑ α ∈ U, (G α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) := by
          convert continuous_finsetSum U fun α _ ↦ (G α).continuous using 1
          ext x; simp
        exact hc.eNorm.measurable.pow_const p)]
    refine mul_le_mul_right ?_ _
    rw [iSup_neg hbr, bot_eq_zero, zero_add]
    have hT : ∀ τ ∈ T, τ ∉ S := fun τ hτ hτS ↦
      (Finset.mem_filter.mp hτ).2 (by rw [hU_nar hbr]; exact Finset.mem_image_of_mem _ hτS)
    exact add_le_add le_rfl (htail T hT)

private lemma parabGrid_refine_l2_sum {m N₁ N₂ N : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    (hprod : N₁ * N₂ = N) {p D : ℝ} (hp0 : 0 < p) (hD : 0 < D)
    (hdec : StdParabDecoupling m p 2 N₂ D)
    (f : ParabGridIdx m N → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (hsupp : IsParabGridSupported 2 f) :
    (∑ α : ParabGridIdx m N₁,
        eLpNorm ((∑ β : ParabGridIdx m N₂, f (idxCast hprod (parabRefineIdx α β)) :
          𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
          (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal D *
        (∑ idx : ParabGridIdx m N,
          eLpNorm (f idx : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hresc : ∀ α : ParabGridIdx m N₁,
      eLpNorm ((∑ β : ParabGridIdx m N₂, f (idxCast hprod (parabRefineIdx α β)) :
        𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
        (ENNReal.ofReal p) volume ^ (2 : ℝ) ≤
      ENNReal.ofReal (D ^ 2) *
        ∑ β : ParabGridIdx m N₂,
          eLpNorm (f (idxCast hprod (parabRefineIdx α β)) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ) := fun α ↦ by
    have hcoe : ((∑ β : ParabGridIdx m N₂, f (idxCast hprod (parabRefineIdx α β)) :
        𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) =
        ∑ β : ParabGridIdx m N₂,
          (f (idxCast hprod (parabRefineIdx α β)) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
      ext x; simp [Finset.sum_apply, sum_apply]
    rw [hcoe]
    have hr := parabRescale_decoupling hN₁ hN₂ hp0 hdec α
      (fun β ↦ f (idxCast hprod (parabRefineIdx α β))) fun β ↦ by
        have h1 := hsupp (idxCast hprod (parabRefineIdx α β))
        rwa [idxCast_cap] at h1
    have hsq := ENNReal.rpow_le_rpow hr zero_le_two
    rwa [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
      ENNReal.ofReal_rpow_of_nonneg hD.le zero_le_two,
      ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      Real.rpow_two] at hsq
  have hs := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) ↦ hresc α
  rw [← Finset.mul_sum] at hs
  have hrt := ENNReal.rpow_le_rpow hs (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg D) (by norm_num),
    ← Real.rpow_two, ← Real.rpow_mul hD.le,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at hrt
  refine hrt.trans_eq ?_
  congr 2
  let e := parabRefineEquiv m N₁ N₂ hN₂
  let e_c : ParabGridIdx m (N₁ * N₂) ≃ ParabGridIdx m N :=
    { toFun := idxCast hprod, invFun := idxCast hprod.symm
      left_inv := fun _ ↦ by funext i; apply Fin.ext; rfl
      right_inv := fun _ ↦ by funext i; apply Fin.ext; rfl }
  rw [← Fintype.sum_prod_type']
  exact (e.trans e_c).sum_comp
    (fun idx ↦ eLpNorm (f idx : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
      (ENNReal.ofReal p) volume ^ (2 : ℝ))

private lemma parabGrid_refine_fiber_eq {m M L R K N₂ N : ℕ}
    (hL : 1 ≤ L) (hR : 1 ≤ R)
    (hML : M * L = K) (hLR : L * R = N₂) (hKR : K * R = N) (hMN₂ : M * N₂ = N)
    (f : ParabGridIdx m N → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (α : ParabGridIdx m M) :
    (∑ β : ParabGridIdx m N₂, f (idxCast hMN₂ (parabRefineIdx α β))) =
      ∑ τ ∈ Finset.univ.filter (fun τ : ParabGridIdx m K ↦
          ((parabRefineEquiv m M L hL).symm (idxCast hML.symm τ)).1 = α),
        ∑ θ : ParabGridIdx m R, f (idxCast hKR (parabRefineIdx τ θ)) := by
  let e_sub := parabRefineEquiv m M L hL
  let e_mid := parabRefineEquiv m L R hR
  ext x
  simp only [sum_apply]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun β _ ↦
      ⟨idxCast hML (parabRefineIdx α (e_mid.symm (idxCast hLR.symm β)).1),
       (e_mid.symm (idxCast hLR.symm β)).2⟩)
    ?_ ?_ ?_ ?_
  · intro β _
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
    have hcc : idxCast hML.symm (idxCast hML (parabRefineIdx α
        (e_mid.symm (idxCast hLR.symm β)).1)) =
        e_sub (α, (e_mid.symm (idxCast hLR.symm β)).1) := by
      funext i; apply Fin.ext; rfl
    rw [hcc]
    exact congrArg Prod.fst (e_sub.symm_apply_apply (α, (e_mid.symm (idxCast hLR.symm β)).1))
  · intro β₁ _ β₂ _ heq
    have h1 := congrArg Sigma.fst heq
    have h2 := congrArg Sigma.snd heq
    dsimp only at h1 h2
    have h3 : e_sub (α, (e_mid.symm (idxCast hLR.symm β₁)).1) =
        e_sub (α, (e_mid.symm (idxCast hLR.symm β₂)).1) := idxCast_injective hML h1
    have h4 := congrArg Prod.snd (e_sub.injective h3)
    have h5 : e_mid.symm (idxCast hLR.symm β₁) = e_mid.symm (idxCast hLR.symm β₂) :=
      Prod.ext h4 h2
    exact idxCast_injective hLR.symm (e_mid.symm.injective h5)
  · intro ⟨τ, θ⟩ hmem
    rw [Finset.mem_sigma, Finset.mem_filter] at hmem
    let pair := e_sub.symm (idxCast hML.symm τ)
    have hpair1 : pair.1 = α := hmem.1.2
    let β : ParabGridIdx m N₂ := idxCast hLR (parabRefineIdx pair.2 θ)
    refine ⟨β, Finset.mem_univ _, ?_⟩
    have hsymm : e_mid.symm (idxCast hLR.symm β) = (pair.2, θ) := by
      have hβ : idxCast hLR.symm β = e_mid (pair.2, θ) := by funext i; apply Fin.ext; rfl
      rw [hβ, Equiv.symm_apply_apply]
    refine Sigma.ext ?_ (heq_of_eq (by rw [hsymm]))
    dsimp only; rw [hsymm, ← hpair1]
    have hre := e_sub.apply_symm_apply (idxCast hML.symm τ)
    change idxCast hML (e_sub pair) = τ
    rw [hre]; funext i; apply Fin.ext; rfl
  · intro β _
    refine congrFun (congrArg (fun idx ↦ (f idx : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ?_) x
    funext i; apply Fin.ext
    change (α i : ℕ) * N₂ + (β i : ℕ) =
      ((α i : ℕ) * L + (β i : ℕ) / R) * R + (β i : ℕ) % R
    have hdiv := Nat.div_add_mod (β i : ℕ) R
    have hmul : (α i : ℕ) * N₂ = (α i : ℕ) * (L * R) := by rw [hLR]
    linarith

private lemma parabGrid_slab_coarse_close {m M L K : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M) (hL : 1 ≤ L)
    (hML : M * L = K) (c₀ u : EuclideanSpace ℝ (Fin m)) (hu : ‖u‖ = 1) (τ : ParabGridIdx m K)
    (hτ : |⟪parabGridCenter m K τ - c₀, u⟫| ≤ (M : ℝ)⁻¹) :
    |⟪parabGridCenter m M (((parabRefineEquiv m M L hL).symm (idxCast hML.symm τ)).1) - c₀, u⟫| ≤
      (1 + (m : ℝ)) / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let coarse_τ := ((parabRefineEquiv m M L hL).symm (idxCast hML.symm τ)).1
  have hclose : ∀ i : Fin m,
      |parabGridCenter m M coarse_τ i - parabGridCenter m K τ i| ≤ (M : ℝ)⁻¹ := fun i ↦ by
    let pair := (parabRefineEquiv m M L hL).symm (idxCast hML.symm τ)
    have hre : parabRefineIdx pair.1 pair.2 = idxCast hML.symm τ :=
      (parabRefineEquiv m M L hL).apply_symm_apply _
    have hc_eq : parabGridCenter m K τ =
        parabGridCenter m (M * L) (parabRefineIdx pair.1 pair.2) := by
      rw [hre, idxCast_center]
    rw [hc_eq, parabGridCenter_refine hM hL pair.1 pair.2]
    simp only [coarse_τ, pair, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, sub_add_cancel_left, abs_neg, abs_mul, abs_inv,
      abs_of_pos hM_pos]
    calc (M : ℝ)⁻¹ * |parabGridCenter m L pair.2 i|
        ≤ (M : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left
          (abs_parabGridCenter_le_one hL pair.2 i) (by positivity)
      _ = (M : ℝ)⁻¹ := mul_one _
  have hnorm_diff : ‖parabGridCenter m M coarse_τ - parabGridCenter m K τ‖ ≤ (m : ℝ) / (M : ℝ) := by
    have hsq : ‖parabGridCenter m M coarse_τ - parabGridCenter m K τ‖ ^ 2 ≤
        ((m : ℝ) / (M : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin m, ‖(parabGridCenter m M coarse_τ - parabGridCenter m K τ) i‖ ^ 2
          ≤ ∑ _i : Fin m, ((M : ℝ)⁻¹) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply]
            exact pow_le_pow_left₀ (abs_nonneg _) (hclose i) 2
        _ = (m : ℝ) / (M : ℝ) ^ 2 := by simp [inv_pow, div_eq_mul_inv]
        _ ≤ (m : ℝ) ^ 2 / (M : ℝ) ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            nlinarith
        _ = ((m : ℝ) / (M : ℝ)) ^ 2 := (div_pow _ _ _).symm
    nlinarith [norm_nonneg (parabGridCenter m M coarse_τ - parabGridCenter m K τ),
      show (0 : ℝ) ≤ (m : ℝ) / (M : ℝ) by positivity]
  have hsub_eq : parabGridCenter m M coarse_τ - c₀ =
      (parabGridCenter m M coarse_τ - parabGridCenter m K τ) +
      (parabGridCenter m K τ - c₀) := by abel
  rw [show ((parabRefineEquiv m M L hL).symm (idxCast hML.symm τ)).1 = coarse_τ from rfl,
    hsub_eq, inner_add_left]
  have htri := abs_add_le
    ⟪parabGridCenter m M coarse_τ - parabGridCenter m K τ, u⟫
    ⟪parabGridCenter m K τ - c₀, u⟫
  have hcs : |⟪parabGridCenter m M coarse_τ - parabGridCenter m K τ, u⟫| ≤ (m : ℝ) / (M : ℝ) :=
    (abs_real_inner_le_norm (parabGridCenter m M coarse_τ - parabGridCenter m K τ) u).trans
      (by rw [hu, mul_one]; exact hnorm_diff)
  rw [inv_eq_one_div] at hτ
  linarith [show (1 + (m : ℝ)) / (M : ℝ) = 1 / (M : ℝ) + (m : ℝ) / (M : ℝ) by ring]

private lemma parabGrid_tail_cube_bound {m K : ℕ} (hK : 1 ≤ K) {p E₀ C_B1 : ℝ}
    (hp0 : 0 < p) (hCB1 : 0 < C_B1)
    (F : ParabGridIdx m K → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (n : Fin (m + 1) → ℤ)
    (hbern : ∀ (τ : ParabGridIdx m K), ∀ x ∈ latticeCube (K : ℝ) n,
      ‖F τ x‖ₑ ≤ ENNReal.ofReal C_B1 * capL2Avg E₀ (K : ℝ) n (F τ))
    (T : Finset (ParabGridIdx m K))
    (hT : ∀ τ ∈ T, capL2Avg E₀ (K : ℝ) n (F τ) <
      ENNReal.ofReal (((K : ℝ) ^ (2 * m))⁻¹) *
        Finset.univ.sup fun τ' : ParabGridIdx m K ↦ capL2Avg E₀ (K : ℝ) n (F τ')) :
    ∫⁻ x in latticeCube (K : ℝ) n,
      ‖(∑ τ ∈ T, (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p ≤
    ENNReal.ofReal ((C_B1 * ((K : ℝ) ^ (m : ℝ))⁻¹) ^ p) *
      (ENNReal.ofReal ((K : ℝ) ^ (m + 1)) *
        (Finset.univ.sup fun τ' : ParabGridIdx m K ↦ capL2Avg E₀ (K : ℝ) n (F τ')) ^ p) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let c_max := Finset.univ.sup fun τ' : ParabGridIdx m K ↦ capL2Avg E₀ (K : ℝ) n (F τ')
  have hpt : ∀ x ∈ latticeCube (K : ℝ) n,
      ‖(∑ τ ∈ T, (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ≤
        ENNReal.ofReal (C_B1 * ((K : ℝ) ^ (m : ℝ))⁻¹) * c_max := fun x hx ↦ by
    have h1 : ‖(∑ τ ∈ T, (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ≤
        ∑ τ ∈ T, ‖F τ x‖ₑ := by
      rw [Finset.sum_apply]; exact eNorm_sum_le T (fun τ ↦ F τ x)
    refine h1.trans ?_
    have h2 : ∑ τ ∈ T, ‖F τ x‖ₑ ≤
        ∑ _τ ∈ T, ENNReal.ofReal (C_B1 * ((K : ℝ) ^ (2 * m))⁻¹) * c_max :=
      Finset.sum_le_sum fun τ hτT ↦ by
        refine (hbern τ x hx).trans ?_
        rw [ENNReal.ofReal_mul hCB1.le, mul_assoc]
        exact mul_le_mul_right (hT τ hτT).le _
    refine h2.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    have hcard : T.card ≤ K ^ m :=
      (Finset.card_le_univ T).trans_eq
        (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])
    have hcard_e : (T.card : ℝ≥0∞) ≤ ENNReal.ofReal ((K : ℝ) ^ m) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hcard)
    refine (mul_le_mul_left hcard_e _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.rpow_natCast, show 2 * m = m + m by ring, pow_add, mul_inv]
    field_simp [hK_pos.ne']
  have hmeas : MeasurableSet (latticeCube (K : ℝ) n) := measurableSet_euclidIco _ _
  refine (setLIntegral_mono' hmeas fun x hx ↦
    ENNReal.rpow_le_rpow (hpt x hx) hp0.le).trans_eq ?_
  have hvol : volume (latticeCube (K : ℝ) n) = ENNReal.ofReal ((K : ℝ) ^ (m + 1)) :=
    volume_latticeCube hK_pos.le n
  rw [setLIntegral_const, hvol,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
    mul_assoc, mul_comm (c_max ^ p)]

private lemma stdParabDecoupling_dyadic_step_of_ih {m : ℕ} (hm : 1 ≤ m) {p : ℝ}
    (hp2 : 2 ≤ p) (hp_hi : p ≤ 2 * ((m : ℝ) + 2) / (m : ℝ))
    (ih : ∀ d : ℕ, 1 ≤ d → d < m →
      ∀ (p' A' ε' : ℝ), 2 ≤ p' → p' ≤ 2 * ((d : ℝ) + 2) / (d : ℝ) → 1 ≤ A' → 0 < ε' →
        ∃ C_d : ℝ, 0 < C_d ∧ ∀ M : ℕ, 1 ≤ M → StdParabDecoupling d p' A' M (C_d * (M : ℝ) ^ ε')) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      StdParabDecoupling m p 2 (2 ^ k) (C * ((2 ^ k : ℕ) : ℝ) ^ ε) := by
  classical
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  let S_exp : Set ℝ :=
    {α : ℝ | 0 ≤ α ∧ ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      StdParabDecoupling m p 2 (2 ^ k) (C * ((2 ^ k : ℕ) : ℝ) ^ α)}
  have hS_ne : S_exp.Nonempty := by
    refine ⟨(m : ℝ) / 2, by positivity, 1, zero_lt_one, fun k ↦ ?_⟩
    simpa [one_mul] using stdParabDecoupling_trivial (m := m) (N := 2 ^ k) hp1 2
  have hS_bdd : BddBelow S_exp := ⟨0, fun _ hx ↦ hx.1⟩
  let α_inf : ℝ := sInf S_exp
  have hα_nn : 0 ≤ α_inf := le_csInf hS_ne fun _ hx ↦ hx.1
  have hα_zero : α_inf = 0 := by
    by_contra hne
    have hα_pos : 0 < α_inf := lt_of_le_of_ne hα_nn (Ne.symm hne)
    let α₀ : ℝ := α_inf / 2
    have hα₀_pos : 0 < α₀ := by dsimp only [α₀]; linarith
    let s : ℕ := ⌈((m : ℝ) + 2) / α₀⌉₊
    let δ₀ : ℝ := (2 : ℝ)⁻¹ ^ (s + 1)
    let E₀ : ℝ := 4 + 4 * ((m : ℝ) + 2) * (s : ℝ)
    have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
    have hE₀_ge2 : 2 ≤ E₀ := by
      dsimp only [E₀]; linarith [show (0 : ℝ) ≤ 4 * ((m : ℝ) + 2) * (s : ℝ) by positivity]
    have hδ₀_lt : δ₀ < α₀ := by
      have hpow_gt : ((s + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (s + 1) := by
        exact_mod_cast Nat.lt_two_pow_self (n := s + 1)
      have hinv_lt : (2 : ℝ)⁻¹ ^ (s + 1) < (((s + 1 : ℕ) : ℝ))⁻¹ := by
        rw [inv_pow]; exact inv_strictAnti₀ (by positivity) hpow_gt
      have hs1_gt : α₀⁻¹ < ((s + 1 : ℕ) : ℝ) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have h1 : α₀⁻¹ ≤ ((m : ℝ) + 2) / α₀ := by
          rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right (by linarith) hα₀_pos.le
        have hs_ge : ((m : ℝ) + 2) / α₀ ≤ (s : ℝ) := Nat.le_ceil _
        push_cast; linarith
      exact hinv_lt.trans (by rw [← inv_inv α₀]; exact inv_strictAnti₀ (inv_pos.mpr hα₀_pos) hs1_gt)
    let η : ℝ := min (α_inf / 4) (δ₀ / 4)
    have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
    let γ : ℝ := α_inf - η
    have hγ_pos : α_inf / 2 < γ := by
      dsimp only [γ, η]; linarith [min_le_left (α_inf / 4) (δ₀ / 4)]
    have hγ_nn : 0 ≤ γ := by linarith
    obtain ⟨α, hα_mem, hα_lt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : α_inf < α_inf + η)
    have hα_ge : α_inf ≤ α := csInf_le hS_bdd hα_mem
    have hα₀_le_α : α₀ ≤ α := by dsimp only [α₀]; linarith
    have hα_sub_le_γ : α - δ₀ ≤ γ := by
      dsimp only [γ, η]; linarith [min_le_right (α_inf / 4) (δ₀ / 4)]
    obtain ⟨_, C₀, hC₀_pos, hC₀⟩ := hα_mem
    obtain ⟨C_ψ, ψ, hCψ_pos, hψ_ge, hψ_supp, hψ_dec⟩ := exists_localCubeBump m
    obtain ⟨C_B1, C_glob, hCB1_pos, hCglob_pos, htail_main⟩ :=
      tail_bernstein_and_global (m := m) (p := p) (E₀ := E₀) hp2 hE₀_ge2
    let ε₁ : ℝ := α_inf / 4
    have hε₁_pos : 0 < ε₁ := by dsimp only [ε₁]; linarith
    let A_bump : ℝ := 4 * (m : ℝ) + 3
    let C_sl : ℝ := 1 + (m : ℝ)
    obtain ⟨C_slab, hCslab_pos, hslab_unif⟩ := slab_decoupling_uniform hm (A := A_bump)
      (C_sl := C_sl) hp2 hp_hi
      (by dsimp only [A_bump]; linarith [Nat.cast_nonneg (α := ℝ) m])
      (by dsimp only [C_sl]; positivity) hε₁_pos ih
    let C_tail_const : ℝ := 2 * C_B1 * C_glob
    let C_nar_const : ℝ := 2 * (C_slab * C_ψ * (4 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / p))
    obtain ⟨k₁, hk₁_ge1, hk₁_tail⟩ := exists_pow_two_rpow_le (A := C_tail_const) (by positivity)
      (by exact_mod_cast hm : (0 : ℝ) < (m : ℝ)) (by norm_num : (0 : ℝ) < 1 / 4)
    obtain ⟨k₂, hk₂_ge1, hk₂_nar⟩ := exists_pow_two_rpow_le (A := C_nar_const) (by positivity)
      (by linarith : (0 : ℝ) < α_inf / 4) (by norm_num : (0 : ℝ) < 1 / 4)
    let k₃ : ℕ := Nat.clog 2 (2 * (m + 1).factorial * (m + 1) * 2 ^ m + 1)
    let k₀ : ℕ := max (max k₁ k₂) (max 1 k₃)
    have hk₀_ge1 : 1 ≤ k₀ := le_trans (le_max_left 1 k₃) (le_max_right _ _)
    have hk₀_k₁ : k₁ ≤ k₀ := le_trans (le_max_left k₁ k₂) (le_max_left _ _)
    have hk₀_k₂ : k₂ ≤ k₀ := le_trans (le_max_right k₁ k₂) (le_max_left _ _)
    have hk₀_k₃ : k₃ ≤ k₀ := le_trans (le_max_right 1 k₃) (le_max_right _ _)
    let M : ℕ := 2 ^ k₀
    let j₀ : ℕ := (m + 1) * k₀
    let K : ℕ := 2 ^ j₀
    have hM_ge1 : 1 ≤ M := Nat.one_le_two_pow
    have hK_ge1 : 1 ≤ K := Nat.one_le_two_pow
    have hM_pos : (0 : ℝ) < (M : ℝ) := by dsimp only [M]; positivity
    have hK_pos : (0 : ℝ) < (K : ℝ) := by dsimp only [K]; positivity
    have hMK_sq : M ^ 2 ≤ K := by
      dsimp only [M, K, j₀]
      rw [← pow_mul]
      exact Nat.pow_le_pow_right zero_lt_two (by nlinarith)
    have hKM_greedy : 2 * (((m + 1).factorial : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m *
        ((M : ℝ) ^ m) ≤ (K : ℝ) := by
      have h1 : 2 * (m + 1).factorial * (m + 1) * 2 ^ m ≤ M := by
        have hc := Nat.le_pow_clog one_lt_two (2 * (m + 1).factorial * (m + 1) * 2 ^ m + 1)
        exact (Nat.le_succ _).trans (hc.trans (Nat.pow_le_pow_right zero_lt_two hk₀_k₃))
      have h1r : 2 * (((m + 1).factorial : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m ≤ (M : ℝ) := by
        exact_mod_cast h1
      have hK_eq : (K : ℝ) = (M : ℝ) * (M : ℝ) ^ m := by
        have hnat : K = M * M ^ m := by
          dsimp only [K, M, j₀]
          rw [← pow_mul, ← pow_add, show k₀ + k₀ * m = (m + 1) * k₀ by ring]
        exact_mod_cast hnat
      rw [hK_eq]
      exact mul_le_mul_of_nonneg_right h1r (by positivity)
    have htail_small : C_tail_const * ((K : ℝ) ^ (m : ℝ))⁻¹ ≤ 1 / 4 := by
      have hk1_le : ((2 ^ k₁ : ℕ) : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right zero_lt_two
          (hk₀_k₁.trans (by dsimp only [j₀]; nlinarith))
      have hmono : ((K : ℝ) ^ (m : ℝ))⁻¹ ≤ ((2 ^ k₁ : ℕ) : ℝ) ^ (-(m : ℝ)) := by
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        exact inv_anti₀ (by positivity)
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hk1_le (Nat.cast_nonneg _))
      exact (mul_le_mul_of_nonneg_left hmono (by positivity)).trans hk₁_tail
    have hnar_small : C_nar_const * (M : ℝ) ^ (ε₁ - γ) ≤ 1 / 4 := by
      have hexp : ε₁ - γ ≤ -(α_inf / 4) := by dsimp only [ε₁]; linarith
      have h1 : (M : ℝ) ^ (ε₁ - γ) ≤ (M : ℝ) ^ (-(α_inf / 4)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM_ge1) hexp
      have h2 : (M : ℝ) ^ (-(α_inf / 4)) ≤ ((2 ^ k₂ : ℕ) : ℝ) ^ (-(α_inf / 4)) := by
        rw [Real.rpow_neg hM_pos.le, Real.rpow_neg (Nat.cast_nonneg _)]
        exact inv_anti₀ (by positivity)
          (Real.rpow_le_rpow (Nat.cast_nonneg _)
            (by exact_mod_cast Nat.pow_le_pow_right zero_lt_two hk₀_k₂) (by positivity))
      exact (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)).trans hk₂_nar
    obtain ⟨C_broad, hCbroad_pos, hbroad_main⟩ :=
      broad_cube_sum_bound hm hp2 hp_hi hα₀_pos hα₀_le_α hC₀_pos hCB1_pos hC₀ k₀
    let C_new : ℝ := max (((2 ^ j₀ : ℕ) : ℝ) ^ ((m : ℝ) / 2)) (4 * C_broad)
    have hCnew_pos : 0 < C_new :=
      lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hγ_dec : ∀ k : ℕ, StdParabDecoupling m p 2 (2 ^ k) (C_new * ((2 ^ k : ℕ) : ℝ) ^ γ) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ihk =>
        by_cases hkj : k < j₀
        · intro f hsupp
          refine (stdParabDecoupling_trivial hp1 2 f hsupp).trans (mul_le_mul_left ?_ _)
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : ((2 ^ k : ℕ) : ℝ) ^ ((m : ℝ) / 2) ≤ ((2 ^ j₀ : ℕ) : ℝ) ^ ((m : ℝ) / 2) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _)
              (by exact_mod_cast Nat.pow_le_pow_right zero_lt_two hkj.le) (by positivity)
          have h2 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ γ :=
            Real.one_le_rpow (by exact_mod_cast Nat.one_le_two_pow) hγ_nn
          calc ((2 ^ k : ℕ) : ℝ) ^ ((m : ℝ) / 2)
              ≤ ((2 ^ j₀ : ℕ) : ℝ) ^ ((m : ℝ) / 2) * 1 := by linarith
            _ ≤ C_new * ((2 ^ k : ℕ) : ℝ) ^ γ :=
                mul_le_mul (le_max_left _ _) h2 zero_le_one hCnew_pos.le
        · push Not at hkj
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkj
          intro f hsupp
          let L_sub : ℕ := 2 ^ (m * k₀)
          have hML : M * L_sub = K := by
            dsimp only [M, L_sub, K, j₀]; rw [← pow_add]; congr 1; ring
          have hLsub_r : M * 2 ^ (m * k₀ + r) = 2 ^ (j₀ + r) := by
            dsimp only [M, j₀]; rw [← pow_add]; congr 1; ring
          let F : ParabGridIdx m K → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
            fun τ ↦ ∑ θ : ParabGridIdx m (2 ^ r),
              f (idxCast (pow_add 2 j₀ r).symm (parabRefineIdx τ θ))
          let G : ParabGridIdx m M → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
            fun α ↦ ∑ β : ParabGridIdx m (2 ^ (m * k₀ + r)),
              f (idxCast hLsub_r (parabRefineIdx α β))
          have hF_supp : IsParabGridSupported 2 F := fun τ ξ hξ ↦ by
            rw [Function.mem_support, show (𝓕 (F τ) : 𝓢(_, ℂ)) ξ =
              ∑ θ : ParabGridIdx m (2 ^ r),
                (𝓕 (f (idxCast (pow_add 2 j₀ r).symm (parabRefineIdx τ θ))) : 𝓢(_, ℂ)) ξ by
              dsimp only [F]; rw [FourierTransform.fourier_sum, sum_apply]] at hξ
            obtain ⟨θ, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hξ
            have h1 := hsupp _ hne
            rw [idxCast_cap] at h1
            exact parabGridCap_refine_subset hK_ge1 Nat.one_le_two_pow one_le_two τ θ h1
          have hG_supp : IsParabGridSupported 2 G := fun α ξ hξ ↦ by
            rw [Function.mem_support, show (𝓕 (G α) : 𝓢(_, ℂ)) ξ =
              ∑ β : ParabGridIdx m (2 ^ (m * k₀ + r)),
                (𝓕 (f (idxCast hLsub_r (parabRefineIdx α β))) : 𝓢(_, ℂ)) ξ by
              dsimp only [G]; rw [FourierTransform.fourier_sum, sum_apply]] at hξ
            obtain ⟨β, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hξ
            have h1 := hsupp _ hne
            rw [idxCast_cap] at h1
            exact parabGridCap_refine_subset hM_ge1 Nat.one_le_two_pow one_le_two α β h1
          obtain ⟨hbern, hglob_max⟩ := htail_main hK_ge1 F hF_supp
          let coarse : ParabGridIdx m K → ParabGridIdx m M := fun τ ↦
            ((parabRefineEquiv m M L_sub Nat.one_le_two_pow).symm (idxCast hML.symm τ)).1
          have hLsub_eq : L_sub * 2 ^ r = 2 ^ (m * k₀ + r) := by
            dsimp only [L_sub]; rw [← pow_add]
          have hG_eq_F : ∀ α : ParabGridIdx m M,
              G α = ∑ τ ∈ Finset.univ.filter (fun τ : ParabGridIdx m K ↦ coarse τ = α), F τ :=
            fun α ↦ parabGrid_refine_fiber_eq Nat.one_le_two_pow Nat.one_le_two_pow hML hLsub_eq
              (pow_add 2 j₀ r).symm hLsub_r f α
          have hsum_F : (∑ idx : ParabGridIdx m (2 ^ (j₀ + r)),
                (f idx : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) =
              ∑ τ : ParabGridIdx m K, (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
            ext x; simp only [Finset.sum_apply, F, sum_apply]
            let e := parabRefineEquiv m K (2 ^ r) Nat.one_le_two_pow
            let e_cast : ParabGridIdx m (K * 2 ^ r) ≃ ParabGridIdx m (2 ^ (j₀ + r)) :=
              { toFun := idxCast (pow_add 2 j₀ r).symm
                invFun := idxCast (pow_add 2 j₀ r)
                left_inv := fun a ↦ by funext i; apply Fin.ext; rfl
                right_inv := fun a ↦ by funext i; apply Fin.ext; rfl }
            rw [← (e.trans e_cast).sum_comp, Fintype.sum_prod_type]
            rfl
          let c_max : (Fin (m + 1) → ℤ) → ℝ≥0∞ := fun n ↦
            Finset.univ.sup fun τ' : ParabGridIdx m K ↦ capL2Avg E₀ (K : ℝ) n (F τ')
          let S : (Fin (m + 1) → ℤ) → Finset (ParabGridIdx m K) := fun n ↦
            Finset.univ.filter fun τ ↦
              ENNReal.ofReal (((K : ℝ) ^ (2 * m))⁻¹) * c_max n ≤ capL2Avg E₀ (K : ℝ) n (F τ)
          have hS_ne : ∀ n, (S n).Nonempty := fun n ↦ by
            have hne : (Finset.univ : Finset (ParabGridIdx m K)).Nonempty :=
              ⟨fun _ ↦ ⟨0, hK_ge1⟩, Finset.mem_univ _⟩
            obtain ⟨τ₀, _, hτ₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne
              (fun τ : ParabGridIdx m K ↦ capL2Avg E₀ (K : ℝ) n (F τ))
            refine ⟨τ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            have hle1 : ENNReal.ofReal (((K : ℝ) ^ (2 * m))⁻¹) ≤ 1 := by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀
                (one_le_pow₀ (by exact_mod_cast hK_ge1)))
            calc ENNReal.ofReal (((K : ℝ) ^ (2 * m))⁻¹) * c_max n
                ≤ 1 * c_max n := mul_le_mul_left hle1 _
              _ = capL2Avg E₀ (K : ℝ) n (F τ₀) := by rw [one_mul]; exact hτ₀
          let isBroad : (Fin (m + 1) → ℤ) → Prop := fun n ↦
            ∃ τ : Fin (m + 1) → ParabGridIdx m K, (∀ j, τ j ∈ S n) ∧
              ∀ c : Fin (m + 1) → EuclideanSpace ℝ (Fin m),
                (∀ j i, |c j i - parabGridCenter m K (τ j) i| ≤ (K : ℝ)⁻¹) →
                (1 / 2 : ℝ) * ((M : ℝ)⁻¹) ^ m ≤ |(paraboloidNormalMatrix c).det|
          let U_nar : (Fin (m + 1) → ℤ) → Finset (ParabGridIdx m M) := fun n ↦
            if isBroad n then ∅ else (S n).image coarse
          have hU_slab_dec : ∀ n : Fin (m + 1) → ℤ,
              ∀ h : ParabGridIdx m M → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
                (∀ α ∈ U_nar n, Function.support ((𝓕 (h α) : 𝓢(_, ℂ)) :
                  EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆ parabGridCap m M A_bump α) →
                eLpNorm (∑ α ∈ U_nar n, (h α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ))
                    (ENNReal.ofReal p) volume ≤
                  ENNReal.ofReal (C_slab * (M : ℝ) ^ ε₁) *
                    (∑ α ∈ U_nar n, eLpNorm (h α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                      (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := fun n h hh ↦ by
            by_cases hbr : isBroad n
            · simp [U_nar, hbr]
            · simp only [U_nar, hbr, ↓reduceIte] at hh ⊢
              rcases greedy_parabGrid_broad_or_slab hK_ge1 hM_ge1 hKM_greedy (S n) (hS_ne n) with
                h1 | ⟨c₀, u, _, hu_norm, hu_le⟩
              · exact (hbr h1).elim
              · refine hslab_unif M hM_ge1 c₀ u hu_norm ((S n).image coarse) ?_ h hh
                intro α hα
                rcases Finset.mem_image.mp hα with ⟨τ, hτS, rfl⟩
                exact parabGrid_slab_coarse_close hm hM_ge1 Nat.one_le_two_pow hML c₀ u hu_norm τ
                  (hu_le τ hτS)
          have htail_cube : ∀ (n : Fin (m + 1) → ℤ) (T : Finset (ParabGridIdx m K)),
              (∀ τ ∈ T, τ ∉ S n) →
              ∫⁻ x in latticeCube (K : ℝ) n,
                ‖(∑ τ ∈ T, (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p ≤
              ENNReal.ofReal ((C_B1 * ((K : ℝ) ^ (m : ℝ))⁻¹) ^ p) *
                (ENNReal.ofReal ((K : ℝ) ^ (m + 1)) * c_max n ^ p) := fun n T hT ↦
            parabGrid_tail_cube_bound hK_ge1 hp0 hCB1_pos F n (hbern n) T fun τ hτT ↦ by
              have hnotS := hT τ hτT
              simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hnotS
          have hcube_split : ∀ n : Fin (m + 1) → ℤ,
              ∫⁻ x in latticeCube (K : ℝ) n,
                ‖(∑ τ : ParabGridIdx m K, (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p ≤
              ENNReal.ofReal ((2 : ℝ) ^ p) *
                ((⨆ (_ : isBroad n),
                    ∫⁻ x in latticeCube (K : ℝ) n,
                      ‖(∑ τ ∈ S n, (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p) +
                 (∫⁻ x in latticeCube (K : ℝ) n,
                    ‖(∑ α ∈ U_nar n, (G α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p) +
                 ENNReal.ofReal ((C_B1 * ((K : ℝ) ^ (m : ℝ))⁻¹) ^ p) *
                    (ENNReal.ofReal ((K : ℝ) ^ (m + 1)) * c_max n ^ p)) := fun n ↦
            parabGrid_cube_split_bound hp0 coarse F G hG_eq_F n (S n) (isBroad n) (U_nar n)
              (fun hbr ↦ by simp only [U_nar, hbr, ↓reduceIte]) _ (htail_cube n)
          have hnorm_sum_cont : Continuous (∑ τ : ParabGridIdx m K,
              (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) := by
            convert continuous_finsetSum Finset.univ fun τ _ ↦ (F τ).continuous using 1
            ext x; simp
          have htot : eLpNorm (∑ idx : ParabGridIdx m (2 ^ (j₀ + r)),
                (f idx : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) (ENNReal.ofReal p) volume ≤
              ENNReal.ofReal 2 *
                ((∑' n : Fin (m + 1) → ℤ,
                    ⨆ (_ : isBroad n),
                      ∫⁻ x in latticeCube (K : ℝ) n,
                        ‖(∑ τ ∈ S n, (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p) ^
                    (1 / p) +
                 (∑' n : Fin (m + 1) → ℤ,
                    ∫⁻ x in latticeCube (K : ℝ) n,
                      ‖(∑ α ∈ U_nar n, (G α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p) ^
                    (1 / p) +
                 ENNReal.ofReal (C_B1 * ((K : ℝ) ^ (m : ℝ))⁻¹) *
                    (ENNReal.ofReal ((K : ℝ) ^ (m + 1)) *
                      ∑' n : Fin (m + 1) → ℤ, c_max n ^ p) ^ (1 / p)) := by
            rw [hsum_F, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
              ENNReal.ofReal_ne_top hnorm_sum_cont.aestronglyMeasurable,
              ENNReal.toReal_ofReal hp0.le, lintegral_eq_tsum_latticeCube hK_pos]
            have hsum_all := tsum_le_tsum hcube_split
            rw [ENNReal.tsum_mul_left, tsum_add, tsum_add,
              ENNReal.tsum_mul_left, ENNReal.tsum_mul_left] at hsum_all
            have hrt := ENNReal.rpow_le_rpow hsum_all (one_div_nonneg.mpr hp0.le)
            rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hp0.le),
              ← Real.rpow_mul zero_le_two, mul_one_div_cancel hp0.ne', Real.rpow_one] at hrt
            refine hrt.trans (mul_le_mul_right ?_ _)
            refine (rpow_three_sum_le (one_div_pos.mpr hp0)
              ((div_le_one hp0).mpr hp1)).trans_eq ?_
            congr 1
            rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hp0.le),
              ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
          let norm_f : ℝ≥0∞ := (∑ idx : ParabGridIdx m (2 ^ (j₀ + r)),
            eLpNorm (f idx : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
          -- Term 1: Broad bound
          have hB_bound : (∑' n : Fin (m + 1) → ℤ,
              ⨆ (_ : isBroad n),
                ∫⁻ x in latticeCube (K : ℝ) n,
                  ‖(∑ τ ∈ S n, (F τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p) ^ (1 / p) ≤
            ENNReal.ofReal (C_broad * ((2 ^ (j₀ + r) : ℕ) : ℝ) ^ γ) * norm_f := by
            refine (hbroad_main r f hsupp hbern).trans (mul_le_mul_left ?_ _)
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hCbroad_pos.le)
            calc ((2 ^ r : ℕ) : ℝ) ^ (α - δ₀)
                ≤ ((2 ^ r : ℕ) : ℝ) ^ γ :=
                  Real.rpow_le_rpow_of_exponent_le
                    (by exact_mod_cast Nat.one_le_two_pow) hα_sub_le_γ
              _ ≤ ((2 ^ (j₀ + r) : ℕ) : ℝ) ^ γ :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _)
                    (by exact_mod_cast Nat.pow_le_pow_right zero_lt_two (Nat.le_add_left r j₀))
                    hγ_nn
          -- Term 2: Narrow bound + parabolic rescaling + strong IH at `m * k₀ + r < j₀ + r`
          have hN_bound : (∑' n : Fin (m + 1) → ℤ,
              ∫⁻ x in latticeCube (K : ℝ) n,
                ‖(∑ α ∈ U_nar n, (G α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p) ^ (1 / p) ≤
            ENNReal.ofReal (C_slab * (M : ℝ) ^ ε₁ * C_ψ * (4 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / p) *
              (C_new * ((2 ^ (m * k₀ + r) : ℕ) : ℝ) ^ γ)) * norm_f := by
            have hn1 := narrow_cube_sum_bound hM_ge1 hMK_sq hp2 (by positivity) hCψ_pos ψ
              hψ_ge hψ_supp hψ_dec U_nar hU_slab_dec G hG_supp
            have hih_m : StdParabDecoupling m p 2 (2 ^ (m * k₀ + r))
                (C_new * ((2 ^ (m * k₀ + r) : ℕ) : ℝ) ^ γ) :=
              ihk (m * k₀ + r) (by dsimp only [j₀]; nlinarith)
            have hG_sum_le := parabGrid_refine_l2_sum hM_ge1 Nat.one_le_two_pow hLsub_r hp0
              (by positivity) hih_m f hsupp
            refine hn1.trans ((mul_le_mul_right hG_sum_le _).trans_eq ?_)
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          -- Term 3: Tail bound + parabolic rescaling + strong IH at `r < j₀ + r`
          have hT_bound : ENNReal.ofReal (C_B1 * ((K : ℝ) ^ (m : ℝ))⁻¹) *
              (ENNReal.ofReal ((K : ℝ) ^ (m + 1)) *
                ∑' n : Fin (m + 1) → ℤ, c_max n ^ p) ^ (1 / p) ≤
            ENNReal.ofReal (C_B1 * ((K : ℝ) ^ (m : ℝ))⁻¹ * C_glob *
              (C_new * ((2 ^ r : ℕ) : ℝ) ^ γ)) * norm_f := by
            have hih_r : StdParabDecoupling m p 2 (2 ^ r) (C_new * ((2 ^ r : ℕ) : ℝ) ^ γ) :=
              ihk r (by dsimp only [j₀]; nlinarith)
            have hF_sum_le := parabGrid_refine_l2_sum hK_ge1 Nat.one_le_two_pow
              (pow_add 2 j₀ r).symm hp0 (by positivity) hih_r f hsupp
            refine (mul_le_mul_right (hglob_max.trans (mul_le_mul_right hF_sum_le _)) _).trans_eq ?_
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
          -- Combine all 3 terms
          refine htot.trans ?_
          refine (mul_le_mul_right
            (add_le_add (add_le_add hB_bound hN_bound) hT_bound) _).trans ?_
          rw [← add_mul, ← add_mul, ← mul_assoc,
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul zero_le_two]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have h1_broad : 2 * (C_broad * ((2 ^ (j₀ + r) : ℕ) : ℝ) ^ γ) ≤
              (1 / 2 : ℝ) * (C_new * ((2 ^ (j₀ + r) : ℕ) : ℝ) ^ γ) := by
            have hle : 4 * C_broad ≤ C_new := le_max_right _ _
            nlinarith [show (0 : ℝ) ≤ ((2 ^ (j₀ + r) : ℕ) : ℝ) ^ γ by positivity]
          have h2_nar : 2 * (C_slab * (M : ℝ) ^ ε₁ * C_ψ * (4 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / p) *
              (C_new * ((2 ^ (m * k₀ + r) : ℕ) : ℝ) ^ γ)) ≤
              (1 / 4 : ℝ) * (C_new * ((2 ^ (j₀ + r) : ℕ) : ℝ) ^ γ) := by
            have hpow : ((2 ^ (j₀ + r) : ℕ) : ℝ) ^ γ =
                (M : ℝ) ^ γ * ((2 ^ (m * k₀ + r) : ℕ) : ℝ) ^ γ := by
              rw [← Real.mul_rpow hM_pos.le (Nat.cast_nonneg _)]
              congr 1; exact_mod_cast hLsub_r.symm
            have hrew : 2 * (C_slab * (M : ℝ) ^ ε₁ * C_ψ * (4 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / p) *
                (C_new * ((2 ^ (m * k₀ + r) : ℕ) : ℝ) ^ γ)) =
                (C_nar_const * (M : ℝ) ^ (ε₁ - γ)) *
                  (C_new * ((2 ^ (j₀ + r) : ℕ) : ℝ) ^ γ) := by
              rw [hpow, Real.rpow_sub hM_pos]
              dsimp only [C_nar_const]
              field_simp [(Real.rpow_pos_of_pos hM_pos γ).ne']
            rw [hrew]
            exact mul_le_mul_of_nonneg_right hnar_small (by positivity)
          have h3_tail : 2 * (C_B1 * ((K : ℝ) ^ (m : ℝ))⁻¹ * C_glob *
              (C_new * ((2 ^ r : ℕ) : ℝ) ^ γ)) ≤
              (1 / 4 : ℝ) * (C_new * ((2 ^ (j₀ + r) : ℕ) : ℝ) ^ γ) := by
            have hpow : ((2 ^ r : ℕ) : ℝ) ^ γ ≤ ((2 ^ (j₀ + r) : ℕ) : ℝ) ^ γ :=
              Real.rpow_le_rpow (Nat.cast_nonneg _)
                (by exact_mod_cast Nat.pow_le_pow_right zero_lt_two (Nat.le_add_left r j₀)) hγ_nn
            have hrew : 2 * (C_B1 * ((K : ℝ) ^ (m : ℝ))⁻¹ * C_glob *
                (C_new * ((2 ^ r : ℕ) : ℝ) ^ γ)) =
                (C_tail_const * ((K : ℝ) ^ (m : ℝ))⁻¹) *
                  (C_new * ((2 ^ r : ℕ) : ℝ) ^ γ) := by
              dsimp only [C_tail_const]; ring
            rw [hrew]
            exact mul_le_mul htail_small (mul_le_mul_of_nonneg_left hpow hCnew_pos.le)
              (by positivity) (by norm_num)
          linarith
    have hγ_mem : γ ∈ S_exp := ⟨hγ_nn, C_new, hCnew_pos, hγ_dec⟩
    have hle : α_inf ≤ γ := csInf_le hS_bdd hγ_mem
    dsimp only [γ] at hle; linarith
  intro ε hε
  obtain ⟨α, ⟨_, C, hC_pos, hC⟩, hα_lt⟩ :=
    exists_lt_of_csInf_lt hS_ne (by rw [show sInf S_exp = α_inf from rfl, hα_zero]; exact hε)
  refine ⟨C, hC_pos, fun k f hsupp ↦ (hC k f hsupp).trans (mul_le_mul_left ?_ _)⟩
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_two_pow) hα_lt.le) hC_pos.le)

/-- **Bourgain–Demeter $\ell^2(L^p)$ Decoupling for the Standard Elliptic Paraboloid**
(all dimensions $m \ge 1$, all $\varepsilon > 0$, all $2 \le p \le 2(m + 2)/m$, all scales
$N \ge 1$, all apertures $A \ge 1$). -/
theorem stdParabDecoupling_bound {m : ℕ} (hm : 1 ≤ m) {ε p A : ℝ}
    (hε : 0 < ε) (hp2 : 2 ≤ p) (hp_hi : p ≤ 2 * ((m : ℝ) + 2) / (m : ℝ)) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → StdParabDecoupling m p A N (C * (N : ℝ) ^ ε) := by
  have hall : ∀ n : ℕ, 1 ≤ n →
      ∀ (p' A' ε' : ℝ), 2 ≤ p' → p' ≤ 2 * ((n : ℝ) + 2) / (n : ℝ) → 1 ≤ A' → 0 < ε' →
        ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → StdParabDecoupling n p' A' N (C * (N : ℝ) ^ ε') := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro hn p' A' ε' hp2' hp_hi' hA' hε'
      exact stdParabDecoupling_dyadic_to_general hn hε' hp2' hA'
        (stdParabDecoupling_dyadic_step_of_ih hn hp2' hp_hi'
          (fun d hd hdm ↦ ihn d hdm hd) ε' hε')
  exact hall m hm p A ε hp2 hp_hi hA hε

end MainParaboloidDecoupling

end MeasureTheory
