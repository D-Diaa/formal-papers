module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoVelAsym

/-!
# Phase-Space Sobolev Embeddings, Bilinear Lifting, and Closed $H^N$ Trilinear Bounds

1. Generalized $L^\infty_x L^2_v$ and $L^\infty_x L^2_\nu$ Sobolev embeddings for derivatives
   satisfying $d / 2 + 1 + |\alpha| + |\beta| \le M$, plus Leibniz multi-index arithmetic
   (`sobolev_add_min_le_N`, `sobolev_add_min_le_pred`).
2. Lifting of pointwise-in-$x$ asymmetric velocity bilinear bounds to $L^1_{x,v}$ integrability
   and phase-space Cauchy–Schwarz bounds via a measurable sign-test multiplier.
3. Closed $H^N$ ($N \ge d + 2$) phase-space trilinear estimates for `guoGammaWith` and `guoGamma`.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Section 1: Generalized Sobolev Embeddings and Leibniz Multi-Index Arithmetic -/

section GeneralizedSobolev

lemma integrable_sq_phasePartialDeriv_of_enorm {d k : ℕ}
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_sm : IsPhaseSmooth d k h) (hh_fin : phaseSobolevENorm k h < ⊤)
    {α β : Fin d → ℕ} (hord : ∑ i, α i + ∑ i, β i ≤ k) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (phasePartialDeriv α β h q.1 q.2) ^ 2) (volume.prod volume) := by
  have hfin' : (∑ p ∈ phaseMultiIndices d k,
      eLpNorm (Function.uncurry (phasePartialDeriv p.1 p.2 h)) 2 (volume.prod volume)) < ⊤ := by
    simpa only [phaseSobolevENorm_def] using hh_fin
  have hlt : eLpNorm (Function.uncurry (phasePartialDeriv α β h)) 2 (volume.prod volume) < ⊤ :=
    (ENNReal.sum_lt_top.mp hfin') (α, β) (mem_phaseMultiIndices.mpr hord)
  have hsm_ab : IsPhaseSmooth d 0 (phasePartialDeriv α β h) :=
    IsPhaseSmooth.phasePartialDeriv_smooth α β
      (hh_sm.of_le (by exact_mod_cast (by omega : 0 + ∑ i, α i + ∑ i, β i ≤ k)))
  have hmem : MemLp (Function.uncurry (phasePartialDeriv α β h)) 2 (volume.prod volume) := hlt
  exact (memLp_two_iff_integrable_sq hsm_ab.continuous.aestronglyMeasurable).mp hmem

lemma integral_vel_sq_phasePartialDeriv_le_of_add {d M : ℕ} (hd : 2 ≤ d)
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_sm : IsPhaseSmooth d M h)
    (hh_l2 : ∀ p ∈ phaseMultiIndices d M,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2) (volume.prod volume))
    {α β : Fin d → ℕ} (hord : d / 2 + 1 + ∑ i, α i + ∑ i, β i ≤ M)
    (x : UnitAddTorus (Fin d)) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (phasePartialDeriv α β h x v) ^ 2) volume ∧
    (∫ v : EuclideanSpace ℝ (Fin d), (phasePartialDeriv α β h x v) ^ 2) ≤
      torusSobolevConst d * phaseNormSq d M h := by
  have _ := hd
  have hsm_ab : IsPhaseSmooth d (d / 2 + 1 : ℕ) (phasePartialDeriv α β h) :=
    IsPhaseSmooth.phasePartialDeriv_smooth α β (hh_sm.of_le (by exact_mod_cast hord))
  have hint0 : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (phasePartialDeriv α β h q.1 q.2) ^ 2) (volume.prod volume) :=
    hh_l2 (α, β) (mem_phaseMultiIndices.mpr (by dsimp; omega))
  have hder_eq : ∀ j : Fin d,
      (torusDeriv j)^[d / 2 + 1] (phasePartialDeriv α β h) =
        phasePartialDeriv (α + (d / 2 + 1) • Pi.single j 1) β h := fun j ↦
    iterate_torusDeriv_phasePartialDeriv α β j (d / 2 + 1)
      (hh_sm.of_le (by exact_mod_cast (by omega : ∑ i, α i + ∑ i, β i + (d / 2 + 1) ≤ M)))
  have hmem_j : ∀ j : Fin d,
      (α + (d / 2 + 1) • Pi.single j 1, β) ∈ phaseMultiIndices d M := fun j ↦ by
    rw [mem_phaseMultiIndices]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte, mul_one]
    omega
  have hintj : ∀ j : Fin d,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ((torusDeriv j)^[d / 2 + 1] (phasePartialDeriv α β h) q.1 q.2) ^ 2)
        (volume.prod volume) := fun j ↦ by
    simpa only [hder_eq j] using hh_l2 _ (hmem_j j)
  obtain ⟨hx_int, hx_le⟩ := integral_vel_sq_le_torus hsm_ab hint0 hintj x
  refine ⟨hx_int, hx_le.trans ?_⟩
  let g : (Fin d → ℕ) × (Fin d → ℕ) → ℝ := fun p ↦
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2
  have hsum_eq : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (phasePartialDeriv α β h q.1 q.2) ^ 2) +
      ∑ j : Fin d, ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        ((torusDeriv j)^[d / 2 + 1] (phasePartialDeriv α β h) q.1 q.2) ^ 2 =
      g (α, β) + ∑ j : Fin d, g (α + (d / 2 + 1) • Pi.single j 1, β) := by
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp only [g, hder_eq j]
  let S : Finset ((Fin d → ℕ) × (Fin d → ℕ)) :=
    insert (α, β) (Finset.univ.image fun j : Fin d ↦ (α + (d / 2 + 1) • Pi.single j 1, β))
  have hinj : Function.Injective (fun j : Fin d ↦ (α + (d / 2 + 1) • Pi.single j 1, β)) := by
    intro j₁ j₂ heq
    have hfst := congrFun (Prod.ext_iff.mp heq).1 j₁
    by_contra hne
    have hne' : j₁ ≠ j₂ := hne
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte, mul_one,
      hne'] at hfst
    omega
  have hnot : (α, β) ∉
      Finset.univ.image (fun j : Fin d ↦ (α + (d / 2 + 1) • Pi.single j 1, β)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j heq
    have hfst := congrFun (Prod.ext_iff.mp heq).1 j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte,
      mul_one] at hfst
    omega
  have hsub : S ⊆ phaseMultiIndices d M := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with rfl | ⟨j, rfl⟩
    · exact mem_phaseMultiIndices.mpr (by dsimp; omega)
    · exact hmem_j j
  have hS_eq : ∑ p ∈ S, g p =
      g (α, β) + ∑ j : Fin d, g (α + (d / 2 + 1) • Pi.single j 1, β) := by
    rw [Finset.sum_insert hnot, Finset.sum_image (fun j₁ _ j₂ _ heq ↦ hinj heq)]
  rw [hsum_eq, ← hS_eq, phaseNormSq_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (torusSobolevConst_pos d).le

lemma integral_nu_mul_sq_phasePartialDeriv_le_of_add {d M : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_sm : IsPhaseSmooth d M h) (hh_nu : HasPhaseNuNorm d γ b M h)
    {α β : Fin d → ℕ} (hord : d / 2 + 1 + ∑ i, α i + ∑ i, β i ≤ M)
    (x : UnitAddTorus (Fin d)) :
    guoNuMem d γ b (phasePartialDeriv α β h x) ∧
    guoNuNormSq d γ b (phasePartialDeriv α β h x) ≤
      torusSobolevConst d * phaseNuNormSq d γ b M h := by
  have hsm_ab : IsPhaseSmooth d (d / 2 + 1 : ℕ) (phasePartialDeriv α β h) :=
    IsPhaseSmooth.phasePartialDeriv_smooth α β (hh_sm.of_le (by exact_mod_cast hord))
  have hint0 := hh_nu (α, β) (mem_phaseMultiIndices.mpr (by dsimp; omega))
  have hder_eq : ∀ j : Fin d,
      (torusDeriv j)^[d / 2 + 1] (phasePartialDeriv α β h) =
        phasePartialDeriv (α + (d / 2 + 1) • Pi.single j 1) β h := fun j ↦
    iterate_torusDeriv_phasePartialDeriv α β j (d / 2 + 1)
      (hh_sm.of_le (by exact_mod_cast (by omega : ∑ i, α i + ∑ i, β i + (d / 2 + 1) ≤ M)))
  have hmem_j : ∀ j : Fin d,
      (α + (d / 2 + 1) • Pi.single j 1, β) ∈ phaseMultiIndices d M := fun j ↦ by
    rw [mem_phaseMultiIndices]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte, mul_one]
    omega
  have hintj : ∀ j : Fin d,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b q.2 *
          ((torusDeriv j)^[d / 2 + 1] (phasePartialDeriv α β h) q.1 q.2) ^ 2)
        (volume.prod volume) := fun j ↦ by
    simpa only [hder_eq j] using hh_nu _ (hmem_j j)
  obtain ⟨hx_int, hx_le⟩ := integral_nu_mul_sq_le_torus hd hγ₀ hγ₁ hb hsm_ab hint0 hintj x
  have hx_aem : AEStronglyMeasurable (phasePartialDeriv α β h x) volume :=
    (hsm_ab.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  refine ⟨⟨hx_aem, hx_int⟩, ?_⟩
  rw [guoNuNormSq_def]
  refine hx_le.trans ?_
  let g : (Fin d → ℕ) × (Fin d → ℕ) → ℝ := fun p ↦
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2
  have hsum_eq : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (phasePartialDeriv α β h q.1 q.2) ^ 2) +
      ∑ j : Fin d, ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 *
          ((torusDeriv j)^[d / 2 + 1] (phasePartialDeriv α β h) q.1 q.2) ^ 2 =
      g (α, β) + ∑ j : Fin d, g (α + (d / 2 + 1) • Pi.single j 1, β) := by
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp only [g, hder_eq j]
  let S : Finset ((Fin d → ℕ) × (Fin d → ℕ)) :=
    insert (α, β) (Finset.univ.image fun j : Fin d ↦ (α + (d / 2 + 1) • Pi.single j 1, β))
  have hinj : Function.Injective (fun j : Fin d ↦ (α + (d / 2 + 1) • Pi.single j 1, β)) := by
    intro j₁ j₂ heq
    have hfst := congrFun (Prod.ext_iff.mp heq).1 j₁
    by_contra hne
    have hne' : j₁ ≠ j₂ := hne
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte, mul_one,
      hne'] at hfst
    omega
  have hnot : (α, β) ∉
      Finset.univ.image (fun j : Fin d ↦ (α + (d / 2 + 1) • Pi.single j 1, β)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j heq
    have hfst := congrFun (Prod.ext_iff.mp heq).1 j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte,
      mul_one] at hfst
    omega
  have hsub : S ⊆ phaseMultiIndices d M := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with rfl | ⟨j, rfl⟩
    · exact mem_phaseMultiIndices.mpr (by dsimp; omega)
    · exact hmem_j j
  have hS_eq : ∑ p ∈ S, g p =
      g (α, β) + ∑ j : Fin d, g (α + (d / 2 + 1) • Pi.single j 1, β) := by
    rw [Finset.sum_insert hnot, Finset.sum_image (fun j₁ _ j₂ _ heq ↦ hinj heq)]
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hg_nn : ∀ p : (Fin d → ℕ) × (Fin d → ℕ), 0 ≤ g p := fun p ↦
    integral_nonneg fun q ↦ mul_nonneg
      ((mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).le.trans (hbd q.2).1)
      (sq_nonneg _)
  rw [hsum_eq, ← hS_eq, phaseNuNormSq_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hg_nn p)
    (torusSobolevConst_pos d).le

lemma HasPhaseNuNorm.phaseMultiIndices_integrable_sq {d M : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_sm : IsPhaseSmooth d M h) (hh_nu : HasPhaseNuNorm d γ b M h) :
    ∀ p ∈ phaseMultiIndices d M,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2) (volume.prod volume) :=
  fun _ hp ↦ hh_nu.integrable_sq hd hγ₀ hγ₁ hb hh_sm (mem_phaseMultiIndices.mp hp)

lemma integral_sq_le_phaseNormSq {d M : ℕ}
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {α β : Fin d → ℕ} (hord : ∑ i, α i + ∑ i, β i ≤ M) :
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (phasePartialDeriv α β h q.1 q.2) ^ 2) ≤ phaseNormSq d M h := by
  rw [phaseNormSq_def]
  exact Finset.single_le_sum (s := phaseMultiIndices d M) (a := (α, β))
    (f := fun p ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2)
    (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ((mem_phaseMultiIndices (d := d) (N := M)).mpr hord)

lemma integral_nu_mul_sq_le_phaseNuNormSq {d M : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {α β : Fin d → ℕ} (hord : ∑ i, α i + ∑ i, β i ≤ M) :
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (phasePartialDeriv α β h q.1 q.2) ^ 2) ≤
      phaseNuNormSq d γ b M h := by
  obtain ⟨ν₀, _, hν₀, _, hbdν⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hnu_nn : ∀ v, 0 ≤ guoCollisionFreq d γ b v := fun v ↦
    (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).le.trans (hbdν v).1
  rw [phaseNuNormSq_def]
  exact Finset.single_le_sum (s := phaseMultiIndices d M) (a := (α, β))
    (f := fun p ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2)
    (fun _ _ ↦ integral_nonneg fun q ↦ mul_nonneg (hnu_nn q.2) (sq_nonneg _))
    ((mem_phaseMultiIndices (d := d) (N := M)).mpr hord)

lemma sobolev_add_min_le_N {d N ord₁ ord₂ : ℕ} (hN : d + 2 ≤ N)
    (h12 : ord₁ + ord₂ ≤ N) :
    d / 2 + 1 + min ord₁ ord₂ ≤ N := by
  omega

lemma sobolev_add_min_le_pred {d N m ord₁ ord₂ : ℕ} (hN : d + 2 ≤ N) (hm : N + 1 ≤ m)
    (h1 : ord₁ < m) (h2 : ord₂ < m) (h12 : ord₁ + ord₂ ≤ m) :
    d / 2 + 1 + min ord₁ ord₂ ≤ m - 1 ∧ max ord₁ ord₂ ≤ m - 1 := by
  omega

end GeneralizedSobolev

/-! ### Section 2: Sign-Test Phase-Space Lifting of Velocity Bilinear Bounds -/

section PhaseBilinearLifting

private lemma sq_sum_le_card_mul_sum_sq_est {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      Nat.cast_add, Nat.cast_one]
    have hcross : 2 * f a * ∑ i ∈ s, f i ≤
        (s.card : ℝ) * (f a) ^ 2 + ∑ i ∈ s, (f i) ^ 2 := by
      rw [Finset.mul_sum]
      calc (∑ i ∈ s, 2 * f a * f i)
          ≤ ∑ i ∈ s, ((f a) ^ 2 + (f i) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (f a - f i)]
        _ = (s.card : ℝ) * (f a) ^ 2 + ∑ i ∈ s, (f i) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    nlinarith [sq_nonneg (f a), ih]

private lemma sum_sqrt_le_card_sqrt_sum_est {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, Real.sqrt (f i)) ≤ Real.sqrt ((s.card : ℝ) * ∑ i ∈ s, f i) := by
  have h1 := sq_sum_le_card_mul_sum_sq_est s (fun i ↦ Real.sqrt (f i))
  have hsum_eq : (∑ i ∈ s, Real.sqrt (f i) ^ 2) = ∑ i ∈ s, f i :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hf i hi)
  rw [hsum_eq] at h1
  refine Real.le_sqrt_of_sq_le h1

lemma list_forall_bound_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Params : Type*} (H : ι → Params → Prop)
    (f : Params → ι → α → ℝ) (R : Params → ℝ)
    (L : List ι)
    (hL : ∀ t ∈ L, ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ p : Params, H t p →
      Integrable (f p t) μ ∧ |∫ x, f p t x ∂μ| ≤ Kt * R p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : Params, (∀ t ∈ L, H t p) →
      Integrable (fun x ↦ (L.map fun t ↦ f p t x).sum) μ ∧
      |∫ x, (L.map fun t ↦ f p t x).sum ∂μ| ≤ K * R p := by
  induction L with
  | nil =>
    refine ⟨0, le_rfl, fun p _ ↦ ⟨?_, ?_⟩⟩
    · simp only [List.map_nil, List.sum_nil]; exact integrable_zero α ℝ μ
    · simp
  | cons a L ih =>
    obtain ⟨Ka, hKa_nn, hKa⟩ := hL a (by simp)
    obtain ⟨KL, hKL_nn, hKL⟩ := ih fun t ht ↦ hL t (by simp [ht])
    refine ⟨Ka + KL, add_nonneg hKa_nn hKL_nn, fun p hp ↦ ?_⟩
    obtain ⟨hia, hba⟩ := hKa p (hp a (by simp))
    obtain ⟨hiL, hbL⟩ := hKL p fun t ht ↦ hp t (by simp [ht])
    have heq : (fun x ↦ ((a :: L).map fun t ↦ f p t x).sum) =
        fun x ↦ f p a x + (L.map fun t ↦ f p t x).sum := by ext x; simp
    rw [heq]
    refine ⟨hia.add hiL, ?_⟩
    rw [integral_add hia hiL]
    exact (abs_add_le _ _).trans ((add_le_add hba hbL).trans_eq (by ring))

private lemma phase_integral_mul_le_of_vel_asym {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {op C : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {B : UnitAddTorus (Fin d) → ℝ}
    (hop_m : Measurable (Function.uncurry op))
    (hC_m : Measurable (Function.uncurry C))
    (hC_nu : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2) (volume.prod volume))
    (hB_m : AEStronglyMeasurable B volume)
    (hB_nn : ∀ᵐ x : UnitAddTorus (Fin d) ∂volume, 0 ≤ B x)
    (hB_sq : Integrable (fun x : UnitAddTorus (Fin d) ↦ (B x) ^ 2) volume)
    (hvel : ∀ᵐ x : UnitAddTorus (Fin d) ∂volume,
      ∀ C' : EuclideanSpace ℝ (Fin d) → ℝ, guoNuMem d γ b C' →
        Integrable (fun v ↦ op x v * C' v) volume ∧
        |∫ v, op x v * C' v| ≤ B x * Real.sqrt (guoNuNormSq d γ b C')) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      op q.1 q.2 * C q.1 q.2) (volume.prod volume) ∧
    |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      op q.1 q.2 * C q.1 q.2| ≤
      Real.sqrt (∫ x : UnitAddTorus (Fin d), (B x) ^ 2) *
        Real.sqrt (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2) := by
  have hprod_aem : AEStronglyMeasurable (fun q : UnitAddTorus (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ op q.1 q.2 * C q.1 q.2) (volume.prod volume) :=
    (hop_m.mul hC_m).aestronglyMeasurable
  have hae_v : ∀ᵐ x : UnitAddTorus (Fin d) ∂volume,
      Integrable (fun v ↦ op x v * C x v) volume ∧
      (∫ v, ‖op x v * C x v‖) ≤ B x * Real.sqrt (guoNuNormSq d γ b (C x)) := by
    filter_upwards [hC_nu.prod_right_ae, hvel] with x hx_nu hx_vel
    have hopx_m : Measurable (op x) := hop_m.comp (measurable_const.prodMk measurable_id)
    have hCx_m : Measurable (C x) := hC_m.comp (measurable_const.prodMk measurable_id)
    let C' : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun v ↦ (if 0 ≤ op x v * C x v then (1 : ℝ) else -1) * C x v
    have hC'_m : Measurable C' :=
      ((Measurable.ite (measurableSet_le measurable_const (hopx_m.mul hCx_m))
        measurable_const measurable_const).mul hCx_m)
    have hC'_sq : (fun v ↦ guoCollisionFreq d γ b v * (C' v) ^ 2) =
        fun v ↦ guoCollisionFreq d γ b v * (C x v) ^ 2 := by
      ext v
      have hs : (if 0 ≤ op x v * C x v then (1 : ℝ) else -1) ^ 2 = 1 := by
        split_ifs <;> norm_num
      dsimp only [C']; rw [mul_pow, hs, one_mul]
    have hC'_nu : guoNuMem d γ b C' := ⟨hC'_m.aestronglyMeasurable, hC'_sq ▸ hx_nu⟩
    have hC'_norm : guoNuNormSq d γ b C' = guoNuNormSq d γ b (C x) := by
      simp only [guoNuNormSq_def, hC'_sq]
    obtain ⟨hInt', hBd'⟩ := hx_vel C' hC'_nu
    have habs_eq : (fun v ↦ ‖op x v * C x v‖) = fun v ↦ op x v * C' v := by
      ext v
      dsimp only [C']
      rw [Real.norm_eq_abs]
      split_ifs with h0
      · rw [abs_of_nonneg h0, one_mul]
      · rw [abs_of_neg (lt_of_not_ge h0)]; ring
    have hInt_abs : Integrable (fun v ↦ |op x v * C x v|) volume := by
      simpa only [← Real.norm_eq_abs, habs_eq] using hInt'
    have hInt_v : Integrable (fun v ↦ op x v * C x v) volume :=
      hInt_abs.mono' (hopx_m.mul hCx_m).aestronglyMeasurable (.of_forall fun v ↦ by
        rw [Real.norm_eq_abs])
    refine ⟨hInt_v, ?_⟩
    rw [habs_eq, ← hC'_norm]
    exact (le_abs_self _).trans hBd'
  have hnu_x_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
      guoNuNormSq d γ b (C x)) volume :=
    hC_nu.integral_prod_left.congr (.of_forall fun _ ↦ rfl)
  have hsqrt_nu_m : AEStronglyMeasurable (fun x : UnitAddTorus (Fin d) ↦
      Real.sqrt (guoNuNormSq d γ b (C x))) volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hnu_x_int.aestronglyMeasurable
  have hsqrt_nu_sq : Integrable (fun x : UnitAddTorus (Fin d) ↦
      (Real.sqrt (guoNuNormSq d γ b (C x))) ^ 2) volume :=
    hnu_x_int.congr (.of_forall fun x ↦
      (Real.sq_sqrt (guoNuNormSq_nonneg hd hγ₀ hγ₁ hb (C x))).symm)
  have hMaj_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
      B x * Real.sqrt (guoNuNormSq d γ b (C x))) volume :=
    integrable_mul_of_sq_integrable hB_m hsqrt_nu_m hB_sq hsqrt_nu_sq
  have hnorm_aem : AEStronglyMeasurable (fun x : UnitAddTorus (Fin d) ↦
      ∫ v : EuclideanSpace ℝ (Fin d), ‖op x v * C x v‖) volume :=
    hprod_aem.norm.integral_prod_right'
  have houter_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
      ∫ v : EuclideanSpace ℝ (Fin d), ‖op x v * C x v‖) volume := by
    refine hMaj_int.mono' hnorm_aem ?_
    filter_upwards [hae_v, hB_nn] with x hx _
    have hnn : 0 ≤ ∫ v : EuclideanSpace ℝ (Fin d), ‖op x v * C x v‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    exact hx.2
  have hprod_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      op q.1 q.2 * C q.1 q.2) (volume.prod volume) :=
    (integrable_prod_iff hprod_aem).mpr ⟨hae_v.mono fun _ h ↦ h.1, houter_int⟩
  refine ⟨hprod_int, ?_⟩
  have hMaj_le : (∫ x : UnitAddTorus (Fin d), B x * Real.sqrt (guoNuNormSq d γ b (C x))) ≤
      Real.sqrt (∫ x : UnitAddTorus (Fin d), (B x) ^ 2) *
        Real.sqrt (∫ x : UnitAddTorus (Fin d), (Real.sqrt (guoNuNormSq d γ b (C x))) ^ 2) :=
    (le_abs_self _).trans (abs_integral_mul_le_sqrt hB_sq hsqrt_nu_sq hMaj_int)
  have hnu_prod_eq : (∫ x : UnitAddTorus (Fin d),
      (Real.sqrt (guoNuNormSq d γ b (C x))) ^ 2) =
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2 := by
    rw [Measure.volume_eq_prod, integral_prod _ hC_nu]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    exact Real.sq_sqrt (guoNuNormSq_nonneg hd hγ₀ hγ₁ hb (C x))
  calc |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), op q.1 q.2 * C q.1 q.2|
      ≤ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          ‖op q.1 q.2 * C q.1 q.2‖ := by
        simpa only [← Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              op q.1 q.2 * C q.1 q.2)
    _ = ∫ x : UnitAddTorus (Fin d), ∫ v : EuclideanSpace ℝ (Fin d), ‖op x v * C x v‖ := by
        rw [Measure.volume_eq_prod, integral_prod _ hprod_int.norm]
    _ ≤ ∫ x : UnitAddTorus (Fin d), B x * Real.sqrt (guoNuNormSq d γ b (C x)) :=
        integral_mono_ae houter_int hMaj_int (hae_v.mono fun _ h ↦ h.2)
    _ ≤ Real.sqrt (∫ x : UnitAddTorus (Fin d), (B x) ^ 2) *
          Real.sqrt (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2) := by
        rw [← hnu_prod_eq]; exact hMaj_le

private lemma asym_bx_data {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA_l2 : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (A q.1 q.2) ^ 2) (volume.prod volume))
    (hB_l2 : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (B q.1 q.2) ^ 2) (volume.prod volume))
    (hA_nu : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (A q.1 q.2) ^ 2) (volume.prod volume))
    (hB_nu : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (B q.1 q.2) ^ 2) (volume.prod volume))
    {K MA_l2 MA_nu MB_l2 MB_nu : ℝ} (hK : 0 ≤ K)
    (hbd : (∀ x, (∫ v, (A x v) ^ 2) ≤ MA_l2 ∧ guoNuNormSq d γ b (A x) ≤ MA_nu) ∧
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (B q.1 q.2) ^ 2) ≤ MB_l2 ∧
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (B q.1 q.2) ^ 2) ≤ MB_nu ∨
      (∀ x, (∫ v, (B x v) ^ 2) ≤ MB_l2 ∧ guoNuNormSq d γ b (B x) ≤ MB_nu) ∧
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (A q.1 q.2) ^ 2) ≤ MA_l2 ∧
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (A q.1 q.2) ^ 2) ≤ MA_nu) :
    let Φ : UnitAddTorus (Fin d) → ℝ := fun x ↦
      K * (Real.sqrt (∫ v, (A x v) ^ 2) * Real.sqrt (guoNuNormSq d γ b (B x)) +
        Real.sqrt (guoNuNormSq d γ b (A x)) * Real.sqrt (∫ v, (B x v) ^ 2))
    AEStronglyMeasurable Φ volume ∧
    (∀ x, 0 ≤ Φ x) ∧
    Integrable (fun x ↦ (Φ x) ^ 2) volume ∧
    Real.sqrt (∫ x, (Φ x) ^ 2) ≤
      Real.sqrt 2 * K *
        (Real.sqrt (max MA_l2 0) * Real.sqrt (max MB_nu 0) +
          Real.sqrt (max MA_nu 0) * Real.sqrt (max MB_l2 0)) := by
  intro Φ
  have hAl_x : Integrable (fun x : UnitAddTorus (Fin d) ↦ ∫ v, (A x v) ^ 2) volume :=
    hA_l2.integral_prod_left.congr (.of_forall fun _ ↦ rfl)
  have hBl_x : Integrable (fun x : UnitAddTorus (Fin d) ↦ ∫ v, (B x v) ^ 2) volume :=
    hB_l2.integral_prod_left.congr (.of_forall fun _ ↦ rfl)
  have hAn_x : Integrable (fun x : UnitAddTorus (Fin d) ↦ guoNuNormSq d γ b (A x)) volume :=
    hA_nu.integral_prod_left.congr (.of_forall fun _ ↦ rfl)
  have hBn_x : Integrable (fun x : UnitAddTorus (Fin d) ↦ guoNuNormSq d γ b (B x)) volume :=
    hB_nu.integral_prod_left.congr (.of_forall fun _ ↦ rfl)
  have hΦ_m : AEStronglyMeasurable Φ volume :=
    ((Real.continuous_sqrt.comp_aestronglyMeasurable hAl_x.aestronglyMeasurable |>.mul
      (Real.continuous_sqrt.comp_aestronglyMeasurable hBn_x.aestronglyMeasurable)).add
      ((Real.continuous_sqrt.comp_aestronglyMeasurable hAn_x.aestronglyMeasurable).mul
      (Real.continuous_sqrt.comp_aestronglyMeasurable hBl_x.aestronglyMeasurable))).const_mul K
  have hΦ_nn : ∀ x, 0 ≤ Φ x := fun x ↦
    mul_nonneg hK (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have hΦ_pt : ∀ x, (Φ x) ^ 2 ≤
      2 * K ^ 2 * ((∫ v, (A x v) ^ 2) * guoNuNormSq d γ b (B x) +
        guoNuNormSq d γ b (A x) * (∫ v, (B x v) ^ 2)) := fun x ↦ by
    have h1 : 0 ≤ ∫ v, (A x v) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have h2 : 0 ≤ guoNuNormSq d γ b (B x) := guoNuNormSq_nonneg hd hγ₀ hγ₁ hb (B x)
    have h3 : 0 ≤ guoNuNormSq d γ b (A x) := guoNuNormSq_nonneg hd hγ₀ hγ₁ hb (A x)
    have h4 : 0 ≤ ∫ v, (B x v) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    let u := Real.sqrt (∫ v, (A x v) ^ 2) * Real.sqrt (guoNuNormSq d γ b (B x))
    let w := Real.sqrt (guoNuNormSq d γ b (A x)) * Real.sqrt (∫ v, (B x v) ^ 2)
    have hu2 : u ^ 2 = (∫ v, (A x v) ^ 2) * guoNuNormSq d γ b (B x) := by
      dsimp only [u]; rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
    have hw2 : w ^ 2 = guoNuNormSq d γ b (A x) * (∫ v, (B x v) ^ 2) := by
      dsimp only [w]; rw [mul_pow, Real.sq_sqrt h3, Real.sq_sqrt h4]
    calc (Φ x) ^ 2 = K ^ 2 * (u + w) ^ 2 := by dsimp only [Φ, u, w]; ring
      _ ≤ K ^ 2 * (2 * (u ^ 2 + w ^ 2)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u - w)]) (sq_nonneg K)
      _ = 2 * K ^ 2 * ((∫ v, (A x v) ^ 2) * guoNuNormSq d γ b (B x) +
            guoNuNormSq d γ b (A x) * (∫ v, (B x v) ^ 2)) := by rw [hu2, hw2]; ring
  let MAl := max MA_l2 0
  let MAn := max MA_nu 0
  let MBl := max MB_l2 0
  let MBn := max MB_nu 0
  have hAl_eq : (∫ x, ∫ v, (A x v) ^ 2) =
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (A q.1 q.2) ^ 2 := by
    rw [Measure.volume_eq_prod, integral_prod _ hA_l2]
  have hBl_eq : (∫ x, ∫ v, (B x v) ^ 2) =
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (B q.1 q.2) ^ 2 := by
    rw [Measure.volume_eq_prod, integral_prod _ hB_l2]
  have hAn_eq : (∫ x, guoNuNormSq d γ b (A x)) =
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (A q.1 q.2) ^ 2 := by
    rw [Measure.volume_eq_prod, integral_prod _ hA_nu]; rfl
  have hBn_eq : (∫ x, guoNuNormSq d γ b (B x)) =
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (B q.1 q.2) ^ 2 := by
    rw [Measure.volume_eq_prod, integral_prod _ hB_nu]; rfl
  have hsqrt_add : Real.sqrt (MAl * MBn + MAn * MBl) ≤
      Real.sqrt MAl * Real.sqrt MBn + Real.sqrt MAn * Real.sqrt MBl := by
    have h1 : 0 ≤ MAl * MBn := mul_nonneg (le_max_right _ _) (le_max_right _ _)
    have h2 : 0 ≤ MAn * MBl := mul_nonneg (le_max_right _ _) (le_max_right _ _)
    calc Real.sqrt (MAl * MBn + MAn * MBl)
        ≤ Real.sqrt (MAl * MBn) + Real.sqrt (MAn * MBl) := by
          refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
          rw [add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]
          linarith [mul_nonneg (Real.sqrt_nonneg (MAl * MBn)) (Real.sqrt_nonneg (MAn * MBl))]
      _ = Real.sqrt MAl * Real.sqrt MBn + Real.sqrt MAn * Real.sqrt MBl := by
          rw [Real.sqrt_mul (le_max_right _ _), Real.sqrt_mul (le_max_right _ _)]
  rcases hbd with ⟨hAx, hBl_le, hBn_le⟩ | ⟨hBx, hAl_le, hAn_le⟩
  · have hMaj : Integrable (fun x : UnitAddTorus (Fin d) ↦
        2 * K ^ 2 * (MAl * guoNuNormSq d γ b (B x) + MAn * (∫ v, (B x v) ^ 2))) volume :=
      ((hBn_x.const_mul MAl).add (hBl_x.const_mul MAn)).const_mul (2 * K ^ 2)
    have hΦ_sq : Integrable (fun x ↦ (Φ x) ^ 2) volume := by
      refine hMaj.mono' (hΦ_m.pow 2) (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine (hΦ_pt x).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact add_le_add
        (mul_le_mul_of_nonneg_right ((hAx x).1.trans (le_max_left _ _))
          (guoNuNormSq_nonneg hd hγ₀ hγ₁ hb (B x)))
        (mul_le_mul_of_nonneg_right ((hAx x).2.trans (le_max_left _ _))
          (integral_nonneg fun _ ↦ sq_nonneg _))
    refine ⟨hΦ_m, hΦ_nn, hΦ_sq, ?_⟩
    have hint_le : (∫ x, (Φ x) ^ 2) ≤ 2 * K ^ 2 * (MAl * MBn + MAn * MBl) := by
      calc (∫ x, (Φ x) ^ 2)
          ≤ ∫ x, 2 * K ^ 2 * (MAl * guoNuNormSq d γ b (B x) + MAn * (∫ v, (B x v) ^ 2)) := by
            refine integral_mono hΦ_sq hMaj fun x ↦ ?_
            refine (hΦ_pt x).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
            exact add_le_add
              (mul_le_mul_of_nonneg_right ((hAx x).1.trans (le_max_left _ _))
                (guoNuNormSq_nonneg hd hγ₀ hγ₁ hb (B x)))
              (mul_le_mul_of_nonneg_right ((hAx x).2.trans (le_max_left _ _))
                (integral_nonneg fun _ ↦ sq_nonneg _))
        _ = 2 * K ^ 2 * (MAl * (∫ x, guoNuNormSq d γ b (B x)) +
              MAn * (∫ x, ∫ v, (B x v) ^ 2)) := by
            rw [integral_const_mul, integral_add (hBn_x.const_mul MAl) (hBl_x.const_mul MAn),
              integral_const_mul, integral_const_mul]
        _ ≤ 2 * K ^ 2 * (MAl * MBn + MAn * MBl) := by
            rw [hBn_eq, hBl_eq]
            have h1 : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                guoCollisionFreq d γ b q.2 * (B q.1 q.2) ^ 2) ≤ MBn :=
              hBn_le.trans (le_max_left _ _)
            have h2 : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                (B q.1 q.2) ^ 2) ≤ MBl := hBl_le.trans (le_max_left _ _)
            gcongr
    calc Real.sqrt (∫ x, (Φ x) ^ 2)
        ≤ Real.sqrt (2 * K ^ 2 * (MAl * MBn + MAn * MBl)) := Real.sqrt_le_sqrt hint_le
      _ = Real.sqrt 2 * K * Real.sqrt (MAl * MBn + MAn * MBl) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hK]
      _ ≤ Real.sqrt 2 * K * (Real.sqrt MAl * Real.sqrt MBn + Real.sqrt MAn * Real.sqrt MBl) :=
          mul_le_mul_of_nonneg_left hsqrt_add (by positivity)
  · have hMaj : Integrable (fun x : UnitAddTorus (Fin d) ↦
        2 * K ^ 2 * ((∫ v, (A x v) ^ 2) * MBn + guoNuNormSq d γ b (A x) * MBl)) volume :=
      ((hAl_x.mul_const MBn).add (hAn_x.mul_const MBl)).const_mul (2 * K ^ 2)
    have hΦ_sq : Integrable (fun x ↦ (Φ x) ^ 2) volume := by
      refine hMaj.mono' (hΦ_m.pow 2) (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine (hΦ_pt x).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact add_le_add
        (mul_le_mul_of_nonneg_left ((hBx x).2.trans (le_max_left _ _))
          (integral_nonneg fun _ ↦ sq_nonneg _))
        (mul_le_mul_of_nonneg_left ((hBx x).1.trans (le_max_left _ _))
          (guoNuNormSq_nonneg hd hγ₀ hγ₁ hb (A x)))
    refine ⟨hΦ_m, hΦ_nn, hΦ_sq, ?_⟩
    have hint_le : (∫ x, (Φ x) ^ 2) ≤ 2 * K ^ 2 * (MAl * MBn + MAn * MBl) := by
      calc (∫ x, (Φ x) ^ 2)
          ≤ ∫ x, 2 * K ^ 2 * ((∫ v, (A x v) ^ 2) * MBn + guoNuNormSq d γ b (A x) * MBl) := by
            refine integral_mono hΦ_sq hMaj fun x ↦ ?_
            refine (hΦ_pt x).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
            exact add_le_add
              (mul_le_mul_of_nonneg_left ((hBx x).2.trans (le_max_left _ _))
                (integral_nonneg fun _ ↦ sq_nonneg _))
              (mul_le_mul_of_nonneg_left ((hBx x).1.trans (le_max_left _ _))
                (guoNuNormSq_nonneg hd hγ₀ hγ₁ hb (A x)))
        _ = 2 * K ^ 2 * ((∫ x, ∫ v, (A x v) ^ 2) * MBn +
              (∫ x, guoNuNormSq d γ b (A x)) * MBl) := by
            rw [integral_const_mul, integral_add (hAl_x.mul_const MBn) (hAn_x.mul_const MBl),
              integral_mul_const, integral_mul_const]
        _ ≤ 2 * K ^ 2 * (MAl * MBn + MAn * MBl) := by
            rw [hAl_eq, hAn_eq]
            have h1 : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                (A q.1 q.2) ^ 2) ≤ MAl := hAl_le.trans (le_max_left _ _)
            have h2 : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                guoCollisionFreq d γ b q.2 * (A q.1 q.2) ^ 2) ≤ MAn :=
              hAn_le.trans (le_max_left _ _)
            gcongr
    calc Real.sqrt (∫ x, (Φ x) ^ 2)
        ≤ Real.sqrt (2 * K ^ 2 * (MAl * MBn + MAn * MBl)) := Real.sqrt_le_sqrt hint_le
      _ = Real.sqrt 2 * K * Real.sqrt (MAl * MBn + MAn * MBl) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hK]
      _ ≤ Real.sqrt 2 * K * (Real.sqrt MAl * Real.sqrt MBn + Real.sqrt MAn * Real.sqrt MBl) :=
          mul_le_mul_of_nonneg_left hsqrt_add (by positivity)

private lemma phaseShift_pair_asym_bound {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {a b₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    (hab : (a = gainShiftA d ∧ b₀ = gainShiftB d) ∨
      (a = lossShiftA d ∧ b₀ = lossShiftB d))
    (K₀ : ℝ) (hK₀_nn : 0 ≤ K₀)
    (hvelK : ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
      ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
      ∀ {f₁ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable f₁ →
      ∀ {C₁ : ℝ}, (∀ w, |f₁ w| ≤ C₁ * qM d w) →
      ∀ {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
        {C' : EuclideanSpace ℝ (Fin d) → ℝ} (x : UnitAddTorus (Fin d)),
        guoNuMem d γ b (A x) → guoNuMem d γ b (B x) → guoNuMem d γ b C' →
        Integrable (fun v ↦
          guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ a b₀ f₁ A B x v * C' v) volume ∧
        |∫ v, guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ a b₀ f₁ A B x v * C' v| ≤
          K₀ * max Mθ 0 * max C₁ 0 *
            (Real.sqrt (∫ v, (A x v) ^ 2) * Real.sqrt (guoNuNormSq d γ b (B x)) +
              Real.sqrt (guoNuNormSq d γ b (A x)) * Real.sqrt (∫ v, (B x v) ^ 2)) *
            Real.sqrt (guoNuNormSq d γ b C'))
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_m : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    {f₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁ : HasQMDecay d f₁)
    {C₁ : ℝ} (hf₁_bd : ∀ w, |f₁ w| ≤ C₁ * qM d w)
    {A B C : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA_bdd : HasPhaseBoundedDerivs d 0 A) (hB_bdd : HasPhaseBoundedDerivs d 0 B)
    (hA_l2 : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (A q.1 q.2) ^ 2) (volume.prod volume))
    (hB_l2 : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (B q.1 q.2) ^ 2) (volume.prod volume))
    (hA_nu : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (A q.1 q.2) ^ 2) (volume.prod volume))
    (hB_nu : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (B q.1 q.2) ^ 2) (volume.prod volume))
    (hC_m : Measurable (Function.uncurry C))
    (hC_nu : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2) (volume.prod volume))
    {MA_l2 MA_nu MB_l2 MB_nu : ℝ}
    (hbd : (∀ x, (∫ v, (A x v) ^ 2) ≤ MA_l2 ∧ guoNuNormSq d γ b (A x) ≤ MA_nu) ∧
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (B q.1 q.2) ^ 2) ≤ MB_l2 ∧
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (B q.1 q.2) ^ 2) ≤ MB_nu ∨
      (∀ x, (∫ v, (B x v) ^ 2) ≤ MB_l2 ∧ guoNuNormSq d γ b (B x) ≤ MB_nu) ∧
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (A q.1 q.2) ^ 2) ≤ MA_l2 ∧
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (A q.1 q.2) ^ 2) ≤ MA_nu) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ a b₀ f₁ A B q.1 q.2 * C q.1 q.2)
      (volume.prod volume) ∧
    |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ a b₀ f₁ A B q.1 q.2 * C q.1 q.2| ≤
      Real.sqrt 2 * K₀ * max Mθ 0 * max C₁ 0 *
        (Real.sqrt (max MA_l2 0) * Real.sqrt (max MB_nu 0) +
          Real.sqrt (max MA_nu 0) * Real.sqrt (max MB_l2 0)) *
        Real.sqrt (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2) := by
  have ha_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      a p.1 p.2) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact continuous_gainShiftA d
    · exact continuous_lossShiftA d
  have hb_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      b₀ p.1 p.2) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact continuous_gainShiftB d
    · exact continuous_lossShiftB d
  have hsm_op : IsPhaseSmooth d 0
      (guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ a b₀ f₁ A B) :=
    isPhaseSmooth_guoGammaPhaseShiftOp hd hγ₀ hγ₁ (measurable_symCutoffProfile b)
      (symCutoffProfile_integrableOn hb) hθ_m hθ_bd ha_cont hb_cont 0 hf₁ hA_bdd hB_bdd
  have hop_m : Measurable (Function.uncurry
      (guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ a b₀ f₁ A B)) :=
    hsm_op.continuous.measurable
  have hA_ae : ∀ᵐ x : UnitAddTorus (Fin d) ∂volume, guoNuMem d γ b (A x) := by
    filter_upwards [hA_nu.prod_right_ae] with x hx
    exact ⟨(hA_bdd.1.continuous.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable,
      hx⟩
  have hB_ae : ∀ᵐ x : UnitAddTorus (Fin d) ∂volume, guoNuMem d γ b (B x) := by
    filter_upwards [hB_nu.prod_right_ae] with x hx
    exact ⟨(hB_bdd.1.continuous.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable,
      hx⟩
  let K : ℝ := K₀ * max Mθ 0 * max C₁ 0
  have hK_nn : 0 ≤ K := mul_nonneg (mul_nonneg hK₀_nn (le_max_right _ _)) (le_max_right _ _)
  obtain ⟨hΦ_m, hΦ_nn, hΦ_sq, hΦ_le⟩ :=
    asym_bx_data hd hγ₀ hγ₁ hb hA_l2 hB_l2 hA_nu hB_nu hK_nn hbd
  have hf₁_m : Measurable f₁ := hf₁.1.continuous.measurable
  have hvel : ∀ᵐ x : UnitAddTorus (Fin d) ∂volume,
      ∀ C' : EuclideanSpace ℝ (Fin d) → ℝ, guoNuMem d γ b C' →
        Integrable (fun v ↦
          guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ a b₀ f₁ A B x v * C' v) volume ∧
        |∫ v, guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ a b₀ f₁ A B x v * C' v| ≤
          (K * (Real.sqrt (∫ v, (A x v) ^ 2) * Real.sqrt (guoNuNormSq d γ b (B x)) +
            Real.sqrt (guoNuNormSq d γ b (A x)) * Real.sqrt (∫ v, (B x v) ^ 2))) *
            Real.sqrt (guoNuNormSq d γ b C') := by
    filter_upwards [hA_ae, hB_ae] with x hAx hBx C' hC'
    exact hvelK hθ_m hθ_bd hf₁_m hf₁_bd x hAx hBx hC'
  obtain ⟨hInt, hBd⟩ := phase_integral_mul_le_of_vel_asym hd hγ₀ hγ₁ hb hop_m hC_m hC_nu
    hΦ_m (.of_forall hΦ_nn) hΦ_sq hvel
  refine ⟨hInt, hBd.trans ?_⟩
  refine (mul_le_mul_of_nonneg_right hΦ_le (Real.sqrt_nonneg _)).trans_eq ?_
  dsimp only [K]; ring

private lemma guoGammaWith_pair_asym_bound {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (K₀ : ℝ) (hK₀_nn : 0 ≤ K₀)
    (hvelK : ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
      ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
      ∀ {A' B' C' : EuclideanSpace ℝ (Fin d) → ℝ},
        guoNuMem d γ b A' → guoNuMem d γ b B' → guoNuMem d γ b C' →
        Integrable (fun v ↦ guoGammaWith d γ b θ A' B' v * C' v) volume ∧
        |∫ v, guoGammaWith d γ b θ A' B' v * C' v| ≤
          K₀ * max Mθ 0 *
            (Real.sqrt (∫ v, (A' v) ^ 2) * Real.sqrt (guoNuNormSq d γ b B') +
              Real.sqrt (guoNuNormSq d γ b A') * Real.sqrt (∫ v, (B' v) ^ 2)) *
            Real.sqrt (guoNuNormSq d γ b C'))
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_m : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    {A B C : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA_bdd : HasPhaseBoundedDerivs d 0 A) (hB_bdd : HasPhaseBoundedDerivs d 0 B)
    (hA_l2 : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (A q.1 q.2) ^ 2) (volume.prod volume))
    (hB_l2 : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (B q.1 q.2) ^ 2) (volume.prod volume))
    (hA_nu : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (A q.1 q.2) ^ 2) (volume.prod volume))
    (hB_nu : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (B q.1 q.2) ^ 2) (volume.prod volume))
    (hC_m : Measurable (Function.uncurry C))
    (hC_nu : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2) (volume.prod volume))
    {MA_l2 MA_nu MB_l2 MB_nu : ℝ}
    (hbd : (∀ x, (∫ v, (A x v) ^ 2) ≤ MA_l2 ∧ guoNuNormSq d γ b (A x) ≤ MA_nu) ∧
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (B q.1 q.2) ^ 2) ≤ MB_l2 ∧
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (B q.1 q.2) ^ 2) ≤ MB_nu ∨
      (∀ x, (∫ v, (B x v) ^ 2) ≤ MB_l2 ∧ guoNuNormSq d γ b (B x) ≤ MB_nu) ∧
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (A q.1 q.2) ^ 2) ≤ MA_l2 ∧
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (A q.1 q.2) ^ 2) ≤ MA_nu) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoGammaWith d γ b θ (A q.1) (B q.1) q.2 * C q.1 q.2) (volume.prod volume) ∧
    |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoGammaWith d γ b θ (A q.1) (B q.1) q.2 * C q.1 q.2| ≤
      Real.sqrt 2 * K₀ * max Mθ 0 *
        (Real.sqrt (max MA_l2 0) * Real.sqrt (max MB_nu 0) +
          Real.sqrt (max MA_nu 0) * Real.sqrt (max MB_l2 0)) *
        Real.sqrt (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2) := by
  have hsm_op : IsPhaseSmooth d 0 (fun x v ↦ guoGammaWith d γ b θ (A x) (B x) v) :=
    isPhaseSmooth_guoGammaWith hd hγ₀ hγ₁ hb hθ_m hθ_bd 0 hA_bdd hB_bdd
  have hop_m : Measurable (Function.uncurry (fun x v ↦ guoGammaWith d γ b θ (A x) (B x) v)) :=
    hsm_op.continuous.measurable
  have hA_ae : ∀ᵐ x : UnitAddTorus (Fin d) ∂volume, guoNuMem d γ b (A x) := by
    filter_upwards [hA_nu.prod_right_ae] with x hx
    exact ⟨(hA_bdd.1.continuous.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable,
      hx⟩
  have hB_ae : ∀ᵐ x : UnitAddTorus (Fin d) ∂volume, guoNuMem d γ b (B x) := by
    filter_upwards [hB_nu.prod_right_ae] with x hx
    exact ⟨(hB_bdd.1.continuous.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable,
      hx⟩
  let K : ℝ := K₀ * max Mθ 0
  have hK_nn : 0 ≤ K := mul_nonneg hK₀_nn (le_max_right _ _)
  obtain ⟨hΦ_m, hΦ_nn, hΦ_sq, hΦ_le⟩ :=
    asym_bx_data hd hγ₀ hγ₁ hb hA_l2 hB_l2 hA_nu hB_nu hK_nn hbd
  have hvel : ∀ᵐ x : UnitAddTorus (Fin d) ∂volume,
      ∀ C' : EuclideanSpace ℝ (Fin d) → ℝ, guoNuMem d γ b C' →
        Integrable (fun v ↦ guoGammaWith d γ b θ (A x) (B x) v * C' v) volume ∧
        |∫ v, guoGammaWith d γ b θ (A x) (B x) v * C' v| ≤
          (K * (Real.sqrt (∫ v, (A x v) ^ 2) * Real.sqrt (guoNuNormSq d γ b (B x)) +
            Real.sqrt (guoNuNormSq d γ b (A x)) * Real.sqrt (∫ v, (B x v) ^ 2))) *
            Real.sqrt (guoNuNormSq d γ b C') := by
    filter_upwards [hA_ae, hB_ae] with x hAx hBx C' hC'
    exact hvelK hθ_m hθ_bd hAx hBx hC'
  obtain ⟨hInt, hBd⟩ := phase_integral_mul_le_of_vel_asym hd hγ₀ hγ₁ hb hop_m hC_m hC_nu
    hΦ_m (.of_forall hΦ_nn) hΦ_sq hvel
  refine ⟨hInt, hBd.trans ?_⟩
  refine (mul_le_mul_of_nonneg_right hΦ_le (Real.sqrt_nonneg _)).trans_eq ?_
  dsimp only [K]; ring

end PhaseBilinearLifting

/-! ### Section 3: Closed $H^N$ and Tame $H^m$ Phase-Space Trilinear Estimates -/

section PhaseTrilinearAndTame

private lemma deriv_pair_data {d M₁ M₂ : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_sm : IsPhaseSmooth d ∞ g) (hg_fin : ∀ k : ℕ, phaseSobolevENorm k g < ⊤)
    (hg_nu : HasPhaseNuNorm d γ b M₁ g)
    (hh_sm : IsPhaseSmooth d ∞ h) (hh_fin : ∀ k : ℕ, phaseSobolevENorm k h < ⊤)
    (hh_nu : HasPhaseNuNorm d γ b M₂ h)
    {α₁ β₁ α₂ β₂ : Fin d → ℕ}
    (hs1 : ∑ i, α₁ i + ∑ i, β₁ i ≤ M₁)
    (hs2 : ∑ i, α₂ i + ∑ i, β₂ i ≤ M₂)
    (hsobolev : d / 2 + 1 + ∑ i, α₁ i + ∑ i, β₁ i ≤ M₁ ∨
      d / 2 + 1 + ∑ i, α₂ i + ∑ i, β₂ i ≤ M₂) :
    let A := phasePartialDeriv α₁ β₁ g
    let B := phasePartialDeriv α₂ β₂ h
    HasPhaseBoundedDerivs d 0 A ∧ HasPhaseBoundedDerivs d 0 B ∧
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (A q.1 q.2) ^ 2) (volume.prod volume) ∧
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (B q.1 q.2) ^ 2) (volume.prod volume) ∧
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (A q.1 q.2) ^ 2) (volume.prod volume) ∧
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (B q.1 q.2) ^ 2) (volume.prod volume) ∧
    ((∀ x, (∫ v, (A x v) ^ 2) ≤ max (torusSobolevConst d) 1 * phaseNormSq d M₁ g ∧
          guoNuNormSq d γ b (A x) ≤
            max (torusSobolevConst d) 1 * phaseNuNormSq d γ b M₁ g) ∧
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (B q.1 q.2) ^ 2) ≤
          max (torusSobolevConst d) 1 * phaseNormSq d M₂ h ∧
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (B q.1 q.2) ^ 2) ≤
          max (torusSobolevConst d) 1 * phaseNuNormSq d γ b M₂ h ∨
      (∀ x, (∫ v, (B x v) ^ 2) ≤ max (torusSobolevConst d) 1 * phaseNormSq d M₂ h ∧
          guoNuNormSq d γ b (B x) ≤
            max (torusSobolevConst d) 1 * phaseNuNormSq d γ b M₂ h) ∧
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (A q.1 q.2) ^ 2) ≤
          max (torusSobolevConst d) 1 * phaseNormSq d M₁ g ∧
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (A q.1 q.2) ^ 2) ≤
          max (torusSobolevConst d) 1 * phaseNuNormSq d γ b M₁ g) := by
  have hA_bdd : HasPhaseBoundedDerivs d 0 (phasePartialDeriv α₁ β₁ g) :=
    (hasPhaseBoundedDerivs_of_infty hg_sm hg_fin _).phasePartialDeriv_bdd α₁ β₁
  have hB_bdd : HasPhaseBoundedDerivs d 0 (phasePartialDeriv α₂ β₂ h) :=
    (hasPhaseBoundedDerivs_of_infty hh_sm hh_fin _).phasePartialDeriv_bdd α₂ β₂
  have hA_nu := hg_nu (α₁, β₁) (mem_phaseMultiIndices.mpr hs1)
  have hB_nu := hh_nu (α₂, β₂) (mem_phaseMultiIndices.mpr hs2)
  have hA_l2 := hg_nu.integrable_sq hd hγ₀ hγ₁ hb (hg_sm.of_infty) hs1
  have hB_l2 := hh_nu.integrable_sq hd hγ₀ hγ₁ hb (hh_sm.of_infty) hs2
  let CS : ℝ := max (torusSobolevConst d) 1
  have hCS_ge_one : 1 ≤ CS := le_max_right _ _
  have hCS_ge_tor : torusSobolevConst d ≤ CS := le_max_left _ _
  have hAl_le : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (phasePartialDeriv α₁ β₁ g q.1 q.2) ^ 2) ≤ CS * phaseNormSq d M₁ g :=
    (integral_sq_le_phaseNormSq hs1).trans
      (le_mul_of_one_le_left (phaseNormSq_nonneg d M₁ g) hCS_ge_one)
  have hBl_le : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (phasePartialDeriv α₂ β₂ h q.1 q.2) ^ 2) ≤ CS * phaseNormSq d M₂ h :=
    (integral_sq_le_phaseNormSq hs2).trans
      (le_mul_of_one_le_left (phaseNormSq_nonneg d M₂ h) hCS_ge_one)
  have hAn_le : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (phasePartialDeriv α₁ β₁ g q.1 q.2) ^ 2) ≤
      CS * phaseNuNormSq d γ b M₁ g :=
    (integral_nu_mul_sq_le_phaseNuNormSq hd hγ₀ hγ₁ hb hs1).trans
      (le_mul_of_one_le_left (phaseNuNormSq_nonneg hd hγ₀ hγ₁ hb M₁ g) hCS_ge_one)
  have hBn_le : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (phasePartialDeriv α₂ β₂ h q.1 q.2) ^ 2) ≤
      CS * phaseNuNormSq d γ b M₂ h :=
    (integral_nu_mul_sq_le_phaseNuNormSq hd hγ₀ hγ₁ hb hs2).trans
      (le_mul_of_one_le_left (phaseNuNormSq_nonneg hd hγ₀ hγ₁ hb M₂ h) hCS_ge_one)
  refine ⟨hA_bdd, hB_bdd, hA_l2, hB_l2, hA_nu, hB_nu, ?_⟩
  rcases hsobolev with hs1_sob | hs2_sob
  · left
    refine ⟨fun x ↦ ⟨?_, ?_⟩, hBl_le, hBn_le⟩
    · exact (integral_vel_sq_phasePartialDeriv_le_of_add hd (hg_sm.of_infty)
        (hg_nu.phaseMultiIndices_integrable_sq hd hγ₀ hγ₁ hb (hg_sm.of_infty))
        hs1_sob x).2.trans
        (mul_le_mul_of_nonneg_right hCS_ge_tor (phaseNormSq_nonneg d M₁ g))
    · exact (integral_nu_mul_sq_phasePartialDeriv_le_of_add hd hγ₀ hγ₁ hb
        (hg_sm.of_infty) hg_nu hs1_sob x).2.trans
        (mul_le_mul_of_nonneg_right hCS_ge_tor (phaseNuNormSq_nonneg hd hγ₀ hγ₁ hb M₁ g))
  · right
    refine ⟨fun x ↦ ⟨?_, ?_⟩, hAl_le, hAn_le⟩
    · exact (integral_vel_sq_phasePartialDeriv_le_of_add hd (hh_sm.of_infty)
        (hh_nu.phaseMultiIndices_integrable_sq hd hγ₀ hγ₁ hb (hh_sm.of_infty))
        hs2_sob x).2.trans
        (mul_le_mul_of_nonneg_right hCS_ge_tor (phaseNormSq_nonneg d M₂ h))
    · exact (integral_nu_mul_sq_phasePartialDeriv_le_of_add hd hγ₀ hγ₁ hb
        (hh_sm.of_infty) hh_nu hs2_sob x).2.trans
        (mul_le_mul_of_nonneg_right hCS_ge_tor (phaseNuNormSq_nonneg hd hγ₀ hγ₁ hb M₂ h))

lemma single_deriv_guoGammaWith_bound {d M₁ M₂ : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (K₀ : ℝ) (hK₀_nn : 0 ≤ K₀)
    (hvelK : ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
      ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
      ∀ {A' B' C' : EuclideanSpace ℝ (Fin d) → ℝ},
        guoNuMem d γ b A' → guoNuMem d γ b B' → guoNuMem d γ b C' →
        Integrable (fun v ↦ guoGammaWith d γ b θ A' B' v * C' v) volume ∧
        |∫ v, guoGammaWith d γ b θ A' B' v * C' v| ≤
          K₀ * max Mθ 0 *
            (Real.sqrt (∫ v, (A' v) ^ 2) * Real.sqrt (guoNuNormSq d γ b B') +
              Real.sqrt (guoNuNormSq d γ b A') * Real.sqrt (∫ v, (B' v) ^ 2)) *
            Real.sqrt (guoNuNormSq d γ b C'))
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_m : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    {g h C : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_sm : IsPhaseSmooth d ∞ g) (hg_fin : ∀ k : ℕ, phaseSobolevENorm k g < ⊤)
    (hg_nu : HasPhaseNuNorm d γ b M₁ g)
    (hh_sm : IsPhaseSmooth d ∞ h) (hh_fin : ∀ k : ℕ, phaseSobolevENorm k h < ⊤)
    (hh_nu : HasPhaseNuNorm d γ b M₂ h)
    (hC_m : Measurable (Function.uncurry C))
    (hC_nu : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2) (volume.prod volume))
    {α₁ β₁ α₂ β₂ : Fin d → ℕ}
    (hs1 : ∑ i, α₁ i + ∑ i, β₁ i ≤ M₁)
    (hs2 : ∑ i, α₂ i + ∑ i, β₂ i ≤ M₂)
    (hsobolev : d / 2 + 1 + ∑ i, α₁ i + ∑ i, β₁ i ≤ M₁ ∨
      d / 2 + 1 + ∑ i, α₂ i + ∑ i, β₂ i ≤ M₂) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoGammaWith d γ b θ
        (phasePartialDeriv α₁ β₁ g q.1) (phasePartialDeriv α₂ β₂ h q.1) q.2 *
        C q.1 q.2) (volume.prod volume) ∧
    |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoGammaWith d γ b θ
        (phasePartialDeriv α₁ β₁ g q.1) (phasePartialDeriv α₂ β₂ h q.1) q.2 *
        C q.1 q.2| ≤
      Real.sqrt 2 * max (torusSobolevConst d) 1 * K₀ * max Mθ 0 *
        (Real.sqrt (phaseNormSq d M₁ g) * Real.sqrt (phaseNuNormSq d γ b M₂ h) +
          Real.sqrt (phaseNuNormSq d γ b M₁ g) * Real.sqrt (phaseNormSq d M₂ h)) *
        Real.sqrt (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2) := by
  obtain ⟨hA_bdd, hB_bdd, hA_l2, hB_l2, hA_nu, hB_nu, hbd⟩ :=
    deriv_pair_data hd hγ₀ hγ₁ hb hg_sm hg_fin hg_nu hh_sm hh_fin hh_nu hs1 hs2 hsobolev
  obtain ⟨hInt, hBd⟩ := guoGammaWith_pair_asym_bound hd hγ₀ hγ₁ hb K₀ hK₀_nn hvelK
    hθ_m hθ_bd hA_bdd hB_bdd hA_l2 hB_l2 hA_nu hB_nu hC_m hC_nu hbd
  set CS : ℝ := max (torusSobolevConst d) 1
  have hCS_nn : 0 ≤ CS := le_trans zero_le_one (le_max_right _ _)
  have h1 : 0 ≤ CS * phaseNormSq d M₁ g := mul_nonneg hCS_nn (phaseNormSq_nonneg d M₁ g)
  have h2 : 0 ≤ CS * phaseNuNormSq d γ b M₂ h :=
    mul_nonneg hCS_nn (phaseNuNormSq_nonneg hd hγ₀ hγ₁ hb M₂ h)
  have h3 : 0 ≤ CS * phaseNuNormSq d γ b M₁ g :=
    mul_nonneg hCS_nn (phaseNuNormSq_nonneg hd hγ₀ hγ₁ hb M₁ g)
  have h4 : 0 ≤ CS * phaseNormSq d M₂ h := mul_nonneg hCS_nn (phaseNormSq_nonneg d M₂ h)
  have hsq : Real.sqrt CS * Real.sqrt CS = CS := Real.mul_self_sqrt hCS_nn
  rw [max_eq_left h1, max_eq_left h2, max_eq_left h3, max_eq_left h4,
    Real.sqrt_mul hCS_nn, Real.sqrt_mul hCS_nn, Real.sqrt_mul hCS_nn, Real.sqrt_mul hCS_nn] at hBd
  refine ⟨hInt, hBd.trans_eq ?_⟩
  have hring : Real.sqrt 2 * K₀ * max Mθ 0 *
      (Real.sqrt CS * Real.sqrt (phaseNormSq d M₁ g) *
          (Real.sqrt CS * Real.sqrt (phaseNuNormSq d γ b M₂ h)) +
        Real.sqrt CS * Real.sqrt (phaseNuNormSq d γ b M₁ g) *
          (Real.sqrt CS * Real.sqrt (phaseNormSq d M₂ h))) *
      Real.sqrt (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2) =
    Real.sqrt 2 * (Real.sqrt CS * Real.sqrt CS) * K₀ * max Mθ 0 *
      (Real.sqrt (phaseNormSq d M₁ g) * Real.sqrt (phaseNuNormSq d γ b M₂ h) +
        Real.sqrt (phaseNuNormSq d γ b M₁ g) * Real.sqrt (phaseNormSq d M₂ h)) *
      Real.sqrt (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2) := by ring
  rw [hring, hsq]

lemma single_deriv_phaseShift_diff_bound {d M₁ M₂ : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (K1 : ℝ) (hK1_nn : 0 ≤ K1)
    (hvel1 : ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
      ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
      ∀ {f₁ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable f₁ →
      ∀ {C₁ : ℝ}, (∀ w, |f₁ w| ≤ C₁ * qM d w) →
      ∀ {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
        {C' : EuclideanSpace ℝ (Fin d) → ℝ} (x : UnitAddTorus (Fin d)),
        guoNuMem d γ b (A x) → guoNuMem d γ b (B x) → guoNuMem d γ b C' →
        Integrable (fun v ↦ guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ
          (gainShiftA d) (gainShiftB d) f₁ A B x v * C' v) volume ∧
        |∫ v, guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ
          (gainShiftA d) (gainShiftB d) f₁ A B x v * C' v| ≤
          K1 * max Mθ 0 * max C₁ 0 *
            (Real.sqrt (∫ v, (A x v) ^ 2) * Real.sqrt (guoNuNormSq d γ b (B x)) +
              Real.sqrt (guoNuNormSq d γ b (A x)) * Real.sqrt (∫ v, (B x v) ^ 2)) *
            Real.sqrt (guoNuNormSq d γ b C'))
    (K2 : ℝ) (hK2_nn : 0 ≤ K2)
    (hvel2 : ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
      ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
      ∀ {f₁ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable f₁ →
      ∀ {C₁ : ℝ}, (∀ w, |f₁ w| ≤ C₁ * qM d w) →
      ∀ {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
        {C' : EuclideanSpace ℝ (Fin d) → ℝ} (x : UnitAddTorus (Fin d)),
        guoNuMem d γ b (A x) → guoNuMem d γ b (B x) → guoNuMem d γ b C' →
        Integrable (fun v ↦ guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ
          (lossShiftA d) (lossShiftB d) f₁ A B x v * C' v) volume ∧
        |∫ v, guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ
          (lossShiftA d) (lossShiftB d) f₁ A B x v * C' v| ≤
          K2 * max Mθ 0 * max C₁ 0 *
            (Real.sqrt (∫ v, (A x v) ^ 2) * Real.sqrt (guoNuNormSq d γ b (B x)) +
              Real.sqrt (guoNuNormSq d γ b (A x)) * Real.sqrt (∫ v, (B x v) ^ 2)) *
            Real.sqrt (guoNuNormSq d γ b C'))
    (δ : Fin d → ℕ)
    {C₁ : ℝ}
    (hf1_bd : ∀ w,
      |velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)) w| ≤ C₁ * qM d w)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_m : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    {g h C : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_sm : IsPhaseSmooth d ∞ g) (hg_fin : ∀ k : ℕ, phaseSobolevENorm k g < ⊤)
    (hg_nu : HasPhaseNuNorm d γ b M₁ g)
    (hh_sm : IsPhaseSmooth d ∞ h) (hh_fin : ∀ k : ℕ, phaseSobolevENorm k h < ⊤)
    (hh_nu : HasPhaseNuNorm d γ b M₂ h)
    (hC_m : Measurable (Function.uncurry C))
    (hC_nu : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2) (volume.prod volume))
    {α₁ β₁ α₂ β₂ : Fin d → ℕ}
    (hs1 : ∑ i, α₁ i + ∑ i, β₁ i ≤ M₁)
    (hs2 : ∑ i, α₂ i + ∑ i, β₂ i ≤ M₂)
    (hsobolev : d / 2 + 1 + ∑ i, α₁ i + ∑ i, β₁ i ≤ M₁ ∨
      d / 2 + 1 + ∑ i, α₂ i + ∑ i, β₂ i ≤ M₂) :
    let f₁ := velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w))
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d) f₁
          (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2 -
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d) f₁
          (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2) * C q.1 q.2)
      (volume.prod volume) ∧
    |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d) f₁
          (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2 -
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d) f₁
          (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2) *
        C q.1 q.2| ≤
      Real.sqrt 2 * max (torusSobolevConst d) 1 * (K1 + K2) * max C₁ 0 * max Mθ 0 *
        (Real.sqrt (phaseNormSq d M₁ g) * Real.sqrt (phaseNuNormSq d γ b M₂ h) +
          Real.sqrt (phaseNuNormSq d γ b M₁ g) * Real.sqrt (phaseNormSq d M₂ h)) *
        Real.sqrt (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2) := by
  have hf1_qm := (hasQMDecay_sqrt_standardMaxwellian d).velOnlyMultiDeriv δ
  obtain ⟨hA_bdd, hB_bdd, hA_l2, hB_l2, hA_nu, hB_nu, hbd⟩ :=
    deriv_pair_data hd hγ₀ hγ₁ hb hg_sm hg_fin hg_nu hh_sm hh_fin hh_nu hs1 hs2 hsobolev
  obtain ⟨hI1, hB1⟩ := phaseShift_pair_asym_bound hd hγ₀ hγ₁ hb (Or.inl ⟨rfl, rfl⟩)
    K1 hK1_nn hvel1 hθ_m hθ_bd hf1_qm hf1_bd hA_bdd hB_bdd hA_l2 hB_l2 hA_nu hB_nu
    hC_m hC_nu hbd
  obtain ⟨hI2, hB2⟩ := phaseShift_pair_asym_bound hd hγ₀ hγ₁ hb (Or.inr ⟨rfl, rfl⟩)
    K2 hK2_nn hvel2 hθ_m hθ_bd hf1_qm hf1_bd hA_bdd hB_bdd hA_l2 hB_l2 hA_nu hB_nu
    hC_m hC_nu hbd
  have hsub_eq : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d)
          (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2 -
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d)
          (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2) *
        C q.1 q.2) =
      fun q ↦
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d)
          (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2 * C q.1 q.2 -
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d)
          (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2 *
        C q.1 q.2 := by
    ext q; ring
  dsimp only
  rw [hsub_eq]
  refine ⟨hI1.sub hI2, ?_⟩
  let G1 : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d)
      (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
      (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2 * C q.1 q.2
  let G2 : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d)
      (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
      (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2 * C q.1 q.2
  have hsub_int : (∫ q, G1 q - G2 q) = (∫ q, G1 q) - ∫ q, G2 q := integral_sub hI1 hI2
  change |∫ q, G1 q - G2 q| ≤ _
  rw [hsub_int]
  set CS : ℝ := max (torusSobolevConst d) 1
  have hCS_nn : 0 ≤ CS := le_trans zero_le_one (le_max_right _ _)
  have h1 : 0 ≤ CS * phaseNormSq d M₁ g :=
    mul_nonneg hCS_nn (phaseNormSq_nonneg d M₁ g)
  have h2 : 0 ≤ CS * phaseNuNormSq d γ b M₂ h :=
    mul_nonneg hCS_nn (phaseNuNormSq_nonneg hd hγ₀ hγ₁ hb M₂ h)
  have h3 : 0 ≤ CS * phaseNuNormSq d γ b M₁ g :=
    mul_nonneg hCS_nn (phaseNuNormSq_nonneg hd hγ₀ hγ₁ hb M₁ g)
  have h4 : 0 ≤ CS * phaseNormSq d M₂ h :=
    mul_nonneg hCS_nn (phaseNormSq_nonneg d M₂ h)
  change |∫ v, G1 v| ≤ _ at hB1
  change |∫ v, G2 v| ≤ _ at hB2
  rw [max_eq_left h1, max_eq_left h2, max_eq_left h3, max_eq_left h4,
    Real.sqrt_mul hCS_nn, Real.sqrt_mul hCS_nn, Real.sqrt_mul hCS_nn,
    Real.sqrt_mul hCS_nn] at hB1 hB2
  set sg : ℝ := Real.sqrt (phaseNormSq d M₁ g)
  set nuh : ℝ := Real.sqrt (phaseNuNormSq d γ b M₂ h)
  set nug : ℝ := Real.sqrt (phaseNuNormSq d γ b M₁ g)
  set sh : ℝ := Real.sqrt (phaseNormSq d M₂ h)
  set ic : ℝ := Real.sqrt (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
    guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2)
  have hsq : Real.sqrt CS * Real.sqrt CS = CS := Real.mul_self_sqrt hCS_nn
  have hring : Real.sqrt 2 * K1 * max Mθ 0 * max C₁ 0 *
        (Real.sqrt CS * sg * (Real.sqrt CS * nuh) + Real.sqrt CS * nug * (Real.sqrt CS * sh)) *
        ic +
      Real.sqrt 2 * K2 * max Mθ 0 * max C₁ 0 *
        (Real.sqrt CS * sg * (Real.sqrt CS * nuh) + Real.sqrt CS * nug * (Real.sqrt CS * sh)) *
        ic =
      Real.sqrt 2 * (Real.sqrt CS * Real.sqrt CS) * (K1 + K2) * max C₁ 0 * max Mθ 0 *
        (sg * nuh + nug * sh) * ic := by ring
  refine (abs_sub _ _).trans ((add_le_add hB1 hB2).trans_eq ?_)
  rw [hring, hsq]

/-- Parameters for trilinear `guoGammaWith` phase-space bounds. -/
structure PhaseTrilinParams (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) where
  /-- Angular cutoff weight function. -/
  θ : EuclideanSpace ℝ (Fin d) → ℝ
  hθ_m : Measurable θ
  /-- Pointwise upper bound on `|θ|`. -/
  Mθ : ℝ
  hθ_bd : ∀ w, |θ w| ≤ Mθ
  /-- First phase-space input function. -/
  g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ
  hg_sm : IsPhaseSmooth d ∞ g
  hg_fin : ∀ k : ℕ, phaseSobolevENorm k g < ⊤
  /-- Second phase-space input function. -/
  h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ
  hh_sm : IsPhaseSmooth d ∞ h
  hh_fin : ∀ k : ℕ, phaseSobolevENorm k h < ⊤
  /-- Third (test) phase-space input function. -/
  C : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ
  hC_m : Measurable (Function.uncurry C)
  hC_nu : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2) (volume.prod volume)

lemma phasePartialDeriv_guoGammaWith_H_N_single {d N : ℕ} (hd : 2 ≤ d)
    (hN : d + 2 ≤ N) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (α β : Fin d → ℕ) (hαβ : ∑ i, α i + ∑ i, β i ≤ N) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
        ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
        ∀ {g h C : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPhaseSmooth d ∞ g → (∀ k : ℕ, phaseSobolevENorm k g < ⊤) →
          HasPhaseNuNorm d γ b N g →
          IsPhaseSmooth d ∞ h → (∀ k : ℕ, phaseSobolevENorm k h < ⊤) →
          HasPhaseNuNorm d γ b N h →
          Measurable (Function.uncurry C) →
          Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2) (volume.prod volume) →
          Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            phasePartialDeriv α β (fun y w ↦ guoGammaWith d γ b θ (g y) (h y) w) q.1 q.2 *
              C q.1 q.2) (volume.prod volume) ∧
          |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            phasePartialDeriv α β (fun y w ↦ guoGammaWith d γ b θ (g y) (h y) w) q.1 q.2 *
              C q.1 q.2| ≤
            K * max Mθ 0 *
              (Real.sqrt (phaseNormSq d N g) * Real.sqrt (phaseNuNormSq d γ b N h) +
                Real.sqrt (phaseNuNormSq d γ b N g) * Real.sqrt (phaseNormSq d N h)) *
              Real.sqrt (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2) := by
  obtain ⟨Kg, hKg_nn, hvelG⟩ := exists_vel_guoGammaWith_asym_bilinear_const hd hγ₀ hγ₁ hb
  obtain ⟨K1, hK1_nn, hvel1⟩ := exists_vel_gain_asym_bilinear_const hd hγ₀ hγ₁ hb
  obtain ⟨K2, hK2_nn, hvel2⟩ := exists_vel_loss_asym_bilinear_const hd hγ₀ hγ₁ hb
  by_cases hm0 : ∑ i, α i + ∑ i, β i = 0
  · have hα0 : α = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ i, α i = 0)) i (Finset.mem_univ i)
    have hβ0 : β = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ i, β i = 0)) i (Finset.mem_univ i)
    subst hα0; subst hβ0
    refine ⟨Real.sqrt 2 * max (torusSobolevConst d) 1 * Kg,
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (le_trans zero_le_one (le_max_right _ _))) hKg_nn,
      fun {θ} hθ_m {Mθ} hθ_bd {g h C} hg_sm hg_fin hg_nu hh_sm hh_fin hh_nu hC_m hC_nu ↦ ?_⟩
    have heq : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        phasePartialDeriv 0 0 (fun y w ↦ guoGammaWith d γ b θ (g y) (h y) w) q.1 q.2 *
          C q.1 q.2) =
        fun q ↦ guoGammaWith d γ b θ (phasePartialDeriv 0 0 g q.1) (phasePartialDeriv 0 0 h q.1)
          q.2 * C q.1 q.2 := by
      ext q; simp only [phasePartialDeriv_zero_zero]
    rw [heq]
    exact single_deriv_guoGammaWith_bound hd hγ₀ hγ₁ hb Kg hKg_nn
      (fun {_} hm {_} hb' ↦ hvelG hm hb')
      hθ_m hθ_bd hg_sm hg_fin hg_nu hh_sm hh_fin hh_nu hC_m hC_nu
      (α₁ := 0) (β₁ := 0) (α₂ := 0) (β₂ := 0)
      (by simp) (by simp) (Or.inl (by simp; omega))
  · have hm : 1 ≤ ∑ i, α i + ∑ i, β i := Nat.pos_of_ne_zero hm0
    obtain ⟨L, hL_prop, hL_eq⟩ := exists_phasePartialDeriv_guoGammaWith α β hm
    let P := { p : PhaseTrilinParams d γ b //
      HasPhaseNuNorm d γ b N p.g ∧ HasPhaseNuNorm d γ b N p.h }
    let R : P → ℝ := fun p ↦
      max p.1.Mθ 0 *
        (Real.sqrt (phaseNormSq d N p.1.g) * Real.sqrt (phaseNuNormSq d γ b N p.1.h) +
          Real.sqrt (phaseNuNormSq d γ b N p.1.g) * Real.sqrt (phaseNormSq d N p.1.h)) *
        Real.sqrt (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (p.1.C q.1 q.2) ^ 2)
    let fL : P → ((Fin d → ℕ) ×
        ((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))) →
        (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun p t q ↦
        (guoGammaPhaseShiftOp d γ (symCutoffProfile b) p.1.θ (gainShiftA d) (gainShiftB d)
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv t.2.1.1 t.2.1.2 p.1.g)
            (phasePartialDeriv t.2.2.1 t.2.2.2 p.1.h) q.1 q.2 -
          guoGammaPhaseShiftOp d γ (symCutoffProfile b) p.1.θ (lossShiftA d) (lossShiftB d)
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv t.2.1.1 t.2.1.2 p.1.g)
            (phasePartialDeriv t.2.2.1 t.2.2.2 p.1.h) q.1 q.2) * p.1.C q.1 q.2
    let fR : P → ((Fin d → ℕ) ×
        ((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))) →
        (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun p t q ↦
        (guoGammaPhaseShiftOp d γ (symCutoffProfile b) p.1.θ (gainShiftA d) (gainShiftB d)
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv t.2.1.1 t.2.1.2 p.1.h)
            (phasePartialDeriv t.2.2.1 t.2.2.2 p.1.g) q.1 q.2 -
          guoGammaPhaseShiftOp d γ (symCutoffProfile b) p.1.θ (lossShiftA d) (lossShiftB d)
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv t.2.1.1 t.2.1.2 p.1.h)
            (phasePartialDeriv t.2.2.1 t.2.2.2 p.1.g) q.1 q.2) * p.1.C q.1 q.2
    have hL_term : ∀ t ∈ L, ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ p : P, True →
        Integrable (fL p t) (volume.prod volume) ∧ |∫ q, fL p t q| ≤ Kt * R p := by
      intro t ht
      rcases hL_prop t ht with ⟨ht1, ht2, _, _⟩
      have hs1 : ∑ i, t.2.1.1 i + ∑ i, t.2.1.2 i ≤ N := by
        have ha : t.2.1.1 ≤ α := ht1 ▸ fun i ↦ Nat.le_add_right _ _
        have hb' : t.2.1.2 ≤ β := fun i ↦ by have := congrFun ht2 i; dsimp at this ⊢; omega
        exact (Nat.add_le_add (Finset.sum_le_sum fun i _ ↦ ha i)
          (Finset.sum_le_sum fun i _ ↦ hb' i)).trans hαβ
      have hs2 : ∑ i, t.2.2.1 i + ∑ i, t.2.2.2 i ≤ N := by
        have ha : t.2.2.1 ≤ α := ht1 ▸ fun i ↦ Nat.le_add_left _ _
        have hb' : t.2.2.2 ≤ β := fun i ↦ by have := congrFun ht2 i; dsimp at this ⊢; omega
        exact (Nat.add_le_add (Finset.sum_le_sum fun i _ ↦ ha i)
          (Finset.sum_le_sum fun i _ ↦ hb' i)).trans hαβ
      have hsum12 : (∑ i, t.2.1.1 i + ∑ i, t.2.1.2 i) +
          (∑ i, t.2.2.1 i + ∑ i, t.2.2.2 i) ≤ N := by
        have ha : ∑ i, t.2.1.1 i + ∑ i, t.2.2.1 i = ∑ i, α i := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ congrFun ht1 i
        have hb' : ∑ i, t.2.1.2 i + ∑ i, t.2.2.2 i ≤ ∑ i, β i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun i _ ↦ by
            have := congrFun ht2 i; dsimp at this ⊢; omega
        omega
      have hsob : d / 2 + 1 + ∑ i, t.2.1.1 i + ∑ i, t.2.1.2 i ≤ N ∨
          d / 2 + 1 + ∑ i, t.2.2.1 i + ∑ i, t.2.2.2 i ≤ N := by
        have hm' := sobolev_add_min_le_N hN hsum12; omega
      have hf1_qm := (hasQMDecay_sqrt_standardMaxwellian d).velOnlyMultiDeriv t.1
      obtain ⟨C₁, _, hC₁⟩ := hf1_qm.2 0
      have hf1_bd : ∀ w,
          |velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)) w| ≤
            C₁ * qM d w :=
        fun w ↦ by simpa [velOnlyMultiDeriv_zero] using hC₁ w
      refine ⟨Real.sqrt 2 * max (torusSobolevConst d) 1 * (K1 + K2) * max C₁ 0,
        mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
          (le_trans zero_le_one (le_max_right _ _))) (add_nonneg hK1_nn hK2_nn)) (le_max_right _ _),
        fun p _ ↦ ?_⟩
      obtain ⟨hI, hB⟩ := single_deriv_phaseShift_diff_bound hd hγ₀ hγ₁ hb
        K1 hK1_nn (fun {_} h1 {_} h2 {_} h3 {_} h4 ↦ hvel1 h1 h2 h3 h4)
        K2 hK2_nn (fun {_} h1 {_} h2 {_} h3 {_} h4 ↦ hvel2 h1 h2 h3 h4)
        t.1 hf1_bd p.1.hθ_m p.1.hθ_bd p.1.hg_sm p.1.hg_fin p.2.1 p.1.hh_sm p.1.hh_fin p.2.2
        p.1.hC_m p.1.hC_nu hs1 hs2 hsob
      exact ⟨hI, hB.trans_eq (by dsimp only [R]; ring)⟩
    have hR_term : ∀ t ∈ L, ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ p : P, True →
        Integrable (fR p t) (volume.prod volume) ∧ |∫ q, fR p t q| ≤ Kt * R p := by
      intro t ht
      obtain ⟨Kt, hKt_nn, hKt⟩ := hL_term t ht
      refine ⟨Kt, hKt_nn, fun p _ ↦ ?_⟩
      let p' : P := ⟨⟨p.1.θ, p.1.hθ_m, p.1.Mθ, p.1.hθ_bd, p.1.h, p.1.hh_sm, p.1.hh_fin,
        p.1.g, p.1.hg_sm, p.1.hg_fin, p.1.C, p.1.hC_m, p.1.hC_nu⟩, p.2.2, p.2.1⟩
      obtain ⟨hI, hB⟩ := hKt p' trivial
      refine ⟨hI, hB.trans_eq ?_⟩
      dsimp only [R, p']; ring
    obtain ⟨KL, hKL_nn, hKL⟩ := list_forall_bound_sum (fun _ _ ↦ True) fL R L hL_term
    obtain ⟨KR, hKR_nn, hKR⟩ := list_forall_bound_sum (fun _ _ ↦ True) fR R L hR_term
    let K : ℝ := 2 * (Real.sqrt 2 * max (torusSobolevConst d) 1 * Kg) + (1 / 2 : ℝ) * (KL + KR)
    have hK_nn : 0 ≤ K := add_nonneg
      (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (le_trans zero_le_one (le_max_right _ _))) hKg_nn))
      (mul_nonneg (by norm_num) (add_nonneg hKL_nn hKR_nn))
    refine ⟨K, hK_nn,
      fun {θ} hθ_m {Mθ} hθ_bd {g h C} hg_sm hg_fin hg_nu hh_sm hh_fin hh_nu hC_m hC_nu ↦ ?_⟩
    let p : P := ⟨⟨θ, hθ_m, Mθ, hθ_bd, g, hg_sm, hg_fin,
      h, hh_sm, hh_fin, C, hC_m, hC_nu⟩,
      hg_nu, hh_nu⟩
    have hg_bdd := hasPhaseBoundedDerivs_of_infty hg_sm hg_fin (2 * (∑ i, α i + ∑ i, β i + 1))
    have hh_bdd := hasPhaseBoundedDerivs_of_infty hh_sm hh_fin (2 * (∑ i, α i + ∑ i, β i + 1))
    obtain ⟨hI1, hB1⟩ := single_deriv_guoGammaWith_bound hd hγ₀ hγ₁ hb Kg hKg_nn
      (fun {_} hm {_} hb' ↦ hvelG hm hb') hθ_m hθ_bd hg_sm hg_fin hg_nu
      hh_sm hh_fin hh_nu hC_m hC_nu
      (α₁ := α) (β₁ := β) (α₂ := 0) (β₂ := 0)
      hαβ (by simp) (Or.inr (by simp; omega))
    obtain ⟨hI2, hB2⟩ := single_deriv_guoGammaWith_bound hd hγ₀ hγ₁ hb Kg hKg_nn
      (fun {_} hm {_} hb' ↦ hvelG hm hb') hθ_m hθ_bd hg_sm hg_fin hg_nu
      hh_sm hh_fin hh_nu hC_m hC_nu
      (α₁ := 0) (β₁ := 0) (α₂ := α) (β₂ := β)
      (by simp) hαβ (Or.inl (by simp; omega))
    simp only [phasePartialDeriv_zero_zero] at hI1 hB1 hI2 hB2
    obtain ⟨hIL, hBL⟩ := hKL p fun _ _ ↦ trivial
    obtain ⟨hIR, hBR⟩ := hKR p fun _ _ ↦ trivial
    have hpt : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        phasePartialDeriv α β (fun y w ↦ guoGammaWith d γ b θ (g y) (h y) w) q.1 q.2 *
          C q.1 q.2) =
        fun q ↦
          (guoGammaWith d γ b θ (phasePartialDeriv α β g q.1) (h q.1) q.2 * C q.1 q.2 +
          guoGammaWith d γ b θ (g q.1) (phasePartialDeriv α β h q.1) q.2 * C q.1 q.2) +
          (1 / 2 : ℝ) * ((L.map fun t ↦ fL p t q).sum + (L.map fun t ↦ fR p t q).sum) := by
      ext q
      rw [hL_eq hd hγ₀ hγ₁ hb hθ_m hθ_bd hg_bdd hh_bdd q.1 q.2]
      simp only [fL, fR, p, List.sum_map_mul_right]
      ring
    rw [hpt]
    have hI_12 : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoGammaWith d γ b θ (phasePartialDeriv α β g q.1) (h q.1) q.2 * C q.1 q.2 +
        guoGammaWith d γ b θ (g q.1) (phasePartialDeriv α β h q.1) q.2 * C q.1 q.2)
        (volume.prod volume) := hI1.add hI2
    have hI_LR : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 / 2 : ℝ) * ((L.map fun t ↦ fL p t q).sum + (L.map fun t ↦ fR p t q).sum))
        (volume.prod volume) := (hIL.add hIR).const_mul (1 / 2 : ℝ)
    refine ⟨hI_12.add hI_LR, ?_⟩
    have hint_eq1 := integral_add hI_12 hI_LR
    have hint_eq2 := integral_add hI1 hI2
    have hint_eq3 := integral_const_mul (μ := volume.prod volume) (1 / 2 : ℝ)
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (L.map fun t ↦ fL p t q).sum + (L.map fun t ↦ fR p t q).sum)
    have hint_eq4 := integral_add hIL hIR
    rw [← Measure.volume_eq_prod] at hint_eq1 hint_eq2 hint_eq3 hint_eq4 hBL hBR
    rw [hint_eq1, hint_eq2, hint_eq3, hint_eq4]
    have htri : |((∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoGammaWith d γ b θ (phasePartialDeriv α β g q.1) (h q.1) q.2 * C q.1 q.2) +
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoGammaWith d γ b θ (g q.1) (phasePartialDeriv α β h q.1) q.2 * C q.1 q.2)) +
        (1 / 2 : ℝ) * ((∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (L.map fun t ↦ fL p t q).sum) +
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (L.map fun t ↦ fR p t q).sum)| ≤
        (|∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoGammaWith d γ b θ (phasePartialDeriv α β g q.1) (h q.1) q.2 * C q.1 q.2| +
          |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoGammaWith d γ b θ (g q.1) (phasePartialDeriv α β h q.1) q.2 * C q.1 q.2|) +
        (1 / 2 : ℝ) * (|∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (L.map fun t ↦ fL p t q).sum| +
          |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (L.map fun t ↦ fR p t q).sum|) := by
      refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) ?_)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    refine htri.trans ((add_le_add (add_le_add hB1 hB2)
      (mul_le_mul_of_nonneg_left (add_le_add hBL hBR) (by norm_num))).trans_eq ?_)
    set CS : ℝ := max (torusSobolevConst d) 1
    set M : ℝ := max Mθ 0
    set S : ℝ := Real.sqrt (phaseNormSq d N g) * Real.sqrt (phaseNuNormSq d γ b N h) +
      Real.sqrt (phaseNuNormSq d γ b N g) * Real.sqrt (phaseNormSq d N h)
    set IC : ℝ := Real.sqrt (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2)
    change (Real.sqrt 2 * CS * Kg * M * S * IC + Real.sqrt 2 * CS * Kg * M * S * IC) +
        (1 / 2 : ℝ) * (KL * (M * S * IC) + KR * (M * S * IC)) =
      (2 * (Real.sqrt 2 * CS * Kg) + (1 / 2 : ℝ) * (KL + KR)) * M * S * IC
    ring

theorem exists_phase_guoGammaWith_H_N_const {d N : ℕ} (hd : 2 ≤ d) (hN : d + 2 ≤ N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
        ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
        ∀ {g h C : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPhaseSmooth d ∞ g → (∀ k : ℕ, phaseSobolevENorm k g < ⊤) →
          HasPhaseNuNorm d γ b N g →
          IsPhaseSmooth d ∞ h → (∀ k : ℕ, phaseSobolevENorm k h < ⊤) →
          HasPhaseNuNorm d γ b N h →
          IsPhaseSmooth d N C → HasPhaseNuNorm d γ b N C →
          (∀ p ∈ phaseMultiIndices d N,
            Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              phasePartialDeriv p.1 p.2 (fun y w ↦ guoGammaWith d γ b θ (g y) (h y) w) q.1 q.2 *
                phasePartialDeriv p.1 p.2 C q.1 q.2) (volume.prod volume)) ∧
          ∑ p ∈ phaseMultiIndices d N,
            |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              phasePartialDeriv p.1 p.2 (fun y w ↦ guoGammaWith d γ b θ (g y) (h y) w) q.1 q.2 *
                phasePartialDeriv p.1 p.2 C q.1 q.2| ≤
            K * max Mθ 0 *
              (Real.sqrt (phaseNormSq d N g) * Real.sqrt (phaseNuNormSq d γ b N h) +
                Real.sqrt (phaseNuNormSq d γ b N g) * Real.sqrt (phaseNormSq d N h)) *
              Real.sqrt (phaseNuNormSq d γ b N C) := by
  have hp_bd : ∀ p : { q : (Fin d → ℕ) × (Fin d → ℕ) // q ∈ phaseMultiIndices d N },
      ∃ Kp : ℝ, 0 ≤ Kp ∧
        ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
        ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
        ∀ {g h C : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPhaseSmooth d ∞ g → (∀ k : ℕ, phaseSobolevENorm k g < ⊤) →
          HasPhaseNuNorm d γ b N g →
          IsPhaseSmooth d ∞ h → (∀ k : ℕ, phaseSobolevENorm k h < ⊤) →
          HasPhaseNuNorm d γ b N h →
          Measurable (Function.uncurry C) →
          Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2) (volume.prod volume) →
          Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            phasePartialDeriv p.1.1 p.1.2
              (fun y w ↦ guoGammaWith d γ b θ (g y) (h y) w) q.1 q.2 *
              C q.1 q.2) (volume.prod volume) ∧
          |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            phasePartialDeriv p.1.1 p.1.2
              (fun y w ↦ guoGammaWith d γ b θ (g y) (h y) w) q.1 q.2 *
              C q.1 q.2| ≤
            Kp * max Mθ 0 *
              (Real.sqrt (phaseNormSq d N g) * Real.sqrt (phaseNuNormSq d γ b N h) +
                Real.sqrt (phaseNuNormSq d γ b N g) * Real.sqrt (phaseNormSq d N h)) *
              Real.sqrt (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2) :=
    fun p ↦ phasePartialDeriv_guoGammaWith_H_N_single hd hN hγ₀ hγ₁ hb p.1.1 p.1.2
      (mem_phaseMultiIndices.mp p.2)
  classical
  choose Kp hKp_nn hKp_bd using hp_bd
  let Kmax : ℝ :=
    ∑ p : { q : (Fin d → ℕ) × (Fin d → ℕ) // q ∈ phaseMultiIndices d N }, Kp p
  let K : ℝ := Kmax * Real.sqrt ((phaseMultiIndices d N).card : ℝ)
  have hKmax_nn : 0 ≤ Kmax := Finset.sum_nonneg fun p _ ↦ hKp_nn p
  refine ⟨K, mul_nonneg hKmax_nn (Real.sqrt_nonneg _),
    fun {θ} hθ_m {Mθ} hθ_bd {g h C} hg_sm hg_fin hg_nu hh_sm hh_fin hh_nu hC_sm hC_nu ↦ ?_⟩
  have hC_m : ∀ p ∈ phaseMultiIndices d N,
      Measurable (Function.uncurry (phasePartialDeriv p.1 p.2 C)) := fun p hp ↦ by
    have hord := mem_phaseMultiIndices.mp hp
    have hsm := IsPhaseSmooth.phasePartialDeriv_smooth p.1 p.2
      (hC_sm.of_le (by exact_mod_cast (by omega : 0 + ∑ i, p.1 i + ∑ i, p.2 i ≤ N)))
    exact hsm.continuous.measurable
  refine ⟨fun p hp ↦ (hKp_bd ⟨p, hp⟩ hθ_m hθ_bd hg_sm hg_fin hg_nu hh_sm hh_fin hh_nu
    (hC_m p hp) (hC_nu p hp)).1, ?_⟩
  let A_f : ℝ := max Mθ 0 *
    (Real.sqrt (phaseNormSq d N g) * Real.sqrt (phaseNuNormSq d γ b N h) +
      Real.sqrt (phaseNuNormSq d γ b N g) * Real.sqrt (phaseNormSq d N h))
  have hA_nn : 0 ≤ A_f := mul_nonneg (le_max_right _ _)
    (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  let cν : (Fin d → ℕ) × (Fin d → ℕ) → ℝ := fun p ↦
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 C q.1 q.2) ^ 2
  have hcν_le : ∀ p ∈ phaseMultiIndices d N, Real.sqrt (cν p) ≤
      Real.sqrt (phaseNuNormSq d γ b N C) := fun p hp ↦
    Real.sqrt_le_sqrt (integral_nu_mul_sq_le_phaseNuNormSq hd hγ₀ hγ₁ hb
      ((mem_phaseMultiIndices (d := d) (N := N)).mp hp))
  have hterm : ∀ p : { q : (Fin d → ℕ) × (Fin d → ℕ) // q ∈ phaseMultiIndices d N },
      |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        phasePartialDeriv p.1.1 p.1.2 (fun y w ↦ guoGammaWith d γ b θ (g y) (h y) w) q.1 q.2 *
          phasePartialDeriv p.1.1 p.1.2 C q.1 q.2| ≤
        Kp p * A_f * Real.sqrt (phaseNuNormSq d γ b N C) := fun p ↦ by
    have hb1 := (hKp_bd p hθ_m hθ_bd hg_sm hg_fin hg_nu hh_sm hh_fin hh_nu
      (hC_m p.1 p.2) (hC_nu p.1 p.2)).2
    have h2 : Kp p * A_f * Real.sqrt (cν p.1) ≤
        Kp p * A_f * Real.sqrt (phaseNuNormSq d γ b N C) :=
      mul_le_mul_of_nonneg_left (hcν_le p.1 p.2) (mul_nonneg (hKp_nn p) hA_nn)
    exact hb1.trans (le_trans (le_of_eq (by dsimp only [A_f, cν]; ring)) h2)
  have hsum_attach : (∑ p ∈ phaseMultiIndices d N,
      |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        phasePartialDeriv p.1 p.2 (fun y w ↦ guoGammaWith d γ b θ (g y) (h y) w) q.1 q.2 *
          phasePartialDeriv p.1 p.2 C q.1 q.2|) =
      ∑ p : { q : (Fin d → ℕ) × (Fin d → ℕ) // q ∈ phaseMultiIndices d N },
        |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          phasePartialDeriv p.1.1 p.1.2 (fun y w ↦ guoGammaWith d γ b θ (g y) (h y) w) q.1 q.2 *
            phasePartialDeriv p.1.1 p.1.2 C q.1 q.2| :=
    (Finset.sum_coe_sort (phaseMultiIndices d N) _).symm
  rw [hsum_attach]
  refine (Finset.sum_le_sum fun p _ ↦ hterm p).trans ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hsqrt_ge : 1 ≤ Real.sqrt ((phaseMultiIndices d N).card : ℝ) := Real.one_le_sqrt.mpr <| by
    exact_mod_cast Finset.card_pos.mpr
      ⟨((0 : Fin d → ℕ), (0 : Fin d → ℕ)), mem_phaseMultiIndices.mpr (by simp)⟩
  calc Kmax * A_f * Real.sqrt (phaseNuNormSq d γ b N C)
      ≤ (Kmax * Real.sqrt ((phaseMultiIndices d N).card : ℝ)) * A_f *
          Real.sqrt (phaseNuNormSq d γ b N C) := by
        gcongr; exact le_mul_of_one_le_right hKmax_nn hsqrt_ge
    _ = _ := by dsimp only [K, A_f]; ring

theorem exists_phase_guoGamma_H_N_const {d N : ℕ} (hd : 2 ≤ d) (hN : d + 2 ≤ N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {g h C : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPhaseSmooth d ∞ g → (∀ k : ℕ, phaseSobolevENorm k g < ⊤) →
        HasPhaseNuNorm d γ b N g →
        IsPhaseSmooth d ∞ h → (∀ k : ℕ, phaseSobolevENorm k h < ⊤) →
        HasPhaseNuNorm d γ b N h →
        IsPhaseSmooth d N C → HasPhaseNuNorm d γ b N C →
        (∀ p ∈ phaseMultiIndices d N,
          Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            phasePartialDeriv p.1 p.2 (fun y w ↦ guoGamma d γ b (g y) (h y) w) q.1 q.2 *
              phasePartialDeriv p.1 p.2 C q.1 q.2) (volume.prod volume)) ∧
        ∑ p ∈ phaseMultiIndices d N,
          |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            phasePartialDeriv p.1 p.2 (fun y w ↦ guoGamma d γ b (g y) (h y) w) q.1 q.2 *
              phasePartialDeriv p.1 p.2 C q.1 q.2| ≤
          K * (Real.sqrt (phaseNormSq d N g) * Real.sqrt (phaseNuNormSq d γ b N h) +
            Real.sqrt (phaseNuNormSq d γ b N g) * Real.sqrt (phaseNormSq d N h)) *
            Real.sqrt (phaseNuNormSq d γ b N C) := by
  obtain ⟨K, hK_nn, hbd⟩ := exists_phase_guoGammaWith_H_N_const hd hN hγ₀ hγ₁ hb
  refine ⟨K, hK_nn, fun {g h C} hg_sm hg_fin hg_nu hh_sm hh_fin hh_nu hC_sm hC_nu ↦ ?_⟩
  obtain ⟨hInt, hBd⟩ := hbd (θ := fun _ ↦ (1 : ℝ)) measurable_const (Mθ := 1)
    (fun _ ↦ by norm_num) hg_sm hg_fin hg_nu hh_sm hh_fin hh_nu hC_sm hC_nu
  have heq : (fun y w ↦ guoGamma d γ b (g y) (h y) w) =
      fun y w ↦ guoGammaWith d γ b (fun _ ↦ 1) (g y) (h y) w := by
    ext y w; rw [guoGammaWith_one]
  rw [heq]; exact ⟨hInt, by simpa [max_eq_left zero_le_one] using hBd⟩

end PhaseTrilinearAndTame

end MeasureTheory
