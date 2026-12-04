module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoShift

/-!
# Coercive Velocity-Derivative Estimates for the Linearized Boltzmann Operator

1. Multi-index velocity differentiation of `guoKSplit` and `guoLinearL` using
   list-indexed lower-order remainders.
2. Guo's velocity-derivative coercivity inequality: for $\lvert \beta \rvert \ge 1$,
   $$\int_{\mathbb{R}^d} \partial_v^\beta (L g)(v) \, \partial_v^\beta g(v)\, dv \ge
   \frac{1}{2} \lVert \partial_v^\beta g \rVert_\nu^2 -
   C_\beta \sum_{\lvert \alpha \rvert < \lvert \beta \rvert}
   \lVert \partial_v^\alpha g \rVert_\nu^2,$$
   alongside the $\beta = 0$ spectral gap from `exists_guoSpectralGap`.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Section 1: Multi-Index Expansion of `guoKSplit` and `guoLinearL` -/

section MultiDerivExpansion

private lemma contDiff_list_sum {d : ℕ} {ι : Type*} (L : List ι)
    (F : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ∀ t ∈ L, ContDiff ℝ (1 : ℕ) (F t)) :
    ContDiff ℝ (1 : ℕ) (fun v ↦ (L.map (fun t ↦ F t v)).sum) := by
  induction L with
  | nil => simpa using (contDiff_const : ContDiff ℝ (1 : ℕ) (fun _ ↦ (0 : ℝ)))
  | cons a L ih =>
    have ha : ContDiff ℝ (1 : ℕ) (F a) := hF a (by simp)
    have hL : ContDiff ℝ (1 : ℕ) (fun v ↦ (L.map (fun t ↦ F t v)).sum) :=
      ih fun t ht ↦ hF t (by simp [ht])
    simpa only [List.map_cons, List.sum_cons] using ha.add hL

lemma velOnlyDeriv_list_sum {d : ℕ} (j : Fin d) {ι : Type*} (L : List ι)
    (F : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ∀ t ∈ L, ContDiff ℝ (1 : ℕ) (F t)) :
    velOnlyDeriv j (fun v ↦ (L.map (fun t ↦ F t v)).sum) =
      fun v ↦ (L.map (fun t ↦ velOnlyDeriv j (F t) v)).sum := by
  induction L with
  | nil =>
    ext v
    simp [velOnlyDeriv_def]
  | cons a L ih =>
    have ha : ContDiff ℝ (1 : ℕ) (F a) := hF a (by simp)
    have hL : ∀ t ∈ L, ContDiff ℝ (1 : ℕ) (F t) := fun t ht ↦ hF t (by simp [ht])
    have hL_cd : ContDiff ℝ (1 : ℕ) (fun v ↦ (L.map (fun t ↦ F t v)).sum) :=
      contDiff_list_sum L F hL
    have hsplit : (fun v ↦ ((a :: L).map (fun t ↦ F t v)).sum) =
        fun v ↦ F a v + (L.map (fun t ↦ F t v)).sum := by
      ext v; simp
    rw [hsplit, velOnlyDeriv_add j ha hL_cd, ih hL]
    ext v; simp

lemma contDiff_list_sum_guoKSplit {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (L : List ((Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ)))
    {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : HasQMDecay d f₁) (hf₂ : HasQMDecay d f₂) (hg : HasBoundedVelDerivs d g) :
    ContDiff ℝ (1 : ℕ) (fun v ↦ (L.map fun t ↦
      guoKSplit d γ b (velOnlyMultiDeriv t.1 f₁)
        (velOnlyMultiDeriv t.2.1 f₂) (velOnlyMultiDeriv t.2.2 g) v).sum) := by
  induction L with
  | nil => simpa using (contDiff_const : ContDiff ℝ (1 : ℕ) (fun _ ↦ (0 : ℝ)))
  | cons a L ih =>
    have ha : ContDiff ℝ (1 : ℕ) (guoKSplit d γ b (velOnlyMultiDeriv a.1 f₁)
        (velOnlyMultiDeriv a.2.1 f₂) (velOnlyMultiDeriv a.2.2 g)) :=
      ((guoKSplit_contDiff_and_deriv hd hγ₀ hγ₁ hb (hf₁.velOnlyMultiDeriv a.1)
        (hf₂.velOnlyMultiDeriv a.2.1) (hasBoundedVelDerivs_velOnlyMultiDeriv hg a.2.2)).1).of_le
        (by simp)
    simpa only [List.map_cons, List.sum_cons] using ha.add ih

lemma exists_multiDeriv_guoKSplit {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (β : Fin d → ℕ) :
    ∃ (L : List ((Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ))),
      (∀ t ∈ L, ∑ i, t.2.2 i < ∑ i, β i) ∧
      ∀ {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ},
        HasQMDecay d f₁ → HasQMDecay d f₂ → HasBoundedVelDerivs d g → ∀ v,
          velOnlyMultiDeriv β (guoKSplit d γ b f₁ f₂ g) v =
            guoKSplit d γ b f₁ f₂ (velOnlyMultiDeriv β g) v +
              (L.map fun t ↦ guoKSplit d γ b
                (velOnlyMultiDeriv t.1 f₁) (velOnlyMultiDeriv t.2.1 f₂)
                (velOnlyMultiDeriv t.2.2 g) v).sum := by
  suffices h : ∀ (n : ℕ) (α : Fin d → ℕ), ∑ i, α i = n →
      ∃ (L : List ((Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ))),
        (∀ t ∈ L, ∑ i, t.2.2 i < n) ∧
        ∀ {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ},
          HasQMDecay d f₁ → HasQMDecay d f₂ → HasBoundedVelDerivs d g → ∀ v,
            velOnlyMultiDeriv α (guoKSplit d γ b f₁ f₂ g) v =
              guoKSplit d γ b f₁ f₂ (velOnlyMultiDeriv α g) v +
                (L.map fun t ↦ guoKSplit d γ b
                  (velOnlyMultiDeriv t.1 f₁) (velOnlyMultiDeriv t.2.1 f₂)
                  (velOnlyMultiDeriv t.2.2 g) v).sum from
    h (∑ i, β i) β rfl
  intro n
  induction n with
  | zero =>
    intro α hα
    have hα0 : α = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.mp hα) i (Finset.mem_univ i)
    subst hα0
    refine ⟨[], fun _ hp ↦ absurd hp List.not_mem_nil, fun _ _ _ v ↦ ?_⟩
    simp [velOnlyMultiDeriv_zero]
  | succ n ih =>
    intro α hα
    obtain ⟨j, α', hα_eq, hsum'⟩ := exists_split_multiIndex hα
    obtain ⟨L₀, hL₀_lt, hL₀_eq⟩ := ih α' hsum'
    let ej : Fin d → ℕ := Pi.single j 1
    let step : ((Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ)) →
        List ((Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ)) :=
      fun t ↦ [(t.1 + ej, t.2.1, t.2.2), (t.1, t.2.1 + ej, t.2.2), (t.1, t.2.1, t.2.2 + ej)]
    let L : List ((Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ)) :=
      (ej, 0, α') :: (0, ej, α') :: (L₀.flatMap step)
    refine ⟨L, ?_, ?_⟩
    · intro t ht
      simp only [L, List.mem_cons, List.mem_flatMap, step] at ht
      rcases ht with rfl | rfl | ⟨q, hq, hmem⟩
      · dsimp only; omega
      · dsimp only; omega
      · have hq_lt := hL₀_lt q hq
        simp only [List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact Nat.lt_succ_of_lt hq_lt
        · exact Nat.lt_succ_of_lt hq_lt
        · dsimp only
          have hs : ∑ i, (q.2.2 i + ej i) = ∑ i, q.2.2 i + 1 := by
            rw [Finset.sum_add_distrib]; simp [ej]
          change ∑ i, (q.2.2 i + ej i) < n + 1
          rw [hs]; omega
    · intro f₁ f₂ g hf₁ hf₂ hg v
      have hK_cd := guoKSplit_contDiff_and_deriv hd hγ₀ hγ₁ hb hf₁ hf₂ hg
      have hmain_cd := guoKSplit_contDiff_and_deriv hd hγ₀ hγ₁ hb hf₁ hf₂
        (hasBoundedVelDerivs_velOnlyMultiDeriv hg α')
      have hcd_all : ContDiff ℝ (∑ i, α' i + 2 : ℕ) (guoKSplit d γ b f₁ f₂ g) :=
        hK_cd.1.of_le (by simp)
      have hfun : velOnlyMultiDeriv α' (guoKSplit d γ b f₁ f₂ g) = fun u ↦
          guoKSplit d γ b f₁ f₂ (velOnlyMultiDeriv α' g) u +
            (L₀.map fun t ↦ guoKSplit d γ b (velOnlyMultiDeriv t.1 f₁)
              (velOnlyMultiDeriv t.2.1 f₂) (velOnlyMultiDeriv t.2.2 g) u).sum :=
        funext fun u ↦ hL₀_eq hf₁ hf₂ hg u
      rw [hα_eq, ← velOnlyDeriv_velOnlyMultiDeriv α' j hcd_all, hfun]
      have hsum_cd := contDiff_list_sum_guoKSplit hd hγ₀ hγ₁ hb L₀ hf₁ hf₂ hg
      rw [velOnlyDeriv_add j (hmain_cd.1.of_le (by simp)) hsum_cd]
      have hterm_cd : ∀ t ∈ L₀, ContDiff ℝ (1 : ℕ) (guoKSplit d γ b
          (velOnlyMultiDeriv t.1 f₁) (velOnlyMultiDeriv t.2.1 f₂)
          (velOnlyMultiDeriv t.2.2 g)) := fun t _ ↦
        ((guoKSplit_contDiff_and_deriv hd hγ₀ hγ₁ hb (hf₁.velOnlyMultiDeriv t.1)
          (hf₂.velOnlyMultiDeriv t.2.1) (hasBoundedVelDerivs_velOnlyMultiDeriv hg t.2.2)).1).of_le
          (by simp)
      rw [velOnlyDeriv_list_sum j L₀ _ hterm_cd]
      dsimp only [Pi.add_apply]
      rw [hmain_cd.2 j]
      have hd_g : velOnlyDeriv j (velOnlyMultiDeriv α' g) = velOnlyMultiDeriv (α' + ej) g :=
        velOnlyDeriv_velOnlyMultiDeriv α' j (hg.1.of_le (by simp))
      have hd_f1 : velOnlyDeriv j f₁ = velOnlyMultiDeriv ej f₁ := by
        have h := velOnlyDeriv_velOnlyMultiDeriv (0 : Fin d → ℕ) j (hf₁.1.of_le (by simp))
        simpa [velOnlyMultiDeriv_zero] using h
      have hd_f2 : velOnlyDeriv j f₂ = velOnlyMultiDeriv ej f₂ := by
        have h := velOnlyDeriv_velOnlyMultiDeriv (0 : Fin d → ℕ) j (hf₂.1.of_le (by simp))
        simpa [velOnlyMultiDeriv_zero] using h
      rw [hd_g, hd_f1, hd_f2]
      have hL0_eval : (L₀.map fun t ↦ velOnlyDeriv j (guoKSplit d γ b
          (velOnlyMultiDeriv t.1 f₁) (velOnlyMultiDeriv t.2.1 f₂)
          (velOnlyMultiDeriv t.2.2 g)) v).sum =
          ((L₀.flatMap step).map fun t ↦ guoKSplit d γ b
            (velOnlyMultiDeriv t.1 f₁) (velOnlyMultiDeriv t.2.1 f₂)
            (velOnlyMultiDeriv t.2.2 g) v).sum := by
        clear hL₀_lt hL₀_eq hK_cd hmain_cd hcd_all hfun hsum_cd hterm_cd
        induction L₀ with
        | nil => simp
        | cons q L' ih' =>
          have hq_cd := guoKSplit_contDiff_and_deriv hd hγ₀ hγ₁ hb
            (hf₁.velOnlyMultiDeriv q.1) (hf₂.velOnlyMultiDeriv q.2.1)
            (hasBoundedVelDerivs_velOnlyMultiDeriv hg q.2.2)
          have h1 : velOnlyDeriv j (velOnlyMultiDeriv q.1 f₁) =
              velOnlyMultiDeriv (q.1 + ej) f₁ :=
            velOnlyDeriv_velOnlyMultiDeriv q.1 j (hf₁.1.of_le (by simp))
          have h2 : velOnlyDeriv j (velOnlyMultiDeriv q.2.1 f₂) =
              velOnlyMultiDeriv (q.2.1 + ej) f₂ :=
            velOnlyDeriv_velOnlyMultiDeriv q.2.1 j (hf₂.1.of_le (by simp))
          have h3 : velOnlyDeriv j (velOnlyMultiDeriv q.2.2 g) =
              velOnlyMultiDeriv (q.2.2 + ej) g :=
            velOnlyDeriv_velOnlyMultiDeriv q.2.2 j (hg.1.of_le (by simp))
          simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
            List.sum_append]
          rw [hq_cd.2 j, h1, h2, h3, ih']
          simp only [step, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          ring
      rw [hL0_eval]
      simp only [L, List.map_cons, List.sum_cons, velOnlyMultiDeriv_zero]
      ring

end MultiDerivExpansion

/-! ### Section 2: Velocity-Derivative Coercivity of `guoLinearL` -/

section CoerciveL

/-- Finite set of velocity multi-indices $\alpha \in \mathbb{N}^d$ with
$\lvert \alpha \rvert \le N$. -/
def velMultiIndices (d N : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (N + 1)).filter fun α ↦ ∑ i, α i ≤ N

lemma mem_velMultiIndices {d N : ℕ} {α : Fin d → ℕ} :
    α ∈ velMultiIndices d N ↔ ∑ i, α i ≤ N := by
  simp only [velMultiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  exact Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h)

private lemma integrable_velNuMul_of_guoNuMem {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : guoNuMem d γ b f) (hg : guoNuMem d γ b g) :
    Integrable (fun v ↦ guoCollisionFreq d γ b v * f v * g v) volume := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hnu_nn : ∀ v, 0 ≤ guoCollisionFreq d γ b v := fun v ↦
    (mul_nonneg hν₀.le (Real.rpow_nonneg (by positivity) _)).trans (hbd v).1
  have hm_nu : AEStronglyMeasurable (guoCollisionFreq d γ b) volume :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.measurable.aestronglyMeasurable
  refine (hf.2.add hg.2).mono' ((hm_nu.mul hf.1).mul hg.1) (.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hnu_nn v)]
  dsimp only [Pi.add_apply]
  have h1 : |f v| * |g v| ≤ (f v) ^ 2 + (g v) ^ 2 := by
    nlinarith [sq_nonneg (|f v| - |g v|), sq_abs (f v), sq_abs (g v)]
  calc guoCollisionFreq d γ b v * |f v| * |g v|
      = guoCollisionFreq d γ b v * (|f v| * |g v|) := by ring
    _ ≤ guoCollisionFreq d γ b v * ((f v) ^ 2 + (g v) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (hnu_nn v)
    _ = guoCollisionFreq d γ b v * (f v) ^ 2 + guoCollisionFreq d γ b v * (g v) ^ 2 := by ring

private lemma abs_integral_mul_nu_mul_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {m f g : EuclideanSpace ℝ (Fin d) → ℝ} {C η : ℝ} (hC : 0 ≤ C) (hη : 0 < η)
    (hm_meas : AEStronglyMeasurable m volume)
    (hm_bd : ∀ v, |m v| ≤ C * guoCollisionFreq d γ b v)
    (hf : guoNuMem d γ b f) (hg : guoNuMem d γ b g) :
    Integrable (fun v ↦ m v * f v * g v) volume ∧
    |∫ v, m v * f v * g v| ≤
      η * guoNuNormSq d γ b g + (C ^ 2 / (4 * η)) * guoNuNormSq d γ b f := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hnu_nn : ∀ v, 0 ≤ guoCollisionFreq d γ b v := fun v ↦
    (mul_nonneg hν₀.le (Real.rpow_nonneg (by positivity) _)).trans (hbd v).1
  have hbase := integrable_velNuMul_of_guoNuMem hd hγ₀ hγ₁ hb hf hg
  have hint : Integrable (fun v ↦ m v * f v * g v) volume := by
    refine (hbase.const_mul C).mono ((hm_meas.mul hf.1).mul hg.1) (.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hC]
    calc |m v| * |f v| * |g v|
        ≤ (C * guoCollisionFreq d γ b v) * |f v| * |g v| := by
          gcongr; exact hm_bd v
      _ = C * |guoCollisionFreq d γ b v * f v * g v| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hnu_nn v)]; ring
  refine ⟨hint, ?_⟩
  have hpt : ∀ v, |m v * f v * g v| ≤
      η * (guoCollisionFreq d γ b v * (g v) ^ 2) +
        (C ^ 2 / (4 * η)) * (guoCollisionFreq d γ b v * (f v) ^ 2) := fun v ↦ by
    have hsq : C * |f v| * |g v| ≤ η * (g v) ^ 2 + (C ^ 2 / (4 * η)) * (f v) ^ 2 := by
      have h0 : 0 ≤ (Real.sqrt η * |g v| - (C / (2 * Real.sqrt η)) * |f v|) ^ 2 := sq_nonneg _
      have hs : Real.sqrt η ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hη)
      have h1 : (Real.sqrt η * |g v| - (C / (2 * Real.sqrt η)) * |f v|) ^ 2 =
          η * (g v) ^ 2 + (C ^ 2 / (4 * η)) * (f v) ^ 2 - C * |f v| * |g v| := by
        rw [sub_sq, mul_pow, Real.sq_sqrt hη.le, sq_abs, mul_pow, div_pow, mul_pow,
          Real.sq_sqrt hη.le, sq_abs]
        field_simp [hs]; ring
      linarith
    calc |m v * f v * g v| = |m v| * |f v| * |g v| := by rw [abs_mul, abs_mul]
      _ ≤ (C * guoCollisionFreq d γ b v) * |f v| * |g v| := by gcongr; exact hm_bd v
      _ = guoCollisionFreq d γ b v * (C * |f v| * |g v|) := by ring
      _ ≤ guoCollisionFreq d γ b v * (η * (g v) ^ 2 + (C ^ 2 / (4 * η)) * (f v) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (hnu_nn v)
      _ = η * (guoCollisionFreq d γ b v * (g v) ^ 2) +
            (C ^ 2 / (4 * η)) * (guoCollisionFreq d γ b v * (f v) ^ 2) := by ring
  have hdom := (hg.2.const_mul η).add (hf.2.const_mul (C ^ 2 / (4 * η)))
  calc |∫ v, m v * f v * g v|
      ≤ ∫ v, |m v * f v * g v| := abs_integral_le_integral_abs
    _ ≤ ∫ v, (η * (guoCollisionFreq d γ b v * (g v) ^ 2) +
          (C ^ 2 / (4 * η)) * (guoCollisionFreq d γ b v * (f v) ^ 2)) :=
        integral_mono hint.abs hdom hpt
    _ = η * guoNuNormSq d γ b g + (C ^ 2 / (4 * η)) * guoNuNormSq d γ b f := by
        rw [integral_add (hg.2.const_mul η) (hf.2.const_mul (C ^ 2 / (4 * η))),
          integral_const_mul, integral_const_mul, guoNuNormSq_def, guoNuNormSq_def]

private lemma integrable_sum_list {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (L : List ι) (F : ι → α → ℝ) (hF : ∀ t ∈ L, Integrable (F t) μ) :
    Integrable (fun x ↦ (L.map fun t ↦ F t x).sum) μ := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hF a (by simp)).add (ih fun t ht ↦ hF t (by simp [ht]))

private lemma integral_sum_list {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (L : List ι) (F : ι → α → ℝ) (hF : ∀ t ∈ L, Integrable (F t) μ) :
    (∫ x, (L.map fun t ↦ F t x).sum ∂μ) = (L.map fun t ↦ ∫ x, F t x ∂μ).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add (hF a (by simp))
      (integrable_sum_list L F fun t ht ↦ hF t (by simp [ht])), ih fun t ht ↦ hF t (by simp [ht])]

private lemma integrable_sum_finset {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (S : Finset ι) (F : ι → α → ℝ) (hF : ∀ p ∈ S, Integrable (F p) μ) :
    Integrable (fun x ↦ ∑ p ∈ S, F p x) μ := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    have heq : (fun x ↦ ∑ p ∈ insert a S, F p x) = fun x ↦ F a x + ∑ p ∈ S, F p x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hF a (Finset.mem_insert_self a S)).add
      (ih fun p hp ↦ hF p (Finset.mem_insert_of_mem hp))

private lemma integral_sum_finset {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (S : Finset ι) (F : ι → α → ℝ) (hF : ∀ p ∈ S, Integrable (F p) μ) :
    (∫ x, ∑ p ∈ S, F p x ∂μ) = ∑ p ∈ S, ∫ x, F p x ∂μ := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hF a (Finset.mem_insert_self a S))
      (integrable_sum_finset S F fun p hp ↦ hF p (Finset.mem_insert_of_mem hp)),
      ih fun p hp ↦ hF p (Finset.mem_insert_of_mem hp)]

private lemma abs_list_sum_le {ι : Type*} (L : List ι) (f : ι → ℝ) :
    |(L.map f).sum| ≤ (L.map fun t ↦ |f t|).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add (le_refl _) ih)

private lemma exists_list_bound_sum {d : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (hd : 2 ≤ d) (n : ℕ)
    (L : List (Fin d → ℕ)) (hL : ∀ α ∈ L, ∑ i, α i < n)
    (c : (Fin d → ℕ) → ℝ) (hc : ∀ α, 0 ≤ c α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ},
      (∀ α, ∑ i, α i < n → guoNuMem d γ b (velOnlyMultiDeriv α g)) →
      (L.map fun α ↦ c α * guoNuNormSq d γ b (velOnlyMultiDeriv α g)).sum ≤
        C * ∑ α ∈ (velMultiIndices d n).filter (fun α ↦ ∑ i, α i < n),
          guoNuNormSq d γ b (velOnlyMultiDeriv α g) := by
  induction L with
  | nil =>
    refine ⟨0, le_rfl, fun _ ↦ ?_⟩
    simp
  | cons a L ih =>
    have ha_lt : ∑ i, a i < n := hL a (by simp)
    obtain ⟨C₀, hC₀_nn, hC₀⟩ := ih (fun α hα ↦ hL α (by simp [hα]))
    refine ⟨c a + C₀, add_nonneg (hc a) hC₀_nn, fun {g} hg ↦ ?_⟩
    have ha_mem : a ∈ (velMultiIndices d n).filter (fun α ↦ ∑ i, α i < n) := by
      simp [mem_velMultiIndices, ha_lt.le, ha_lt]
    have hnn : ∀ α ∈ (velMultiIndices d n).filter (fun α ↦ ∑ i, α i < n),
        0 ≤ guoNuNormSq d γ b (velOnlyMultiDeriv α g) := fun α _ ↦
      guoNuNormSq_nonneg hd hγ₀ hγ₁ hb _
    have ha_le : guoNuNormSq d γ b (velOnlyMultiDeriv a g) ≤
        ∑ α ∈ (velMultiIndices d n).filter (fun α ↦ ∑ i, α i < n),
          guoNuNormSq d γ b (velOnlyMultiDeriv α g) :=
      Finset.single_le_sum hnn ha_mem
    have hS_nn : 0 ≤ ∑ α ∈ (velMultiIndices d n).filter (fun α ↦ ∑ i, α i < n),
        guoNuNormSq d γ b (velOnlyMultiDeriv α g) := Finset.sum_nonneg hnn
    simp only [List.map_cons, List.sum_cons]
    calc c a * guoNuNormSq d γ b (velOnlyMultiDeriv a g) +
          (L.map fun α ↦ c α * guoNuNormSq d γ b (velOnlyMultiDeriv α g)).sum
        ≤ c a * (∑ α ∈ (velMultiIndices d n).filter (fun α ↦ ∑ i, α i < n),
            guoNuNormSq d γ b (velOnlyMultiDeriv α g)) +
          C₀ * (∑ α ∈ (velMultiIndices d n).filter (fun α ↦ ∑ i, α i < n),
            guoNuNormSq d γ b (velOnlyMultiDeriv α g)) :=
          add_le_add (mul_le_mul_of_nonneg_left ha_le (hc a)) (hC₀ hg)
      _ = (c a + C₀) * _ := by ring

private lemma list_map_sum_nonneg {α : Type*} (L : List α) (f : α → ℝ) (hf : ∀ a ∈ L, 0 ≤ f a) :
    0 ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L' ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (hf a (by simp)) (ih fun b hb ↦ hf b (by simp [hb]))

private lemma list_map_single_le_sum {α : Type*} (L : List α) (f : α → ℝ) (hf : ∀ a ∈ L, 0 ≤ f a)
    {a : α} (ha : a ∈ L) : f a ≤ (L.map f).sum := by
  induction L with
  | nil => simp at ha
  | cons b L' ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · linarith [list_map_sum_nonneg L' f (fun c hc ↦ hf c (by simp [hc]))]
    · linarith [hf b (by simp), ih (fun c hc ↦ hf c (by simp [hc])) ha']

private lemma list_map_sum_le {α : Type*} (L : List α) (f g : α → ℝ)
    (hfg : ∀ a ∈ L, f a ≤ g a) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L' ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (hfg a (by simp)) (ih fun b hb ↦ hfg b (by simp [hb]))

private lemma list_map_sum_mul {ι : Type*} (L : List ι) (f : ι → ℝ) (c : ℝ) :
    (L.map f).sum * c = (L.map fun t ↦ f t * c).sum := by
  induction L with
  | nil => simp
  | cons t L' ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]

/-- Guo's velocity-derivative coercivity inequality for $L = \nu - K$:
for any multi-index $\beta$ with $\lvert \beta \rvert \ge 1$,
$$\frac{1}{2} \lVert \partial_v^\beta g \rVert_\nu^2 -
C_\beta \sum_{\lvert \alpha \rvert < \lvert \beta \rvert}
\lVert \partial_v^\alpha g \rVert_\nu^2 \le
\int_{\mathbb{R}^d} \partial_v^\beta (L g)(v) \, \partial_v^\beta g(v) \, dv.$$ -/
theorem coercive_guoLinearL_velOnlyMultiDeriv {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (β : Fin d → ℕ) (hβ : 1 ≤ ∑ i, β i) :
    ∃ Cβ : ℝ, 0 ≤ Cβ ∧
      ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ},
        HasBoundedVelDerivs d g →
        (∀ α : Fin d → ℕ, ∑ i, α i ≤ ∑ i, β i → guoNuMem d γ b (velOnlyMultiDeriv α g)) →
        Integrable (fun v ↦
          velOnlyMultiDeriv β (guoLinearL d γ b g) v * velOnlyMultiDeriv β g v) volume ∧
        (1 / 2 : ℝ) * guoNuNormSq d γ b (velOnlyMultiDeriv β g) -
          Cβ * ∑ α ∈ (velMultiIndices d (∑ i, β i)).filter (fun α ↦ ∑ i, α i < ∑ i, β i),
            guoNuNormSq d γ b (velOnlyMultiDeriv α g) ≤
          ∫ v, velOnlyMultiDeriv β (guoLinearL d γ b g) v * velOnlyMultiDeriv β g v := by
  have hm_eq : ∃ (n : ℕ), ∑ i, β i = n + 1 := ⟨∑ i, β i - 1, by omega⟩
  obtain ⟨n, hn⟩ := hm_eq
  obtain ⟨j₀, β', hβ_eq, hβ'_sum⟩ := exists_split_multiIndex hn
  obtain ⟨S_ν, c_ν, hS_ν_lt, hS_ν_eq⟩ := exists_leibniz_velOnlyMultiDeriv_mul d β
  obtain ⟨L_K, hL_K_lt, hL_K_eq⟩ := exists_multiDeriv_guoKSplit hd hγ₀ hγ₁ hb β
  obtain ⟨C_K_top, hCK_top_nn, hCK_top⟩ :=
    abs_integral_guoLinearK_velOnlyDeriv_le hd hγ₀ hγ₁ hb (ε := (1 / 4 : ℝ)) (by norm_num) j₀
  let Sν_list := S_ν.toList
  let m_tot : ℕ := Sν_list.length + L_K.length + 1
  let η : ℝ := 1 / (8 * (m_tot : ℝ))
  have hη_pos : 0 < η := by positivity
  have hν_coeff : ∀ p : (Fin d → ℕ) × (Fin d → ℕ),
      ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ v,
        |c_ν p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v| ≤
          Cp * guoCollisionFreq d γ b v := fun p ↦ by
    obtain ⟨Cp', hCp'_nn, hbdp⟩ := abs_velOnlyMultiDeriv_guoCollisionFreq_le hd hγ₀ hγ₁ hb p.1
    refine ⟨|c_ν p| * Cp', mul_nonneg (abs_nonneg _) hCp'_nn, fun v ↦ ?_⟩
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbdp v) (abs_nonneg _)
  choose C_νp hC_νp_nn hC_νp_bd using hν_coeff
  obtain ⟨C_K_gen, hCK_gen_nn, hCK_gen⟩ := abs_integral_guoKSplit_mul_le hd hγ₀ hγ₁ hb
  have hQM_M := hasQMDecay_sqrt_standardMaxwellian d
  have hM_coeff : ∀ α : Fin d → ℕ, ∃ CM : ℝ, 0 ≤ CM ∧ ∀ v,
      |velOnlyMultiDeriv α (fun w ↦ Real.sqrt (standardMaxwellian d w)) v| ≤
        CM * qM d v := fun α ↦ (hQM_M.velOnlyMultiDeriv α).2 0 |>.imp fun C ⟨hC, hbd⟩ ↦
    ⟨hC, fun v ↦ by simpa [velOnlyMultiDeriv_zero] using hbd v⟩
  choose C_M hCM_nn hCM_bd using hM_coeff
  let list_ν : List (Fin d → ℕ) := Sν_list.map Prod.snd
  let list_K : List (Fin d → ℕ) := L_K.map (fun t ↦ t.2.2)
  let c_rem : (Fin d → ℕ) → ℝ := fun α ↦
    (if α = β' then 2 * C_K_top ^ 2 else 0) +
      (∑ p ∈ S_ν, if p.2 = α then (C_νp p) ^ 2 / (4 * η) else 0) +
      (L_K.map fun t ↦ if t.2.2 = α then
        (Real.sqrt C_K_gen * (C_M t.1 * C_M t.2.1)) ^ 2 / (4 * η) else 0).sum
  have hc_rem_nn : ∀ α, 0 ≤ c_rem α := fun α ↦ by
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · split_ifs <;> positivity
    · exact Finset.sum_nonneg fun p _ ↦ by split_ifs <;> positivity
    · exact list_map_sum_nonneg L_K _ fun t _ ↦ by split_ifs <;> positivity
  let all_lower : List (Fin d → ℕ) := β' :: (list_ν ++ list_K)
  have hall_lt : ∀ α ∈ all_lower, ∑ i, α i < ∑ i, β i := by
    intro α hα
    simp only [all_lower, List.mem_cons, List.mem_append, list_ν, list_K,
      List.mem_map, Sν_list, Finset.mem_toList] at hα
    rcases hα with rfl | ⟨p, hp, rfl⟩ | ⟨t, ht, rfl⟩
    · omega
    · exact hS_ν_lt p hp
    · exact hL_K_lt t ht
  obtain ⟨Cβ, hCβ_nn, hCβ_bd⟩ := exists_list_bound_sum hγ₀ hγ₁ hb hd (∑ i, β i)
    all_lower hall_lt c_rem hc_rem_nn
  refine ⟨Cβ, hCβ_nn, fun {g} hg_bd hg_nu ↦ ?_⟩
  let gβ := velOnlyMultiDeriv β g
  have hgβ_nu : guoNuMem d γ b gβ := hg_nu β le_rfl
  have hgβ'_nu : guoNuMem d γ b (velOnlyMultiDeriv β' g) := hg_nu β' (by omega)
  have hnu_cd : ContDiff ℝ ∞ (guoCollisionFreq d γ b) := contDiff_guoCollisionFreq hγ₀ hγ₁ b
  have hK_eq_split : guoLinearK d γ b g = guoKSplit d γ b
      (fun w ↦ Real.sqrt (standardMaxwellian d w))
      (fun w ↦ Real.sqrt (standardMaxwellian d w)) g := by
    ext v; exact (guoKSplit_sqrt_maxwellian d γ b g v).symm
  have hK_cd : ContDiff ℝ (∑ i, β i : ℕ) (guoLinearK d γ b g) := by
    rw [hK_eq_split]
    exact ((guoKSplit_contDiff_and_deriv hd hγ₀ hγ₁ hb hQM_M hQM_M hg_bd).1).of_le (by simp)
  have hL_pt : ∀ v, velOnlyMultiDeriv β (guoLinearL d γ b g) v =
      (guoCollisionFreq d γ b v * gβ v - guoLinearK d γ b gβ v) +
        (∑ p ∈ S_ν, c_ν p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
          velOnlyMultiDeriv p.2 g v) -
        (L_K.map fun t ↦ guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.2 g) v).sum := fun v ↦ by
    have heqL : guoLinearL d γ b g =
        fun w ↦ guoCollisionFreq d γ b w * g w - guoLinearK d γ b g w := by
      ext w; exact guoLinearL_def d γ b g w
    rw [heqL, velOnlyMultiDeriv_sub β ((hnu_cd.mul hg_bd.1).of_le (by simp)) hK_cd]
    dsimp only
    rw [hS_ν_eq hnu_cd hg_bd.1 v, hK_eq_split, hL_K_eq hQM_M hQM_M hg_bd v,
      guoKSplit_sqrt_maxwellian d γ b (velOnlyMultiDeriv β g) v]
    change guoCollisionFreq d γ b v * gβ v + _ - (guoLinearK d γ b gβ v + _) = _
    ring
  have h_top_nu : Integrable (fun v ↦ guoCollisionFreq d γ b v * gβ v * gβ v) volume :=
    hgβ_nu.2.congr (.of_forall fun v ↦ by ring)
  have h_top_nu_val : (∫ v, guoCollisionFreq d γ b v * gβ v * gβ v) = guoNuNormSq d γ b gβ := by
    rw [guoNuNormSq_def]
    exact integral_congr_ae (.of_forall fun v ↦ by ring)
  have hgβ_deriv_eq : gβ = velOnlyDeriv j₀ (velOnlyMultiDeriv β' g) := by
    dsimp only [gβ]
    rw [hβ_eq, ← velOnlyDeriv_velOnlyMultiDeriv β' j₀ (hg_bd.1.of_le (by simp))]
  have h_top_K_bd := hCK_top (velOnlyMultiDeriv β' g) gβ
    (contDiff_velOnlyMultiDeriv β' (hg_bd.1.of_le (by simp))) hgβ'_nu
    (by rwa [← hgβ_deriv_eq]) hgβ_nu
  rw [← hgβ_deriv_eq] at h_top_K_bd
  obtain ⟨_, _, hinv_all⟩ := integrable_inv_nu_sq_guoLinearK_le hd hγ₀ hγ₁ hb
  obtain ⟨_, hK_inv_int, _⟩ := hinv_all hgβ_nu
  have hm_K : AEStronglyMeasurable (guoLinearK d γ b gβ) volume := by
    have hcd := (guoKSplit_contDiff_and_deriv hd hγ₀ hγ₁ hb hQM_M hQM_M
      (hasBoundedVelDerivs_velOnlyMultiDeriv hg_bd β)).1
    have heqK : guoLinearK d γ b gβ = guoKSplit d γ b
        (fun w ↦ Real.sqrt (standardMaxwellian d w))
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) gβ := by
      ext v; exact (guoKSplit_sqrt_maxwellian d γ b gβ v).symm
    rw [heqK]
    exact hcd.continuous.measurable.aestronglyMeasurable
  have h_top_K_int : Integrable (fun v ↦ guoLinearK d γ b gβ v * gβ v) volume :=
    (integrable_mul_of_inv_nu_sq_integrable hd hγ₀ hγ₁ hb hm_K hK_inv_int hgβ_nu).1
  have h_ν_terms : ∀ p ∈ S_ν,
      Integrable (fun v ↦ (c_ν p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
        velOnlyMultiDeriv p.2 g v) * gβ v) volume ∧
      |∫ v, (c_ν p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
          velOnlyMultiDeriv p.2 g v) * gβ v| ≤
        η * guoNuNormSq d γ b gβ +
          ((C_νp p) ^ 2 / (4 * η)) * guoNuNormSq d γ b (velOnlyMultiDeriv p.2 g) := by
    intro p hp
    have hm_p : AEStronglyMeasurable
        (fun v ↦ c_ν p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v) volume :=
      ((contDiff_velOnlyMultiDeriv (k := 0) p.1 (hnu_cd.of_le (by simp))).continuous.const_mul
        (c_ν p)).measurable.aestronglyMeasurable
    exact abs_integral_mul_nu_mul_le hd hγ₀ hγ₁ hb (hC_νp_nn p) hη_pos hm_p (hC_νp_bd p)
      (hg_nu p.2 (hS_ν_lt p hp).le) hgβ_nu
  have h_K_terms : ∀ t ∈ L_K,
      Integrable (fun v ↦ guoKSplit d γ b
        (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (velOnlyMultiDeriv t.2.2 g) v * gβ v) volume ∧
      |∫ v, guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.2 g) v * gβ v| ≤
        η * guoNuNormSq d γ b gβ +
          ((Real.sqrt C_K_gen * (C_M t.1 * C_M t.2.1)) ^ 2 / (4 * η)) *
            guoNuNormSq d γ b (velOnlyMultiDeriv t.2.2 g) := fun t ht ↦ by
    have hm1 := ((hQM_M.velOnlyMultiDeriv t.1).1.continuous.measurable)
    have hm2 := ((hQM_M.velOnlyMultiDeriv t.2.1).1.continuous.measurable)
    obtain ⟨hint_t, hbd_t⟩ := hCK_gen (hCM_nn t.1) (hCM_nn t.2.1) hm1 hm2
      (hCM_bd t.1) (hCM_bd t.2.1) (hg_nu t.2.2 (hL_K_lt t ht).le) hgβ_nu
    refine ⟨hint_t, hbd_t.trans ?_⟩
    set R := Real.sqrt C_K_gen * (C_M t.1 * C_M t.2.1)
    set A := Real.sqrt (guoNuNormSq d γ b (velOnlyMultiDeriv t.2.2 g))
    set B := Real.sqrt (guoNuNormSq d γ b gβ)
    have hA_sq : A ^ 2 = guoNuNormSq d γ b (velOnlyMultiDeriv t.2.2 g) :=
      Real.sq_sqrt (guoNuNormSq_nonneg hd hγ₀ hγ₁ hb _)
    have hB_sq : B ^ 2 = guoNuNormSq d γ b gβ :=
      Real.sq_sqrt (guoNuNormSq_nonneg hd hγ₀ hγ₁ hb _)
    have hy : 0 ≤ (Real.sqrt η * B - (R / (2 * Real.sqrt η)) * A) ^ 2 := sq_nonneg _
    have hs : Real.sqrt η ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hη_pos)
    have hid : (Real.sqrt η * B - (R / (2 * Real.sqrt η)) * A) ^ 2 =
        η * B ^ 2 + (R ^ 2 / (4 * η)) * A ^ 2 - R * A * B := by
      rw [sub_sq]
      simp_rw [mul_pow, div_pow, Real.sq_sqrt hη_pos.le]
      field_simp [hs]; simp_rw [Real.sq_sqrt hη_pos.le]; ring
    rw [← hA_sq, ← hB_sq]
    linarith
  have hS_int : Integrable (fun v ↦ (∑ p ∈ S_ν,
      c_ν p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
        velOnlyMultiDeriv p.2 g v) * gβ v) volume := by
    have heq : (fun v ↦ (∑ p ∈ S_ν, c_ν p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
          velOnlyMultiDeriv p.2 g v) * gβ v) =
        fun v ↦ ∑ p ∈ S_ν, (c_ν p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
          velOnlyMultiDeriv p.2 g v) * gβ v := by
      ext v; exact Finset.sum_mul _ _ _
    rw [heq]
    exact integrable_sum_finset S_ν _ fun p hp ↦ (h_ν_terms p hp).1
  have hLK_int : Integrable (fun v ↦ (L_K.map fun t ↦ guoKSplit d γ b
      (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
      (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
      (velOnlyMultiDeriv t.2.2 g) v).sum * gβ v) volume := by
    have heq : (fun v ↦ (L_K.map fun t ↦ guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.2 g) v).sum * gβ v) =
        fun v ↦ (L_K.map fun t ↦ guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.2 g) v * gβ v).sum := by
      ext v; exact list_map_sum_mul L_K _ (gβ v)
    rw [heq]
    exact integrable_sum_list L_K _ fun t ht ↦ (h_K_terms t ht).1
  have h_tot_int : Integrable
      (fun v ↦ velOnlyMultiDeriv β (guoLinearL d γ b g) v * gβ v) volume := by
    have heq : (fun v ↦ velOnlyMultiDeriv β (guoLinearL d γ b g) v * gβ v) =
        fun v ↦ (guoCollisionFreq d γ b v * gβ v * gβ v -
          guoLinearK d γ b gβ v * gβ v) +
          (∑ p ∈ S_ν, c_ν p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
            velOnlyMultiDeriv p.2 g v) * gβ v -
          (L_K.map fun t ↦ guoKSplit d γ b
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (velOnlyMultiDeriv t.2.2 g) v).sum * gβ v := by
      ext v; rw [hL_pt v]; ring
    rw [heq]
    exact (((h_top_nu.sub h_top_K_int).add hS_int).sub hLK_int)
  refine ⟨h_tot_int, ?_⟩
  have h_split_int : (∫ v, velOnlyMultiDeriv β (guoLinearL d γ b g) v * gβ v) =
      guoNuNormSq d γ b gβ - (∫ v, guoLinearK d γ b gβ v * gβ v) +
        (∫ v, (∑ p ∈ S_ν, c_ν p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
          velOnlyMultiDeriv p.2 g v) * gβ v) -
        (∫ v, (L_K.map fun t ↦ guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.2 g) v).sum * gβ v) := by
    have heq : (fun v ↦ velOnlyMultiDeriv β (guoLinearL d γ b g) v * gβ v) =
        fun v ↦ (guoCollisionFreq d γ b v * gβ v * gβ v -
          guoLinearK d γ b gβ v * gβ v) +
          (∑ p ∈ S_ν, c_ν p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
            velOnlyMultiDeriv p.2 g v) * gβ v -
          (L_K.map fun t ↦ guoKSplit d γ b
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (velOnlyMultiDeriv t.2.2 g) v).sum * gβ v := by
      ext v; rw [hL_pt v]; ring
    have h_12 : Integrable (fun v ↦ guoCollisionFreq d γ b v * gβ v * gβ v -
        guoLinearK d γ b gβ v * gβ v) volume := h_top_nu.sub h_top_K_int
    have h_123 : Integrable (fun v ↦ (guoCollisionFreq d γ b v * gβ v * gβ v -
        guoLinearK d γ b gβ v * gβ v) +
        (∑ p ∈ S_ν, c_ν p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
          velOnlyMultiDeriv p.2 g v) * gβ v) volume := h_12.add hS_int
    rw [heq, integral_sub h_123 hLK_int, integral_add h_12 hS_int,
      integral_sub h_top_nu h_top_K_int, h_top_nu_val]
  have hK_top_num : |∫ v, guoLinearK d γ b gβ v * gβ v| ≤
      (3 / 8 : ℝ) * guoNuNormSq d γ b gβ +
        (2 * C_K_top ^ 2) * guoNuNormSq d γ b (velOnlyMultiDeriv β' g) := by
    set A := Real.sqrt (guoNuNormSq d γ b gβ)
    set B := Real.sqrt (guoNuNormSq d γ b (velOnlyMultiDeriv β' g))
    have hA_sq : A ^ 2 = guoNuNormSq d γ b gβ :=
      Real.sq_sqrt (guoNuNormSq_nonneg hd hγ₀ hγ₁ hb _)
    have hB_sq : B ^ 2 = guoNuNormSq d γ b (velOnlyMultiDeriv β' g) :=
      Real.sq_sqrt (guoNuNormSq_nonneg hd hγ₀ hγ₁ hb _)
    have hy : 0 ≤ (A / (2 * Real.sqrt 2) - Real.sqrt 2 * C_K_top * B) ^ 2 := sq_nonneg _
    have hid : C_K_top * B * A ≤ (1 / 8 : ℝ) * A ^ 2 + (2 * C_K_top ^ 2) * B ^ 2 := by
      have h2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs2 : Real.sqrt 2 ≠ 0 := by positivity
      have hexp : (A / (2 * Real.sqrt 2) - Real.sqrt 2 * C_K_top * B) ^ 2 =
          (1 / 8 : ℝ) * A ^ 2 + (2 * C_K_top ^ 2) * B ^ 2 - C_K_top * B * A := by
        rw [sub_sq, div_pow, mul_pow, mul_pow, mul_pow, h2]
        field_simp [hs2]; ring
      linarith
    calc |∫ v, guoLinearK d γ b gβ v * gβ v|
        ≤ ((1 / 4 : ℝ) * A + C_K_top * B) * A := h_top_K_bd
      _ = (1 / 4 : ℝ) * A ^ 2 + C_K_top * B * A := by ring
      _ ≤ (1 / 4 : ℝ) * A ^ 2 + ((1 / 8 : ℝ) * A ^ 2 + (2 * C_K_top ^ 2) * B ^ 2) := by
          linarith
      _ = (3 / 8 : ℝ) * guoNuNormSq d γ b gβ +
            (2 * C_K_top ^ 2) * guoNuNormSq d γ b (velOnlyMultiDeriv β' g) := by
          rw [← hA_sq, ← hB_sq]; ring
  have hS_bd : |∫ v, (∑ p ∈ S_ν, c_ν p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
        velOnlyMultiDeriv p.2 g v) * gβ v| ≤
      (S_ν.card : ℝ) * η * guoNuNormSq d γ b gβ +
        ∑ p ∈ S_ν, ((C_νp p) ^ 2 / (4 * η)) * guoNuNormSq d γ b (velOnlyMultiDeriv p.2 g) := by
    have heq_f : (fun v ↦ (∑ p ∈ S_ν, c_ν p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
          velOnlyMultiDeriv p.2 g v) * gβ v) =
        fun v ↦ ∑ p ∈ S_ν, (c_ν p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
          velOnlyMultiDeriv p.2 g v) * gβ v := by
      ext v; exact Finset.sum_mul _ _ _
    rw [heq_f, integral_sum_finset S_ν _ fun p hp ↦ (h_ν_terms p hp).1]
    calc |∑ p ∈ S_ν, ∫ v, (c_ν p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
            velOnlyMultiDeriv p.2 g v) * gβ v|
        ≤ ∑ p ∈ S_ν, |∫ v, (c_ν p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
            velOnlyMultiDeriv p.2 g v) * gβ v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ S_ν, (η * guoNuNormSq d γ b gβ +
            ((C_νp p) ^ 2 / (4 * η)) * guoNuNormSq d γ b (velOnlyMultiDeriv p.2 g)) :=
          Finset.sum_le_sum fun p hp ↦ (h_ν_terms p hp).2
      _ = (S_ν.card : ℝ) * η * guoNuNormSq d γ b gβ +
            ∑ p ∈ S_ν, ((C_νp p) ^ 2 / (4 * η)) * guoNuNormSq d γ b (velOnlyMultiDeriv p.2 g) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  have hLK_bd : |∫ v, (L_K.map fun t ↦ guoKSplit d γ b
        (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (velOnlyMultiDeriv t.2.2 g) v).sum * gβ v| ≤
      (L_K.length : ℝ) * η * guoNuNormSq d γ b gβ +
        (L_K.map fun t ↦ ((Real.sqrt C_K_gen * (C_M t.1 * C_M t.2.1)) ^ 2 / (4 * η)) *
          guoNuNormSq d γ b (velOnlyMultiDeriv t.2.2 g)).sum := by
    have heq_f : (fun v ↦ (L_K.map fun t ↦ guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.2 g) v).sum * gβ v) =
        fun v ↦ (L_K.map fun t ↦ guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.2 g) v * gβ v).sum := by
      ext v; exact list_map_sum_mul L_K _ (gβ v)
    rw [heq_f, integral_sum_list L_K _ fun t ht ↦ (h_K_terms t ht).1]
    refine (abs_list_sum_le L_K _).trans ?_
    have hL_pt : ∀ (M : List ((Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ))),
        (∀ t ∈ M, |∫ v, guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.2 g) v * gβ v| ≤
          η * guoNuNormSq d γ b gβ +
            ((Real.sqrt C_K_gen * (C_M t.1 * C_M t.2.1)) ^ 2 / (4 * η)) *
              guoNuNormSq d γ b (velOnlyMultiDeriv t.2.2 g)) →
        (M.map fun t ↦ |∫ v, guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.2 g) v * gβ v|).sum ≤
          (M.length : ℝ) * η * guoNuNormSq d γ b gβ +
            (M.map fun t ↦ ((Real.sqrt C_K_gen * (C_M t.1 * C_M t.2.1)) ^ 2 / (4 * η)) *
              guoNuNormSq d γ b (velOnlyMultiDeriv t.2.2 g)).sum := by
      intro M hM
      induction M with
      | nil => simp
      | cons t M' ihM =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have h1 := hM t (by simp)
        have h2 := ihM (fun s hs ↦ hM s (by simp [hs]))
        linarith
    exact hL_pt L_K fun t ht ↦ (h_K_terms t ht).2
  have heta_tot : ((S_ν.card : ℝ) + (L_K.length : ℝ)) * η ≤ (1 / 8 : ℝ) := by
    have hm_pos : (0 : ℝ) < (m_tot : ℝ) := by positivity
    have hcard : (S_ν.card : ℝ) + (L_K.length : ℝ) ≤ (m_tot : ℝ) := by
      dsimp only [m_tot, Sν_list]
      rw [Finset.length_toList]
      exact_mod_cast (by omega : S_ν.card + L_K.length ≤ S_ν.card + L_K.length + 1)
    calc ((S_ν.card : ℝ) + (L_K.length : ℝ)) * η
        ≤ (m_tot : ℝ) * (1 / (8 * (m_tot : ℝ))) := mul_le_mul_of_nonneg_right hcard hη_pos.le
      _ = 1 / 8 := by field_simp [hm_pos.ne']
  have hS_list_eq : (∑ p ∈ S_ν, ((C_νp p) ^ 2 / (4 * η)) *
        guoNuNormSq d γ b (velOnlyMultiDeriv p.2 g)) =
      (Sν_list.map fun p ↦ ((C_νp p) ^ 2 / (4 * η)) *
        guoNuNormSq d γ b (velOnlyMultiDeriv p.2 g)).sum := by
    dsimp only [Sν_list]
    rw [Finset.sum_map_toList]
  have hrem_compare :
      (2 * C_K_top ^ 2) * guoNuNormSq d γ b (velOnlyMultiDeriv β' g) +
        (∑ p ∈ S_ν, ((C_νp p) ^ 2 / (4 * η)) *
          guoNuNormSq d γ b (velOnlyMultiDeriv p.2 g)) +
        (L_K.map fun t ↦ ((Real.sqrt C_K_gen * (C_M t.1 * C_M t.2.1)) ^ 2 / (4 * η)) *
          guoNuNormSq d γ b (velOnlyMultiDeriv t.2.2 g)).sum ≤
      (all_lower.map fun α ↦ c_rem α * guoNuNormSq d γ b (velOnlyMultiDeriv α g)).sum := by
    have h1 : (2 * C_K_top ^ 2) * guoNuNormSq d γ b (velOnlyMultiDeriv β' g) ≤
        c_rem β' * guoNuNormSq d γ b (velOnlyMultiDeriv β' g) := by
      refine mul_le_mul_of_nonneg_right ?_ (guoNuNormSq_nonneg hd hγ₀ hγ₁ hb _)
      have hs1 : 0 ≤ ∑ p ∈ S_ν, if p.2 = β' then (C_νp p) ^ 2 / (4 * η) else 0 :=
        Finset.sum_nonneg fun p _ ↦ by split_ifs <;> positivity
      have hs2 : 0 ≤ (L_K.map fun t ↦ if t.2.2 = β' then
          (Real.sqrt C_K_gen * (C_M t.1 * C_M t.2.1)) ^ 2 / (4 * η) else 0).sum :=
        list_map_sum_nonneg L_K _ fun t _ ↦ by split_ifs <;> positivity
      dsimp only [c_rem]; simp only [↓reduceIte]; linarith
    have h2 : (Sν_list.map fun p ↦ ((C_νp p) ^ 2 / (4 * η)) *
          guoNuNormSq d γ b (velOnlyMultiDeriv p.2 g)).sum ≤
        (list_ν.map fun α ↦ c_rem α * guoNuNormSq d γ b (velOnlyMultiDeriv α g)).sum := by
      dsimp only [list_ν]
      rw [List.map_map]
      have hsingle : ∀ p ∈ S_ν, ((C_νp p) ^ 2 / (4 * η)) ≤ c_rem p.2 := fun p hp ↦ by
        have h_le : ((C_νp p) ^ 2 / (4 * η)) ≤
            ∑ q ∈ S_ν, if q.2 = p.2 then (C_νp q) ^ 2 / (4 * η) else 0 := by
          have h1 := Finset.single_le_sum (f := fun q ↦
            if q.2 = p.2 then (C_νp q) ^ 2 / (4 * η) else 0) (fun q _ ↦ by
            split_ifs <;> positivity) hp
          simpa using h1
        have h0a : (0 : ℝ) ≤ (if p.2 = β' then 2 * C_K_top ^ 2 else 0) := by
          split_ifs <;> positivity
        have h0b : (0 : ℝ) ≤ (L_K.map fun t ↦ if t.2.2 = p.2 then
            (Real.sqrt C_K_gen * (C_M t.1 * C_M t.2.1)) ^ 2 / (4 * η) else 0).sum :=
          list_map_sum_nonneg L_K _ fun t _ ↦ by split_ifs <;> positivity
        dsimp only [c_rem]; linarith
      refine list_map_sum_le Sν_list _ _ fun p hp ↦ ?_
      have hpS : p ∈ S_ν := by simpa [Sν_list] using hp
      exact mul_le_mul_of_nonneg_right (hsingle p hpS) (guoNuNormSq_nonneg hd hγ₀ hγ₁ hb _)
    have h3 : (L_K.map fun t ↦ ((Real.sqrt C_K_gen * (C_M t.1 * C_M t.2.1)) ^ 2 / (4 * η)) *
          guoNuNormSq d γ b (velOnlyMultiDeriv t.2.2 g)).sum ≤
        (list_K.map fun α ↦ c_rem α * guoNuNormSq d γ b (velOnlyMultiDeriv α g)).sum := by
      dsimp only [list_K]
      rw [List.map_map]
      have hsingle : ∀ t ∈ L_K,
          ((Real.sqrt C_K_gen * (C_M t.1 * C_M t.2.1)) ^ 2 / (4 * η)) ≤ c_rem t.2.2 := fun t ht ↦ by
        have h0a : (0 : ℝ) ≤ (if t.2.2 = β' then 2 * C_K_top ^ 2 else 0) := by
          split_ifs <;> positivity
        have h0b : 0 ≤ ∑ p ∈ S_ν, if p.2 = t.2.2 then (C_νp p) ^ 2 / (4 * η) else 0 :=
          Finset.sum_nonneg fun p _ ↦ by split_ifs <;> positivity
        have hle := list_map_single_le_sum L_K
          (fun s ↦ if s.2.2 = t.2.2 then
            (Real.sqrt C_K_gen * (C_M s.1 * C_M s.2.1)) ^ 2 / (4 * η) else 0)
          (fun s _ ↦ by split_ifs <;> positivity) ht
        simp only [↓reduceIte] at hle
        dsimp only [c_rem]; linarith
      refine list_map_sum_le L_K _ _ fun t ht ↦ ?_
      exact mul_le_mul_of_nonneg_right (hsingle t ht) (guoNuNormSq_nonneg hd hγ₀ hγ₁ hb _)
    dsimp only [all_lower]
    rw [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
    rw [hS_list_eq]
    linarith
  have hS_le := (abs_le.mp hS_bd).1
  have hLK_le := (abs_le.mp hLK_bd).2
  have hK_le := (abs_le.mp hK_top_num).2
  have h_nn_nu : 0 ≤ guoNuNormSq d γ b gβ := guoNuNormSq_nonneg hd hγ₀ hγ₁ hb _
  have h_eta_term : ((S_ν.card : ℝ) + (L_K.length : ℝ)) * η * guoNuNormSq d γ b gβ ≤
      (1 / 8 : ℝ) * guoNuNormSq d γ b gβ := mul_le_mul_of_nonneg_right heta_tot h_nn_nu
  have h_rem_bd := hCβ_bd (fun α hα ↦ hg_nu α hα.le)
  dsimp only [gβ] at h_split_int hK_le hS_le hLK_le h_eta_term
  linarith

end CoerciveL

end MeasureTheory
