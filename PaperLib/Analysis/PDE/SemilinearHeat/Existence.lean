module

public import PaperLib.Analysis.PDE.SemilinearHeat.WeakMild

/-!
# Global Mild Existence, Uniqueness, and Comparison for 1D Semilinear Heat Equations

Global well-posedness, weighted stability, shifted-Duhamel equivalence, monotonicity, comparison,
and automatic joint continuity for the one-dimensional semilinear heat equation
$\partial_t u - \partial_{xx} u = F(t, x, u(t, x))$ on $[0, \infty) \times \mathbb{R}$,
building directly on `TauCeti.PDE.IsGlobalDuhamelSolution`.
All declarations live in `TauCeti.PDE`.

## Main declarations

* `continuousOn_heatCauchyPotential_Ioi`, `continuousOn_heatDuhamelPotential_Ici`,
  `IsGlobalDuhamelSolution.continuousOn_Ioi`, `IsGlobalDuhamelSolution.continuousOn_Ici`:
  automatic joint continuity on $(0, \infty) \times \mathbb{R}$ (and $[0, \infty) \times \mathbb{R}$
  when $u_0$ is continuous).
* `abs_sub_le_of_isGlobalDuhamelSolution`, `eq_of_isGlobalDuhamelSolution`,
  `eq_of_isGlobalDuhamelSolution_mem_Icc`: exponentially weighted stability and global uniqueness.
* `shiftedDuhamelOp`, `shiftedDuhamelOp_def`, `shiftedDuhamelOp_zero`: $e^{-K t}$-shifted
  Duhamel operator.
* `heatCauchyPotential_heatDuhamelPotential`, `duhamel_iff_shiftedDuhamel`,
  `isGlobalDuhamelSolution_iff_shiftedDuhamel`: exact equivalence between standard and shifted
  Duhamel formulations for all $K \in \mathbb{R}$.
* `shiftedDuhamelOp_mono`, `shiftedDuhamelOp_mem_Icc`, `shiftedDuhamelOp_mem_Icc_zero_one`:
  order-preservation and invariant-interval preservation.
* `le_of_isGlobalDuhamelSolution_le`, `le_of_isGlobalDuhamelSolution_le_of_lipschitz`:
  global Duhamel comparison principle.
* `exists_isGlobalDuhamelSolution_mem_Icc`, `exists_isGlobalDuhamelSolution_mem_Icc_zero_one`:
  global existence, uniqueness, $[a, b]$- / $[0, 1]$-invariance, and joint continuity via monotone
  shifted-Duhamel Picard iteration and slab gluing.
* `exists_isGlobalDuhamelSolution_fisherKPP`: concrete Fisher--KPP ($F = u(1 - u)$) witness.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Real Set Filter Topology
open scoped Convolution Interval

/-! ### Shared Private Helpers -/

private lemma abs_heatCauchyPotential_le {g : ℝ → ℝ} {M : ℝ} (hM : ∀ y, |g y| ≤ M) (t x : ℝ) :
    |TauCeti.heatCauchyPotential g t x| ≤ M :=
  (TauCeti.norm_heatCauchyPotential_le (E := ℝ) (F := ℝ) hM t x :)

private lemma heatCauchyPotential_const_mul (c : ℝ) (g : ℝ → ℝ) (t x : ℝ) :
    TauCeti.heatCauchyPotential (fun y ↦ c * g y) t x = c * TauCeti.heatCauchyPotential g t x :=
  TauCeti.heatCauchyPotential_smul c g t x

private lemma abs_le_max_abs_of_mem_Icc {a b z : ℝ} (hz : z ∈ Icc a b) :
    |z| ≤ max |a| |b| :=
  abs_le.mpr ⟨by linarith [hz.1, neg_le_abs a, le_max_left |a| |b|],
    by linarith [hz.2, le_abs_self b, le_max_right |a| |b|]⟩

private lemma abs_add_const_mul_le {a b c Ma Mb : ℝ} (ha : |a| ≤ Ma) (hb : |b| ≤ Mb) :
    |a + c * b| ≤ Ma + |c| * max Mb 0 :=
  (abs_add_le _ _).trans (add_le_add ha (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb.trans (le_max_left _ _)) (abs_nonneg c)))

private lemma abs_le_lip_of_sign_Icc {f : ℝ → ℝ} {a b L z : ℝ} (hab : a ≤ b) (hL : 0 ≤ L)
    (hfa : 0 ≤ f a) (hfb : f b ≤ 0) (hz : z ∈ Icc a b)
    (hLip : ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b, |f z₁ - f z₂| ≤ L * |z₁ - z₂|) :
    |f z| ≤ L * (b - a) := by
  have h1 := hLip z hz b ⟨hab, le_rfl⟩; have h2 := hLip a ⟨le_rfl, hab⟩ z hz
  rw [abs_of_nonpos (sub_nonpos.mpr hz.2)] at h1; rw [abs_of_nonpos (sub_nonpos.mpr hz.1)] at h2
  have hm1 := mul_le_mul_of_nonneg_left (show z - a ≤ b - a by linarith [hz.2]) hL
  have hm2 := mul_le_mul_of_nonneg_left (show b - z ≤ b - a by linarith [hz.1]) hL
  exact abs_le.mpr ⟨by linarith [(le_abs_self _).trans h2], by linarith [(le_abs_self _).trans h1]⟩

private lemma exp_weighted_sup_le {φ : ℝ → ℝ → ℝ} {T M lam α A : ℝ}
    (hT : 0 ≤ T) (hlam : 0 < lam) (hα : α < 1)
    (hnn : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ φ t x) (hbdd : ∀ t ∈ Icc 0 T, ∀ x, φ t x ≤ M)
    (hstep : ∀ D : ℝ, 0 ≤ D → (∀ s ∈ Icc 0 T, ∀ y, φ s y ≤ D * Real.exp (lam * s)) →
      ∀ t ∈ Icc 0 T, ∀ x, Real.exp (-lam * t) * φ t x ≤ A + α * D) :
    ∀ t ∈ Icc 0 T, ∀ x, Real.exp (-lam * t) * φ t x ≤ A / (1 - α) := by
  set S : Set ℝ := {r | ∃ t ∈ Icc 0 T, ∃ x : ℝ, r = Real.exp (-lam * t) * φ t x}
  have hSne : S.Nonempty := ⟨_, 0, ⟨le_rfl, hT⟩, 0, rfl⟩
  have hSbdd : BddAbove S := ⟨max M 0, by
    rintro _ ⟨t, ht, x, rfl⟩
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
      ((hbdd t ht x).trans (le_max_left _ _)) (hnn t ht x) zero_le_one).trans_eq (one_mul _)⟩
  set D : ℝ := sSup S
  have hD_nn : 0 ≤ D := (mul_nonneg (Real.exp_pos _).le (hnn 0 ⟨le_rfl, hT⟩ 0)).trans
    (le_csSup hSbdd ⟨0, ⟨le_rfl, hT⟩, 0, rfl⟩)
  have hD_bd : ∀ s ∈ Icc 0 T, ∀ y, φ s y ≤ D * Real.exp (lam * s) := fun s hs y ↦ by
    have h1 : Real.exp (-lam * s) * φ s y ≤ D := le_csSup hSbdd ⟨s, hs, y, rfl⟩
    have hc : Real.exp (lam * s) * Real.exp (-lam * s) = 1 := by rw [← Real.exp_add]; simp
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (lam * s)).le
    rw [← mul_assoc, hc, one_mul, mul_comm] at h2; exact h2
  have hD_le : D ≤ A + α * D :=
    csSup_le hSne fun _ ⟨t, ht, x, hr⟩ ↦ hr ▸ hstep D hD_nn hD_bd t ht x
  exact fun t ht x ↦ (le_csSup hSbdd ⟨t, ht, x, rfl⟩).trans
    (by rw [le_div_iff₀ (sub_pos.mpr hα)]; linarith)

/-! ### Section 1: Heat Kernel Estimates and Joint Continuity -/

section Continuity

private lemma integrable_heatKernel_one_mul_of_bdd {g : ℝ → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ᵐ y, |g y| ≤ M) (t x : ℝ) :
    Integrable (fun y : ℝ ↦ TauCeti.heatKernel 1 y * g (x - √t * y)) volume := by
  by_cases ht : √t = 0
  · simpa only [ht, zero_mul, sub_zero] using
      (TauCeti.integrable_heatKernel (E := ℝ) one_pos).mul_const (g x)
  · have hmap : QuasiMeasurePreserving (fun y : ℝ ↦ x - √t * y) volume volume :=
      (quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure ℝ) x).comp
        (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) ht)
    refine ((TauCeti.integrable_heatKernel (E := ℝ) one_pos).mul_const M).mono'
      (((TauCeti.contDiff_heatKernel (E := ℝ) (k := 0) 1).continuous.aestronglyMeasurable).mul
        (hg.comp_quasiMeasurePreserving hmap)) (hmap.ae hM |>.mono fun y hy ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos one_pos y).le]
    exact mul_le_mul_of_nonneg_left hy (TauCeti.heatKernel_pos one_pos y).le

private lemma heatCauchyPotential_add_ae {g₁ g₂ : ℝ → ℝ} {M₁ M₂ : ℝ}
    (hg₁ : AEStronglyMeasurable g₁ volume) (hM₁ : ∀ᵐ y, |g₁ y| ≤ M₁)
    (hg₂ : AEStronglyMeasurable g₂ volume) (hM₂ : ∀ᵐ y, |g₂ y| ≤ M₂) (t x : ℝ) :
    TauCeti.heatCauchyPotential (fun y ↦ g₁ y + g₂ y) t x =
      TauCeti.heatCauchyPotential g₁ t x + TauCeti.heatCauchyPotential g₂ t x := by
  simp only [TauCeti.heatCauchyPotential_def, smul_eq_mul, mul_add]
  exact integral_add (integrable_heatKernel_one_mul_of_bdd hg₁ hM₁ t x)
    (integrable_heatKernel_one_mul_of_bdd hg₂ hM₂ t x)

private lemma heatCauchyPotential_sub_ae {g₁ g₂ : ℝ → ℝ} {M₁ M₂ : ℝ}
    (hg₁ : AEStronglyMeasurable g₁ volume) (hM₁ : ∀ᵐ y, |g₁ y| ≤ M₁)
    (hg₂ : AEStronglyMeasurable g₂ volume) (hM₂ : ∀ᵐ y, |g₂ y| ≤ M₂) (t x : ℝ) :
    TauCeti.heatCauchyPotential (fun y ↦ g₁ y - g₂ y) t x =
      TauCeti.heatCauchyPotential g₁ t x - TauCeti.heatCauchyPotential g₂ t x := by
  simp only [TauCeti.heatCauchyPotential_def, smul_eq_mul, mul_sub]
  exact integral_sub (integrable_heatKernel_one_mul_of_bdd hg₁ hM₁ t x)
    (integrable_heatKernel_one_mul_of_bdd hg₂ hM₂ t x)

private lemma stronglyMeasurable_heatCauchyPotential_uncurry {u₀ : ℝ → ℝ}
    (hu₀_m : StronglyMeasurable u₀) :
    StronglyMeasurable (fun p : ℝ × ℝ ↦ TauCeti.heatCauchyPotential u₀ p.1 p.2) :=
  (show (fun p : ℝ × ℝ ↦ TauCeti.heatCauchyPotential u₀ p.1 p.2) =
    fun p ↦ ∫ y : ℝ, TauCeti.heatKernel 1 y * u₀ (p.2 - √p.1 * y) from
    funext fun p ↦ TauCeti.heatCauchyPotential_def u₀ p.1 p.2) ▸
  ((((TauCeti.contDiff_heatKernel (E := ℝ) (k := 0) 1).continuous.stronglyMeasurable
    ).comp_measurable measurable_snd).mul (hu₀_m.comp_measurable (measurable_fst.snd.sub
      ((Real.continuous_sqrt.measurable.comp measurable_fst.fst).mul measurable_snd)))
  ).integral_prod_right' (ν := volume)

private lemma stronglyMeasurable_heatCauchyPotential_comp {h : ℝ → ℝ → ℝ}
    (hh : StronglyMeasurable (Function.uncurry h)) (t : ℝ) :
    StronglyMeasurable (fun q : ℝ × ℝ ↦ TauCeti.heatCauchyPotential (h q.2) (t - q.2) q.1) :=
  (show (fun q : ℝ × ℝ ↦ TauCeti.heatCauchyPotential (h q.2) (t - q.2) q.1) =
    fun q ↦ ∫ z : ℝ, TauCeti.heatKernel 1 z * h q.2 (q.1 - √(t - q.2) * z) from
    funext fun q ↦ TauCeti.heatCauchyPotential_def (h q.2) (t - q.2) q.1) ▸
  ((((TauCeti.contDiff_heatKernel (E := ℝ) (k := 0) 1).continuous.stronglyMeasurable
    ).comp_measurable measurable_snd).mul (hh.comp_measurable (measurable_fst.snd.prodMk
      (measurable_fst.fst.sub ((Real.continuous_sqrt.measurable.comp
        (measurable_const.sub measurable_fst.snd)).mul measurable_snd))))
  ).integral_prod_right' (ν := volume)

private lemma heatDuhamelPotential_eq_integral_heatCauchyPotential {f : ℝ → ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (x : ℝ) :
    TauCeti.heatDuhamelPotential f t x =
      ∫ s in (0 : ℝ)..t, TauCeti.heatCauchyPotential (f s) (t - s) x := by
  rw [TauCeti.heatDuhamelPotential_def]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le ht, ← restrict_Ioo_eq_restrict_Ioc]
  exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
    (TauCeti.heatCauchyPotential_eq_convolution (f s) (sub_pos.mpr hs.2) x).symm

private lemma intervalIntegrable_heatCauchyPotential {g : ℝ → ℝ → ℝ} {t T M : ℝ}
    (hg_m : StronglyMeasurable (Function.uncurry g))
    (hg_b : ∀ s ∈ Icc 0 T, ∀ y, |g s y| ≤ M) (ht : t ∈ Icc 0 T) (x : ℝ) :
    IntervalIntegrable (fun s ↦ TauCeti.heatCauchyPotential (g s) (t - s) x) volume 0 t := by
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · exact IntervalIntegrable.refl
  have hi := TauCeti.intervalIntegrable_heatKernel_convolution (E := ℝ) (F := ℝ) (M := M) hg_m
    ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs ↦ ae_of_all _ fun y ↦ by
      simpa [Real.norm_eq_abs] using hg_b s ⟨hs.1.le, hs.2.le.trans ht.2⟩ y)) ht_pos x
  refine ⟨hi.1.congr ?_, by rw [Ioc_eq_empty (not_lt.mpr ht_pos.le)]; exact integrableOn_empty⟩
  rw [← restrict_Ioo_eq_restrict_Ioc]
  exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
    (TauCeti.heatCauchyPotential_eq_convolution (g s) (sub_pos.mpr hs.2) x).symm

private lemma integral_exp_shifted (c r t : ℝ) :
    ∫ s in r..t, c * Real.exp (-c * (t - s)) = 1 - Real.exp (-c * (t - r)) := by
  have hd : ∀ s ∈ uIcc r t,
      HasDerivAt (fun τ ↦ Real.exp (-c * (t - τ))) (c * Real.exp (-c * (t - s))) s := fun s _ ↦ by
    simpa [mul_comm] using (show HasDerivAt (fun τ ↦ -c * (t - τ)) c s by
      simpa using ((hasDerivAt_id s).const_sub t).const_mul (-c)).exp
  simpa [sub_self, mul_zero, Real.exp_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable r t)

/-- **Joint continuity of the Cauchy heat potential at positive times.** For bounded measurable
$u_0 : \mathbb{R} \to \mathbb{R}$, $(t, x) \mapsto (\mathcal{S} u_0)(t, x)$ is jointly continuous
on $(0, \infty) \times \mathbb{R}$. -/
theorem continuousOn_heatCauchyPotential_Ioi {u₀ : ℝ → ℝ} {M : ℝ}
    (hum : AEStronglyMeasurable u₀ volume) (hM : ∀ y, |u₀ y| ≤ M) :
    ContinuousOn (Function.uncurry (TauCeti.heatCauchyPotential u₀)) (Ioi 0 ×ˢ univ) := by
  intro ⟨t₀, x₀⟩ hp
  have ht₀ : 0 < t₀ := hp.1
  have hτ : 0 < t₀ / 2 := half_pos ht₀
  set v : ℝ → ℝ := TauCeti.heatCauchyPotential u₀ (t₀ / 2)
  have hv_cont : Continuous v := by
    rw [show v = TauCeti.heatKernel (t₀ / 2) ⋆ u₀ from
      TauCeti.heatCauchyPotential_eq_convolution_fun u₀ hτ]
    exact (TauCeti.contDiff_heatKernel_convolution hτ (ae_of_all _ hM)).continuous
  have hcont : Continuous (fun q : ℝ × ℝ ↦ TauCeti.heatCauchyPotential v (q.1 - t₀ / 2) q.2) :=
    (TauCeti.continuous_heatCauchyPotential hv_cont
      (TauCeti.norm_heatCauchyPotential_le hM (t₀ / 2))).comp
      ((continuous_fst.sub continuous_const).prodMk continuous_snd)
  refine (hcont.continuousAt.congr (eventually_of_mem
    ((isOpen_lt continuous_const continuous_fst).mem_nhds (by linarith : t₀ / 2 < t₀))
    fun q (hq : t₀ / 2 < q.1) ↦ ?_)).continuousWithinAt
  have hs := heatCauchyPotential_semigroup hum (ae_of_all _ hM) (sub_nonneg.mpr hq.le) hτ.le q.2
  rwa [sub_add_cancel] at hs

private lemma heatDuhamel_eq_setIntegral_Ioc {f : ℝ → ℝ → ℝ} {t T : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) (x : ℝ) :
    TauCeti.heatDuhamelPotential f t x = ∫ r in Ioc 0 T,
      if r < t then TauCeti.heatCauchyPotential (f r) (t - r) x else 0 := by
  rw [heatDuhamelPotential_eq_integral_heatCauchyPotential ht x,
    intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
  have hset : Ioc 0 T ∩ Iio t = Ioo 0 t := Set.ext fun r ↦
    ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le.trans htT⟩, h2⟩⟩
  rw [← hset, ← setIntegral_indicator measurableSet_Iio]
  exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by by_cases h : r < t <;> simp [h]

/-- **Joint continuity of the Duhamel heat potential on $[0, \infty) \times \mathbb{R}$.** For any
jointly strongly measurable forcing $f$ uniformly bounded on each slab $[0, T] \times \mathbb{R}$,
$(t, x) \mapsto (\mathcal{D} f)(t, x)$ is jointly continuous on $[0, \infty) \times \mathbb{R}$. -/
theorem continuousOn_heatDuhamelPotential_Ici {f : ℝ → ℝ → ℝ}
    (hf : StronglyMeasurable (Function.uncurry f))
    (hbdd : ∀ T > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x : ℝ, |f t x| ≤ M) :
    ContinuousOn (Function.uncurry (TauCeti.heatDuhamelPotential f)) (Ici 0 ×ˢ univ) := by
  intro ⟨t₀, x₀⟩ hp
  have ht₀ : 0 ≤ t₀ := hp.1
  set T : ℝ := t₀ + 1; obtain ⟨M₀, hM₀⟩ := hbdd T (by linarith)
  set M : ℝ := max M₀ 0
  have hM : ∀ s ∈ Icc 0 T, ∀ y : ℝ, |f s y| ≤ M := fun s hs y ↦ (hM₀ s hs y).trans (le_max_left _ _)
  set F : (ℝ × ℝ) → ℝ → ℝ := fun q r ↦
    if r < q.1 then TauCeti.heatCauchyPotential (f r) (q.1 - r) q.2 else 0
  have hcont : ContinuousAt (fun q : ℝ × ℝ ↦ ∫ r in Ioc 0 T, F q r) (t₀, x₀) := by
    refine continuousAt_of_dominated
      (Eventually.of_forall fun q ↦ (((stronglyMeasurable_heatCauchyPotential_comp hf q.1
        ).comp_measurable (measurable_const.prodMk measurable_id)).piecewise
        (measurableSet_Iio (a := q.1)) stronglyMeasurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun q ↦ (ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ by
        simp only [F, Real.norm_eq_abs]; split_ifs
        · exact abs_heatCauchyPotential_le (fun y ↦ hM r ⟨hr.1.le, hr.2⟩ y) (q.1 - r) q.2
        · rw [abs_zero]; exact le_max_right M₀ 0)
      (integrableOn_const (C := M) (by simp)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (ae_iff.mpr (by simp : volume ({r : ℝ | ¬r ≠ t₀}) = 0))] with r hr hne
    rcases hne.lt_or_gt with hlt | hgt
    · have hca := (continuousOn_heatCauchyPotential_Ioi (u₀ := f r) (M := M)
          (hf.comp_measurable measurable_prodMk_left).aestronglyMeasurable
          (fun y ↦ hM r ⟨hr.1.le, hr.2⟩ y) (t₀ - r, x₀) ⟨sub_pos.mpr hlt, mem_univ _⟩).continuousAt
          ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨sub_pos.mpr hlt, mem_univ _⟩)
      have hS : ContinuousAt (fun q : ℝ × ℝ ↦
          TauCeti.heatCauchyPotential (f r) (q.1 - r) q.2) (t₀, x₀) :=
        ContinuousAt.comp (g := Function.uncurry (TauCeti.heatCauchyPotential (f r)))
          (f := fun q : ℝ × ℝ ↦ (q.1 - r, q.2)) hca (by fun_prop)
      exact hS.congr (eventually_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds hlt)
        fun q (hq : r < q.1) ↦ by change _ = F q r; simp only [F, hq, ↓reduceIte])
    · exact (continuousAt_const (y := (0 : ℝ))).congr (eventually_of_mem
        ((isOpen_lt continuous_fst continuous_const).mem_nhds hgt) fun q (hq : q.1 < r) ↦ by
          change (0 : ℝ) = F q r; simp only [F, not_lt.mpr hq.le, ↓reduceIte])
  refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_
    (heatDuhamel_eq_setIntegral_Ioc ht₀ (by linarith) x₀)
  filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_fst continuous_const).mem_nhds
    (show t₀ < T by linarith)), self_mem_nhdsWithin] with q (hqlt : q.1 < T) hqmem
  exact heatDuhamel_eq_setIntegral_Ioc hqmem.1 hqlt.le q.2

/-- Every global Duhamel solution is automatically jointly continuous on
$(0, \infty) \times \mathbb{R}$. -/
theorem IsGlobalDuhamelSolution.continuousOn_Ioi {F : ℝ → ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsGlobalDuhamelSolution F u₀ u) :
    ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ univ) := by
  obtain ⟨M₀, hM₀⟩ := hu.bdd_initial
  exact ((continuousOn_heatCauchyPotential_Ioi hu.stronglyMeasurable_initial.aestronglyMeasurable
    hM₀).add ((continuousOn_heatDuhamelPotential_Ici hu.2.2.1 hu.2.2.2.1).mono
    (Set.prod_mono Ioi_subset_Ici_self Subset.rfl))).congr fun p hp ↦ hu.2.2.2.2 p.1 hp.1.le p.2

/-- If the initial datum $u_0$ is continuous, every global Duhamel solution is jointly continuous
on $[0, \infty) \times \mathbb{R}$. -/
theorem IsGlobalDuhamelSolution.continuousOn_Ici {F : ℝ → ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsGlobalDuhamelSolution F u₀ u) (huc : Continuous u₀) :
    ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ) := by
  obtain ⟨M₀, hM₀⟩ := hu.bdd_initial
  exact ((TauCeti.continuous_heatCauchyPotential huc hM₀).continuousOn.add
    (continuousOn_heatDuhamelPotential_Ici hu.2.2.1 hu.2.2.2.1)).congr fun p hp ↦
      hu.2.2.2.2 p.1 hp.1 p.2

end Continuity

/-! ### Section 2: Weighted Stability and Global Uniqueness -/

section Uniqueness

private lemma abs_sub_le_weighted_of_slab_duhamel {F : ℝ → ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} {T M₀ Mu Mv MFu MFv L K : ℝ} (hT : 0 ≤ T) (hM₀ : 0 ≤ M₀) (hL : 0 ≤ L)
    (hLK : L < K) (hu₀_m : StronglyMeasurable u₀) (hu₀_b : ∀ y, |u₀ y| ≤ Mu)
    (hv₀_m : StronglyMeasurable v₀) (hv₀_b : ∀ y, |v₀ y| ≤ Mv)
    (hu_b : ∀ t ∈ Icc 0 T, ∀ x, |u t x| ≤ Mu) (hv_b : ∀ t ∈ Icc 0 T, ∀ x, |v t x| ≤ Mv)
    (hFu_m : StronglyMeasurable (Function.uncurry fun s y ↦ F s y (u s y)))
    (hFu_b : ∀ t ∈ Icc 0 T, ∀ x, |F t x (u t x)| ≤ MFu)
    (hFv_m : StronglyMeasurable (Function.uncurry fun s y ↦ F s y (v s y)))
    (hFv_b : ∀ t ∈ Icc 0 T, ∀ x, |F t x (v t x)| ≤ MFv)
    (hu_eq : ∀ t ∈ Icc 0 T, ∀ x, u t x = TauCeti.heatCauchyPotential u₀ t x +
      TauCeti.heatDuhamelPotential (fun s y ↦ F s y (u s y)) t x)
    (hv_eq : ∀ t ∈ Icc 0 T, ∀ x, v t x = TauCeti.heatCauchyPotential v₀ t x +
      TauCeti.heatDuhamelPotential (fun s y ↦ F s y (v s y)) t x)
    (hinit : ∀ y, |u₀ y - v₀ y| ≤ M₀)
    (hF : ∀ t ∈ Ioo 0 T, ∀ x, |F t x (u t x) - F t x (v t x)| ≤ L * |u t x - v t x|) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ, Real.exp (-K * t) * |u t x - v t x| ≤ K / (K - L) * M₀ := by
  have hK : 0 < K := lt_of_le_of_lt hL hLK
  have hres := exp_weighted_sup_le (φ := fun t x ↦ |u t x - v t x|) (M := max Mu 0 + max Mv 0)
    (lam := K) (α := L / K) (A := M₀) hT hK ((div_lt_one hK).mpr hLK) (fun _ _ _ ↦ abs_nonneg _)
    (fun t ht x ↦ (abs_sub _ _).trans (add_le_add ((hu_b t ht x).trans (le_max_left _ _))
      ((hv_b t ht x).trans (le_max_left _ _)))) fun D hD_nn hD_bd t ht x ↦ by
    have hinit_b : |TauCeti.heatCauchyPotential u₀ t x -
        TauCeti.heatCauchyPotential v₀ t x| ≤ M₀ := by
      rw [← heatCauchyPotential_sub_ae hu₀_m.aestronglyMeasurable (ae_of_all _ hu₀_b)
        hv₀_m.aestronglyMeasurable (ae_of_all _ hv₀_b)]
      exact abs_heatCauchyPotential_le hinit t x
    have hduh := norm_heatDuhamelPotential_sub_le_exp_weighted (E := ℝ) (F := ℝ)
      (f := fun s y ↦ F s y (u s y)) (g := fun s y ↦ F s y (v s y))
      (M₁ := MFu) (M₂ := MFv) (C := L * D) (K := K) (t := t) hFu_m
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs ↦ ae_of_all _ fun y ↦
        hFu_b s ⟨hs.1.le, hs.2.le.trans ht.2⟩ y)) hFv_m
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs ↦ ae_of_all _ fun y ↦
        hFv_b s ⟨hs.1.le, hs.2.le.trans ht.2⟩ y)) hK ht.1
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs ↦ ae_of_all _ fun y ↦
        (hF s ⟨hs.1, hs.2.trans_le ht.2⟩ y).trans (by
          simpa [mul_assoc] using mul_le_mul_of_nonneg_left
            (hD_bd s ⟨hs.1.le, hs.2.le.trans ht.2⟩ y) hL))) x
    have htri : |u t x - v t x| ≤
        |TauCeti.heatCauchyPotential u₀ t x - TauCeti.heatCauchyPotential v₀ t x| +
        |TauCeti.heatDuhamelPotential (fun s y ↦ F s y (u s y)) t x -
          TauCeti.heatDuhamelPotential (fun s y ↦ F s y (v s y)) t x| := by
      rw [hu_eq t ht x, hv_eq t ht x]; simpa [add_sub_add_comm] using abs_add_le _ _
    have h1 : Real.exp (-K * t) * |u t x - v t x| ≤
        Real.exp (-K * t) * M₀ + L * D / K * (1 - Real.exp (-K * t)) :=
      (mul_le_mul_of_nonneg_left htri (Real.exp_pos (-K * t)).le).trans <| by
        rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_left hinit_b (Real.exp_pos _).le) hduh
    have hexp_le : Real.exp (-K * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    have h2 : L * D / K * (1 - Real.exp (-K * t)) ≤ L / K * D := by
      rw [show L * D / K = L / K * D by ring]
      nlinarith [Real.exp_pos (-K * t), mul_nonneg (div_nonneg hL hK.le) hD_nn]
    nlinarith
  exact fun t ht x ↦ (hres t ht x).trans_eq (by field_simp [hK.ne', (sub_pos.mpr hLK).ne'])

/-- **Exponentially weighted stability bound** for global mild solutions: for $K > L \ge 0$, if
$|u_0 - v_0| \le M_0$ and $|F(t, x, u) - F(t, x, v)| \le L |u - v|$ on $(0, T) \times \mathbb{R}$,
then $e^{-K t} |u(t, x) - v(t, x)| \le \frac{K}{K - L} M_0$ on $[0, T] \times \mathbb{R}$. -/
theorem abs_sub_le_of_isGlobalDuhamelSolution {F : ℝ → ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} {T M₀ L K : ℝ} (hT : 0 ≤ T) (hM₀ : 0 ≤ M₀) (hL : 0 ≤ L) (hLK : L < K)
    (hu : IsGlobalDuhamelSolution F u₀ u) (hv : IsGlobalDuhamelSolution F v₀ v)
    (hinit : ∀ y, |u₀ y - v₀ y| ≤ M₀)
    (hF : ∀ t ∈ Ioo 0 T, ∀ x, |F t x (u t x) - F t x (v t x)| ≤ L * |u t x - v t x|) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ, Real.exp (-K * t) * |u t x - v t x| ≤ K / (K - L) * M₀ := by
  obtain ⟨Mu, hMu⟩ := hu.2.1 (T + 1) (by linarith); obtain ⟨Mv, hMv⟩ := hv.2.1 (T + 1) (by linarith)
  obtain ⟨MFu, hMFu⟩ := hu.2.2.2.1 (T + 1) (by linarith)
  obtain ⟨MFv, hMFv⟩ := hv.2.2.2.1 (T + 1) (by linarith)
  exact abs_sub_le_weighted_of_slab_duhamel hT hM₀ hL hLK hu.stronglyMeasurable_initial
    (fun y ↦ by rw [← hu.initial_eq y]; exact hMu 0 ⟨le_rfl, by linarith⟩ y)
    hv.stronglyMeasurable_initial
    (fun y ↦ by rw [← hv.initial_eq y]; exact hMv 0 ⟨le_rfl, by linarith⟩ y)
    (fun t ht x ↦ hMu t ⟨ht.1, by linarith [ht.2]⟩ x)
    (fun t ht x ↦ hMv t ⟨ht.1, by linarith [ht.2]⟩ x)
    hu.2.2.1 (fun t ht x ↦ hMFu t ⟨ht.1, by linarith [ht.2]⟩ x)
    hv.2.2.1 (fun t ht x ↦ hMFv t ⟨ht.1, by linarith [ht.2]⟩ x)
    (fun t ht x ↦ hu.2.2.2.2 t ht.1 x) (fun t ht x ↦ hv.2.2.2.2 t ht.1 x) hinit hF

/-- **Global uniqueness of bounded mild solutions.** If $u, v$ are global Duhamel solutions with
initial datum $u_0$, and on every slab $(0, T) \times \mathbb{R}$ the reaction satisfies
$|F(t, x, u(t, x)) - F(t, x, v(t, x))| \le L |u(t, x) - v(t, x)|$, then $u = v$ on
$[0, \infty) \times \mathbb{R}$. -/
theorem eq_of_isGlobalDuhamelSolution {F : ℝ → ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : IsGlobalDuhamelSolution F u₀ u) (hv : IsGlobalDuhamelSolution F u₀ v)
    (hLip : ∀ T > 0, ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Ioo 0 T, ∀ x, |F t x (u t x) - F t x (v t x)| ≤ L * |u t x - v t x|) :
    ∀ t ≥ 0, ∀ x : ℝ, u t x = v t x := by
  intro t ht x
  obtain ⟨L, hL, hF⟩ := hLip (t + 1) (by linarith)
  have h := abs_sub_le_of_isGlobalDuhamelSolution (T := t + 1) (M₀ := 0) (L := L) (K := L + 1)
    (by linarith) le_rfl hL (by linarith) hu hv (fun _ ↦ by simp) hF t ⟨ht, by linarith⟩ x
  rw [mul_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right h (Real.exp_pos _)))

/-- **Global uniqueness for $[a, b]$-valued mild solutions** under a locally-in-time Lipschitz
reaction on $[a, b]$. -/
theorem eq_of_isGlobalDuhamelSolution_mem_Icc {F : ℝ → ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} {a b : ℝ}
    (hu : IsGlobalDuhamelSolution F u₀ u) (hv : IsGlobalDuhamelSolution F u₀ v)
    (hu_mem : ∀ t ≥ 0, ∀ x, u t x ∈ Icc a b) (hv_mem : ∀ t ≥ 0, ∀ x, v t x ∈ Icc a b)
    (hLip : ∀ T > 0, ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Icc 0 T, ∀ x, ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b,
        |F t x z₁ - F t x z₂| ≤ L * |z₁ - z₂|) :
    ∀ t ≥ 0, ∀ x : ℝ, u t x = v t x :=
  eq_of_isGlobalDuhamelSolution hu hv fun T hT ↦ by
    obtain ⟨L, hL, hF⟩ := hLip T hT
    exact ⟨L, hL, fun t ht x ↦
      hF t ⟨ht.1.le, ht.2.le⟩ x (u t x) (hu_mem t ht.1.le x) (v t x) (hv_mem t ht.1.le x)⟩

end Uniqueness

/-! ### Section 3: Shifted-Duhamel Operator, Equivalence, and Monotonicity -/

section ShiftedDuhamel

/-- The **exponentially shifted Duhamel operator** with shift parameter $K \in \mathbb{R}$. -/
def shiftedDuhamelOp (K : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.exp (-K * t) * TauCeti.heatCauchyPotential u₀ t x +
    ∫ s in (0 : ℝ)..t, Real.exp (-K * (t - s)) *
      TauCeti.heatCauchyPotential (fun y ↦ F s y (u s y) + K * u s y) (t - s) x

lemma shiftedDuhamelOp_def (K : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    shiftedDuhamelOp K F u₀ u t x =
      Real.exp (-K * t) * TauCeti.heatCauchyPotential u₀ t x +
        ∫ s in (0 : ℝ)..t, Real.exp (-K * (t - s)) *
          TauCeti.heatCauchyPotential (fun y ↦ F s y (u s y) + K * u s y) (t - s) x := rfl

@[simp, grind =]
lemma shiftedDuhamelOp_zero (K : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x : ℝ) :
    shiftedDuhamelOp K F u₀ u 0 x = u₀ x := by simp [shiftedDuhamelOp_def]

private lemma intervalIntegrable_exp_heatCauchyPotential {g : ℝ → ℝ → ℝ} {K t T M : ℝ}
    (hg_m : StronglyMeasurable (Function.uncurry g))
    (hg_b : ∀ s ∈ Icc 0 T, ∀ y, |g s y| ≤ M) (ht : t ∈ Icc 0 T) (x : ℝ) :
    IntervalIntegrable (fun s ↦ Real.exp (-K * (t - s)) *
      TauCeti.heatCauchyPotential (g s) (t - s) x) volume 0 t :=
  (intervalIntegrable_heatCauchyPotential hg_m hg_b ht x).continuousOn_mul
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).continuousOn

/-- **Semigroup–Fubini identity** for `TauCeti.heatCauchyPotential` composed with
`TauCeti.heatDuhamelPotential`. -/
theorem heatCauchyPotential_heatDuhamelPotential {h : ℝ → ℝ → ℝ} {M s t : ℝ}
    (hh : StronglyMeasurable (Function.uncurry h))
    (hM : ∀ r ∈ Icc 0 s, ∀ y : ℝ, |h r y| ≤ M) (hs : 0 ≤ s) (hst : s ≤ t) (x : ℝ) :
    TauCeti.heatCauchyPotential (TauCeti.heatDuhamelPotential h s) (t - s) x =
      ∫ r in (0 : ℝ)..s, TauCeti.heatCauchyPotential (h r) (t - r) x := by
  rw [TauCeti.heatCauchyPotential_def]
  simp_rw [smul_eq_mul, heatDuhamelPotential_eq_integral_heatCauchyPotential hs,
    intervalIntegral.integral_of_le hs]
  set ν : Measure (ℝ × ℝ) := volume.prod (volume.restrict (Ioc 0 s))
  set Φ : ℝ × ℝ → ℝ := fun p ↦ TauCeti.heatKernel 1 p.1 *
    TauCeti.heatCauchyPotential (h p.2) (s - p.2) (x - √(t - s) * p.1)
  have hΦ_sm : StronglyMeasurable Φ :=
    ((TauCeti.contDiff_heatKernel (E := ℝ) (k := 0) 1).continuous.stronglyMeasurable.comp_measurable
      measurable_fst).mul ((stronglyMeasurable_heatCauchyPotential_comp hh s).comp_measurable
      ((measurable_const.sub (measurable_const.mul measurable_fst)).prodMk measurable_snd))
  have hΦ_int : Integrable Φ ν := by
    refine ((TauCeti.integrable_heatKernel one_pos).mul_prod
      (integrableOn_const (C := M) (by simp))).mono' hΦ_sm.aestronglyMeasurable ?_
    have hν : volume.prod (volume.restrict (Ioc 0 s)) =
        (volume.prod volume).restrict ((univ : Set ℝ) ×ˢ Ioc 0 s) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hν]
    refine (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioc)).mono fun p hp ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos one_pos p.1).le]
    exact mul_le_mul_of_nonneg_left (abs_heatCauchyPotential_le
      (fun y ↦ hM p.2 ⟨hp.2.1.le, hp.2.2⟩ y) (s - p.2) _) (TauCeti.heatKernel_pos one_pos p.1).le
  rw [integral_congr_ae (ae_of_all _ fun y ↦ (integral_const_mul _ _).symm)
      (g := fun y ↦ ∫ r in Ioc 0 s, Φ (y, r)),
    ← integral_prod Φ hΦ_int, integral_prod_symm Φ hΦ_int]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
  have hsemi := heatCauchyPotential_semigroup (u₀ := h r) (M := M)
    (hh.comp_measurable measurable_prodMk_left).aestronglyMeasurable
    (ae_of_all _ fun y ↦ hM r ⟨hr.1.le, hr.2⟩ y) (sub_nonneg.mpr hst) (sub_nonneg.mpr hr.2) x
  rw [show t - s + (s - r) = t - r by ring] at hsemi
  simpa only [Φ, TauCeti.heatCauchyPotential_def, smul_eq_mul] using hsemi

private lemma triangle_fubini_exp {φ : ℝ → ℝ} {c t M : ℝ} (ht : 0 ≤ t)
    (hφ_sm : StronglyMeasurable φ) (hφ_b : ∀ r ∈ Ioc 0 t, |φ r| ≤ M) :
    ∫ s in (0 : ℝ)..t, c * Real.exp (-c * (t - s)) * (∫ r in (0 : ℝ)..s, φ r) =
      ∫ r in (0 : ℝ)..t, (1 - Real.exp (-c * (t - r))) * φ r := by
  have he_cont : Continuous (fun s : ℝ ↦ Real.exp (-c * (t - s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
    (continuous_const.mul he_cont).continuousOn
  set μt : Measure ℝ := volume.restrict (Ioc 0 t)
  set ψ : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ p.1 then c * Real.exp (-c * (t - p.1)) * φ p.2 else 0
  have hψ_sm : StronglyMeasurable ψ :=
    (((stronglyMeasurable_const.mul (he_cont.stronglyMeasurable.comp_measurable
      measurable_fst)).mul (hφ_sm.comp_measurable measurable_snd))).piecewise
      (measurableSet_le measurable_snd measurable_fst) stronglyMeasurable_const
  have hψ_int : Integrable ψ (μt.prod μt) := by
    refine (integrable_const (max B 0 * max M 0)).mono' hψ_sm.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    refine (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono fun p hp ↦ ?_
    simp only [ψ, Real.norm_eq_abs]; split_ifs
    · rw [abs_mul]; exact mul_le_mul ((hB p.1 ⟨hp.1.1.le, hp.1.2⟩).trans (le_max_left _ _))
        ((hφ_b p.2 hp.2).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
    · rw [abs_zero]; positivity
  have hL : ∫ p : ℝ × ℝ, ψ p ∂(μt.prod μt) =
      ∫ s in (0 : ℝ)..t, c * Real.exp (-c * (t - s)) * (∫ r in (0 : ℝ)..s, φ r) := by
    rw [integral_prod ψ hψ_int, intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hset : Ioc 0 t ∩ Iic s = Ioc 0 s := by rw [Ioc_inter_Iic, min_eq_right hs.2]
    change ∫ r in Ioc 0 t, (if r ≤ s then c * Real.exp (-c * (t - s)) * φ r else 0) = _
    rw [intervalIntegral.integral_of_le hs.1.le, ← integral_const_mul, ← hset,
      ← setIntegral_indicator measurableSet_Iic]
    exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by by_cases h : r ≤ s <;> simp [h]
  have hR : ∫ p : ℝ × ℝ, ψ p ∂(μt.prod μt) =
      ∫ r in (0 : ℝ)..t, (1 - Real.exp (-c * (t - r))) * φ r := by
    rw [integral_prod_symm ψ hψ_int, intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hset : Ioc 0 t ∩ Ici r = Icc r t := Set.ext fun s ↦
      ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨lt_of_lt_of_le hr.1 h1, h2⟩, h1⟩⟩
    change ∫ s in Ioc 0 t, (if r ≤ s then c * Real.exp (-c * (t - s)) * φ r else 0) = _
    rw [← integral_exp_shifted c r t, ← intervalIntegral.integral_mul_const,
      intervalIntegral.integral_of_le hr.2]
    conv_rhs => rw [← integral_Icc_eq_integral_Ioc, ← hset,
      ← setIntegral_indicator measurableSet_Ici]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by by_cases h : r ≤ s <;> simp [h]
  rw [← hL, hR]

private lemma duhamel_shift_forward {u₀ : ℝ → ℝ} {u h : ℝ → ℝ → ℝ} {T M₀ Mu Mh : ℝ} (c : ℝ)
    (hu₀_m : StronglyMeasurable u₀) (hu₀_b : ∀ y, |u₀ y| ≤ M₀)
    (hu_m : StronglyMeasurable (Function.uncurry u)) (hu_b : ∀ t ∈ Icc 0 T, ∀ x, |u t x| ≤ Mu)
    (hh_m : StronglyMeasurable (Function.uncurry h)) (hh_b : ∀ t ∈ Icc 0 T, ∀ x, |h t x| ≤ Mh)
    (heq : ∀ t ∈ Icc 0 T, ∀ x, u t x = TauCeti.heatCauchyPotential u₀ t x +
      TauCeti.heatDuhamelPotential h t x) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ, u t x =
      Real.exp (-c * t) * TauCeti.heatCauchyPotential u₀ t x +
        ∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s)) *
          TauCeti.heatCauchyPotential (fun y ↦ h s y + c * u s y) (t - s) x := by
  intro t ht x
  set φ : ℝ → ℝ := fun r ↦ TauCeti.heatCauchyPotential (h r) (t - r) x
  have hφ_int := intervalIntegrable_heatCauchyPotential hh_m hh_b ht x
  have he_cont : Continuous (fun s : ℝ ↦ Real.exp (-c * (t - s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hφ_e_int := hφ_int.continuousOn_mul he_cont.continuousOn
  have hS_split : ∀ s ∈ uIcc 0 t,
      TauCeti.heatCauchyPotential (fun y ↦ h s y + c * u s y) (t - s) x =
        φ s + c * TauCeti.heatCauchyPotential u₀ t x + c * ∫ r in (0 : ℝ)..s, φ r := fun s hs ↦ by
    rw [uIcc_of_le ht.1] at hs; have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hhs_m : StronglyMeasurable (h s) := hh_m.comp_measurable measurable_prodMk_left
    have hus_m : StronglyMeasurable (u s) := hu_m.comp_measurable measurable_prodMk_left
    rw [heatCauchyPotential_add_ae hhs_m.aestronglyMeasurable
        (ae_of_all _ (hh_b s hsT)) (hus_m.const_mul c).aestronglyMeasurable (ae_of_all _ fun y ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hu_b s hsT y) (abs_nonneg c)) (t - s) x,
      heatCauchyPotential_const_mul]
    have hS₀_sm : StronglyMeasurable (TauCeti.heatCauchyPotential u₀ s) :=
      (stronglyMeasurable_heatCauchyPotential_uncurry hu₀_m).comp_measurable measurable_prodMk_left
    have hD_sm : StronglyMeasurable (TauCeti.heatDuhamelPotential h s) :=
      (show TauCeti.heatDuhamelPotential h s = fun y ↦ u s y - TauCeti.heatCauchyPotential u₀ s y
        from funext fun y ↦ by linarith [heq s hsT y]) ▸ hus_m.sub hS₀_sm
    have hD_b : ∀ y, |TauCeti.heatDuhamelPotential h s y| ≤ max Mh 0 * s := fun y ↦
      TauCeti.norm_heatDuhamelPotential_le (f := h) (M := max Mh 0) hs.1
        ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr ↦ ae_of_all _ fun z ↦
          (hh_b r ⟨hr.1.le, hr.2.le.trans hsT.2⟩ z).trans (le_max_left _ _))) y
    have h1 := heatCauchyPotential_semigroup hu₀_m.aestronglyMeasurable (ae_of_all _ hu₀_b)
      (sub_nonneg.mpr hs.2) hs.1 x
    rw [sub_add_cancel] at h1
    rw [show u s = fun y ↦ TauCeti.heatCauchyPotential u₀ s y + TauCeti.heatDuhamelPotential h s y
        from funext fun y ↦ heq s hsT y,
      heatCauchyPotential_add_ae hS₀_sm.aestronglyMeasurable
        (ae_of_all _ (abs_heatCauchyPotential_le hu₀_b s)) hD_sm.aestronglyMeasurable
        (ae_of_all _ hD_b),
      h1, heatCauchyPotential_heatDuhamelPotential hh_m
        (fun r hr y ↦ hh_b r ⟨hr.1, hr.2.trans hsT.2⟩ y) hs.1 hs.2 x]; ring
  have hfub := triangle_fubini_exp (φ := φ) (c := c) (M := max Mh 0) ht.1
    ((stronglyMeasurable_heatCauchyPotential_comp hh_m t).comp_measurable
      (measurable_const.prodMk measurable_id))
    (fun r hr ↦ abs_heatCauchyPotential_le
      (fun y ↦ (hh_b r ⟨hr.1.le, hr.2.trans ht.2⟩ y).trans (le_max_left _ _)) (t - r) x)
  have hi_t1 : IntervalIntegrable (fun s : ℝ ↦
      Real.exp (-c * (t - s)) * (c * TauCeti.heatCauchyPotential u₀ t x)) volume 0 t :=
    (he_cont.mul continuous_const).intervalIntegrable 0 t
  have hi_t2 : IntervalIntegrable (fun s : ℝ ↦
      c * Real.exp (-c * (t - s)) * ∫ r in (0 : ℝ)..s, φ r) volume 0 t :=
    ((continuous_const.mul he_cont).continuousOn.mul
      (intervalIntegral.continuousOn_primitive_interval' hφ_int left_mem_uIcc)).intervalIntegrable
  have hcongr : ∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s)) *
        TauCeti.heatCauchyPotential (fun y ↦ h s y + c * u s y) (t - s) x =
      ∫ s in (0 : ℝ)..t, (Real.exp (-c * (t - s)) * φ s +
        Real.exp (-c * (t - s)) * (c * TauCeti.heatCauchyPotential u₀ t x) +
        c * Real.exp (-c * (t - s)) * ∫ r in (0 : ℝ)..s, φ r) :=
    intervalIntegral.integral_congr fun s hs ↦ by rw [hS_split s hs]; ring
  have hterm1 : ∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s)) *
      (c * TauCeti.heatCauchyPotential u₀ t x) =
      (1 - Real.exp (-c * t)) * TauCeti.heatCauchyPotential u₀ t x := by
    rw [show (fun s ↦ Real.exp (-c * (t - s)) * (c * TauCeti.heatCauchyPotential u₀ t x)) =
        fun s ↦ (c * Real.exp (-c * (t - s))) * TauCeti.heatCauchyPotential u₀ t x from
        funext fun _ ↦ by ring, intervalIntegral.integral_mul_const, integral_exp_shifted, sub_zero]
  have hcomb : (∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s)) * φ s) +
      (∫ r in (0 : ℝ)..t, (1 - Real.exp (-c * (t - r))) * φ r) = ∫ r in (0 : ℝ)..t, φ r := by
    have hi2 : IntervalIntegrable (fun s : ℝ ↦ (1 - Real.exp (-c * (t - s))) * φ s) volume 0 t :=
      hφ_int.continuousOn_mul ((continuous_const (y := (1 : ℝ))).sub he_cont).continuousOn
    rw [← intervalIntegral.integral_add hφ_e_int hi2]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hcongr, intervalIntegral.integral_add (hφ_e_int.add hi_t1) hi_t2,
    intervalIntegral.integral_add hφ_e_int hi_t1, hterm1, hfub, heq t ht x,
    heatDuhamelPotential_eq_integral_heatCauchyPotential ht.1 x]
  linarith [hcomb]

private lemma duhamel_iff_shiftedDuhamel_on_slab {u₀ : ℝ → ℝ} {u g : ℝ → ℝ → ℝ}
    {T M₀ Mu Mg : ℝ} (K : ℝ)
    (hu₀_m : StronglyMeasurable u₀) (hu₀_b : ∀ y, |u₀ y| ≤ M₀)
    (hu_m : StronglyMeasurable (Function.uncurry u)) (hu_b : ∀ t ∈ Icc 0 T, ∀ x, |u t x| ≤ Mu)
    (hg_m : StronglyMeasurable (Function.uncurry g)) (hg_b : ∀ t ∈ Icc 0 T, ∀ x, |g t x| ≤ Mg) :
    (∀ t ∈ Icc 0 T, ∀ x : ℝ, u t x = TauCeti.heatCauchyPotential u₀ t x +
      TauCeti.heatDuhamelPotential g t x) ↔
    (∀ t ∈ Icc 0 T, ∀ x : ℝ, u t x =
      Real.exp (-K * t) * TauCeti.heatCauchyPotential u₀ t x +
        ∫ s in (0 : ℝ)..t, Real.exp (-K * (t - s)) *
          TauCeti.heatCauchyPotential (fun y ↦ g s y + K * u s y) (t - s) x) := by
  refine ⟨duhamel_shift_forward K hu₀_m hu₀_b hu_m hu_b hg_m hg_b, fun hshift ↦ ?_⟩
  set v : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (K * t) * u t x
  set h : ℝ → ℝ → ℝ := fun s y ↦ Real.exp (K * s) * (g s y + K * u s y)
  obtain ⟨E₀, hE₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  set E : ℝ := max E₀ 0
  have hE : ∀ s ∈ Icc 0 T, Real.exp (K * s) ≤ E := fun s hs ↦ by
    have h1 : |Real.exp (K * s)| ≤ E₀ := by simpa [Real.norm_eq_abs] using hE₀ s hs
    rw [abs_of_pos (Real.exp_pos _)] at h1; exact h1.trans (le_max_left _ _)
  have he_sm : StronglyMeasurable (fun p : ℝ × ℝ ↦ Real.exp (K * p.1)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).stronglyMeasurable
  have hv_m : StronglyMeasurable (Function.uncurry v) := he_sm.mul hu_m
  have hh_m : StronglyMeasurable (Function.uncurry h) := he_sm.mul (hg_m.add (hu_m.const_mul K))
  have hv_b : ∀ t ∈ Icc 0 T, ∀ x, |v t x| ≤ E * max Mu 0 := fun t ht x ↦ by
    have hv_abs : |v t x| = Real.exp (K * t) * |u t x| := by
      simp [v, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [hv_abs]
    exact mul_le_mul (hE t ht) ((hu_b t ht x).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  have hh_b : ∀ s ∈ Icc 0 T, ∀ y, |h s y| ≤ E * (max Mg 0 + |K| * max Mu 0) := fun s hs y ↦ by
    have hh_abs : |h s y| = Real.exp (K * s) * |g s y + K * u s y| := by
      simp [h, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [hh_abs]
    exact mul_le_mul (hE s hs)
      (abs_add_const_mul_le ((hg_b s hs y).trans (le_max_left _ _)) (hu_b s hs y))
      (abs_nonneg _) (le_max_right _ _)
  have hv_eq : ∀ t ∈ Icc 0 T, ∀ x, v t x = TauCeti.heatCauchyPotential u₀ t x +
      TauCeti.heatDuhamelPotential h t x := fun t ht x ↦ by
    have h1 := congrArg (Real.exp (K * t) * ·) (hshift t ht x)
    rw [mul_add, ← mul_assoc, ← Real.exp_add, show K * t + -K * t = 0 by ring, Real.exp_zero,
      one_mul, ← intervalIntegral.integral_const_mul] at h1
    rw [show v t x = Real.exp (K * t) * u t x from rfl, h1,
      heatDuhamelPotential_eq_integral_heatCauchyPotential ht.1 x]
    congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [← mul_assoc, ← Real.exp_add, show K * t + -K * (t - s) = K * s by ring,
        ← heatCauchyPotential_const_mul]
  have hback := duhamel_shift_forward (-K) hu₀_m hu₀_b hv_m hv_b hh_m hh_b hv_eq
  intro t ht x; have h2 := hback t ht x
  simp_rw [neg_neg, show ∀ s y, h s y + -K * v s y = Real.exp (K * s) * g s y from
    fun s y ↦ by simp only [h, v]; ring] at h2
  have hrhs : ∫ s in (0 : ℝ)..t, Real.exp (K * (t - s)) *
        TauCeti.heatCauchyPotential (fun y ↦ Real.exp (K * s) * g s y) (t - s) x =
      Real.exp (K * t) * TauCeti.heatDuhamelPotential g t x := by
    rw [heatDuhamelPotential_eq_integral_heatCauchyPotential ht.1 x,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [heatCauchyPotential_const_mul, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hrhs, ← mul_add] at h2; exact mul_left_cancel₀ (Real.exp_pos (K * t)).ne' h2

/-- **Shifted-Duhamel equivalence (global form).** For any $K \in \mathbb{R}$, bounded strongly
measurable $u_0$, and slab-bounded jointly strongly measurable $u, g$, the standard Duhamel
identity holds on $[0, \infty) \times \mathbb{R}$ iff the $e^{-K t}$-shifted identity holds. -/
theorem duhamel_iff_shiftedDuhamel {u₀ : ℝ → ℝ} {u g : ℝ → ℝ → ℝ} (K : ℝ)
    (hu₀_m : StronglyMeasurable u₀) (hu₀_b : ∃ M₀ : ℝ, ∀ y, |u₀ y| ≤ M₀)
    (hu_m : StronglyMeasurable (Function.uncurry u))
    (hu_b : ∀ T > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x, |u t x| ≤ M)
    (hg_m : StronglyMeasurable (Function.uncurry g))
    (hg_b : ∀ T > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x, |g t x| ≤ M) :
    (∀ t ≥ 0, ∀ x : ℝ, u t x = TauCeti.heatCauchyPotential u₀ t x +
      TauCeti.heatDuhamelPotential g t x) ↔
    (∀ t ≥ 0, ∀ x : ℝ, u t x =
      Real.exp (-K * t) * TauCeti.heatCauchyPotential u₀ t x +
        ∫ s in (0 : ℝ)..t, Real.exp (-K * (t - s)) *
          TauCeti.heatCauchyPotential (fun y ↦ g s y + K * u s y) (t - s) x) := by
  obtain ⟨M₀, hM₀⟩ := hu₀_b
  have hslab : ∀ T > 0, (∀ t ∈ Icc 0 T, ∀ x, u t x = TauCeti.heatCauchyPotential u₀ t x +
      TauCeti.heatDuhamelPotential g t x) ↔ (∀ t ∈ Icc 0 T, ∀ x, u t x =
        Real.exp (-K * t) * TauCeti.heatCauchyPotential u₀ t x +
          ∫ s in (0 : ℝ)..t, Real.exp (-K * (t - s)) *
            TauCeti.heatCauchyPotential (fun y ↦ g s y + K * u s y) (t - s) x) := fun T hT ↦ by
    obtain ⟨Mu, hMu⟩ := hu_b T hT; obtain ⟨Mg, hMg⟩ := hg_b T hT
    exact duhamel_iff_shiftedDuhamel_on_slab K hu₀_m hM₀ hu_m hMu hg_m hMg
  exact ⟨fun h t ht x ↦
      (hslab (t + 1) (by linarith)).mp (fun s hs ↦ h s hs.1) t ⟨ht, by linarith⟩ x,
    fun h t ht x ↦
      (hslab (t + 1) (by linarith)).mpr (fun s hs ↦ h s hs.1) t ⟨ht, by linarith⟩ x⟩

/-- **Characterization of `IsGlobalDuhamelSolution` via `shiftedDuhamelOp`.** -/
theorem isGlobalDuhamelSolution_iff_shiftedDuhamel {F : ℝ → ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (K : ℝ)
    (hu₀_m : StronglyMeasurable u₀) (hu₀_b : ∃ M₀ : ℝ, ∀ y, |u₀ y| ≤ M₀)
    (hu_m : StronglyMeasurable (Function.uncurry u))
    (hu_b : ∀ T > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x, |u t x| ≤ M)
    (hF_m : StronglyMeasurable (Function.uncurry fun s y ↦ F s y (u s y)))
    (hF_b : ∀ T > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x, |F t x (u t x)| ≤ M) :
    IsGlobalDuhamelSolution F u₀ u ↔
      ∀ t ≥ 0, ∀ x : ℝ, u t x = shiftedDuhamelOp K F u₀ u t x := by
  have h := duhamel_iff_shiftedDuhamel (g := fun s y ↦ F s y (u s y)) K hu₀_m hu₀_b hu_m hu_b
    hF_m hF_b
  exact ⟨fun hu ↦ h.mp hu.2.2.2.2, fun hs ↦ ⟨hu_m, hu_b, hF_m, hF_b, h.mpr hs⟩⟩

/-- **Order-preservation (monotonicity)** of `shiftedDuhamelOp`. -/
theorem shiftedDuhamelOp_mono {K t M₀ M₁ Mu Mv MF₁ MF₂ : ℝ}
    {F₁ F₂ : ℝ → ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (ht : 0 ≤ t)
    (hu₀_m : StronglyMeasurable u₀) (hu₀_b : ∀ y, |u₀ y| ≤ M₀)
    (hv₀_m : StronglyMeasurable v₀) (hv₀_b : ∀ y, |v₀ y| ≤ M₁)
    (hinit : ∀ y, u₀ y ≤ v₀ y)
    (hu_m : StronglyMeasurable (Function.uncurry u)) (hu_b : ∀ s ∈ Icc 0 t, ∀ y, |u s y| ≤ Mu)
    (hv_m : StronglyMeasurable (Function.uncurry v)) (hv_b : ∀ s ∈ Icc 0 t, ∀ y, |v s y| ≤ Mv)
    (hF₁_m : StronglyMeasurable (Function.uncurry fun s y ↦ F₁ s y (u s y)))
    (hF₁_b : ∀ s ∈ Icc 0 t, ∀ y, |F₁ s y (u s y)| ≤ MF₁)
    (hF₂_m : StronglyMeasurable (Function.uncurry fun s y ↦ F₂ s y (v s y)))
    (hF₂_b : ∀ s ∈ Icc 0 t, ∀ y, |F₂ s y (v s y)| ≤ MF₂)
    (hrhs : ∀ s ∈ Icc 0 t, ∀ y, F₁ s y (u s y) + K * u s y ≤ F₂ s y (v s y) + K * v s y)
    (x : ℝ) :
    shiftedDuhamelOp K F₁ u₀ u t x ≤ shiftedDuhamelOp K F₂ v₀ v t x := by
  rw [shiftedDuhamelOp_def, shiftedDuhamelOp_def]
  set g₁ : ℝ → ℝ → ℝ := fun s y ↦ F₁ s y (u s y) + K * u s y
  set g₂ : ℝ → ℝ → ℝ := fun s y ↦ F₂ s y (v s y) + K * v s y
  have hg₁_m : StronglyMeasurable (Function.uncurry g₁) := hF₁_m.add (hu_m.const_mul K)
  have hg₂_m : StronglyMeasurable (Function.uncurry g₂) := hF₂_m.add (hv_m.const_mul K)
  have hg₁_b : ∀ s ∈ Icc 0 t, ∀ y, |g₁ s y| ≤ MF₁ + |K| * max Mu 0 :=
    fun s hs y ↦ abs_add_const_mul_le (hF₁_b s hs y) (hu_b s hs y)
  have hg₂_b : ∀ s ∈ Icc 0 t, ∀ y, |g₂ s y| ≤ MF₂ + |K| * max Mv 0 :=
    fun s hs y ↦ abs_add_const_mul_le (hF₂_b s hs y) (hv_b s hs y)
  exact add_le_add
    (mul_le_mul_of_nonneg_left (heatCauchyPotential_mono hu₀_m.aestronglyMeasurable
      (ae_of_all _ hu₀_b) hv₀_m.aestronglyMeasurable (ae_of_all _ hv₀_b) hinit t x)
      (Real.exp_pos _).le)
    (intervalIntegral.integral_mono_on ht
      (intervalIntegrable_exp_heatCauchyPotential hg₁_m hg₁_b ⟨ht, le_rfl⟩ x)
      (intervalIntegrable_exp_heatCauchyPotential hg₂_m hg₂_b ⟨ht, le_rfl⟩ x) fun s hs ↦
      mul_le_mul_of_nonneg_left (heatCauchyPotential_mono
        (hg₁_m.comp_measurable measurable_prodMk_left).aestronglyMeasurable
        (ae_of_all _ (hg₁_b s hs))
        (hg₂_m.comp_measurable measurable_prodMk_left).aestronglyMeasurable
        (ae_of_all _ (hg₂_b s hs)) (hrhs s hs) (t - s) x) (Real.exp_pos _).le)

/-- **Invariant-interval $[a, b]$ preservation** for `shiftedDuhamelOp`. -/
theorem shiftedDuhamelOp_mem_Icc {K L a b t : ℝ} {F : ℝ → ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (ht : 0 ≤ t) (hab : a ≤ b) (hL : 0 ≤ L) (hKL : L ≤ K)
    (hu₀_m : StronglyMeasurable u₀) (hu₀_mem : ∀ y, u₀ y ∈ Icc a b)
    (hu_m : StronglyMeasurable (Function.uncurry u))
    (hu_mem : ∀ s ∈ Icc 0 t, ∀ y, u s y ∈ Icc a b)
    (hF_m : StronglyMeasurable (Function.uncurry fun s y ↦ F s y (u s y)))
    (hFa : ∀ s ∈ Icc 0 t, ∀ y, 0 ≤ F s y a) (hFb : ∀ s ∈ Icc 0 t, ∀ y, F s y b ≤ 0)
    (hLip : ∀ s ∈ Icc 0 t, ∀ y, ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b,
      |F s y z₁ - F s y z₂| ≤ L * |z₁ - z₂|) (x : ℝ) :
    shiftedDuhamelOp K F u₀ u t x ∈ Icc a b := by
  have hFu_b : ∀ s ∈ Icc 0 t, ∀ y, |F s y (u s y)| ≤ L * (b - a) := fun s hs y ↦
    abs_le_lip_of_sign_Icc hab hL (hFa s hs y) (hFb s hs y) (hu_mem s hs y) (hLip s hs y)
  have hconst : ∀ c : ℝ, shiftedDuhamelOp K (fun _ _ _ ↦ 0) (fun _ ↦ c) (fun _ _ ↦ c) t x = c :=
    fun c ↦ by
      rw [shiftedDuhamelOp_def, heatCauchyPotential_const]
      simp_rw [zero_add, heatCauchyPotential_const]
      rw [show (fun s : ℝ ↦ Real.exp (-K * (t - s)) * (K * c)) =
          fun s ↦ (K * Real.exp (-K * (t - s))) * c from funext fun _ ↦ by ring,
        intervalIntegral.integral_mul_const, integral_exp_shifted, sub_zero]; ring
  refine ⟨?_, ?_⟩
  · rw [← hconst a]
    refine shiftedDuhamelOp_mono (MF₁ := 0) ht stronglyMeasurable_const (fun _ ↦ le_rfl)
      hu₀_m (fun y ↦ abs_le_max_abs_of_mem_Icc (hu₀_mem y)) (fun y ↦ (hu₀_mem y).1)
      stronglyMeasurable_const (fun _ _ _ ↦ le_rfl)
      hu_m (fun s hs y ↦ abs_le_max_abs_of_mem_Icc (hu_mem s hs y))
      stronglyMeasurable_const (fun _ _ _ ↦ by simp) hF_m hFu_b (fun s hs y ↦ ?_) x
    have hz := hu_mem s hs y; have h2 := hLip s hs y a ⟨le_rfl, hab⟩ (u s y) hz
    rw [abs_of_nonpos (sub_nonpos.mpr hz.1)] at h2
    have hK_mul := mul_le_mul_of_nonneg_right hKL (sub_nonneg.mpr hz.1)
    linarith [(le_abs_self _).trans h2, hFa s hs y]
  · rw [← hconst b]
    refine shiftedDuhamelOp_mono (MF₂ := 0) ht hu₀_m
      (fun y ↦ abs_le_max_abs_of_mem_Icc (hu₀_mem y)) stronglyMeasurable_const (fun _ ↦ le_rfl)
      (fun y ↦ (hu₀_mem y).2) hu_m (fun s hs y ↦ abs_le_max_abs_of_mem_Icc (hu_mem s hs y))
      stronglyMeasurable_const (fun _ _ _ ↦ le_rfl)
      hF_m hFu_b stronglyMeasurable_const (fun _ _ _ ↦ by simp) (fun s hs y ↦ ?_) x
    have hz := hu_mem s hs y; have h1 := hLip s hs y (u s y) hz b ⟨hab, le_rfl⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hz.2)] at h1
    have hK_mul := mul_le_mul_of_nonneg_right hKL (sub_nonneg.mpr hz.2)
    linarith [(le_abs_self _).trans h1, hFb s hs y]

/-- **$[0, 1]$-invariance** of `shiftedDuhamelOp` for reactions with $F(s, y, 0) \ge 0$ and
$F(s, y, 1) \le 0$. -/
theorem shiftedDuhamelOp_mem_Icc_zero_one {K L t : ℝ} {F : ℝ → ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L) (hKL : L ≤ K)
    (hu₀_m : StronglyMeasurable u₀) (hu₀_mem : ∀ y, u₀ y ∈ Icc (0 : ℝ) 1)
    (hu_m : StronglyMeasurable (Function.uncurry u))
    (hu_mem : ∀ s ∈ Icc 0 t, ∀ y, u s y ∈ Icc (0 : ℝ) 1)
    (hF_m : StronglyMeasurable (Function.uncurry fun s y ↦ F s y (u s y)))
    (hF0 : ∀ s ∈ Icc 0 t, ∀ y, 0 ≤ F s y 0) (hF1 : ∀ s ∈ Icc 0 t, ∀ y, F s y 1 ≤ 0)
    (hLip : ∀ s ∈ Icc 0 t, ∀ y, ∀ z₁ ∈ Icc (0 : ℝ) 1, ∀ z₂ ∈ Icc (0 : ℝ) 1,
      |F s y z₁ - F s y z₂| ≤ L * |z₁ - z₂|) (x : ℝ) :
    shiftedDuhamelOp K F u₀ u t x ∈ Icc (0 : ℝ) 1 :=
  shiftedDuhamelOp_mem_Icc ht zero_le_one hL hKL hu₀_m hu₀_mem hu_m hu_mem hF_m hF0 hF1 hLip x

end ShiftedDuhamel

/-! ### Section 4: Comparison Principle and Global Mild Existence -/

section ComparisonExistence

private lemma abs_add_self_eq_two_max (r : ℝ) : |r| + r = 2 * max r 0 := by
  rcases le_total r 0 with h | h <;> simp [abs_of_nonpos, abs_of_nonneg, h]; ring

private lemma integral_exp_pos_mul (lam t : ℝ) (hlam : lam ≠ 0) :
    ∫ s in (0 : ℝ)..t, Real.exp (lam * s) = (Real.exp (lam * t) - 1) / lam := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun τ ↦ Real.exp (lam * τ) / lam) (Real.exp (lam * s)) s := fun s _ ↦
    (((hasDerivAt_id s).const_mul lam).exp.div_const lam).congr_deriv (by simp [hlam])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)]
  simp [sub_div]

/-- **Duhamel comparison principle** for bounded global mild solutions: if $u_0 \le v_0$ and on
every slab $(0, T) \times \mathbb{R}$ there exists $L \ge 0$ such that
$F_1(t, x, u(t, x)) - F_2(t, x, v(t, x)) \le L |u(t, x) - v(t, x)|$, then $u(t, x) \le v(t, x)$
for all $t \ge 0$ and $x \in \mathbb{R}$. -/
theorem le_of_isGlobalDuhamelSolution_le {F₁ F₂ : ℝ → ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (hu : IsGlobalDuhamelSolution F₁ u₀ u)
    (hv : IsGlobalDuhamelSolution F₂ v₀ v) (hinit : ∀ x, u₀ x ≤ v₀ x)
    (hcomp : ∀ T > 0, ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Ioo 0 T, ∀ x, F₁ t x (u t x) - F₂ t x (v t x) ≤ L * |u t x - v t x|) :
    ∀ t ≥ 0, ∀ x : ℝ, u t x ≤ v t x := by
  intro t₀ ht₀ x₀; set T : ℝ := t₀ + 1; have hT : 0 < T := by positivity
  obtain ⟨L, hL, hF⟩ := hcomp T hT
  obtain ⟨Mu, hMu⟩ := hu.2.1 T hT; obtain ⟨Mv, hMv⟩ := hv.2.1 T hT
  obtain ⟨MF₁, hMF₁⟩ := hu.2.2.2.1 T hT; obtain ⟨MF₂, hMF₂⟩ := hv.2.2.2.1 T hT
  have hu₀_b : ∀ y, |u₀ y| ≤ Mu := fun y ↦ by rw [← hu.initial_eq y]; exact hMu 0 ⟨le_rfl, hT.le⟩ y
  have hv₀_b : ∀ y, |v₀ y| ≤ Mv := fun y ↦ by rw [← hv.initial_eq y]; exact hMv 0 ⟨le_rfl, hT.le⟩ y
  have hu_sh := (duhamel_iff_shiftedDuhamel_on_slab (g := fun s y ↦ F₁ s y (u s y)) L
    hu.stronglyMeasurable_initial hu₀_b hu.1 hMu hu.2.2.1 hMF₁).mp (fun t ht ↦ hu.2.2.2.2 t ht.1)
  have hv_sh := (duhamel_iff_shiftedDuhamel_on_slab (g := fun s y ↦ F₂ s y (v s y)) L
    hv.stronglyMeasurable_initial hv₀_b hv.1 hMv hv.2.2.1 hMF₂).mp (fun t ht ↦ hv.2.2.2.2 t ht.1)
  set lam : ℝ := 2 * L + 1; have hlam : 0 < lam := by positivity
  set g₁ : ℝ → ℝ → ℝ := fun s y ↦ F₁ s y (u s y) + L * u s y
  set g₂ : ℝ → ℝ → ℝ := fun s y ↦ F₂ s y (v s y) + L * v s y
  have hg₁_m : StronglyMeasurable (Function.uncurry g₁) := hu.2.2.1.add (hu.1.const_mul L)
  have hg₂_m : StronglyMeasurable (Function.uncurry g₂) := hv.2.2.1.add (hv.1.const_mul L)
  have hg₁_b : ∀ s ∈ Icc 0 T, ∀ y, |g₁ s y| ≤ MF₁ + |L| * max Mu 0 :=
    fun s hs y ↦ abs_add_const_mul_le (hMF₁ s hs y) (hMu s hs y)
  have hg₂_b : ∀ s ∈ Icc 0 T, ∀ y, |g₂ s y| ≤ MF₂ + |L| * max Mv 0 :=
    fun s hs y ↦ abs_add_const_mul_le (hMF₂ s hs y) (hMv s hs y)
  have hres := exp_weighted_sup_le (φ := fun t x ↦ max (u t x - v t x) 0)
    (M := max Mu 0 + max Mv 0) (lam := lam) (α := 2 * L / lam) (A := 0) hT.le hlam
    ((div_lt_one hlam).mpr (by linarith)) (fun _ _ _ ↦ le_max_right _ _)
    (fun t ht x ↦ max_le ((le_abs_self _).trans ((abs_sub _ _).trans (add_le_add
      ((hMu t ht x).trans (le_max_left _ _)) ((hMv t ht x).trans (le_max_left _ _)))))
      (by positivity)) fun D hD_nn hD_bd t ht x ↦ by
    have hi₁ := intervalIntegrable_exp_heatCauchyPotential (K := L) hg₁_m hg₁_b ht x
    have hi₂ := intervalIntegrable_exp_heatCauchyPotential (K := L) hg₂_m hg₂_b ht x
    have hi_rhs : IntervalIntegrable (fun s : ℝ ↦ 2 * L * D * Real.exp (lam * s)) volume 0 t :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 t
    have hint_le : (∫ s in (0 : ℝ)..t, Real.exp (-L * (t - s)) *
          TauCeti.heatCauchyPotential (g₁ s) (t - s) x) -
        (∫ s in (0 : ℝ)..t, Real.exp (-L * (t - s)) *
          TauCeti.heatCauchyPotential (g₂ s) (t - s) x) ≤
        ∫ s in (0 : ℝ)..t, 2 * L * D * Real.exp (lam * s) := by
      rw [← intervalIntegral.integral_sub hi₁ hi₂]
      refine intervalIntegral.integral_mono_ae_restrict ht.1 (hi₁.sub hi₂) hi_rhs ?_
      have hsub_ae : ∀ᵐ s ∂volume.restrict (Icc 0 t), s ∈ Ioo 0 t := by
        rw [← restrict_Ioo_eq_restrict_Icc]; exact ae_restrict_mem measurableSet_Ioo
      refine hsub_ae.mono fun s hs ↦ ?_
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hdiff_s : ∀ y, g₁ s y - g₂ s y ≤ 2 * L * D * Real.exp (lam * s) := fun y ↦ by
        have h1 : g₁ s y - g₂ s y = (F₁ s y (u s y) - F₂ s y (v s y)) + L * (u s y - v s y) := by
          simp only [g₁, g₂]; ring
        have h3 : L * (|u s y - v s y| + (u s y - v s y)) = 2 * L * max (u s y - v s y) 0 := by
          rw [abs_add_self_eq_two_max]; ring
        linarith [hF s ⟨hs.1, hs.2.trans_le ht.2⟩ y,
          mul_le_mul_of_nonneg_left (hD_bd s hsT y) (show 0 ≤ 2 * L by positivity)]
      have hS_le : TauCeti.heatCauchyPotential (g₁ s) (t - s) x -
          TauCeti.heatCauchyPotential (g₂ s) (t - s) x ≤ 2 * L * D * Real.exp (lam * s) := by
        have hg₁s : AEStronglyMeasurable (g₁ s) volume :=
          (hg₁_m.comp_measurable measurable_prodMk_left).aestronglyMeasurable
        have hg₂s : AEStronglyMeasurable (g₂ s) volume :=
          (hg₂_m.comp_measurable measurable_prodMk_left).aestronglyMeasurable
        rw [← heatCauchyPotential_sub_ae hg₁s (ae_of_all _ (hg₁_b s hsT))
          hg₂s (ae_of_all _ (hg₂_b s hsT))]
        have hsub_ae_fun := heatCauchyPotential_mono (u₀ := fun y ↦ g₁ s y - g₂ s y)
          (hg₁s.sub hg₂s)
          (ae_of_all _ fun y ↦ (abs_sub _ _).trans (add_le_add (hg₁_b s hsT y) (hg₂_b s hsT y)))
          aestronglyMeasurable_const (ae_of_all _ fun _ ↦ le_rfl) hdiff_s (t - s) x
        simpa only [heatCauchyPotential_const] using hsub_ae_fun
      dsimp only; rw [← mul_sub]
      exact (mul_le_mul_of_nonneg_left hS_le (Real.exp_pos _).le).trans
        ((mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [hs.2]))
          (by positivity)).trans_eq (one_mul _))
    have heval : ∫ s in (0 : ℝ)..t, 2 * L * D * Real.exp (lam * s) =
        (2 * L / lam) * D * (Real.exp (lam * t) - 1) := by
      rw [intervalIntegral.integral_const_mul, integral_exp_pos_mul lam t hlam.ne']; ring
    have hinit_le := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-L * t)).le (sub_nonpos.mpr
      (heatCauchyPotential_mono hu.stronglyMeasurable_initial.aestronglyMeasurable
        (ae_of_all _ hu₀_b) hv.stronglyMeasurable_initial.aestronglyMeasurable
        (ae_of_all _ hv₀_b) hinit t x))
    have huv_le : u t x - v t x ≤ (2 * L / lam) * D * Real.exp (lam * t) := by
      have h0 : 0 ≤ (2 * L / lam) * D := by positivity
      linarith [hu_sh t ht x, hv_sh t ht x, hint_le, heval, hinit_le]
    have hc : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by rw [← Real.exp_add]; simp
    exact (mul_le_mul_of_nonneg_left (max_le huv_le (by positivity))
      (Real.exp_pos _).le).trans_eq (by
        rw [show Real.exp (-lam * t) * ((2 * L / lam) * D * Real.exp (lam * t)) =
          (2 * L / lam) * D * (Real.exp (-lam * t) * Real.exp (lam * t)) by ring,
          hc, mul_one, zero_add])
  have h0 := hres t₀ ⟨ht₀, by linarith⟩ x₀; rw [zero_div] at h0
  linarith [nonpos_of_mul_nonpos_right h0 (Real.exp_pos _), le_max_left (u t₀ x₀ - v t₀ x₀) 0]

/-- **Duhamel comparison principle** for $[a, b]$-valued solutions when $F_1 \le F_2$ on $[a, b]$
and $F_1$ (or $F_2$) is locally-in-time Lipschitz on $[a, b]$. -/
theorem le_of_isGlobalDuhamelSolution_le_of_lipschitz {F₁ F₂ : ℝ → ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} {a b : ℝ} (hu : IsGlobalDuhamelSolution F₁ u₀ u)
    (hv : IsGlobalDuhamelSolution F₂ v₀ v) (hinit : ∀ x, u₀ x ≤ v₀ x)
    (hu_mem : ∀ t ≥ 0, ∀ x, u t x ∈ Icc a b) (hv_mem : ∀ t ≥ 0, ∀ x, v t x ∈ Icc a b)
    (hF_le : ∀ t > 0, ∀ x, ∀ z ∈ Icc a b, F₁ t x z ≤ F₂ t x z)
    (hLip : (∀ T > 0, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T, ∀ x, ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b,
        |F₁ t x z₁ - F₁ t x z₂| ≤ L * |z₁ - z₂|) ∨
      (∀ T > 0, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T, ∀ x, ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b,
        |F₂ t x z₁ - F₂ t x z₂| ≤ L * |z₁ - z₂|)) :
    ∀ t ≥ 0, ∀ x : ℝ, u t x ≤ v t x :=
  le_of_isGlobalDuhamelSolution_le hu hv hinit fun T hT ↦ by
    rcases hLip with hL₁ | hL₂
    · obtain ⟨L, hL, h⟩ := hL₁ T hT
      refine ⟨L, hL, fun t ht x ↦ ?_⟩
      have h1 := h t ⟨ht.1.le, ht.2.le⟩ x _ (hu_mem t ht.1.le x) _ (hv_mem t ht.1.le x)
      linarith [hF_le t ht.1 x (v t x) (hv_mem t ht.1.le x), (le_abs_self _).trans h1]
    · obtain ⟨L, hL, h⟩ := hL₂ T hT
      refine ⟨L, hL, fun t ht x ↦ ?_⟩
      have h1 := h t ⟨ht.1.le, ht.2.le⟩ x _ (hu_mem t ht.1.le x) _ (hv_mem t ht.1.le x)
      linarith [hF_le t ht.1 x (u t x) (hu_mem t ht.1.le x), (le_abs_self _).trans h1]

private lemma stronglyMeasurable_shiftedDuhamelOp_cut {K T a : ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu₀_m : StronglyMeasurable u₀)
    (hu_m : StronglyMeasurable (Function.uncurry u))
    (hF_m : StronglyMeasurable (Function.uncurry fun s y ↦ F s y (u s y))) :
    StronglyMeasurable (Function.uncurry fun t x ↦
      if t ∈ Icc 0 T then shiftedDuhamelOp K F u₀ u t x else a) := by
  set g : ℝ → ℝ → ℝ := fun s y ↦ F s y (u s y) + K * u s y
  have hg_m : StronglyMeasurable (Function.uncurry g) := hF_m.add (hu_m.const_mul K)
  have hSg : StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦
      TauCeti.heatCauchyPotential (g q.2) (q.1.1 - q.2) q.1.2) :=
    (show (fun q : (ℝ × ℝ) × ℝ ↦ TauCeti.heatCauchyPotential (g q.2) (q.1.1 - q.2) q.1.2) =
      fun q ↦ ∫ y : ℝ, TauCeti.heatKernel 1 y * g q.2 (q.1.2 - √(q.1.1 - q.2) * y) from
      funext fun q ↦ TauCeti.heatCauchyPotential_def (g q.2) (q.1.1 - q.2) q.1.2) ▸
    ((((TauCeti.contDiff_heatKernel (E := ℝ) (k := 0) 1).continuous.stronglyMeasurable
      ).comp_measurable measurable_snd).mul (hg_m.comp_measurable
      (measurable_fst.snd.prodMk (measurable_fst.fst.snd.sub
        ((Real.continuous_sqrt.measurable.comp
          (measurable_fst.fst.fst.sub measurable_fst.snd)).mul measurable_snd))))
    ).integral_prod_right' (ν := volume)
  have hm_set : MeasurableSet {q : (ℝ × ℝ) × ℝ | 0 < q.2 ∧ q.2 ≤ q.1.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.fst)
  set fmain : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-K * p.1) * TauCeti.heatCauchyPotential u₀ p.1 p.2 +
    ∫ s : ℝ, if 0 < s ∧ s ≤ p.1 then Real.exp (-K * (p.1 - s)) *
      TauCeti.heatCauchyPotential (g s) (p.1 - s) p.2 else 0
  have hmain : StronglyMeasurable fmain :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).stronglyMeasurable.mul
      (stronglyMeasurable_heatCauchyPotential_uncurry hu₀_m)).add
      ((((Real.continuous_exp.comp (continuous_const.mul
        (continuous_fst.fst.sub continuous_snd))).stronglyMeasurable.mul hSg).piecewise
        hm_set stronglyMeasurable_const).integral_prod_right' (ν := volume))
  have heq : (Function.uncurry fun t x ↦ if t ∈ Icc 0 T then shiftedDuhamelOp K F u₀ u t x else a) =
      (Icc 0 T ×ˢ (univ : Set ℝ)).piecewise fmain (fun _ ↦ a) := by
    ext ⟨t, x⟩; by_cases ht : t ∈ Icc 0 T
    · simp only [Function.uncurry_apply_pair, ht, ↓reduceIte, Set.piecewise, mem_prod, mem_univ,
        and_true, shiftedDuhamelOp_def, fmain, intervalIntegral.integral_of_le ht.1]
      congr 1; rw [← integral_indicator measurableSet_Ioc]; congr 1; ext s
      by_cases hs : s ∈ Ioc 0 t
      · rw [Set.indicator_of_mem hs]; simp [hs.1, hs.2, g]
      · have hns : ¬ (0 < s ∧ s ≤ t) := hs
        rw [Set.indicator_of_notMem hs]; simp [hns]
    · simp only [Function.uncurry_apply_pair, ht, ↓reduceIte, Set.piecewise, mem_prod, mem_univ,
        and_true]
  rw [heq]
  exact hmain.piecewise (measurableSet_Icc.prod MeasurableSet.univ) stronglyMeasurable_const

private lemma exists_slab_duhamel_mem_Icc {F : ℝ → ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {a b T L : ℝ}
    (hab : a ≤ b) (hL : 0 ≤ L) (hu₀_m : StronglyMeasurable u₀) (hu₀_mem : ∀ x, u₀ x ∈ Icc a b)
    (hF_meas : Measurable (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2))
    (hFa : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ F t x a) (hFb : ∀ t ∈ Icc 0 T, ∀ x, F t x b ≤ 0)
    (hLip : ∀ t ∈ Icc 0 T, ∀ x, ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b,
      |F t x z₁ - F t x z₂| ≤ L * |z₁ - z₂|) :
    ∃ u : ℝ → ℝ → ℝ, StronglyMeasurable (Function.uncurry u) ∧ (∀ t x, u t x ∈ Icc a b) ∧
      ∀ t ∈ Icc 0 T, ∀ x : ℝ, u t x = TauCeti.heatCauchyPotential u₀ t x +
        TauCeti.heatDuhamelPotential (fun s y ↦ F s y (u s y)) t x := by
  have hcomp_m : ∀ w : ℝ → ℝ → ℝ, StronglyMeasurable (Function.uncurry w) →
      StronglyMeasurable (Function.uncurry fun s y ↦ F s y (w s y)) := fun w hw ↦
    (hF_meas.comp (measurable_fst.prodMk (measurable_snd.prodMk hw.measurable))).stronglyMeasurable
  let seq : ℕ → ℝ → ℝ → ℝ := Nat.rec (fun _ _ ↦ a) fun _ prev t x ↦
    if t ∈ Icc 0 T then shiftedDuhamelOp L F u₀ prev t x else a
  have hseq_prop : ∀ n : ℕ, StronglyMeasurable (Function.uncurry (seq n)) ∧
      (∀ t x, seq n t x ∈ Icc a b) := fun n ↦ by
    induction n with
    | zero => exact ⟨stronglyMeasurable_const, fun _ _ ↦ ⟨le_rfl, hab⟩⟩
    | succ n ih =>
      refine ⟨stronglyMeasurable_shiftedDuhamelOp_cut hu₀_m ih.1 (hcomp_m _ ih.1), fun t x ↦ ?_⟩
      change (if t ∈ Icc 0 T then shiftedDuhamelOp L F u₀ (seq n) t x else a) ∈ Icc a b
      split_ifs with ht
      · exact shiftedDuhamelOp_mem_Icc ht.1 hab hL le_rfl hu₀_m hu₀_mem ih.1 (fun s _ y ↦ ih.2 s y)
          (hcomp_m _ ih.1) (fun s hs y ↦ hFa s ⟨hs.1, hs.2.trans ht.2⟩ y)
          (fun s hs y ↦ hFb s ⟨hs.1, hs.2.trans ht.2⟩ y)
          (fun s hs y ↦ hLip s ⟨hs.1, hs.2.trans ht.2⟩ y) x
      · exact ⟨le_rfl, hab⟩
  have hFbdd : ∀ (w : ℝ → ℝ → ℝ), (∀ t x, w t x ∈ Icc a b) →
      ∀ s ∈ Icc 0 T, ∀ y, |F s y (w s y)| ≤ L * (b - a) := fun w hw s hs y ↦
    abs_le_lip_of_sign_Icc hab hL (hFa s hs y) (hFb s hs y) (hw s y) (hLip s hs y)
  have hmono : ∀ n t x, seq n t x ≤ seq (n + 1) t x := fun n ↦ by
    induction n with
    | zero => exact fun t x ↦ ((hseq_prop 1).2 t x).1
    | succ n ih =>
      intro t x
      change (if t ∈ Icc 0 T then shiftedDuhamelOp L F u₀ (seq n) t x else a) ≤
        if t ∈ Icc 0 T then shiftedDuhamelOp L F u₀ (seq (n + 1)) t x else a
      split_ifs with ht
      · refine shiftedDuhamelOp_mono ht.1 hu₀_m (fun y ↦ abs_le_max_abs_of_mem_Icc (hu₀_mem y))
          hu₀_m (fun y ↦ abs_le_max_abs_of_mem_Icc (hu₀_mem y)) (fun _ ↦ le_rfl)
          (hseq_prop n).1 (fun s _ y ↦ abs_le_max_abs_of_mem_Icc ((hseq_prop n).2 s y))
          (hseq_prop (n + 1)).1 (fun s _ y ↦ abs_le_max_abs_of_mem_Icc ((hseq_prop (n + 1)).2 s y))
          (hcomp_m _ (hseq_prop n).1)
          (fun s hs y ↦ hFbdd _ (hseq_prop n).2 s ⟨hs.1, hs.2.trans ht.2⟩ y)
          (hcomp_m _ (hseq_prop (n + 1)).1)
          (fun s hs y ↦ hFbdd _ (hseq_prop (n + 1)).2 s ⟨hs.1, hs.2.trans ht.2⟩ y)
          (fun s hs y ↦ ?_) x
        have hlip := hLip s ⟨hs.1, hs.2.trans ht.2⟩ y _ ((hseq_prop n).2 s y) _
          ((hseq_prop (n + 1)).2 s y)
        rw [abs_of_nonpos (sub_nonpos.mpr (ih s y))] at hlip; linarith [(le_abs_self _).trans hlip]
      · exact le_rfl
  set u : ℝ → ℝ → ℝ := fun t x ↦ ⨆ n : ℕ, seq n t x
  have hbd : ∀ t x, BddAbove (range fun n ↦ seq n t x) := fun t x ↦
    ⟨b, by rintro _ ⟨n, rfl⟩; exact ((hseq_prop n).2 t x).2⟩
  have htend : ∀ t x, Tendsto (fun n ↦ seq n t x) atTop (𝓝 (u t x)) := fun t x ↦
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n ↦ hmono n t x) (hbd t x)
  have hu_sm : StronglyMeasurable (Function.uncurry u) :=
    stronglyMeasurable_of_tendsto atTop (fun n ↦ (hseq_prop n).1)
      (tendsto_pi_nhds.mpr fun p ↦ htend p.1 p.2)
  have hu_mem : ∀ t x, u t x ∈ Icc a b := fun t x ↦
    ⟨le_ciSup_of_le (hbd t x) 0 le_rfl, ciSup_le fun n ↦ ((hseq_prop n).2 t x).2⟩
  have hu_shift : ∀ t ∈ Icc 0 T, ∀ x : ℝ, u t x = shiftedDuhamelOp L F u₀ u t x := by
    intro t ht x; set M : ℝ := L * (b - a) + |L| * max (max |a| |b|) 0
    have hg_bd : ∀ n s, s ∈ Icc 0 T → ∀ y, |F s y (seq n s y) + L * seq n s y| ≤ M :=
      fun n s hs y ↦ abs_add_const_mul_le (hFbdd _ (hseq_prop n).2 s hs y)
        (abs_le_max_abs_of_mem_Icc ((hseq_prop n).2 s y))
    have hinner : ∀ s ∈ Icc 0 t, Tendsto (fun n ↦
        TauCeti.heatCauchyPotential (fun y ↦ F s y (seq n s y) + L * seq n s y) (t - s) x)
        atTop (𝓝 (TauCeti.heatCauchyPotential (fun y ↦ F s y (u s y) + L * u s y) (t - s) x)) := by
      intro s hs; have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      simp_rw [TauCeti.heatCauchyPotential_def, smul_eq_mul]
      refine tendsto_integral_of_dominated_convergence (fun y ↦ TauCeti.heatKernel 1 y * M)
        (fun n ↦ (integrable_heatKernel_one_mul_of_bdd
          (((hcomp_m _ (hseq_prop n).1).add ((hseq_prop n).1.const_mul L)).comp_measurable
            measurable_prodMk_left).aestronglyMeasurable
          (ae_of_all _ (hg_bd n s hsT)) (t - s) x).aestronglyMeasurable)
        ((TauCeti.integrable_heatKernel one_pos).mul_const M)
        (fun n ↦ ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos one_pos y).le]
          exact mul_le_mul_of_nonneg_left (hg_bd n s hsT _) (TauCeti.heatKernel_pos one_pos y).le)
        (ae_of_all _ fun y ↦ ?_)
      set ξ : ℝ := x - √(t - s) * y
      have hconv : Tendsto (fun n ↦ F s ξ (seq n s ξ)) atTop (𝓝 (F s ξ (u s ξ))) := by
        refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (htend s ξ) (ε / (L + 1)) (by positivity)
        refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq]
        have h1 := hLip s hsT ξ _ ((hseq_prop n).2 s ξ) _ (hu_mem s ξ)
        have h2 : |seq n s ξ - u s ξ| < ε / (L + 1) := by simpa [Real.dist_eq] using hN n hn
        have h3 : (L + 1) * (ε / (L + 1)) = ε := mul_div_cancel₀ ε (by positivity)
        nlinarith [abs_nonneg (seq n s ξ - u s ξ)]
      exact (hconv.add ((htend s ξ).const_mul L)).const_mul _
    have houter : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t, Real.exp (-L * (t - s)) *
        TauCeti.heatCauchyPotential (fun y ↦ F s y (seq n s y) + L * seq n s y) (t - s) x)
        atTop (𝓝 (∫ s in (0 : ℝ)..t, Real.exp (-L * (t - s)) *
          TauCeti.heatCauchyPotential (fun y ↦ F s y (u s y) + L * u s y) (t - s) x)) := by
      simp_rw [intervalIntegral.integral_of_le ht.1]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M) (fun n ↦ ?_)
        (integrableOn_const (by simp))
        (fun n ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [hs.2]))
            (abs_heatCauchyPotential_le (hg_bd n s ⟨hs.1.le, hs.2.trans ht.2⟩) (t - s) x)
            (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ (hinner s ⟨hs.1.le, hs.2⟩).const_mul _)
      have hgn : StronglyMeasurable
          (Function.uncurry fun s y ↦ F s y (seq n s y) + L * seq n s y) :=
        (hcomp_m _ (hseq_prop n).1).add ((hseq_prop n).1.const_mul L)
      exact (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
        ).aestronglyMeasurable.mul ((stronglyMeasurable_heatCauchyPotential_comp hgn t
        ).comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    exact tendsto_nhds_unique ((htend t x).comp (tendsto_add_atTop_nat 1))
      ((tendsto_const_nhds.add houter).congr fun n ↦ by
        change shiftedDuhamelOp L F u₀ (seq n) t x = seq (n + 1) t x
        simp only [seq, ht, ↓reduceIte])
  exact ⟨u, hu_sm, hu_mem, (duhamel_iff_shiftedDuhamel_on_slab (g := fun s y ↦ F s y (u s y)) L
    hu₀_m (fun y ↦ abs_le_max_abs_of_mem_Icc (hu₀_mem y)) hu_sm
    (fun t _ x ↦ abs_le_max_abs_of_mem_Icc (hu_mem t x))
    (hcomp_m u hu_sm) (fun t ht x ↦ hFbdd u hu_mem t ht x)).mpr hu_shift⟩

/-- **Global existence, uniqueness, $[a, b]$-invariance, and regularity for mild solutions.**
Given strongly measurable $u_0 : \mathbb{R} \to [a, b]$ and jointly measurable reaction $F$ that
is locally-in-time Lipschitz in $z$ on $[a, b]$ with $F(t, x, a) \ge 0$ and $F(t, x, b) \le 0$ for
$t \ge 0$, there exists a unique global Duhamel solution $u$ with values in $[a, b]$. Moreover,
$u$ is automatically jointly continuous on $(0, \infty) \times \mathbb{R}$. -/
theorem exists_isGlobalDuhamelSolution_mem_Icc {F : ℝ → ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hu₀_m : StronglyMeasurable u₀) (hu₀_mem : ∀ x, u₀ x ∈ Icc a b)
    (hF_meas : Measurable (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2))
    (hFa : ∀ t ≥ 0, ∀ x, 0 ≤ F t x a) (hFb : ∀ t ≥ 0, ∀ x, F t x b ≤ 0)
    (hLip : ∀ T > 0, ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Icc 0 T, ∀ x, ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b,
        |F t x z₁ - F t x z₂| ≤ L * |z₁ - z₂|) :
    ∃ u : ℝ → ℝ → ℝ, IsGlobalDuhamelSolution F u₀ u ∧
      (∀ t ≥ 0, ∀ x, u t x ∈ Icc a b) ∧ ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ univ) ∧
      ∀ v : ℝ → ℝ → ℝ, IsGlobalDuhamelSolution F u₀ v → (∀ s ≥ 0, ∀ y, v s y ∈ Icc a b) →
        ∀ t ≥ 0, ∀ x, v t x = u t x := by
  have hcomp_m : ∀ w : ℝ → ℝ → ℝ, StronglyMeasurable (Function.uncurry w) →
      StronglyMeasurable (Function.uncurry fun s y ↦ F s y (w s y)) := fun w hw ↦
    (hF_meas.comp (measurable_fst.prodMk (measurable_snd.prodMk hw.measurable))).stronglyMeasurable
  have hex : ∀ N : ℕ, ∃ u : ℝ → ℝ → ℝ, StronglyMeasurable (Function.uncurry u) ∧
      (∀ t x, u t x ∈ Icc a b) ∧ ∀ t ∈ Icc 0 (N : ℝ), ∀ x : ℝ, u t x =
        TauCeti.heatCauchyPotential u₀ t x +
          TauCeti.heatDuhamelPotential (fun s y ↦ F s y (u s y)) t x := fun N ↦ by
    obtain ⟨L, hL, hL_lip⟩ := hLip ((N : ℝ) + 1) (by positivity)
    exact exists_slab_duhamel_mem_Icc hab hL hu₀_m hu₀_mem hF_meas
      (fun t ht x ↦ hFa t ht.1 x) (fun t ht x ↦ hFb t ht.1 x)
      (fun t ht x ↦ hL_lip t ⟨ht.1, by linarith [ht.2]⟩ x)
  choose W hW_m hW_mem hW_eq using hex
  have hagree : ∀ (N₁ N₂ : ℕ), N₁ ≤ N₂ → ∀ t ∈ Icc 0 (N₁ : ℝ), ∀ x : ℝ, W N₁ t x = W N₂ t x := by
    intro N₁ N₂ hN t ht x; obtain ⟨L, hL, hL_lip⟩ := hLip ((N₁ : ℝ) + 1) (by positivity)
    have hF_bd : ∀ w : ℝ → ℝ → ℝ, (∀ s y, w s y ∈ Icc a b) →
        ∀ s ∈ Icc 0 (N₁ : ℝ), ∀ y, |F s y (w s y)| ≤ L * (b - a) := fun w hw s hs y ↦
      abs_le_lip_of_sign_Icc hab hL (hFa s hs.1 y) (hFb s hs.1 y) (hw s y)
        (hL_lip s ⟨hs.1, by linarith [hs.2]⟩ y)
    have hN' : (N₁ : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN
    have hw := abs_sub_le_weighted_of_slab_duhamel (T := (N₁ : ℝ)) (M₀ := 0) (L := L) (K := L + 1)
      (Nat.cast_nonneg N₁) le_rfl hL (by linarith) hu₀_m
      (fun y ↦ abs_le_max_abs_of_mem_Icc (hu₀_mem y)) hu₀_m
      (fun y ↦ abs_le_max_abs_of_mem_Icc (hu₀_mem y))
      (fun s _ y ↦ abs_le_max_abs_of_mem_Icc (hW_mem N₁ s y))
      (fun s _ y ↦ abs_le_max_abs_of_mem_Icc (hW_mem N₂ s y))
      (hcomp_m _ (hW_m N₁)) (hF_bd _ (hW_mem N₁)) (hcomp_m _ (hW_m N₂)) (hF_bd _ (hW_mem N₂))
      (hW_eq N₁) (fun s hs y ↦ hW_eq N₂ s ⟨hs.1, hs.2.trans hN'⟩ y) (fun _ ↦ by simp)
      (fun s hs y ↦ hL_lip s ⟨hs.1.le, by linarith [hs.2]⟩ y
        _ (hW_mem N₁ s y) _ (hW_mem N₂ s y)) t ht x
    rw [mul_zero] at hw
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right hw (Real.exp_pos _)))
  set u : ℝ → ℝ → ℝ := fun t x ↦ if 0 ≤ t then W ⌈t⌉₊ t x else a
  have hsm_N : ∀ N : ℕ, StronglyMeasurable (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then W N p.1 p.2 else a) :=
    fun N ↦ (show (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then W N p.1 p.2 else a) =
        (Ici 0 ×ˢ (univ : Set ℝ)).piecewise (Function.uncurry (W N)) (fun _ ↦ a) from
        funext fun ⟨_, _⟩ ↦ by simp [Set.piecewise]) ▸
      (hW_m N).piecewise (measurableSet_Ici.prod MeasurableSet.univ) stronglyMeasurable_const
  have hu_sm : StronglyMeasurable (Function.uncurry u) :=
    stronglyMeasurable_of_tendsto atTop hsm_N (tendsto_pi_nhds.mpr fun p ↦
      tendsto_const_nhds.congr' ((eventually_ge_atTop ⌈p.1⌉₊).mono fun N hN ↦ by
        change (if 0 ≤ p.1 then W ⌈p.1⌉₊ p.1 p.2 else a) = _
        split_ifs with ht
        · exact hagree ⌈p.1⌉₊ N hN p.1 ⟨ht, Nat.le_ceil p.1⟩ p.2
        · rfl))
  have hu_mem : ∀ t x, u t x ∈ Icc a b := fun t x ↦ by
    simp only [u]; split_ifs
    · exact hW_mem _ _ _
    · exact ⟨le_rfl, hab⟩
  have hu_sol : IsGlobalDuhamelSolution F u₀ u := by
    refine ⟨hu_sm, fun _ _ ↦ ⟨max |a| |b|, fun t _ x ↦ abs_le_max_abs_of_mem_Icc (hu_mem t x)⟩,
      hcomp_m u hu_sm, fun T hT ↦ ?_, fun t ht x ↦ ?_⟩
    · obtain ⟨L, hL, hL_lip⟩ := hLip T hT
      exact ⟨L * (b - a), fun t ht x ↦
        abs_le_lip_of_sign_Icc hab hL (hFa t ht.1 x) (hFb t ht.1 x) (hu_mem t x) (hL_lip t ht x)⟩
    · set N : ℕ := ⌈t⌉₊
      have hmatch : ∀ s ∈ Icc 0 t, ∀ y, u s y = W N s y := fun s hs y ↦ by
        simp only [u, hs.1, ↓reduceIte]
        exact hagree ⌈s⌉₊ N (Nat.ceil_mono hs.2) s ⟨hs.1, Nat.le_ceil s⟩ y
      have hD_eq : TauCeti.heatDuhamelPotential (fun s y ↦ F s y (u s y)) t x =
          TauCeti.heatDuhamelPotential (fun s y ↦ F s y (W N s y)) t x := by
        rw [TauCeti.heatDuhamelPotential_def, TauCeti.heatDuhamelPotential_def]
        exact intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le ht] at hs; congr 1; ext y; rw [hmatch s hs y]
      rw [hmatch t ⟨ht, le_rfl⟩ x, hD_eq, hW_eq N t ⟨ht, Nat.le_ceil t⟩ x]
  exact ⟨u, hu_sol, fun t _ x ↦ hu_mem t x, hu_sol.continuousOn_Ioi, fun v hv hv_mem ↦
    eq_of_isGlobalDuhamelSolution_mem_Icc hv hu_sol hv_mem (fun t _ x ↦ hu_mem t x) hLip⟩

/-- **Global existence, uniqueness, $[0, 1]$-invariance, and regularity** for mild solutions of
reactions satisfying $F(t, x, 0) \ge 0$ and $F(t, x, 1) \le 0$. -/
theorem exists_isGlobalDuhamelSolution_mem_Icc_zero_one {F : ℝ → ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    (hu₀_m : StronglyMeasurable u₀) (hu₀_mem : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1)
    (hF_meas : Measurable (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2))
    (hF0 : ∀ t ≥ 0, ∀ x, 0 ≤ F t x 0) (hF1 : ∀ t ≥ 0, ∀ x, F t x 1 ≤ 0)
    (hLip : ∀ T > 0, ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Icc 0 T, ∀ x, ∀ z₁ ∈ Icc (0 : ℝ) 1, ∀ z₂ ∈ Icc (0 : ℝ) 1,
        |F t x z₁ - F t x z₂| ≤ L * |z₁ - z₂|) :
    ∃ u : ℝ → ℝ → ℝ, IsGlobalDuhamelSolution F u₀ u ∧
      (∀ t ≥ 0, ∀ x, u t x ∈ Icc (0 : ℝ) 1) ∧ ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ univ) ∧
      ∀ v : ℝ → ℝ → ℝ, IsGlobalDuhamelSolution F u₀ v →
        (∀ s ≥ 0, ∀ y, v s y ∈ Icc (0 : ℝ) 1) → ∀ t ≥ 0, ∀ x, v t x = u t x :=
  exists_isGlobalDuhamelSolution_mem_Icc zero_le_one hu₀_m hu₀_mem hF_meas hF0 hF1 hLip

/-- **Fisher--KPP / logistic positive witness.** For any strongly measurable initial datum
$u_0 : \mathbb{R} \to [0, 1]$, the equation $\partial_t u - \partial_{xx} u = u (1 - u)$ admits a
unique $[0, 1]$-valued global Duhamel solution $u$, which is jointly continuous on
$(0, \infty) \times \mathbb{R}$. -/
theorem exists_isGlobalDuhamelSolution_fisherKPP {u₀ : ℝ → ℝ}
    (hu₀_m : StronglyMeasurable u₀) (hu₀_mem : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) :
    ∃ u : ℝ → ℝ → ℝ, IsGlobalDuhamelSolution (fun _ _ z ↦ z * (1 - z)) u₀ u ∧
      (∀ t ≥ 0, ∀ x, u t x ∈ Icc (0 : ℝ) 1) ∧ ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ univ) ∧
      ∀ v : ℝ → ℝ → ℝ, IsGlobalDuhamelSolution (fun _ _ z ↦ z * (1 - z)) u₀ v →
        (∀ s ≥ 0, ∀ y, v s y ∈ Icc (0 : ℝ) 1) → ∀ t ≥ 0, ∀ x, v t x = u t x :=
  exists_isGlobalDuhamelSolution_mem_Icc_zero_one (F := fun _ _ z ↦ z * (1 - z)) hu₀_m hu₀_mem
    (by fun_prop) (fun _ _ _ ↦ by norm_num) (fun _ _ _ ↦ by norm_num) fun _ _ ↦
      ⟨2, zero_le_two, fun _ _ _ z₁ hz₁ z₂ hz₂ ↦ by
        rw [show z₁ * (1 - z₁) - z₂ * (1 - z₂) = (1 - z₁ - z₂) * (z₁ - z₂) by ring, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hz₁.2, hz₂.2],
          by linarith [hz₁.1, hz₂.1]⟩) (abs_nonneg _)⟩

end ComparisonExistence

end TauCeti.PDE
