module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.HalfSpaceBoundary
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.HalfSpaceDensity
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.HalfSpaceDuality
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.WholeSpaceStokes

/-!
# Half-Space 3D Stokes Resolvent Theory in $L^q(\mathbb{R}^3_+)$

Assembles the complete half-space 3D Stokes resolvent theory for $1 < q < \infty$ and
$\mathrm{Re}\,\lambda > 0$ on $\mathbb{R}^3_+ = \{x_3 > 0\}$:
- `exists_halfSpace_stokes_resolvent`: existence of $(u, Du, D^2 u, Dp)$ in $W^{2,q}_0 \times L^q$
  solving $(\lambda - \Delta) u + Dp = F$, $\mathrm{div}\,u = g = \mathrm{div}\,G$ with
  zero Dirichlet trace (lifted from $L^q \cap L^2$ via `HalfSpaceDensity`) and $\lambda$-uniform
  resolvent bound;
- `ae_eq_zero_of_halfSpace_stokes`: $L^q$ uniqueness by $L^q$–$L^{q'}$ duality using
  `HalfSpaceDuality` and `HalfSpaceReflection`;
- `exists_halfSpace_stokes_apriori`: $\lambda$-uniform a priori $W^{2,q}$ resolvent estimate;
- `halfSpace_stokes_compat`: $L^q$–$L^r$ compatibility for $1 < q, r < \infty$.
-/

public section

noncomputable section

namespace TauCeti.PDE

open _root_.MeasureTheory Metric Set Filter TopologicalSpace ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace

/-! ### Helper Lemmas -/

private lemma ofReal_q_gt_one_hs {q : ℝ} (hq : 1 < q) : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < q)).mpr hq

private lemma fact_one_le_hs {q : ℝ} (hq : 1 < q) : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal q) :=
  ⟨(ofReal_q_gt_one_hs hq).le⟩

private lemma memLp_coord_hs {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {μ : Measure Euclid3}
    {f : Euclid3 → EuclideanSpace ℂ ι} (hf : MemLp f p μ) (i : ι) :
    MemLp (fun x ↦ f x i) p μ :=
  (EuclideanSpace.proj (𝕜 := ℂ) i).comp_memLp' hf

private lemma lpNorm_congr_ae_hs {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} {μ : Measure Euclid3}
    {f g : Euclid3 → E} (h : f =ᵐ[μ] g) :
    lpNorm f p μ = lpNorm g p μ := by
  simp only [lpNorm, eLpNorm_congr_ae h]

private lemma lpNorm_add_le_hs {E : Type*} [NormedAddCommGroup E] {q : ℝ} (hq : 1 < q)
    {μ : Measure Euclid3} {f g : Euclid3 → E}
    (hf : MemLp f (pQ3 q) μ) (hg : MemLp g (pQ3 q) μ) :
    lpNorm (fun x ↦ f x + g x) (pQ3 q) μ ≤ lpNorm f (pQ3 q) μ + lpNorm g (pQ3 q) μ := by
  have hp1 : (1 : ℝ≥0∞) ≤ pQ3 q := (ofReal_q_gt_one_hs hq).le
  have hle : eLpNorm (f + g) (pQ3 q) μ ≤ eLpNorm f (pQ3 q) μ + eLpNorm g (pQ3 q) μ :=
    eLpNorm_add_le hp1
  simp only [lpNorm]
  rw [← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩) hle

private lemma lpNorm_smul_eq_hs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {q : ℝ}
    {μ : Measure Euclid3} (c : ℂ) (f : Euclid3 → E) :
    lpNorm (fun x ↦ c • f x) (pQ3 q) μ = ‖c‖ * lpNorm f (pQ3 q) μ := by
  change (eLpNorm (c • f) (pQ3 q) μ).toReal = _
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg c)]
  rfl

private lemma lpNorm_restrict_le_hs {E : Type*} [NormedAddCommGroup E] {q : ℝ}
    {f : Euclid3 → E} (hf : MemLp f (pQ3 q) (volume : Measure Euclid3)) :
    lpNorm f (pQ3 q) μHs3 ≤ lpNorm f (pQ3 q) volume :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f Measure.restrict_le_self)

private lemma norm_integral_mul_le_hs {q r : ℝ} (hq : 1 < q) (hr : 1 < r)
    (hqr : q.HolderConjugate r) {u v : Euclid3 → ℂ}
    (hu : MemLp u (pQ3 q) μHs3) (hv : MemLp v (pQ3 r) μHs3) :
    Integrable (fun x ↦ u x * v x) μHs3 ∧
      ‖∫ x in halfSpace3, u x * v x‖ ≤ lpNorm u (pQ3 q) μHs3 * lpNorm v (pQ3 r) μHs3 := by
  have hr_eq : r = q / (q - 1) := by
    have h1 := hqr.inv_add_inv_eq_one
    have hq0 : q ≠ 0 := by linarith
    have hr0 : r ≠ 0 := by linarith
    have hqm : q - 1 ≠ 0 := by linarith
    field_simp [hq0, hr0, hqm] at h1 ⊢
    linarith
  subst hr_eq
  have hiu : MemLp (halfSpace3.indicator u) (pQ3 q) volume :=
    (memLp_indicator_iff_restrict measurableSet_halfSpace3.nullMeasurableSet).mpr hu
  have hiv : MemLp (halfSpace3.indicator v) (pQ3 (q / (q - 1))) volume :=
    (memLp_indicator_iff_restrict measurableSet_halfSpace3.nullMeasurableSet).mpr hv
  have hmul := norm_integral_mul_le_lpNorm_mul hq hiu hiv
  have hind : (fun x ↦ halfSpace3.indicator u x * halfSpace3.indicator v x) =
      halfSpace3.indicator (fun x ↦ u x * v x) := by
    ext x; by_cases hx : x ∈ halfSpace3 <;> simp [hx]
  have hint : Integrable (fun x ↦ u x * v x) μHs3 := by
    rw [hind] at hmul
    exact (integrable_indicator_iff measurableSet_halfSpace3).mp hmul.1
  refine ⟨hint, ?_⟩
  rw [hind, integral_indicator measurableSet_halfSpace3] at hmul
  have hlu : lpNorm (halfSpace3.indicator u) (pQ3 q) volume = lpNorm u (pQ3 q) μHs3 := by
    simp only [lpNorm, eLpNorm_indicator_eq_eLpNorm_restrict
      measurableSet_halfSpace3.nullMeasurableSet]
  have hlv : lpNorm (halfSpace3.indicator v) (pQ3 (q / (q - 1))) volume =
      lpNorm v (pQ3 (q / (q - 1))) μHs3 := by
    simp only [lpNorm, eLpNorm_indicator_eq_eLpNorm_restrict
      measurableSet_halfSpace3.nullMeasurableSet]
  rw [hlu, hlv] at hmul
  exact hmul.2

private lemma isCurlFreeOn_mono_hs {Ω₁ Ω₂ : Set Euclid3} (hsub : Ω₁ ⊆ Ω₂)
    {p : Euclid3 → Vec3C} (h : IsCurlFreeOn Ω₂ p) : IsCurlFreeOn Ω₁ p := by
  rw [isCurlFreeOn_iff] at h ⊢
  intro k l φ hφ
  have hφ₂ : IsSmoothCompactSupportedOn Ω₂ φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hsub⟩
  have heq (a b : Fin 3) :
      ∫ x in Ω₁, p x a * (partialDerivReal b φ x : ℂ) =
        ∫ x in Ω₂, p x a * (partialDerivReal b φ x : ℂ) := by
    have h1 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := Ω₁)
      (f := fun x ↦ p x a * (partialDerivReal b φ x : ℂ)) fun x hx ↦ by
        have h0 : partialDerivReal b φ x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx ((hφ.partialDerivReal b).2.2 hm)
        rw [h0, Complex.ofReal_zero, mul_zero]
    have h2 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := Ω₂)
      (f := fun x ↦ p x a * (partialDerivReal b φ x : ℂ)) fun x hx ↦ by
        have h0 : partialDerivReal b φ x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx ((hφ₂.partialDerivReal b).2.2 hm)
        rw [h0, Complex.ofReal_zero, mul_zero]
    exact h1.trans h2.symm
  rw [heq k l, heq l k]
  exact h k l φ hφ₂

private lemma isCurlFreeOn_add_hs {q : ℝ} (hq : 1 < q) {p₁ p₂ : Euclid3 → Vec3C}
    (hp₁ : MemLp p₁ (pQ3 q) μHs3) (hp₂ : MemLp p₂ (pQ3 q) μHs3)
    (h₁ : IsCurlFreeOn halfSpace3 p₁) (h₂ : IsCurlFreeOn halfSpace3 p₂) :
    IsCurlFreeOn halfSpace3 (fun x ↦ p₁ x + p₂ x) := by
  rw [isCurlFreeOn_iff] at h₁ h₂ ⊢
  intro k l φ hφ
  have hφ_univ : IsSmoothCompactSupportedOn Set.univ φ := ⟨hφ.1, hφ.2.1, subset_univ _⟩
  have hi (p : Euclid3 → Vec3C) (hp : MemLp p (pQ3 q) μHs3) (a b : Fin 3) :
      Integrable (fun x ↦ p x a * (partialDerivReal b φ x : ℂ)) μHs3 :=
    integrableOn_mul_cc_hs_ht hq (memLp_coord_hs hp a) (hφ_univ.partialDerivReal b)
  have hsplit (a b : Fin 3) :
      ∫ x in halfSpace3, (p₁ x + p₂ x) a * (partialDerivReal b φ x : ℂ) =
        (∫ x in halfSpace3, p₁ x a * (partialDerivReal b φ x : ℂ)) +
          ∫ x in halfSpace3, p₂ x a * (partialDerivReal b φ x : ℂ) := by
    have heq : (fun x ↦ (p₁ x + p₂ x) a * (partialDerivReal b φ x : ℂ)) =
        fun x ↦ p₁ x a * (partialDerivReal b φ x : ℂ) +
          p₂ x a * (partialDerivReal b φ x : ℂ) := by
      ext x; simp [add_mul]
    rw [heq, integral_add (hi p₁ hp₁ a b) (hi p₂ hp₂ a b)]
  rw [hsplit k l, hsplit l k, h₁ k l φ hφ, h₂ k l φ hφ]

private lemma isCurlFreeOn_sub_memLp {Ω : Set Euclid3} (hΩ : MeasurableSet Ω) {q : ℝ}
    (hq : 1 < q) {p₁ p₂ : Euclid3 → Vec3C}
    (hp₁ : MemLp p₁ (pQ3 q) (volume.restrict Ω))
    (hp₂ : MemLp p₂ (pQ3 q) (volume.restrict Ω))
    (h₁ : IsCurlFreeOn Ω p₁) (h₂ : IsCurlFreeOn Ω p₂) :
    IsCurlFreeOn Ω (fun x ↦ p₁ x - p₂ x) := by
  have hi (p : Euclid3 → Vec3C) (hp : MemLp p (pQ3 q) (volume.restrict Ω)) (k l : Fin 3)
      (φ : Euclid3 → ℝ) (hφ : IsSmoothCompactSupportedOn Ω φ) :
      IntegrableOn (fun x ↦ p x k * (partialDerivReal l φ x : ℂ)) Ω volume := by
    have hdφ := hφ.partialDerivReal l
    have hφ_m : MemLp (fun x ↦ (partialDerivReal l φ x : ℂ)) (pQ3 (q / (q - 1)))
        (volume.restrict Ω) :=
      ((Complex.continuous_ofReal.comp hdφ.2.1.continuous).memLp_of_hasCompactSupport
        (hdφ.1.comp_left Complex.ofReal_zero)).restrict Ω
    have hmul := norm_integral_mul_le_lpNorm_mul hq
      ((memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr (memLp_coord_hs hp k))
      ((memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr hφ_m)
    have hind : (fun x ↦ Ω.indicator (fun y ↦ p y k) x *
          Ω.indicator (fun y ↦ (partialDerivReal l φ y : ℂ)) x) =
        Ω.indicator (fun x ↦ p x k * (partialDerivReal l φ x : ℂ)) := by
      ext x; by_cases hx : x ∈ Ω <;> simp [hx]
    rw [hind] at hmul; exact (integrable_indicator_iff hΩ).mp hmul.1
  exact isCurlFreeOn_sub h₁ h₂ (hi p₁ hp₁) (hi p₂ hp₂)

private lemma hasDivWithZeroNormal_congr_ae {G : Euclid3 → Vec3C} {g₁ g₂ : Euclid3 → ℂ}
    (hdiv : HasDivWithZeroNormalTraceOnHalfSpace G g₁) (heq : g₁ =ᵐ[μHs3] g₂) :
    HasDivWithZeroNormalTraceOnHalfSpace G g₂ := fun φ hφ ↦ by
  rw [hdiv φ hφ]; congr 1; exact integral_congr_ae (heq.mono fun x hx ↦ by dsimp only; rw [hx])

private lemma hasDivWithZeroNormal_sub {q : ℝ} (hq : 1 < q)
    {G₁ G₂ : Euclid3 → Vec3C} {g₁ g₂ : Euclid3 → ℂ}
    (hG₁ : MemLp G₁ (pQ3 q) μHs3) (hG₂ : MemLp G₂ (pQ3 q) μHs3)
    (hg₁ : MemLp g₁ (pQ3 q) μHs3) (hg₂ : MemLp g₂ (pQ3 q) μHs3)
    (h₁ : HasDivWithZeroNormalTraceOnHalfSpace G₁ g₁)
    (h₂ : HasDivWithZeroNormalTraceOnHalfSpace G₂ g₂) :
    HasDivWithZeroNormalTraceOnHalfSpace (fun x ↦ G₁ x - G₂ x) (fun x ↦ g₁ x - g₂ x) := by
  intro φ hφ
  have hL1 : Integrable (fun x ↦ ∑ j : Fin 3, G₁ x j * (partialDerivReal j φ x : ℂ)) μHs3 :=
    integrable_finsetSum Finset.univ fun j _ ↦
      integrableOn_mul_cc_hs_ht hq (memLp_coord_hs hG₁ j) (hφ.partialDerivReal j)
  have hL2 : Integrable (fun x ↦ ∑ j : Fin 3, G₂ x j * (partialDerivReal j φ x : ℂ)) μHs3 :=
    integrable_finsetSum Finset.univ fun j _ ↦
      integrableOn_mul_cc_hs_ht hq (memLp_coord_hs hG₂ j) (hφ.partialDerivReal j)
  have hR1 : Integrable (fun x ↦ g₁ x * (φ x : ℂ)) μHs3 := integrableOn_mul_cc_hs_ht hq hg₁ hφ
  have hR2 : Integrable (fun x ↦ g₂ x * (φ x : ℂ)) μHs3 := integrableOn_mul_cc_hs_ht hq hg₂ hφ
  have heqL : (fun x ↦ ∑ j : Fin 3, (G₁ x - G₂ x) j * (partialDerivReal j φ x : ℂ)) =
      fun x ↦ (∑ j : Fin 3, G₁ x j * (partialDerivReal j φ x : ℂ)) -
        ∑ j : Fin 3, G₂ x j * (partialDerivReal j φ x : ℂ) := by
    ext x; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by simp [sub_mul]
  have heqR : (fun x ↦ (g₁ x - g₂ x) * (φ x : ℂ)) =
      fun x ↦ g₁ x * (φ x : ℂ) - g₂ x * (φ x : ℂ) := by ext x; ring
  rw [heqL, heqR, integral_sub hL1 hL2, integral_sub hR1 hR2, h₁ φ hφ, h₂ φ hφ]; ring

private lemma hasWeakGradScalarOn_sub_hs {Ω : Set Euclid3} {g₁ g₂ : Euclid3 → ℂ}
    {Dg₁ Dg₂ : Euclid3 → Vec3C}
    (h₁ : HasWeakGradScalarOn Ω g₁ Dg₁) (h₂ : HasWeakGradScalarOn Ω g₂ Dg₂) :
    HasWeakGradScalarOn Ω (fun x ↦ g₁ x - g₂ x) (fun x ↦ Dg₁ x - Dg₂ x) := fun k ↦ by
  simpa using (h₁ k).sub (h₂ k)

private lemma hasZeroDirichletTraceOn_sub_hs {q : ℝ} (hq : 1 < q)
    {u₁ u₂ : Euclid3 → Vec3C} {Du₁ Du₂ : Euclid3 → Mat3C}
    (hu₁ : MemLp u₁ (pQ3 q) μHs3) (hu₂ : MemLp u₂ (pQ3 q) μHs3)
    (hDu₁ : MemLp Du₁ (pQ3 q) μHs3) (hDu₂ : MemLp Du₂ (pQ3 q) μHs3)
    (hgrad₁ : HasWeakSpatialGradVec halfSpace3 u₁ Du₁)
    (hgrad₂ : HasWeakSpatialGradVec halfSpace3 u₂ Du₂)
    (ht₁ : HasZeroDirichletTraceOn halfSpace3 q u₁ Du₁)
    (ht₂ : HasZeroDirichletTraceOn halfSpace3 q u₂ Du₂) :
    HasZeroDirichletTraceOn halfSpace3 q (fun x ↦ u₁ x - u₂ x) (fun x ↦ Du₁ x - Du₂ x) := by
  refine hasZeroDirichletTraceOn_halfSpace3_of_zeroExtension hq (hu₁.sub hu₂) (hDu₁.sub hDu₂)
    (hgrad₁.sub hgrad₂) fun j φ hφ ↦ ?_
  have hi_u1 := integrableOn_mul_cc_hs_ht hq (memLp_coord_hs hu₁ j) (hφ.partialDerivReal 2)
  have hi_u2 := integrableOn_mul_cc_hs_ht hq (memLp_coord_hs hu₂ j) (hφ.partialDerivReal 2)
  have hi_D1 := integrableOn_mul_cc_hs_ht hq (memLp_coord_hs hDu₁ (j, 2)) hφ
  have hi_D2 := integrableOn_mul_cc_hs_ht hq (memLp_coord_hs hDu₂ (j, 2)) hφ
  have heqL : (fun x ↦ (u₁ x - u₂ x) j * (partialDerivReal 2 φ x : ℂ)) =
      fun x ↦ u₁ x j * (partialDerivReal 2 φ x : ℂ) - u₂ x j * (partialDerivReal 2 φ x : ℂ) := by
    ext x; simp [sub_mul]
  have heqR : (fun x ↦ (Du₁ x - Du₂ x) (j, 2) * (φ x : ℂ)) =
      fun x ↦ Du₁ x (j, 2) * (φ x : ℂ) - Du₂ x (j, 2) * (φ x : ℂ) := by
    ext x; simp [sub_mul]
  rw [heqL, heqR, integral_sub hi_u1 hi_u2, integral_sub hi_D1 hi_D2,
    zeroExtension_ibp_of_hasZeroDirichletTraceOn_halfSpace3 hq hu₁ hDu₁ ht₁ j 2 hφ,
    zeroExtension_ibp_of_hasZeroDirichletTraceOn_halfSpace3 hq hu₂ hDu₂ ht₂ j 2 hφ]; ring

private lemma evenExtHs_sub (g₁ g₂ : Euclid3 → ℂ) :
    evenExtHs (fun x ↦ g₁ x - g₂ x) = fun x ↦ evenExtHs g₁ x - evenExtHs g₂ x := by
  ext x; by_cases hx : 0 < x 2
  · simp [evenExtHs_of_pos _ hx]
  · change (if 0 < x 2 then g₁ x - g₂ x else g₁ (reflectHs3 x) - g₂ (reflectHs3 x)) =
      (if 0 < x 2 then g₁ x else g₁ (reflectHs3 x)) -
        (if 0 < x 2 then g₂ x else g₂ (reflectHs3 x)); simp [hx]

private lemma oddExtHs_sub (g₁ g₂ : Euclid3 → ℂ) :
    oddExtHs (fun x ↦ g₁ x - g₂ x) = fun x ↦ oddExtHs g₁ x - oddExtHs g₂ x := by
  ext x; by_cases hx : 0 < x 2
  · simp [oddExtHs_of_pos _ hx]
  · change (if 0 < x 2 then g₁ x - g₂ x else -(g₁ (reflectHs3 x) - g₂ (reflectHs3 x))) =
      (if 0 < x 2 then g₁ x else -g₁ (reflectHs3 x)) -
        (if 0 < x 2 then g₂ x else -g₂ (reflectHs3 x)); simp [hx]; ring

private lemma reflectVecEvenOdd_sub (F₁ F₂ : Euclid3 → Vec3C) :
    reflectVecEvenOdd (fun x ↦ F₁ x - F₂ x) =
      fun x ↦ reflectVecEvenOdd F₁ x - reflectVecEvenOdd F₂ x := by
  ext x j; simp only [reflectVecEvenOdd_apply, PiLp.sub_apply]; split_ifs
  · exact congrFun (oddExtHs_sub (fun y ↦ F₁ y 2) (fun y ↦ F₂ y 2)) x
  · exact congrFun (evenExtHs_sub (fun y ↦ F₁ y j) (fun y ↦ F₂ y j)) x

/-! ### Linearity and Congruence of `blCorr` and Its Derivatives -/

section CorrectorLinearity

private lemma blCorr_sub_ae {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U₁ U₂ : Euclid3 → Vec3C} {DU₁ DU₂ : Euclid3 → Mat3C} {G₁ G₂ : Euclid3 → Vec3C}
    (hU₁ : MemLp U₁ (pQ3 q) μHs3) (hDU₁ : MemLp DU₁ (pQ3 q) μHs3) (hG₁ : MemLp G₁ (pQ3 q) μHs3)
    (hU₂ : MemLp U₂ (pQ3 q) μHs3) (hDU₂ : MemLp DU₂ (pQ3 q) μHs3) (hG₂ : MemLp G₂ (pQ3 q) μHs3) :
    blCorr hq hlam (hU₁.sub hU₂) (hDU₁.sub hDU₂) (hG₁.sub hG₂) =ᵐ[μHs3]
      fun x ↦ blCorr hq hlam hU₁ hDU₁ hG₁ x - blCorr hq hlam hU₂ hDU₂ hG₂ x := by
  have hcoord (j : Fin 3) :
      (fun x ↦ blCorr hq hlam (hU₁.sub hU₂) (hDU₁.sub hDU₂) (hG₁.sub hG₂) x j) =ᵐ[μHs3]
        fun x ↦ blCorr hq hlam hU₁ hDU₁ hG₁ x j - blCorr hq hlam hU₂ hDU₂ hG₂ x j := by
    let pDU (a : Fin 3 × Fin 3) := (EuclideanSpace.proj (𝕜 := ℂ) a)
    let pU (a : Fin 3) := (EuclideanSpace.proj (𝕜 := ℂ) a)
    have hW1_a := (blOp3_congr_fun hq
      ((hmExpB hlam).mul_left_mihlin (isOrder2MihlinEuclid2_const 1))
      ((pDU (j, 2)).comp_memLp' (hDU₁.sub hDU₂))
      (((pDU (j, 2)).comp_memLp' hDU₁).sub ((pDU (j, 2)).comp_memLp' hDU₂))
      (Eventually.of_forall fun x ↦ map_sub (pDU (j, 2)) (DU₁ x) (DU₂ x))).trans
      (blOp3_sub_fun hq ((hmExpB hlam).mul_left_mihlin (isOrder2MihlinEuclid2_const 1))
        ((pDU (j, 2)).comp_memLp' hDU₁) ((pDU (j, 2)).comp_memLp' hDU₂))
    have hW1_b := (blOp3_congr_fun hq
      ((hmBExpB hlam).mul_left_mihlin (isOrder2MihlinEuclid2_const 1))
      ((pU j).comp_memLp' (hU₁.sub hU₂))
      (((pU j).comp_memLp' hU₁).sub ((pU j).comp_memLp' hU₂))
      (Eventually.of_forall fun x ↦ map_sub (pU j) (U₁ x) (U₂ x))).trans
      (blOp3_sub_fun hq ((hmBExpB hlam).mul_left_mihlin (isOrder2MihlinEuclid2_const 1))
        ((pU j).comp_memLp' hU₁) ((pU j).comp_memLp' hU₂))
    have hV_a := (blOp3_congr_fun hq
      ((hmExpB hlam).mul_left_mihlin (mihlinBlCoef j))
      ((pDU (2, 2)).comp_memLp' (hDU₁.sub hDU₂))
      (((pDU (2, 2)).comp_memLp' hDU₁).sub ((pDU (2, 2)).comp_memLp' hDU₂))
      (Eventually.of_forall fun x ↦ map_sub (pDU (2, 2)) (DU₁ x) (DU₂ x))).trans
      (blOp3_sub_fun hq ((hmExpB hlam).mul_left_mihlin (mihlinBlCoef j))
        ((pDU (2, 2)).comp_memLp' hDU₁) ((pDU (2, 2)).comp_memLp' hDU₂))
    have hV_b := (blOp3_congr_fun hq
      ((hmBExpB hlam).mul_left_mihlin (mihlinBlCoef j))
      ((pU 2).comp_memLp' (hU₁.sub hU₂))
      (((pU 2).comp_memLp' hU₁).sub ((pU 2).comp_memLp' hU₂))
      (Eventually.of_forall fun x ↦ map_sub (pU 2) (U₁ x) (U₂ x))).trans
      (blOp3_sub_fun hq ((hmBExpB hlam).mul_left_mihlin (mihlinBlCoef j))
        ((pU 2).comp_memLp' hU₁) ((pU 2).comp_memLp' hU₂))
    have hH (m : Fin 3) := (blOp3_congr_fun hq
      ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m))
      (((pU m).comp_memLp' (hU₁.sub hU₂)).sub ((pU m).comp_memLp' (hG₁.sub hG₂)))
      ((((pU m).comp_memLp' hU₁).sub ((pU m).comp_memLp' hG₁)).sub
        (((pU m).comp_memLp' hU₂).sub ((pU m).comp_memLp' hG₂)))
      (Eventually.of_forall fun x ↦ by
        simp only [Pi.sub_apply, Function.comp_apply, map_sub]; ring)).trans
      (blOp3_sub_fun hq
        ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m))
        (((pU m).comp_memLp' hU₁).sub ((pU m).comp_memLp' hG₁))
        (((pU m).comp_memLp' hU₂).sub ((pU m).comp_memLp' hG₂)))
    have hC (m : Fin 3) := (blOp3_congr_fun hq
      (((hmAMExpA hlam).mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m))
      (blCplData_memLp (hDU₁.sub hDU₂) m)
      ((blCplData_memLp hDU₁ m).sub (blCplData_memLp hDU₂ m))
      (Eventually.of_forall fun x ↦ by
        match m with
        | 0 => simp only [blCplData_zero, Pi.sub_apply, PiLp.sub_apply]; ring
        | 1 => simp only [blCplData_one, Pi.sub_apply, PiLp.sub_apply]; ring
        | 2 => simp only [blCplData_two, Pi.sub_apply, PiLp.sub_apply]; ring)).trans
      (blOp3_sub_fun hq
        (((hmAMExpA hlam).mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m))
        (blCplData_memLp hDU₁ m) (blCplData_memLp hDU₂ m))
    filter_upwards [hW1_a, hW1_b, hV_a, hV_b, ae_all_iff.mpr hH, ae_all_iff.mpr hC] with
      x h1a h1b hva hvb hH_x hC_x
    simp only [blCorr_apply, PiLp.add_apply, blCorrW1_apply, blCorrV_apply, blHarm_apply,
      blCoupled_apply, h1a, h1b, hva, hvb, hH_x, hC_x, Finset.sum_sub_distrib]
    ring
  filter_upwards [ae_all_iff.mpr hcoord] with x hx
  ext j; exact hx j

private lemma blCorr_congr_ae {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U₁ U₂ : Euclid3 → Vec3C} {DU₁ DU₂ : Euclid3 → Mat3C} {G₁ G₂ : Euclid3 → Vec3C}
    (hU₁ : MemLp U₁ (pQ3 q) μHs3) (hDU₁ : MemLp DU₁ (pQ3 q) μHs3) (hG₁ : MemLp G₁ (pQ3 q) μHs3)
    (hU₂ : MemLp U₂ (pQ3 q) μHs3) (hDU₂ : MemLp DU₂ (pQ3 q) μHs3) (hG₂ : MemLp G₂ (pQ3 q) μHs3)
    (heqU : U₁ =ᵐ[μHs3] U₂) (heqDU : DU₁ =ᵐ[μHs3] DU₂) (heqG : G₁ =ᵐ[μHs3] G₂) :
    blCorr hq hlam hU₁ hDU₁ hG₁ =ᵐ[μHs3] blCorr hq hlam hU₂ hDU₂ hG₂ := by
  have hcoord (j : Fin 3) :
      (fun x ↦ blCorr hq hlam hU₁ hDU₁ hG₁ x j) =ᵐ[μHs3]
        fun x ↦ blCorr hq hlam hU₂ hDU₂ hG₂ x j := by
    let pDU (a : Fin 3 × Fin 3) := (EuclideanSpace.proj (𝕜 := ℂ) a)
    let pU (a : Fin 3) := (EuclideanSpace.proj (𝕜 := ℂ) a)
    have hW1_a := blOp3_congr_fun hq
      ((hmExpB hlam).mul_left_mihlin (isOrder2MihlinEuclid2_const 1))
      ((pDU (j, 2)).comp_memLp' hDU₁) ((pDU (j, 2)).comp_memLp' hDU₂)
      (heqDU.mono fun _ h ↦ congrArg (pDU (j, 2)) h)
    have hW1_b := blOp3_congr_fun hq
      ((hmBExpB hlam).mul_left_mihlin (isOrder2MihlinEuclid2_const 1))
      ((pU j).comp_memLp' hU₁) ((pU j).comp_memLp' hU₂)
      (heqU.mono fun _ h ↦ congrArg (pU j) h)
    have hV_a := blOp3_congr_fun hq
      ((hmExpB hlam).mul_left_mihlin (mihlinBlCoef j))
      ((pDU (2, 2)).comp_memLp' hDU₁) ((pDU (2, 2)).comp_memLp' hDU₂)
      (heqDU.mono fun _ h ↦ congrArg (pDU (2, 2)) h)
    have hV_b := blOp3_congr_fun hq
      ((hmBExpB hlam).mul_left_mihlin (mihlinBlCoef j))
      ((pU 2).comp_memLp' hU₁) ((pU 2).comp_memLp' hU₂)
      (heqU.mono fun _ h ↦ congrArg (pU 2) h)
    have hH (m : Fin 3) := blOp3_congr_fun hq
      ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m))
      (((pU m).comp_memLp' hU₁).sub ((pU m).comp_memLp' hG₁))
      (((pU m).comp_memLp' hU₂).sub ((pU m).comp_memLp' hG₂))
      (heqU.mp (heqG.mono fun _ hG hU ↦ by
        simp only [Pi.sub_apply, Function.comp_apply, hU, hG]))
    have hC (m : Fin 3) := blOp3_congr_fun hq
      (((hmAMExpA hlam).mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m))
      (blCplData_memLp hDU₁ m) (blCplData_memLp hDU₂ m)
      (heqDU.mono fun x h ↦ by
        match m with
        | 0 => simp only [blCplData_zero, h]
        | 1 => simp only [blCplData_one, h]
        | 2 => simp only [blCplData_two, h])
    filter_upwards [hW1_a, hW1_b, hV_a, hV_b, ae_all_iff.mpr hH, ae_all_iff.mpr hC] with
      x h1a h1b hva hvb hH_x hC_x
    simp only [blCorr_apply, PiLp.add_apply, blCorrW1_apply, blCorrV_apply, blHarm_apply,
      blCoupled_apply, h1a, h1b, hva, hvb, hH_x, hC_x]
  filter_upwards [ae_all_iff.mpr hcoord] with x hx
  ext j; exact hx j

private lemma blCorrGrad_sub_ae {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U₁ U₂ : Euclid3 → Vec3C} {DU₁ DU₂ : Euclid3 → Mat3C}
    {D2U₁ D2U₂ : Euclid3 → Hess3C} {G₁ G₂ : Euclid3 → Vec3C}
    (hU₁ : MemLp U₁ (pQ3 q) μHs3) (hDU₁ : MemLp DU₁ (pQ3 q) μHs3)
    (hD2U₁ : MemLp D2U₁ (pQ3 q) μHs3) (hG₁ : MemLp G₁ (pQ3 q) μHs3)
    (hU₂ : MemLp U₂ (pQ3 q) μHs3) (hDU₂ : MemLp DU₂ (pQ3 q) μHs3)
    (hD2U₂ : MemLp D2U₂ (pQ3 q) μHs3) (hG₂ : MemLp G₂ (pQ3 q) μHs3)
    (hhess₁ : HasWeakSpatialHessVec halfSpace3 U₁ DU₁ D2U₁)
    (hhess₂ : HasWeakSpatialHessVec halfSpace3 U₂ DU₂ D2U₂)
    (hdiv₁ : HasDivWithZeroNormalTraceOnHalfSpace G₁ (fun x ↦ divOfGrad (DU₁ x)))
    (hdiv₂ : HasDivWithZeroNormalTraceOnHalfSpace G₂ (fun x ↦ divOfGrad (DU₂ x))) :
    blCorrGrad hq hlam (hU₁.sub hU₂) (hDU₁.sub hDU₂) =ᵐ[μHs3]
      fun x ↦ blCorrGrad hq hlam hU₁ hDU₁ x - blCorrGrad hq hlam hU₂ hDU₂ x := by
  have hdiv_sub : HasDivWithZeroNormalTraceOnHalfSpace (fun x ↦ G₁ x - G₂ x)
      (fun x ↦ divOfGrad ((DU₁ - DU₂) x)) := by
    have hdiv_g₁ : MemLp (fun x ↦ divOfGrad (DU₁ x)) (pQ3 q) μHs3 := by
      have heq : (fun x ↦ divOfGrad (DU₁ x)) = fun x ↦ ∑ j : Fin 3, DU₁ x (j, j) := by
        ext x; exact divOfGrad_def _
      rw [heq]
      exact memLp_finsetSum Finset.univ fun j _ ↦
        (EuclideanSpace.proj (𝕜 := ℂ) (j, j)).comp_memLp' hDU₁
    have hdiv_g₂ : MemLp (fun x ↦ divOfGrad (DU₂ x)) (pQ3 q) μHs3 := by
      have heq : (fun x ↦ divOfGrad (DU₂ x)) = fun x ↦ ∑ j : Fin 3, DU₂ x (j, j) := by
        ext x; exact divOfGrad_def _
      rw [heq]
      exact memLp_finsetSum Finset.univ fun j _ ↦
        (EuclideanSpace.proj (𝕜 := ℂ) (j, j)).comp_memLp' hDU₂
    refine hasDivWithZeroNormal_congr_ae
      (hasDivWithZeroNormal_sub hq hG₁ hG₂ hdiv_g₁ hdiv_g₂ hdiv₁ hdiv₂)
      (Eventually.of_forall fun x ↦ ?_)
    simp only [divOfGrad_def, Pi.sub_apply, PiLp.sub_apply, Finset.sum_sub_distrib]
  have hh_sub := blCorr_hasWeakHess hq hlam (hU₁.sub hU₂) (hDU₁.sub hDU₂) (hD2U₁.sub hD2U₂)
    (hG₁.sub hG₂) (hhess₁.sub hhess₂) hdiv_sub
  have hh_diff := (blCorr_hasWeakHess hq hlam hU₁ hDU₁ hD2U₁ hG₁ hhess₁ hdiv₁).sub
    (blCorr_hasWeakHess hq hlam hU₂ hDU₂ hD2U₂ hG₂ hhess₂ hdiv₂)
  have hh_sub' := hh_sub.congr_ae
    (blCorr_sub_ae hq hlam hU₁ hDU₁ hG₁ hU₂ hDU₂ hG₂) EventuallyEq.rfl EventuallyEq.rfl
  exact (hh_sub'.ae_eq isOpen_halfSpace3 hh_diff).1

end CorrectorLinearity

/-! ### Core Half-Space Stokes Solver and Zero-Trace Lift -/

section HalfSpaceSolver

private lemma halfSpace_stokes_explicit_noTrace {q : ℝ} (hq : 1 < q)
    {C_ws C_bl : ℝ} (hCws_pos : 0 < C_ws) (hCbl_pos : 0 < C_bl)
    (hws_solve : ∀ (lam : ℂ), 0 < lam.re →
      ∀ (F : Euclid3 → Vec3C) (g : Euclid3 → ℂ) (Dg G : Euclid3 → Vec3C),
        MemLp F (pQ3 q) volume → MemLp g (pQ3 q) volume →
        MemLp Dg (pQ3 q) volume → MemLp G (pQ3 q) volume →
        HasWeakGradScalarOn Set.univ g Dg → HasDistributionalDiv Set.univ G g →
        ∃ (U : Euclid3 → Vec3C) (DU : Euclid3 → Mat3C) (D2U : Euclid3 → Hess3C)
            (Dp0 : Euclid3 → Vec3C),
          HasWeakSpatialHessVec Set.univ U DU D2U ∧ IsCurlFreeOn Set.univ Dp0 ∧
          MemLp U (pQ3 q) volume ∧ MemLp DU (pQ3 q) volume ∧
          MemLp D2U (pQ3 q) volume ∧ MemLp Dp0 (pQ3 q) volume ∧
          (fun x ↦ lam • U x - laplacianOfHess (D2U x) + Dp0 x) =ᵐ[volume] F ∧
          (fun x ↦ divOfGrad (DU x)) =ᵐ[volume] g ∧
          ‖lam‖ * lpNorm U (pQ3 q) volume + Real.sqrt ‖lam‖ * lpNorm DU (pQ3 q) volume +
            lpNorm D2U (pQ3 q) volume + lpNorm Dp0 (pQ3 q) volume ≤
            C_ws * (lpNorm F (pQ3 q) volume + lpNorm Dg (pQ3 q) volume +
              ‖lam‖ * lpNorm G (pQ3 q) volume))
    (hbl_bd : ∀ {lam : ℂ} (hlam : 0 < lam.re)
      {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C} {G : Euclid3 → Vec3C}
      (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3)
      (hD2U : MemLp D2U (pQ3 q) μHs3) (hG : MemLp G (pQ3 q) μHs3)
      (_hhessU : HasWeakSpatialHessVec halfSpace3 U DU D2U),
      lpNorm (fun x ↦ lam • blCorr hq hlam hU hDU hG x) (pQ3 q) μHs3 +
      lpNorm (fun x ↦ blSqrt lam • blCorrGrad hq hlam hU hDU x) (pQ3 q) μHs3 +
      lpNorm (blCorrHess hq hlam hU hDU hD2U) (pQ3 q) μHs3 +
      lpNorm (blCorrPresGrad hq hlam hU hDU hD2U hG) (pQ3 q) μHs3 ≤
      C_bl * (lpNorm (fun x ↦ lam • U x) (pQ3 q) μHs3 +
        lpNorm (fun x ↦ lam • G x) (pQ3 q) μHs3 +
        lpNorm (fun x ↦ blSqrt lam • DU x) (pQ3 q) μHs3 +
        lpNorm D2U (pQ3 q) μHs3))
    {lam : ℂ} (hlam : 0 < lam.re)
    {F : Euclid3 → Vec3C} {g : Euclid3 → ℂ} {Dg G : Euclid3 → Vec3C}
    (hF : MemLp F (pQ3 q) μHs3) (hg : MemLp g (pQ3 q) μHs3)
    (hDg : MemLp Dg (pQ3 q) μHs3) (hG : MemLp G (pQ3 q) μHs3)
    (hgrad_g : HasWeakGradScalarOn halfSpace3 g Dg)
    (hdiv_G : HasDivWithZeroNormalTraceOnHalfSpace G g) :
    ∃ (U : Euclid3 → Vec3C) (DU : Euclid3 → Mat3C) (D2U : Euclid3 → Hess3C)
      (Dp0 : Euclid3 → Vec3C)
      (hU_vol : MemLp U (pQ3 q) volume) (hDU_vol : MemLp DU (pQ3 q) volume)
      (hD2U_vol : MemLp D2U (pQ3 q) volume) (_ : MemLp Dp0 (pQ3 q) volume),
      HasWeakSpatialHessVec Set.univ U DU D2U ∧
      IsCurlFreeOn Set.univ Dp0 ∧
      (fun x ↦ lam • U x - laplacianOfHess (D2U x) + Dp0 x) =ᵐ[volume] reflectVecEvenOdd F ∧
      (fun x ↦ divOfGrad (DU x)) =ᵐ[volume] evenExtHs g ∧
      let hU := hU_vol.restrict halfSpace3
      let hDU := hDU_vol.restrict halfSpace3
      let hD2U := hD2U_vol.restrict halfSpace3
      let u := fun x ↦ U x + blCorr hq hlam hU hDU hG x
      let Du := fun x ↦ DU x + blCorrGrad hq hlam hU hDU x
      let D2u := fun x ↦ D2U x + blCorrHess hq hlam hU hDU hD2U x
      let Dp := fun x ↦ Dp0 x + blCorrPresGrad hq hlam hU hDU hD2U hG x
      HasWeakSpatialHessVec halfSpace3 u Du D2u ∧
      IsCurlFreeOn halfSpace3 Dp ∧
      MemLp u (pQ3 q) μHs3 ∧ MemLp Du (pQ3 q) μHs3 ∧
      MemLp D2u (pQ3 q) μHs3 ∧ MemLp Dp (pQ3 q) μHs3 ∧
      (fun x ↦ lam • u x - laplacianOfHess (D2u x) + Dp x) =ᵐ[μHs3] F ∧
      (fun x ↦ divOfGrad (Du x)) =ᵐ[μHs3] g ∧
      ‖lam‖ * lpNorm u (pQ3 q) μHs3 + Real.sqrt ‖lam‖ * lpNorm Du (pQ3 q) μHs3 +
        lpNorm D2u (pQ3 q) μHs3 + lpNorm Dp (pQ3 q) μHs3 ≤
        (2 * (1 + C_bl) * C_ws + C_bl) *
          (lpNorm F (pQ3 q) μHs3 + lpNorm Dg (pQ3 q) μHs3 + ‖lam‖ * lpNorm G (pQ3 q) μHs3) := by
  have hFe := memLp_reflectVecEvenOdd hq hF
  have hge := memLp_evenExtHs hq hg
  have hDge := memLp_reflectVecEvenOdd hq hDg
  have hGe := memLp_reflectVecEvenOdd hq hG
  have hgrad_e := hasWeakGradScalarOn_evenExtHs hq hg hDg hgrad_g
  have hdiv_e := hasDistributionalDiv_reflectVecEvenOdd hq hG hg hdiv_G
  obtain ⟨U, DU, D2U, Dp0, hhess_U, hcurl_0, hU_v, hDU_v, hD2U_v, hDp0_v, hmom_U, hdiv_U, hbd_U⟩ :=
    hws_solve lam hlam (reflectVecEvenOdd F) (evenExtHs g) (reflectVecEvenOdd Dg)
      (reflectVecEvenOdd G) hFe.1 hge.1 hDge.1 hGe.1 hgrad_e hdiv_e
  refine ⟨U, DU, D2U, Dp0, hU_v, hDU_v, hD2U_v, hDp0_v, hhess_U, hcurl_0, hmom_U, hdiv_U, ?_⟩
  set hU := hU_v.restrict halfSpace3
  set hDU := hDU_v.restrict halfSpace3
  set hD2U := hD2U_v.restrict halfSpace3
  set hDp0 := hDp0_v.restrict halfSpace3
  have hhess_hs : HasWeakSpatialHessVec halfSpace3 U DU D2U := hhess_U.mono (subset_univ _)
  have hdiv_hs : (fun x ↦ divOfGrad (DU x)) =ᵐ[μHs3] g := by
    filter_upwards [ae_restrict_of_ae hdiv_U, ae_restrict_mem measurableSet_halfSpace3] with
      x hx hxm
    rw [hx, evenExtHs_of_pos g ((mem_halfSpace3_iff x).mp hxm)]
  have hdivG_DU : HasDivWithZeroNormalTraceOnHalfSpace G (fun x ↦ divOfGrad (DU x)) :=
    hasDivWithZeroNormal_congr_ae hdiv_G hdiv_hs.symm
  have hW_m := blCorr_memLp hq hlam hU hDU hG
  have hDW_m := blCorrGrad_memLp hq hlam hU hDU
  have hD2W_m := blCorrHess_memLp hq hlam hU hDU hD2U
  have hDQ_m := blCorrPresGrad_memLp hq hlam hU hDU hD2U hG
  have hW_hess := blCorr_hasWeakHess hq hlam hU hDU hD2U hG hhess_hs hdivG_DU
  have hW_curl := blCorrPresGrad_curlFree hq hlam hU hDU hD2U hG
  have hW_div := blCorr_div_zero hq hlam hU hDU hhess_hs.1
  have hmom_hs : (fun x ↦ lam • (U x + blCorr hq hlam hU hDU hG x) -
      laplacianOfHess (D2U x + blCorrHess hq hlam hU hDU hD2U x) +
      (Dp0 x + blCorrPresGrad hq hlam hU hDU hD2U hG x)) =ᵐ[μHs3] F := by
    filter_upwards [ae_restrict_of_ae hmom_U, ae_restrict_mem measurableSet_halfSpace3] with
      x hx hxm
    have hbl := blCorr_pde hq hlam hU hDU hD2U hG x
    have hlap : laplacianOfHess (D2U x + blCorrHess hq hlam hU hDU hD2U x) =
        laplacianOfHess (D2U x) + laplacianOfHess (blCorrHess hq hlam hU hDU hD2U x) := by
      ext j; simp only [laplacianOfHess_apply, PiLp.add_apply, Finset.sum_add_distrib]
    rw [hlap, smul_add]
    have hrearr : lam • U x + lam • blCorr hq hlam hU hDU hG x -
        (laplacianOfHess (D2U x) + laplacianOfHess (blCorrHess hq hlam hU hDU hD2U x)) +
        (Dp0 x + blCorrPresGrad hq hlam hU hDU hD2U hG x) =
        (lam • U x - laplacianOfHess (D2U x) + Dp0 x) +
        (lam • blCorr hq hlam hU hDU hG x - laplacianOfHess (blCorrHess hq hlam hU hDU hD2U x) +
          blCorrPresGrad hq hlam hU hDU hD2U hG x) := by abel
    rw [hrearr, hbl, add_zero, hx, reflectVecEvenOdd_of_pos F ((mem_halfSpace3_iff x).mp hxm)]
  have hdiv_tot : (fun x ↦ divOfGrad (DU x + blCorrGrad hq hlam hU hDU x)) =ᵐ[μHs3] g := by
    filter_upwards [hdiv_hs, hW_div] with x hx h0
    have hadd : divOfGrad (DU x + blCorrGrad hq hlam hU hDU x) =
        divOfGrad (DU x) + divOfGrad (blCorrGrad hq hlam hU hDU x) := by
      simp only [divOfGrad_def, PiLp.add_apply, Finset.sum_add_distrib]
    rw [hadd, hx, h0, Pi.zero_apply, add_zero]
  refine ⟨hhess_hs.add hW_hess,
    isCurlFreeOn_add_hs hq hDp0 hDQ_m (isCurlFreeOn_mono_hs (subset_univ _) hcurl_0) hW_curl,
    hU.add hW_m, hDU.add hDW_m, hD2U.add hD2W_m, hDp0.add hDQ_m, hmom_hs, hdiv_tot, ?_⟩
  have hbl_est := hbl_bd hlam hU hDU hD2U hG hhess_hs
  simp only [lpNorm_smul_eq_hs, norm_blSqrt hlam] at hbl_est
  have hU_le : ‖lam‖ * lpNorm U (pQ3 q) μHs3 + Real.sqrt ‖lam‖ * lpNorm DU (pQ3 q) μHs3 +
      lpNorm D2U (pQ3 q) μHs3 + lpNorm Dp0 (pQ3 q) μHs3 ≤
      2 * C_ws * (lpNorm F (pQ3 q) μHs3 + lpNorm Dg (pQ3 q) μHs3 +
        ‖lam‖ * lpNorm G (pQ3 q) μHs3) := by
    have hres : ‖lam‖ * lpNorm U (pQ3 q) μHs3 + Real.sqrt ‖lam‖ * lpNorm DU (pQ3 q) μHs3 +
        lpNorm D2U (pQ3 q) μHs3 + lpNorm Dp0 (pQ3 q) μHs3 ≤
        ‖lam‖ * lpNorm U (pQ3 q) volume + Real.sqrt ‖lam‖ * lpNorm DU (pQ3 q) volume +
        lpNorm D2U (pQ3 q) volume + lpNorm Dp0 (pQ3 q) volume := by
      have h1 := mul_le_mul_of_nonneg_left (lpNorm_restrict_le_hs hU_v) (norm_nonneg lam)
      have h2 := mul_le_mul_of_nonneg_left (lpNorm_restrict_le_hs hDU_v) (Real.sqrt_nonneg ‖lam‖)
      have h3 := lpNorm_restrict_le_hs hD2U_v
      have h4 := lpNorm_restrict_le_hs hDp0_v
      linarith
    have hrhs : lpNorm (reflectVecEvenOdd F) (pQ3 q) volume +
        lpNorm (reflectVecEvenOdd Dg) (pQ3 q) volume +
        ‖lam‖ * lpNorm (reflectVecEvenOdd G) (pQ3 q) volume ≤
        2 * (lpNorm F (pQ3 q) μHs3 + lpNorm Dg (pQ3 q) μHs3 +
          ‖lam‖ * lpNorm G (pQ3 q) μHs3) := by
      have h1 := hFe.2
      have h2 := hDge.2
      have h3 := mul_le_mul_of_nonneg_left hGe.2 (norm_nonneg lam)
      linarith
    have hCws_mul := mul_le_mul_of_nonneg_left hrhs hCws_pos.le
    linarith
  have ht1 := mul_le_mul_of_nonneg_left (lpNorm_add_le_hs hq hU hW_m) (norm_nonneg lam)
  have ht2 := mul_le_mul_of_nonneg_left (lpNorm_add_le_hs hq hDU hDW_m) (Real.sqrt_nonneg ‖lam‖)
  have ht3 := lpNorm_add_le_hs hq hD2U hD2W_m
  have ht4 := lpNorm_add_le_hs hq hDp0 hDQ_m
  have hnn_Dp0 : 0 ≤ lpNorm Dp0 (pQ3 q) μHs3 := ENNReal.toReal_nonneg
  have hnn_F : 0 ≤ lpNorm F (pQ3 q) μHs3 := ENNReal.toReal_nonneg
  have hnn_Dg : 0 ≤ lpNorm Dg (pQ3 q) μHs3 := ENNReal.toReal_nonneg
  have hCbl_mul : C_bl * (‖lam‖ * lpNorm U (pQ3 q) μHs3 + ‖lam‖ * lpNorm G (pQ3 q) μHs3 +
      Real.sqrt ‖lam‖ * lpNorm DU (pQ3 q) μHs3 + lpNorm D2U (pQ3 q) μHs3) ≤
      C_bl * (2 * C_ws * (lpNorm F (pQ3 q) μHs3 + lpNorm Dg (pQ3 q) μHs3 +
        ‖lam‖ * lpNorm G (pQ3 q) μHs3) + ‖lam‖ * lpNorm G (pQ3 q) μHs3) :=
    mul_le_mul_of_nonneg_left (by linarith) hCbl_pos.le
  nlinarith

/-- Explicit half-space Stokes resolvent construction with zero Dirichlet trace and
$\lambda$-uniform $L^q$ bound, exposing the reflected solution $(U, DU, D^2 U, Dp_0)$. -/
private lemma halfSpace_stokes_explicit_withTrace {q : ℝ} (hq : 1 < q)
    {C_ws C_bl : ℝ} (hCws_pos : 0 < C_ws) (hCbl_pos : 0 < C_bl)
    (hws_solve : ∀ (lam : ℂ), 0 < lam.re →
      ∀ (F : Euclid3 → Vec3C) (g : Euclid3 → ℂ) (Dg G : Euclid3 → Vec3C),
        MemLp F (pQ3 q) volume → MemLp g (pQ3 q) volume →
        MemLp Dg (pQ3 q) volume → MemLp G (pQ3 q) volume →
        HasWeakGradScalarOn Set.univ g Dg → HasDistributionalDiv Set.univ G g →
        ∃ (U : Euclid3 → Vec3C) (DU : Euclid3 → Mat3C) (D2U : Euclid3 → Hess3C)
            (Dp0 : Euclid3 → Vec3C),
          HasWeakSpatialHessVec Set.univ U DU D2U ∧ IsCurlFreeOn Set.univ Dp0 ∧
          MemLp U (pQ3 q) volume ∧ MemLp DU (pQ3 q) volume ∧
          MemLp D2U (pQ3 q) volume ∧ MemLp Dp0 (pQ3 q) volume ∧
          (fun x ↦ lam • U x - laplacianOfHess (D2U x) + Dp0 x) =ᵐ[volume] F ∧
          (fun x ↦ divOfGrad (DU x)) =ᵐ[volume] g ∧
          ‖lam‖ * lpNorm U (pQ3 q) volume + Real.sqrt ‖lam‖ * lpNorm DU (pQ3 q) volume +
            lpNorm D2U (pQ3 q) volume + lpNorm Dp0 (pQ3 q) volume ≤
            C_ws * (lpNorm F (pQ3 q) volume + lpNorm Dg (pQ3 q) volume +
              ‖lam‖ * lpNorm G (pQ3 q) volume))
    (hbl_bd : ∀ {lam : ℂ} (hlam : 0 < lam.re)
      {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C} {G : Euclid3 → Vec3C}
      (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3)
      (hD2U : MemLp D2U (pQ3 q) μHs3) (hG : MemLp G (pQ3 q) μHs3)
      (_hhessU : HasWeakSpatialHessVec halfSpace3 U DU D2U),
      lpNorm (fun x ↦ lam • blCorr hq hlam hU hDU hG x) (pQ3 q) μHs3 +
      lpNorm (fun x ↦ blSqrt lam • blCorrGrad hq hlam hU hDU x) (pQ3 q) μHs3 +
      lpNorm (blCorrHess hq hlam hU hDU hD2U) (pQ3 q) μHs3 +
      lpNorm (blCorrPresGrad hq hlam hU hDU hD2U hG) (pQ3 q) μHs3 ≤
      C_bl * (lpNorm (fun x ↦ lam • U x) (pQ3 q) μHs3 +
        lpNorm (fun x ↦ lam • G x) (pQ3 q) μHs3 +
        lpNorm (fun x ↦ blSqrt lam • DU x) (pQ3 q) μHs3 +
        lpNorm D2U (pQ3 q) μHs3))
    {lam : ℂ} (hlam : 0 < lam.re)
    {F : Euclid3 → Vec3C} {g : Euclid3 → ℂ} {Dg G : Euclid3 → Vec3C}
    (hF : MemLp F (pQ3 q) μHs3) (hg : MemLp g (pQ3 q) μHs3)
    (hDg : MemLp Dg (pQ3 q) μHs3) (hG : MemLp G (pQ3 q) μHs3)
    (hgrad_g : HasWeakGradScalarOn halfSpace3 g Dg)
    (hdiv_G : HasDivWithZeroNormalTraceOnHalfSpace G g) :
    ∃ (U : Euclid3 → Vec3C) (DU : Euclid3 → Mat3C) (D2U : Euclid3 → Hess3C)
      (Dp0 : Euclid3 → Vec3C)
      (hU_vol : MemLp U (pQ3 q) volume) (hDU_vol : MemLp DU (pQ3 q) volume)
      (hD2U_vol : MemLp D2U (pQ3 q) volume) (_ : MemLp Dp0 (pQ3 q) volume),
      HasWeakSpatialHessVec Set.univ U DU D2U ∧
      IsCurlFreeOn Set.univ Dp0 ∧
      (fun x ↦ lam • U x - laplacianOfHess (D2U x) + Dp0 x) =ᵐ[volume] reflectVecEvenOdd F ∧
      (fun x ↦ divOfGrad (DU x)) =ᵐ[volume] evenExtHs g ∧
      let hU := hU_vol.restrict halfSpace3
      let hDU := hDU_vol.restrict halfSpace3
      let hD2U := hD2U_vol.restrict halfSpace3
      let u := fun x ↦ U x + blCorr hq hlam hU hDU hG x
      let Du := fun x ↦ DU x + blCorrGrad hq hlam hU hDU x
      let D2u := fun x ↦ D2U x + blCorrHess hq hlam hU hDU hD2U x
      let Dp := fun x ↦ Dp0 x + blCorrPresGrad hq hlam hU hDU hD2U hG x
      HasWeakSpatialHessVec halfSpace3 u Du D2u ∧
      HasZeroDirichletTraceOn halfSpace3 q u Du ∧
      IsCurlFreeOn halfSpace3 Dp ∧
      MemLp u (pQ3 q) μHs3 ∧ MemLp Du (pQ3 q) μHs3 ∧
      MemLp D2u (pQ3 q) μHs3 ∧ MemLp Dp (pQ3 q) μHs3 ∧
      (fun x ↦ lam • u x - laplacianOfHess (D2u x) + Dp x) =ᵐ[μHs3] F ∧
      (fun x ↦ divOfGrad (Du x)) =ᵐ[μHs3] g ∧
      ‖lam‖ * lpNorm u (pQ3 q) μHs3 + Real.sqrt ‖lam‖ * lpNorm Du (pQ3 q) μHs3 +
        lpNorm D2u (pQ3 q) μHs3 + lpNorm Dp (pQ3 q) μHs3 ≤
        (2 * (1 + C_bl) * C_ws + C_bl) *
          (lpNorm F (pQ3 q) μHs3 + lpNorm Dg (pQ3 q) μHs3 + ‖lam‖ * lpNorm G (pQ3 q) μHs3) := by
  have h12 : (1 : ℝ) < 2 := by norm_num
  obtain ⟨_, _, hws_solve2⟩ := exists_wholeSpace_stokes_resolvent h12
  obtain ⟨C_ap, hCap_pos, hws_ap⟩ := exists_wholeSpace_stokes_apriori hq
  obtain ⟨U, DU, D2U, Dp0, hU_v, hDU_v, hD2U_v, hDp0_v, hhess_U, hcurl_0, hmom_U, hdiv_U,
      hhess_u, hcurl_u, hu_m, hDu_m, hD2u_m, hDp_m, hmom_u, hdiv_u, hbd_u⟩ :=
    halfSpace_stokes_explicit_noTrace hq hCws_pos hCbl_pos hws_solve hbl_bd hlam
      hF hg hDg hG hgrad_g hdiv_G
  set hU := hU_v.restrict halfSpace3
  set hDU := hDU_v.restrict halfSpace3
  set hD2U := hD2U_v.restrict halfSpace3
  set u := fun x ↦ U x + blCorr hq hlam hU hDU hG x
  set Du := fun x ↦ DU x + blCorrGrad hq hlam hU hDU x
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr (by intro h; simp [h] at hlam)
  have hsqrt_pos : 0 < Real.sqrt ‖lam‖ := Real.sqrt_pos.mpr hlam_pos
  have hdivG_DU : HasDivWithZeroNormalTraceOnHalfSpace G (fun x ↦ divOfGrad (DU x)) :=
    hasDivWithZeroNormal_congr_ae hdiv_G <| by
      filter_upwards [ae_restrict_of_ae hdiv_U, ae_restrict_mem measurableSet_halfSpace3] with
        x hx hxm
      rw [hx, evenExtHs_of_pos g ((mem_halfSpace3_iff x).mp hxm)]
  have htrace : HasZeroDirichletTraceOn halfSpace3 q u Du := by
    obtain ⟨Fseq, hFseq_m, hFseq_lim⟩ := exists_seq_vec_memLp_q_two_tendsto_halfSpace3 hq hF
    obtain ⟨gseq, Dgseq, Gseq, hgseq_m, hDgseq_m, hGseq_m, hgrad_seq, hdiv_seq,
        _hg_lim, hDg_lim, hG_lim⟩ :=
      exists_seq_divZeroNormal_tendsto_halfSpace3 hq hg hDg hG hgrad_g hdiv_G
    have hstep (n : ℕ) :
        ∃ (un : Euclid3 → Vec3C) (Dun : Euclid3 → Mat3C),
          MemLp un (pQ3 q) μHs3 ∧ MemLp Dun (pQ3 q) μHs3 ∧
          (∀ j : Fin 3, ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Set.univ φ →
            ∫ x in halfSpace3, un x j * (partialDerivReal 2 φ x : ℂ) =
              -∫ x in halfSpace3, Dun x (j, 2) * (φ x : ℂ)) ∧
          lpNorm (fun x ↦ u x - un x) (pQ3 q) μHs3 ≤
            (1 / ‖lam‖) * ((1 + C_bl) * (2 * C_ap) *
              (lpNorm (fun x ↦ F x - Fseq n x) (pQ3 q) μHs3 +
                lpNorm (fun x ↦ Dg x - Dgseq n x) (pQ3 q) μHs3 +
                ‖lam‖ * lpNorm (fun x ↦ G x - Gseq n x) (pQ3 q) μHs3) +
              C_bl * (‖lam‖ * lpNorm (fun x ↦ G x - Gseq n x) (pQ3 q) μHs3)) ∧
          lpNorm (fun x ↦ Du x - Dun x) (pQ3 q) μHs3 ≤
            (1 / Real.sqrt ‖lam‖) * ((1 + C_bl) * (2 * C_ap) *
              (lpNorm (fun x ↦ F x - Fseq n x) (pQ3 q) μHs3 +
                lpNorm (fun x ↦ Dg x - Dgseq n x) (pQ3 q) μHs3 +
                ‖lam‖ * lpNorm (fun x ↦ G x - Gseq n x) (pQ3 q) μHs3) +
              C_bl * (‖lam‖ * lpNorm (fun x ↦ G x - Gseq n x) (pQ3 q) μHs3)) := by
      have hFnq := (hFseq_m n).1
      have hFn2 := (hFseq_m n).2
      have hgnq := (hgseq_m n).1
      have hgn2 := (hgseq_m n).2
      have hDgnq := (hDgseq_m n).1
      have hDgn2 := (hDgseq_m n).2
      have hGnq := (hGseq_m n).1
      have hGn2 := (hGseq_m n).2
      obtain ⟨Un, DUn, D2Un, Dp0n, hUn_v, hDUn_v, hD2Un_v, hDp0n_v, hhess_Un, hcurl_0n,
          hmom_Un, hdiv_Un, _, _, hun_m, hDun_m, _, _, _, _, _⟩ :=
        halfSpace_stokes_explicit_noTrace hq hCws_pos hCbl_pos hws_solve hbl_bd hlam
          hFnq hgnq hDgnq hGnq (hgrad_seq n) (hdiv_seq n)
      obtain ⟨U2, DU2, D2U2, Dp02, hhess_U2, hcurl_02, hU2_v, hDU2_v, hD2U2_v, hDp02_v,
          hmom_U2, hdiv_U2, _⟩ :=
        hws_solve2 lam hlam (reflectVecEvenOdd (Fseq n)) (evenExtHs (gseq n))
          (reflectVecEvenOdd (Dgseq n)) (reflectVecEvenOdd (Gseq n))
          (memLp_reflectVecEvenOdd h12 hFn2).1 (memLp_evenExtHs h12 hgn2).1
          (memLp_reflectVecEvenOdd h12 hDgn2).1 (memLp_reflectVecEvenOdd h12 hGn2).1
          (hasWeakGradScalarOn_evenExtHs h12 hgn2 hDgn2 (hgrad_seq n))
          (hasDistributionalDiv_reflectVecEvenOdd h12 hGn2 hgn2 (hdiv_seq n))
      obtain ⟨hU_eq, hDU_eq, hD2U_eq, _⟩ := wholeSpace_stokes_compat hq h12 hlam
        (memLp_reflectVecEvenOdd hq hFnq).1 (memLp_reflectVecEvenOdd h12 hFn2).1
        (memLp_evenExtHs hq hgnq).1 (memLp_reflectVecEvenOdd hq hDgnq).1
        (memLp_reflectVecEvenOdd h12 hDgn2).1 (memLp_reflectVecEvenOdd hq hGnq).1
        (memLp_reflectVecEvenOdd h12 hGn2).1
        (hasWeakGradScalarOn_evenExtHs hq hgnq hDgnq (hgrad_seq n))
        (hasDistributionalDiv_reflectVecEvenOdd hq hGnq hgnq (hdiv_seq n))
        hhess_Un hhess_U2 hcurl_0n hcurl_02 hUn_v hU2_v hDUn_v hDU2_v hD2Un_v hD2U2_v
        hDp0n_v hDp02_v hmom_Un hmom_U2 hdiv_Un hdiv_U2
      set hUn := hUn_v.restrict halfSpace3
      set hDUn := hDUn_v.restrict halfSpace3
      set hD2Un := hD2Un_v.restrict halfSpace3
      have hUn_2 : MemLp Un (pQ3 2) μHs3 := (hU2_v.restrict halfSpace3).ae_eq
        (ae_restrict_of_ae hU_eq.symm)
      have hDUn_2 : MemLp DUn (pQ3 2) μHs3 := (hDU2_v.restrict halfSpace3).ae_eq
        (ae_restrict_of_ae hDU_eq.symm)
      have hD2Un_2 : MemLp D2Un (pQ3 2) μHs3 := (hD2U2_v.restrict halfSpace3).ae_eq
        (ae_restrict_of_ae hD2U_eq.symm)
      have hdivGn_DUn : HasDivWithZeroNormalTraceOnHalfSpace (Gseq n)
          (fun x ↦ divOfGrad (DUn x)) :=
        hasDivWithZeroNormal_congr_ae (hdiv_seq n) <| by
          filter_upwards [ae_restrict_of_ae hdiv_Un, ae_restrict_mem measurableSet_halfSpace3] with
            x hx hxm
          rw [hx, evenExtHs_of_pos (gseq n) ((mem_halfSpace3_iff x).mp hxm)]
      have htr2 := blCorr_add_hasZeroDirichletTraceOn_L2 hlam hUn_2 hDUn_2 hD2Un_2 hGn2
        (hhess_Un.mono (subset_univ _)) hdivGn_DUn
      obtain ⟨hcompat_u, hcompat_Du, _, _⟩ :=
        blCorr_compat hq h12 hlam hUn hDUn hD2Un hGnq hUn_2 hDUn_2 hD2Un_2 hGn2
      have hF_d : MemLp (fun x ↦ F x - Fseq n x) (pQ3 q) μHs3 := hF.sub hFnq
      have hg_d : MemLp (fun x ↦ g x - gseq n x) (pQ3 q) μHs3 := hg.sub hgnq
      have hDg_d : MemLp (fun x ↦ Dg x - Dgseq n x) (pQ3 q) μHs3 := hDg.sub hDgnq
      have hG_d : MemLp (fun x ↦ G x - Gseq n x) (pQ3 q) μHs3 := hG.sub hGnq
      have hU_dv : MemLp (fun x ↦ U x - Un x) (pQ3 q) volume := hU_v.sub hUn_v
      have hDU_dv : MemLp (fun x ↦ DU x - DUn x) (pQ3 q) volume := hDU_v.sub hDUn_v
      have hD2U_dv : MemLp (fun x ↦ D2U x - D2Un x) (pQ3 q) volume := hD2U_v.sub hD2Un_v
      have hDp0_dv : MemLp (fun x ↦ Dp0 x - Dp0n x) (pQ3 q) volume := hDp0_v.sub hDp0n_v
      have hU_d : MemLp (fun x ↦ U x - Un x) (pQ3 q) μHs3 := hU.sub hUn
      have hDU_d : MemLp (fun x ↦ DU x - DUn x) (pQ3 q) μHs3 := hDU.sub hDUn
      have hD2U_d : MemLp (fun x ↦ D2U x - D2Un x) (pQ3 q) μHs3 := hD2U.sub hD2Un
      have hws_diff : ‖lam‖ * lpNorm (fun x ↦ U x - Un x) (pQ3 q) volume +
          Real.sqrt ‖lam‖ * lpNorm (fun x ↦ DU x - DUn x) (pQ3 q) volume +
          lpNorm (fun x ↦ D2U x - D2Un x) (pQ3 q) volume +
          lpNorm (fun x ↦ Dp0 x - Dp0n x) (pQ3 q) volume ≤
          2 * C_ap * (lpNorm (fun x ↦ F x - Fseq n x) (pQ3 q) μHs3 +
            lpNorm (fun x ↦ Dg x - Dgseq n x) (pQ3 q) μHs3 +
            ‖lam‖ * lpNorm (fun x ↦ G x - Gseq n x) (pQ3 q) μHs3) := by
        have hap := hws_ap lam hlam
          (reflectVecEvenOdd (fun x ↦ F x - Fseq n x)) (fun x ↦ U x - Un x)
          (fun x ↦ DU x - DUn x) (fun x ↦ D2U x - D2Un x) (fun x ↦ Dp0 x - Dp0n x)
          (evenExtHs (fun x ↦ g x - gseq n x))
          (reflectVecEvenOdd (fun x ↦ Dg x - Dgseq n x))
          (reflectVecEvenOdd (fun x ↦ G x - Gseq n x))
          (hhess_U.sub hhess_Un)
          (isCurlFreeOn_sub_memLp MeasurableSet.univ hq
            (by rwa [Measure.restrict_univ]) (by rwa [Measure.restrict_univ]) hcurl_0 hcurl_0n)
          (memLp_reflectVecEvenOdd hq hF_d).1 hU_dv hDU_dv hD2U_dv hDp0_dv
          (memLp_evenExtHs hq hg_d).1 (memLp_reflectVecEvenOdd hq hDg_d).1
          (memLp_reflectVecEvenOdd hq hG_d).1
          (hasWeakGradScalarOn_evenExtHs hq hg_d hDg_d
            (hasWeakGradScalarOn_sub_hs hgrad_g (hgrad_seq n)))
          (hasDistributionalDiv_reflectVecEvenOdd hq hG_d hg_d
            (hasDivWithZeroNormal_sub hq hG hGnq hg hgnq hdiv_G (hdiv_seq n)))
          (by filter_upwards [hmom_U, hmom_Un] with x hx1 hx2
              rw [reflectVecEvenOdd_sub]; dsimp only
              have hlap : laplacianOfHess (D2U x - D2Un x) =
                  laplacianOfHess (D2U x) - laplacianOfHess (D2Un x) := by
                ext j; simp only [laplacianOfHess_apply, PiLp.sub_apply, Finset.sum_sub_distrib]
              rw [hlap, smul_sub, ← hx1, ← hx2]; abel)
          (by filter_upwards [hdiv_U, hdiv_Un] with x hx1 hx2
              rw [evenExtHs_sub]; dsimp only
              have hd : divOfGrad (DU x - DUn x) = divOfGrad (DU x) - divOfGrad (DUn x) := by
                simp only [divOfGrad_def, PiLp.sub_apply, Finset.sum_sub_distrib]
              rw [hd, hx1, hx2])
        have hFe_le := (memLp_reflectVecEvenOdd hq hF_d).2
        have hDge_le := (memLp_reflectVecEvenOdd hq hDg_d).2
        have hGe_le := mul_le_mul_of_nonneg_left
          (memLp_reflectVecEvenOdd hq hG_d).2 (norm_nonneg lam)
        have hsum_le : lpNorm (reflectVecEvenOdd (fun x ↦ F x - Fseq n x)) (pQ3 q) volume +
            lpNorm (reflectVecEvenOdd (fun x ↦ Dg x - Dgseq n x)) (pQ3 q) volume +
            ‖lam‖ * lpNorm (reflectVecEvenOdd (fun x ↦ G x - Gseq n x)) (pQ3 q) volume ≤
            2 * (lpNorm (fun x ↦ F x - Fseq n x) (pQ3 q) μHs3 +
              lpNorm (fun x ↦ Dg x - Dgseq n x) (pQ3 q) μHs3 +
              ‖lam‖ * lpNorm (fun x ↦ G x - Gseq n x) (pQ3 q) μHs3) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hsum_le hCap_pos.le
        linarith
      have hbl_diff := hbl_bd hlam hU_d hDU_d hD2U_d hG_d
        ((hhess_U.sub hhess_Un).mono (subset_univ _))
      simp only [lpNorm_smul_eq_hs, norm_blSqrt hlam] at hbl_diff
      have hres1 := mul_le_mul_of_nonneg_left (lpNorm_restrict_le_hs hU_dv) hlam_pos.le
      have hres2 := mul_le_mul_of_nonneg_left (lpNorm_restrict_le_hs hDU_dv) hsqrt_pos.le
      have hres3 := lpNorm_restrict_le_hs hD2U_dv
      have hnn_W : 0 ≤ ‖lam‖ * lpNorm (blCorr hq hlam hU_d hDU_d hG_d) (pQ3 q) μHs3 :=
        mul_nonneg hlam_pos.le ENNReal.toReal_nonneg
      have hnn_DW : 0 ≤ Real.sqrt ‖lam‖ * lpNorm (blCorrGrad hq hlam hU_d hDU_d) (pQ3 q) μHs3 :=
        mul_nonneg hsqrt_pos.le ENNReal.toReal_nonneg
      have hnn_D2W : 0 ≤ lpNorm (blCorrHess hq hlam hU_d hDU_d hD2U_d) (pQ3 q) μHs3 :=
        ENNReal.toReal_nonneg
      have hnn_DQ : 0 ≤ lpNorm (blCorrPresGrad hq hlam hU_d hDU_d hD2U_d hG_d) (pQ3 q) μHs3 :=
        ENNReal.toReal_nonneg
      have hnn_Dp0 : 0 ≤ lpNorm (fun x ↦ Dp0 x - Dp0n x) (pQ3 q) volume := ENNReal.toReal_nonneg
      have hnn_Uv : 0 ≤ ‖lam‖ * lpNorm (fun x ↦ U x - Un x) (pQ3 q) volume :=
        mul_nonneg hlam_pos.le ENNReal.toReal_nonneg
      have hnn_DUv : 0 ≤ Real.sqrt ‖lam‖ * lpNorm (fun x ↦ DU x - DUn x) (pQ3 q) volume :=
        mul_nonneg hsqrt_pos.le ENNReal.toReal_nonneg
      have hnn_D2Uv : 0 ≤ lpNorm (fun x ↦ D2U x - D2Un x) (pQ3 q) volume := ENNReal.toReal_nonneg
      let rhs := lpNorm (fun x ↦ F x - Fseq n x) (pQ3 q) μHs3 +
        lpNorm (fun x ↦ Dg x - Dgseq n x) (pQ3 q) μHs3 +
        ‖lam‖ * lpNorm (fun x ↦ G x - Gseq n x) (pQ3 q) μHs3
      have hCbl_m : C_bl * (‖lam‖ * lpNorm (fun x ↦ U x - Un x) (pQ3 q) μHs3 +
          ‖lam‖ * lpNorm (fun x ↦ G x - Gseq n x) (pQ3 q) μHs3 +
          Real.sqrt ‖lam‖ * lpNorm (fun x ↦ DU x - DUn x) (pQ3 q) μHs3 +
          lpNorm (fun x ↦ D2U x - D2Un x) (pQ3 q) μHs3) ≤
          C_bl * (2 * C_ap * rhs + ‖lam‖ * lpNorm (fun x ↦ G x - Gseq n x) (pQ3 q) μHs3) :=
        mul_le_mul_of_nonneg_left (by linarith) hCbl_pos.le
      have hCbl_eq : (1 + C_bl) * (2 * C_ap) * rhs +
          C_bl * (‖lam‖ * lpNorm (fun x ↦ G x - Gseq n x) (pQ3 q) μHs3) =
          2 * C_ap * rhs +
          C_bl * (2 * C_ap * rhs + ‖lam‖ * lpNorm (fun x ↦ G x - Gseq n x) (pQ3 q) μHs3) := by
        ring
      refine ⟨fun x ↦ Un x + blCorr hq hlam hUn hDUn hGnq x,
        fun x ↦ DUn x + blCorrGrad hq hlam hUn hDUn x, hun_m, hDun_m, fun j φ hφ ↦ ?_, ?_, ?_⟩
      · have hibp2 := zeroExtension_ibp_of_hasZeroDirichletTraceOn_halfSpace3 h12
          (hUn_2.add (blCorr_memLp h12 hlam hUn_2 hDUn_2 hGn2))
          (hDUn_2.add (blCorrGrad_memLp h12 hlam hUn_2 hDUn_2)) htr2 j 2 hφ
        have hL_eq :
            ∫ x in halfSpace3, (Un x + blCorr hq hlam hUn hDUn hGnq x) j *
              (partialDerivReal 2 φ x : ℂ) =
            ∫ x in halfSpace3, ((Un + blCorr h12 hlam hUn_2 hDUn_2 hGn2) x) j *
              (partialDerivReal 2 φ x : ℂ) :=
          integral_congr_ae (hcompat_u.mono fun x hx ↦ by
            dsimp only [Pi.add_apply]; rw [hx])
        have hR_eq :
            ∫ x in halfSpace3, (DUn x + blCorrGrad hq hlam hUn hDUn x) (j, 2) * (φ x : ℂ) =
            ∫ x in halfSpace3, ((DUn + blCorrGrad h12 hlam hUn_2 hDUn_2) x) (j, 2) * (φ x : ℂ) :=
          integral_congr_ae (hcompat_Du.mono fun x hx ↦ by
            dsimp only [Pi.add_apply]; rw [hx])
        rw [hL_eq, hR_eq]; exact hibp2
      · have hsplit_u : (fun x ↦ u x - (Un x + blCorr hq hlam hUn hDUn hGnq x)) =ᵐ[μHs3]
            fun x ↦ (U x - Un x) + blCorr hq hlam hU_d hDU_d hG_d x := by
          filter_upwards [blCorr_sub_ae hq hlam hU hDU hG hUn hDUn hGnq] with x hx
          rw [hx]; dsimp only [u]; abel
        rw [lpNorm_congr_ae_hs hsplit_u]
        have hmul_u := mul_le_mul_of_nonneg_left
          (lpNorm_add_le_hs hq hU_d (blCorr_memLp hq hlam hU_d hDU_d hG_d)) hlam_pos.le
        rw [mul_add] at hmul_u
        rw [one_div, inv_mul_eq_div, le_div_iff₀' hlam_pos]
        change ‖lam‖ * _ ≤ (1 + C_bl) * (2 * C_ap) * rhs +
          C_bl * (‖lam‖ * lpNorm (fun x ↦ G x - Gseq n x) (pQ3 q) μHs3)
        rw [hCbl_eq]; linarith
      · have hsplit_Du : (fun x ↦ Du x - (DUn x + blCorrGrad hq hlam hUn hDUn x)) =ᵐ[μHs3]
            fun x ↦ (DU x - DUn x) + blCorrGrad hq hlam hU_d hDU_d x := by
          filter_upwards [blCorrGrad_sub_ae hq hlam hU hDU hD2U hG hUn hDUn hD2Un hGnq
            (hhess_U.mono (subset_univ _)) (hhess_Un.mono (subset_univ _))
            hdivG_DU hdivGn_DUn] with x hx
          rw [hx]; dsimp only [Du]; abel
        rw [lpNorm_congr_ae_hs hsplit_Du]
        have hmul_Du := mul_le_mul_of_nonneg_left
          (lpNorm_add_le_hs hq hDU_d (blCorrGrad_memLp hq hlam hU_d hDU_d)) hsqrt_pos.le
        rw [mul_add] at hmul_Du
        rw [one_div, inv_mul_eq_div, le_div_iff₀' hsqrt_pos]
        change Real.sqrt ‖lam‖ * _ ≤ (1 + C_bl) * (2 * C_ap) * rhs +
          C_bl * (‖lam‖ * lpNorm (fun x ↦ G x - Gseq n x) (pQ3 q) μHs3)
        rw [hCbl_eq]; linarith
    choose useq Duseq huseq_m hDuseq_m hibp_seq hbd_useq hbd_Duseq using hstep
    have hnorm_symm {E : Type} [NormedAddCommGroup E] (f g : Euclid3 → E) :
        lpNorm (fun x ↦ f x - g x) (pQ3 q) μHs3 = lpNorm (fun x ↦ g x - f x) (pQ3 q) μHs3 := by
      simp only [lpNorm]
      have heq : (fun x ↦ f x - g x) = -(fun x ↦ g x - f x) := by ext x; simp
      rw [heq, eLpNorm_neg]
    have hlim_rhs : Tendsto (fun n ↦ (1 + C_bl) * (2 * C_ap) *
        (lpNorm (fun x ↦ F x - Fseq n x) (pQ3 q) μHs3 +
          lpNorm (fun x ↦ Dg x - Dgseq n x) (pQ3 q) μHs3 +
          ‖lam‖ * lpNorm (fun x ↦ G x - Gseq n x) (pQ3 q) μHs3) +
        C_bl * (‖lam‖ * lpNorm (fun x ↦ G x - Gseq n x) (pQ3 q) μHs3)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ lpNorm (fun x ↦ F x - Fseq n x) (pQ3 q) μHs3) atTop (𝓝 0) :=
        hFseq_lim.congr fun n ↦ (hnorm_symm _ _).symm
      have h2 : Tendsto (fun n ↦ lpNorm (fun x ↦ Dg x - Dgseq n x) (pQ3 q) μHs3) atTop (𝓝 0) :=
        hDg_lim.congr fun n ↦ (hnorm_symm _ _).symm
      have h3 : Tendsto (fun n ↦ lpNorm (fun x ↦ G x - Gseq n x) (pQ3 q) μHs3) atTop (𝓝 0) :=
        hG_lim.congr fun n ↦ (hnorm_symm _ _).symm
      simpa using (((h1.add h2).add (h3.const_mul ‖lam‖)).const_mul
        ((1 + C_bl) * (2 * C_ap))).add ((h3.const_mul ‖lam‖).const_mul C_bl)
    have hlim_u : Tendsto (fun n ↦ lpNorm (fun x ↦ u x - useq n x) (pQ3 q) μHs3) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) hbd_useq
        (by simpa using hlim_rhs.const_mul (1 / ‖lam‖))
    have hlim_Du : Tendsto (fun n ↦ lpNorm (fun x ↦ Du x - Duseq n x) (pQ3 q) μHs3) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) hbd_Duseq
        (by simpa using hlim_rhs.const_mul (1 / Real.sqrt ‖lam‖))
    refine hasZeroDirichletTraceOn_halfSpace3_of_zeroExtension hq hu_m hDu_m hhess_u.1
      fun j φ hφ ↦ ?_
    set r := q / (q - 1)
    have hr : 1 < r := by
      rw [one_lt_div (by linarith : 0 < q - 1)]; linarith
    have hqr : q.HolderConjugate r := by
      rw [Real.holderConjugate_iff]
      refine ⟨hq, ?_⟩
      have hq0 : q ≠ 0 := by linarith
      have hqm : q - 1 ≠ 0 := by linarith
      dsimp only [r]; field_simp [hq0, hqm]; ring
    have hφ_m : MemLp (fun x ↦ (φ x : ℂ)) (pQ3 r) μHs3 :=
      ((Complex.continuous_ofReal.comp hφ.2.1.continuous).memLp_of_hasCompactSupport
        (hφ.1.comp_left Complex.ofReal_zero)).restrict halfSpace3
    have hdφ_m : MemLp (fun x ↦ (partialDerivReal 2 φ x : ℂ)) (pQ3 r) μHs3 :=
      ((Complex.continuous_ofReal.comp
        (hφ.partialDerivReal 2).2.1.continuous).memLp_of_hasCompactSupport
        ((hφ.partialDerivReal 2).1.comp_left Complex.ofReal_zero)).restrict halfSpace3
    have hL_tend : Tendsto (fun n ↦ ∫ x in halfSpace3, useq n x j * (partialDerivReal 2 φ x : ℂ))
        atTop (𝓝 (∫ x in halfSpace3, u x j * (partialDerivReal 2 φ x : ℂ))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using hlim_u.mul_const (lpNorm (fun x ↦ (partialDerivReal 2 φ x : ℂ))
          (pQ3 r) μHs3))
      have hi1 := integrableOn_mul_cc_hs_ht hq (memLp_coord_hs (huseq_m n) j)
        (hφ.partialDerivReal 2)
      have hi2 := integrableOn_mul_cc_hs_ht hq (memLp_coord_hs hu_m j) (hφ.partialDerivReal 2)
      rw [← integral_sub hi1 hi2]
      have heq : (fun x ↦ useq n x j * (partialDerivReal 2 φ x : ℂ) -
            u x j * (partialDerivReal 2 φ x : ℂ)) =
          fun x ↦ -((u x - useq n x) j * (partialDerivReal 2 φ x : ℂ)) := by
        ext x; simp; ring
      rw [heq, integral_neg, norm_neg]
      have hdu_m : MemLp (fun x ↦ u x - useq n x) (pQ3 q) μHs3 := hu_m.sub (huseq_m n)
      have hhm := (norm_integral_mul_le_hs hq hr hqr (memLp_coord_hs hdu_m j) hdφ_m).2
      have hproj : lpNorm (fun x ↦ (u x - useq n x) j) (pQ3 q) μHs3 ≤
          lpNorm (fun x ↦ u x - useq n x) (pQ3 q) μHs3 := by
        simp only [lpNorm]
        refine ENNReal.toReal_mono hdu_m.eLpNorm_ne_top ?_
        exact eLpNorm_mono_ae (memLp_coord_hs hdu_m j).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ PiLp.norm_apply_le _ j)
      exact hhm.trans (mul_le_mul_of_nonneg_right hproj ENNReal.toReal_nonneg)
    have hR_tend : Tendsto (fun n ↦ -∫ x in halfSpace3, Duseq n x (j, 2) * (φ x : ℂ))
        atTop (𝓝 (-∫ x in halfSpace3, Du x (j, 2) * (φ x : ℂ))) := by
      refine Tendsto.neg ?_
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using hlim_Du.mul_const (lpNorm (fun x ↦ (φ x : ℂ)) (pQ3 r) μHs3))
      have hi1 := integrableOn_mul_cc_hs_ht hq (memLp_coord_hs (hDuseq_m n) (j, 2)) hφ
      have hi2 := integrableOn_mul_cc_hs_ht hq (memLp_coord_hs hDu_m (j, 2)) hφ
      rw [← integral_sub hi1 hi2]
      have heq : (fun x ↦ Duseq n x (j, 2) * (φ x : ℂ) - Du x (j, 2) * (φ x : ℂ)) =
          fun x ↦ -((Du x - Duseq n x) (j, 2) * (φ x : ℂ)) := by
        ext x; simp; ring
      rw [heq, integral_neg, norm_neg]
      have hdDu_m : MemLp (fun x ↦ Du x - Duseq n x) (pQ3 q) μHs3 := hDu_m.sub (hDuseq_m n)
      have hhm := (norm_integral_mul_le_hs hq hr hqr (memLp_coord_hs hdDu_m (j, 2)) hφ_m).2
      have hproj : lpNorm (fun x ↦ (Du x - Duseq n x) (j, 2)) (pQ3 q) μHs3 ≤
          lpNorm (fun x ↦ Du x - Duseq n x) (pQ3 q) μHs3 := by
        simp only [lpNorm]
        refine ENNReal.toReal_mono hdDu_m.eLpNorm_ne_top ?_
        exact eLpNorm_mono_ae (memLp_coord_hs hdDu_m (j, 2)).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ PiLp.norm_apply_le _ (j, 2))
      exact hhm.trans (mul_le_mul_of_nonneg_right hproj ENNReal.toReal_nonneg)
    exact tendsto_nhds_unique hL_tend (hR_tend.congr fun n ↦ (hibp_seq n j φ hφ).symm)
  exact ⟨U, DU, D2U, Dp0, hU_v, hDU_v, hD2U_v, hDp0_v, hhess_U, hcurl_0, hmom_U, hdiv_U,
    hhess_u, htrace, hcurl_u, hu_m, hDu_m, hD2u_m, hDp_m, hmom_u, hdiv_u, hbd_u⟩

/-- Half-space 3D Stokes resolvent existence with zero Dirichlet trace and $\lambda$-uniform $L^q$
estimate for all $1 < q < \infty$ and $\mathrm{Re}\,\lambda > 0$. -/
theorem exists_halfSpace_stokes_resolvent {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℂ), 0 < lam.re →
      ∀ (F : Euclid3 → Vec3C) (g : Euclid3 → ℂ) (Dg G : Euclid3 → Vec3C),
        MemLp F (ENNReal.ofReal q) (volume.restrict halfSpace3) →
        MemLp g (ENNReal.ofReal q) (volume.restrict halfSpace3) →
        MemLp Dg (ENNReal.ofReal q) (volume.restrict halfSpace3) →
        MemLp G (ENNReal.ofReal q) (volume.restrict halfSpace3) →
        HasWeakGradScalarOn halfSpace3 g Dg →
        HasDivWithZeroNormalTraceOnHalfSpace G g →
        ∃ (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C)
            (Dp : Euclid3 → Vec3C),
          HasWeakSpatialHessVec halfSpace3 u Du D2u ∧
          HasZeroDirichletTraceOn halfSpace3 q u Du ∧
          IsCurlFreeOn halfSpace3 Dp ∧
          MemLp u (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
          MemLp Du (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
          MemLp D2u (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
          MemLp Dp (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
          (fun x ↦ lam • u x - laplacianOfHess (D2u x) + Dp x) =ᵐ[volume.restrict halfSpace3] F ∧
          (fun x ↦ divOfGrad (Du x)) =ᵐ[volume.restrict halfSpace3] g ∧
          ‖lam‖ * lpNorm u (ENNReal.ofReal q) (volume.restrict halfSpace3) +
            Real.sqrt ‖lam‖ * lpNorm Du (ENNReal.ofReal q) (volume.restrict halfSpace3) +
            lpNorm D2u (ENNReal.ofReal q) (volume.restrict halfSpace3) +
            lpNorm Dp (ENNReal.ofReal q) (volume.restrict halfSpace3) ≤
            C * (lpNorm F (ENNReal.ofReal q) (volume.restrict halfSpace3) +
              lpNorm Dg (ENNReal.ofReal q) (volume.restrict halfSpace3) +
              ‖lam‖ * lpNorm G (ENNReal.ofReal q) (volume.restrict halfSpace3)) := by
  obtain ⟨C_ws, hCws_pos, hws_solve⟩ := exists_wholeSpace_stokes_resolvent hq
  obtain ⟨C_bl, hCbl_pos, hbl_bd⟩ := exists_blCorr_lpNorm_le hq
  refine ⟨2 * (1 + C_bl) * C_ws + C_bl, by positivity,
    fun lam hlam F g Dg G hF hg hDg hG hgrad_g hdiv_G ↦ ?_⟩
  obtain ⟨U, DU, D2U, Dp0, hU_v, hDU_v, hD2U_v, _, _, _, _, _,
      hhess_u, htrace, hcurl_u, hu_m, hDu_m, hD2u_m, hDp_m, hmom_u, hdiv_u, hbd_u⟩ :=
    halfSpace_stokes_explicit_withTrace hq hCws_pos hCbl_pos hws_solve hbl_bd hlam
      hF hg hDg hG hgrad_g hdiv_G
  exact ⟨_, _, _, _, hhess_u, htrace, hcurl_u, hu_m, hDu_m, hD2u_m, hDp_m, hmom_u, hdiv_u, hbd_u⟩

end HalfSpaceSolver

/-! ### Uniqueness, A Priori Estimate, and $L^q$–$L^r$ Compatibility -/

section UniquenessAndCompat

private lemma integral_zeroTrace_mul_w1r_deriv {q r : ℝ} (hq : 1 < q) (hr : 1 < r)
    (hqr : q.HolderConjugate r)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    (hu : MemLp u (pQ3 q) μHs3) (hDu : MemLp Du (pQ3 q) μHs3)
    (htrace : HasZeroDirichletTraceOn halfSpace3 q u Du)
    {f : Euclid3 → ℂ} {Df : Euclid3 → Vec3C}
    (hf : MemLp f (pQ3 r) μHs3) (hDf : MemLp Df (pQ3 r) μHs3)
    (hgrad : HasWeakGradScalarOn halfSpace3 f Df) (j k : Fin 3) :
    ∫ x in halfSpace3, u x j * Df x k = -∫ x in halfSpace3, Du x (j, k) * f x := by
  obtain ⟨fseq, hfseq_cc, hfseq_lim, hDfseq_lim⟩ :=
    exists_seq_cc_univ_tendsto_w1q_halfSpace3 hr hf hDf hgrad
  have hfseq_cd (n : ℕ) : ContDiff ℝ ∞ (fseq n) := by
    obtain ⟨hre_cc, him_cc⟩ := isSmoothCompactComplexTestOn_iff.mp (hfseq_cc n)
    rw [show fseq n = fun x ↦ ((fseq n x).re : ℂ) + Complex.I * ((fseq n x).im : ℂ) by
      ext x; simpa [mul_comm] using (Complex.re_add_im (fseq n x)).symm]
    exact (Complex.ofRealCLM.contDiff.comp hre_cc.2.1).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp him_cc.2.1))
  have hibp_n (n : ℕ) :
      ∫ x in halfSpace3, u x j * classicalGradScalar3C (fseq n) x k =
        -∫ x in halfSpace3, Du x (j, k) * fseq n x := by
    obtain ⟨hre_cc, him_cc⟩ := isSmoothCompactComplexTestOn_iff.mp (hfseq_cc n)
    have hre := zeroExtension_ibp_of_hasZeroDirichletTraceOn_halfSpace3 hq hu hDu htrace j k hre_cc
    have him := zeroExtension_ibp_of_hasZeroDirichletTraceOn_halfSpace3 hq hu hDu htrace j k him_cc
    have hi_L1 := integrableOn_mul_cc_hs_ht hq (memLp_coord_hs hu j) (hre_cc.partialDerivReal k)
    have hi_L2 := integrableOn_mul_cc_hs_ht hq (memLp_coord_hs hu j) (him_cc.partialDerivReal k)
    have hi_R1 := integrableOn_mul_cc_hs_ht hq (memLp_coord_hs hDu (j, k)) hre_cc
    have hi_R2 := integrableOn_mul_cc_hs_ht hq (memLp_coord_hs hDu (j, k)) him_cc
    have heqL : (fun x ↦ u x j * classicalGradScalar3C (fseq n) x k) =
        fun x ↦ u x j * (partialDerivReal k (fun y ↦ (fseq n y).re) x : ℂ) +
          Complex.I * (u x j * (partialDerivReal k (fun y ↦ (fseq n y).im) x : ℂ)) := by
      ext x; rw [classicalGradScalar3C_apply, partialDerivComplex_eq_re_add_I_im (hfseq_cd n)]; ring
    have heqR : (fun x ↦ Du x (j, k) * fseq n x) =
        fun x ↦ Du x (j, k) * ((fseq n x).re : ℂ) +
          Complex.I * (Du x (j, k) * ((fseq n x).im : ℂ)) := by
      ext x; conv_lhs => rw [← Complex.re_add_im (fseq n x)]
      ring
    rw [heqL, heqR, integral_add hi_L1 (hi_L2.const_mul Complex.I), integral_const_mul,
      integral_add hi_R1 (hi_R2.const_mul Complex.I), integral_const_mul, hre, him]; ring
  have hfseq_mem (n : ℕ) : MemLp (fseq n) (pQ3 r) μHs3 := by
    obtain ⟨hre_cc, him_cc⟩ := isSmoothCompactComplexTestOn_iff.mp (hfseq_cc n)
    have h1 : MemLp (fun x ↦ ((fseq n x).re : ℂ)) (pQ3 r) μHs3 :=
      ((Complex.continuous_ofReal.comp hre_cc.2.1.continuous).memLp_of_hasCompactSupport
        (hre_cc.1.comp_left Complex.ofReal_zero)).restrict halfSpace3
    have h2 : MemLp (fun x ↦ Complex.I * ((fseq n x).im : ℂ)) (pQ3 r) μHs3 :=
      (((Complex.continuous_ofReal.comp him_cc.2.1.continuous).memLp_of_hasCompactSupport
        (him_cc.1.comp_left Complex.ofReal_zero)).restrict halfSpace3).const_mul Complex.I
    exact (h1.add h2).ae_eq (Eventually.of_forall fun x ↦ by
      simpa [mul_comm] using Complex.re_add_im (fseq n x))
  have hDfseq_mem (n : ℕ) : MemLp (fun x ↦ classicalGradScalar3C (fseq n) x k) (pQ3 r) μHs3 := by
    obtain ⟨hre_cc, him_cc⟩ := isSmoothCompactComplexTestOn_iff.mp (hfseq_cc n)
    have h1 : MemLp (fun x ↦ (partialDerivReal k (fun y ↦ (fseq n y).re) x : ℂ)) (pQ3 r) μHs3 :=
      ((Complex.continuous_ofReal.comp
        (hre_cc.partialDerivReal k).2.1.continuous).memLp_of_hasCompactSupport
        ((hre_cc.partialDerivReal k).1.comp_left Complex.ofReal_zero)).restrict halfSpace3
    have h2 : MemLp (fun x ↦ Complex.I *
        (partialDerivReal k (fun y ↦ (fseq n y).im) x : ℂ)) (pQ3 r) μHs3 :=
      (((Complex.continuous_ofReal.comp
        (him_cc.partialDerivReal k).2.1.continuous).memLp_of_hasCompactSupport
        ((him_cc.partialDerivReal k).1.comp_left Complex.ofReal_zero)).restrict
        halfSpace3).const_mul Complex.I
    exact (h1.add h2).ae_eq (Eventually.of_forall fun x ↦ by
      dsimp only
      rw [classicalGradScalar3C_apply, partialDerivComplex_eq_re_add_I_im (hfseq_cd n)]
      rfl)
  have hL_tend : Tendsto (fun n ↦ ∫ x in halfSpace3, u x j * classicalGradScalar3C (fseq n) x k)
      atTop (𝓝 (∫ x in halfSpace3, u x j * Df x k)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using (hDfseq_lim k).const_mul (lpNorm (fun x ↦ u x j) (pQ3 q) μHs3))
    have hi1 := (norm_integral_mul_le_hs hq hr hqr (memLp_coord_hs hu j) (hDfseq_mem n)).1
    have hi2 := (norm_integral_mul_le_hs hq hr hqr (memLp_coord_hs hu j) (memLp_coord_hs hDf k)).1
    rw [← integral_sub hi1 hi2]
    have heq : (fun x ↦ u x j * classicalGradScalar3C (fseq n) x k - u x j * Df x k) =
        fun x ↦ u x j * (classicalGradScalar3C (fseq n) x k - Df x k) := by
      ext x; ring
    rw [heq]
    exact (norm_integral_mul_le_hs hq hr hqr (memLp_coord_hs hu j)
      ((hDfseq_mem n).sub (memLp_coord_hs hDf k))).2
  have hR_tend : Tendsto (fun n ↦ -∫ x in halfSpace3, Du x (j, k) * fseq n x)
      atTop (𝓝 (-∫ x in halfSpace3, Du x (j, k) * f x)) := by
    refine Tendsto.neg ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using hfseq_lim.const_mul (lpNorm (fun x ↦ Du x (j, k)) (pQ3 q) μHs3))
    have hi1 := (norm_integral_mul_le_hs hq hr hqr (memLp_coord_hs hDu (j, k)) (hfseq_mem n)).1
    have hi2 := (norm_integral_mul_le_hs hq hr hqr (memLp_coord_hs hDu (j, k)) hf).1
    rw [← integral_sub hi1 hi2]
    have heq : (fun x ↦ Du x (j, k) * fseq n x - Du x (j, k) * f x) =
        fun x ↦ Du x (j, k) * (fseq n x - f x) := by
      ext x; ring
    rw [heq]
    exact (norm_integral_mul_le_hs hq hr hqr (memLp_coord_hs hDu (j, k)) ((hfseq_mem n).sub hf)).2
  exact tendsto_nhds_unique hL_tend (hR_tend.congr fun n ↦ (hibp_n n).symm)

private lemma hasWeakGradScalarOn_of_hess_row {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    {D2u : Euclid3 → Hess3C} (hhess : HasWeakSpatialHessVec halfSpace3 u Du D2u) (j k : Fin 3) :
    HasWeakGradScalarOn halfSpace3 (fun x ↦ Du x (j, k))
      (fun x ↦ WithLp.toLp 2 fun l ↦ D2u x (j, k, l)) := fun l ↦ (hhess.2 j k l).2

private lemma memLp_hess_row {p : ℝ≥0∞} {D2u : Euclid3 → Hess3C} (hD2u : MemLp D2u p μHs3)
    (j k : Fin 3) :
    MemLp (fun x ↦ WithLp.toLp 2 fun l : Fin 3 ↦ D2u x (j, k, l)) p μHs3 := by
  have hsum : (fun x ↦ WithLp.toLp 2 fun l : Fin 3 ↦ D2u x (j, k, l)) =
      fun x ↦ ∑ l : Fin 3, D2u x (j, k, l) • EuclideanSpace.single l (1 : ℂ) := by
    ext x l; fin_cases l <;> simp [Fin.sum_univ_three]
  rw [hsum]
  exact memLp_finsetSum Finset.univ fun l _ ↦
    ((ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single l (1 : ℂ))).comp_memLp'
      (memLp_coord_hs hD2u (j, k, l))

private lemma memLp_laplacian_coord_hs {p : ℝ≥0∞} {D2u : Euclid3 → Hess3C}
    (hD2u : MemLp D2u p μHs3) (j : Fin 3) :
    MemLp (fun x ↦ laplacianOfHess (D2u x) j) p μHs3 := by
  have heq : (fun x ↦ laplacianOfHess (D2u x) j) = ∑ k : Fin 3, fun x ↦ D2u x (j, k, k) := by
    ext x; simp [laplacianOfHess_apply]
  rw [heq]; exact memLp_finsetSum Finset.univ fun k _ ↦ memLp_coord_hs hD2u (j, k, k)

/-- **Half-space 3D Stokes resolvent $L^q$ uniqueness**: any homogeneous $W^{2,q}_0$ velocity
and curl-free $Dp \in L^q(\mathbb{R}^3_+; \mathbb{C}^3)$ ($1 < q < \infty$, $\mathrm{Re}\,\lambda
> 0$) solving $(\lambda - \Delta) u + Dp = 0$ and $\mathrm{div}\,u = 0$ vanishes almost everywhere
on $\mathbb{R}^3_+$. -/
theorem ae_eq_zero_of_halfSpace_stokes {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C}
    {Dp : Euclid3 → Vec3C}
    (hhess : HasWeakSpatialHessVec halfSpace3 u Du D2u)
    (htrace : HasZeroDirichletTraceOn halfSpace3 q u Du)
    (hcurl : IsCurlFreeOn halfSpace3 Dp)
    (hu : MemLp u (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hDu : MemLp Du (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hD2u : MemLp D2u (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hDp : MemLp Dp (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hmom : (fun x ↦ lam • u x - laplacianOfHess (D2u x) + Dp x) =ᵐ[volume.restrict halfSpace3] 0)
    (hdiv : (fun x ↦ divOfGrad (Du x)) =ᵐ[volume.restrict halfSpace3] 0) :
    u =ᵐ[volume.restrict halfSpace3] 0 ∧
    Du =ᵐ[volume.restrict halfSpace3] 0 ∧
    D2u =ᵐ[volume.restrict halfSpace3] 0 ∧
    Dp =ᵐ[volume.restrict halfSpace3] 0 := by
  set r := q / (q - 1)
  have hr : 1 < r := by
    rw [one_lt_div (by linarith : 0 < q - 1)]; linarith
  have hqr : q.HolderConjugate r := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq, ?_⟩
    have hq0 : q ≠ 0 := by linarith
    have hqm : q - 1 ≠ 0 := by linarith
    dsimp only [r]; field_simp [hq0, hqm]; ring
  obtain ⟨_, _, hsolve_r⟩ := exists_halfSpace_stokes_resolvent hr
  have hu_coord_zero (j₀ : Fin 3) : (fun x ↦ u x j₀) =ᵐ[μHs3] 0 := by
    have hloc : LocallyIntegrableOn (fun x ↦ u x j₀) halfSpace3 volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict
        ((memLp_coord_hs hu j₀).locallyIntegrable (ofReal_q_gt_one_hs hq).le)
    have hzero : ∀ᵐ x ∂volume, x ∈ halfSpace3 → u x j₀ = 0 := by
      refine isOpen_halfSpace3.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
        fun φ hφ_cd hφ_cs hφ_sub ↦ ?_
      have hφ : IsSmoothCompactSupportedOn halfSpace3 φ := ⟨hφ_cs, hφ_cd, hφ_sub⟩
      let F' : Euclid3 → Vec3C := fun x ↦ (φ x : ℂ) • EuclideanSpace.single j₀ (1 : ℂ)
      have hF'_m : MemLp F' (pQ3 r) μHs3 :=
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single j₀ (1 : ℂ))).comp_memLp'
          (((Complex.continuous_ofReal.comp hφ_cd.continuous).memLp_of_hasCompactSupport
            (hφ_cs.comp_left Complex.ofReal_zero)).restrict halfSpace3)
      have hgrad0 : HasWeakGradScalarOn halfSpace3 (0 : Euclid3 → ℂ) (0 : Euclid3 → Vec3C) :=
        fun k ↦ ⟨hasMultiIndexWeakDeriv_zero_fun _ _, hasMultiIndexWeakDeriv_zero_fun _ _⟩
      obtain ⟨v, Dv, D2v, Dq, hhess_v, htrace_v, hcurl_v, hv_m, hDv_m, hD2v_m, hDq_m,
          hmom_v, hdiv_v, _⟩ :=
        hsolve_r lam hlam F' 0 0 0 hF'_m (MemLp.zero) (MemLp.zero) (MemLp.zero)
          hgrad0 hasDivWithZeroNormalTraceOnHalfSpace_zero
      have hset : ∫ x, φ x • u x j₀ = ∫ x in halfSpace3, u x j₀ * (φ x : ℂ) := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := halfSpace3) fun x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport (f := φ) fun hm ↦ hx (hφ_sub hm)]]
        refine setIntegral_congr_fun measurableSet_halfSpace3 fun x _ ↦ ?_
        rw [Complex.real_smul, mul_comm]
      rw [hset]
      have hdot_F' : ∫ x in halfSpace3, u x j₀ * (φ x : ℂ) =
          ∫ x in halfSpace3, ∑ j : Fin 3, u x j * F' x j := by
        refine setIntegral_congr_fun measurableSet_halfSpace3 fun x _ ↦ ?_
        fin_cases j₀ <;> simp [F']
      rw [hdot_F']
      have hstep1 : ∫ x in halfSpace3, ∑ j : Fin 3, u x j * F' x j =
          (∫ x in halfSpace3, ∑ j : Fin 3, u x j * (lam * v x j - laplacianOfHess (D2v x) j)) +
            ∫ x in halfSpace3, ∑ j : Fin 3, Dq x j * u x j := by
        have hae : (fun x ↦ ∑ j : Fin 3, u x j * F' x j) =ᵐ[μHs3]
            fun x ↦ (∑ j : Fin 3, u x j * (lam * v x j - laplacianOfHess (D2v x) j)) +
              ∑ j : Fin 3, Dq x j * u x j := by
          filter_upwards [hmom_v] with x hx
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hxj := congrArg (fun w : Vec3C ↦ w j) hx
          dsimp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hxj
          rw [← hxj]; ring
        have hi_a : Integrable (fun x ↦ ∑ j : Fin 3,
            u x j * (lam * v x j - laplacianOfHess (D2v x) j)) μHs3 :=
          integrable_finsetSum Finset.univ fun j _ ↦
            (norm_integral_mul_le_hs hq hr hqr (memLp_coord_hs hu j)
              (((memLp_coord_hs hv_m j).const_mul lam).sub
                (memLp_laplacian_coord_hs hD2v_m j))).1
        have hi_b : Integrable (fun x ↦ ∑ j : Fin 3, Dq x j * u x j) μHs3 :=
          integrable_finsetSum Finset.univ fun j _ ↦
            (norm_integral_mul_le_hs hr hq hqr.symm (memLp_coord_hs hDq_m j)
              (memLp_coord_hs hu j)).1
        rw [integral_congr_ae hae, integral_add hi_a hi_b]
      rw [hstep1]
      have horth_Dq : ∫ x in halfSpace3, ∑ j : Fin 3, Dq x j * u x j = 0 :=
        integral_curlFree_dot_divFree_eq_zero_halfSpace3 hr hq hqr.symm hDq_m hcurl_v
          hu hDu htrace hdiv
      rw [horth_Dq, add_zero]
      have hsymm_lap (j : Fin 3) :
          ∫ x in halfSpace3, u x j * laplacianOfHess (D2v x) j =
            ∫ x in halfSpace3, laplacianOfHess (D2u x) j * v x j := by
        have hL : ∫ x in halfSpace3, u x j * laplacianOfHess (D2v x) j =
            ∑ k : Fin 3, ∫ x in halfSpace3, u x j * D2v x (j, k, k) := by
          have heq : (fun x ↦ u x j * laplacianOfHess (D2v x) j) =
              fun x ↦ ∑ k : Fin 3, u x j * D2v x (j, k, k) := by
            ext x; rw [laplacianOfHess_apply, Finset.mul_sum]
          have hi (k : Fin 3) :
              Integrable (fun x ↦ u x j * D2v x (j, k, k)) (volume.restrict halfSpace3) :=
            (norm_integral_mul_le_hs hq hr hqr (memLp_coord_hs hu j)
              (memLp_coord_hs hD2v_m (j, k, k))).1
          rw [heq, integral_finsetSum Finset.univ fun k _ ↦ hi k]
        have hR : ∫ x in halfSpace3, laplacianOfHess (D2u x) j * v x j =
            ∑ k : Fin 3, ∫ x in halfSpace3, v x j * D2u x (j, k, k) := by
          have heq : (fun x ↦ laplacianOfHess (D2u x) j * v x j) =
              fun x ↦ ∑ k : Fin 3, v x j * D2u x (j, k, k) := by
            ext x; rw [laplacianOfHess_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
          have hi (k : Fin 3) :
              Integrable (fun x ↦ v x j * D2u x (j, k, k)) (volume.restrict halfSpace3) :=
            (norm_integral_mul_le_hs hr hq hqr.symm (memLp_coord_hs hv_m j)
              (memLp_coord_hs hD2u (j, k, k))).1
          rw [heq, integral_finsetSum Finset.univ fun k _ ↦ hi k]
        rw [hL, hR]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have h1 := integral_zeroTrace_mul_w1r_deriv hq hr hqr hu hDu htrace
          (memLp_coord_hs hDv_m (j, k))
          (memLp_hess_row hD2v_m j k) (hasWeakGradScalarOn_of_hess_row hhess_v j k) j k
        have h2 := integral_zeroTrace_mul_w1r_deriv hr hq hqr.symm hv_m hDv_m htrace_v
          (memLp_coord_hs hDu (j, k))
          (memLp_hess_row hD2u j k) (hasWeakGradScalarOn_of_hess_row hhess j k) j k
        rw [h1, h2]
        congr 1
        refine setIntegral_congr_fun measurableSet_halfSpace3 fun x _ ↦ mul_comm _ _
      have hsymm :
          ∫ x in halfSpace3, ∑ j : Fin 3, u x j * (lam * v x j - laplacianOfHess (D2v x) j) =
          ∫ x in halfSpace3, ∑ j : Fin 3, (lam * u x j - laplacianOfHess (D2u x) j) * v x j := by
        have hiL (j : Fin 3) :
            Integrable (fun x ↦ u x j * (lam * v x j)) (volume.restrict halfSpace3) :=
          (norm_integral_mul_le_hs hq hr hqr (memLp_coord_hs hu j)
            ((memLp_coord_hs hv_m j).const_mul lam)).1
        have hiL2 (j : Fin 3) :
            Integrable (fun x ↦ u x j * laplacianOfHess (D2v x) j) (volume.restrict halfSpace3) :=
          (norm_integral_mul_le_hs hq hr hqr (memLp_coord_hs hu j)
            (memLp_laplacian_coord_hs hD2v_m j)).1
        have hiR (j : Fin 3) :
            Integrable (fun x ↦ (lam * u x j) * v x j) (volume.restrict halfSpace3) :=
          (norm_integral_mul_le_hs hq hr hqr ((memLp_coord_hs hu j).const_mul lam)
            (memLp_coord_hs hv_m j)).1
        have hiR2 (j : Fin 3) :
            Integrable (fun x ↦ laplacianOfHess (D2u x) j * v x j) (volume.restrict halfSpace3) :=
          (norm_integral_mul_le_hs hq hr hqr (memLp_laplacian_coord_hs hD2u j)
            (memLp_coord_hs hv_m j)).1
        have hiLsub (j : Fin 3) : Integrable
            (fun x ↦ u x j * (lam * v x j - laplacianOfHess (D2v x) j))
            (volume.restrict halfSpace3) :=
          ((hiL j).sub (hiL2 j)).congr (Eventually.of_forall fun _ ↦ by
            dsimp only [Pi.sub_apply]; ring)
        have hiRsub (j : Fin 3) : Integrable
            (fun x ↦ (lam * u x j - laplacianOfHess (D2u x) j) * v x j)
            (volume.restrict halfSpace3) :=
          ((hiR j).sub (hiR2 j)).congr (Eventually.of_forall fun _ ↦ by
            dsimp only [Pi.sub_apply]; ring)
        rw [integral_finsetSum Finset.univ fun j _ ↦ hiLsub j,
          integral_finsetSum Finset.univ fun j _ ↦ hiRsub j]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : (fun x ↦ u x j * (lam * v x j - laplacianOfHess (D2v x) j)) =
            fun x ↦ u x j * (lam * v x j) - u x j * laplacianOfHess (D2v x) j := by ext; ring
        have h2 : (fun x ↦ (lam * u x j - laplacianOfHess (D2u x) j) * v x j) =
            fun x ↦ (lam * u x j) * v x j - laplacianOfHess (D2u x) j * v x j := by ext; ring
        rw [h1, h2, integral_sub (hiL j) (hiL2 j), integral_sub (hiR j) (hiR2 j), hsymm_lap j]
        congr 1; refine setIntegral_congr_fun measurableSet_halfSpace3 fun _ _ ↦ by ring
      rw [hsymm]
      have hae_u :
          (fun x ↦ ∑ j : Fin 3, (lam * u x j - laplacianOfHess (D2u x) j) * v x j) =ᵐ[μHs3]
          fun x ↦ -(∑ j : Fin 3, Dp x j * v x j) := by
        filter_upwards [hmom] with x hx
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hxj : (lam • u x - laplacianOfHess (D2u x) + Dp x) j = 0 := by rw [hx]; rfl
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hxj
        have hsub : lam * u x j - laplacianOfHess (D2u x) j = -Dp x j := by linear_combination hxj
        rw [hsub]; ring
      rw [integral_congr_ae hae_u, integral_neg,
        integral_curlFree_dot_divFree_eq_zero_halfSpace3 hq hr hqr hDp hcurl hv_m hDv_m htrace_v
          hdiv_v,
        neg_zero]
    exact (ae_restrict_iff' measurableSet_halfSpace3).mpr hzero
  have hu0 : u =ᵐ[μHs3] 0 := by
    filter_upwards [ae_all_iff.mpr hu_coord_zero] with x hx
    ext j; exact hx j
  have hhess0 := hhess.congr_ae hu0 EventuallyEq.rfl EventuallyEq.rfl
  obtain ⟨hDu0, hD2u0⟩ := hhess0.ae_eq isOpen_halfSpace3 (hasWeakSpatialHessVec_zero halfSpace3)
  have hDp0 : Dp =ᵐ[μHs3] 0 := by
    filter_upwards [hmom, hu0, hD2u0] with x hxm hxu hxd2
    have hlap0 : laplacianOfHess (D2u x) = 0 := by
      rw [hxd2]; ext j; simp
    rw [hxu, hlap0, Pi.zero_apply, smul_zero, sub_zero, zero_add] at hxm
    exact hxm
  exact ⟨hu0, hDu0, hD2u0, hDp0⟩

private lemma ae_eq_of_halfSpace_stokes_pair {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {F u₁ u₂ : Euclid3 → Vec3C} {Du₁ Du₂ : Euclid3 → Mat3C}
    {D2u₁ D2u₂ : Euclid3 → Hess3C} {Dp₁ Dp₂ : Euclid3 → Vec3C} {g : Euclid3 → ℂ}
    (hhess₁ : HasWeakSpatialHessVec halfSpace3 u₁ Du₁ D2u₁)
    (hhess₂ : HasWeakSpatialHessVec halfSpace3 u₂ Du₂ D2u₂)
    (htrace₁ : HasZeroDirichletTraceOn halfSpace3 q u₁ Du₁)
    (htrace₂ : HasZeroDirichletTraceOn halfSpace3 q u₂ Du₂)
    (hcurl₁ : IsCurlFreeOn halfSpace3 Dp₁) (hcurl₂ : IsCurlFreeOn halfSpace3 Dp₂)
    (hu₁ : MemLp u₁ (pQ3 q) μHs3) (hu₂ : MemLp u₂ (pQ3 q) μHs3)
    (hDu₁ : MemLp Du₁ (pQ3 q) μHs3) (hDu₂ : MemLp Du₂ (pQ3 q) μHs3)
    (hD2u₁ : MemLp D2u₁ (pQ3 q) μHs3) (hD2u₂ : MemLp D2u₂ (pQ3 q) μHs3)
    (hDp₁ : MemLp Dp₁ (pQ3 q) μHs3) (hDp₂ : MemLp Dp₂ (pQ3 q) μHs3)
    (hmom₁ : (fun x ↦ lam • u₁ x - laplacianOfHess (D2u₁ x) + Dp₁ x) =ᵐ[μHs3] F)
    (hmom₂ : (fun x ↦ lam • u₂ x - laplacianOfHess (D2u₂ x) + Dp₂ x) =ᵐ[μHs3] F)
    (hdiv₁ : (fun x ↦ divOfGrad (Du₁ x)) =ᵐ[μHs3] g)
    (hdiv₂ : (fun x ↦ divOfGrad (Du₂ x)) =ᵐ[μHs3] g) :
    u₁ =ᵐ[μHs3] u₂ ∧ Du₁ =ᵐ[μHs3] Du₂ ∧ D2u₁ =ᵐ[μHs3] D2u₂ ∧ Dp₁ =ᵐ[μHs3] Dp₂ := by
  obtain ⟨h1, h2, h3, h4⟩ := ae_eq_zero_of_halfSpace_stokes hq hlam
    (hhess₁.sub hhess₂)
    (hasZeroDirichletTraceOn_sub_hs hq hu₁ hu₂ hDu₁ hDu₂ hhess₁.1 hhess₂.1 htrace₁ htrace₂)
    (isCurlFreeOn_sub_memLp measurableSet_halfSpace3 hq hDp₁ hDp₂ hcurl₁ hcurl₂)
    (hu₁.sub hu₂) (hDu₁.sub hDu₂) (hD2u₁.sub hD2u₂) (hDp₁.sub hDp₂)
    (by filter_upwards [hmom₁, hmom₂] with x hx1 hx2
        dsimp only [Pi.sub_apply, Pi.zero_apply]
        have hlap : laplacianOfHess (D2u₁ x - D2u₂ x) =
            laplacianOfHess (D2u₁ x) - laplacianOfHess (D2u₂ x) := by
          ext j; simp only [laplacianOfHess_apply, PiLp.sub_apply, Finset.sum_sub_distrib]
        rw [hlap, smul_sub]
        have hrearr : lam • u₁ x - lam • u₂ x -
            (laplacianOfHess (D2u₁ x) - laplacianOfHess (D2u₂ x)) + (Dp₁ x - Dp₂ x) =
            (lam • u₁ x - laplacianOfHess (D2u₁ x) + Dp₁ x) -
            (lam • u₂ x - laplacianOfHess (D2u₂ x) + Dp₂ x) := by abel
        rw [hrearr, hx1, hx2, sub_self])
    (by filter_upwards [hdiv₁, hdiv₂] with x hx1 hx2
        dsimp only [Pi.sub_apply, Pi.zero_apply]
        have hd : divOfGrad (Du₁ x - Du₂ x) = divOfGrad (Du₁ x) - divOfGrad (Du₂ x) := by
          simp only [divOfGrad_def, PiLp.sub_apply, Finset.sum_sub_distrib]
        rw [hd, hx1, hx2, sub_self])
  exact ⟨h1.mono fun _ h ↦ sub_eq_zero.mp h, h2.mono fun _ h ↦ sub_eq_zero.mp h,
    h3.mono fun _ h ↦ sub_eq_zero.mp h, h4.mono fun _ h ↦ sub_eq_zero.mp h⟩

/-- **Half-space 3D Stokes resolvent a priori estimate**: every $W^{2,q}_0$ solution
($1 < q < \infty$, $\mathrm{Re}\,\lambda > 0$) of $(\lambda - \Delta) u + Dp = F$,
$\mathrm{div}\,u = g = \mathrm{div}\,G$ with zero normal trace for $G$ satisfies the
$\lambda$-uniform resolvent estimate. -/
theorem exists_halfSpace_stokes_apriori {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℂ), 0 < lam.re →
      ∀ (F u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C)
        (Dp : Euclid3 → Vec3C) (g : Euclid3 → ℂ) (Dg G : Euclid3 → Vec3C),
        HasWeakSpatialHessVec halfSpace3 u Du D2u →
        HasZeroDirichletTraceOn halfSpace3 q u Du →
        IsCurlFreeOn halfSpace3 Dp →
        MemLp F (ENNReal.ofReal q) (volume.restrict halfSpace3) →
        MemLp u (ENNReal.ofReal q) (volume.restrict halfSpace3) →
        MemLp Du (ENNReal.ofReal q) (volume.restrict halfSpace3) →
        MemLp D2u (ENNReal.ofReal q) (volume.restrict halfSpace3) →
        MemLp Dp (ENNReal.ofReal q) (volume.restrict halfSpace3) →
        MemLp g (ENNReal.ofReal q) (volume.restrict halfSpace3) →
        MemLp Dg (ENNReal.ofReal q) (volume.restrict halfSpace3) →
        MemLp G (ENNReal.ofReal q) (volume.restrict halfSpace3) →
        HasWeakGradScalarOn halfSpace3 g Dg →
        HasDivWithZeroNormalTraceOnHalfSpace G g →
        (fun x ↦ lam • u x - laplacianOfHess (D2u x) + Dp x) =ᵐ[volume.restrict halfSpace3] F →
        (fun x ↦ divOfGrad (Du x)) =ᵐ[volume.restrict halfSpace3] g →
        ‖lam‖ * lpNorm u (ENNReal.ofReal q) (volume.restrict halfSpace3) +
          Real.sqrt ‖lam‖ * lpNorm Du (ENNReal.ofReal q) (volume.restrict halfSpace3) +
          lpNorm D2u (ENNReal.ofReal q) (volume.restrict halfSpace3) +
          lpNorm Dp (ENNReal.ofReal q) (volume.restrict halfSpace3) ≤
          C * (lpNorm F (ENNReal.ofReal q) (volume.restrict halfSpace3) +
            lpNorm Dg (ENNReal.ofReal q) (volume.restrict halfSpace3) +
            ‖lam‖ * lpNorm G (ENNReal.ofReal q) (volume.restrict halfSpace3)) := by
  obtain ⟨C, hCpos, hsolve⟩ := exists_halfSpace_stokes_resolvent hq
  refine ⟨C, hCpos, fun lam hlam F u Du D2u Dp g Dg G hhess htrace hcurl hF hu hDu hD2u hDp
      hg hDg hG hgrad_g hdiv_G hmom hdiv ↦ ?_⟩
  obtain ⟨u', Du', D2u', Dp', hhess', htrace', hcurl', hu', hDu', hD2u', hDp',
      hmom', hdiv', hbd⟩ :=
    hsolve lam hlam F g Dg G hF hg hDg hG hgrad_g hdiv_G
  obtain ⟨h1, h2, h3, h4⟩ := ae_eq_of_halfSpace_stokes_pair hq hlam
    hhess hhess' htrace htrace' hcurl hcurl' hu hu' hDu hDu' hD2u hD2u' hDp hDp'
    hmom hmom' hdiv hdiv'
  rw [lpNorm_congr_ae_hs h1, lpNorm_congr_ae_hs h2, lpNorm_congr_ae_hs h3, lpNorm_congr_ae_hs h4]
  exact hbd

/-- **Half-space 3D Stokes resolvent $L^q$–$L^r$ compatibility**: any $W^{2,q}_0$ solution and any
$W^{2,r}_0$ solution ($1 < q, r < \infty$) for the same data $(F, g, Dg, G) \in L^q \cap L^r$ agree
almost everywhere on $\mathbb{R}^3_+$. -/
theorem halfSpace_stokes_compat {q r : ℝ} (hq : 1 < q) (hr : 1 < r) {lam : ℂ} (hlam : 0 < lam.re)
    {F u₁ u₂ : Euclid3 → Vec3C} {Du₁ Du₂ : Euclid3 → Mat3C}
    {D2u₁ D2u₂ : Euclid3 → Hess3C} {Dp₁ Dp₂ : Euclid3 → Vec3C}
    {g : Euclid3 → ℂ} {Dg G : Euclid3 → Vec3C}
    (hF₁ : MemLp F (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hF₂ : MemLp F (ENNReal.ofReal r) (volume.restrict halfSpace3))
    (hg₁ : MemLp g (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hg₂ : MemLp g (ENNReal.ofReal r) (volume.restrict halfSpace3))
    (hDg₁ : MemLp Dg (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hDg₂ : MemLp Dg (ENNReal.ofReal r) (volume.restrict halfSpace3))
    (hG₁ : MemLp G (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hG₂ : MemLp G (ENNReal.ofReal r) (volume.restrict halfSpace3))
    (hgrad_g : HasWeakGradScalarOn halfSpace3 g Dg)
    (hdiv_G : HasDivWithZeroNormalTraceOnHalfSpace G g)
    (hhess₁ : HasWeakSpatialHessVec halfSpace3 u₁ Du₁ D2u₁)
    (hhess₂ : HasWeakSpatialHessVec halfSpace3 u₂ Du₂ D2u₂)
    (htrace₁ : HasZeroDirichletTraceOn halfSpace3 q u₁ Du₁)
    (htrace₂ : HasZeroDirichletTraceOn halfSpace3 r u₂ Du₂)
    (hcurl₁ : IsCurlFreeOn halfSpace3 Dp₁) (hcurl₂ : IsCurlFreeOn halfSpace3 Dp₂)
    (hu₁ : MemLp u₁ (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hu₂ : MemLp u₂ (ENNReal.ofReal r) (volume.restrict halfSpace3))
    (hDu₁ : MemLp Du₁ (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hDu₂ : MemLp Du₂ (ENNReal.ofReal r) (volume.restrict halfSpace3))
    (hD2u₁ : MemLp D2u₁ (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hD2u₂ : MemLp D2u₂ (ENNReal.ofReal r) (volume.restrict halfSpace3))
    (hDp₁ : MemLp Dp₁ (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hDp₂ : MemLp Dp₂ (ENNReal.ofReal r) (volume.restrict halfSpace3))
    (hmom₁ : (fun x ↦ lam • u₁ x - laplacianOfHess (D2u₁ x) + Dp₁ x) =ᵐ[volume.restrict halfSpace3]
      F)
    (hmom₂ : (fun x ↦ lam • u₂ x - laplacianOfHess (D2u₂ x) + Dp₂ x) =ᵐ[volume.restrict halfSpace3]
      F)
    (hdiv₁ : (fun x ↦ divOfGrad (Du₁ x)) =ᵐ[volume.restrict halfSpace3] g)
    (hdiv₂ : (fun x ↦ divOfGrad (Du₂ x)) =ᵐ[volume.restrict halfSpace3] g) :
    u₁ =ᵐ[volume.restrict halfSpace3] u₂ ∧
    Du₁ =ᵐ[volume.restrict halfSpace3] Du₂ ∧
    D2u₁ =ᵐ[volume.restrict halfSpace3] D2u₂ ∧
    Dp₁ =ᵐ[volume.restrict halfSpace3] Dp₂ := by
  obtain ⟨C_ws_q, hCwsq_pos, hws_q⟩ := exists_wholeSpace_stokes_resolvent hq
  obtain ⟨C_bl_q, hCblq_pos, hbl_q⟩ := exists_blCorr_lpNorm_le hq
  obtain ⟨C_ws_r, hCwsr_pos, hws_r⟩ := exists_wholeSpace_stokes_resolvent hr
  obtain ⟨C_bl_r, hCblr_pos, hbl_r⟩ := exists_blCorr_lpNorm_le hr
  obtain ⟨Uq, DUq, D2Uq, Dp0q, hUq_v, hDUq_v, hD2Uq_v, hDp0q_v, hhess_Uq, hcurl_0q,
      hmom_Uq, hdiv_Uq, hhess_uq, htrace_uq, hcurl_uq, huq_m, hDuq_m, hD2uq_m, hDpq_m,
      hmom_uq, hdiv_uq, _⟩ :=
    halfSpace_stokes_explicit_withTrace hq hCwsq_pos hCblq_pos hws_q hbl_q hlam
      hF₁ hg₁ hDg₁ hG₁ hgrad_g hdiv_G
  obtain ⟨Ur, DUr, D2Ur, Dp0r, hUr_v, hDUr_v, hD2Ur_v, hDp0r_v, hhess_Ur, hcurl_0r,
      hmom_Ur, hdiv_Ur, hhess_ur, htrace_ur, hcurl_ur, hur_m, hDur_m, hD2ur_m, hDpr_m,
      hmom_ur, hdiv_ur, _⟩ :=
    halfSpace_stokes_explicit_withTrace hr hCwsr_pos hCblr_pos hws_r hbl_r hlam
      hF₂ hg₂ hDg₂ hG₂ hgrad_g hdiv_G
  obtain ⟨hU_eq, hDU_eq, hD2U_eq, _⟩ := wholeSpace_stokes_compat hq hr hlam
    (memLp_reflectVecEvenOdd hq hF₁).1 (memLp_reflectVecEvenOdd hr hF₂).1
    (memLp_evenExtHs hq hg₁).1 (memLp_reflectVecEvenOdd hq hDg₁).1
    (memLp_reflectVecEvenOdd hr hDg₂).1 (memLp_reflectVecEvenOdd hq hG₁).1
    (memLp_reflectVecEvenOdd hr hG₂).1
    (hasWeakGradScalarOn_evenExtHs hq hg₁ hDg₁ hgrad_g)
    (hasDistributionalDiv_reflectVecEvenOdd hq hG₁ hg₁ hdiv_G)
    hhess_Uq hhess_Ur hcurl_0q hcurl_0r hUq_v hUr_v hDUq_v hDUr_v hD2Uq_v hD2Ur_v
    hDp0q_v hDp0r_v hmom_Uq hmom_Ur hdiv_Uq hdiv_Ur
  let hUq := hUq_v.restrict halfSpace3; let hDUq := hDUq_v.restrict halfSpace3
  let hD2Uq := hD2Uq_v.restrict halfSpace3; let hUr := hUr_v.restrict halfSpace3
  let hDUr := hDUr_v.restrict halfSpace3; let hD2Ur := hD2Ur_v.restrict halfSpace3
  have hUq_r : MemLp Uq (pQ3 r) μHs3 := hUr.ae_eq (ae_restrict_of_ae hU_eq.symm)
  have hDUq_r : MemLp DUq (pQ3 r) μHs3 := hDUr.ae_eq (ae_restrict_of_ae hDU_eq.symm)
  have hD2Uq_r : MemLp D2Uq (pQ3 r) μHs3 := hD2Ur.ae_eq (ae_restrict_of_ae hD2U_eq.symm)
  obtain ⟨hc_u, _, _, _⟩ :=
    blCorr_compat hq hr hlam hUq hDUq hD2Uq hG₁ hUq_r hDUq_r hD2Uq_r hG₂
  have hc_congr := blCorr_congr_ae hr hlam hUq_r hDUq_r hG₂ hUr hDUr hG₂
    (ae_restrict_of_ae hU_eq) (ae_restrict_of_ae hDU_eq) EventuallyEq.rfl
  have hconst_u : (fun x ↦ Uq x + blCorr hq hlam hUq hDUq hG₁ x) =ᵐ[μHs3]
      fun x ↦ Ur x + blCorr hr hlam hUr hDUr hG₂ x := by
    filter_upwards [ae_restrict_of_ae hU_eq, hc_u.trans hc_congr] with x h1 h2; rw [h1, h2]
  have hconst_hh := hhess_uq.congr_ae hconst_u EventuallyEq.rfl EventuallyEq.rfl
  obtain ⟨hconst_Du, hconst_D2u⟩ := hconst_hh.ae_eq isOpen_halfSpace3 hhess_ur
  have hconst_Dp : (fun x ↦ Dp0q x + blCorrPresGrad hq hlam hUq hDUq hD2Uq hG₁ x) =ᵐ[μHs3]
      fun x ↦ Dp0r x + blCorrPresGrad hr hlam hUr hDUr hD2Ur hG₂ x := by
    filter_upwards [hmom_uq, hmom_ur, hconst_u, hconst_D2u] with x hm1 hm2 hu_x hd2_x
    have hdiff := hm1.trans hm2.symm
    rw [hu_x, hd2_x] at hdiff; exact add_left_cancel hdiff
  obtain ⟨h1u, h1Du, h1D2u, h1Dp⟩ := ae_eq_of_halfSpace_stokes_pair hq hlam
    hhess₁ hhess_uq htrace₁ htrace_uq hcurl₁ hcurl_uq hu₁ huq_m hDu₁ hDuq_m hD2u₁ hD2uq_m
    hDp₁ hDpq_m hmom₁ hmom_uq hdiv₁ hdiv_uq
  obtain ⟨h2u, h2Du, h2D2u, h2Dp⟩ := ae_eq_of_halfSpace_stokes_pair hr hlam
    hhess_ur hhess₂ htrace_ur htrace₂ hcurl_ur hcurl₂ hur_m hu₂ hDur_m hDu₂ hD2ur_m hD2u₂
    hDpr_m hDp₂ hmom_ur hmom₂ hdiv_ur hdiv₂
  exact ⟨h1u.trans (hconst_u.trans h2u), h1Du.trans (hconst_Du.trans h2Du),
    h1D2u.trans (hconst_D2u.trans h2D2u), h1Dp.trans (hconst_Dp.trans h2Dp)⟩

end UniquenessAndCompat
end TauCeti.PDE
end
