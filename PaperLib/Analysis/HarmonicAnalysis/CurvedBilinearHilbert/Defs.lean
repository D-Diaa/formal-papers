module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Curved Bilinear Hilbert Transform, Banach-Triangle Exponents, and $L^r$ Duality

Core operator definitions, Hölder and Banach-triangle exponent relations, translation-invariance
identities, and unconditional $L^r(\mathbb{R})$ duality ($1 \le r < \infty$) for bilinear Hilbert
transforms along planar curves $\Gamma(t) = (t, -\gamma(t))$.

## Main declarations

* **Operator and truncations**: `MeasureTheory.curveGamma`, `MeasureTheory.bhtIntegrand`,
  `MeasureTheory.bhtTruncated`, `MeasureTheory.bhtAnnulus`, `MeasureTheory.HasBHTPrincipalValue`,
  `MeasureTheory.bilinearHilbertTransform`, `MeasureTheory.bhtTrilinearForm`,
  `MeasureTheory.hasBHTPrincipalValue_of_vanish_near_zero`.
* **Hölder and Banach-triangle exponents**: `MeasureTheory.IsHolderTriple`,
  `MeasureTheory.IsDualHolderQuadruple`, `MeasureTheory.IsBanachTriangleTriple`,
  `MeasureTheory.IsOpenBanachTriangleTriple`, `MeasureTheory.banachTriangleOmega`,
  `MeasureTheory.IsOpenBanachTriangleTriple.symm`,
  `MeasureTheory.isOpenBanachTriangleTriple_two_two_one`,
  `MeasureTheory.not_isOpenBanachTriangleTriple_two_top_two`.
* **Boundedness predicates and $L^r$ duality**: `MeasureTheory.IsBilinearOperatorBounded`,
  `MeasureTheory.IsBHTBounded`, `MeasureTheory.IsBHTBoundedOnSchwartz`,
  `MeasureTheory.IsBHTTrilinearBounded`, `MeasureTheory.isBHTBounded_add_const_iff`,
  `MeasureTheory.isBHTBoundedOnSchwartz_add_const_iff`,
  `MeasureTheory.IsBHTBounded.isBHTTrilinearBounded`,
  `MeasureTheory.eLpNorm_le_of_forall_enorm_integral_mul_le`.
-/

@[expose] public section

namespace MeasureTheory

section BilinearHilbertTransformOperator

open Filter Set
open scoped Topology ENNReal NNReal

/-- The planar curve $\Gamma(t) = (t, -\gamma(t)) \in \mathbb{R}^2$ associated with
$\gamma : \mathbb{R} \to \mathbb{R}$. -/
def curveGamma (γ : ℝ → ℝ) (t : ℝ) : ℝ × ℝ := (t, -γ t)

lemma curveGamma_def (γ : ℝ → ℝ) (t : ℝ) : curveGamma γ t = (t, -γ t) := rfl

@[simp, grind =] lemma curveGamma_fst (γ : ℝ → ℝ) (t : ℝ) : (curveGamma γ t).1 = t := rfl

@[simp, grind =] lemma curveGamma_snd (γ : ℝ → ℝ) (t : ℝ) : (curveGamma γ t).2 = -γ t := rfl

/-- The integrand $t \mapsto f(x - t) g(x + \gamma(t)) / t$ of $H_\Gamma(f, g)(x)$. -/
noncomputable def bhtIntegrand (γ : ℝ → ℝ) (f g : ℝ → ℂ) (x t : ℝ) : ℂ :=
  f (x - t) * g (x + γ t) / (t : ℂ)

lemma bhtIntegrand_def (γ : ℝ → ℝ) (f g : ℝ → ℂ) (x t : ℝ) :
    bhtIntegrand γ f g x t = f (x - t) * g (x + γ t) / (t : ℂ) := rfl

@[simp] lemma bhtIntegrand_add_const (γ : ℝ → ℝ) (c : ℝ) (f g : ℝ → ℂ) (x t : ℝ) :
    bhtIntegrand (fun s ↦ γ s + c) f g x t =
      bhtIntegrand γ f (fun y ↦ g (y + c)) x t := by
  simp only [bhtIntegrand_def, add_assoc]

@[simp, grind =] lemma bhtIntegrand_zero_left (γ : ℝ → ℝ) (g : ℝ → ℂ) (x t : ℝ) :
    bhtIntegrand γ 0 g x t = 0 := by simp [bhtIntegrand_def]

@[simp, grind =] lemma bhtIntegrand_zero_right (γ : ℝ → ℝ) (f : ℝ → ℂ) (x t : ℝ) :
    bhtIntegrand γ f 0 x t = 0 := by simp [bhtIntegrand_def]

/-- The $\varepsilon$-truncated bilinear Hilbert transform
$H_{\Gamma, \varepsilon}(f, g)(x) :=
  \int_{|t| > \varepsilon} f(x - t) g(x + \gamma(t)) \frac{dt}{t}$. -/
noncomputable def bhtTruncated (γ : ℝ → ℝ) (f g : ℝ → ℂ) (ε x : ℝ) : ℂ :=
  ∫ t in {t : ℝ | ε < |t|}, bhtIntegrand γ f g x t

lemma bhtTruncated_def (γ : ℝ → ℝ) (f g : ℝ → ℂ) (ε x : ℝ) :
    bhtTruncated γ f g ε x = ∫ t in {t : ℝ | ε < |t|}, bhtIntegrand γ f g x t := rfl

/-- Compact-annulus truncation
$H_{\Gamma, \delta_1, \delta_2}(f, g)(x) :=
  \int_{\delta_1 < |t| < \delta_2} f(x - t) g(x + \gamma(t)) \frac{dt}{t}$. -/
noncomputable def bhtAnnulus (γ : ℝ → ℝ) (δ₁ δ₂ : ℝ) (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in {t : ℝ | δ₁ < |t| ∧ |t| < δ₂}, bhtIntegrand γ f g x t

lemma bhtAnnulus_def (γ : ℝ → ℝ) (δ₁ δ₂ : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    bhtAnnulus γ δ₁ δ₂ f g x =
      ∫ t in {t : ℝ | δ₁ < |t| ∧ |t| < δ₂}, bhtIntegrand γ f g x t := rfl

@[simp, grind =] lemma bhtAnnulus_zero_left (γ : ℝ → ℝ) (δ₁ δ₂ : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    bhtAnnulus γ δ₁ δ₂ 0 g x = 0 := by simp [bhtAnnulus_def]

@[simp, grind =] lemma bhtAnnulus_zero_right (γ : ℝ → ℝ) (δ₁ δ₂ : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    bhtAnnulus γ δ₁ δ₂ f 0 x = 0 := by simp [bhtAnnulus_def]

/-- For the flat curve $\gamma(t) = -t$, `bhtTruncated` recovers the truncated directional Hilbert
transform $\int_{|t| > \varepsilon} f(x - t) g(x - t) \frac{dt}{t}$. -/
lemma bhtTruncated_neg_id (f g : ℝ → ℂ) (ε x : ℝ) :
    bhtTruncated (fun t ↦ -t) f g ε x =
      ∫ t in {t : ℝ | ε < |t|}, f (x - t) * g (x - t) / (t : ℂ) := by
  simp only [bhtTruncated_def, bhtIntegrand_def, sub_eq_add_neg]

/-- For the flat curve $\gamma(t) = t$, `bhtTruncated` recovers the classical truncated bilinear
Hilbert transform $\int_{|t| > \varepsilon} f(x - t) g(x + t) \frac{dt}{t}$. -/
lemma bhtTruncated_id (f g : ℝ → ℂ) (ε x : ℝ) :
    bhtTruncated id f g ε x =
      ∫ t in {t : ℝ | ε < |t|}, f (x - t) * g (x + t) / (t : ℂ) := rfl

@[simp] lemma bhtTruncated_add_const (γ : ℝ → ℝ) (c : ℝ) (f g : ℝ → ℂ) (ε x : ℝ) :
    bhtTruncated (fun s ↦ γ s + c) f g ε x =
      bhtTruncated γ f (fun y ↦ g (y + c)) ε x := by
  simp only [bhtTruncated_def, bhtIntegrand_add_const]

@[simp, grind =] lemma bhtTruncated_zero_left (γ : ℝ → ℝ) (g : ℝ → ℂ) (ε x : ℝ) :
    bhtTruncated γ 0 g ε x = 0 := by simp [bhtTruncated_def]

@[simp, grind =] lemma bhtTruncated_zero_right (γ : ℝ → ℝ) (f : ℝ → ℂ) (ε x : ℝ) :
    bhtTruncated γ f 0 ε x = 0 := by simp [bhtTruncated_def]

/-- Predicate asserting that $\lim_{\varepsilon \to 0^+} H_{\Gamma, \varepsilon}(f, g)(x) = L$. -/
def HasBHTPrincipalValue (γ : ℝ → ℝ) (f g : ℝ → ℂ) (x : ℝ) (L : ℂ) : Prop :=
  Filter.Tendsto (fun ε ↦ bhtTruncated γ f g ε x) (𝓝[>] 0) (𝓝 L)

@[simp, grind =] lemma hasBHTPrincipalValue_iff {γ : ℝ → ℝ} {f g : ℝ → ℂ} {x : ℝ} {L : ℂ} :
    HasBHTPrincipalValue γ f g x L ↔
      Filter.Tendsto (fun ε ↦ bhtTruncated γ f g ε x) (𝓝[>] 0) (𝓝 L) := Iff.rfl

lemma hasBHTPrincipalValue_zero_left (γ : ℝ → ℝ) (g : ℝ → ℂ) (x : ℝ) :
    HasBHTPrincipalValue γ 0 g x 0 := by simp [hasBHTPrincipalValue_iff]

lemma hasBHTPrincipalValue_zero_right (γ : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) :
    HasBHTPrincipalValue γ f 0 x 0 := by simp [hasBHTPrincipalValue_iff]

/-- The bilinear Hilbert transform $H_\Gamma(f, g)(x)$ along $\Gamma(t) = (t, -\gamma(t))$, defined
as the principal-value limit $\lim_{\varepsilon \to 0^+} H_{\Gamma, \varepsilon}(f, g)(x)$. -/
noncomputable def bilinearHilbertTransform (γ : ℝ → ℝ) (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ bhtTruncated γ f g ε x)

lemma bilinearHilbertTransform_def (γ : ℝ → ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    bilinearHilbertTransform γ f g x =
      limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ bhtTruncated γ f g ε x) := rfl

/-- If `HasBHTPrincipalValue γ f g x L` holds, then `bilinearHilbertTransform γ f g x = L`. -/
lemma HasBHTPrincipalValue.bilinearHilbertTransform_eq {γ : ℝ → ℝ} {f g : ℝ → ℂ}
    {x : ℝ} {L : ℂ} (h : HasBHTPrincipalValue γ f g x L) :
    bilinearHilbertTransform γ f g x = L := h.limUnder_eq

@[simp] lemma bilinearHilbertTransform_add_const (γ : ℝ → ℝ) (c : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    bilinearHilbertTransform (fun s ↦ γ s + c) f g x =
      bilinearHilbertTransform γ f (fun y ↦ g (y + c)) x := by
  simp only [bilinearHilbertTransform_def, bhtTruncated_add_const]

@[simp] lemma bilinearHilbertTransform_zero_left (γ : ℝ → ℝ) (g : ℝ → ℂ) :
    bilinearHilbertTransform γ 0 g = 0 := by
  ext x; exact (hasBHTPrincipalValue_zero_left γ g x).bilinearHilbertTransform_eq

@[simp] lemma bilinearHilbertTransform_zero_right (γ : ℝ → ℝ) (f : ℝ → ℂ) :
    bilinearHilbertTransform γ f 0 = 0 := by
  ext x; exact (hasBHTPrincipalValue_zero_right γ f x).bilinearHilbertTransform_eq

/-- If `bhtIntegrand γ f g x` vanishes on $(-\delta, \delta)$ for some $\delta > 0$, then
`bhtTruncated γ f g ε x` is eventually constant as $\varepsilon \to 0^+$ and the principal-value
limit exists and equals `bhtTruncated γ f g (δ / 2) x`. -/
theorem hasBHTPrincipalValue_of_vanish_near_zero {γ : ℝ → ℝ} {f g : ℝ → ℂ} {x δ : ℝ}
    (hδ : 0 < δ) (hvan : ∀ t, |t| < δ → bhtIntegrand γ f g x t = 0) :
    HasBHTPrincipalValue γ f g x (bhtTruncated γ f g (δ / 2) x) := by
  rw [hasBHTPrincipalValue_iff]
  have hev : (fun ε ↦ bhtTruncated γ f g ε x) =ᶠ[𝓝[>] 0]
      fun _ ↦ bhtTruncated γ f g (δ / 2) x := by
    rw [eventuallyEq_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ / 2, half_pos hδ, fun ε hε hε_pos ↦ ?_⟩
    simp only [mem_Ioi] at hε_pos
    rw [Real.dist_0_eq_abs, abs_of_pos hε_pos] at hε
    rw [bhtTruncated_def, bhtTruncated_def,
      ← integral_indicator (measurableSet_lt measurable_const continuous_abs.measurable),
      ← integral_indicator (measurableSet_lt measurable_const continuous_abs.measurable)]
    congr 1 with t
    by_cases ht : δ / 2 < |t|
    · have htε : ε < |t| := lt_trans hε ht
      simp [Set.indicator, ht, htε]
    · by_cases htε : ε < |t|
      · simp [Set.indicator, ht, htε, hvan t (by linarith)]
      · simp [Set.indicator, ht, htε]
  exact Filter.Tendsto.congr' hev.symm tendsto_const_nhds

/-- The dual trilinear form
$\Lambda_\Gamma(f, g, h) := \int_{\mathbb{R}} H_\Gamma(f, g)(x) h(x)\,dx$. -/
noncomputable def bhtTrilinearForm (γ : ℝ → ℝ) (f g h : ℝ → ℂ) : ℂ :=
  ∫ x : ℝ, bilinearHilbertTransform γ f g x * h x

lemma bhtTrilinearForm_def (γ : ℝ → ℝ) (f g h : ℝ → ℂ) :
    bhtTrilinearForm γ f g h = ∫ x : ℝ, bilinearHilbertTransform γ f g x * h x := rfl

@[simp] lemma bhtTrilinearForm_add_const (γ : ℝ → ℝ) (c : ℝ) (f g h : ℝ → ℂ) :
    bhtTrilinearForm (fun s ↦ γ s + c) f g h =
      bhtTrilinearForm γ f (fun y ↦ g (y + c)) h := by
  simp only [bhtTrilinearForm_def, bilinearHilbertTransform_add_const]

@[simp, grind =] lemma bhtTrilinearForm_zero_left (γ : ℝ → ℝ) (g h : ℝ → ℂ) :
    bhtTrilinearForm γ 0 g h = 0 := by simp [bhtTrilinearForm_def]

@[simp, grind =] lemma bhtTrilinearForm_zero_middle (γ : ℝ → ℝ) (f h : ℝ → ℂ) :
    bhtTrilinearForm γ f 0 h = 0 := by simp [bhtTrilinearForm_def]

@[simp, grind =] lemma bhtTrilinearForm_zero_right (γ : ℝ → ℝ) (f g : ℝ → ℂ) :
    bhtTrilinearForm γ f g 0 = 0 := by simp [bhtTrilinearForm_def]

end BilinearHilbertTransformOperator

section BanachTriangleAndExponents

open scoped ENNReal NNReal

/-- The Hölder scaling relation $\frac{1}{p} + \frac{1}{q} = \frac{1}{r}$ in
$\mathbb{R}_{\ge 0} \cup \{\infty\}$. -/
def IsHolderTriple (p q r : ℝ≥0∞) : Prop := 1 / p + 1 / q = 1 / r

@[simp, grind =] lemma isHolderTriple_iff {p q r : ℝ≥0∞} :
    IsHolderTriple p q r ↔ 1 / p + 1 / q = 1 / r := Iff.rfl

/-- Symmetry of `IsHolderTriple` in its first two exponents. -/
lemma IsHolderTriple.symm {p q r : ℝ≥0∞} (h : IsHolderTriple p q r) :
    IsHolderTriple q p r := by rw [isHolderTriple_iff, add_comm]; exact h

/-- The dual Hölder scaling relation $\frac{1}{p} + \frac{1}{q} = \frac{1}{r}$ together with
$\frac{1}{r} + \frac{1}{r'} = 1$. -/
def IsDualHolderQuadruple (p q r r' : ℝ≥0∞) : Prop :=
  IsHolderTriple p q r ∧ 1 / r + 1 / r' = 1

@[simp, grind =] lemma isDualHolderQuadruple_iff {p q r r' : ℝ≥0∞} :
    IsDualHolderQuadruple p q r r' ↔ IsHolderTriple p q r ∧ 1 / r + 1 / r' = 1 := Iff.rfl

/-- Symmetry of `IsDualHolderQuadruple` in its first two exponents. -/
lemma IsDualHolderQuadruple.symm_pq {p q r r' : ℝ≥0∞} (h : IsDualHolderQuadruple p q r r') :
    IsDualHolderQuadruple q p r r' := ⟨h.1.symm, h.2⟩

/-- The Banach triangle exponent condition $\frac{1}{p} + \frac{1}{q} = \frac{1}{r}$ with
$1 < p < \infty$, $1 < q \le \infty$, and $1 \le r < \infty$. -/
def IsBanachTriangleTriple (p q r : ℝ≥0∞) : Prop :=
  IsHolderTriple p q r ∧ 1 < p ∧ p < ⊤ ∧ 1 < q ∧ 1 ≤ r ∧ r < ⊤

@[simp, grind =] lemma isBanachTriangleTriple_iff {p q r : ℝ≥0∞} :
    IsBanachTriangleTriple p q r ↔
      IsHolderTriple p q r ∧ 1 < p ∧ p < ⊤ ∧ 1 < q ∧ 1 ≤ r ∧ r < ⊤ := Iff.rfl

/-- Symmetry of `IsBanachTriangleTriple` in $p$ and $q$ when $q < \infty$. -/
lemma IsBanachTriangleTriple.symm {p q r : ℝ≥0∞} (h : IsBanachTriangleTriple p q r)
    (hq : q < ⊤) : IsBanachTriangleTriple q p r := by
  rcases h with ⟨h1, hp1, _, hq1, hr1, hrt⟩
  exact ⟨h1.symm, hq1, hq, hp1, hr1, hrt⟩

/-- Open-input Banach-triangle exponent condition: $1 < p < \infty$, $1 < q < \infty$,
$1 \le r < \infty$, and $\frac{1}{p} + \frac{1}{q} = \frac{1}{r}$ (excluding the $q = \infty$
boundary where swapping $(f, g)$ exits the Banach triangle). -/
def IsOpenBanachTriangleTriple (p q r : ℝ≥0∞) : Prop :=
  IsBanachTriangleTriple p q r ∧ q < ⊤

@[simp, grind =] lemma isOpenBanachTriangleTriple_iff {p q r : ℝ≥0∞} :
    IsOpenBanachTriangleTriple p q r ↔ IsBanachTriangleTriple p q r ∧ q < ⊤ := Iff.rfl

lemma IsOpenBanachTriangleTriple.isBanachTriangleTriple {p q r : ℝ≥0∞}
    (h : IsOpenBanachTriangleTriple p q r) : IsBanachTriangleTriple p q r := h.1

lemma IsOpenBanachTriangleTriple.q_lt_top {p q r : ℝ≥0∞}
    (h : IsOpenBanachTriangleTriple p q r) : q < ⊤ := h.2

/-- Full symmetry of `IsOpenBanachTriangleTriple` in $p$ and $q$. -/
lemma IsOpenBanachTriangleTriple.symm {p q r : ℝ≥0∞} (h : IsOpenBanachTriangleTriple p q r) :
    IsOpenBanachTriangleTriple q p r :=
  ⟨h.1.symm h.2, h.1.2.2.1⟩

/-- The Banach triangle region
$$\Omega := \left\{ (\alpha_1, \alpha_2, \alpha_3) \in (0, 1) \times [0, 1)^2 \;\middle|\;
  \alpha_1 + \alpha_2 + \alpha_3 = 1 \right\}$$
parametrizing reciprocal triples $(\frac{1}{p}, \frac{1}{q}, \frac{1}{r'})$. -/
def banachTriangleOmega : Set (ℝ × ℝ × ℝ) :=
  {x | 0 < x.1 ∧ x.1 < 1 ∧ 0 ≤ x.2.1 ∧ x.2.1 < 1 ∧
    0 ≤ x.2.2 ∧ x.2.2 < 1 ∧ x.1 + x.2.1 + x.2.2 = 1}

@[simp, grind =] lemma mem_banachTriangleOmega_iff {x : ℝ × ℝ × ℝ} :
    x ∈ banachTriangleOmega ↔
      0 < x.1 ∧ x.1 < 1 ∧ 0 ≤ x.2.1 ∧ x.2.1 < 1 ∧
        0 ≤ x.2.2 ∧ x.2.2 < 1 ∧ x.1 + x.2.1 + x.2.2 = 1 := Iff.rfl

/-- For every triple $(p, q, r)$ satisfying `IsBanachTriangleTriple p q r`, the conjugate exponent
$r' := (1 - 1 / r)^{-1} \in [1, \infty]$ satisfies `IsDualHolderQuadruple p q r r'`. -/
theorem IsBanachTriangleTriple.isDualHolderQuadruple_inv_one_sub_one_div
    {p q r : ℝ≥0∞} (hpqr : IsBanachTriangleTriple p q r) :
    IsDualHolderQuadruple p q r (1 - 1 / r)⁻¹ := by
  refine ⟨hpqr.1, ?_⟩
  have hr1 : 1 ≤ r := hpqr.2.2.2.2.1
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have h1r_le : 1 / r ≤ 1 := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl hr0) (Or.inr one_ne_zero), one_mul]
    exact hr1
  rw [div_eq_mul_inv 1 (1 - 1 / r)⁻¹, one_mul, inv_inv]
  exact add_tsub_cancel_of_le h1r_le

/-- Every exponent quadruple $(p, q, r, r')$ satisfying `IsBanachTriangleTriple p q r` and
`IsDualHolderQuadruple p q r r'` maps to a reciprocal point $(\frac{1}{p}, \frac{1}{q},
\frac{1}{r'})$ in `banachTriangleOmega`. -/
theorem IsBanachTriangleTriple.mem_banachTriangleOmega {p q r r' : ℝ≥0∞}
    (h : IsBanachTriangleTriple p q r) (hd : IsDualHolderQuadruple p q r r') :
    ((1 / p).toReal, (1 / q).toReal, (1 / r').toReal) ∈ banachTriangleOmega := by
  rcases h with ⟨hpqr, hp1, hpt, hq1, _, hrt⟩
  rcases hd with ⟨_, hrr'⟩
  have hp_inv_pos : 0 < 1 / p := by rw [one_div]; exact ENNReal.inv_pos.mpr hpt.ne
  have hp_inv_lt : 1 / p < 1 := by rw [one_div]; exact ENNReal.inv_lt_one.mpr hp1
  have hq_inv_lt : 1 / q < 1 := by rw [one_div]; exact ENNReal.inv_lt_one.mpr hq1
  have hr_inv_pos : 0 < 1 / r := by rw [one_div]; exact ENNReal.inv_pos.mpr hrt.ne
  have hr_inv_ne : 1 / r ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans_eq hrr')
  have hr'_inv_lt : 1 / r' < 1 :=
    calc 1 / r' < 1 / r' + 1 / r := ENNReal.lt_add_right
          (ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq hrr')) hr_inv_pos.ne'
      _ = 1 := by rw [add_comm, hrr']
  refine ⟨ENNReal.toReal_pos hp_inv_pos.ne' (ne_top_of_lt hp_inv_lt), ?_,
    ENNReal.toReal_nonneg, ?_, ENNReal.toReal_nonneg, ?_, ?_⟩
  · exact (ENNReal.toReal_lt_toReal (ne_top_of_lt hp_inv_lt) ENNReal.one_ne_top).mpr hp_inv_lt
  · exact (ENNReal.toReal_lt_toReal (ne_top_of_lt hq_inv_lt) ENNReal.one_ne_top).mpr hq_inv_lt
  · exact (ENNReal.toReal_lt_toReal (ne_top_of_lt hr'_inv_lt) ENNReal.one_ne_top).mpr hr'_inv_lt
  · rw [← ENNReal.toReal_add (ne_top_of_lt hp_inv_lt) (ne_top_of_lt hq_inv_lt), hpqr,
      ← ENNReal.toReal_add hr_inv_ne (ne_top_of_lt hr'_inv_lt), hrr', ENNReal.toReal_one]

theorem isHolderTriple_two_two_one : IsHolderTriple 2 2 1 := by
  rw [isHolderTriple_iff, ENNReal.div_self one_ne_zero ENNReal.one_ne_top]
  exact ENNReal.add_halves 1

theorem isHolderTriple_two_top_two : IsHolderTriple 2 ⊤ 2 := by simp [isHolderTriple_iff]

theorem not_isHolderTriple_one_one_one : ¬ IsHolderTriple 1 1 1 := by
  rw [isHolderTriple_iff, ENNReal.div_self one_ne_zero ENNReal.one_ne_top]; norm_num

theorem isDualHolderQuadruple_two_two_one_top : IsDualHolderQuadruple 2 2 1 ⊤ :=
  ⟨isHolderTriple_two_two_one, by simp⟩

theorem not_isDualHolderQuadruple_one_one_one_one : ¬ IsDualHolderQuadruple 1 1 1 1 :=
  fun h ↦ not_isHolderTriple_one_one_one h.1

theorem isBanachTriangleTriple_two_two_one : IsBanachTriangleTriple 2 2 1 :=
  ⟨isHolderTriple_two_two_one, by norm_num, ENNReal.ofNat_lt_top, by norm_num,
    le_rfl, ENNReal.one_lt_top⟩

theorem isOpenBanachTriangleTriple_two_two_one : IsOpenBanachTriangleTriple 2 2 1 :=
  ⟨isBanachTriangleTriple_two_two_one, ENNReal.ofNat_lt_top⟩

theorem isBanachTriangleTriple_two_top_two : IsBanachTriangleTriple 2 ⊤ 2 :=
  ⟨isHolderTriple_two_top_two, by norm_num, ENNReal.ofNat_lt_top, ENNReal.one_lt_top,
    by norm_num, ENNReal.ofNat_lt_top⟩

theorem not_isOpenBanachTriangleTriple_two_top_two : ¬ IsOpenBanachTriangleTriple 2 ⊤ 2 :=
  fun h ↦ lt_irrefl ⊤ h.2

theorem not_isBanachTriangleTriple_one_one_one : ¬ IsBanachTriangleTriple 1 1 1 :=
  fun h ↦ not_isHolderTriple_one_one_one h.1

theorem mem_banachTriangleOmega_third :
    ((1 / 3 : ℝ), (1 / 3 : ℝ), (1 / 3 : ℝ)) ∈ banachTriangleOmega := by
  rw [mem_banachTriangleOmega_iff]; norm_num

theorem mem_banachTriangleOmega_half_half_zero :
    ((1 / 2 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∈ banachTriangleOmega := by
  rw [mem_banachTriangleOmega_iff]; norm_num

theorem mem_banachTriangleOmega_half_zero_half :
    ((1 / 2 : ℝ), (0 : ℝ), (1 / 2 : ℝ)) ∈ banachTriangleOmega := by
  rw [mem_banachTriangleOmega_iff]; norm_num

theorem banachTriangleOmega_nonempty : banachTriangleOmega.Nonempty :=
  ⟨(1 / 3, 1 / 3, 1 / 3), mem_banachTriangleOmega_third⟩

theorem not_mem_banachTriangleOmega_vertex_A :
    ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ∉ banachTriangleOmega := by
  rw [mem_banachTriangleOmega_iff]; norm_num

end BanachTriangleAndExponents

section BHTBoundedness

open scoped ENNReal NNReal

/-- Strong-type $L^p(\mathbb{R}) \times L^q(\mathbb{R}) \to L^r(\mathbb{R})$ boundedness of an
arbitrary bilinear operator $B$. -/
def IsBilinearOperatorBounded (B : (ℝ → ℂ) → (ℝ → ℂ) → ℝ → ℂ) (p q r : ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, ∀ f g : ℝ → ℂ, MemLp f p volume → MemLp g q volume →
    MemLp (B f g) r volume ∧
      eLpNorm (B f g) r volume ≤ (C : ℝ≥0∞) * eLpNorm f p volume * eLpNorm g q volume

@[simp, grind =] lemma isBilinearOperatorBounded_iff
    {B : (ℝ → ℂ) → (ℝ → ℂ) → ℝ → ℂ} {p q r : ℝ≥0∞} :
    IsBilinearOperatorBounded B p q r ↔
      ∃ C : ℝ≥0, ∀ f g : ℝ → ℂ, MemLp f p volume → MemLp g q volume →
        MemLp (B f g) r volume ∧
          eLpNorm (B f g) r volume ≤
            (C : ℝ≥0∞) * eLpNorm f p volume * eLpNorm g q volume := Iff.rfl

theorem isBilinearOperatorBounded_zero (p q r : ℝ≥0∞) :
    IsBilinearOperatorBounded (fun _ _ _ ↦ 0) p q r :=
  ⟨0, fun _ _ _ _ ↦ ⟨MemLp.zero, by simp⟩⟩

/-- Strong-type $L^p(\mathbb{R}) \times L^q(\mathbb{R}) \to L^r(\mathbb{R})$ boundedness of the
bilinear Hilbert transform $H_\Gamma$ along $\Gamma(t) = (t, -\gamma(t))$. -/
def IsBHTBounded (γ : ℝ → ℝ) (p q r : ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, ∀ f g : ℝ → ℂ,
    MemLp f p volume → MemLp g q volume →
    MemLp (bilinearHilbertTransform γ f g) r volume ∧
      eLpNorm (bilinearHilbertTransform γ f g) r volume ≤
        (C : ℝ≥0∞) * eLpNorm f p volume * eLpNorm g q volume

@[simp, grind =] lemma isBHTBounded_iff {γ : ℝ → ℝ} {p q r : ℝ≥0∞} :
    IsBHTBounded γ p q r ↔
      ∃ C : ℝ≥0, ∀ f g : ℝ → ℂ,
        MemLp f p volume → MemLp g q volume →
        MemLp (bilinearHilbertTransform γ f g) r volume ∧
          eLpNorm (bilinearHilbertTransform γ f g) r volume ≤
            (C : ℝ≥0∞) * eLpNorm f p volume * eLpNorm g q volume := Iff.rfl

@[grind =] lemma isBilinearOperatorBounded_bilinearHilbertTransform_iff
    {γ : ℝ → ℝ} {p q r : ℝ≥0∞} :
    IsBilinearOperatorBounded (bilinearHilbertTransform γ) p q r ↔ IsBHTBounded γ p q r := Iff.rfl

/-- Strong-type $L^p(\mathbb{R}) \times L^q(\mathbb{R}) \to L^r(\mathbb{R})$ boundedness of
$H_\Gamma$ restricted to Schwartz inputs $\mathcal{S}(\mathbb{R}) \times \mathcal{S}(\mathbb{R})$.
-/
def IsBHTBoundedOnSchwartz (γ : ℝ → ℝ) (p q r : ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, ∀ f g : SchwartzMap ℝ ℂ,
    MemLp (bilinearHilbertTransform γ f g) r volume ∧
      eLpNorm (bilinearHilbertTransform γ f g) r volume ≤
        (C : ℝ≥0∞) * eLpNorm f p volume * eLpNorm g q volume

@[simp, grind =] lemma isBHTBoundedOnSchwartz_iff {γ : ℝ → ℝ} {p q r : ℝ≥0∞} :
    IsBHTBoundedOnSchwartz γ p q r ↔
      ∃ C : ℝ≥0, ∀ f g : SchwartzMap ℝ ℂ,
        MemLp (bilinearHilbertTransform γ f g) r volume ∧
          eLpNorm (bilinearHilbertTransform γ f g) r volume ≤
            (C : ℝ≥0∞) * eLpNorm f p volume * eLpNorm g q volume := Iff.rfl

theorem isBHTBoundedOnSchwartz_of_isBHTBounded {γ : ℝ → ℝ} {p q r : ℝ≥0∞}
    (h : IsBHTBounded γ p q r) : IsBHTBoundedOnSchwartz γ p q r := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun f g ↦ hC f g (f.memLp p volume) (g.memLp q volume)⟩

/-- Boundedness of the dual trilinear form $\Lambda_\Gamma(f, g, h)$ on
$L^p(\mathbb{R}) \times L^q(\mathbb{R}) \times L^{r'}(\mathbb{R})$. -/
def IsBHTTrilinearBounded (γ : ℝ → ℝ) (p q r' : ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, ∀ f g h : ℝ → ℂ,
    MemLp f p volume → MemLp g q volume → MemLp h r' volume →
    (‖bhtTrilinearForm γ f g h‖₊ : ℝ≥0∞) ≤
      (C : ℝ≥0∞) * eLpNorm f p volume * eLpNorm g q volume * eLpNorm h r' volume

@[simp, grind =] lemma isBHTTrilinearBounded_iff {γ : ℝ → ℝ} {p q r' : ℝ≥0∞} :
    IsBHTTrilinearBounded γ p q r' ↔
      ∃ C : ℝ≥0, ∀ f g h : ℝ → ℂ,
        MemLp f p volume → MemLp g q volume → MemLp h r' volume →
        (‖bhtTrilinearForm γ f g h‖₊ : ℝ≥0∞) ≤
          (C : ℝ≥0∞) * eLpNorm f p volume * eLpNorm g q volume * eLpNorm h r' volume := Iff.rfl

private lemma isBHTBounded_add_const_of {γ : ℝ → ℝ} {c : ℝ} {p q r : ℝ≥0∞}
    (h : IsBHTBounded γ p q r) : IsBHTBounded (fun t ↦ γ t + c) p q r := by
  rcases h with ⟨C, hC⟩
  refine ⟨C, fun f g hf hg ↦ ?_⟩
  have hg_shift : MemLp (fun y ↦ g (y + c)) q volume :=
    hg.comp_measurePreserving (measurePreserving_add_right volume c)
  have hnorm_eq : eLpNorm (fun y ↦ g (y + c)) q volume = eLpNorm g q volume :=
    eLpNorm_comp_measurePreserving hg.aestronglyMeasurable
      (measurePreserving_add_right volume c)
  have hbht : bilinearHilbertTransform (fun t ↦ γ t + c) f g =
      bilinearHilbertTransform γ f (fun y ↦ g (y + c)) := by
    ext x; exact bilinearHilbertTransform_add_const γ c f g x
  rw [hbht, ← hnorm_eq]
  exact hC f (fun y ↦ g (y + c)) hf hg_shift

/-- Shifting $\gamma$ by a real constant $c$ preserves $L^p \times L^q \to L^r$ boundedness of
$H_\Gamma$, since translation by $c$ is an isometry on $L^q(\mathbb{R})$. -/
theorem isBHTBounded_add_const_iff (γ : ℝ → ℝ) (c : ℝ) (p q r : ℝ≥0∞) :
    IsBHTBounded (fun t ↦ γ t + c) p q r ↔ IsBHTBounded γ p q r := by
  refine ⟨fun h ↦ ?_, isBHTBounded_add_const_of⟩
  have h' := isBHTBounded_add_const_of (c := -c) h
  simpa only [add_neg_cancel_right] using h'

private lemma isBHTBoundedOnSchwartz_add_const_of {γ : ℝ → ℝ} {c : ℝ} {p q r : ℝ≥0∞}
    (h : IsBHTBoundedOnSchwartz γ p q r) :
    IsBHTBoundedOnSchwartz (fun t ↦ γ t + c) p q r := by
  rcases h with ⟨C, hC⟩
  refine ⟨C, fun f g ↦ ?_⟩
  let gc : SchwartzMap ℝ ℂ := g.compSubConstCLM ℂ (-c)
  have hgc_eq : (gc : ℝ → ℂ) = fun y ↦ g (y + c) := by
    ext y; simp [gc, sub_neg_eq_add]
  have hnorm_eq : eLpNorm (gc : ℝ → ℂ) q volume = eLpNorm (g : ℝ → ℂ) q volume := by
    rw [hgc_eq]
    exact eLpNorm_comp_measurePreserving (g.memLp q volume).aestronglyMeasurable
      (measurePreserving_add_right volume c)
  have hbht : bilinearHilbertTransform (fun t ↦ γ t + c) f g =
      bilinearHilbertTransform γ f gc := by
    ext x; rw [bilinearHilbertTransform_add_const, hgc_eq]
  rw [hbht, ← hnorm_eq]
  exact hC f gc

/-- Shifting $\gamma$ by a real constant $c$ preserves Schwartz-restricted boundedness of
$H_\Gamma$. -/
theorem isBHTBoundedOnSchwartz_add_const_iff (γ : ℝ → ℝ) (c : ℝ) (p q r : ℝ≥0∞) :
    IsBHTBoundedOnSchwartz (fun t ↦ γ t + c) p q r ↔ IsBHTBoundedOnSchwartz γ p q r := by
  refine ⟨fun h ↦ ?_, isBHTBoundedOnSchwartz_add_const_of⟩
  have h' := isBHTBoundedOnSchwartz_add_const_of (c := -c) h
  simpa only [add_neg_cancel_right] using h'

private lemma isBHTTrilinearBounded_add_const_of {γ : ℝ → ℝ} {c : ℝ} {p q r' : ℝ≥0∞}
    (h : IsBHTTrilinearBounded γ p q r') :
    IsBHTTrilinearBounded (fun t ↦ γ t + c) p q r' := by
  rcases h with ⟨C, hC⟩
  refine ⟨C, fun f g h hf hg hh ↦ ?_⟩
  have hg_shift : MemLp (fun y ↦ g (y + c)) q volume :=
    hg.comp_measurePreserving (measurePreserving_add_right volume c)
  have hnorm_eq : eLpNorm (fun y ↦ g (y + c)) q volume = eLpNorm g q volume :=
    eLpNorm_comp_measurePreserving hg.aestronglyMeasurable
      (measurePreserving_add_right volume c)
  rw [bhtTrilinearForm_add_const, ← hnorm_eq]
  exact hC f (fun y ↦ g (y + c)) h hf hg_shift hh

/-- Shifting $\gamma$ by a real constant $c$ preserves $L^p \times L^q \times L^{r'}$ boundedness
of $\Lambda_\Gamma$. -/
theorem isBHTTrilinearBounded_add_const_iff (γ : ℝ → ℝ) (c : ℝ) (p q r' : ℝ≥0∞) :
    IsBHTTrilinearBounded (fun t ↦ γ t + c) p q r' ↔ IsBHTTrilinearBounded γ p q r' := by
  refine ⟨fun h ↦ ?_, isBHTTrilinearBounded_add_const_of⟩
  have h' := isBHTTrilinearBounded_add_const_of (c := -c) h
  simpa only [add_neg_cancel_right] using h'

/-- By Hölder's inequality for conjugate exponents `[ENNReal.HolderConjugate r r']`, strong-type
$L^p \times L^q \to L^r$ boundedness of $H_\Gamma$ implies $L^p \times L^q \times L^{r'}$
boundedness of $\Lambda_\Gamma$. -/
theorem IsBHTBounded.isBHTTrilinearBounded_of_holderConjugate {γ : ℝ → ℝ}
    {p q r r' : ℝ≥0∞} [ENNReal.HolderConjugate r r'] (hb : IsBHTBounded γ p q r) :
    IsBHTTrilinearBounded γ p q r' := by
  rcases hb with ⟨C, hC⟩
  refine ⟨C, fun f g h hf hg hh ↦ ?_⟩
  obtain ⟨hF, hF_bound⟩ := hC f g hf hg
  have hFh : MemLp (bilinearHilbertTransform γ f g • h) 1 volume := hF.smul hh
  have h1 : (‖bhtTrilinearForm γ f g h‖₊ : ℝ≥0∞) ≤
      eLpNorm (bilinearHilbertTransform γ f g • h) 1 volume := by
    rw [bhtTrilinearForm_def, eLpNorm_one_eq_lintegral_eNorm hFh.aestronglyMeasurable]
    exact eNorm_integral_le_lintegral_eNorm
      (fun x : ℝ ↦ bilinearHilbertTransform γ f g x * h x)
  have h2 : eLpNorm (bilinearHilbertTransform γ f g • h) 1 volume ≤
      eLpNorm (bilinearHilbertTransform γ f g) r volume * eLpNorm h r' volume :=
    eLpNorm_smul_le_mul_eLpNorm_of_pos zero_lt_one
  exact h1.trans (h2.trans (by gcongr))

/-- By Hölder's inequality for conjugate exponents $\frac{1}{r} + \frac{1}{r'} = 1$, strong-type
$L^p \times L^q \to L^r$ boundedness of $H_\Gamma$ implies $L^p \times L^q \times L^{r'}$
boundedness of $\Lambda_\Gamma$. -/
theorem IsBHTBounded.isBHTTrilinearBounded {γ : ℝ → ℝ} {p q r r' : ℝ≥0∞}
    (hb : IsBHTBounded γ p q r) (hconj : 1 / r + 1 / r' = 1) :
    IsBHTTrilinearBounded γ p q r' :=
  @IsBHTBounded.isBHTTrilinearBounded_of_holderConjugate γ p q r r'
    ⟨by simpa only [one_div, inv_one] using hconj⟩ hb

end BHTBoundedness

section LrDuality

open Set
open scoped ENNReal NNReal

private lemma memLp_all_of_bounded_indicator {S : Set ℝ} (hS : MeasurableSet S)
    (hS_fin : volume S < ⊤) {g : ℝ → ℂ} (hg : StronglyMeasurable g) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ x ∈ S, ‖g x‖ ≤ C) : ∀ s : ℝ≥0∞, MemLp (S.indicator g) s volume := fun s ↦ by
  refine (memLp_indicator_const s hS.nullMeasurableSet (C : ℂ) (Or.inr hS_fin.ne)).mono
    (hg.indicator hS).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ S
  · simpa only [indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC] using
      hbd x hx
  · simp [indicator_of_notMem hx]

private noncomputable def complexSign (z : ℂ) : ℂ := if z = 0 then 0 else ((‖z‖ : ℝ) : ℂ) / z

private lemma mul_complexSign (z : ℂ) : z * complexSign z = ((‖z‖ : ℝ) : ℂ) := by
  by_cases hz : z = 0
  · simp [complexSign, hz]
  · simp only [complexSign, hz, ↓reduceIte, mul_div_cancel₀ _ hz]

private lemma norm_complexSign_le_one (z : ℂ) : ‖complexSign z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [complexSign, hz]
  · simp only [complexSign, hz, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz), le_rfl]

private lemma norm_complexSign_of_ne_zero {z : ℂ} (hz : z ≠ 0) : ‖complexSign z‖ = 1 := by
  simp only [complexSign, hz, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz)]

private lemma measurable_complexSign : Measurable complexSign :=
  Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    ((Complex.continuous_ofReal.measurable.comp continuous_norm.measurable).div measurable_id)

private lemma one_lt_conj_of_one_lt_real {p p' : ℝ} (hp : 1 < p) (hconj : 1 / p + 1 / p' = 1) :
    1 < p' := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have h1p_pos : 0 < 1 / p := div_pos one_pos hp_pos
  have h1p_lt : 1 / p < 1 := (div_lt_one hp_pos).mpr hp
  have h1p'_pos : 0 < 1 / p' := by linarith
  have hp'_pos : 0 < p' := one_div_pos.mp h1p'_pos
  exact (div_lt_one hp'_pos).mp (by linarith)

/-- Unconditional $L^r$ duality on $\mathbb{R}$ for all $1 \le r < \infty$ (covering both
$r = 1, r' = \infty$ and $1 < r < \infty, 1 < r' < \infty$): if $u$ is a.e. strongly measurable and
$\|\int u h\|_e \le M \|h\|_{r'}$ for all test functions $h \in \bigcap_s L^s(\mathbb{R})$ with
$M < \infty$, then $u \in L^r(\mathbb{R})$ and $\|u\|_r \le M$. -/
theorem eLpNorm_le_of_forall_enorm_integral_mul_le {u : ℝ → ℂ} {r r' M : ℝ≥0∞}
    (hr1 : 1 ≤ r) (hrt : r ≠ ⊤) (hrr' : 1 / r + 1 / r' = 1) (hM : M ≠ ⊤)
    (hu : AEStronglyMeasurable u volume)
    (hdual : ∀ h : ℝ → ℂ, (∀ s : ℝ≥0∞, MemLp h s volume) →
      ‖∫ x : ℝ, u x * h x‖ₑ ≤ M * eLpNorm h r' volume) :
    MemLp u r volume ∧ eLpNorm u r volume ≤ M := by
  set v : ℝ → ℂ := hu.mk u
  have hv : StronglyMeasurable v := hu.stronglyMeasurable_mk
  have huv : u =ᵐ[volume] v := hu.ae_eq_mk
  have hdual_v : ∀ h : ℝ → ℂ, (∀ s : ℝ≥0∞, MemLp h s volume) →
      ‖∫ x : ℝ, v x * h x‖ₑ ≤ M * eLpNorm h r' volume := fun h hh ↦ by
    have heq : (∫ x : ℝ, u x * h x) = ∫ x : ℝ, v x * h x :=
      integral_congr_ae (huv.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [← heq]; exact hdual h hh
  let A : ℕ → Set ℝ := fun n ↦ {x : ℝ | ‖v x‖ ≤ n} ∩ Icc (-(n : ℝ)) n
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦
    (measurableSet_le hv.norm.measurable measurable_const).inter measurableSet_Icc
  have hA_fin : ∀ n : ℕ, volume (A n) < ⊤ := fun n ↦
    (measure_mono inter_subset_right).trans_lt measure_Icc_lt_top
  have hA_mono : Monotone A := fun m n hmn x ⟨hx1, hx2, hx3⟩ ↦ by
    have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    exact ⟨le_trans hx1 hmn', by linarith, by linarith⟩
  have hA_cover : ∀ x : ℝ, ∃ n : ℕ, x ∈ A n := fun x ↦ by
    obtain ⟨n, hn⟩ := exists_nat_ge (max ‖v x‖ |x|)
    exact ⟨n, (le_max_left _ _).trans hn, by linarith [(le_max_right _ _).trans hn, neg_abs_le x],
      by linarith [(le_max_right _ _).trans hn, le_abs_self x]⟩
  suffices hbd : eLpNorm v r volume ≤ M by
    have hu_bd : eLpNorm u r volume ≤ M := by rwa [eLpNorm_congr_ae huv]
    exact ⟨hu_bd.trans_lt (lt_top_iff_ne_top.mpr hM), hu_bd⟩
  by_cases hr_eq : r = 1
  · subst hr_eq
    have hr'_top : r' = ⊤ := by
      have h1 : (1 : ℝ≥0∞) + r'⁻¹ = 1 := by simpa only [one_div, inv_one] using hrr'
      exact ENNReal.inv_eq_zero.mp <|
        (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using h1)
    subst hr'_top
    have hstep : ∀ n : ℕ, ∫⁻ x : ℝ, (A n).indicator (fun x ↦ ‖v x‖ₑ) x ∂volume ≤ M := fun n ↦ by
      let hn : ℝ → ℂ := (A n).indicator (fun x ↦ complexSign (v x))
      have hhn_mem : ∀ s : ℝ≥0∞, MemLp hn s volume :=
        memLp_all_of_bounded_indicator (hA_meas n) (hA_fin n)
          (measurable_complexSign.comp hv.measurable).stronglyMeasurable zero_le_one
          (fun x _ ↦ norm_complexSign_le_one (v x))
      have hhn_top : eLpNorm hn ⊤ volume ≤ 1 := by
        rw [eLpNorm_exponent_top (hhn_mem ⊤).aestronglyMeasurable]
        refine (eLpNormEssSup_le_of_ae_bound (C := 1)
          (Filter.Eventually.of_forall fun x ↦ ?_)).trans_eq ENNReal.ofReal_one
        by_cases hx : x ∈ A n
        · simpa only [hn, indicator_of_mem hx] using norm_complexSign_le_one (v x)
        · simp [hn, indicator_of_notMem hx]
      have hprod : (fun x : ℝ ↦ v x * hn x) =
          fun x : ℝ ↦ Complex.ofRealCLM ((A n).indicator (fun x ↦ ‖v x‖) x) := funext fun x ↦ by
        by_cases hx : x ∈ A n
        · simp only [hn, indicator_of_mem hx, mul_complexSign, Complex.ofRealCLM_apply]
        · simp [hn, indicator_of_notMem hx]
      have hint_real : Integrable ((A n).indicator (fun x ↦ ‖v x‖)) volume :=
        (memLp_one_iff_integrable.mp (memLp_all_of_bounded_indicator (hA_meas n) (hA_fin n)
          hv (Nat.cast_nonneg n) (fun x hx ↦ hx.1) 1)).norm.congr
          (Filter.Eventually.of_forall fun x ↦ by by_cases hx : x ∈ A n <;> simp [hx])
      have h_eq : ‖∫ x : ℝ, v x * hn x‖ₑ =
          ∫⁻ x : ℝ, (A n).indicator (fun x ↦ ‖v x‖ₑ) x ∂volume := by
        rw [hprod, Complex.ofRealCLM.integral_comp_comm hint_real, Complex.ofRealCLM_apply,
          eNorm_eq_nnNorm, Complex.nnNorm_real, Real.nnNorm_of_nonneg
          (integral_nonneg fun x ↦ indicator_nonneg (fun _ _ ↦ norm_nonneg _) x),
          ← ENNReal.ofReal_eq_coe_nnreal,
          ofReal_integral_eq_lintegral_ofReal hint_real
            (Filter.Eventually.of_forall fun x ↦ indicator_nonneg (fun _ _ ↦ norm_nonneg _) x)]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ A n
        · simp [hx, ofReal_norm]
        · simp [hx]
      calc ∫⁻ x : ℝ, (A n).indicator (fun x ↦ ‖v x‖ₑ) x ∂volume
          = ‖∫ x : ℝ, v x * hn x‖ₑ := h_eq.symm
        _ ≤ M * eLpNorm hn ⊤ volume := hdual_v hn hhn_mem
        _ ≤ M * 1 := mul_le_mul_right hhn_top M
        _ = M := mul_one M
    rw [eLpNorm_one_eq_lintegral_eNorm hv.aestronglyMeasurable]
    have hsup : (fun x : ℝ ↦ ‖v x‖ₑ) = fun x : ℝ ↦ ⨆ n : ℕ, (A n).indicator (fun x ↦ ‖v x‖ₑ) x :=
      funext fun x ↦ le_antisymm
        (let ⟨n, hn⟩ := hA_cover x; le_iSup_of_le n (by simp [hn]))
        (iSup_le fun n ↦ by by_cases hx : x ∈ A n <;> simp [hx])
    rw [hsup, lintegral_iSup (fun n ↦ hv.eNorm.indicator (hA_meas n))
      (fun m n hmn x ↦ indicator_le_indicator_of_subset (hA_mono hmn) (fun _ ↦ bot_le) x)]
    exact iSup_le hstep
  · have hr_gt1 : 1 < r := lt_of_le_of_ne hr1 (Ne.symm hr_eq)
    have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
    set p : ℝ := r.toReal
    have hp : 1 < p := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hrt hr_gt1
    have hp_pos : 0 < p := zero_lt_one.trans hp
    have hr'_ne_top : r' ≠ ⊤ := fun h ↦ by
      subst h; simp only [one_div, ENNReal.inv_top, add_zero] at hrr'
      exact hr_eq (ENNReal.inv_eq_one.mp hrr')
    have hr'_ne_zero : r' ≠ 0 := fun h ↦ by
      subst h; simp only [one_div, ENNReal.inv_zero, add_top] at hrr'
      exact ENNReal.top_ne_one hrr'
    set p' : ℝ := r'.toReal
    have hconj : 1 / p + 1 / p' = 1 := by
      have h1 := congrArg ENNReal.toReal hrr'
      simpa only [ENNReal.toReal_add (ENNReal.div_ne_top ENNReal.one_ne_top hr_pos.ne')
        (ENNReal.div_ne_top ENNReal.one_ne_top hr'_ne_zero),
        ENNReal.toReal_div, ENNReal.toReal_one] using h1
    have hp' : 1 < p' := one_lt_conj_of_one_lt_real hp hconj
    have hp'_pos : 0 < p' := zero_lt_one.trans hp'
    have hmul_exp : (p - 1) * p' = p := by
      have h1 : 1 / p' = (p - 1) / p := by rw [sub_div, div_self hp_pos.ne']; linarith
      have := congrArg (· * (p * p')) h1
      field_simp [hp_pos.ne', hp'_pos.ne'] at this; linarith
    have hstep : ∀ n : ℕ,
        ∫⁻ x : ℝ, (A n).indicator (fun x ↦ ‖v x‖ₑ ^ p) x ∂volume ≤ M ^ p := fun n ↦ by
      let hn : ℝ → ℂ :=
        (A n).indicator (fun x ↦ (((‖v x‖ ^ (p - 1) : ℝ) : ℂ) * complexSign (v x)))
      have hhn_sm : StronglyMeasurable
          (fun x : ℝ ↦ (((‖v x‖ ^ (p - 1) : ℝ) : ℂ) * complexSign (v x))) :=
        ((Complex.continuous_ofReal.measurable.comp
          (hv.norm.measurable.pow_const (p - 1))).mul
          (measurable_complexSign.comp hv.measurable)).stronglyMeasurable
      have hhn_mem : ∀ s : ℝ≥0∞, MemLp hn s volume :=
        memLp_all_of_bounded_indicator (hA_meas n) (hA_fin n) hhn_sm
          (Real.rpow_nonneg (Nat.cast_nonneg n) (p - 1)) fun x hx ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            calc ‖v x‖ ^ (p - 1) * ‖complexSign (v x)‖
                ≤ ‖v x‖ ^ (p - 1) * 1 := mul_le_mul_of_nonneg_left (norm_complexSign_le_one _)
                  (Real.rpow_nonneg (norm_nonneg _) _)
              _ = ‖v x‖ ^ (p - 1) := mul_one _
              _ ≤ (n : ℝ) ^ (p - 1) := Real.rpow_le_rpow (norm_nonneg _) hx.1 (by linarith)
      have hprod : (fun x : ℝ ↦ v x * hn x) =
          fun x : ℝ ↦ Complex.ofRealCLM ((A n).indicator (fun x ↦ ‖v x‖ ^ p) x) :=
        funext fun x ↦ by
          by_cases hx : x ∈ A n
          · simp only [hn, indicator_of_mem hx, Complex.ofRealCLM_apply]
            by_cases hvx : v x = 0
            · simp [hvx, Real.zero_rpow hp_pos.ne']
            · calc v x * ((((‖v x‖ ^ (p - 1) : ℝ) : ℂ) * complexSign (v x)))
                  = (((‖v x‖ ^ (p - 1) : ℝ) : ℂ) * (v x * complexSign (v x))) := by ring
                _ = (((‖v x‖ ^ (p - 1) * ‖v x‖ : ℝ) : ℂ)) := by
                    rw [mul_complexSign]; push_cast; rfl
                _ = ((‖v x‖ ^ p : ℝ) : ℂ) := by
                    congr 1; rw [Real.rpow_sub_one (norm_ne_zero_iff.mpr hvx),
                      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hvx)]
          · simp [hn, indicator_of_notMem hx]
      have hnorm_pow : ∀ x : ℝ, ‖hn x‖ₑ ^ p' = (A n).indicator (fun x ↦ ‖v x‖ₑ ^ p) x := fun x ↦ by
        by_cases hx : x ∈ A n
        · simp only [hn, indicator_of_mem hx]
          by_cases hvx : v x = 0
          · simp [hvx, complexSign, ENNReal.zero_rpow_of_pos hp'_pos,
              ENNReal.zero_rpow_of_pos hp_pos]
          · have h1 : ‖(((‖v x‖ ^ (p - 1) : ℝ) : ℂ) * complexSign (v x))‖ = ‖v x‖ ^ (p - 1) := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
                norm_complexSign_of_ne_zero hvx, mul_one]
            rw [← ofReal_norm, h1, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
                (by linarith : 0 ≤ p - 1), ← ENNReal.rpow_mul, hmul_exp, ofReal_norm]
        · simp [hn, indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hp'_pos]
      set I : ℝ≥0∞ := ∫⁻ x : ℝ, (A n).indicator (fun x ↦ ‖v x‖ₑ ^ p) x ∂volume
      have hI_fin : I < ⊤ := by
        calc I ≤ ∫⁻ x : ℝ, (A n).indicator (fun _ ↦ ENNReal.ofReal ((n : ℝ) ^ p)) x ∂volume := by
              refine lintegral_mono fun x ↦ ?_
              by_cases hx : x ∈ A n
              · simp only [indicator_of_mem hx, ← ofReal_norm]
                rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
                exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hx.1 hp_pos.le)
              · simp [hx]
          _ = ENNReal.ofReal ((n : ℝ) ^ p) * volume (A n) := lintegral_indicator_const (hA_meas n) _
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hA_fin n)
      have hint_real : Integrable ((A n).indicator (fun x ↦ ‖v x‖ ^ p)) volume := by
        have hmem1 := memLp_all_of_bounded_indicator (hA_meas n) (hA_fin n)
          (Complex.continuous_ofReal.measurable.comp
            (hv.norm.measurable.pow_const p)).stronglyMeasurable
          (Real.rpow_nonneg (Nat.cast_nonneg n) p) (fun x hx ↦ by
            dsimp only [Function.comp_apply]
            rw [Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            exact Real.rpow_le_rpow (norm_nonneg _) hx.1 hp_pos.le) 1
        refine (memLp_one_iff_integrable.mp hmem1).norm.congr
          (Filter.Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ A n
        · simp [hx, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        · simp [hx]
      have hLHS : ‖∫ x : ℝ, v x * hn x‖ₑ = I := by
        have hnn : ∀ x : ℝ, 0 ≤ (A n).indicator (fun x ↦ ‖v x‖ ^ p) x := fun x ↦
          indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) x
        rw [hprod, Complex.ofRealCLM.integral_comp_comm hint_real, Complex.ofRealCLM_apply,
          eNorm_eq_nnNorm, Complex.nnNorm_real,
          Real.nnNorm_of_nonneg (integral_nonneg hnn), ← ENNReal.ofReal_eq_coe_nnreal,
          ofReal_integral_eq_lintegral_ofReal hint_real (Filter.Eventually.of_forall hnn)]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ A n
        · simp only [indicator_of_mem hx, ← ofReal_norm,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
        · simp [hx]
      have hRHS : eLpNorm hn r' volume = I ^ (1 / p') := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr'_ne_zero hr'_ne_top
          (hhn_mem r').aestronglyMeasurable]
        simp only [p', one_div]
        congr 1; exact lintegral_congr hnorm_pow
      have hI_le : I ≤ M * I ^ (1 / p') :=
        calc I = ‖∫ x : ℝ, v x * hn x‖ₑ := hLHS.symm
          _ ≤ M * eLpNorm hn r' volume := hdual_v hn hhn_mem
          _ = M * I ^ (1 / p') := by rw [hRHS]
      have hI_rpow_le : I ^ (1 / p) ≤ M := by
        by_cases hI0 : I = 0
        · rw [hI0, ENNReal.zero_rpow_of_pos (div_pos zero_lt_one hp_pos)]; exact bot_le
        · have hsplit : I = I ^ (1 / p) * I ^ (1 / p') := by
            rw [← ENNReal.rpow_add _ _ hI0 hI_fin.ne, hconj, ENNReal.rpow_one]
          have hIp'_ne0 : I ^ (1 / p') ≠ 0 :=
            (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hI0) hI_fin.ne).ne'
          have hIp'_net : I ^ (1 / p') ≠ ⊤ :=
            ENNReal.rpow_ne_top_of_nonneg (by positivity) hI_fin.ne
          calc I ^ (1 / p) = I ^ (1 / p) * (I ^ (1 / p') * (I ^ (1 / p'))⁻¹) := by
                rw [ENNReal.mul_inv_cancel hIp'_ne0 hIp'_net, mul_one]
            _ = I * (I ^ (1 / p'))⁻¹ := by rw [← mul_assoc, ← hsplit]
            _ ≤ (M * I ^ (1 / p')) * (I ^ (1 / p'))⁻¹ := mul_le_mul_left hI_le _
            _ = M := by rw [mul_assoc, ENNReal.mul_inv_cancel hIp'_ne0 hIp'_net, mul_one]
      calc I = (I ^ (1 / p)) ^ p := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
        _ ≤ M ^ p := ENNReal.rpow_le_rpow hI_rpow_le hp_pos.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_pos.ne' hrt hv.aestronglyMeasurable]
    have hsup : (fun x : ℝ ↦ ‖v x‖ₑ ^ p) =
        fun x : ℝ ↦ ⨆ n : ℕ, (A n).indicator (fun x ↦ ‖v x‖ₑ ^ p) x :=
      funext fun x ↦ le_antisymm
        (let ⟨n, hn⟩ := hA_cover x; le_iSup_of_le n (by simp [hn]))
        (iSup_le fun n ↦ by by_cases hx : x ∈ A n <;> simp [hx])
    have hlint_le : ∫⁻ x : ℝ, ‖v x‖ₑ ^ p ∂volume ≤ M ^ p := by
      rw [hsup, lintegral_iSup (fun n ↦ (hv.eNorm.pow_const p).indicator (hA_meas n))
        (fun m n hmn x ↦ indicator_le_indicator_of_subset (hA_mono hmn) (fun _ ↦ bot_le) x)]
      exact iSup_le hstep
    calc (∫⁻ x : ℝ, ‖v x‖ₑ ^ p ∂volume) ^ (1 / p)
        ≤ (M ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hlint_le (by positivity)
      _ = M := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

end LrDuality

end MeasureTheory
