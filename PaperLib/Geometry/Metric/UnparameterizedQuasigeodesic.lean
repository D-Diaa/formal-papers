module

public import PaperLib.Geometry.Metric.MorseStability

/-!
# Unparameterized Quasi-Geodesics, Coarse Asymptotics, and Threshold Cutoffs

Reusable tools of coarse metric geometry on arbitrary pseudometric spaces and index families:

1. **Coarse dominance, coarse equivalence, and multiplicative equivalence** (`Metric.CoarseLe`,
   `Metric.IsCoarseLe`, `Metric.CoarseEquiv`, `Metric.IsCoarseEquiv`,
   `Metric.MultiplicativeEquiv`, `Metric.IsMultiplicativeEquiv`), with explicit constants,
   $O(1)$-perturbation invariance, positive scaling, and bridges to `Asymptotics.IsBigO` and
   `Asymptotics.IsTheta`.
2. **Unparameterized quasi-geodesics** (`Metric.IsUnparameterizedQuasiGeodesic`,
   `Metric.IsUnparameterizedQuasiGeodesicRay`, `Metric.IsUnparameterizedQuasiGeodesicLine`),
   with reparameterization invariance and pushforward along `Metric.IsQuasiIsometricEmbedding`.
3. **Masur–Minsky threshold cutoff calculus** (`Metric.thresholdCutoff`, $\lfloor x \rfloor_A$),
   including sharp reverse-triangle and affine transfer bounds.
4. **Abstract reverse-triangle coarse monotonicity theorem** for finite `Finset` sums and infinite
   `Summable` `tsum` families under both Convention A ($K_1^{-1}(\Sigma - K_2)$) and Convention B
   ($K_1^{-1}\Sigma - K_2$), with sharpness witnesses demonstrating the exact $-2 K_3 K_2$ term.

## Main declarations

- `Metric.CoarseLe`, `Metric.IsCoarseLe`, `Metric.CoarseEquiv`, `Metric.IsCoarseEquiv`,
  `Metric.MultiplicativeEquiv`, `Metric.IsMultiplicativeEquiv`,
  `Metric.isCoarseEquiv_iff_isCoarseLe_and_isCoarseLe`, `Metric.coarseEquiv_of_abs_sub_le`,
  `Metric.isBigO_top_iff_exists_coarseLe_zero`, `Metric.isMultiplicativeEquiv_iff_isTheta_top`,
  `Metric.isCoarseLe_iff_isBigO_top_add_one`, `Metric.isCoarseEquiv_iff_isTheta_top_add_one`,
  `Metric.CoarseLe.isBigO_of_tendsto_atTop`, `Metric.CoarseEquiv.isTheta_of_tendsto_atTop`.
- `Metric.IsUnparameterizedQuasiGeodesic`, `Metric.IsUnparameterizedQuasiGeodesicRay`,
  `Metric.IsUnparameterizedQuasiGeodesicLine`,
  `Metric.IsQuasiGeodesic.isUnparameterizedQuasiGeodesic`,
  `Metric.IsUnparameterizedQuasiGeodesic.comp_isQuasiIsometricEmbedding`,
  `Metric.isUnparameterizedQuasiGeodesic_comp_iff_of_strictMonoOn`.
- `Metric.thresholdCutoff`, `Metric.thresholdCutoff_mono`, `Metric.thresholdCutoff_anti_left`,
  `Metric.thresholdCutoff_mul_pos`, `Metric.thresholdCutoff_half`,
  `Metric.thresholdCutoff_half_le_sub_half`,
  `Metric.half_mul_thresholdCutoff_two_mul_le_of_sub_le`,
  `Metric.half_mul_thresholdCutoff_le_of_affine`.
- `Metric.thresholdCutoff_sum_coarse_mono_conventionA`,
  `Metric.thresholdCutoff_sum_coarse_mono_conventionB`,
  `Metric.thresholdCutoff_tsum_coarse_mono_conventionA`,
  `Metric.thresholdCutoff_tsum_coarse_mono_conventionB`, `Metric.not_conventionA_with_naive_sub_K₂`.
-/

@[expose] public section

namespace Metric

open Filter Set

/-! ### Coarse Dominance, Coarse Equivalence, and Multiplicative Equivalence -/

section CoarseAsymptotics

variable {α : Type*}

/-- Quantitative coarse dominance: $K > 0$ and $f(x) \le K g(x) + C$ for all $x$. -/
def CoarseLe (K C : ℝ) (f g : α → ℝ) : Prop :=
  0 < K ∧ ∀ x, f x ≤ K * g x + C

/-- Qualitative coarse dominance: `Metric.CoarseLe K C f g` for some $K, C \in \mathbb{R}$. -/
def IsCoarseLe (f g : α → ℝ) : Prop :=
  ∃ K C, CoarseLe K C f g

/-- Quantitative coarse equivalence: $K > 0$ and $K^{-1} g(x) - C \le f(x) \le K g(x) + C$. -/
def CoarseEquiv (K C : ℝ) (f g : α → ℝ) : Prop :=
  0 < K ∧ ∀ x, K⁻¹ * g x - C ≤ f x ∧ f x ≤ K * g x + C

/-- Qualitative coarse equivalence: `Metric.CoarseEquiv K C f g` for some $K, C \in \mathbb{R}$. -/
def IsCoarseEquiv (f g : α → ℝ) : Prop :=
  ∃ K C, CoarseEquiv K C f g

/-- Quantitative multiplicative equivalence: $K > 0$ and $K^{-1} g(x) \le f(x) \le K g(x)$. -/
def MultiplicativeEquiv (K : ℝ) (f g : α → ℝ) : Prop :=
  0 < K ∧ ∀ x, K⁻¹ * g x ≤ f x ∧ f x ≤ K * g x

/-- Qualitative multiplicative equivalence: `Metric.MultiplicativeEquiv K f g` for some $K$. -/
def IsMultiplicativeEquiv (f g : α → ℝ) : Prop :=
  ∃ K, MultiplicativeEquiv K f g

variable {K K₁ K₂ C C₁ C₂ D : ℝ} {f f' g h : α → ℝ}

theorem coarseLe_def : CoarseLe K C f g = (0 < K ∧ ∀ x, f x ≤ K * g x + C) := rfl

theorem coarseLe_iff : CoarseLe K C f g ↔ 0 < K ∧ ∀ x, f x ≤ K * g x + C := Iff.rfl

theorem isCoarseLe_def : IsCoarseLe f g = ∃ K C, CoarseLe K C f g := rfl

theorem isCoarseLe_iff : IsCoarseLe f g ↔ ∃ K C, CoarseLe K C f g := Iff.rfl

theorem coarseEquiv_def :
    CoarseEquiv K C f g = (0 < K ∧ ∀ x, K⁻¹ * g x - C ≤ f x ∧ f x ≤ K * g x + C) := rfl

theorem coarseEquiv_iff :
    CoarseEquiv K C f g ↔ 0 < K ∧ ∀ x, K⁻¹ * g x - C ≤ f x ∧ f x ≤ K * g x + C := Iff.rfl

theorem isCoarseEquiv_def : IsCoarseEquiv f g = ∃ K C, CoarseEquiv K C f g := rfl

theorem isCoarseEquiv_iff : IsCoarseEquiv f g ↔ ∃ K C, CoarseEquiv K C f g := Iff.rfl

theorem multiplicativeEquiv_def :
    MultiplicativeEquiv K f g = (0 < K ∧ ∀ x, K⁻¹ * g x ≤ f x ∧ f x ≤ K * g x) := rfl

theorem multiplicativeEquiv_iff :
    MultiplicativeEquiv K f g ↔ 0 < K ∧ ∀ x, K⁻¹ * g x ≤ f x ∧ f x ≤ K * g x := Iff.rfl

theorem isMultiplicativeEquiv_def :
    IsMultiplicativeEquiv f g = ∃ K, MultiplicativeEquiv K f g := rfl

theorem isMultiplicativeEquiv_iff :
    IsMultiplicativeEquiv f g ↔ ∃ K, MultiplicativeEquiv K f g := Iff.rfl

/-- Positivity of the multiplicative constant in `Metric.CoarseLe`. -/
theorem CoarseLe.pos (h : CoarseLe K C f g) : 0 < K := h.1

/-- Pointwise bound extracted from `Metric.CoarseLe`. -/
theorem CoarseLe.le (h : CoarseLe K C f g) (x : α) : f x ≤ K * g x + C := h.2 x

/-- Promote `Metric.CoarseLe` to `Metric.IsCoarseLe`. -/
theorem CoarseLe.isCoarseLe (h : CoarseLe K C f g) : IsCoarseLe f g := ⟨K, C, h⟩

/-- Reflexivity of `Metric.CoarseLe` with constants $(1, 0)$. -/
theorem CoarseLe.refl (f : α → ℝ) : CoarseLe 1 0 f f :=
  ⟨zero_lt_one, fun x ↦ by rw [one_mul, add_zero]⟩

/-- Monotonicity of `Metric.CoarseLe` in the additive constant. -/
theorem CoarseLe.mono_add {C' : ℝ} (h : CoarseLe K C f g) (hC : C ≤ C') : CoarseLe K C' f g :=
  ⟨h.1, fun x ↦ (h.2 x).trans (by linarith)⟩

/-- Monotonicity of `Metric.CoarseLe` in both constants when $g \ge 0$. -/
theorem CoarseLe.mono {K' C' : ℝ} (h : CoarseLe K C f g) (hg : ∀ x, 0 ≤ g x)
    (hK : K ≤ K') (hC : C ≤ C') : CoarseLe K' C' f g :=
  ⟨h.1.trans_le hK, fun x ↦ (h.2 x).trans (add_le_add (mul_le_mul_of_nonneg_right hK (hg x)) hC)⟩

/-- Quantitative transitivity of `Metric.CoarseLe` with constants $(K_1 K_2, K_1 C_2 + C_1)$. -/
theorem CoarseLe.trans (h₁ : CoarseLe K₁ C₁ f g) (h₂ : CoarseLe K₂ C₂ g h) :
    CoarseLe (K₁ * K₂) (K₁ * C₂ + C₁) f h :=
  ⟨mul_pos h₁.1 h₂.1, fun x ↦ by
    have := mul_le_mul_of_nonneg_left (h₂.2 x) h₁.1.le; linarith [h₁.2 x]⟩

/-- Scaling both sides of `Metric.CoarseLe` by $c > 0$. -/
theorem CoarseLe.mul_left {c : ℝ} (hc : 0 < c) (h : CoarseLe K C f g) :
    CoarseLe K (c * C) (fun x ↦ c * f x) (fun x ↦ c * g x) :=
  ⟨h.1, fun x ↦ by have := mul_le_mul_of_nonneg_left (h.2 x) hc.le; linarith⟩

/-- Scaling the left side of `Metric.CoarseLe` by $c > 0$. -/
theorem CoarseLe.scale_left {c : ℝ} (hc : 0 < c) (h : CoarseLe K C f g) :
    CoarseLe (c * K) (c * C) (fun x ↦ c * f x) g :=
  ⟨mul_pos hc h.1, fun x ↦ by have := mul_le_mul_of_nonneg_left (h.2 x) hc.le; linarith⟩

/-- Scaling the right side of `Metric.CoarseLe` by $c > 0$. -/
theorem CoarseLe.scale_right {c : ℝ} (hc : 0 < c) (h : CoarseLe K C f g) :
    CoarseLe (K / c) C f (fun x ↦ c * g x) :=
  ⟨div_pos h.1 hc, fun x ↦ by
    rw [show K / c * (c * g x) = K * g x by field_simp [hc.ne']]; exact h.2 x⟩

/-- Reflexivity of `Metric.IsCoarseLe`. -/
theorem IsCoarseLe.refl (f : α → ℝ) : IsCoarseLe f f := (CoarseLe.refl f).isCoarseLe

/-- Transitivity of `Metric.IsCoarseLe`. -/
theorem IsCoarseLe.trans : IsCoarseLe f g → IsCoarseLe g h → IsCoarseLe f h
  | ⟨_, _, h₁⟩, ⟨_, _, h₂⟩ => (h₁.trans h₂).isCoarseLe

/-- Positive scaling of both sides in `Metric.IsCoarseLe`. -/
theorem IsCoarseLe.mul_left {c : ℝ} (hc : 0 < c) :
    IsCoarseLe f g → IsCoarseLe (fun x ↦ c * f x) (fun x ↦ c * g x)
  | ⟨_, _, h⟩ => (h.mul_left hc).isCoarseLe

/-- Positive scaling of the left side in `Metric.IsCoarseLe`. -/
theorem IsCoarseLe.scale_left {c : ℝ} (hc : 0 < c) :
    IsCoarseLe f g → IsCoarseLe (fun x ↦ c * f x) g
  | ⟨_, _, h⟩ => (h.scale_left hc).isCoarseLe

/-- Positive scaling of the right side in `Metric.IsCoarseLe`. -/
theorem IsCoarseLe.scale_right {c : ℝ} (hc : 0 < c) :
    IsCoarseLe f g → IsCoarseLe f (fun x ↦ c * g x)
  | ⟨_, _, h⟩ => (h.scale_right hc).isCoarseLe

/-- Positivity of the multiplicative constant in `Metric.CoarseEquiv`. -/
theorem CoarseEquiv.pos (h : CoarseEquiv K C f g) : 0 < K := h.1

/-- Pointwise lower bound of `Metric.CoarseEquiv`. -/
theorem CoarseEquiv.le_left (h : CoarseEquiv K C f g) (x : α) : K⁻¹ * g x - C ≤ f x := (h.2 x).1

/-- Pointwise upper bound of `Metric.CoarseEquiv`. -/
theorem CoarseEquiv.le_right (h : CoarseEquiv K C f g) (x : α) : f x ≤ K * g x + C := (h.2 x).2

/-- Promote `Metric.CoarseEquiv` to `Metric.IsCoarseEquiv`. -/
theorem CoarseEquiv.isCoarseEquiv (h : CoarseEquiv K C f g) : IsCoarseEquiv f g := ⟨K, C, h⟩

/-- Forward `Metric.CoarseLe` bound from `Metric.CoarseEquiv`. -/
theorem CoarseEquiv.toCoarseLe (h : CoarseEquiv K C f g) : CoarseLe K C f g :=
  ⟨h.1, fun x ↦ (h.2 x).2⟩

/-- Reverse `Metric.CoarseLe` bound from `Metric.CoarseEquiv`. -/
theorem CoarseEquiv.toCoarseLe_symm (h : CoarseEquiv K C f g) : CoarseLe K (K * C) g f :=
  ⟨h.1, fun x ↦ by
    have hm := mul_le_mul_of_nonneg_left (h.le_left x) h.1.le
    rw [mul_sub, mul_inv_cancel_left₀ h.1.ne'] at hm; linarith⟩

/-- Reflexivity of `Metric.CoarseEquiv` with constants $(1, 0)$. -/
theorem CoarseEquiv.refl (f : α → ℝ) : CoarseEquiv 1 0 f f :=
  ⟨zero_lt_one, fun x ↦ by simp⟩

/-- Monotonicity of `Metric.CoarseEquiv` in the additive constant. -/
theorem CoarseEquiv.mono_add {C' : ℝ} (h : CoarseEquiv K C f g) (hC : C ≤ C') :
    CoarseEquiv K C' f g :=
  ⟨h.1, fun x ↦ ⟨by linarith [h.le_left x], by linarith [h.le_right x]⟩⟩

/-- Monotonicity of `Metric.CoarseEquiv` in both constants when $g \ge 0$. -/
theorem CoarseEquiv.mono {K' C' : ℝ} (h : CoarseEquiv K C f g) (hg : ∀ x, 0 ≤ g x)
    (hK : K ≤ K') (hC : C ≤ C') : CoarseEquiv K' C' f g :=
  ⟨h.1.trans_le hK, fun x ↦
    ⟨by linarith [h.le_left x, mul_le_mul_of_nonneg_right (inv_anti₀ h.1 hK) (hg x)],
     by linarith [h.le_right x, mul_le_mul_of_nonneg_right hK (hg x)]⟩⟩

/-- Unconditional symmetry of `Metric.CoarseEquiv` with constant $\max(K C, K^{-1} C)$. -/
theorem CoarseEquiv.symm_max (h : CoarseEquiv K C f g) :
    CoarseEquiv K (max (K * C) (K⁻¹ * C)) g f :=
  ⟨h.1, fun x ↦ ⟨by
      have hm := mul_le_mul_of_nonneg_left (h.le_right x) (inv_nonneg.mpr h.1.le)
      rw [mul_add, inv_mul_cancel_left₀ h.1.ne'] at hm
      linarith [le_max_right (K * C) (K⁻¹ * C)],
    by
      have hm := mul_le_mul_of_nonneg_left (h.le_left x) h.1.le
      rw [mul_sub, mul_inv_cancel_left₀ h.1.ne'] at hm
      linarith [le_max_left (K * C) (K⁻¹ * C)]⟩⟩

/-- Quantitative symmetry of `Metric.CoarseEquiv` for $1 \le K$ and $0 \le C$ (constant $K C$). -/
theorem CoarseEquiv.symm (h : CoarseEquiv K C f g) (hK : 1 ≤ K) (hC : 0 ≤ C) :
    CoarseEquiv K (K * C) g f := by
  have hmax : max (K * C) (K⁻¹ * C) = K * C :=
    max_eq_left (mul_le_mul_of_nonneg_right ((inv_le_one_of_one_le₀ hK).trans hK) hC)
  simpa only [hmax] using h.symm_max

/-- Unconditional quantitative transitivity of `Metric.CoarseEquiv`. -/
theorem CoarseEquiv.trans_max (h₁ : CoarseEquiv K₁ C₁ f g) (h₂ : CoarseEquiv K₂ C₂ g h) :
    CoarseEquiv (K₁ * K₂) (max (K₁ * C₂) (K₁⁻¹ * C₂) + C₁) f h :=
  ⟨mul_pos h₁.1 h₂.1, fun x ↦ ⟨by
      have hm := mul_le_mul_of_nonneg_left (h₂.le_left x) (inv_nonneg.mpr h₁.1.le)
      have hinv : (K₁ * K₂)⁻¹ * h x = K₁⁻¹ * (K₂⁻¹ * h x) := by rw [mul_inv_rev]; ring
      linarith [h₁.le_left x, le_max_right (K₁ * C₂) (K₁⁻¹ * C₂)],
    by
      have hm := mul_le_mul_of_nonneg_left (h₂.le_right x) h₁.1.le
      linarith [h₁.le_right x, le_max_left (K₁ * C₂) (K₁⁻¹ * C₂)]⟩⟩

/-- Quantitative transitivity of `Metric.CoarseEquiv` with constants $(K_1 K_2, K_1 C_2 + C_1)$
when $1 \le K_1$ and $0 \le C_2$. -/
theorem CoarseEquiv.trans (h₁ : CoarseEquiv K₁ C₁ f g) (h₂ : CoarseEquiv K₂ C₂ g h)
    (hK₁ : 1 ≤ K₁) (hC₂ : 0 ≤ C₂) : CoarseEquiv (K₁ * K₂) (K₁ * C₂ + C₁) f h := by
  have hmax : max (K₁ * C₂) (K₁⁻¹ * C₂) = K₁ * C₂ :=
    max_eq_left (mul_le_mul_of_nonneg_right ((inv_le_one_of_one_le₀ hK₁).trans hK₁) hC₂)
  simpa only [hmax] using h₁.trans_max h₂

/-- $O(1)$-perturbation criterion: $|f(x) - g(x)| \le C$ implies `Metric.CoarseEquiv 1 C f g`. -/
theorem coarseEquiv_of_abs_sub_le (hfg : ∀ x, |f x - g x| ≤ C) : CoarseEquiv 1 C f g :=
  ⟨zero_lt_one, fun x ↦ by
    obtain ⟨h₁, h₂⟩ := abs_sub_le_iff.mp (hfg x)
    rw [inv_one, one_mul]; exact ⟨by linarith, by linarith⟩⟩

/-- Perturbing the left function of `Metric.CoarseEquiv` by bounded error $D$. -/
theorem CoarseEquiv.of_abs_sub_le_left (h : CoarseEquiv K C f g) (hff' : ∀ x, |f' x - f x| ≤ D) :
    CoarseEquiv K (C + D) f' g :=
  ⟨h.1, fun x ↦ by
    obtain ⟨h₁, h₂⟩ := abs_sub_le_iff.mp (hff' x)
    exact ⟨by linarith [h.le_left x], by linarith [h.le_right x]⟩⟩

/-- Scaling both sides of `Metric.CoarseEquiv` by $c > 0$. -/
theorem CoarseEquiv.mul_left {c : ℝ} (hc : 0 < c) (h : CoarseEquiv K C f g) :
    CoarseEquiv K (c * C) (fun x ↦ c * f x) (fun x ↦ c * g x) :=
  ⟨h.1, fun x ↦
    ⟨by have := mul_le_mul_of_nonneg_left (h.le_left x) hc.le; linarith,
     by have := mul_le_mul_of_nonneg_left (h.le_right x) hc.le; linarith⟩⟩

/-- Reflexivity of `Metric.IsCoarseEquiv`. -/
theorem IsCoarseEquiv.refl (f : α → ℝ) : IsCoarseEquiv f f := (CoarseEquiv.refl f).isCoarseEquiv

/-- Symmetry of `Metric.IsCoarseEquiv`. -/
theorem IsCoarseEquiv.symm : IsCoarseEquiv f g → IsCoarseEquiv g f
  | ⟨_, _, h⟩ => h.symm_max.isCoarseEquiv

/-- Transitivity of `Metric.IsCoarseEquiv`. -/
theorem IsCoarseEquiv.trans : IsCoarseEquiv f g → IsCoarseEquiv g h → IsCoarseEquiv f h
  | ⟨_, _, h₁⟩, ⟨_, _, h₂⟩ => (h₁.trans_max h₂).isCoarseEquiv

/-- Forward qualitative coarse dominance from `Metric.IsCoarseEquiv`. -/
theorem IsCoarseEquiv.toIsCoarseLe : IsCoarseEquiv f g → IsCoarseLe f g
  | ⟨_, _, h⟩ => h.toCoarseLe.isCoarseLe

/-- Reverse qualitative coarse dominance from `Metric.IsCoarseEquiv`. -/
theorem IsCoarseEquiv.toIsCoarseLe_symm (h : IsCoarseEquiv f g) : IsCoarseLe g f :=
  h.symm.toIsCoarseLe

/-- Uniformly close functions are coarsely equivalent. -/
theorem IsCoarseEquiv.of_abs_sub_le (hfg : ∀ x, |f x - g x| ≤ C) : IsCoarseEquiv f g :=
  (coarseEquiv_of_abs_sub_le hfg).isCoarseEquiv

/-- Transfer of `Metric.IsCoarseEquiv` across a uniform bounded perturbation. -/
theorem IsCoarseEquiv.congr_of_abs_sub_le (h : IsCoarseEquiv f g)
    (hff' : ∀ x, |f' x - f x| ≤ D) : IsCoarseEquiv f' g :=
  let ⟨_, _, hc⟩ := h; (hc.of_abs_sub_le_left hff').isCoarseEquiv

/-- Positive scaling of both sides in `Metric.IsCoarseEquiv`. -/
theorem IsCoarseEquiv.mul_left {c : ℝ} (hc : 0 < c) :
    IsCoarseEquiv f g → IsCoarseEquiv (fun x ↦ c * f x) (fun x ↦ c * g x)
  | ⟨_, _, h⟩ => (h.mul_left hc).isCoarseEquiv

/-- Characterization of `Metric.IsCoarseEquiv` as mutual `Metric.IsCoarseLe` when $g \ge 0$. -/
theorem isCoarseEquiv_iff_isCoarseLe_and_isCoarseLe (hg : ∀ x, 0 ≤ g x) :
    IsCoarseEquiv f g ↔ IsCoarseLe f g ∧ IsCoarseLe g f := by
  refine ⟨fun h ↦ ⟨h.toIsCoarseLe, h.toIsCoarseLe_symm⟩, fun ⟨⟨K₁, C₁, hK₁, hfg⟩,
      ⟨K₂, C₂, hK₂, hgf⟩⟩ ↦ ?_⟩
  refine ⟨max K₁ K₂, max C₁ (K₂⁻¹ * C₂), lt_of_lt_of_le hK₁ (le_max_left _ _), fun x ↦ ⟨?_, ?_⟩⟩
  · have hm := mul_le_mul_of_nonneg_left (hgf x) (inv_nonneg.mpr hK₂.le)
    rw [mul_add, inv_mul_cancel_left₀ hK₂.ne'] at hm
    have hinv := mul_le_mul_of_nonneg_right (inv_anti₀ hK₂ (le_max_right K₁ K₂)) (hg x)
    linarith [le_max_right C₁ (K₂⁻¹ * C₂)]
  · linarith [hfg x, mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) (hg x),
      le_max_left C₁ (K₂⁻¹ * C₂)]

/-- Positive scaling of the left side preserves `Metric.IsCoarseEquiv` when $g \ge 0$. -/
theorem IsCoarseEquiv.scale_left {c : ℝ} (hc : 0 < c) (hg : ∀ x, 0 ≤ g x)
    (h : IsCoarseEquiv f g) : IsCoarseEquiv (fun x ↦ c * f x) g := by
  rw [isCoarseEquiv_iff_isCoarseLe_and_isCoarseLe hg] at h ⊢
  exact ⟨h.1.scale_left hc, h.2.scale_right hc⟩

/-- Positivity of the multiplicative constant in `Metric.MultiplicativeEquiv`. -/
theorem MultiplicativeEquiv.pos (h : MultiplicativeEquiv K f g) : 0 < K := h.1

/-- Pointwise lower bound of `Metric.MultiplicativeEquiv`. -/
theorem MultiplicativeEquiv.le_left (h : MultiplicativeEquiv K f g) (x : α) :
    K⁻¹ * g x ≤ f x := (h.2 x).1

/-- Pointwise upper bound of `Metric.MultiplicativeEquiv`. -/
theorem MultiplicativeEquiv.le_right (h : MultiplicativeEquiv K f g) (x : α) :
    f x ≤ K * g x := (h.2 x).2

/-- Promote `Metric.MultiplicativeEquiv` to `Metric.IsMultiplicativeEquiv`. -/
theorem MultiplicativeEquiv.isMultiplicativeEquiv (h : MultiplicativeEquiv K f g) :
    IsMultiplicativeEquiv f g := ⟨K, h⟩

/-- Reflexivity of `Metric.MultiplicativeEquiv` with constant $1$. -/
theorem MultiplicativeEquiv.refl (f : α → ℝ) : MultiplicativeEquiv 1 f f :=
  ⟨zero_lt_one, fun x ↦ by simp⟩

/-- Symmetry of `Metric.MultiplicativeEquiv` preserving the exact constant $K$. -/
theorem MultiplicativeEquiv.symm (h : MultiplicativeEquiv K f g) : MultiplicativeEquiv K g f :=
  ⟨h.1, fun x ↦ ⟨by
      have hm := mul_le_mul_of_nonneg_left (h.le_right x) (inv_nonneg.mpr h.1.le)
      rwa [inv_mul_cancel_left₀ h.1.ne'] at hm,
    by
      have hm := mul_le_mul_of_nonneg_left (h.le_left x) h.1.le
      rwa [mul_inv_cancel_left₀ h.1.ne'] at hm⟩⟩

/-- Transitivity of `Metric.MultiplicativeEquiv` with constant $K_1 K_2$. -/
theorem MultiplicativeEquiv.trans (h₁ : MultiplicativeEquiv K₁ f g)
    (h₂ : MultiplicativeEquiv K₂ g h) : MultiplicativeEquiv (K₁ * K₂) f h :=
  ⟨mul_pos h₁.1 h₂.1, fun x ↦ ⟨by
      have hm := mul_le_mul_of_nonneg_left (h₂.le_left x) (inv_nonneg.mpr h₁.1.le)
      have hinv : (K₁ * K₂)⁻¹ * h x = K₁⁻¹ * (K₂⁻¹ * h x) := by rw [mul_inv_rev]; ring
      linarith [h₁.le_left x],
    by have hm := mul_le_mul_of_nonneg_left (h₂.le_right x) h₁.1.le; linarith [h₁.le_right x]⟩⟩

/-- Every multiplicative equivalence is a $(K, 0)$-coarse equivalence. -/
theorem MultiplicativeEquiv.toCoarseEquiv (h : MultiplicativeEquiv K f g) :
    CoarseEquiv K 0 f g :=
  ⟨h.1, fun x ↦ by simpa only [sub_zero, add_zero] using h.2 x⟩

/-- Scaling both sides of `Metric.MultiplicativeEquiv` by $c > 0$. -/
theorem MultiplicativeEquiv.mul_left {c : ℝ} (hc : 0 < c) (h : MultiplicativeEquiv K f g) :
    MultiplicativeEquiv K (fun x ↦ c * f x) (fun x ↦ c * g x) :=
  ⟨h.1, fun x ↦
    ⟨by have := mul_le_mul_of_nonneg_left (h.le_left x) hc.le; linarith,
     by have := mul_le_mul_of_nonneg_left (h.le_right x) hc.le; linarith⟩⟩

/-- Scaling the left side of `Metric.MultiplicativeEquiv` by $c > 0$ when $g \ge 0$. -/
theorem MultiplicativeEquiv.scale_left {c : ℝ} (hc : 0 < c) (hg : ∀ x, 0 ≤ g x)
    (h : MultiplicativeEquiv K f g) :
    MultiplicativeEquiv (max (c * K) (c⁻¹ * K)) (fun x ↦ c * f x) g := by
  refine ⟨lt_of_lt_of_le (mul_pos hc h.1) (le_max_left _ _), fun x ↦ ⟨?_, ?_⟩⟩
  · have h1 := mul_le_mul_of_nonneg_left (h.le_left x) hc.le
    have h2 := inv_anti₀ (mul_pos (inv_pos.mpr hc) h.1) (le_max_right (c * K) (c⁻¹ * K))
    have h4 := mul_le_mul_of_nonneg_right h2 (hg x)
    rw [show (c⁻¹ * K)⁻¹ = c * K⁻¹ by field_simp [hc.ne', h.1.ne']] at h4
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (h.le_right x) hc.le
    have h2 := mul_le_mul_of_nonneg_right (le_max_left (c * K) (c⁻¹ * K)) (hg x)
    linarith

/-- Reflexivity of `Metric.IsMultiplicativeEquiv`. -/
theorem IsMultiplicativeEquiv.refl (f : α → ℝ) : IsMultiplicativeEquiv f f :=
  (MultiplicativeEquiv.refl f).isMultiplicativeEquiv

/-- Symmetry of `Metric.IsMultiplicativeEquiv`. -/
theorem IsMultiplicativeEquiv.symm : IsMultiplicativeEquiv f g → IsMultiplicativeEquiv g f
  | ⟨_, h⟩ => h.symm.isMultiplicativeEquiv

/-- Transitivity of `Metric.IsMultiplicativeEquiv`. -/
theorem IsMultiplicativeEquiv.trans :
    IsMultiplicativeEquiv f g → IsMultiplicativeEquiv g h → IsMultiplicativeEquiv f h
  | ⟨_, h₁⟩, ⟨_, h₂⟩ => (h₁.trans h₂).isMultiplicativeEquiv

/-- Qualitative multiplicative equivalence implies qualitative coarse equivalence. -/
theorem IsMultiplicativeEquiv.toIsCoarseEquiv : IsMultiplicativeEquiv f g → IsCoarseEquiv f g
  | ⟨_, h⟩ => h.toCoarseEquiv.isCoarseEquiv

/-- Positive scaling of both sides in `Metric.IsMultiplicativeEquiv`. -/
theorem IsMultiplicativeEquiv.mul_left {c : ℝ} (hc : 0 < c) :
    IsMultiplicativeEquiv f g → IsMultiplicativeEquiv (fun x ↦ c * f x) (fun x ↦ c * g x)
  | ⟨_, h⟩ => (h.mul_left hc).isMultiplicativeEquiv

/-! #### Bridges to `Asymptotics.IsBigO` and `Asymptotics.IsTheta` -/

/-- Exact bridge between `Asymptotics.IsBigO ⊤` and `Metric.CoarseLe K 0` for nonnegative maps. -/
theorem isBigO_top_iff_exists_coarseLe_zero (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    Asymptotics.IsBigO (⊤ : Filter α) f g ↔ ∃ K, CoarseLe K 0 f g := by
  rw [Asymptotics.isBigO_iff']
  refine ⟨fun ⟨K, hK, hle⟩ ↦ ⟨K, hK, fun x ↦ ?_⟩,
    fun ⟨K, hK, hle⟩ ↦ ⟨K, hK, Filter.eventually_top.mpr fun x ↦ ?_⟩⟩
  · have hx := Filter.eventually_top.mp hle x
    rw [Real.norm_of_nonneg (hf x), Real.norm_of_nonneg (hg x)] at hx; linarith
  · rw [Real.norm_of_nonneg (hf x), Real.norm_of_nonneg (hg x)]; linarith [hle x]

/-- Exact bridge between `Metric.IsMultiplicativeEquiv` and `Asymptotics.IsTheta ⊤` for
nonnegative maps. -/
theorem isMultiplicativeEquiv_iff_isTheta_top (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    IsMultiplicativeEquiv f g ↔ Asymptotics.IsTheta (⊤ : Filter α) f g := by
  constructor
  · rintro ⟨K, hK, h⟩
    refine ⟨(isBigO_top_iff_exists_coarseLe_zero hf hg).mpr ⟨K, hK, fun x ↦ by linarith [(h x).2]⟩,
      (isBigO_top_iff_exists_coarseLe_zero hg hf).mpr ⟨K, hK, fun x ↦ ?_⟩⟩
    have hm := mul_le_mul_of_nonneg_left (h x).1 hK.le
    rw [mul_inv_cancel_left₀ hK.ne'] at hm; linarith
  · rintro ⟨h₁, h₂⟩
    obtain ⟨K₁, hK₁, hfg⟩ := (isBigO_top_iff_exists_coarseLe_zero hf hg).mp h₁
    obtain ⟨K₂, hK₂, hgf⟩ := (isBigO_top_iff_exists_coarseLe_zero hg hf).mp h₂
    refine ⟨max K₁ K₂, lt_of_lt_of_le hK₁ (le_max_left _ _), fun x ↦ ⟨?_, ?_⟩⟩
    · have hm := mul_le_mul_of_nonneg_left (by linarith [hgf x] : g x ≤ K₂ * f x)
        (inv_nonneg.mpr hK₂.le)
      rw [inv_mul_cancel_left₀ hK₂.ne'] at hm
      linarith [mul_le_mul_of_nonneg_right (inv_anti₀ hK₂ (le_max_right K₁ K₂)) (hg x)]
    · linarith [hfg x, mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) (hg x)]

/-- Exact bridge between `Metric.IsCoarseLe` and `Asymptotics.IsBigO ⊤` against $g + 1$. -/
theorem isCoarseLe_iff_isBigO_top_add_one (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    IsCoarseLe f g ↔ Asymptotics.IsBigO (⊤ : Filter α) f (fun x ↦ g x + 1) := by
  rw [isBigO_top_iff_exists_coarseLe_zero hf (fun x ↦ by linarith [hg x])]
  refine ⟨fun ⟨K, C, hK, hle⟩ ↦ ⟨max K C, lt_of_lt_of_le hK (le_max_left _ _), fun x ↦ ?_⟩,
    fun ⟨K, hK, hle⟩ ↦ ⟨K, K, hK, fun x ↦ by linarith [hle x]⟩⟩
  linarith [hle x, mul_le_mul_of_nonneg_right (le_max_left K C) (hg x), le_max_right K C]

/-- Exact bridge between `Metric.IsCoarseEquiv` and `Asymptotics.IsTheta ⊤` on $f + 1, g + 1$. -/
theorem isCoarseEquiv_iff_isTheta_top_add_one (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    IsCoarseEquiv f g ↔
      Asymptotics.IsTheta (⊤ : Filter α) (fun x ↦ f x + 1) (fun x ↦ g x + 1) := by
  have hf1 : ∀ x, 0 ≤ f x + 1 := fun x ↦ by linarith [hf x]
  have hg1 : ∀ x, 0 ≤ g x + 1 := fun x ↦ by linarith [hg x]
  rw [isCoarseEquiv_iff_isCoarseLe_and_isCoarseLe hg]
  constructor
  · rintro ⟨⟨K₁, C₁, hK₁, h₁⟩, ⟨K₂, C₂, hK₂, h₂⟩⟩
    exact ⟨(isCoarseLe_iff_isBigO_top_add_one hf1 hg).mp
        ⟨K₁, C₁ + 1, hK₁, fun x ↦ by linarith [h₁ x]⟩,
      (isCoarseLe_iff_isBigO_top_add_one hg1 hf).mp
        ⟨K₂, C₂ + 1, hK₂, fun x ↦ by linarith [h₂ x]⟩⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨K₁, C₁, hK₁, hfg⟩ := (isCoarseLe_iff_isBigO_top_add_one hf1 hg).mpr h₁
    obtain ⟨K₂, C₂, hK₂, hgf⟩ := (isCoarseLe_iff_isBigO_top_add_one hg1 hf).mpr h₂
    exact ⟨⟨K₁, C₁, hK₁, fun x ↦ by linarith [hfg x]⟩, ⟨K₂, C₂, hK₂, fun x ↦ by linarith [hgf x]⟩⟩

/-- Along a filter with $g \to +\infty$, `Metric.CoarseLe` implies `Asymptotics.IsBigO`. -/
theorem CoarseLe.isBigO_of_tendsto_atTop {l : Filter α} (h : CoarseLe K C f g)
    (hf : ∀ x, 0 ≤ f x) (hg : Tendsto g l atTop) : Asymptotics.IsBigO l f g := by
  refine Asymptotics.IsBigO.of_bound (K + max C 0) ((hg.eventually_ge_atTop 1).mono fun x hx ↦ ?_)
  rw [Real.norm_of_nonneg (hf x), Real.norm_of_nonneg (zero_le_one.trans hx)]
  have h1 := mul_le_mul_of_nonneg_left hx (le_max_right C 0)
  linarith [h.2 x, le_max_left C 0]

/-- Along a filter with $g \to +\infty$, `Metric.CoarseEquiv` implies `Asymptotics.IsTheta`. -/
theorem CoarseEquiv.isTheta_of_tendsto_atTop {l : Filter α} (h : CoarseEquiv K C f g)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hlim : Tendsto g l atTop) :
    Asymptotics.IsTheta l f g := by
  refine ⟨h.toCoarseLe.isBigO_of_tendsto_atTop hf hlim, ?_⟩
  have hf_lim : Tendsto f l atTop := Filter.tendsto_atTop.mpr fun b ↦
    (hlim.eventually_ge_atTop (K * (b + C))).mono fun x hx ↦ by
      have hm := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr h.1.le)
      rw [inv_mul_cancel_left₀ h.1.ne'] at hm; linarith [h.le_left x]
  exact h.toCoarseLe_symm.isBigO_of_tendsto_atTop hg hf_lim

/-! #### Concrete Witnesses for Coarse Asymptotics -/

/-- Positive witness for `Metric.CoarseLe` on $\mathbb{R}$. -/
theorem coarseLe_linear_real : CoarseLe 2 1 (fun x : ℝ ↦ 2 * |x| + 1) (fun x : ℝ ↦ |x|) :=
  ⟨by norm_num, fun _ ↦ le_rfl⟩

/-- Negative witness: $x \mapsto x^2$ is not coarsely dominated by $x \mapsto |x|$. -/
theorem not_isCoarseLe_sq_abs_real : ¬ IsCoarseLe (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ |x|) := by
  rintro ⟨K, C, hK, hle⟩
  let x : ℝ := K + max C 0 + 1
  have h := hle x; dsimp only at h
  rw [abs_of_pos (by linarith [le_max_right C 0] : 0 < x)] at h
  nlinarith [le_max_left C 0, le_max_right C 0]

/-- Positive witness for `Metric.CoarseEquiv` on $\mathbb{R}$. -/
theorem coarseEquiv_add_one_real : CoarseEquiv 1 1 (fun x : ℝ ↦ |x| + 1) (fun x : ℝ ↦ |x|) :=
  coarseEquiv_of_abs_sub_le fun x ↦ by rw [show |x| + 1 - |x| = 1 by ring, abs_one]

/-- Negative witness: $x \mapsto x^2$ is not coarsely equivalent to $x \mapsto |x|$. -/
theorem not_isCoarseEquiv_sq_abs_real : ¬ IsCoarseEquiv (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ |x|) :=
  fun h ↦ not_isCoarseLe_sq_abs_real h.toIsCoarseLe

/-- Positive witness for `Metric.MultiplicativeEquiv` on $\mathbb{R}$. -/
theorem multiplicativeEquiv_two_mul_real :
    MultiplicativeEquiv 2 (fun x : ℝ ↦ 2 * |x|) (fun x : ℝ ↦ |x|) :=
  ⟨by norm_num, fun x ↦ ⟨by linarith [abs_nonneg x], le_rfl⟩⟩

/-- Negative witness separating `Metric.IsCoarseEquiv` from `Metric.IsMultiplicativeEquiv`. -/
theorem not_isMultiplicativeEquiv_add_one_real :
    ¬ IsMultiplicativeEquiv (fun x : ℝ ↦ |x| + 1) (fun x : ℝ ↦ |x|) := by
  rintro ⟨K, _, h⟩; have h0 := (h 0).2; simp only [abs_zero, zero_add, mul_zero] at h0; linarith

end CoarseAsymptotics

/-! ### Unparameterized Quasi-Geodesics -/

section UnparameterizedQuasiGeodesics

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A curve $\gamma : \mathbb{R} \to X$ is an *unparameterized $(K, C)$-quasi-geodesic* on
$[a, b]$ if $a \le b$ and there exist $s \le t$ and a continuous monotone reparameterization
$\varphi$ on $[s, t]$ with $\varphi(s) = a$, $\varphi(t) = b$, such that $\gamma \circ \varphi$
is a $(K, C)$-quasi-geodesic on $[s, t]$. -/
def IsUnparameterizedQuasiGeodesic (K C : ℝ) (γ : ℝ → X) (a b : ℝ) : Prop :=
  a ≤ b ∧ ∃ (s t : ℝ) (φ : ℝ → ℝ), s ≤ t ∧ ContinuousOn φ (Icc s t) ∧ MonotoneOn φ (Icc s t) ∧
    φ s = a ∧ φ t = b ∧ IsQuasiGeodesic K C (γ ∘ φ) s t

/-- An *unparameterized $(K, C)$-quasi-geodesic ray* admits a continuous monotone surjective
reparameterization $\varphi$ of $[0, \infty)$ fixing $0$ making $\gamma \circ \varphi$ a
$(K, C)$-quasi-isometric embedding on $[0, \infty)$. -/
def IsUnparameterizedQuasiGeodesicRay (K C : ℝ) (γ : ℝ → X) : Prop :=
  ∃ φ : ℝ → ℝ, ContinuousOn φ (Ici 0) ∧ MonotoneOn φ (Ici 0) ∧ φ 0 = 0 ∧
    SurjOn φ (Ici 0) (Ici 0) ∧
    IsQuasiIsometricEmbedding K C ((Ici (0 : ℝ)).domRestrict (γ ∘ φ))

/-- An *unparameterized $(K, C)$-quasi-geodesic line* admits a continuous monotone surjective
reparameterization $\varphi : \mathbb{R} \to \mathbb{R}$ making $\gamma \circ \varphi$ a
$(K, C)$-quasi-isometric embedding. -/
def IsUnparameterizedQuasiGeodesicLine (K C : ℝ) (γ : ℝ → X) : Prop :=
  ∃ φ : ℝ → ℝ, Continuous φ ∧ Monotone φ ∧ Function.Surjective φ ∧
    IsQuasiIsometricEmbedding K C (γ ∘ φ)

variable {K C L D a b : ℝ} {γ : ℝ → X}

theorem isUnparameterizedQuasiGeodesic_def :
    IsUnparameterizedQuasiGeodesic K C γ a b =
      (a ≤ b ∧ ∃ (s t : ℝ) (φ : ℝ → ℝ), s ≤ t ∧ ContinuousOn φ (Icc s t) ∧
        MonotoneOn φ (Icc s t) ∧ φ s = a ∧ φ t = b ∧ IsQuasiGeodesic K C (γ ∘ φ) s t) := rfl

theorem isUnparameterizedQuasiGeodesic_iff :
    IsUnparameterizedQuasiGeodesic K C γ a b ↔
      a ≤ b ∧ ∃ (s t : ℝ) (φ : ℝ → ℝ), s ≤ t ∧ ContinuousOn φ (Icc s t) ∧
        MonotoneOn φ (Icc s t) ∧ φ s = a ∧ φ t = b ∧ IsQuasiGeodesic K C (γ ∘ φ) s t := Iff.rfl

theorem isUnparameterizedQuasiGeodesicRay_def :
    IsUnparameterizedQuasiGeodesicRay K C γ =
      ∃ φ : ℝ → ℝ, ContinuousOn φ (Ici 0) ∧ MonotoneOn φ (Ici 0) ∧ φ 0 = 0 ∧
        SurjOn φ (Ici 0) (Ici 0) ∧
        IsQuasiIsometricEmbedding K C ((Ici (0 : ℝ)).domRestrict (γ ∘ φ)) := rfl

theorem isUnparameterizedQuasiGeodesicRay_iff :
    IsUnparameterizedQuasiGeodesicRay K C γ ↔
      ∃ φ : ℝ → ℝ, ContinuousOn φ (Ici 0) ∧ MonotoneOn φ (Ici 0) ∧ φ 0 = 0 ∧
        SurjOn φ (Ici 0) (Ici 0) ∧
        IsQuasiIsometricEmbedding K C ((Ici (0 : ℝ)).domRestrict (γ ∘ φ)) := Iff.rfl

theorem isUnparameterizedQuasiGeodesicLine_def :
    IsUnparameterizedQuasiGeodesicLine K C γ =
      ∃ φ : ℝ → ℝ, Continuous φ ∧ Monotone φ ∧ Function.Surjective φ ∧
        IsQuasiIsometricEmbedding K C (γ ∘ φ) := rfl

theorem isUnparameterizedQuasiGeodesicLine_iff :
    IsUnparameterizedQuasiGeodesicLine K C γ ↔
      ∃ φ : ℝ → ℝ, Continuous φ ∧ Monotone φ ∧ Function.Surjective φ ∧
        IsQuasiIsometricEmbedding K C (γ ∘ φ) := Iff.rfl

/-- Domain ordering $a \le b$ for an unparameterized quasi-geodesic segment. -/
theorem IsUnparameterizedQuasiGeodesic.le (h : IsUnparameterizedQuasiGeodesic K C γ a b) :
    a ≤ b := h.1

/-- Lower bound $1 \le K$ for an unparameterized quasi-geodesic segment. -/
theorem IsUnparameterizedQuasiGeodesic.one_le (h : IsUnparameterizedQuasiGeodesic K C γ a b) :
    1 ≤ K := let ⟨_, _, _, _, _, _, _, _, hqg⟩ := h.2; hqg.2.1

/-- Nonnegativity $0 \le C$ for an unparameterized quasi-geodesic segment. -/
theorem IsUnparameterizedQuasiGeodesic.nonneg (h : IsUnparameterizedQuasiGeodesic K C γ a b) :
    0 ≤ C := let ⟨_, _, _, _, _, _, _, _, hqg⟩ := h.2; hqg.2.2.1

/-- Monotonicity of `Metric.IsUnparameterizedQuasiGeodesic` in both constants. -/
theorem IsUnparameterizedQuasiGeodesic.mono {K' C' : ℝ}
    (h : IsUnparameterizedQuasiGeodesic K C γ a b) (hK : K ≤ K') (hC : C ≤ C') :
    IsUnparameterizedQuasiGeodesic K' C' γ a b :=
  let ⟨hab, s, t, φ, hst, hc, hm, hs, ht, hqg⟩ := h
  ⟨hab, s, t, φ, hst, hc, hm, hs, ht, hqg.mono hK hC⟩

/-- Every $(K, C)$-quasi-geodesic is an unparameterized $(K, C)$-quasi-geodesic via `φ = id`. -/
theorem IsQuasiGeodesic.isUnparameterizedQuasiGeodesic (h : IsQuasiGeodesic K C γ a b) :
    IsUnparameterizedQuasiGeodesic K C γ a b :=
  ⟨h.1, a, b, id, h.1, continuousOn_id, monotoneOn_id, rfl, rfl, h⟩

/-- Pushforward of a $(K, C)$-quasi-geodesic along an $(L, D)$-quasi-isometric embedding yields
an $(L K, L C + D)$-quasi-geodesic. -/
theorem IsQuasiGeodesic.comp_isQuasiIsometricEmbedding (hγ : IsQuasiGeodesic K C γ a b)
    {f : X → Y} (hf : IsQuasiIsometricEmbedding L D f) :
    IsQuasiGeodesic (L * K) (L * C + D) (f ∘ γ) a b := by
  rw [isQuasiGeodesic_iff_isQuasiIsometricEmbedding] at hγ ⊢
  refine ⟨hγ.1, ?_⟩
  have hcomp := hf.comp hγ.2; rw [mul_comm K L] at hcomp; exact hcomp

/-- Pushforward of an unparameterized $(K, C)$-quasi-geodesic along an $(L, D)$-quasi-isometric
embedding yields an unparameterized $(L K, L C + D)$-quasi-geodesic. -/
theorem IsUnparameterizedQuasiGeodesic.comp_isQuasiIsometricEmbedding
    (hγ : IsUnparameterizedQuasiGeodesic K C γ a b) {f : X → Y}
    (hf : IsQuasiIsometricEmbedding L D f) :
    IsUnparameterizedQuasiGeodesic (L * K) (L * C + D) (f ∘ γ) a b :=
  let ⟨hab, s, t, φ, hst, hc, hm, hs, ht, hqg⟩ := hγ
  ⟨hab, s, t, φ, hst, hc, hm, hs, ht, hqg.comp_isQuasiIsometricEmbedding hf⟩

/-- Pulling back across a continuous monotone endpoint-matching reparameterization preserves
`Metric.IsUnparameterizedQuasiGeodesic`. -/
theorem IsUnparameterizedQuasiGeodesic.of_comp_reparam {a' b' : ℝ} {ψ : ℝ → ℝ}
    (h : IsUnparameterizedQuasiGeodesic K C (γ ∘ ψ) a' b')
    (hcont : ContinuousOn ψ (Icc a' b')) (hmono : MonotoneOn ψ (Icc a' b'))
    (ha : ψ a' = a) (hb : ψ b' = b) : IsUnparameterizedQuasiGeodesic K C γ a b := by
  obtain ⟨ha'b', s, t, φ, hst, hφc, hφm, hφs, hφt, hqg⟩ := h
  have hmaps : MapsTo φ (Icc s t) (Icc a' b') := fun u hu ↦
    ⟨hφs ▸ hφm (left_mem_Icc.mpr hst) hu hu.1, hφt ▸ hφm hu (right_mem_Icc.mpr hst) hu.2⟩
  refine ⟨ha ▸ hb ▸ hmono (left_mem_Icc.mpr ha'b') (right_mem_Icc.mpr ha'b') ha'b', s, t,
    ψ ∘ φ, hst, hcont.comp hφc hmaps,
    fun _ hu _ hv huv ↦ hmono (hmaps hu) (hmaps hv) (hφm hu hv huv),
    by simp [hφs, ha], by simp [hφt, hb], hqg⟩

/-- Pushing forward across a continuous monotone right-inverse reparameterization preserves
`Metric.IsUnparameterizedQuasiGeodesic`. -/
theorem IsUnparameterizedQuasiGeodesic.comp_reparam_of_rightInverse {a' b' : ℝ} {ψ : ℝ → ℝ}
    (h : IsUnparameterizedQuasiGeodesic K C γ a b) (ψinv : ℝ → ℝ) (ha'b' : a' ≤ b')
    (hcont : ContinuousOn ψinv (Icc a b)) (hmono : MonotoneOn ψinv (Icc a b))
    (ha : ψinv a = a') (hb : ψinv b = b') (hinv : ∀ u ∈ Icc a b, ψ (ψinv u) = u) :
    IsUnparameterizedQuasiGeodesic K C (γ ∘ ψ) a' b' := by
  obtain ⟨_, s, t, φ, hst, hφc, hφm, hφs, hφt, hqg⟩ := h
  have hmaps : MapsTo φ (Icc s t) (Icc a b) := fun u hu ↦
    ⟨hφs ▸ hφm (left_mem_Icc.mpr hst) hu hu.1, hφt ▸ hφm hu (right_mem_Icc.mpr hst) hu.2⟩
  refine ⟨ha'b', s, t, ψinv ∘ φ, hst, hcont.comp hφc hmaps,
    fun _ hu _ hv huv ↦ hmono (hmaps hu) (hmaps hv) (hφm hu hv huv),
    by simp [hφs, ha], by simp [hφt, hb], hqg.1, hqg.2.1, hqg.2.2.1, fun u hu v hv ↦ ?_⟩
  simp only [Function.comp_apply, hinv (φ u) (hmaps hu), hinv (φ v) (hmaps hv)]
  exact hqg.2.2.2 u hu v hv

/-- Full invariance of `Metric.IsUnparameterizedQuasiGeodesic` under continuous, strictly
increasing, endpoint-matching reparameterizations. -/
theorem isUnparameterizedQuasiGeodesic_comp_iff_of_strictMonoOn {a' b' : ℝ} {ψ : ℝ → ℝ}
    (ha'b' : a' ≤ b') (hcont : ContinuousOn ψ (Icc a' b'))
    (hstrict : StrictMonoOn ψ (Icc a' b')) (ha : ψ a' = a) (hb : ψ b' = b) :
    IsUnparameterizedQuasiGeodesic K C (γ ∘ ψ) a' b' ↔
      IsUnparameterizedQuasiGeodesic K C γ a b := by
  classical
  refine ⟨fun h ↦ h.of_comp_reparam hcont hstrict.monotoneOn ha hb, fun h ↦ ?_⟩
  have hmaps : MapsTo ψ (Icc a' b') (Icc a b) := fun u hu ↦
    ⟨ha ▸ hstrict.monotoneOn (left_mem_Icc.mpr ha'b') hu hu.1,
     hb ▸ hstrict.monotoneOn hu (right_mem_Icc.mpr ha'b') hu.2⟩
  let f : Icc a' b' → Icc a b := fun x ↦ ⟨ψ x.1, hmaps x.2⟩
  have hf_bij : Function.Bijective f :=
    ⟨fun x₁ x₂ hx ↦ Subtype.ext (hstrict.injOn x₁.2 x₂.2 (congrArg Subtype.val hx)), fun y ↦ by
      obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc ha'b' hcont
        (by rw [ha, hb]; exact y.2 : y.1 ∈ Icc (ψ a') (ψ b'))
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk (hcont.comp_continuous continuous_subtype_val fun x ↦ x.2) _
  let e : Icc a' b' ≃ₜ Icc a b :=
    hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)
  let ψinv : ℝ → ℝ := fun y ↦ if hy : y ∈ Icc a b then (e.symm ⟨y, hy⟩).1 else a'
  have hinv : ∀ y ∈ Icc a b, ψ (ψinv y) = y := fun y hy ↦ by
    simp only [ψinv, hy, ↓reduceDIte]; exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
  have hmem : ∀ y ∈ Icc a b, ψinv y ∈ Icc a' b' := fun y hy ↦ by
    simp only [ψinv, hy, ↓reduceDIte]; exact (e.symm ⟨y, hy⟩).2
  have hmono : MonotoneOn ψinv (Icc a b) := fun y₁ hy₁ y₂ hy₂ hy ↦ by
    by_contra! hlt
    have hgt := hstrict (hmem y₂ hy₂) (hmem y₁ hy₁) hlt
    rw [hinv y₂ hy₂, hinv y₁ hy₁] at hgt; linarith
  have hcont_inv : ContinuousOn ψinv (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Icc a b).domRestrict ψinv = fun y : Icc a b ↦ (e.symm y).1 := by
      ext y; simp only [domRestrict_apply, ψinv, y.2, ↓reduceDIte]
    rw [heq]; exact continuous_subtype_val.comp e.symm.continuous
  exact h.comp_reparam_of_rightInverse ψinv ha'b' hcont_inv hmono
    (hstrict.injOn (hmem a (left_mem_Icc.mpr h.le)) (left_mem_Icc.mpr ha'b')
      (by rw [hinv a (left_mem_Icc.mpr h.le), ha]))
    (hstrict.injOn (hmem b (right_mem_Icc.mpr h.le)) (right_mem_Icc.mpr ha'b')
      (by rw [hinv b (right_mem_Icc.mpr h.le), hb])) hinv

/-- Every $(K, C)$-quasi-isometric embedding of $\mathbb{R}$ is an unparameterized
$(K, C)$-quasi-geodesic line. -/
theorem IsQuasiIsometricEmbedding.isUnparameterizedQuasiGeodesicLine
    (h : IsQuasiIsometricEmbedding K C γ) : IsUnparameterizedQuasiGeodesicLine K C γ :=
  ⟨id, continuous_id, monotone_id, Function.surjective_id, h⟩

/-- Every $(K, C)$-quasi-isometric embedding of $[0, \infty)$ is an unparameterized
$(K, C)$-quasi-geodesic ray. -/
theorem IsQuasiIsometricEmbedding.isUnparameterizedQuasiGeodesicRay
    (h : IsQuasiIsometricEmbedding K C ((Ici (0 : ℝ)).domRestrict γ)) :
    IsUnparameterizedQuasiGeodesicRay K C γ :=
  ⟨id, continuousOn_id, monotoneOn_id, rfl, fun x hx ↦ ⟨x, hx, rfl⟩, h⟩

/-- Monotonicity of `Metric.IsUnparameterizedQuasiGeodesicLine` in both constants. -/
theorem IsUnparameterizedQuasiGeodesicLine.mono {K' C' : ℝ}
    (h : IsUnparameterizedQuasiGeodesicLine K C γ) (hK : K ≤ K') (hC : C ≤ C') :
    IsUnparameterizedQuasiGeodesicLine K' C' γ :=
  let ⟨φ, hc, hm, hs, hqie⟩ := h; ⟨φ, hc, hm, hs, hqie.mono hK hC⟩

/-- Monotonicity of `Metric.IsUnparameterizedQuasiGeodesicRay` in both constants. -/
theorem IsUnparameterizedQuasiGeodesicRay.mono {K' C' : ℝ}
    (h : IsUnparameterizedQuasiGeodesicRay K C γ) (hK : K ≤ K') (hC : C ≤ C') :
    IsUnparameterizedQuasiGeodesicRay K' C' γ :=
  let ⟨φ, hc, hm, h0, hs, hqie⟩ := h; ⟨φ, hc, hm, h0, hs, hqie.mono hK hC⟩

/-- Pushforward of an unparameterized quasi-geodesic line along a quasi-isometric embedding. -/
theorem IsUnparameterizedQuasiGeodesicLine.comp_isQuasiIsometricEmbedding
    (hγ : IsUnparameterizedQuasiGeodesicLine K C γ) {f : X → Y}
    (hf : IsQuasiIsometricEmbedding L D f) :
    IsUnparameterizedQuasiGeodesicLine (L * K) (L * C + D) (f ∘ γ) := by
  obtain ⟨φ, hc, hm, hs, hqie⟩ := hγ
  have hcomp := hf.comp hqie; rw [mul_comm K L] at hcomp; exact ⟨φ, hc, hm, hs, hcomp⟩

/-- Pushforward of an unparameterized quasi-geodesic ray along a quasi-isometric embedding. -/
theorem IsUnparameterizedQuasiGeodesicRay.comp_isQuasiIsometricEmbedding
    (hγ : IsUnparameterizedQuasiGeodesicRay K C γ) {f : X → Y}
    (hf : IsQuasiIsometricEmbedding L D f) :
    IsUnparameterizedQuasiGeodesicRay (L * K) (L * C + D) (f ∘ γ) := by
  obtain ⟨φ, hc, hm, h0, hs, hqie⟩ := hγ
  have hcomp := hf.comp hqie; rw [mul_comm K L] at hcomp; exact ⟨φ, hc, hm, h0, hs, hcomp⟩

/-- Restricting an unparameterized quasi-geodesic line to $[a, b]$ ($a \le b$). -/
theorem IsUnparameterizedQuasiGeodesicLine.toSegment
    (hγ : IsUnparameterizedQuasiGeodesicLine K C γ) (hab : a ≤ b) :
    IsUnparameterizedQuasiGeodesic K C γ a b := by
  obtain ⟨φ, hcont, hmono, hsurj, hqie⟩ := hγ
  obtain ⟨s, hs⟩ := hsurj a
  rcases hab.eq_or_lt with rfl | hlt
  · exact ⟨le_rfl, s, s, φ, le_rfl, hcont.continuousOn, hmono.monotoneOn _, hs, hs,
      le_rfl, hqie.one_le, hqie.nonneg, fun u _ v _ ↦ by
        simpa only [Real.dist_eq] using ⟨hqie.le_dist u v, hqie.dist_le u v⟩⟩
  · obtain ⟨t, ht⟩ := hsurj b
    have hst : s ≤ t := by by_contra! hts; linarith [hmono hts.le]
    exact ⟨hab, s, t, φ, hst, hcont.continuousOn, hmono.monotoneOn _, hs, ht,
      hst, hqie.one_le, hqie.nonneg, fun u _ v _ ↦ by
        simpa only [Real.dist_eq] using ⟨hqie.le_dist u v, hqie.dist_le u v⟩⟩

/-- Restricting an unparameterized quasi-geodesic ray to $[a, b] \subseteq [0, \infty)$. -/
theorem IsUnparameterizedQuasiGeodesicRay.toSegment
    (hγ : IsUnparameterizedQuasiGeodesicRay K C γ) (ha : 0 ≤ a) (hab : a ≤ b) :
    IsUnparameterizedQuasiGeodesic K C γ a b := by
  obtain ⟨φ, hcont, hmono, _, hsurj, hqie⟩ := hγ
  obtain ⟨s, hs0, hs⟩ := hsurj ha
  rcases hab.eq_or_lt with rfl | hlt
  · exact ⟨le_rfl, s, s, φ, le_rfl, hcont.mono (fun _ hu ↦ hs0.trans hu.1),
      hmono.mono (fun _ hu ↦ hs0.trans hu.1), hs, hs, le_rfl, hqie.one_le, hqie.nonneg,
      fun u hu v hv ↦ by
        simpa only [domRestrict_apply, Subtype.dist_eq, Real.dist_eq] using
          ⟨hqie.le_dist ⟨u, hs0.trans hu.1⟩ ⟨v, hs0.trans hv.1⟩,
           hqie.dist_le ⟨u, hs0.trans hu.1⟩ ⟨v, hs0.trans hv.1⟩⟩⟩
  · obtain ⟨t, ht0, ht⟩ := hsurj (ha.trans hlt.le)
    have hst : s ≤ t := by by_contra! hts; linarith [hmono ht0 hs0 hts.le]
    have hsub : Icc s t ⊆ Ici 0 := fun _ hu ↦ hs0.trans hu.1
    exact ⟨hab, s, t, φ, hst, hcont.mono hsub, hmono.mono hsub, hs, ht, hst,
      hqie.one_le, hqie.nonneg, fun u hu v hv ↦ by
        simpa only [domRestrict_apply, Subtype.dist_eq, Real.dist_eq] using
          ⟨hqie.le_dist ⟨u, hsub hu⟩ ⟨v, hsub hv⟩, hqie.dist_le ⟨u, hsub hu⟩ ⟨v, hsub hv⟩⟩⟩

/-! #### Concrete Positive and Negative Witnesses on $\mathbb{R}$ -/

/-- Positive segment witness: $t \mapsto t^2$ is an unparameterized $(1, 0)$-quasi-geodesic on
$[0, b]$ ($b \ge 0$) via $\varphi = \sqrt{\cdot}$, separating the notion from
`Metric.IsQuasiGeodesic` (cf. `Metric.not_isQuasiGeodesic_sq_real`). -/
theorem isUnparameterizedQuasiGeodesic_sq_real {b : ℝ} (hb : 0 ≤ b) :
    IsUnparameterizedQuasiGeodesic 1 0 (fun t : ℝ ↦ t ^ 2) 0 b := by
  refine ⟨hb, 0, b ^ 2, Real.sqrt, sq_nonneg b, Real.continuous_sqrt.continuousOn,
    fun _ _ _ _ huv ↦ Real.sqrt_le_sqrt huv, Real.sqrt_zero, Real.sqrt_sq hb,
    sq_nonneg b, le_rfl, le_rfl, fun u hu v hv ↦ ?_⟩
  simp only [Function.comp_apply, Real.sq_sqrt hu.1, Real.sq_sqrt hv.1, inv_one, one_mul,
    sub_zero, add_zero, Real.dist_eq]
  exact ⟨le_rfl, le_rfl⟩

/-- Positive ray witness: $t \mapsto t^2$ is an unparameterized $(1, 0)$-quasi-geodesic ray on
$[0, \infty)$ via $\varphi = \sqrt{\cdot}$. -/
theorem isUnparameterizedQuasiGeodesicRay_sq_real :
    IsUnparameterizedQuasiGeodesicRay 1 0 (fun t : ℝ ↦ t ^ 2) := by
  refine ⟨Real.sqrt, Real.continuous_sqrt.continuousOn,
    fun _ _ _ _ huv ↦ Real.sqrt_le_sqrt huv, Real.sqrt_zero,
    fun y hy ↦ ⟨y ^ 2, sq_nonneg y, Real.sqrt_sq hy⟩, le_rfl, le_rfl, fun u v ↦ ?_⟩
  simp only [domRestrict_apply, Function.comp_apply, Real.sq_sqrt u.2, Real.sq_sqrt v.2,
    inv_one, one_mul, sub_zero, add_zero, Subtype.dist_eq, Real.dist_eq]
  exact ⟨le_rfl, le_rfl⟩

/-- Positive line witness: $t \mapsto \mathrm{sgn}(t)\, t^2$ is an unparameterized
$(1, 0)$-quasi-geodesic line on $\mathbb{R}$. -/
theorem isUnparameterizedQuasiGeodesicLine_signed_sq_real :
    IsUnparameterizedQuasiGeodesicLine 1 0 (fun t : ℝ ↦ if 0 ≤ t then t ^ 2 else -(t ^ 2)) := by
  let φ : ℝ → ℝ := fun u ↦ if 0 ≤ u then Real.sqrt u else -Real.sqrt (-u)
  have hcont : Continuous φ :=
    Continuous.if_le Real.continuous_sqrt (Real.continuous_sqrt.comp continuous_neg).neg
      continuous_const continuous_id fun u hu ↦ by have h0 : u = 0 := hu.symm; simp [h0]
  have hmono : Monotone φ := fun u v huv ↦ by
    simp only [φ]
    split_ifs with hu hv hv
    · exact Real.sqrt_le_sqrt huv
    · linarith
    · linarith [Real.sqrt_nonneg (-u), Real.sqrt_nonneg v]
    · exact neg_le_neg (Real.sqrt_le_sqrt (by linarith))
  have hsurj : Function.Surjective φ := fun y ↦ by
    by_cases hy : 0 ≤ y
    · exact ⟨y ^ 2, by simp [φ, sq_nonneg y, Real.sqrt_sq hy]⟩
    · have hyn : 0 < -y := by linarith
      refine ⟨-(y ^ 2), ?_⟩
      have hneg : ¬ (0 ≤ -(y ^ 2)) := by nlinarith
      simp only [φ, hneg, ↓reduceIte, neg_neg]
      rw [show y ^ 2 = (-y) ^ 2 by ring, Real.sqrt_sq hyn.le, neg_neg]
  have hcomp : ∀ u : ℝ, (if 0 ≤ φ u then (φ u) ^ 2 else -((φ u) ^ 2)) = u := fun u ↦ by
    by_cases hu : 0 ≤ u
    · simp only [φ, hu, ↓reduceIte, Real.sqrt_nonneg u, Real.sq_sqrt hu]
    · have hun : 0 < -u := by linarith
      have hneg : ¬ (0 ≤ -Real.sqrt (-u)) := by linarith [Real.sqrt_pos.mpr hun]
      simp only [φ, hu, ↓reduceIte, hneg, neg_sq, Real.sq_sqrt hun.le, neg_neg]
  refine ⟨φ, hcont, hmono, hsurj, le_rfl, le_rfl, fun u v ↦ ?_⟩
  simp only [Function.comp_apply, hcomp u, hcomp v, inv_one, one_mul, sub_zero, add_zero]
  exact ⟨le_rfl, le_rfl⟩

/-- Quantitative backtracking obstruction: if $t \mapsto |t - R|$ ($R > 0$) is an unparameterized
$(K, C)$-quasi-geodesic on $[0, 2R]$, then $2 R \le (K^2 + 2) C$. -/
theorem le_of_isUnparameterizedQuasiGeodesic_abs_sub {R : ℝ} (hR : 0 < R)
    (h : IsUnparameterizedQuasiGeodesic K C (fun t : ℝ ↦ |t - R|) 0 (2 * R)) :
    2 * R ≤ (K ^ 2 + 2) * C := by
  obtain ⟨_, s, t, φ, hst, hcont, _, hφs, hφt, hqg⟩ := h
  have hK : 0 < K := zero_lt_one.trans_le hqg.2.1
  obtain ⟨m, hm, hφm⟩ := intermediate_value_Icc hst hcont
    (by rw [hφs, hφt]; exact ⟨hR.le, by linarith⟩ : R ∈ Icc (φ s) (φ t))
  have hst_lo := hqg.le_dist (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
  have hdist_st : dist (|φ s - R|) (|φ t - R|) = 0 := by
    rw [hφs, hφt, zero_sub, abs_neg, abs_of_pos hR, show 2 * R - R = R by ring,
      abs_of_pos hR, dist_self]
  simp only [Function.comp_apply] at hst_lo
  rw [hdist_st, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at hst_lo
  have hts_le : t - s ≤ K * C := by
    have := mul_le_mul_of_nonneg_left (by linarith : K⁻¹ * (t - s) ≤ C) hK.le
    rwa [mul_inv_cancel_left₀ hK.ne'] at this
  have hsm_hi := hqg.dist_le (left_mem_Icc.mpr hst) hm
  have hmt_hi := hqg.dist_le hm (right_mem_Icc.mpr hst)
  simp only [Function.comp_apply] at hsm_hi hmt_hi
  rw [hφs, hφm, zero_sub, abs_neg, abs_of_pos hR, sub_self, abs_zero, Real.dist_eq,
    sub_zero, abs_of_pos hR, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hm.1)] at hsm_hi
  rw [hφm, hφt, sub_self, abs_zero, show 2 * R - R = R by ring, abs_of_pos hR,
    Real.dist_eq, zero_sub, abs_neg, abs_of_pos hR, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hm.2)] at hmt_hi
  have := mul_le_mul_of_nonneg_left hts_le hK.le
  nlinarith

/-- Sharp negative witness: the backtracking loop $t \mapsto |t - 1/2|$ on $[0, 1]$ fails to be
an unparameterized $(K, C)$-quasi-geodesic whenever $(K^2 + 2) C < 1$. -/
theorem not_isUnparameterizedQuasiGeodesic_backtrack_half (hKC : (K ^ 2 + 2) * C < 1) :
    ¬ IsUnparameterizedQuasiGeodesic K C (fun t : ℝ ↦ |t - 1 / 2|) 0 1 := fun h ↦ by
  have h' : IsUnparameterizedQuasiGeodesic K C (fun t : ℝ ↦ |t - 1 / 2|) 0 (2 * (1 / 2)) := by
    simpa only [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using h
  linarith [le_of_isUnparameterizedQuasiGeodesic_abs_sub (R := 1 / 2) (by norm_num) h']

/-- Negative witness specialized to $K = 1$ and $C < 1/4$. -/
theorem not_isUnparameterizedQuasiGeodesic_backtrack_one (hC : C < 1 / 4) :
    ¬ IsUnparameterizedQuasiGeodesic 1 C (fun t : ℝ ↦ |t - 1 / 2|) 0 1 :=
  not_isUnparameterizedQuasiGeodesic_backtrack_half (by linarith)

/-- Negative witness for $C = 0$ and arbitrary $K$. -/
theorem not_isUnparameterizedQuasiGeodesic_backtrack_zero (K : ℝ) :
    ¬ IsUnparameterizedQuasiGeodesic K 0 (fun t : ℝ ↦ |t - 1 / 2|) 0 1 :=
  not_isUnparameterizedQuasiGeodesic_backtrack_half (by norm_num)

/-- Negative line witness: $t \mapsto |t|$ on $\mathbb{R}$ is not an unparameterized
$(K, C)$-quasi-geodesic line for any $K, C \in \mathbb{R}$. -/
theorem not_isUnparameterizedQuasiGeodesicLine_abs (K C : ℝ) :
    ¬ IsUnparameterizedQuasiGeodesicLine K C (fun t : ℝ ↦ |t|) := fun h ↦ by
  have ⟨_, _, _, _, hqie⟩ := h
  let R : ℝ := (K ^ 2 + 2) * C + 1
  have hR : 0 < R := by have := hqie.one_le; have := hqie.nonneg; positivity
  have hseg := h.toSegment (a := -R) (b := R) (by linarith)
  have hshift : IsUnparameterizedQuasiGeodesic K C (fun t : ℝ ↦ |t - R|) 0 (2 * R) :=
    hseg.comp_reparam_of_rightInverse (ψ := fun t ↦ t - R) (fun u ↦ u + R) (by linarith)
      (continuous_id.add continuous_const).continuousOn (fun _ _ _ _ huv ↦ by linarith)
      (by ring) (by ring) (fun _ _ ↦ by ring)
  linarith [le_of_isUnparameterizedQuasiGeodesic_abs_sub hR hshift]

/-- Any bounded curve on $[0, \infty)$ fails to be an unparameterized quasi-geodesic ray. -/
theorem not_isUnparameterizedQuasiGeodesicRay_of_bounded {M : ℝ}
    (hbdd : ∀ t ≥ 0, ∀ t' ≥ 0, dist (γ t) (γ t') ≤ M) :
    ¬ IsUnparameterizedQuasiGeodesicRay K C γ := by
  rintro ⟨φ, _, hmono, h0, _, hqie⟩
  have hK : 0 < K := hqie.pos
  have hφ_nn : ∀ u ≥ 0, 0 ≤ φ u := fun u hu ↦ by rw [← h0]; exact hmono le_rfl hu hu
  let u : ℝ := max 0 (K * (M + C)) + 1
  have hu : 0 ≤ u := by linarith [le_max_left 0 (K * (M + C))]
  have hlo := hqie.le_dist ⟨u, hu⟩ ⟨0, le_rfl⟩
  simp only [domRestrict_apply, Function.comp_apply, Subtype.dist_eq, Real.dist_eq,
    sub_zero, abs_of_nonneg hu] at hlo
  have hdm := hbdd (φ u) (hφ_nn u hu) (φ 0) (hφ_nn 0 le_rfl)
  have hm := mul_le_mul_of_nonneg_left (by linarith : K⁻¹ * u ≤ M + C) hK.le
  rw [mul_inv_cancel_left₀ hK.ne'] at hm
  linarith [le_max_right 0 (K * (M + C))]

/-- Negative ray witness: $t \mapsto t / (1 + t)$ on $[0, \infty)$ is not an unparameterized
$(K, C)$-quasi-geodesic ray for any $K, C$. -/
theorem not_isUnparameterizedQuasiGeodesicRay_div_one_add (K C : ℝ) :
    ¬ IsUnparameterizedQuasiGeodesicRay K C (fun t : ℝ ↦ t / (1 + t)) :=
  not_isUnparameterizedQuasiGeodesicRay_of_bounded (M := 1) fun t ht t' ht' ↦ by
    have h1 : 0 ≤ t / (1 + t) := div_nonneg ht (by linarith)
    have h2 : t / (1 + t) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h3 : 0 ≤ t' / (1 + t') := div_nonneg ht' (by linarith)
    have h4 : t' / (1 + t') ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    rw [Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith⟩

end UnparameterizedQuasiGeodesics

/-! ### Masur–Minsky Threshold Cutoff Calculus -/

section ThresholdCutoff

/-- The Masur–Minsky threshold cutoff $\lfloor x \rfloor_A$: equal to $x$ if $A \le x$, else $0$. -/
noncomputable def thresholdCutoff (A x : ℝ) : ℝ :=
  if A ≤ x then x else 0

theorem thresholdCutoff_def (A x : ℝ) : thresholdCutoff A x = if A ≤ x then x else 0 := rfl

@[simp, grind =]
theorem thresholdCutoff_of_le {A x : ℝ} (h : A ≤ x) : thresholdCutoff A x = x := by
  simp only [thresholdCutoff, h, ↓reduceIte]

@[simp, grind =]
theorem thresholdCutoff_of_lt {A x : ℝ} (h : x < A) : thresholdCutoff A x = 0 := by
  simp only [thresholdCutoff, not_le.mpr h, ↓reduceIte]

/-- Evaluating `Metric.thresholdCutoff` at its own threshold returns the threshold itself. -/
@[grind =]
theorem thresholdCutoff_self (A : ℝ) : thresholdCutoff A A = A :=
  thresholdCutoff_of_le le_rfl

/-- For $A \ge 0$, $\lfloor x \rfloor_A \ge 0$ for all $x \in \mathbb{R}$. -/
theorem thresholdCutoff_nonneg {A x : ℝ} (hA : 0 ≤ A) : 0 ≤ thresholdCutoff A x := by
  by_cases h : A ≤ x
  · rw [thresholdCutoff_of_le h]; exact hA.trans h
  · rw [thresholdCutoff_of_lt (lt_of_not_ge h)]

/-- For $x \ge 0$, $\lfloor x \rfloor_A \le x$. -/
theorem thresholdCutoff_le_self {A x : ℝ} (hx : 0 ≤ x) : thresholdCutoff A x ≤ x := by
  by_cases h : A ≤ x
  · rw [thresholdCutoff_of_le h]
  · rw [thresholdCutoff_of_lt (lt_of_not_ge h)]; exact hx

/-- For $A \ge 0$, $x \le \lfloor x \rfloor_A + A$. -/
theorem le_thresholdCutoff_add {A x : ℝ} (hA : 0 ≤ A) : x ≤ thresholdCutoff A x + A := by
  by_cases h : A ≤ x
  · rw [thresholdCutoff_of_le h]; linarith
  · rw [thresholdCutoff_of_lt (lt_of_not_ge h)]; linarith [lt_of_not_ge h]

/-- For $A \ge 0$, $x \mapsto \lfloor x \rfloor_A$ is monotone on $\mathbb{R}$. -/
theorem thresholdCutoff_mono {A : ℝ} (hA : 0 ≤ A) : Monotone (thresholdCutoff A) := fun x y hxy ↦ by
  by_cases hx : A ≤ x
  · rw [thresholdCutoff_of_le hx, thresholdCutoff_of_le (hx.trans hxy)]; exact hxy
  · rw [thresholdCutoff_of_lt (lt_of_not_ge hx)]; exact thresholdCutoff_nonneg hA

/-- For $0 \le A \le B$, $\lfloor x \rfloor_B \le \lfloor x \rfloor_A$. -/
theorem thresholdCutoff_anti_left {A B x : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) :
    thresholdCutoff B x ≤ thresholdCutoff A x := by
  by_cases hB : B ≤ x
  · rw [thresholdCutoff_of_le hB, thresholdCutoff_of_le (hAB.trans hB)]
  · rw [thresholdCutoff_of_lt (lt_of_not_ge hB)]; exact thresholdCutoff_nonneg hA

/-- Positive scaling: for $c > 0$, $\lfloor c x \rfloor_A = c \lfloor x \rfloor_{A / c}$. -/
theorem thresholdCutoff_mul_pos {A c x : ℝ} (hc : 0 < c) :
    thresholdCutoff A (c * x) = c * thresholdCutoff (A / c) x := by
  by_cases h : A / c ≤ x
  · rw [thresholdCutoff_of_le (by linarith [(div_le_iff₀ hc).mp h]), thresholdCutoff_of_le h]
  · rw [thresholdCutoff_of_lt (by linarith [(lt_div_iff₀ hc).mp (lt_of_not_ge h)]),
      thresholdCutoff_of_lt (lt_of_not_ge h), mul_zero]

/-- Halving identity: $\lfloor x / 2 \rfloor_A = \frac{1}{2} \lfloor x \rfloor_{2A}$. -/
theorem thresholdCutoff_half (A x : ℝ) :
    thresholdCutoff A (x / 2) = (1 / 2) * thresholdCutoff (2 * A) x := by
  have h := thresholdCutoff_mul_pos (A := A) (c := (1 / 2 : ℝ)) (x := x) (by norm_num)
  rwa [show (1 / 2 : ℝ) * x = x / 2 by ring, show A / (1 / 2 : ℝ) = 2 * A by ring] at h

/-- Sharp half-cutoff transfer: for $A \ge 0$,
$\frac{1}{2} \lfloor x \rfloor_{2A} \le \lfloor x - A \rfloor_A$. -/
theorem thresholdCutoff_half_le_sub_half {A x : ℝ} (hA : 0 ≤ A) :
    (1 / 2) * thresholdCutoff (2 * A) x ≤ thresholdCutoff A (x - A) := by
  by_cases hx : 2 * A ≤ x
  · rw [thresholdCutoff_of_le hx, thresholdCutoff_of_le (by linarith : A ≤ x - A)]; linarith
  · rw [thresholdCutoff_of_lt (lt_of_not_ge hx), mul_zero]; exact thresholdCutoff_nonneg hA

/-- **Sharp reverse-triangle cutoff transfer**: if $0 \le C \le A$ and $x - C \le y$, then
$\frac{1}{2} \lfloor x \rfloor_{2A} \le \lfloor y \rfloor_A$. -/
theorem half_mul_thresholdCutoff_two_mul_le_of_sub_le {A C x y : ℝ}
    (hC : 0 ≤ C) (hCA : C ≤ A) (hxy : x - C ≤ y) :
    (1 / 2) * thresholdCutoff (2 * A) x ≤ thresholdCutoff A y :=
  (thresholdCutoff_half_le_sub_half (hC.trans hCA)).trans
    (thresholdCutoff_mono (hC.trans hCA) (by linarith))

/-- Corollary under the stronger hypothesis $2 C \le A$. -/
theorem half_mul_thresholdCutoff_two_mul_le_of_two_mul_le {A C x y : ℝ}
    (hC : 0 ≤ C) (hCA : 2 * C ≤ A) (hxy : x - C ≤ y) :
    (1 / 2) * thresholdCutoff (2 * A) x ≤ thresholdCutoff A y :=
  half_mul_thresholdCutoff_two_mul_le_of_sub_le hC (by linarith) hxy

/-- **Affine cutoff lower bound**: if $c > 0$, $0 \le C \le A$, and $c x - C \le y$, then
$\frac{c}{2} \lfloor x \rfloor_{2 A / c} \le \lfloor y \rfloor_A$. -/
theorem half_mul_thresholdCutoff_le_of_affine {A C c x y : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hCA : C ≤ A) (hxy : c * x - C ≤ y) :
    (c / 2) * thresholdCutoff (2 * A / c) x ≤ thresholdCutoff A y := by
  have h := half_mul_thresholdCutoff_two_mul_le_of_sub_le hC hCA hxy
  rw [thresholdCutoff_mul_pos hc] at h; linarith

/-- Inverse-affine cutoff lower bound: if $K > 0$, $0 \le C \le A$, and $K^{-1} x - C \le y$,
then $(2 K)^{-1} \lfloor x \rfloor_{2 K A} \le \lfloor y \rfloor_A$. -/
theorem inv_two_mul_thresholdCutoff_le_of_inv_affine {A C K x y : ℝ}
    (hK : 0 < K) (hC : 0 ≤ C) (hCA : C ≤ A) (hxy : K⁻¹ * x - C ≤ y) :
    (2 * K)⁻¹ * thresholdCutoff (2 * K * A) x ≤ thresholdCutoff A y := by
  have h := half_mul_thresholdCutoff_le_of_affine (inv_pos.mpr hK) hC hCA hxy
  rwa [show K⁻¹ / 2 = (2 * K)⁻¹ by field_simp [hK.ne'],
    show 2 * A / K⁻¹ = 2 * K * A by field_simp [hK.ne']] at h

/-- Sharpness witness: dropping $C \le A$ breaks reverse-triangle cutoff transfer. -/
theorem not_half_mul_thresholdCutoff_of_lt :
    ¬ ((1 / 2 : ℝ) * thresholdCutoff (2 * 1) 2 ≤ thresholdCutoff 1 0) := by
  rw [show (2 : ℝ) * 1 = 2 by norm_num, thresholdCutoff_self,
    thresholdCutoff_of_lt (by norm_num : (0 : ℝ) < 1)]
  norm_num

/-- Sharpness witness: dropping $0 \le A$ breaks monotonicity of `Metric.thresholdCutoff`. -/
theorem not_thresholdCutoff_mono_of_neg : ¬ Monotone (thresholdCutoff (-2)) := fun h ↦ by
  have hle := h (by norm_num : (-3 : ℝ) ≤ -1)
  rw [thresholdCutoff_of_lt (by norm_num : (-3 : ℝ) < -2),
    thresholdCutoff_of_le (by norm_num : (-2 : ℝ) ≤ -1)] at hle
  norm_num at hle

end ThresholdCutoff

/-! ### Abstract Reverse-Triangle Coarse Monotonicity Theorem -/

section ThresholdCoarseMonotonicity

private lemma coarse_mono_conventionA_of_half_le
    {sum_s sum_t dist_s dist_t K₁ K₂ K₃ K₄ : ℝ} (hK₁ : 0 < K₁) (hK₃ : 0 < K₃)
    (hhalf : (1 / 2) * sum_s ≤ sum_t)
    (ht : K₁⁻¹ * (sum_t - K₂) ≤ dist_t) (hs : K₃⁻¹ * dist_s - K₄ ≤ sum_s) :
    (2 * K₁ * K₃)⁻¹ * (dist_s - K₃ * K₄ - 2 * K₃ * K₂) ≤ dist_t := by
  have hm := mul_le_mul_of_nonneg_left
    (by linarith : (1 / 2) * (K₃⁻¹ * dist_s - K₄) - K₂ ≤ sum_t - K₂) (inv_nonneg.mpr hK₁.le)
  have heq : K₁⁻¹ * ((1 / 2) * (K₃⁻¹ * dist_s - K₄) - K₂) =
      (2 * K₁ * K₃)⁻¹ * (dist_s - K₃ * K₄ - 2 * K₃ * K₂) := by field_simp [hK₁.ne', hK₃.ne']
  rw [heq] at hm; exact hm.trans ht

private lemma coarse_mono_conventionB_of_half_le
    {sum_s sum_t dist_s dist_t K₁ K₂ K₃ K₄ : ℝ} (hK₁ : 0 < K₁) (hK₃ : 0 < K₃)
    (hhalf : (1 / 2) * sum_s ≤ sum_t)
    (ht : K₁⁻¹ * sum_t - K₂ ≤ dist_t) (hs : dist_s ≤ K₃ * sum_s + K₄) :
    (2 * K₁ * K₃)⁻¹ * dist_s - (K₄ / (2 * K₁ * K₃) + K₂) ≤ dist_t := by
  have hs' : K₃⁻¹ * (dist_s - K₄) ≤ sum_s := by
    have := mul_le_mul_of_nonneg_left (by linarith : dist_s - K₄ ≤ K₃ * sum_s)
      (inv_nonneg.mpr hK₃.le)
    rwa [inv_mul_cancel_left₀ hK₃.ne'] at this
  have hm := mul_le_mul_of_nonneg_left
    (by linarith : (1 / 2) * (K₃⁻¹ * (dist_s - K₄)) ≤ sum_t) (inv_nonneg.mpr hK₁.le)
  have heq : K₁⁻¹ * ((1 / 2) * (K₃⁻¹ * (dist_s - K₄))) - K₂ =
      (2 * K₁ * K₃)⁻¹ * dist_s - (K₄ / (2 * K₁ * K₃) + K₂) := by
    field_simp [hK₁.ne', hK₃.ne']; ring
  linarith

/-- Finite-sum threshold cutoff transfer over any `Finset ι`. -/
theorem half_mul_sum_thresholdCutoff_le {ι : Type*} (S : Finset ι) {d_s d_t : ι → ℝ} {A C : ℝ}
    (hC : 0 ≤ C) (hCA : C ≤ A) (hpt : ∀ i ∈ S, d_s i - C ≤ d_t i) :
    (1 / 2) * (∑ i ∈ S, thresholdCutoff (2 * A) (d_s i)) ≤
      ∑ i ∈ S, thresholdCutoff A (d_t i) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi ↦ half_mul_thresholdCutoff_two_mul_le_of_sub_le hC hCA (hpt i hi)

/-- Infinite-sum (`tsum`) threshold cutoff transfer for `Summable` families. -/
theorem half_mul_tsum_thresholdCutoff_le {ι : Type*} {d_s d_t : ι → ℝ} {A C : ℝ}
    (hC : 0 ≤ C) (hCA : C ≤ A) (hpt : ∀ i, d_s i - C ≤ d_t i)
    (hs_sum : Summable fun i ↦ thresholdCutoff (2 * A) (d_s i))
    (ht_sum : Summable fun i ↦ thresholdCutoff A (d_t i)) :
    (1 / 2) * (∑' i, thresholdCutoff (2 * A) (d_s i)) ≤
      ∑' i, thresholdCutoff A (d_t i) := by
  rw [← tsum_mul_left]
  exact (hs_sum.mul_left (1 / 2)).tsum_le_tsum
    (fun i ↦ half_mul_thresholdCutoff_two_mul_le_of_sub_le hC hCA (hpt i)) ht_sum

/-- **Abstract Reverse-Triangle Coarse Monotonicity Theorem (finite sum, Convention A)**:
exact factored-error lower bound with `- 2 * K₃ * K₂`. -/
theorem thresholdCutoff_sum_coarse_mono_conventionA {ι : Type*} (S : Finset ι)
    {d_s d_t : ι → ℝ} {dist_s dist_t A C K₁ K₂ K₃ K₄ : ℝ}
    (hK₁ : 0 < K₁) (hK₃ : 0 < K₃) (hC : 0 ≤ C) (hCA : C ≤ A)
    (hpt : ∀ i ∈ S, d_s i - C ≤ d_t i)
    (ht : K₁⁻¹ * ((∑ i ∈ S, thresholdCutoff A (d_t i)) - K₂) ≤ dist_t)
    (hs : K₃⁻¹ * dist_s - K₄ ≤ ∑ i ∈ S, thresholdCutoff (2 * A) (d_s i)) :
    (2 * K₁ * K₃)⁻¹ * (dist_s - K₃ * K₄ - 2 * K₃ * K₂) ≤ dist_t :=
  coarse_mono_conventionA_of_half_le hK₁ hK₃ (half_mul_sum_thresholdCutoff_le S hC hCA hpt) ht hs

/-- **Abstract Reverse-Triangle Coarse Monotonicity Theorem (finite sum, Convention B)**:
unfactored-error lower bound. -/
theorem thresholdCutoff_sum_coarse_mono_conventionB {ι : Type*} (S : Finset ι)
    {d_s d_t : ι → ℝ} {dist_s dist_t A C K₁ K₂ K₃ K₄ : ℝ}
    (hK₁ : 0 < K₁) (hK₃ : 0 < K₃) (hC : 0 ≤ C) (hCA : C ≤ A)
    (hpt : ∀ i ∈ S, d_s i - C ≤ d_t i)
    (ht : K₁⁻¹ * (∑ i ∈ S, thresholdCutoff A (d_t i)) - K₂ ≤ dist_t)
    (hs : dist_s ≤ K₃ * (∑ i ∈ S, thresholdCutoff (2 * A) (d_s i)) + K₄) :
    (2 * K₁ * K₃)⁻¹ * dist_s - (K₄ / (2 * K₁ * K₃) + K₂) ≤ dist_t :=
  coarse_mono_conventionB_of_half_le hK₁ hK₃ (half_mul_sum_thresholdCutoff_le S hC hCA hpt) ht hs

/-- **Abstract Reverse-Triangle Coarse Monotonicity Theorem (`tsum`, Convention A)**:
`Summable` version over an arbitrary index type $\iota$. -/
theorem thresholdCutoff_tsum_coarse_mono_conventionA {ι : Type*}
    {d_s d_t : ι → ℝ} {dist_s dist_t A C K₁ K₂ K₃ K₄ : ℝ}
    (hK₁ : 0 < K₁) (hK₃ : 0 < K₃) (hC : 0 ≤ C) (hCA : C ≤ A)
    (hpt : ∀ i, d_s i - C ≤ d_t i)
    (hs_sum : Summable fun i ↦ thresholdCutoff (2 * A) (d_s i))
    (ht_sum : Summable fun i ↦ thresholdCutoff A (d_t i))
    (ht : K₁⁻¹ * ((∑' i, thresholdCutoff A (d_t i)) - K₂) ≤ dist_t)
    (hs : K₃⁻¹ * dist_s - K₄ ≤ ∑' i, thresholdCutoff (2 * A) (d_s i)) :
    (2 * K₁ * K₃)⁻¹ * (dist_s - K₃ * K₄ - 2 * K₃ * K₂) ≤ dist_t :=
  coarse_mono_conventionA_of_half_le hK₁ hK₃
    (half_mul_tsum_thresholdCutoff_le hC hCA hpt hs_sum ht_sum) ht hs

/-- **Abstract Reverse-Triangle Coarse Monotonicity Theorem (`tsum`, Convention B)**:
`Summable` version over an arbitrary index type $\iota$. -/
theorem thresholdCutoff_tsum_coarse_mono_conventionB {ι : Type*}
    {d_s d_t : ι → ℝ} {dist_s dist_t A C K₁ K₂ K₃ K₄ : ℝ}
    (hK₁ : 0 < K₁) (hK₃ : 0 < K₃) (hC : 0 ≤ C) (hCA : C ≤ A)
    (hpt : ∀ i, d_s i - C ≤ d_t i)
    (hs_sum : Summable fun i ↦ thresholdCutoff (2 * A) (d_s i))
    (ht_sum : Summable fun i ↦ thresholdCutoff A (d_t i))
    (ht : K₁⁻¹ * (∑' i, thresholdCutoff A (d_t i)) - K₂ ≤ dist_t)
    (hs : dist_s ≤ K₃ * (∑' i, thresholdCutoff (2 * A) (d_s i)) + K₄) :
    (2 * K₁ * K₃)⁻¹ * dist_s - (K₄ / (2 * K₁ * K₃) + K₂) ≤ dist_t :=
  coarse_mono_conventionB_of_half_le hK₁ hK₃
    (half_mul_tsum_thresholdCutoff_le hC hCA hpt hs_sum ht_sum) ht hs

/-! #### Witnesses and Sharpness for Coarse Monotonicity -/

/-- Positive nontrivial witness on `Fin 2` for finite-sum coarse monotonicity. -/
theorem thresholdCutoff_sum_coarse_mono_witness_fin_two :
    let d_s : Fin 2 → ℝ := ![40, 20]
    let d_t : Fin 2 → ℝ := ![30, 10]
    (∀ i ∈ (Finset.univ : Finset (Fin 2)), d_s i - 10 ≤ d_t i) ∧
      (1 : ℝ)⁻¹ * ((∑ i : Fin 2, thresholdCutoff 10 (d_t i)) - 5) ≤ 35 ∧
      (1 : ℝ)⁻¹ * 60 - 0 ≤ ∑ i : Fin 2, thresholdCutoff (2 * 10) (d_s i) ∧
      (2 * 1 * 1 : ℝ)⁻¹ * (60 - 1 * 0 - 2 * 1 * 5) ≤ 35 := by
  dsimp only
  have hsum_t : ∑ i : Fin 2, thresholdCutoff 10 (![30, 10] i) = 40 := by
    rw [Fin.sum_univ_two]; norm_num [thresholdCutoff]
  have hsum_s : ∑ i : Fin 2, thresholdCutoff (2 * 10) (![40, 20] i) = 60 := by
    rw [Fin.sum_univ_two]; norm_num [thresholdCutoff]
  have hpt : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ![40, 20] i - (10 : ℝ) ≤ ![30, 10] i :=
    fun i _ ↦ by fin_cases i <;> norm_num
  have ht : (1 : ℝ)⁻¹ * ((∑ i : Fin 2, thresholdCutoff 10 (![30, 10] i)) - 5) ≤ 35 := by
    rw [hsum_t]; norm_num
  have hs : (1 : ℝ)⁻¹ * 60 - 0 ≤ ∑ i : Fin 2, thresholdCutoff (2 * 10) (![40, 20] i) := by
    rw [hsum_s]; norm_num
  exact ⟨hpt, ht, hs, thresholdCutoff_sum_coarse_mono_conventionA Finset.univ
    zero_lt_one zero_lt_one (by norm_num) le_rfl hpt ht hs⟩

/-- Positive infinite-sum (`tsum`) witness over $\mathbb{N}$ satisfying both `Summable` guards
and Convention B. -/
theorem thresholdCutoff_tsum_coarse_mono_witness_nat :
    let d_s : ℕ → ℝ := fun n ↦ if n = 0 then 40 else if n = 1 then 20 else 0
    let d_t : ℕ → ℝ := fun n ↦ if n = 0 then 30 else if n = 1 then 10 else 0
    Summable (fun n ↦ thresholdCutoff (2 * 10) (d_s n)) ∧
      Summable (fun n ↦ thresholdCutoff 10 (d_t n)) ∧ (∀ n, d_s n - 10 ≤ d_t n) ∧
      (1 : ℝ)⁻¹ * (∑' n, thresholdCutoff 10 (d_t n)) - 5 ≤ 35 ∧
      60 ≤ 1 * (∑' n, thresholdCutoff (2 * 10) (d_s n)) + 0 ∧
      (2 * 1 * 1 : ℝ)⁻¹ * 60 - (0 / (2 * 1 * 1) + 5) ≤ 35 := by
  dsimp only
  let fs : ℕ → ℝ := fun n ↦ thresholdCutoff (2 * 10)
    (if n = 0 then 40 else if n = 1 then 20 else 0)
  let ft : ℕ → ℝ := fun n ↦ thresholdCutoff 10 (if n = 0 then 30 else if n = 1 then 10 else 0)
  have hsupp_s : ∀ n ∉ ({0, 1} : Finset ℕ), fs n = 0 := fun n hn ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [fs, hn.1, hn.2, thresholdCutoff]
  have hsupp_t : ∀ n ∉ ({0, 1} : Finset ℕ), ft n = 0 := fun n hn ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [ft, hn.1, hn.2, thresholdCutoff]
  have hsum_s : ∑' n, fs n = 60 := by
    rw [tsum_eq_sum hsupp_s, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
    norm_num [fs, thresholdCutoff]
  have hsum_t : ∑' n, ft n = 40 := by
    rw [tsum_eq_sum hsupp_t, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
    norm_num [ft, thresholdCutoff]
  have hss : Summable fs := summable_of_ne_finset_zero hsupp_s
  have hst : Summable ft := summable_of_ne_finset_zero hsupp_t
  have hpt : ∀ n : ℕ,
      (if n = 0 then (40 : ℝ) else if n = 1 then 20 else 0) - 10 ≤
        if n = 0 then 30 else if n = 1 then 10 else 0 := fun n ↦ by
    by_cases h0 : n = 0
    · subst h0; norm_num
    · by_cases h1 : n = 1
      · subst h1; norm_num
      · simp [h0, h1]
  have ht : (1 : ℝ)⁻¹ * (∑' n, ft n) - 5 ≤ 35 := by rw [hsum_t]; norm_num
  have hs : 60 ≤ 1 * (∑' n, fs n) + 0 := by rw [hsum_s]; norm_num
  exact ⟨hss, hst, hpt, ht, hs, thresholdCutoff_tsum_coarse_mono_conventionB
    zero_lt_one zero_lt_one (by norm_num) le_rfl hpt hss hst ht hs⟩

/-- **Sharpness counterexample for Convention A**: the exact term `- 2 * K₃ * K₂` cannot be
weakened to `- K₂`. On $S = \{0\}$ with $A = C = 10$, $K_1 = K_3 = 1$, $K_2 = 10$, $K_4 = 0$,
$d_s(0) = 20$, $d_t(0) = 10$, $\mathrm{dist}_s = 20$, $\mathrm{dist}_t = 0$, equality holds in
the corrected bound (`0 = 0`), while the naive bound gives `5 > 0`. -/
theorem not_conventionA_with_naive_sub_K₂ :
    ∃ (S : Finset ℕ) (d_s d_t : ℕ → ℝ) (dist_s dist_t A C K₁ K₂ K₃ K₄ : ℝ),
      0 < K₁ ∧ 0 < K₃ ∧ 0 ≤ C ∧ C ≤ A ∧ 0 ≤ dist_s ∧ 0 ≤ dist_t ∧
      (∀ i ∈ S, 0 ≤ d_s i ∧ 0 ≤ d_t i ∧ d_s i - C ≤ d_t i) ∧
      K₁⁻¹ * ((∑ i ∈ S, thresholdCutoff A (d_t i)) - K₂) ≤ dist_t ∧
      K₃⁻¹ * dist_s - K₄ ≤ ∑ i ∈ S, thresholdCutoff (2 * A) (d_s i) ∧
      (2 * K₁ * K₃)⁻¹ * (dist_s - K₃ * K₄ - 2 * K₃ * K₂) = dist_t ∧
      ¬ ((2 * K₁ * K₃)⁻¹ * (dist_s - K₃ * K₄ - K₂) ≤ dist_t) := by
  refine ⟨{0}, fun _ ↦ 20, fun _ ↦ 10, 20, 0, 10, 10, 1, 10, 1, 0,
    by norm_num, by norm_num, by norm_num, le_rfl, by norm_num, le_rfl,
    fun i _ ↦ ⟨by norm_num, by norm_num, by norm_num⟩, ?_, ?_, by norm_num, by norm_num⟩
  · simp [thresholdCutoff]
  · norm_num [thresholdCutoff]

/-- Negative sharpness witness for the `Summable` guard on `tsum`: without `Summable`,
`tsum` defaults to `0`, breaking the infinite-sum threshold cutoff transfer. -/
theorem not_tsum_thresholdCutoff_mono_without_summable :
    let d_s : ℕ → ℝ := fun n ↦ if n = 0 then 2 else 0
    let d_t : ℕ → ℝ := fun _ ↦ 2
    (∀ n, d_s n - 0 ≤ d_t n) ∧
      ¬ ((1 / 2 : ℝ) * (∑' n, thresholdCutoff (2 * 1) (d_s n)) ≤
        ∑' n, thresholdCutoff 1 (d_t n)) := by
  dsimp only
  have hs_val : ∑' n : ℕ, thresholdCutoff (2 * 1) (if n = 0 then 2 else 0) = 2 := by
    rw [tsum_eq_single 0]
    · norm_num [thresholdCutoff]
    · intro n hn; norm_num [hn, thresholdCutoff]
  have ht_not_sum : ¬ Summable (fun _ : ℕ ↦ thresholdCutoff 1 2) := fun h ↦ by
    have hlim := h.tendsto_cofinite_zero
    rw [show (fun _ : ℕ ↦ thresholdCutoff 1 2) = fun _ ↦ (2 : ℝ) by
      ext _; norm_num [thresholdCutoff]] at hlim
    have h2 : (2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    norm_num at h2
  refine ⟨fun n ↦ by by_cases h : n = 0 <;> simp [h], ?_⟩
  rw [hs_val, tsum_eq_zero_of_not_summable ht_not_sum]; norm_num

end ThresholdCoarseMonotonicity

end Metric

end
