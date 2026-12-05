module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Topology.MetricSpace.Holder

import PaperLib.Analysis.Holder.Interpolation

/-!
# Homogeneous Anisotropic Hölder Calculus and Mixed-Derivative Interpolation

This module develops homogeneous anisotropic Hölder seminorms on product spaces $X \times V$ and
quantitative interpolation inequalities for functions and mixed partial Fréchet derivatives:

1. **Directional translation differences and homogeneous anisotropic Hölder seminorms**:
   extended-nonnegative (`ℝ≥0∞`) and real-valued supremum norms and homogeneous Hölder seminorms
   along single variables and phase-space slices (`eSupNorm`, `eHomHolderSeminorm`,
   `eHomHolderFst`, `eHomHolderSnd`, `eAnisoHomHolder`, `supNorm`, `homHolderSeminorm`,
   `homHolderFst`, `homHolderSnd`, `anisoHomHolder`, `MemAnisoHomHolder`,
   `HasAnisoHomHolderBound`), exact equivalence with `HolderWith`, and continuity from finite
   seminorms.
2. **Bilinear Leibniz rules and log-convexity interpolation**:
   multiplicative product bounds in single-variable and slicewise homogeneous Hölder seminorms and
   interpolation between $L^{\infty}$ (`0`) and $\dot{C}^{\mu_1}$ seminorms.
3. **Mixed partial Fréchet derivatives and higher-order derivative interpolation**:
   Landau--Kolmogorov--Hölder interpolation bounds for `iteratedFDeriv` and
   `iteratedPartialFDeriv` on $X \times V$ via the recursive constants `derivInterpConst`.
-/

public section

noncomputable section

open Filter Metric Topology
open scoped ENNReal NNReal ContDiff

namespace FractionalKineticKernel

/-! ### 1. Translation Differences and Homogeneous Anisotropic Hölder Seminorms -/

section HolderDefs
variable {X Z V E : Type*}

/-- Single-variable translation difference $(\delta_a u)(v) = u(v) - u(v - a)$. -/
def transDiff [Sub V] [Sub E] (a : V) (u : V → E) (v : V) : E := u v - u (v - a)

theorem transDiff_def [Sub V] [Sub E] (a : V) (u : V → E) :
    transDiff a u = fun v ↦ u v - u (v - a) := by rfl

@[simp, grind =] theorem transDiff_apply [Sub V] [Sub E] (a : V) (u : V → E) (v : V) :
    transDiff a u v = u v - u (v - a) := by rfl

@[simp, grind =] theorem transDiff_zero [AddGroup V] [AddGroup E] (u : V → E) :
    transDiff (0 : V) u = 0 := by ext v; simp

/-- Spatial translation difference $(\delta_a^x f)(x, v) = f(x, v) - f(x - a, v)$. -/
def transDiffFst [Sub X] [Sub E] (a : X) (f : X × V → E) (p : X × V) : E := f p - f (p.1 - a, p.2)

theorem transDiffFst_def [Sub X] [Sub E] (a : X) (f : X × V → E) :
    transDiffFst a f = fun p ↦ f p - f (p.1 - a, p.2) := by rfl

@[simp, grind =] theorem transDiffFst_apply [Sub X] [Sub E] (a : X) (f : X × V → E) (p : X × V) :
    transDiffFst a f p = f p - f (p.1 - a, p.2) := by rfl

/-- Velocity translation difference $(\delta_b^v f)(x, v) = f(x, v) - f(x, v - b)$. -/
def transDiffSnd [Sub V] [Sub E] (b : V) (f : X × V → E) (p : X × V) : E := f p - f (p.1, p.2 - b)

theorem transDiffSnd_def [Sub V] [Sub E] (b : V) (f : X × V → E) :
    transDiffSnd b f = fun p ↦ f p - f (p.1, p.2 - b) := by rfl

@[simp, grind =] theorem transDiffSnd_apply [Sub V] [Sub E] (b : V) (f : X × V → E) (p : X × V) :
    transDiffSnd b f p = f p - f (p.1, p.2 - b) := by rfl

/-- Extended-nonnegative supremum norm $\|g\|_{\infty} = \sup_{z \in Z} \|g(z)\|_e$. -/
def eSupNorm [ENorm E] (g : Z → E) : ℝ≥0∞ := ⨆ z : Z, ‖g z‖ₑ

theorem eSupNorm_def [ENorm E] (g : Z → E) : eSupNorm g = ⨆ z : Z, ‖g z‖ₑ := by rfl

theorem enorm_le_eSupNorm [ENorm E] (g : Z → E) (z : Z) : ‖g z‖ₑ ≤ eSupNorm g :=
  le_iSup (fun z ↦ ‖g z‖ₑ) z

@[simp, grind =] theorem eSupNorm_le_iff [ENorm E] {g : Z → E} {C : ℝ≥0∞} :
    eSupNorm g ≤ C ↔ ∀ z : Z, ‖g z‖ₑ ≤ C := iSup_le_iff

@[simp, grind =] theorem eSupNorm_zero [NormedAddCommGroup E] :
    eSupNorm (0 : Z → E) = 0 := by simp [eSupNorm]

@[simp] theorem eSupNorm_const [Nonempty Z] [ENorm E] (c : E) :
    eSupNorm (fun _ : Z ↦ c) = ‖c‖ₑ := ciSup_const

theorem eSupNorm_transDiff_le [Sub V] [SeminormedAddCommGroup E] (a : V) (u : V → E) :
    eSupNorm (transDiff a u) ≤ 2 * eSupNorm u := by
  rw [two_mul, eSupNorm_le_iff]
  exact fun v ↦ eNorm_sub_le.trans (add_le_add (enorm_le_eSupNorm u v) (enorm_le_eSupNorm u _))

/-- Real-valued supremum norm `(eSupNorm g).toReal`, guarded by `eSupNorm g < ⊤`. -/
def supNorm [ENorm E] (g : Z → E) : ℝ := (eSupNorm g).toReal

theorem supNorm_def [ENorm E] (g : Z → E) : supNorm g = (eSupNorm g).toReal := by rfl

theorem supNorm_nonneg [ENorm E] (g : Z → E) : 0 ≤ supNorm g := ENNReal.toReal_nonneg

theorem norm_le_supNorm [SeminormedAddCommGroup E] {g : Z → E} (hg : eSupNorm g < ⊤) (z : Z) :
    ‖g z‖ ≤ supNorm g := by
  rw [supNorm, ← ENNReal.ofReal_le_iff_le_toReal hg.ne, ofReal_norm]; exact enorm_le_eSupNorm g z

theorem eSupNorm_le_ofReal_iff [SeminormedAddCommGroup E] {g : Z → E} {M : ℝ} (hM : 0 ≤ M) :
    eSupNorm g ≤ ENNReal.ofReal M ↔ ∀ z : Z, ‖g z‖ ≤ M := by
  rw [eSupNorm_le_iff]
  refine ⟨fun h z ↦ (ENNReal.ofReal_le_ofReal_iff hM).mp ((ofReal_norm (g z)).trans_le (h z)),
    fun h z ↦ ?_⟩
  rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h z)

/-- Extended-nonnegative homogeneous $\mu$-Hölder seminorm
$[u]_{\dot{C}^{\mu}} = \sup_{a \neq 0} \|\delta_a u\|_{\infty} / \|a\|^{\mu} \in [0, \infty]$. -/
def eHomHolderSeminorm [NormedAddCommGroup V] [SeminormedAddCommGroup E]
    (μ : ℝ) (u : V → E) : ℝ≥0∞ := ⨆ (a : V) (_ : a ≠ 0), eSupNorm (transDiff a u) / ‖a‖ₑ ^ μ

theorem eHomHolderSeminorm_def [NormedAddCommGroup V] [SeminormedAddCommGroup E]
    (μ : ℝ) (u : V → E) :
    eHomHolderSeminorm μ u = ⨆ (a : V) (_ : a ≠ 0), eSupNorm (transDiff a u) / ‖a‖ₑ ^ μ := by rfl

private theorem enorm_rpow_ne_zero_and_ne_top [NormedAddCommGroup V] {a : V} (ha : a ≠ 0) (μ : ℝ) :
    ‖a‖ₑ ^ μ ≠ 0 ∧ ‖a‖ₑ ^ μ ≠ ⊤ := by
  have ha0 : ‖a‖ₑ ≠ 0 := by simpa using ha
  refine ⟨(ENNReal.rpow_pos (pos_iff_ne_zero.mpr ha0) eNorm_ne_top).ne', fun htop ↦ ?_⟩
  rcases ENNReal.rpow_eq_top_iff.mp htop with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact ha0 h1
  · exact eNorm_ne_top h1

@[simp, grind =] theorem eHomHolderSeminorm_le_iff [NormedAddCommGroup V]
    [SeminormedAddCommGroup E] {μ : ℝ} {u : V → E} {C : ℝ≥0∞} :
    eHomHolderSeminorm μ u ≤ C ↔
      ∀ (v a : V), a ≠ 0 → ‖u v - u (v - a)‖ₑ ≤ C * ‖a‖ₑ ^ μ := by
  simp only [eHomHolderSeminorm, iSup_le_iff]
  refine ⟨fun h v a ha ↦ ?_, fun h a ha ↦ ?_⟩
  · obtain ⟨hr0, hrt⟩ := enorm_rpow_ne_zero_and_ne_top ha μ
    exact (enorm_le_eSupNorm (transDiff a u) v).trans
      ((ENNReal.div_le_iff_le_mul (Or.inl hr0) (Or.inl hrt)).mp (h a ha))
  · obtain ⟨hr0, hrt⟩ := enorm_rpow_ne_zero_and_ne_top ha μ
    rw [ENNReal.div_le_iff_le_mul (Or.inl hr0) (Or.inl hrt), eSupNorm_le_iff]
    exact fun v ↦ h v a ha

theorem enorm_transDiff_le_eHomHolderSeminorm_mul [NormedAddCommGroup V] [SeminormedAddCommGroup E]
    (μ : ℝ) (u : V → E) (v : V) {a : V} (ha : a ≠ 0) :
    ‖transDiff a u v‖ₑ ≤ eHomHolderSeminorm μ u * ‖a‖ₑ ^ μ :=
  (eHomHolderSeminorm_le_iff.mp le_rfl) v a ha

/-- Exact equivalence between `HolderWith C r u` and `eHomHolderSeminorm (r : ℝ) u ≤ C`. -/
theorem holderWith_iff_eHomHolderSeminorm_le [NormedAddCommGroup V] [SeminormedAddCommGroup E]
    {C r : ℝ≥0} {u : V → E} : HolderWith C r u ↔ eHomHolderSeminorm (r : ℝ) u ≤ C := by
  rw [HolderWith, eHomHolderSeminorm_le_iff]
  refine ⟨fun h v a _ ↦ by simpa [eDist_eq_eNorm_sub, sub_sub_cancel] using h v (v - a),
    fun h x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; simp
  · simpa [eDist_eq_eNorm_sub, sub_sub_cancel] using h x (x - y) (sub_ne_zero.mpr hxy)

@[simp, grind =] theorem eHomHolderSeminorm_zero [NormedAddCommGroup V] [SeminormedAddCommGroup E]
    (μ : ℝ) : eHomHolderSeminorm μ (0 : V → E) = 0 := by
  rw [← nonpos_iff_eq_zero, eHomHolderSeminorm_le_iff]; intro v a _; simp

@[simp] theorem eHomHolderSeminorm_const [NormedAddCommGroup V] [SeminormedAddCommGroup E]
    (μ : ℝ) (c : E) : eHomHolderSeminorm μ (fun _ : V ↦ c) = 0 := by
  rw [← nonpos_iff_eq_zero, eHomHolderSeminorm_le_iff]; intro v a _; simp

/-- Real-valued single-variable homogeneous $\mu$-Hölder seminorm. -/
def homHolderSeminorm [NormedAddCommGroup V] [SeminormedAddCommGroup E]
    (μ : ℝ) (u : V → E) : ℝ := (eHomHolderSeminorm μ u).toReal

theorem homHolderSeminorm_def [NormedAddCommGroup V] [SeminormedAddCommGroup E]
    (μ : ℝ) (u : V → E) : homHolderSeminorm μ u = (eHomHolderSeminorm μ u).toReal := by rfl

theorem homHolderSeminorm_nonneg [NormedAddCommGroup V] [SeminormedAddCommGroup E]
    (μ : ℝ) (u : V → E) : 0 ≤ homHolderSeminorm μ u := ENNReal.toReal_nonneg

theorem eHomHolderSeminorm_le_ofReal_iff [NormedAddCommGroup V] [SeminormedAddCommGroup E]
    {μ C : ℝ} (hC : 0 ≤ C) {u : V → E} :
    eHomHolderSeminorm μ u ≤ ENNReal.ofReal C ↔
      ∀ (v a : V), a ≠ 0 → ‖u v - u (v - a)‖ ≤ C * ‖a‖ ^ μ := by
  rw [eHomHolderSeminorm_le_iff]
  refine ⟨fun h v a ha ↦ ?_, fun h v a ha ↦ ?_⟩
  · have h1 := h v a ha
    rw [← ofReal_norm, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr ha), ← ENNReal.ofReal_mul hC] at h1
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hC (Real.rpow_nonneg (norm_nonneg a) _))).mp h1
  · rw [← ofReal_norm, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr ha), ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (h v a ha)

theorem norm_transDiff_le_homHolderSeminorm_mul [NormedAddCommGroup V] [SeminormedAddCommGroup E]
    {μ : ℝ} {u : V → E} (hu : eHomHolderSeminorm μ u < ⊤) (v : V) {a : V} (ha : a ≠ 0) :
    ‖u v - u (v - a)‖ ≤ homHolderSeminorm μ u * ‖a‖ ^ μ :=
  (eHomHolderSeminorm_le_ofReal_iff (homHolderSeminorm_nonneg μ u)).mp
    (by rw [homHolderSeminorm, ENNReal.ofReal_toReal hu.ne]) v a ha

theorem norm_transDiff_le_homHolderSeminorm_mul_of_pos [NormedAddCommGroup V]
    [SeminormedAddCommGroup E] {μ : ℝ} (hμ : 0 < μ) {u : V → E}
    (hu : eHomHolderSeminorm μ u < ⊤) (v a : V) :
    ‖u v - u (v - a)‖ ≤ homHolderSeminorm μ u * ‖a‖ ^ μ := by
  by_cases ha : a = 0
  · subst ha; simp [Real.zero_rpow hμ.ne']
  · exact norm_transDiff_le_homHolderSeminorm_mul hu v ha

theorem continuous_of_eHomHolderSeminorm_lt_top [NormedAddCommGroup V] [SeminormedAddCommGroup E]
    {μ : ℝ} (hμ : 0 < μ) {u : V → E} (hu : eHomHolderSeminorm μ u < ⊤) : Continuous u := by
  let μnn : ℝ≥0 := ⟨μ, hμ.le⟩
  let Cnn : ℝ≥0 := ⟨homHolderSeminorm μ u, homHolderSeminorm_nonneg μ u⟩
  have hHW : HolderWith Cnn μnn u := by
    rw [holderWith_iff_eHomHolderSeminorm_le]
    have hof : (Cnn : ℝ≥0∞) = eHomHolderSeminorm μ u := by
      rw [← ENNReal.ofReal_toReal hu.ne, ENNReal.ofReal,
        Real.toNNReal_of_nonneg ENNReal.toReal_nonneg]; rfl
    exact (show (μnn : ℝ) = μ from rfl) ▸ hof.ge
  exact hHW.continuous (NNReal.coe_pos.mp hμ)

/-- Spatial homogeneous $\mu_x$-Hölder seminorm on $X \times V$. -/
def eHomHolderFst [NormedAddCommGroup X] [SeminormedAddCommGroup E]
    (μ_x : ℝ) (f : X × V → E) : ℝ≥0∞ := ⨆ v : V, eHomHolderSeminorm μ_x (fun x ↦ f (x, v))

theorem eHomHolderFst_def [NormedAddCommGroup X] [SeminormedAddCommGroup E]
    (μ_x : ℝ) (f : X × V → E) :
    eHomHolderFst μ_x f = ⨆ v : V, eHomHolderSeminorm μ_x (fun x ↦ f (x, v)) := by rfl

@[simp, grind =] theorem eHomHolderFst_le_iff [NormedAddCommGroup X] [SeminormedAddCommGroup E]
    {μ_x : ℝ} {f : X × V → E} {C : ℝ≥0∞} :
    eHomHolderFst μ_x f ≤ C ↔
      ∀ (p : X × V) (a : X), a ≠ 0 → ‖transDiffFst a f p‖ₑ ≤ C * ‖a‖ₑ ^ μ_x := by
  simp only [eHomHolderFst, iSup_le_iff, eHomHolderSeminorm_le_iff]
  exact ⟨fun h ⟨x, v⟩ a ha ↦ h v x a ha, fun h v x a ha ↦ h (x, v) a ha⟩

/-- Velocity homogeneous $\mu_v$-Hölder seminorm on $X \times V$. -/
def eHomHolderSnd [NormedAddCommGroup V] [SeminormedAddCommGroup E]
    (μ_v : ℝ) (f : X × V → E) : ℝ≥0∞ := ⨆ x : X, eHomHolderSeminorm μ_v (fun v ↦ f (x, v))

theorem eHomHolderSnd_def [NormedAddCommGroup V] [SeminormedAddCommGroup E]
    (μ_v : ℝ) (f : X × V → E) :
    eHomHolderSnd μ_v f = ⨆ x : X, eHomHolderSeminorm μ_v (fun v ↦ f (x, v)) := by rfl

@[simp, grind =] theorem eHomHolderSnd_le_iff [NormedAddCommGroup V] [SeminormedAddCommGroup E]
    {μ_v : ℝ} {f : X × V → E} {C : ℝ≥0∞} :
    eHomHolderSnd μ_v f ≤ C ↔
      ∀ (p : X × V) (b : V), b ≠ 0 → ‖transDiffSnd b f p‖ₑ ≤ C * ‖b‖ₑ ^ μ_v := by
  simp only [eHomHolderSnd, iSup_le_iff, eHomHolderSeminorm_le_iff]
  exact ⟨fun h ⟨x, v⟩ b hb ↦ h x v b hb, fun h x v b hb ↦ h (x, v) b hb⟩

/-- Extended-nonnegative anisotropic homogeneous $(\mu_x, \mu_v)$-Hölder seminorm. -/
def eAnisoHomHolder [NormedAddCommGroup X] [NormedAddCommGroup V] [SeminormedAddCommGroup E]
    (μ_x μ_v : ℝ) (f : X × V → E) : ℝ≥0∞ := eHomHolderFst μ_x f + eHomHolderSnd μ_v f

theorem eAnisoHomHolder_def [NormedAddCommGroup X] [NormedAddCommGroup V]
    [SeminormedAddCommGroup E] (μ_x μ_v : ℝ) (f : X × V → E) :
    eAnisoHomHolder μ_x μ_v f = eHomHolderFst μ_x f + eHomHolderSnd μ_v f := by rfl

/-- Real-valued spatial homogeneous $\mu_x$-Hölder seminorm on $X \times V$. -/
def homHolderFst [NormedAddCommGroup X] [SeminormedAddCommGroup E]
    (μ_x : ℝ) (f : X × V → E) : ℝ := (eHomHolderFst μ_x f).toReal

theorem homHolderFst_def [NormedAddCommGroup X] [SeminormedAddCommGroup E]
    (μ_x : ℝ) (f : X × V → E) : homHolderFst μ_x f = (eHomHolderFst μ_x f).toReal := by rfl

/-- Real-valued velocity homogeneous $\mu_v$-Hölder seminorm on $X \times V$. -/
def homHolderSnd [NormedAddCommGroup V] [SeminormedAddCommGroup E]
    (μ_v : ℝ) (f : X × V → E) : ℝ := (eHomHolderSnd μ_v f).toReal

theorem homHolderSnd_def [NormedAddCommGroup V] [SeminormedAddCommGroup E]
    (μ_v : ℝ) (f : X × V → E) : homHolderSnd μ_v f = (eHomHolderSnd μ_v f).toReal := by rfl

/-- Real-valued anisotropic homogeneous $(\mu_x, \mu_v)$-Hölder seminorm on $X \times V$. -/
def anisoHomHolder [NormedAddCommGroup X] [NormedAddCommGroup V] [SeminormedAddCommGroup E]
    (μ_x μ_v : ℝ) (f : X × V → E) : ℝ := homHolderFst μ_x f + homHolderSnd μ_v f

theorem anisoHomHolder_def [NormedAddCommGroup X] [NormedAddCommGroup V]
    [SeminormedAddCommGroup E] (μ_x μ_v : ℝ) (f : X × V → E) :
    anisoHomHolder μ_x μ_v f = homHolderFst μ_x f + homHolderSnd μ_v f := by rfl

/-- Predicate asserting finite anisotropic homogeneous $(\mu_x, \mu_v)$-Hölder seminorm. -/
def MemAnisoHomHolder [NormedAddCommGroup X] [NormedAddCommGroup V] [SeminormedAddCommGroup E]
    (μ_x μ_v : ℝ) (f : X × V → E) : Prop := eAnisoHomHolder μ_x μ_v f < ⊤

@[simp, grind =] theorem memAnisoHomHolder_iff [NormedAddCommGroup X] [NormedAddCommGroup V]
    [SeminormedAddCommGroup E] {μ_x μ_v : ℝ} {f : X × V → E} :
    MemAnisoHomHolder μ_x μ_v f ↔ eHomHolderFst μ_x f < ⊤ ∧ eHomHolderSnd μ_v f < ⊤ := by
  rw [MemAnisoHomHolder, eAnisoHomHolder, ENNReal.add_lt_top]

/-- Real-constant anisotropic homogeneous Hölder bound predicate on $X \times V$. -/
def HasAnisoHomHolderBound [NormedAddCommGroup X] [NormedAddCommGroup V]
    [SeminormedAddCommGroup E] (μ_x μ_v C_x C_v : ℝ) (f : X × V → E) : Prop :=
  0 ≤ C_x ∧ 0 ≤ C_v ∧
    eHomHolderFst μ_x f ≤ ENNReal.ofReal C_x ∧ eHomHolderSnd μ_v f ≤ ENNReal.ofReal C_v

theorem eHomHolderFst_le_ofReal_iff [NormedAddCommGroup X] [SeminormedAddCommGroup E]
    {μ_x C_x : ℝ} (hC : 0 ≤ C_x) {f : X × V → E} :
    eHomHolderFst μ_x f ≤ ENNReal.ofReal C_x ↔
      ∀ (p : X × V) (a : X), a ≠ 0 → ‖transDiffFst a f p‖ ≤ C_x * ‖a‖ ^ μ_x := by
  simp only [eHomHolderFst, iSup_le_iff, eHomHolderSeminorm_le_ofReal_iff hC]
  exact ⟨fun h ⟨x, v⟩ a ha ↦ h v x a ha, fun h v x a ha ↦ h (x, v) a ha⟩

theorem eHomHolderSnd_le_ofReal_iff [NormedAddCommGroup V] [SeminormedAddCommGroup E]
    {μ_v C_v : ℝ} (hC : 0 ≤ C_v) {f : X × V → E} :
    eHomHolderSnd μ_v f ≤ ENNReal.ofReal C_v ↔
      ∀ (p : X × V) (b : V), b ≠ 0 → ‖transDiffSnd b f p‖ ≤ C_v * ‖b‖ ^ μ_v := by
  simp only [eHomHolderSnd, iSup_le_iff, eHomHolderSeminorm_le_ofReal_iff hC]
  exact ⟨fun h ⟨x, v⟩ b hb ↦ h x v b hb, fun h x v b hb ↦ h (x, v) b hb⟩

@[simp, grind =] theorem hasAnisoHomHolderBound_iff [NormedAddCommGroup X] [NormedAddCommGroup V]
    [SeminormedAddCommGroup E] {μ_x μ_v C_x C_v : ℝ} {f : X × V → E} :
    HasAnisoHomHolderBound μ_x μ_v C_x C_v f ↔
      0 ≤ C_x ∧ 0 ≤ C_v ∧
        (∀ (p : X × V) (a : X), a ≠ 0 → ‖transDiffFst a f p‖ ≤ C_x * ‖a‖ ^ μ_x) ∧
        (∀ (p : X × V) (b : V), b ≠ 0 → ‖transDiffSnd b f p‖ ≤ C_v * ‖b‖ ^ μ_v) := by
  rw [HasAnisoHomHolderBound]
  exact and_congr_right fun hCx ↦ and_congr_right fun hCv ↦
    and_congr (eHomHolderFst_le_ofReal_iff hCx) (eHomHolderSnd_le_ofReal_iff hCv)

end HolderDefs

/-! ### 2. Bilinear Leibniz Inequality and Log-Convexity Interpolation -/

section LeibnizAndInterpolation
variable {X V E E₁ E₂ F : Type*}

/-- **Bilinear Leibniz rule in homogeneous Hölder spaces.** -/
theorem eHomHolderSeminorm_bilinear_le [NormedAddCommGroup V]
    [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : ℝ) (B : E₁ →L[ℝ] E₂ →L[ℝ] F) (u : V → E₁) (w : V → E₂) :
    eHomHolderSeminorm μ (fun v ↦ B (u v) (w v)) ≤
      ‖B‖ₑ * (eSupNorm u * eHomHolderSeminorm μ w + eHomHolderSeminorm μ u * eSupNorm w) := by
  rw [eHomHolderSeminorm_le_iff]; intro v a ha
  rw [show B (u v) (w v) - B (u (v - a)) (w (v - a)) =
      B (u v) (w v - w (v - a)) + B (u v - u (v - a)) (w (v - a)) by simp [map_sub]]
  calc ‖B (u v) (w v - w (v - a)) + B (u v - u (v - a)) (w (v - a))‖ₑ
      ≤ ‖B‖ₑ * ‖u v‖ₑ * ‖w v - w (v - a)‖ₑ + ‖B‖ₑ * ‖u v - u (v - a)‖ₑ * ‖w (v - a)‖ₑ :=
        (eNorm_add_le _ _).trans (add_le_add
          (by rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
                ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
              exact ENNReal.ofReal_le_ofReal (B.le_opNorm₂ (u v) (w v - w (v - a))))
          (by rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
                ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
              exact ENNReal.ofReal_le_ofReal (B.le_opNorm₂ (u v - u (v - a)) (w (v - a)))))
    _ ≤ ‖B‖ₑ * eSupNorm u * (eHomHolderSeminorm μ w * ‖a‖ₑ ^ μ) +
          ‖B‖ₑ * (eHomHolderSeminorm μ u * ‖a‖ₑ ^ μ) * eSupNorm w := by
        gcongr
        · exact enorm_le_eSupNorm u v
        · exact enorm_transDiff_le_eHomHolderSeminorm_mul μ w v ha
        · exact enorm_transDiff_le_eHomHolderSeminorm_mul μ u v ha
        · exact enorm_le_eSupNorm w (v - a)
    _ = (‖B‖ₑ * (eSupNorm u * eHomHolderSeminorm μ w +
          eHomHolderSeminorm μ u * eSupNorm w)) * ‖a‖ₑ ^ μ := by ring

/-- Scalar-multiplication Leibniz rule in single-variable homogeneous Hölder spaces. -/
theorem eHomHolderSeminorm_smul_fun_le [NormedAddCommGroup V]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (μ : ℝ) (u : V → ℝ) (w : V → E) :
    eHomHolderSeminorm μ (fun v ↦ u v • w v) ≤
      eSupNorm u * eHomHolderSeminorm μ w + eHomHolderSeminorm μ u * eSupNorm w := by
  have h := eHomHolderSeminorm_bilinear_le μ (ContinuousLinearMap.lsmul ℝ ℝ (E := E)) u w
  have hnorm : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := E)‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    simpa using ENNReal.ofReal_le_ofReal
      (ContinuousLinearMap.opNorm_lsmul_le (𝕜 := ℝ) (R := ℝ) (E := E))
  exact h.trans (mul_le_of_le_one_left' hnorm)

/-- Spatial-slice bilinear Leibniz inequality on $X \times V$. -/
theorem eHomHolderFst_bilinear_le [NormedAddCommGroup X]
    [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (μ_x : ℝ) (B : E₁ →L[ℝ] E₂ →L[ℝ] F) (f : X × V → E₁) (g : X × V → E₂) :
    eHomHolderFst μ_x (fun p ↦ B (f p) (g p)) ≤
      ‖B‖ₑ * (eSupNorm f * eHomHolderFst μ_x g + eHomHolderFst μ_x f * eSupNorm g) := by
  refine iSup_le fun v ↦ (eHomHolderSeminorm_bilinear_le μ_x B (fun x ↦ f (x, v))
    (fun x ↦ g (x, v))).trans ?_
  gcongr
  · exact iSup_le fun x ↦ enorm_le_eSupNorm f (x, v)
  · exact le_iSup (fun v' ↦ eHomHolderSeminorm μ_x (fun x ↦ g (x, v'))) v
  · exact le_iSup (fun v' ↦ eHomHolderSeminorm μ_x (fun x ↦ f (x, v'))) v
  · exact iSup_le fun x ↦ enorm_le_eSupNorm g (x, v)

/-- Velocity-slice bilinear Leibniz inequality on $X \times V$. -/
theorem eHomHolderSnd_bilinear_le [NormedAddCommGroup V]
    [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (μ_v : ℝ) (B : E₁ →L[ℝ] E₂ →L[ℝ] F) (f : X × V → E₁) (g : X × V → E₂) :
    eHomHolderSnd μ_v (fun p ↦ B (f p) (g p)) ≤
      ‖B‖ₑ * (eSupNorm f * eHomHolderSnd μ_v g + eHomHolderSnd μ_v f * eSupNorm g) := by
  refine iSup_le fun x ↦ (eHomHolderSeminorm_bilinear_le μ_v B (fun v ↦ f (x, v))
    (fun v ↦ g (x, v))).trans ?_
  gcongr
  · exact iSup_le fun v ↦ enorm_le_eSupNorm f (x, v)
  · exact le_iSup (fun x' ↦ eHomHolderSeminorm μ_v (fun v ↦ g (x', v))) x
  · exact le_iSup (fun x' ↦ eHomHolderSeminorm μ_v (fun v ↦ f (x', v))) x
  · exact iSup_le fun v ↦ enorm_le_eSupNorm g (x, v)

/-- Full anisotropic homogeneous Hölder Leibniz inequality on $X \times V$. -/
theorem eAnisoHomHolder_bilinear_le [NormedAddCommGroup X] [NormedAddCommGroup V]
    [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (μ_x μ_v : ℝ) (B : E₁ →L[ℝ] E₂ →L[ℝ] F) (f : X × V → E₁) (g : X × V → E₂) :
    eAnisoHomHolder μ_x μ_v (fun p ↦ B (f p) (g p)) ≤
      ‖B‖ₑ * (eSupNorm f * eAnisoHomHolder μ_x μ_v g +
        eAnisoHomHolder μ_x μ_v f * eSupNorm g) := by
  refine (add_le_add (eHomHolderFst_bilinear_le μ_x B f g)
    (eHomHolderSnd_bilinear_le μ_v B f g)).trans_eq ?_
  simp only [eAnisoHomHolder]; ring

/-- **Log-convexity interpolation of homogeneous Hölder seminorms.** -/
theorem eHomHolderSeminorm_le_rpow_interpolation [NormedAddCommGroup V] [SeminormedAddCommGroup E]
    {μ₀ μ₁ : ℝ} (hμ₀ : 0 ≤ μ₀) (hμ₀₁ : μ₀ ≤ μ₁) (hμ₁ : 0 < μ₁) (u : V → E) :
    eHomHolderSeminorm μ₀ u ≤
      (2 * eSupNorm u) ^ (1 - μ₀ / μ₁) * (eHomHolderSeminorm μ₁ u) ^ (μ₀ / μ₁) := by
  rcases hμ₀.eq_or_lt with rfl | hμ₀_pos
  · simp only [zero_div, sub_zero, ENNReal.rpow_one, ENNReal.rpow_zero, mul_one]
    rw [eHomHolderSeminorm_le_iff]; intro v a _
    rw [ENNReal.rpow_zero, mul_one]
    exact (enorm_le_eSupNorm (transDiff a u) v).trans (eSupNorm_transDiff_le a u)
  rcases hμ₀₁.eq_or_lt with rfl | hμ_lt
  · simp [div_self hμ₁.ne']
  set θ : ℝ := μ₀ / μ₁
  have hθ_pos : 0 < θ := div_pos hμ₀_pos hμ₁
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr ((div_lt_one hμ₁).mpr hμ_lt)
  rw [eHomHolderSeminorm_le_iff]; intro v a ha
  let D : ℝ≥0∞ := ‖transDiff a u v‖ₑ
  have hD_split : D = D ^ (1 - θ) * D ^ θ := by
    by_cases hD0 : D = 0
    · simp [hD0, ENNReal.zero_rpow_of_pos h1θ_pos, ENNReal.zero_rpow_of_pos hθ_pos]
    by_cases hDt : D = ⊤
    · simp [hDt, ENNReal.top_rpow_of_pos h1θ_pos, ENNReal.top_rpow_of_pos hθ_pos]
    rw [← ENNReal.rpow_add (1 - θ) θ hD0 hDt, sub_add_cancel, ENNReal.rpow_one]
  calc D = D ^ (1 - θ) * D ^ θ := hD_split
    _ ≤ (2 * eSupNorm u) ^ (1 - θ) * (eHomHolderSeminorm μ₁ u * ‖a‖ₑ ^ μ₁) ^ θ :=
        mul_le_mul' (ENNReal.rpow_le_rpow
          ((enorm_le_eSupNorm (transDiff a u) v).trans (eSupNorm_transDiff_le a u)) h1θ_pos.le)
          (ENNReal.rpow_le_rpow (enorm_transDiff_le_eHomHolderSeminorm_mul μ₁ u v ha) hθ_pos.le)
    _ = ((2 * eSupNorm u) ^ (1 - θ) * (eHomHolderSeminorm μ₁ u) ^ θ) * ‖a‖ₑ ^ μ₀ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ_pos.le, ← ENNReal.rpow_mul,
          mul_div_cancel₀ μ₀ hμ₁.ne', mul_assoc]

/-- Spatial-slice log-convexity interpolation on $X \times V$. -/
theorem eHomHolderFst_le_rpow_interpolation [NormedAddCommGroup X] [SeminormedAddCommGroup E]
    {μ₀ μ₁ : ℝ} (hμ₀ : 0 ≤ μ₀) (hμ₀₁ : μ₀ ≤ μ₁) (hμ₁ : 0 < μ₁) (f : X × V → E) :
    eHomHolderFst μ₀ f ≤
      (2 * eSupNorm f) ^ (1 - μ₀ / μ₁) * (eHomHolderFst μ₁ f) ^ (μ₀ / μ₁) := by
  have h1θ : 0 ≤ 1 - μ₀ / μ₁ := sub_nonneg.mpr ((div_le_one hμ₁).mpr hμ₀₁)
  have hθ : 0 ≤ μ₀ / μ₁ := div_nonneg hμ₀ hμ₁.le
  refine iSup_le fun v ↦ (eHomHolderSeminorm_le_rpow_interpolation hμ₀ hμ₀₁ hμ₁
    (fun x ↦ f (x, v))).trans (mul_le_mul' (ENNReal.rpow_le_rpow ?_ h1θ)
      (ENNReal.rpow_le_rpow (le_iSup (fun v' ↦ eHomHolderSeminorm μ₁ (fun x ↦ f (x, v'))) v) hθ))
  gcongr; exact iSup_le fun x ↦ enorm_le_eSupNorm f (x, v)

/-- Velocity-slice log-convexity interpolation on $X \times V$. -/
theorem eHomHolderSnd_le_rpow_interpolation [NormedAddCommGroup V] [SeminormedAddCommGroup E]
    {μ₀ μ₁ : ℝ} (hμ₀ : 0 ≤ μ₀) (hμ₀₁ : μ₀ ≤ μ₁) (hμ₁ : 0 < μ₁) (f : X × V → E) :
    eHomHolderSnd μ₀ f ≤
      (2 * eSupNorm f) ^ (1 - μ₀ / μ₁) * (eHomHolderSnd μ₁ f) ^ (μ₀ / μ₁) := by
  have h1θ : 0 ≤ 1 - μ₀ / μ₁ := sub_nonneg.mpr ((div_le_one hμ₁).mpr hμ₀₁)
  have hθ : 0 ≤ μ₀ / μ₁ := div_nonneg hμ₀ hμ₁.le
  refine iSup_le fun x ↦ (eHomHolderSeminorm_le_rpow_interpolation hμ₀ hμ₀₁ hμ₁
    (fun v ↦ f (x, v))).trans (mul_le_mul' (ENNReal.rpow_le_rpow ?_ h1θ)
      (ENNReal.rpow_le_rpow (le_iSup (fun x' ↦ eHomHolderSeminorm μ₁ (fun v ↦ f (x', v))) x) hθ))
  gcongr; exact iSup_le fun v ↦ enorm_le_eSupNorm f (x, v)

end LeibnizAndInterpolation

/-! ### 3. Mixed Partial Fréchet Derivatives and Higher-Order Derivative Interpolation -/

section PartialFDerivInterpolation
variable {X V F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Iterated mixed partial Fréchet derivative $D_x^m D_v^n f(x, v)$ on $X \times V$. -/
def iteratedPartialFDeriv (m n : ℕ) (f : X × V → F) (p : X × V) :
    X [×m]→L[ℝ] (V [×n]→L[ℝ] F) :=
  iteratedFDeriv ℝ m (fun x ↦ iteratedFDeriv ℝ n (fun v ↦ f (x, v)) p.2) p.1

theorem iteratedPartialFDeriv_def (m n : ℕ) (f : X × V → F) :
    iteratedPartialFDeriv m n f =
      fun p ↦ iteratedFDeriv ℝ m (fun x ↦ iteratedFDeriv ℝ n (fun v ↦ f (x, v)) p.2) p.1 := by rfl

@[simp, grind =] theorem iteratedPartialFDeriv_apply (m n : ℕ) (f : X × V → F) (p : X × V) :
    iteratedPartialFDeriv m n f p =
      iteratedFDeriv ℝ m (fun x ↦ iteratedFDeriv ℝ n (fun v ↦ f (x, v)) p.2) p.1 := by rfl

/-- Recursive constant $C_k(\mu)$ governing $k$-fold Landau--Kolmogorov--Hölder derivative
interpolation: $C_0(\mu) = 1$ and $C_{k+1}(\mu) = 2 (2 C_k(\mu))^{\mu / (1 + \mu)}$. -/
def derivInterpConst (μ : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => 2 * (2 * derivInterpConst μ k) ^ (μ / (1 + μ))

@[simp, grind =] theorem derivInterpConst_zero (μ : ℝ) : derivInterpConst μ 0 = 1 := by rfl

@[simp, grind =] theorem derivInterpConst_succ (μ : ℝ) (k : ℕ) :
    derivInterpConst μ (k + 1) = 2 * (2 * derivInterpConst μ k) ^ (μ / (1 + μ)) := by rfl

theorem derivInterpConst_pos {μ : ℝ} (hμ : 0 ≤ μ) : ∀ k : ℕ, 0 < derivInterpConst μ k
  | 0 => one_pos
  | k + 1 => mul_pos two_pos (Real.rpow_pos_of_pos (mul_pos two_pos (derivInterpConst_pos hμ k)) _)

/-- Single-step multiplicative derivative interpolation via `eHomHolderSeminorm`. -/
theorem norm_iteratedFDeriv_succ_le_of_eHomHolderSeminorm {u : V → F} {k : ℕ} {μ M H : ℝ}
    (hμ : 0 ≤ μ) (hH0 : 0 ≤ H)
    (hH : eHomHolderSeminorm μ (iteratedFDeriv ℝ (k + 1) u) ≤ ENNReal.ofReal H)
    (hdiff : Differentiable ℝ (iteratedFDeriv ℝ k u))
    (hM : ∀ y : V, ‖iteratedFDeriv ℝ k u y‖ ≤ M) (v : V) :
    ‖iteratedFDeriv ℝ (k + 1) u v‖ ≤ 2 * (2 * M) ^ (μ / (1 + μ)) * H ^ (1 / (1 + μ)) := by
  let μnn : ℝ≥0 := ⟨μ, hμ⟩
  let Hnn : ℝ≥0 := ⟨H, hH0⟩
  have hof : ENNReal.ofReal H = (Hnn : ℝ≥0∞) := by
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg hH0]; rfl
  have hHW : HolderWith Hnn μnn (iteratedFDeriv ℝ (k + 1) u) :=
    holderWith_iff_eHomHolderSeminorm_le.mpr (hof ▸ hH)
  exact hHW.norm_iteratedFDeriv_succ_le_mul_rpow hdiff hM v

/-- **Scale-covariant higher-order single-variable derivative interpolation.** -/
theorem norm_iteratedFDeriv_le_of_homHolder_tower {u : V → F} {n : ℕ} {μ B₀ L : ℝ}
    (hμ : 0 ≤ μ) (hB₀ : 0 ≤ B₀) (hL : 0 ≤ L) (hu : ContDiff ℝ n u)
    (h0 : ∀ y : V, ‖u y‖ ≤ B₀)
    (hhold : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      eHomHolderSeminorm μ (iteratedFDeriv ℝ j u) ≤ ENNReal.ofReal (B₀ * L ^ ((j : ℝ) + μ)))
    (v : V) : ‖iteratedFDeriv ℝ n u v‖ ≤ derivInterpConst μ n * B₀ * L ^ n := by
  induction n generalizing v with
  | zero => simpa [derivInterpConst] using h0 v
  | succ k ih =>
    have hu_k : ContDiff ℝ k u := hu.of_le (by exact_mod_cast Nat.le_succ k)
    have hdiff_k : Differentiable ℝ (iteratedFDeriv ℝ k u) :=
      hu.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
    have hprev : ∀ y : V, ‖iteratedFDeriv ℝ k u y‖ ≤ derivInterpConst μ k * B₀ * L ^ k :=
      fun y ↦ ih hu_k (fun j hj1 hjk ↦ hhold j hj1 (hjk.trans (Nat.le_succ k))) y
    have h1μ : 0 < 1 + μ := by linarith
    have hstep := norm_iteratedFDeriv_succ_le_of_eHomHolderSeminorm hμ
      (mul_nonneg hB₀ (Real.rpow_nonneg hL _)) (hhold (k + 1) (Nat.succ_pos k) le_rfl)
      hdiff_k hprev v
    have hCk : 0 ≤ derivInterpConst μ k := (derivInterpConst_pos hμ k).le
    refine hstep.trans_eq ?_
    rw [← Real.rpow_natCast L k, ← Real.rpow_natCast L (k + 1), derivInterpConst_succ,
      show 2 * (derivInterpConst μ k * B₀ * L ^ (k : ℝ)) =
        (2 * derivInterpConst μ k) * (B₀ * L ^ (k : ℝ)) by ring,
      Real.mul_rpow (by positivity) (mul_nonneg hB₀ (Real.rpow_nonneg hL _)),
      Real.mul_rpow hB₀ (Real.rpow_nonneg hL _), Real.mul_rpow hB₀ (Real.rpow_nonneg hL _),
      ← Real.rpow_mul hL, ← Real.rpow_mul hL]
    have hB_exp : B₀ ^ (μ / (1 + μ)) * B₀ ^ (1 / (1 + μ)) = B₀ := by
      rcases hB₀.eq_or_lt with rfl | hB_pos
      · rw [Real.zero_rpow (one_div_ne_zero h1μ.ne'), mul_zero]
      · rw [← Real.rpow_add hB_pos, show μ / (1 + μ) + 1 / (1 + μ) = 1 by
          field_simp [h1μ.ne']; ring, Real.rpow_one]
    have hL_exp : L ^ ((k : ℝ) * (μ / (1 + μ))) *
        L ^ ((((k + 1 : ℕ) : ℝ) + μ) * (1 / (1 + μ))) = L ^ ((k + 1 : ℕ) : ℝ) := by
      rcases hL.eq_or_lt with rfl | hL_pos
      · rw [Real.zero_rpow (mul_ne_zero (by positivity) (one_div_ne_zero h1μ.ne')), mul_zero,
          Real.zero_rpow (by positivity)]
      · rw [← Real.rpow_add hL_pos]; congr 1; push_cast; field_simp [h1μ.ne']; ring
    calc 2 * ((2 * derivInterpConst μ k) ^ (μ / (1 + μ)) *
          (B₀ ^ (μ / (1 + μ)) * L ^ ((k : ℝ) * (μ / (1 + μ))))) *
          (B₀ ^ (1 / (1 + μ)) * L ^ ((((k + 1 : ℕ) : ℝ) + μ) * (1 / (1 + μ))))
        = 2 * (2 * derivInterpConst μ k) ^ (μ / (1 + μ)) *
            (B₀ ^ (μ / (1 + μ)) * B₀ ^ (1 / (1 + μ))) *
            (L ^ ((k : ℝ) * (μ / (1 + μ))) *
              L ^ ((((k + 1 : ℕ) : ℝ) + μ) * (1 / (1 + μ)))) := by ring
      _ = _ := by rw [hB_exp, hL_exp]

/-- **Anisotropic mixed-derivative Landau--Kolmogorov--Hölder interpolation on $X \times V$.** -/
theorem norm_iteratedPartialFDeriv_le_of_anisoHolder {f : X × V → F} {m n : ℕ}
    {μ_x μ_v B₀ L_x L_v : ℝ}
    (hμ_x : 0 ≤ μ_x) (hμ_v : 0 ≤ μ_v) (hB₀ : 0 ≤ B₀) (hL_x : 0 ≤ L_x) (hL_v : 0 ≤ L_v)
    (hreg_v : ∀ x : X, ContDiff ℝ n (fun v ↦ f (x, v)))
    (hreg_x : ∀ v : V, ContDiff ℝ m (fun x ↦ iteratedFDeriv ℝ n (fun w ↦ f (x, w)) v))
    (h0 : ∀ p : X × V, ‖f p‖ ≤ B₀)
    (hhold_v : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      eHomHolderSnd μ_v (iteratedPartialFDeriv 0 k f) ≤
        ENNReal.ofReal (B₀ * L_v ^ ((k : ℝ) + μ_v)))
    (hhold_x : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      eHomHolderFst μ_x (iteratedPartialFDeriv j n f) ≤
        ENNReal.ofReal (B₀ * L_x ^ ((j : ℝ) + μ_x) * L_v ^ n))
    (p : X × V) :
    ‖iteratedPartialFDeriv m n f p‖ ≤
      derivInterpConst μ_x m * derivInterpConst μ_v n * B₀ * L_x ^ m * L_v ^ n := by
  have hv_bound : ∀ x : X, ∀ v : V,
      ‖iteratedFDeriv ℝ n (fun w ↦ f (x, w)) v‖ ≤ derivInterpConst μ_v n * B₀ * L_v ^ n := by
    intro x v
    refine norm_iteratedFDeriv_le_of_homHolder_tower hμ_v hB₀ hL_v (hreg_v x)
      (fun w ↦ h0 (x, w)) (fun k hk1 hkn ↦ ?_) v
    rw [eHomHolderSeminorm_le_iff]; intro w b hb
    have h1 := (eHomHolderSnd_le_iff.mp (hhold_v k hk1 hkn)) (x, w) b hb
    have heq : ∀ z : V, continuousMultilinearCurryFin0 ℝ X (V [×k]→L[ℝ] F)
        (iteratedPartialFDeriv 0 k f (x, z)) = iteratedFDeriv ℝ k (fun w' ↦ f (x, w')) z :=
      fun z ↦ by simp [iteratedPartialFDeriv]
    have hnorm : ‖transDiffSnd b (iteratedPartialFDeriv 0 k f) (x, w)‖ₑ =
        ‖iteratedFDeriv ℝ k (fun w' ↦ f (x, w')) w -
          iteratedFDeriv ℝ k (fun w' ↦ f (x, w')) (w - b)‖ₑ := by
      rw [← heq w, ← heq (w - b), ← map_sub, LinearIsometryEquiv.eNorm_map]; rfl
    exact hnorm ▸ h1
  set B₁ : ℝ := derivInterpConst μ_v n * B₀ * L_v ^ n
  have hCn_ge : 1 ≤ derivInterpConst μ_v n := by
    clear hv_bound hhold_x hhold_v h0 hreg_x hreg_v p B₁
    induction n with
    | zero => simp [derivInterpConst]
    | succ k ih =>
      rw [derivInterpConst_succ]
      have hge1 : 1 ≤ (2 * derivInterpConst μ_v k) ^ (μ_v / (1 + μ_v)) :=
        Real.one_le_rpow (by linarith) (div_nonneg hμ_v (by linarith))
      linarith
  have hB₁ : 0 ≤ B₁ := mul_nonneg (mul_nonneg (by linarith) hB₀) (pow_nonneg hL_v n)
  have hx := norm_iteratedFDeriv_le_of_homHolder_tower hμ_x hB₁ hL_x (hreg_x p.2)
    (fun x ↦ hv_bound x p.2) (fun j hj1 hjm ↦ ?_) p.1
  · dsimp [B₁] at hx; simpa [iteratedPartialFDeriv, mul_assoc, mul_left_comm, mul_comm] using hx
  · refine (le_iSup (fun v' ↦ eHomHolderSeminorm μ_x (fun x ↦ iteratedPartialFDeriv j n f (x, v')))
      p.2).trans ((hhold_x j hj1 hjm).trans (ENNReal.ofReal_le_ofReal ?_))
    dsimp [B₁]
    nlinarith [mul_nonneg (mul_nonneg hB₀ (Real.rpow_nonneg hL_x ((j : ℝ) + μ_x)))
      (pow_nonneg hL_v n)]

end PartialFDerivInterpolation

end FractionalKineticKernel
