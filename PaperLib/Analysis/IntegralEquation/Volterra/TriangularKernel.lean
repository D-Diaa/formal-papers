module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Triangular Domains and L^∞_t L^1_s Volterra Kernels

This module defines the closed lower-triangular domain `MeasureTheory.triangularDomain a b` and
the Volterra kernel regularity class `MeasureTheory.IsTriangularLInftyL1Kernel a b K` of jointly
measurable kernels $K : \Delta^2_{a, b} \to F$ satisfying
$\sup_{t \in [a, b]} \int_a^t \|K(t, s)\|\,ds < \infty$, together with its supremum semi-norm
`MeasureTheory.triangularKernelL1Sup`, closure operations, sufficient criteria for continuous and
convolution/fractional kernels, bounded-forcing Bochner integrability, and concrete witnesses:

1. **Triangular domain (`MeasureTheory.triangularDomain`)**:
   $\Delta^2_{a, b} = \{(t, s) \in \mathbb{R}^2 : a \le s \le t \le b\}$, monotonicity, closedness,
   compactness, Borel measurability, diagonal and endpoint inclusions.
2. **Triangular $L^\infty_t L^1_s$ kernel class (`MeasureTheory.IsTriangularLInftyL1Kernel`)** and
   **canonical $L^\infty_t L^1_s$ bound (`MeasureTheory.triangularKernelL1Sup`)**: joint
   a.e.-strong measurability on $\Delta^2_{a, b}$ together with slice interval integrability and
   uniform $L^1(a, t)$ norm control for every $t \in [a, b]$ (avoiding totalized-integral vacuity).
3. **Constructors and closure**: restriction (`mono`), zero/constant/addition/negation/subtraction,
   scalar scaling, continuous linear post-composition (`map_clm`), continuous kernels on
   $\Delta^2_{a, b}$, causal convolution kernels $(t, s) \mapsto k(t - s)$, and weakly singular
   fractional power kernels $(t - s)^{\beta - 1}$ for $\beta > 0$.
4. **Bounded forcing and concrete witnesses**: Bochner interval integrability and norm bounds for
   $s \mapsto K(t, s)(g(s))$ against bounded measurable forcings $g$, constant-kernel norm
   evaluation, fractional kernel witness $(t - s)^{-1/2}$, and non-integrable kernel refutation
   $(t - s)^{-1}$ on $[0, 1]$.

## Main declarations

* `MeasureTheory.triangularDomain`, `MeasureTheory.triangularDomain_def`,
  `MeasureTheory.mem_triangularDomain_iff`, `MeasureTheory.triangularDomain_eq_empty_of_lt`,
  `MeasureTheory.triangularDomain_self`, `MeasureTheory.triangularDomain_mono`,
  `MeasureTheory.triangularDomain_subset_Icc_prod_Icc`, `MeasureTheory.isClosed_triangularDomain`,
  `MeasureTheory.isCompact_triangularDomain`, `MeasureTheory.measurableSet_triangularDomain`.
* `MeasureTheory.IsTriangularLInftyL1Kernel`, `MeasureTheory.isTriangularLInftyL1Kernel_def`,
  `MeasureTheory.isTriangularLInftyL1Kernel_iff`, `MeasureTheory.triangularKernelL1Sup`,
  `MeasureTheory.triangularKernelL1Sup_def`, `MeasureTheory.triangularKernelL1Sup_nonneg`,
  `MeasureTheory.IsTriangularLInftyL1Kernel.integral_norm_le_l1Sup`,
  `MeasureTheory.IsTriangularLInftyL1Kernel.triangularKernelL1Sup_le`.
* `MeasureTheory.isTriangularLInftyL1Kernel_zero`, `MeasureTheory.isTriangularLInftyL1Kernel_const`,
  `MeasureTheory.IsTriangularLInftyL1Kernel.mono`, `MeasureTheory.IsTriangularLInftyL1Kernel.add`,
  `MeasureTheory.IsTriangularLInftyL1Kernel.neg`, `MeasureTheory.IsTriangularLInftyL1Kernel.sub`,
  `MeasureTheory.IsTriangularLInftyL1Kernel.smul`,
  `MeasureTheory.IsTriangularLInftyL1Kernel.map_clm`,
  `MeasureTheory.isTriangularLInftyL1Kernel_of_continuousOn`,
  `MeasureTheory.isTriangularLInftyL1Kernel_of_convolution`,
  `MeasureTheory.isTriangularLInftyL1Kernel_rpow_sub`.
* `MeasureTheory.IsTriangularLInftyL1Kernel.intervalIntegrable_apply_of_bounded`,
  `MeasureTheory.IsTriangularLInftyL1Kernel.norm_intervalIntegral_apply_le`,
  `MeasureTheory.triangularKernelL1Sup_const_witness`,
  `MeasureTheory.isTriangularLInftyL1Kernel_inv_sqrt_witness`,
  `MeasureTheory.not_isTriangularLInftyL1Kernel_inv_sub_witness`.
-/

public section

noncomputable section

open MeasureTheory Set intervalIntegral

namespace MeasureTheory

/-! ### 1. Closed Triangular Domain `Δ²_{a, b}` -/

/-- The closed lower-triangular domain `{(t, s) : ℝ × ℝ | a ≤ s ∧ s ≤ t ∧ t ≤ b}` for a
Volterra kernel `K t s` evaluated at `a ≤ s ≤ t ≤ b`. -/
@[expose] def triangularDomain (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b}

/-- Definitional unfolding of `MeasureTheory.triangularDomain`. -/
theorem triangularDomain_def (a b : ℝ) :
    triangularDomain a b = {p | a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b} := rfl

/-- Pointwise membership characterization for `MeasureTheory.triangularDomain`. -/
@[simp, grind =]
theorem mem_triangularDomain_iff {a b : ℝ} {p : ℝ × ℝ} :
    p ∈ triangularDomain a b ↔ a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b := Iff.rfl

/-- When `b < a`, `triangularDomain a b` is empty. -/
theorem triangularDomain_eq_empty_of_lt {a b : ℝ} (hba : b < a) :
    triangularDomain a b = ∅ := by
  ext p
  simp only [mem_triangularDomain_iff, mem_empty_iff_false, iff_false, not_and]
  intro has hst htb
  linarith

/-- On a singleton interval `[a, a]`, `triangularDomain a a = {(a, a)}`. -/
theorem triangularDomain_self (a : ℝ) :
    triangularDomain a a = {(a, a)} := by
  ext ⟨t, s⟩
  simp only [mem_triangularDomain_iff, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨has, hst, hta⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨le_rfl, le_rfl, le_rfl⟩

/-- Monotonicity of `triangularDomain a b` under widening `[a₁, b₁] ⊆ [a₂, b₂]`. -/
theorem triangularDomain_mono {a₁ a₂ b₁ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    triangularDomain a₁ b₁ ⊆ triangularDomain a₂ b₂ :=
  fun _ ⟨h1, h2, h3⟩ ↦ ⟨ha.trans h1, h2, h3.trans hb⟩

/-- Inclusion `triangularDomain a b ⊆ Icc a b ×ˢ Icc a b`. -/
theorem triangularDomain_subset_Icc_prod_Icc (a b : ℝ) :
    triangularDomain a b ⊆ Icc a b ×ˢ Icc a b :=
  fun _ ⟨h1, h2, h3⟩ ↦ ⟨⟨h1.trans h2, h3⟩, ⟨h1, h2.trans h3⟩⟩

/-- Every `(t, t)` with `t ∈ Icc a b` belongs to `triangularDomain a b`. -/
theorem diagonal_mem_triangularDomain {a b t : ℝ} (ht : t ∈ Icc a b) :
    (t, t) ∈ triangularDomain a b :=
  ⟨ht.1, le_rfl, ht.2⟩

/-- First-coordinate interval membership for points in `triangularDomain a b`. -/
theorem fst_mem_Icc_of_mem_triangularDomain {a b t s : ℝ}
    (h : (t, s) ∈ triangularDomain a b) : t ∈ Icc a b :=
  (triangularDomain_subset_Icc_prod_Icc a b h).1

/-- Second-coordinate interval membership for points in `triangularDomain a b`. -/
theorem snd_mem_Icc_of_mem_triangularDomain {a b t s : ℝ}
    (h : (t, s) ∈ triangularDomain a b) : s ∈ Icc a b :=
  (triangularDomain_subset_Icc_prod_Icc a b h).2

/-- Slice interval membership `s ∈ Icc a t` for `(t, s) ∈ triangularDomain a b`. -/
theorem snd_mem_Icc_left_of_mem_triangularDomain {a b t s : ℝ}
    (h : (t, s) ∈ triangularDomain a b) : s ∈ Icc a t :=
  ⟨h.1, h.2.1⟩

/-- `triangularDomain a b` is closed in `ℝ × ℝ`. -/
theorem isClosed_triangularDomain (a b : ℝ) : IsClosed (triangularDomain a b) := by
  have heq : triangularDomain a b =
      {p : ℝ × ℝ | a ≤ p.2} ∩ ({p : ℝ × ℝ | p.2 ≤ p.1} ∩ {p : ℝ × ℝ | p.1 ≤ b}) := by
    ext p; simp
  rw [heq]
  exact (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_fst).inter
      (isClosed_le continuous_fst continuous_const))

/-- `triangularDomain a b` is compact in `ℝ × ℝ`. -/
theorem isCompact_triangularDomain (a b : ℝ) : IsCompact (triangularDomain a b) :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (isClosed_triangularDomain a b) (triangularDomain_subset_Icc_prod_Icc a b)

/-- `triangularDomain a b` is Borel measurable in `ℝ × ℝ`. -/
theorem measurableSet_triangularDomain (a b : ℝ) : MeasurableSet (triangularDomain a b) :=
  (isClosed_triangularDomain a b).measurableSet

/-! ### 2. Triangular `L^∞_t L^1_s` Kernel Class and Supremum Bound -/

section KernelClass

variable {F : Type*} [NormedAddCommGroup F]

/-- A kernel `K : ℝ → ℝ → F` belongs to the triangular `L^∞_t L^1_s([a, b])` class if
`Function.uncurry K` is `AEStronglyMeasurable` on `triangularDomain a b` and there exists a
nonnegative uniform bound `M ≥ 0` such that for every `t ∈ [a, b]`, `s ↦ K t s` is
`IntervalIntegrable` on `a..t` with `∫ s in a..t, ‖K t s‖ ≤ M`. -/
@[expose] def IsTriangularLInftyL1Kernel (a b : ℝ) (K : ℝ → ℝ → F) : Prop :=
  AEStronglyMeasurable (Function.uncurry K) (volume.restrict (triangularDomain a b)) ∧
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ t ∈ Icc a b, IntervalIntegrable (K t) volume a t ∧ ∫ s in a..t, ‖K t s‖ ≤ M

/-- Definitional unfolding of `MeasureTheory.IsTriangularLInftyL1Kernel`. -/
theorem isTriangularLInftyL1Kernel_def (a b : ℝ) (K : ℝ → ℝ → F) :
    IsTriangularLInftyL1Kernel a b K =
      (AEStronglyMeasurable (Function.uncurry K) (volume.restrict (triangularDomain a b)) ∧
        ∃ M : ℝ, 0 ≤ M ∧
          ∀ t ∈ Icc a b, IntervalIntegrable (K t) volume a t ∧ ∫ s in a..t, ‖K t s‖ ≤ M) := rfl

/-- Membership characterization for `MeasureTheory.IsTriangularLInftyL1Kernel`. -/
@[simp, grind =]
theorem isTriangularLInftyL1Kernel_iff {a b : ℝ} {K : ℝ → ℝ → F} :
    IsTriangularLInftyL1Kernel a b K ↔
      AEStronglyMeasurable (Function.uncurry K) (volume.restrict (triangularDomain a b)) ∧
        ∃ M : ℝ, 0 ≤ M ∧
          ∀ t ∈ Icc a b, IntervalIntegrable (K t) volume a t ∧ ∫ s in a..t, ‖K t s‖ ≤ M :=
  Iff.rfl

/-- Canonical `L^∞_t L^1_s` supremum norm `sup_{t ∈ [a, b]} ∫ s in a..t, ‖K t s‖` (totalizing
to `0` when `[a, b]` is empty or the integral norms are unbounded). -/
@[expose] noncomputable def triangularKernelL1Sup (a b : ℝ) (K : ℝ → ℝ → F) : ℝ :=
  sSup ((fun t ↦ ∫ s in a..t, ‖K t s‖) '' Icc a b)

/-- Definitional unfolding of `MeasureTheory.triangularKernelL1Sup`. -/
theorem triangularKernelL1Sup_def (a b : ℝ) (K : ℝ → ℝ → F) :
    triangularKernelL1Sup a b K = sSup ((fun t ↦ ∫ s in a..t, ‖K t s‖) '' Icc a b) := rfl

/-- On an empty interval `b < a`, `triangularKernelL1Sup a b K = 0`. -/
theorem triangularKernelL1Sup_of_lt {a b : ℝ} (hba : b < a) (K : ℝ → ℝ → F) :
    triangularKernelL1Sup a b K = 0 := by
  rw [triangularKernelL1Sup_def, Icc_eq_empty_of_lt hba, image_empty, Real.sSup_empty]

/-- Unconditional nonnegativity of `MeasureTheory.triangularKernelL1Sup`. -/
theorem triangularKernelL1Sup_nonneg (a b : ℝ) (K : ℝ → ℝ → F) :
    0 ≤ triangularKernelL1Sup a b K := by
  rw [triangularKernelL1Sup_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨t, ht, rfl⟩
  exact intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _

/-- Joint a.e.-strong measurability extracted from `IsTriangularLInftyL1Kernel`. -/
theorem IsTriangularLInftyL1Kernel.aestronglyMeasurable {a b : ℝ} {K : ℝ → ℝ → F}
    (hK : IsTriangularLInftyL1Kernel a b K) :
    AEStronglyMeasurable (Function.uncurry K) (volume.restrict (triangularDomain a b)) :=
  hK.1

/-- Existence of a uniform `L^1(a, t)` bound extracted from `IsTriangularLInftyL1Kernel`. -/
theorem IsTriangularLInftyL1Kernel.exists_bound {a b : ℝ} {K : ℝ → ℝ → F}
    (hK : IsTriangularLInftyL1Kernel a b K) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ t ∈ Icc a b, IntervalIntegrable (K t) volume a t ∧ ∫ s in a..t, ‖K t s‖ ≤ M :=
  hK.2

/-- Slice interval integrability of `s ↦ K t s` on `a..t` for any `t ∈ [a, b]`. -/
theorem IsTriangularLInftyL1Kernel.intervalIntegrable {a b : ℝ} {K : ℝ → ℝ → F}
    (hK : IsTriangularLInftyL1Kernel a b K) {t : ℝ} (ht : t ∈ Icc a b) :
    IntervalIntegrable (K t) volume a t :=
  (hK.2.choose_spec.2 t ht).1

/-- Slice interval integrability of `s ↦ ‖K t s‖` on `a..t` for any `t ∈ [a, b]`. -/
theorem IsTriangularLInftyL1Kernel.intervalIntegrable_norm {a b : ℝ} {K : ℝ → ℝ → F}
    (hK : IsTriangularLInftyL1Kernel a b K) {t : ℝ} (ht : t ∈ Icc a b) :
    IntervalIntegrable (fun s ↦ ‖K t s‖) volume a t :=
  (hK.intervalIntegrable ht).norm

/-- Subinterval integrability of `s ↦ K t s` on `s..t` whenever `a ≤ s ≤ t ≤ b`. -/
theorem IsTriangularLInftyL1Kernel.intervalIntegrable_subinterval {a b : ℝ} {K : ℝ → ℝ → F}
    (hK : IsTriangularLInftyL1Kernel a b K) {s t : ℝ} (has : a ≤ s) (hst : s ≤ t)
    (htb : t ≤ b) :
    IntervalIntegrable (K t) volume s t :=
  (hK.intervalIntegrable ⟨has.trans hst, htb⟩).mono_set
    (by rw [uIcc_of_le hst, uIcc_of_le (has.trans hst)]; exact Icc_subset_Icc_left has)

/-- Boundedness of `{∫ s in a..t, ‖K t s‖ | t ∈ [a, b]}` when `IsTriangularLInftyL1Kernel`. -/
theorem IsTriangularLInftyL1Kernel.bddAbove_l1Norms {a b : ℝ} {K : ℝ → ℝ → F}
    (hK : IsTriangularLInftyL1Kernel a b K) :
    BddAbove ((fun t ↦ ∫ s in a..t, ‖K t s‖) '' Icc a b) := by
  obtain ⟨M, _, hM⟩ := hK.2
  exact ⟨M, by rintro _ ⟨t, ht, rfl⟩; exact (hM t ht).2⟩

/-- For every `t ∈ [a, b]`, the slice `L^1` norm `∫ s in a..t, ‖K t s‖` is bounded above by
`triangularKernelL1Sup a b K`. -/
theorem IsTriangularLInftyL1Kernel.integral_norm_le_l1Sup {a b : ℝ} {K : ℝ → ℝ → F}
    (hK : IsTriangularLInftyL1Kernel a b K) {t : ℝ} (ht : t ∈ Icc a b) :
    ∫ s in a..t, ‖K t s‖ ≤ triangularKernelL1Sup a b K :=
  le_csSup hK.bddAbove_l1Norms ⟨t, ht, rfl⟩

/-- Any nonnegative uniform bound `M` on `∫ s in a..t, ‖K t s‖` bounds
`triangularKernelL1Sup a b K ≤ M`. -/
theorem IsTriangularLInftyL1Kernel.triangularKernelL1Sup_le {a b M : ℝ} {K : ℝ → ℝ → F}
    (_hK : IsTriangularLInftyL1Kernel a b K) (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ Icc a b, ∫ s in a..t, ‖K t s‖ ≤ M) :
    triangularKernelL1Sup a b K ≤ M := by
  by_cases hab : a ≤ b
  · rw [triangularKernelL1Sup_def]
    refine csSup_le ⟨_, a, ⟨le_rfl, hab⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hM t ht
  · rw [triangularKernelL1Sup_of_lt (lt_of_not_ge hab)]
    exact hM0

/-- Norm of the Bochner interval integral `∫ s in a..t, K t s` is bounded by
`triangularKernelL1Sup a b K`. -/
theorem IsTriangularLInftyL1Kernel.norm_integral_le_l1Sup [NormedSpace ℝ F]
    {a b : ℝ} {K : ℝ → ℝ → F} (hK : IsTriangularLInftyL1Kernel a b K)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖∫ s in a..t, K t s‖ ≤ triangularKernelL1Sup a b K :=
  (intervalIntegral.norm_integral_le_integral_norm ht.1).trans (hK.integral_norm_le_l1Sup ht)

/-- Pointwise bound on `triangularKernelL1Sup a b K` for `IsTriangularLInftyL1Kernel`:
for `t ∈ [a, b]`, `K` belongs to the class with explicit bound `triangularKernelL1Sup a b K`. -/
theorem IsTriangularLInftyL1Kernel.integral_norm_le_bound {a b : ℝ} {K : ℝ → ℝ → F}
    (hK : IsTriangularLInftyL1Kernel a b K) :
    0 ≤ triangularKernelL1Sup a b K ∧
      ∀ t ∈ Icc a b, IntervalIntegrable (K t) volume a t ∧
        ∫ s in a..t, ‖K t s‖ ≤ triangularKernelL1Sup a b K :=
  ⟨triangularKernelL1Sup_nonneg a b K,
    fun _t ht ↦ ⟨hK.intervalIntegrable ht, hK.integral_norm_le_l1Sup ht⟩⟩

end KernelClass

/-! ### 3. Algebraic Closure and Interval Restriction -/

section AlgebraAndMono

variable {F : Type*} [NormedAddCommGroup F]

/-- Restriction of `IsTriangularLInftyL1Kernel` to a smaller closed interval `[a₁, b₁] ⊆ [a₂, b₂]`.
-/
theorem IsTriangularLInftyL1Kernel.mono {a₁ a₂ b₁ b₂ : ℝ} {K : ℝ → ℝ → F}
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) (hK : IsTriangularLInftyL1Kernel a₂ b₂ K) :
    IsTriangularLInftyL1Kernel a₁ b₁ K := by
  obtain ⟨hmeas, M, hM0, hM⟩ := hK
  refine ⟨hmeas.mono_measure (Measure.restrict_mono (triangularDomain_mono ha hb) le_rfl),
    M, hM0, fun t ht ↦ ?_⟩
  have ht2 : t ∈ Icc a₂ b₂ := ⟨ha.trans ht.1, ht.2.trans hb⟩
  obtain ⟨hint, hbound⟩ := hM t ht2
  have hsub : IntervalIntegrable (K t) volume a₁ t :=
    hint.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le ht2.1]; exact Icc_subset_Icc_left ha)
  refine ⟨hsub, ?_⟩
  have hle : ∫ s in a₁..t, ‖K t s‖ ≤ ∫ s in a₂..t, ‖K t s‖ := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht2.1]
    exact setIntegral_mono_set
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht2.1).mp hint.norm)
      (ae_of_all _ fun _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall fun s hs ↦ ⟨ha.trans_lt hs.1, hs.2⟩)
  exact hle.trans hbound

/-- The zero kernel belongs to `IsTriangularLInftyL1Kernel a b`. -/
theorem isTriangularLInftyL1Kernel_zero (a b : ℝ) :
    IsTriangularLInftyL1Kernel a b (0 : ℝ → ℝ → F) := by
  refine ⟨aestronglyMeasurable_const, 0, le_rfl, fun _t _ ↦ ⟨IntervalIntegrable.zero, ?_⟩⟩
  simp

/-- A constant kernel `fun _ _ ↦ c` belongs to `IsTriangularLInftyL1Kernel a b`. -/
theorem isTriangularLInftyL1Kernel_const (a b : ℝ) (c : F) :
    IsTriangularLInftyL1Kernel a b (fun _ _ ↦ c) := by
  refine ⟨aestronglyMeasurable_const, ‖c‖ * max (b - a) 0, by positivity, fun t ht ↦ ?_⟩
  refine ⟨intervalIntegrable_const, ?_⟩
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left
    ((sub_le_sub_right ht.2 a).trans (le_max_left _ _)) (norm_nonneg c)

/-- Pointwise sum of two kernels in `IsTriangularLInftyL1Kernel a b`. -/
theorem IsTriangularLInftyL1Kernel.add {a b : ℝ} {K₁ K₂ : ℝ → ℝ → F}
    (hK₁ : IsTriangularLInftyL1Kernel a b K₁) (hK₂ : IsTriangularLInftyL1Kernel a b K₂) :
    IsTriangularLInftyL1Kernel a b (fun t s ↦ K₁ t s + K₂ t s) := by
  obtain ⟨hm₁, M₁, hM₁0, hM₁⟩ := hK₁
  obtain ⟨hm₂, M₂, hM₂0, hM₂⟩ := hK₂
  refine ⟨hm₁.add hm₂, M₁ + M₂, add_nonneg hM₁0 hM₂0, fun t ht ↦ ?_⟩
  obtain ⟨hi₁, hb₁⟩ := hM₁ t ht
  obtain ⟨hi₂, hb₂⟩ := hM₂ t ht
  refine ⟨hi₁.add hi₂, ?_⟩
  have hle : ∫ s in a..t, ‖K₁ t s + K₂ t s‖ ≤ ∫ s in a..t, (‖K₁ t s‖ + ‖K₂ t s‖) :=
    intervalIntegral.integral_mono_on ht.1
      (hi₁.add hi₂).norm (hi₁.norm.add hi₂.norm) fun s _ ↦ norm_add_le _ _
  rw [intervalIntegral.integral_add hi₁.norm hi₂.norm] at hle
  exact hle.trans (add_le_add hb₁ hb₂)

/-- Pointwise negation of a kernel in `IsTriangularLInftyL1Kernel a b`. -/
theorem IsTriangularLInftyL1Kernel.neg {a b : ℝ} {K : ℝ → ℝ → F}
    (hK : IsTriangularLInftyL1Kernel a b K) :
    IsTriangularLInftyL1Kernel a b (fun t s ↦ -K t s) := by
  obtain ⟨hm, M, hM0, hM⟩ := hK
  refine ⟨hm.neg, M, hM0, fun t ht ↦ ?_⟩
  obtain ⟨hi, hb⟩ := hM t ht
  refine ⟨hi.neg, ?_⟩
  simpa only [norm_neg] using hb

/-- Pointwise difference of two kernels in `IsTriangularLInftyL1Kernel a b`. -/
theorem IsTriangularLInftyL1Kernel.sub {a b : ℝ} {K₁ K₂ : ℝ → ℝ → F}
    (hK₁ : IsTriangularLInftyL1Kernel a b K₁) (hK₂ : IsTriangularLInftyL1Kernel a b K₂) :
    IsTriangularLInftyL1Kernel a b (fun t s ↦ K₁ t s - K₂ t s) := by
  simpa only [sub_eq_add_neg] using hK₁.add hK₂.neg

/-- Constant scalar multiple of a kernel in `IsTriangularLInftyL1Kernel a b`. -/
theorem IsTriangularLInftyL1Kernel.smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 F]
    [IsBoundedSMul 𝕜 F] {a b : ℝ} (c : 𝕜) {K : ℝ → ℝ → F}
    (hK : IsTriangularLInftyL1Kernel a b K) :
    IsTriangularLInftyL1Kernel a b (fun t s ↦ c • K t s) := by
  obtain ⟨hm, M, hM0, hM⟩ := hK
  refine ⟨hm.const_smul c, ‖c‖ * M, mul_nonneg (norm_nonneg c) hM0, fun t ht ↦ ?_⟩
  obtain ⟨hi, hb⟩ := hM t ht
  refine ⟨hi.smul c, ?_⟩
  have hle : ∫ s in a..t, ‖c • K t s‖ ≤ ∫ s in a..t, ‖c‖ * ‖K t s‖ :=
    intervalIntegral.integral_mono_on ht.1 (hi.smul c).norm (hi.norm.const_mul _)
      fun _ _ ↦ norm_smul_le c _
  rw [intervalIntegral.integral_const_mul] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left hb (norm_nonneg c))

/-- Post-composition by a continuous `ℝ`-linear map `L : F →L[ℝ] G` preserves
`IsTriangularLInftyL1Kernel a b`. -/
theorem IsTriangularLInftyL1Kernel.map_clm [NormedSpace ℝ F] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) {a b : ℝ}
    {K : ℝ → ℝ → F} (hK : IsTriangularLInftyL1Kernel a b K) :
    IsTriangularLInftyL1Kernel a b (fun t s ↦ L (K t s)) := by
  obtain ⟨hm, M, hM0, hM⟩ := hK
  refine ⟨L.continuous.comp_aestronglyMeasurable hm, ‖L‖ * M,
    mul_nonneg (norm_nonneg L) hM0, fun t ht ↦ ?_⟩
  obtain ⟨hi, hb⟩ := hM t ht
  have hLi : IntervalIntegrable (fun s ↦ L (K t s)) volume a t :=
    ⟨L.integrable_comp hi.1, L.integrable_comp hi.2⟩
  refine ⟨hLi, ?_⟩
  have hle : ∫ s in a..t, ‖L (K t s)‖ ≤ ∫ s in a..t, ‖L‖ * ‖K t s‖ :=
    intervalIntegral.integral_mono_on ht.1 hLi.norm
      (hi.norm.const_mul _) fun s _ ↦ L.le_opNorm _
  rw [intervalIntegral.integral_const_mul] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left hb (norm_nonneg L))

end AlgebraAndMono

/-! ### 4. Continuous, Convolution, Fractional Kernels, and Bounded Forcing -/

section ConstructorsAndForcing

variable {F : Type*} [NormedAddCommGroup F]

/-- Every kernel `K : ℝ → ℝ → F` jointly continuous on `triangularDomain a b` belongs to
`IsTriangularLInftyL1Kernel a b`. -/
theorem isTriangularLInftyL1Kernel_of_continuousOn {a b : ℝ} {K : ℝ → ℝ → F}
    (hK : ContinuousOn (Function.uncurry K) (triangularDomain a b)) :
    IsTriangularLInftyL1Kernel a b K := by
  refine ⟨hK.aestronglyMeasurable (measurableSet_triangularDomain a b), ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_triangularDomain a b).exists_bound_of_continuousOn hK
  refine ⟨max C 0 * max (b - a) 0, by positivity, fun t ht ↦ ?_⟩
  have hKt : ContinuousOn (K t) (Icc a t) :=
    hK.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hs.1, hs.2, ht.2⟩
  have hint : IntervalIntegrable (K t) volume a t := hKt.intervalIntegrable_of_Icc ht.1
  refine ⟨hint, ?_⟩
  have hbound : ∫ s in a..t, ‖K t s‖ ≤ ∫ _ in a..t, max C 0 :=
    intervalIntegral.integral_mono_on ht.1 hint.norm intervalIntegrable_const fun s hs ↦
      (hC (t, s) ⟨hs.1, hs.2, ht.2⟩).trans (le_max_left _ _)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left
    ((sub_le_sub_right ht.2 a).trans (le_max_left _ _)) (le_max_right _ _))

private lemma measurePreserving_shearSub :
    MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 - p.2, p.2)) volume volume := by
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 - p.2, p.2)
  have hmeas : Measurable φ := (measurable_fst.sub measurable_snd).prodMk measurable_snd
  refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hmeas hs, Measure.volume_eq_prod ℝ ℝ,
    Measure.prod_apply_symm (hs.preimage hmeas), Measure.prod_apply_symm hs]
  refine lintegral_congr fun y ↦ ?_
  have hpre : (fun x : ℝ ↦ (x, y)) ⁻¹' (φ ⁻¹' s) =
      (fun x : ℝ ↦ x - y) ⁻¹' ((fun x : ℝ ↦ (x, y)) ⁻¹' s) := rfl
  have hsec : MeasurableSet ((fun x : ℝ ↦ (x, y)) ⁻¹' s) :=
    hs.preimage (measurable_id'.prodMk measurable_const)
  rw [hpre, (measurePreserving_sub_right (volume : Measure ℝ) y).measure_preimage
    hsec.nullMeasurableSet]

/-- Any causal convolution kernel `(t, s) ↦ k (t - s)` whose generator `k : ℝ → F` is
a.e.-strongly measurable on `[0, b - a]` and `IntervalIntegrable k volume 0 (b - a)` (when `a ≤ b`)
belongs to `IsTriangularLInftyL1Kernel a b`. -/
theorem isTriangularLInftyL1Kernel_of_convolution {a b : ℝ} {k : ℝ → F}
    (hkm : AEStronglyMeasurable k (volume.restrict (Icc 0 (b - a))))
    (hki : a ≤ b → IntervalIntegrable k volume 0 (b - a)) :
    IsTriangularLInftyL1Kernel a b (fun t s ↦ k (t - s)) := by
  by_cases hab : a ≤ b
  · have hmeas_box : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ k q.1)
        (volume.restrict (Icc 0 (b - a) ×ˢ Icc a b)) := by
      rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
      exact hkm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hpre_sub : triangularDomain a b ⊆
        (fun p : ℝ × ℝ ↦ (p.1 - p.2, p.2)) ⁻¹' (Icc 0 (b - a) ×ˢ Icc a b) := by
      rintro ⟨t, s⟩ ⟨has, hst, htb⟩
      exact ⟨⟨sub_nonneg.2 hst, by linarith⟩, ⟨has, hst.trans htb⟩⟩
    have hqmp : QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 - p.2, p.2))
        (volume.restrict (triangularDomain a b))
        (volume.restrict (Icc 0 (b - a) ×ˢ Icc a b)) :=
      (measurePreserving_shearSub.restrict_preimage
          (measurableSet_Icc.prod measurableSet_Icc)).quasiMeasurePreserving.mono_left
        (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hpre_sub le_rfl))
    refine ⟨hmeas_box.comp_quasiMeasurePreserving hqmp, ∫ u in (0 : ℝ)..(b - a), ‖k u‖,
      intervalIntegral.integral_nonneg (sub_nonneg.2 hab) fun _ _ ↦ norm_nonneg _, fun t ht ↦ ?_⟩
    have hk_sub : IntervalIntegrable k volume 0 (t - a) :=
      (hki hab).mono_set
        (by rw [uIcc_of_le (sub_nonneg.2 ht.1), uIcc_of_le (sub_nonneg.2 hab)]
            exact Icc_subset_Icc_right (sub_le_sub_right ht.2 a))
    have hslice : IntervalIntegrable (fun s ↦ k (t - s)) volume a t := by
      have hcomp := hk_sub.comp_sub_left t
      simpa only [sub_zero, sub_sub_cancel] using hcomp.symm
    refine ⟨hslice, ?_⟩
    have heq' : ∫ s in a..t, ‖k (t - s)‖ = ∫ u in (0 : ℝ)..(t - a), ‖k u‖ := by
      simpa only [sub_self] using
        intervalIntegral.integral_comp_sub_left (fun u ↦ ‖k u‖) t (a := a) (b := t)
    rw [heq']
    rw [intervalIntegral.integral_of_le (sub_nonneg.2 ht.1),
      intervalIntegral.integral_of_le (sub_nonneg.2 hab)]
    exact setIntegral_mono_set
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_nonneg.2 hab)).mp (hki hab).norm)
      (ae_of_all _ fun _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall fun u hu ↦ ⟨hu.1, hu.2.trans (sub_le_sub_right ht.2 a)⟩)
  · have hlt : b < a := lt_of_not_ge hab
    refine ⟨?_, 0, le_rfl, fun t ht ↦ absurd (ht.1.trans ht.2) (not_le_of_gt hlt)⟩
    rw [triangularDomain_eq_empty_of_lt hlt, Measure.restrict_empty]
    exact aestronglyMeasurable_zero_measure _

/-- Weakly singular fractional Volterra kernels `(t, s) ↦ (t - s) ^ (β - 1)` satisfy
`IsTriangularLInftyL1Kernel a b` for every `β > 0`. -/
theorem isTriangularLInftyL1Kernel_rpow_sub {a b β : ℝ} (hβ : 0 < β) :
    IsTriangularLInftyL1Kernel a b (fun t s ↦ (t - s) ^ (β - 1)) := by
  refine isTriangularLInftyL1Kernel_of_convolution
    ((measurable_id'.pow_const (β - 1)).aestronglyMeasurable) fun _ ↦ ?_
  exact intervalIntegral.intervalIntegrable_rpow' (by linarith)

/-- Integration of `s ↦ K t s (g s)` against a bounded a.e.-strongly measurable forcing
`g : ℝ → E` over `a..t` for any `t ∈ [a, b]`. -/
theorem IsTriangularLInftyL1Kernel.intervalIntegrable_apply_of_bounded
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F]
    {a b C : ℝ} {K : ℝ → ℝ → E →L[ℝ] F} (hK : IsTriangularLInftyL1Kernel a b K)
    {g : ℝ → E} (hgm : AEStronglyMeasurable g (volume.restrict (Icc a b)))
    (hgC : ∀ s ∈ Icc a b, ‖g s‖ ≤ C) {t : ℝ} (ht : t ∈ Icc a b) :
    IntervalIntegrable (fun s ↦ K t s (g s)) volume a t := by
  have hiK := hK.intervalIntegrable ht
  have hsub : Ioc a t ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hmeas_K : AEStronglyMeasurable (K t) (volume.restrict (Ioc a t)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hiK).aestronglyMeasurable
  have hmeas_g : AEStronglyMeasurable g (volume.restrict (Ioc a t)) :=
    hgm.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hmeas_app : AEStronglyMeasurable (fun s ↦ K t s (g s)) (volume.restrict (Ioc a t)) :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hmeas_K.prodMk hmeas_g)
  have hbound_int : IntegrableOn (fun s ↦ max C 0 * ‖K t s‖) (Ioc a t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp (hiK.norm.const_mul (max C 0))
  have hint_Ioc : IntegrableOn (fun s ↦ K t s (g s)) (Ioc a t) volume := by
    refine hbound_int.mono' hmeas_app ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
    have hs_ab : s ∈ Icc a b := hsub hs
    calc ‖K t s (g s)‖
        ≤ ‖K t s‖ * ‖g s‖ := (K t s).le_opNorm (g s)
      _ ≤ ‖K t s‖ * max C 0 :=
          mul_le_mul_of_nonneg_left ((hgC s hs_ab).trans (le_max_left _ _)) (norm_nonneg _)
      _ = max C 0 * ‖K t s‖ := mul_comm _ _
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr hint_Ioc

/-- Norm bound `‖∫ s in a..t, K t s (g s)‖ ≤ C * triangularKernelL1Sup a b K` for any bounded
a.e.-strongly measurable forcing `g` with `∀ s ∈ [a, b], ‖g s‖ ≤ C`. -/
theorem IsTriangularLInftyL1Kernel.norm_intervalIntegral_apply_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F]
    {a b C : ℝ} (hC : 0 ≤ C) {K : ℝ → ℝ → E →L[ℝ] F} (hK : IsTriangularLInftyL1Kernel a b K)
    {g : ℝ → E} (hgm : AEStronglyMeasurable g (volume.restrict (Icc a b)))
    (hgC : ∀ s ∈ Icc a b, ‖g s‖ ≤ C) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖∫ s in a..t, K t s (g s)‖ ≤ C * triangularKernelL1Sup a b K := by
  have hi := hK.intervalIntegrable_apply_of_bounded hgm hgC ht
  have hi_norm : IntervalIntegrable (fun s ↦ C * ‖K t s‖) volume a t :=
    (hK.intervalIntegrable_norm ht).const_mul C
  calc ‖∫ s in a..t, K t s (g s)‖
      ≤ ∫ s in a..t, ‖K t s (g s)‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
    _ ≤ ∫ s in a..t, C * ‖K t s‖ :=
        intervalIntegral.integral_mono_on ht.1 hi.norm hi_norm fun s hs ↦ by
          have hs_ab : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
          calc ‖K t s (g s)‖
              ≤ ‖K t s‖ * ‖g s‖ := (K t s).le_opNorm (g s)
            _ ≤ ‖K t s‖ * C := mul_le_mul_of_nonneg_left (hgC s hs_ab) (norm_nonneg _)
            _ = C * ‖K t s‖ := mul_comm _ _
    _ = C * ∫ s in a..t, ‖K t s‖ := intervalIntegral.integral_const_mul _ _
    _ ≤ C * triangularKernelL1Sup a b K :=
        mul_le_mul_of_nonneg_left (hK.integral_norm_le_l1Sup ht) hC

end ConstructorsAndForcing

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness: the constant kernel `(t, s) ↦ 3` on `[0, 2]` belongs to
`IsTriangularLInftyL1Kernel 0 2` with exact supremum `triangularKernelL1Sup = 6`. -/
theorem triangularKernelL1Sup_const_witness :
    IsTriangularLInftyL1Kernel (0 : ℝ) 2 (fun _ _ ↦ (3 : ℝ)) ∧
      triangularKernelL1Sup (0 : ℝ) 2 (fun _ _ ↦ (3 : ℝ)) = 6 := by
  have hK : IsTriangularLInftyL1Kernel (0 : ℝ) 2 (fun _ _ ↦ (3 : ℝ)) :=
    isTriangularLInftyL1Kernel_const 0 2 3
  refine ⟨hK, le_antisymm ?_ ?_⟩
  · refine hK.triangularKernelL1Sup_le (by norm_num) fun t ht ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    norm_num; linarith [ht.2]
  · have h2 : ∫ s in (0 : ℝ)..2, ‖(3 : ℝ)‖ ≤
        triangularKernelL1Sup (0 : ℝ) 2 (fun _ _ ↦ (3 : ℝ)) :=
      hK.integral_norm_le_l1Sup ⟨by norm_num, le_rfl⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    norm_num at h2 ⊢
    exact h2

/-- Singular kernel witness: the weakly singular fractional kernel `(t, s) ↦ (t - s) ^ (-1 / 2)`
on `[0, 1]` belongs to `IsTriangularLInftyL1Kernel 0 1`. -/
theorem isTriangularLInftyL1Kernel_inv_sqrt_witness :
    IsTriangularLInftyL1Kernel (0 : ℝ) 1 (fun t s ↦ (t - s) ^ (-(1 / 2 : ℝ))) := by
  have hfn : (fun t s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ))) =
      fun t s ↦ (t - s) ^ ((1 / 2 : ℝ) - 1) := by
    ext t s; norm_num
  rw [hfn]
  exact isTriangularLInftyL1Kernel_rpow_sub (by norm_num)

/-- Sharpness refutation witness: the non-integrable kernel `(t, s) ↦ (t - s)⁻¹` fails
`IsTriangularLInftyL1Kernel 0 1` because slice integrability fails at `t = 1`. -/
theorem not_isTriangularLInftyL1Kernel_inv_sub_witness :
    ¬ IsTriangularLInftyL1Kernel (0 : ℝ) 1 (fun t s ↦ (t - s)⁻¹) := by
  intro hK
  have hint : IntervalIntegrable (fun s : ℝ ↦ (1 - s)⁻¹) volume 0 1 :=
    hK.intervalIntegrable ⟨by norm_num, le_rfl⟩
  have hcomp : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume 0 1 := by
    have h := hint.comp_sub_left 1
    simpa only [sub_zero, sub_self, sub_sub_cancel] using h.symm
  rw [intervalIntegrable_inv_iff] at hcomp
  rcases hcomp with heq | hnot
  · norm_num at heq
  · exact hnot (by simp)

end Witnesses

end MeasureTheory
