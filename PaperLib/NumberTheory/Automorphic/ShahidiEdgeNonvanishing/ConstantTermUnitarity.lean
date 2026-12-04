module

public import PaperLib.NumberTheory.Automorphic.ShahidiEdgeNonvanishing.BruhatConstantTerm
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Meromorphic.Order

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Maass–Selberg Unitarity, Imaginary-Axis Holomorphy, and Constant-Term Waves

Second part of the constant-term and unitarity pillar in the Langlands–Shahidi method
(Langlands 1976 and Shahidi 1981, §§3–5), building on `BruhatConstantTerm` from standard Lean
axioms:

1. **Maass–Selberg Norm Bound, Unitarity on $\mathrm{Re}(s) = 0$, and Pole-Freeness**:
   - Spectral reflection `spectralDual s = -star s` fixing $i\mathbb{R}$, meromorphic unitary
     intertwining families `IsMeromorphicUnitaryFamily`, sesquilinear spectral-dual pairing,
     isometry `‖M (Complex.I * t) v‖ = ‖v‖`, operator norm `‖M (Complex.I * t)‖ = 1`, and
     Cauchy–Schwarz matrix-coefficient bounds `‖⟪u, M (Complex.I * t) v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖`.
   - Maass–Selberg positivity bound `0 ≤ (‖v‖ ^ 2 - ‖M (σ + I * t₀) v‖ ^ 2) / (2 * σ) →
     ‖M (σ + I * t₀) v‖ ≤ ‖v‖`, non-negative meromorphic order `0 ≤ meromorphicOrderAt` and
     analytic extension across $\mathrm{Re}(s) = 0$ from punctured-neighborhood norm boundedness,
     explicit Riemann removable-singularity `Function.update ... (limUnder ...)` holomorphy,
     matrix-coefficient holomorphy, and unconditional imaginary-axis holomorphy for every
     `IsMeromorphicUnitaryFamily`.
2. **Distinct-Frequency Non-Vanishing for $t \ne 0$, Sharp Cancellation at $t = 0$, and Cayley
   Producers**:
   - Archimedean constant-term wave `constantTermWave t f₁ f₂ a = a^{it} • f₁ + a^{-it} • f₂`,
     quarter-period evaluation at $\exp(\pi / (2 t))$, exact equivalence
     `(∀ a > 0, constantTermWave t f₁ f₂ a = 0) ↔ f₁ = 0 ∧ f₂ = 0` for $t \ne 0$, non-vanishing
     of `constantTermWave t f (M (I * t) f)` for $f \ne 0$ and $t \ne 0$, and compiled sharpness at
     $t = 0$ when $M(0) f = -f$.
   - Concrete unconditional meromorphic unitary intertwining families `cayleyUnitaryOp` on
     $\mathbb{C}$ and `weylSwapCayleyOp` on $\ell^2(\mathbb{C} \times \mathbb{C})$ exhibiting
     Maass–Selberg positivity on $\mathrm{Re}(s) > 0$, order-`(-1)` off-axis poles at $s = -\alpha$,
     and simultaneous $(\pm 1)$-eigenspace splitting at $s = 0$.

## Main declarations

- `spectralDual`, `IsMeromorphicUnitaryFamily`, `norm_intertwining_imagAxis_eq`,
  `norm_inner_intertwining_imagAxis_le`, `norm_imagAxis_of_adjoint_involution`,
  `norm_le_of_maassSelberg_quotient_nonneg`, `meromorphicOrderAt_nonneg_of_eventually_norm_le`,
  `meromorphicOrderAt_nonneg_and_analytic_imagAxis`, `analyticAt_update_limUnder_imagAxis`,
  `matrixCoeff_meromorphicOrderAt_nonneg_and_analytic_imagAxis`,
  `IsMeromorphicUnitaryFamily.meromorphicOrderAt_imagAxis_nonneg`,
  `IsMeromorphicUnitaryFamily.exists_analyticAt_imagAxis`.
- `constantTermWave`, `forall_pos_constantTermWave_eq_zero_iff`,
  `exists_pos_constantTermWave_intertwining_ne_zero`,
  `not_forall_freq_exists_pos_constantTermWave_ne_zero`, `cayleyUnitaryScalar`, `cayleyUnitaryOp`,
  `weylSwapCayleyOp`, `isMeromorphicUnitaryFamily_cayleyUnitaryOp_one`,
  `isMeromorphicUnitaryFamily_weylSwapCayleyOp_one`, `exists_isMeromorphicUnitaryFamily_witness`.
-/

@[expose] public section

namespace AutomorphicForm.LanglandsShahidi.ConstantTerm

open Filter Complex
open scoped Topology InnerProductSpace

section UnitarityAndHolomorphy

/-- Spectral reflection $\sigma^*(s) = -\bar{s}$ across the imaginary axis $\mathrm{Re}(s) = 0$. -/
def spectralDual (s : ℂ) : ℂ := -star s

/-- Defining formula for `spectralDual`. -/
lemma spectralDual_def (s : ℂ) : spectralDual s = -star s := rfl

/-- Spectral reflection fixes $0$. -/
@[simp] lemma spectralDual_zero : spectralDual 0 = 0 := by simp [spectralDual]

/-- Spectral reflection is an involution on $\mathbb{C}$. -/
@[simp] lemma spectralDual_spectralDual (s : ℂ) : spectralDual (spectralDual s) = s := by
  simp [spectralDual]

/-- Spectral reflection fixes every point $i t$ ($t \in \mathbb{R}$) on the imaginary axis. -/
@[simp] lemma spectralDual_I_mul_ofReal (t : ℝ) :
    spectralDual (Complex.I * (t : ℂ)) = Complex.I * (t : ℂ) := by simp [spectralDual]

/-- Fixed-locus characterization: $\sigma^*(s) = s$ if and only if $\mathrm{Re}(s) = 0$. -/
theorem spectralDual_eq_self_iff (s : ℂ) : spectralDual s = s ↔ s.re = 0 := by
  rw [spectralDual, Complex.ext_iff]
  simp only [neg_re, star_def, conj_re, neg_im, conj_im, neg_neg, and_true]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Meromorphic unitary intertwining operator family $M : \mathbb{C} \to \mathcal{B}(H)$ outside a
discrete exceptional set $S \subset \mathbb{C}$. -/
def IsMeromorphicUnitaryFamily {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : Set ℂ) (M : ℂ → (H →L[ℂ] H)) : Prop :=
  (∀ z : ℂ, MeromorphicAt M z) ∧
    (∀ z : ℂ, ∀ᶠ s in 𝓝[≠] z, s ∉ S) ∧
    (∀ s : ℂ, s ∉ S → star s ∉ S → M (star s) = (M s).adjoint) ∧
    ∀ s : ℂ, s ∉ S → -s ∉ S → (M (-s)).comp (M s) = ContinuousLinearMap.id ℂ H

/-- Defining equality for `IsMeromorphicUnitaryFamily`. -/
lemma isMeromorphicUnitaryFamily_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : Set ℂ) (M : ℂ → (H →L[ℂ] H)) :
    IsMeromorphicUnitaryFamily S M =
      ((∀ z : ℂ, MeromorphicAt M z) ∧
        (∀ z : ℂ, ∀ᶠ s in 𝓝[≠] z, s ∉ S) ∧
        (∀ s : ℂ, s ∉ S → star s ∉ S → M (star s) = (M s).adjoint) ∧
        ∀ s : ℂ, s ∉ S → -s ∉ S → (M (-s)).comp (M s) = ContinuousLinearMap.id ℂ H) := rfl

/-- Logical characterization of `IsMeromorphicUnitaryFamily`. -/
@[simp] lemma isMeromorphicUnitaryFamily_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : Set ℂ) (M : ℂ → (H →L[ℂ] H)) :
    IsMeromorphicUnitaryFamily S M ↔
      (∀ z : ℂ, MeromorphicAt M z) ∧
        (∀ z : ℂ, ∀ᶠ s in 𝓝[≠] z, s ∉ S) ∧
        (∀ s : ℂ, s ∉ S → star s ∉ S → M (star s) = (M s).adjoint) ∧
        ∀ s : ℂ, s ∉ S → -s ∉ S → (M (-s)).comp (M s) = ContinuousLinearMap.id ℂ H := Iff.rfl

/-- Sesquilinear spectral-dual pairing
$\langle M(-\bar{s}) u, M(s) v \rangle = \langle u, v \rangle$ derived from Hermitian reflection
$M(-\bar{s}) = M(-s)^*$ and involution $M(-s) M(s) = I$. -/
theorem sesquilinear_pairing_of_hermitian_involution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : ℂ → (H →L[ℂ] H)} {s : ℂ}
    (hherm : M (spectralDual s) = (M (-s)).adjoint)
    (hinv : (M (-s)).comp (M s) = ContinuousLinearMap.id ℂ H) (u v : H) :
    ⟪M (spectralDual s) u, M s v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [hherm, ContinuousLinearMap.adjoint_inner_left]
  have happ : M (-s) (M s v) = v := DFunLike.congr_fun hinv v
  rw [happ]

/-- Inner-product preservation $\langle M(i t) u, M(i t) v \rangle = \langle u, v \rangle$ on the
imaginary axis. -/
theorem inner_intertwining_imagAxis_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : ℂ → (H →L[ℂ] H)} {t : ℝ}
    (hherm : M (-(Complex.I * (t : ℂ))) = (M (Complex.I * (t : ℂ))).adjoint)
    (hinv : (M (-(Complex.I * (t : ℂ)))).comp (M (Complex.I * (t : ℂ))) =
      ContinuousLinearMap.id ℂ H) (u v : H) :
    ⟪M (Complex.I * (t : ℂ)) u, M (Complex.I * (t : ℂ)) v⟫_ℂ = ⟪u, v⟫_ℂ := by
  have hadj : (M (-(Complex.I * (t : ℂ)))).adjoint = M (Complex.I * (t : ℂ)) := by
    rw [hherm, ContinuousLinearMap.adjoint_adjoint]
  have hherm' : M (spectralDual (Complex.I * (t : ℂ))) =
      (M (-(Complex.I * (t : ℂ)))).adjoint := by rw [spectralDual_I_mul_ofReal, hadj]
  simpa [spectralDual_I_mul_ofReal] using
    sesquilinear_pairing_of_hermitian_involution hherm' hinv u v

/-- **Unitarity / isometry on $\mathrm{Re}(s) = 0$**: $\|M(i t) v\| = \|v\|$ for all $v \in H$. -/
theorem norm_intertwining_imagAxis_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : ℂ → (H →L[ℂ] H)} {t : ℝ}
    (hherm : M (-(Complex.I * (t : ℂ))) = (M (Complex.I * (t : ℂ))).adjoint)
    (hinv : (M (-(Complex.I * (t : ℂ)))).comp (M (Complex.I * (t : ℂ))) =
      ContinuousLinearMap.id ℂ H) (v : H) :
    ‖M (Complex.I * (t : ℂ)) v‖ = ‖v‖ := by
  have hsq : ‖M (Complex.I * (t : ℂ)) v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
    rw [inner_intertwining_imagAxis_eq hherm hinv v v]
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

/-- Operator-norm bound $\|M(i t)\|_{\mathrm{op}} \le 1$ on the imaginary axis. -/
theorem opNorm_intertwining_imagAxis_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : ℂ → (H →L[ℂ] H)} {t : ℝ}
    (hherm : M (-(Complex.I * (t : ℂ))) = (M (Complex.I * (t : ℂ))).adjoint)
    (hinv : (M (-(Complex.I * (t : ℂ)))).comp (M (Complex.I * (t : ℂ))) =
      ContinuousLinearMap.id ℂ H) :
    ‖M (Complex.I * (t : ℂ))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, norm_intertwining_imagAxis_eq hherm hinv v]

/-- Exact unit operator norm $\|M(i t)\|_{\mathrm{op}} = 1$ on any non-trivial Hilbert space. -/
theorem opNorm_intertwining_imagAxis_eq_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {M : ℂ → (H →L[ℂ] H)} {t : ℝ}
    (hherm : M (-(Complex.I * (t : ℂ))) = (M (Complex.I * (t : ℂ))).adjoint)
    (hinv : (M (-(Complex.I * (t : ℂ)))).comp (M (Complex.I * (t : ℂ))) =
      ContinuousLinearMap.id ℂ H) :
    ‖M (Complex.I * (t : ℂ))‖ = 1 := by
  refine le_antisymm (opNorm_intertwining_imagAxis_le_one hherm hinv) ?_
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  have hpos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  have hle := (M (Complex.I * (t : ℂ))).le_opNorm v₀
  rw [norm_intertwining_imagAxis_eq hherm hinv v₀] at hle
  exact (le_mul_iff_one_le_left hpos).mp hle

/-- Cauchy–Schwarz matrix-coefficient bound $|\langle u, M(i t) v \rangle| \le \|u\|\,\|v\|$ on the
imaginary axis. -/
theorem norm_inner_intertwining_imagAxis_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : ℂ → (H →L[ℂ] H)} {t : ℝ}
    (hherm : M (-(Complex.I * (t : ℂ))) = (M (Complex.I * (t : ℂ))).adjoint)
    (hinv : (M (-(Complex.I * (t : ℂ)))).comp (M (Complex.I * (t : ℂ))) =
      ContinuousLinearMap.id ℂ H) (u v : H) :
    ‖⟪u, M (Complex.I * (t : ℂ)) v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ := by
  calc
    ‖⟪u, M (Complex.I * (t : ℂ)) v⟫_ℂ‖ ≤ ‖u‖ * ‖M (Complex.I * (t : ℂ)) v‖ :=
      norm_inner_le_norm u _
    _ = ‖u‖ * ‖v‖ := by rw [norm_intertwining_imagAxis_eq hherm hinv v]

/-- Direct spectral-dual isometry on $\mathrm{Re}(s) = 0$: if $M(-\bar{s}) = M(s)^*$ and
$\langle M(-\bar{s}) (M(s) v), v \rangle = \langle v, v \rangle$ at $s = i t$, then
$\|M(i t) v\| = \|v\|$. -/
theorem norm_imagAxis_of_adjoint_involution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : ℂ → (H →L[ℂ] H)} {S : Set ℂ} {t : ℝ}
    (ht : Complex.I * (t : ℂ) ∉ S)
    (hadj : ∀ s ∉ S, M (-star s) = (M s).adjoint)
    (hinv : ∀ s ∉ S, ∀ v : H, ⟪M (-star s) (M s v), v⟫_ℂ = ⟪v, v⟫_ℂ) (v : H) :
    ‖M (Complex.I * (t : ℂ)) v‖ = ‖v‖ := by
  have hfixed : -star (Complex.I * (t : ℂ)) = Complex.I * (t : ℂ) := spectralDual_I_mul_ofReal t
  have hadj_t := hadj (Complex.I * (t : ℂ)) ht
  have hinv_t := hinv (Complex.I * (t : ℂ)) ht v
  rw [hfixed] at hadj_t hinv_t
  have hinner : ⟪M (Complex.I * (t : ℂ)) v, M (Complex.I * (t : ℂ)) v⟫_ℂ = ⟪v, v⟫_ℂ := by
    calc
      ⟪M (Complex.I * (t : ℂ)) v, M (Complex.I * (t : ℂ)) v⟫_ℂ =
          ⟪(M (Complex.I * (t : ℂ))).adjoint (M (Complex.I * (t : ℂ)) v), v⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪M (Complex.I * (t : ℂ)) (M (Complex.I * (t : ℂ)) v), v⟫_ℂ := by rw [← hadj_t]
      _ = ⟪v, v⟫_ℂ := hinv_t
  have hsq : ‖M (Complex.I * (t : ℂ)) v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hinner]
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

/-- Matrix-coefficient bound $|\langle u, M(i t) v \rangle| \le \|u\|\,\|v\|$ from direct
spectral-dual adjoint-involution relations. -/
theorem norm_inner_imagAxis_le_of_adjoint_involution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : ℂ → (H →L[ℂ] H)} {S : Set ℂ} {t : ℝ}
    (ht : Complex.I * (t : ℂ) ∉ S)
    (hadj : ∀ s ∉ S, M (-star s) = (M s).adjoint)
    (hinv : ∀ s ∉ S, ∀ v : H, ⟪M (-star s) (M s v), v⟫_ℂ = ⟪v, v⟫_ℂ) (u v : H) :
    ‖⟪u, M (Complex.I * (t : ℂ)) v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ := by
  calc
    ‖⟪u, M (Complex.I * (t : ℂ)) v⟫_ℂ‖ ≤ ‖u‖ * ‖M (Complex.I * (t : ℂ)) v‖ :=
      norm_inner_le_norm u _
    _ = ‖u‖ * ‖v‖ := by rw [norm_imagAxis_of_adjoint_involution ht hadj hinv v]

/-- **Maass–Selberg positivity norm bound**: if $\sigma > 0$ and the difference quotient
$(\|v\|^2 - \|M(\sigma + i t_0) v\|^2) / (2 \sigma)$ is non-negative, then
$\|M(\sigma + i t_0) v\| \le \|v\|$. -/
theorem norm_le_of_maassSelberg_quotient_nonneg {H : Type*} [SeminormedAddCommGroup H]
    {M : ℂ → H → H} {σ t₀ : ℝ} (hσ : 0 < σ) {v : H}
    (hms : 0 ≤ (‖v‖ ^ 2 - ‖M ((σ : ℂ) + Complex.I * (t₀ : ℂ)) v‖ ^ 2) / (2 * σ)) :
    ‖M ((σ : ℂ) + Complex.I * (t₀ : ℂ)) v‖ ≤ ‖v‖ := by
  have h2σ : 0 < 2 * σ := by linarith
  have hnum : 0 ≤ ‖v‖ ^ 2 - ‖M ((σ : ℂ) + Complex.I * (t₀ : ℂ)) v‖ ^ 2 := by
    have hmul := mul_nonneg hms h2σ.le
    rwa [div_mul_cancel₀ _ h2σ.ne'] at hmul
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_nonneg.mp hnum)

/-- Operator-norm contraction $\|M(\sigma + i t_0)\|_{\mathrm{op}} \le 1$ from global Maass–Selberg
positivity at $\sigma > 0$. -/
theorem opNorm_le_one_of_maassSelberg_quotient_nonneg {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℂ H] {M : ℂ → (H →L[ℂ] H)} {σ t₀ : ℝ} (hσ : 0 < σ)
    (hms : ∀ v : H, 0 ≤ (‖v‖ ^ 2 - ‖M ((σ : ℂ) + Complex.I * (t₀ : ℂ)) v‖ ^ 2) / (2 * σ)) :
    ‖M ((σ : ℂ) + Complex.I * (t₀ : ℂ))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  exact norm_le_of_maassSelberg_quotient_nonneg (M := fun z x ↦ M z x) hσ (hms v)

/-- Matrix-coefficient bound $|\langle u, M(\sigma + i t_0) v \rangle| \le \|u\|\,\|v\|$ from
Maass–Selberg positivity. -/
theorem norm_inner_le_of_maassSelberg_quotient_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {M : ℂ → H → H} {σ t₀ : ℝ} (hσ : 0 < σ) {v : H}
    (hms : 0 ≤ (‖v‖ ^ 2 - ‖M ((σ : ℂ) + Complex.I * (t₀ : ℂ)) v‖ ^ 2) / (2 * σ)) (u : H) :
    ‖⟪u, M ((σ : ℂ) + Complex.I * (t₀ : ℂ)) v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ := by
  calc
    ‖⟪u, M ((σ : ℂ) + Complex.I * (t₀ : ℂ)) v⟫_ℂ‖ ≤
        ‖u‖ * ‖M ((σ : ℂ) + Complex.I * (t₀ : ℂ)) v‖ := norm_inner_le_norm u _
    _ ≤ ‖u‖ * ‖v‖ :=
      mul_le_mul_of_nonneg_left (norm_le_of_maassSelberg_quotient_nonneg hσ hms) (norm_nonneg u)

/-- **Pole-freeness from punctured-neighborhood norm boundedness**: any normed-space map
$\varphi : \mathbb{C} \to E$ bounded in norm on $\mathcal{N}_{\ne}(z_0)$ satisfies
$0 \le \mathrm{ord}_{z_0}(\varphi)$. -/
theorem meromorphicOrderAt_nonneg_of_eventually_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {φ : ℂ → E} {z₀ : ℂ}
    (hbdd : ∃ C : ℝ, ∀ᶠ s in 𝓝[≠] z₀, ‖φ s‖ ≤ C) :
    0 ≤ meromorphicOrderAt φ z₀ := by
  by_contra hlt
  have hneg : meromorphicOrderAt φ z₀ < 0 := not_le.mp hlt
  rcases hbdd with ⟨C, hC⟩
  have htop : Tendsto (norm ∘ φ) (𝓝[≠] z₀) atTop :=
    (tendsto_norm_cobounded_atTop (E := E)).comp (tendsto_cobounded_of_meromorphicOrderAt_neg hneg)
  have hgt : ∀ᶠ s in 𝓝[≠] z₀, C < ‖φ s‖ := htop.eventually_gt_atTop C
  obtain ⟨s, hs_gt, hs_le⟩ := (hgt.and hC).exists
  exact lt_irrefl C (hs_gt.trans_le hs_le)

/-- **Analytic extension across a bounded meromorphic point**: if $\varphi : \mathbb{C} \to E$ is
meromorphic at $z_0$ and bounded in norm on $\mathcal{N}_{\ne}(z_0)$, then $\varphi$ agrees on
$\mathcal{N}_{\ne}(z_0)$ with a map analytic at $z_0$. -/
theorem exists_analyticAt_of_meromorphicAt_of_eventually_norm_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {φ : ℂ → E} {z₀ : ℂ}
    (hmero : MeromorphicAt φ z₀) (hbdd : ∃ C : ℝ, ∀ᶠ s in 𝓝[≠] z₀, ‖φ s‖ ≤ C) :
    ∃ g : ℂ → E, AnalyticAt ℂ g z₀ ∧ φ =ᶠ[𝓝[≠] z₀] g :=
  hmero.meromorphicOrderAt_nonneg_iff.mp (meromorphicOrderAt_nonneg_of_eventually_norm_le hbdd)

/-- **Scalar Holomorphy / No-Pole Theorem on $\mathrm{Re}(s) = 0$**: any scalar function meromorphic
at $i t_0$ and bounded on $\mathcal{N}_{\ne}(i t_0)$ has non-negative meromorphic order and agrees
near $i t_0$ with a holomorphic function. -/
theorem meromorphicOrderAt_nonneg_and_analytic_imagAxis {φ : ℂ → ℂ} {t₀ : ℝ}
    (hmero : MeromorphicAt φ (Complex.I * (t₀ : ℂ)))
    (hbdd : ∃ C : ℝ, ∀ᶠ s in 𝓝[≠] (Complex.I * (t₀ : ℂ)), ‖φ s‖ ≤ C) :
    0 ≤ meromorphicOrderAt φ (Complex.I * (t₀ : ℂ)) ∧
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g (Complex.I * (t₀ : ℂ)) ∧
        φ =ᶠ[𝓝[≠] (Complex.I * (t₀ : ℂ))] g :=
  ⟨meromorphicOrderAt_nonneg_of_eventually_norm_le hbdd,
    exists_analyticAt_of_meromorphicAt_of_eventually_norm_le hmero hbdd⟩

/-- **Explicit Riemann removable-singularity extension on $\mathrm{Re}(s) = 0$**: updating a
punctured-differentiable, punctured-bounded Banach-valued map $\varphi : \mathbb{C} \to E$ at
$i t_0$ by `limUnder (𝓝[≠] (I * t₀)) φ` yields a map analytic at $i t_0$. -/
theorem analyticAt_update_limUnder_imagAxis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {φ : ℂ → E} {t₀ : ℝ}
    (hdiff : ∀ᶠ s in 𝓝[≠] (Complex.I * (t₀ : ℂ)), DifferentiableAt ℂ φ s)
    (hbdd : ∃ C : ℝ, ∀ᶠ s in 𝓝[≠] (Complex.I * (t₀ : ℂ)), ‖φ s‖ ≤ C) :
    AnalyticAt ℂ
        (Function.update φ (Complex.I * (t₀ : ℂ))
          (limUnder (𝓝[≠] (Complex.I * (t₀ : ℂ))) φ))
        (Complex.I * (t₀ : ℂ)) ∧
      φ =ᶠ[𝓝[≠] (Complex.I * (t₀ : ℂ))]
        Function.update φ (Complex.I * (t₀ : ℂ))
          (limUnder (𝓝[≠] (Complex.I * (t₀ : ℂ))) φ) := by
  set z₀ : ℂ := Complex.I * (t₀ : ℂ)
  rcases hbdd with ⟨C, hC⟩
  have hb_sub : IsBoundedUnder (· ≤ ·) (𝓝[≠] z₀) (fun z ↦ ‖φ z - φ z₀‖) := by
    refine ⟨C + ‖φ z₀‖, eventually_map.mpr ?_⟩
    filter_upwards [hC] with z hz
    exact (norm_sub_le (φ z) (φ z₀)).trans (add_le_add hz le_rfl)
  have htend : Tendsto φ (𝓝[≠] z₀) (𝓝 (limUnder (𝓝[≠] z₀) φ)) :=
    Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hdiff hb_sub
  have heq : Function.update φ z₀ (limUnder (𝓝[≠] z₀) φ) =ᶠ[𝓝[≠] z₀] φ := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact Function.update_of_ne hz _ _
  have hcont : ContinuousAt (Function.update φ z₀ (limUnder (𝓝[≠] z₀) φ)) z₀ :=
    continuousAt_update_same.mpr htend
  have hdiff_upd : ∀ᶠ s in 𝓝[≠] z₀,
      DifferentiableAt ℂ (Function.update φ z₀ (limUnder (𝓝[≠] z₀) φ)) s := by
    rw [eventually_nhdsWithin_iff] at hdiff ⊢
    filter_upwards [hdiff] with s hs hne
    have hlocal : Function.update φ z₀ (limUnder (𝓝[≠] z₀) φ) =ᶠ[𝓝 s] φ := by
      filter_upwards [eventually_ne_nhds hne] with w hw
      exact Function.update_of_ne hw _ _
    exact (hs hne).congr_of_eventuallyEq hlocal
  exact ⟨Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hdiff_upd hcont,
    heq.symm⟩

/-- Every matrix coefficient $s \mapsto \langle u, M(s) v \rangle_{\mathbb{C}}$ of an
operator-meromorphic family $M : \mathbb{C} \to \mathcal{B}(H)$ is meromorphic. -/
theorem meromorphicAt_inner_matrixCoeff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {M : ℂ → (H →L[ℂ] H)} {z₀ : ℂ} (hM : MeromorphicAt M z₀) (u v : H) :
    MeromorphicAt (fun s : ℂ ↦ ⟪u, M s v⟫_ℂ) z₀ := by
  obtain ⟨n, hn⟩ := hM
  let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ H v)
  have han : AnalyticAt ℂ (L ∘ fun s : ℂ ↦ (s - z₀) ^ n • M s) z₀ :=
    AnalyticAt.comp_of_eq (L.analyticAt _) hn rfl
  refine ⟨n, ?_⟩
  simpa [Function.comp_def, L, map_smul] using han

/-- **Matrix-coefficient holomorphy on $\mathrm{Re}(s) = 0$**: if
$s \mapsto \langle u, M(s) v \rangle$ is meromorphic at $i t_0$ and $\|M(s) v\| \le C$ on a
punctured neighborhood of $i t_0$, then $s \mapsto \langle u, M(s) v \rangle$ has non-negative
meromorphic order and an analytic extension at $i t_0$. -/
theorem matrixCoeff_meromorphicOrderAt_nonneg_and_analytic_imagAxis {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {M : ℂ → H → H} {t₀ : ℝ} {u v : H}
    (hmero : MeromorphicAt (fun s : ℂ ↦ ⟪u, M s v⟫_ℂ) (Complex.I * (t₀ : ℂ)))
    (hbdd : ∃ C : ℝ, ∀ᶠ s in 𝓝[≠] (Complex.I * (t₀ : ℂ)), ‖M s v‖ ≤ C) :
    0 ≤ meromorphicOrderAt (fun s : ℂ ↦ ⟪u, M s v⟫_ℂ) (Complex.I * (t₀ : ℂ)) ∧
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g (Complex.I * (t₀ : ℂ)) ∧
        (fun s : ℂ ↦ ⟪u, M s v⟫_ℂ) =ᶠ[𝓝[≠] (Complex.I * (t₀ : ℂ))] g := by
  rcases hbdd with ⟨C, hC⟩
  refine meromorphicOrderAt_nonneg_and_analytic_imagAxis hmero ⟨‖u‖ * max C 0, ?_⟩
  filter_upwards [hC] with s hs
  calc
    ‖⟪u, M s v⟫_ℂ‖ ≤ ‖u‖ * ‖M s v‖ := norm_inner_le_norm u (M s v)
    _ ≤ ‖u‖ * max C 0 :=
      mul_le_mul_of_nonneg_left (hs.trans (le_max_left C 0)) (norm_nonneg u)

/-- **Unconditional pole-freeness of `IsMeromorphicUnitaryFamily` across $\mathrm{Re}(s) = 0$**:
every meromorphic unitary intertwining family outside a discrete set $S$ has non-negative
meromorphic order at *every* point $i t_0$ ($t_0 \in \mathbb{R}$) of the imaginary axis. -/
theorem IsMeromorphicUnitaryFamily.meromorphicOrderAt_imagAxis_nonneg {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {S : Set ℂ}
    {M : ℂ → (H →L[ℂ] H)} (hM : IsMeromorphicUnitaryFamily S M) (t₀ : ℝ) :
    0 ≤ meromorphicOrderAt M (Complex.I * (t₀ : ℂ)) := by
  by_contra hlt
  have hneg : meromorphicOrderAt M (Complex.I * (t₀ : ℂ)) < 0 := not_le.mp hlt
  let ι : ℝ → ℂ := fun t ↦ Complex.I * (t : ℂ)
  have hι_cont : Continuous ι := continuous_const.mul Complex.continuous_ofReal
  have hι_inj : Function.Injective ι :=
    (mul_right_injective₀ Complex.I_ne_zero).comp Complex.ofReal_injective
  have hι_nhds : Tendsto ι (𝓝[≠] t₀) (𝓝[≠] (Complex.I * (t₀ : ℂ))) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ι
      hι_cont.continuousWithinAt.tendsto
      (eventually_nhdsWithin_of_forall fun t ht ↦ hι_inj.ne ht)
  let negι : ℝ → ℂ := fun t ↦ -(Complex.I * (t : ℂ))
  have hnegι_cont : Continuous negι := (continuous_const.mul Complex.continuous_ofReal).neg
  have hnegι_inj : Function.Injective negι :=
    neg_injective.comp ((mul_right_injective₀ Complex.I_ne_zero).comp Complex.ofReal_injective)
  have hnegι_nhds : Tendsto negι (𝓝[≠] t₀) (𝓝[≠] (-(Complex.I * (t₀ : ℂ)))) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within negι
      hnegι_cont.continuousWithinAt.tendsto
      (eventually_nhdsWithin_of_forall fun t ht ↦ hnegι_inj.ne ht)
  have htop : Tendsto ((norm ∘ M) ∘ ι) (𝓝[≠] t₀) atTop :=
    ((tendsto_norm_cobounded_atTop (E := H →L[ℂ] H)).comp
      (tendsto_cobounded_of_meromorphicOrderAt_neg hneg)).comp hι_nhds
  have hgt : ∀ᶠ t in 𝓝[≠] t₀, (1 : ℝ) < ‖M (ι t)‖ := htop.eventually_gt_atTop 1
  have hs_pos : ∀ᶠ t in 𝓝[≠] t₀, ι t ∉ S := hι_nhds.eventually (hM.2.1 (Complex.I * (t₀ : ℂ)))
  have hs_neg : ∀ᶠ t in 𝓝[≠] t₀, negι t ∉ S :=
    hnegι_nhds.eventually (hM.2.1 (-(Complex.I * (t₀ : ℂ))))
  obtain ⟨t₁, ⟨hgt₁, hs₁⟩, hns₁⟩ := ((hgt.and hs_pos).and hs_neg).exists
  have hstar₁ : star (Complex.I * (t₁ : ℂ)) = -(Complex.I * (t₁ : ℂ)) := by simp
  have hherm₁ : M (-(Complex.I * (t₁ : ℂ))) = (M (Complex.I * (t₁ : ℂ))).adjoint := by
    rw [← hstar₁]
    exact hM.2.2.1 (Complex.I * (t₁ : ℂ)) hs₁ (by simpa [hstar₁] using hns₁)
  have hinv₁ : (M (-(Complex.I * (t₁ : ℂ)))).comp (M (Complex.I * (t₁ : ℂ))) =
      ContinuousLinearMap.id ℂ H := hM.2.2.2 (Complex.I * (t₁ : ℂ)) hs₁ hns₁
  have hle₁ : ‖M (ι t₁)‖ ≤ 1 := opNorm_intertwining_imagAxis_le_one hherm₁ hinv₁
  exact lt_irrefl (1 : ℝ) (hgt₁.trans_le hle₁)

/-- **Unconditional imaginary-axis analyticity of `IsMeromorphicUnitaryFamily`**: for every
$t_0 \in \mathbb{R}$, $M$ agrees on $\mathcal{N}_{\ne}(i t_0)$ with an operator-valued map analytic
at $i t_0$. -/
theorem IsMeromorphicUnitaryFamily.exists_analyticAt_imagAxis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : Set ℂ} {M : ℂ → (H →L[ℂ] H)}
    (hM : IsMeromorphicUnitaryFamily S M) (t₀ : ℝ) :
    ∃ G : ℂ → (H →L[ℂ] H),
      AnalyticAt ℂ G (Complex.I * (t₀ : ℂ)) ∧ M =ᶠ[𝓝[≠] (Complex.I * (t₀ : ℂ))] G :=
  (hM.1 (Complex.I * (t₀ : ℂ))).meromorphicOrderAt_nonneg_iff.mp
    (hM.meromorphicOrderAt_imagAxis_nonneg t₀)

end UnitarityAndHolomorphy

section ConstantTermWave

/-- Archimedean constant-term wave $W_t(f_1, f_2, a) = a^{i t} f_1 + a^{-i t} f_2$. -/
noncomputable def constantTermWave {V : Type*} [AddCommGroup V] [Module ℂ V] (t : ℝ)
    (f₁ f₂ : V) (a : ℝ) : V :=
  ((a : ℂ) ^ (Complex.I * (t : ℂ))) • f₁ + ((a : ℂ) ^ (-(Complex.I * (t : ℂ)))) • f₂

/-- Defining formula for `constantTermWave`. -/
lemma constantTermWave_def {V : Type*} [AddCommGroup V] [Module ℂ V] (t : ℝ) (f₁ f₂ : V)
    (a : ℝ) : constantTermWave t f₁ f₂ a =
      ((a : ℂ) ^ (Complex.I * (t : ℂ))) • f₁ + ((a : ℂ) ^ (-(Complex.I * (t : ℂ)))) • f₂ := rfl

/-- Evaluation of `constantTermWave` at unit height $a = 1$ yields $f_1 + f_2$. -/
@[simp] lemma constantTermWave_at_one {V : Type*} [AddCommGroup V] [Module ℂ V] (t : ℝ)
    (f₁ f₂ : V) : constantTermWave t f₁ f₂ 1 = f₁ + f₂ := by simp [constantTermWave]

/-- Evaluation of `constantTermWave` at zero frequency $t = 0$ yields $f_1 + f_2$. -/
@[simp] lemma constantTermWave_zero_freq {V : Type*} [AddCommGroup V] [Module ℂ V] (f₁ f₂ : V)
    (a : ℝ) : constantTermWave 0 f₁ f₂ a = f₁ + f₂ := by simp [constantTermWave]

/-- `constantTermWave` vanishes on $(0, 0)$. -/
@[simp] lemma constantTermWave_zero_vectors {V : Type*} [AddCommGroup V] [Module ℂ V] (t : ℝ)
    (a : ℝ) : constantTermWave t (0 : V) (0 : V) a = 0 := by simp [constantTermWave]

/-- Quarter-period evaluation: for $t \ne 0$, $W_t(f_1, f_2, \exp(\pi / (2 t))) = i f_1 - i f_2$. -/
theorem constantTermWave_exp_pi_div_two_mul {V : Type*} [AddCommGroup V] [Module ℂ V] {t : ℝ}
    (ht : t ≠ 0) (f₁ f₂ : V) :
    constantTermWave t f₁ f₂ (Real.exp (Real.pi / (2 * t))) =
      Complex.I • f₁ - Complex.I • f₂ := by
  set a : ℝ := Real.exp (Real.pi / (2 * t))
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
  have hlog : Complex.log (a : ℂ) = ((Real.pi / (2 * t) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log ha_pos.le]
    simp [a]
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hexp₁ : ((Real.pi / (2 * t) : ℝ) : ℂ) * (Complex.I * (t : ℂ)) =
      (Real.pi : ℂ) / 2 * Complex.I := by
    push_cast
    field_simp [htc]
  have hexp₂ : ((Real.pi / (2 * t) : ℝ) : ℂ) * (-(Complex.I * (t : ℂ))) =
      -((Real.pi : ℂ) / 2 * Complex.I) := by rw [mul_neg, hexp₁]
  have hp₁ : (a : ℂ) ^ (Complex.I * (t : ℂ)) = Complex.I := by
    rw [Complex.cpow_def_of_ne_zero ha_ne, hlog, hexp₁, Complex.exp_pi_div_two_mul_I]
  have hp₂ : (a : ℂ) ^ (-(Complex.I * (t : ℂ))) = -Complex.I := by
    rw [Complex.cpow_def_of_ne_zero ha_ne, hlog, hexp₂, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, inv_I]
  rw [constantTermWave_def, hp₁, hp₂, neg_smul, sub_eq_add_neg]

/-- **Distinct-frequency linear independence**: for $t \ne 0$, $W_t(f_1, f_2, a) = 0$ for all
$a > 0$ if and only if $f_1 = 0$ and $f_2 = 0$. -/
theorem forall_pos_constantTermWave_eq_zero_iff {V : Type*} [AddCommGroup V] [Module ℂ V] {t : ℝ}
    (ht : t ≠ 0) (f₁ f₂ : V) :
    (∀ a : ℝ, 0 < a → constantTermWave t f₁ f₂ a = 0) ↔ f₁ = 0 ∧ f₂ = 0 := by
  refine ⟨fun hall ↦ ?_, ?_⟩
  · have h1 : f₁ + f₂ = 0 := by simpa using hall 1 zero_lt_one
    have hf₂ : f₂ = -f₁ := eq_neg_of_add_eq_zero_right h1
    have hq : Complex.I • f₁ - Complex.I • f₂ = 0 := by
      rw [← constantTermWave_exp_pi_div_two_mul ht f₁ f₂]
      exact hall (Real.exp (Real.pi / (2 * t))) (Real.exp_pos _)
    rw [hf₂, smul_neg, sub_neg_eq_add, ← add_smul] at hq
    have h2I : (Complex.I + Complex.I : ℂ) ≠ 0 := by
      rw [(two_mul Complex.I).symm]
      exact mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hf₁ : f₁ = 0 := by
      have hinv := congrArg (fun x : V ↦ (Complex.I + Complex.I : ℂ)⁻¹ • x) hq
      simpa [inv_smul_smul₀ h2I] using hinv
    exact ⟨hf₁, by simp [hf₂, hf₁]⟩
  · rintro ⟨rfl, rfl⟩ a _
    exact constantTermWave_zero_vectors t a

/-- **Eisenstein constant-term non-vanishing on $\mathrm{Re}(s) = 0$ for $t \ne 0$**: for any $M$,
$f \ne 0$, and $t \ne 0$, there exists $a > 0$ with $W_t(f, M(i t) f, a) \ne 0$. -/
theorem exists_pos_constantTermWave_intertwining_ne_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (M : ℂ → V → V) {f : V} (hf : f ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ constantTermWave t f (M (Complex.I * (t : ℂ)) f) a ≠ 0 := by
  by_contra hall
  simp only [not_exists, not_and, not_ne_iff] at hall
  exact hf ((forall_pos_constantTermWave_eq_zero_iff ht f (M (Complex.I * (t : ℂ)) f)).mp hall).1

/-- **Self-dual cancellation at $t = 0$**: whenever $M(0) f = -f$, $W_0(f, M(0) f, a) = 0$. -/
theorem constantTermWave_zero_eq_zero_of_neg {V : Type*} [AddCommGroup V] [Module ℂ V]
    {M : ℂ → V → V} {f : V} (hneg : M 0 f = -f) (a : ℝ) :
    constantTermWave 0 f (M 0 f) a = 0 := by
  rw [constantTermWave_zero_freq, hneg, add_neg_cancel]

/-- **Compiled sharpness of $t \ne 0$**: on any non-trivial $V$, when $M(0) = -\mathrm{id}_V$, the
hypothesis $t \ne 0$ in `exists_pos_constantTermWave_intertwining_ne_zero` cannot be dropped. -/
theorem not_forall_freq_exists_pos_constantTermWave_ne_zero {V : Type*} [AddCommGroup V]
    [Module ℂ V] [Nontrivial V] {M : ℂ → V → V} (hM0 : ∀ v : V, M 0 v = -v) :
    ¬ (∀ (t : ℝ) (f : V), f ≠ 0 →
      ∃ a : ℝ, 0 < a ∧ constantTermWave t f (M (Complex.I * (t : ℂ)) f) a ≠ 0) := by
  intro hall
  obtain ⟨f₀, hf₀⟩ := exists_ne (0 : V)
  obtain ⟨a, _, hne⟩ := hall 0 f₀ hf₀
  have hzero : constantTermWave 0 f₀ (M (Complex.I * ((0 : ℝ) : ℂ)) f₀) a = 0 := by
    simpa using constantTermWave_zero_eq_zero_of_neg (M := M) (hM0 f₀) a
  exact hne hzero

end ConstantTermWave

section CayleyProducers

/-- Scalar Cayley scattering factor $c_\alpha(s) = -(\alpha - s) / (\alpha + s)$. -/
noncomputable def cayleyUnitaryScalar (α : ℝ) (s : ℂ) : ℂ := -(((α : ℂ) - s) / ((α : ℂ) + s))

/-- Defining formula for `cayleyUnitaryScalar`. -/
lemma cayleyUnitaryScalar_def (α : ℝ) (s : ℂ) :
    cayleyUnitaryScalar α s = -(((α : ℂ) - s) / ((α : ℂ) + s)) := rfl

/-- Two-point real singular/zero locus $S_\alpha = \{-\alpha, \alpha\} \subset \mathbb{C}$. -/
def cayleyPoleSet (α : ℝ) : Set ℂ := {-(α : ℂ), (α : ℂ)}

/-- Defining formula for `cayleyPoleSet`. -/
lemma cayleyPoleSet_def (α : ℝ) (s : ℂ) :
    s ∈ cayleyPoleSet α ↔ s = -(α : ℂ) ∨ s = (α : ℂ) := Iff.rfl

/-- Rank-one Cayley intertwining operator $M_\alpha^{(1)}(s) = c_\alpha(s)\, \mathrm{id}$. -/
noncomputable def cayleyUnitaryOp (α : ℝ) (s : ℂ) : ℂ →L[ℂ] ℂ :=
  cayleyUnitaryScalar α s • ContinuousLinearMap.id ℂ ℂ

/-- Defining formula for `cayleyUnitaryOp`. -/
lemma cayleyUnitaryOp_def (α : ℝ) (s : ℂ) :
    cayleyUnitaryOp α s = cayleyUnitaryScalar α s • ContinuousLinearMap.id ℂ ℂ := rfl

/-- Unitary coordinate-swap operator $J(z_1, z_2) = (z_2, z_1)$ on $\ell^2(\mathbb{C} \times
\mathbb{C})$. -/
noncomputable def weylSwapOp : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
  (LinearIsometryEquiv.withLpProdComm 2 ℂ ℂ ℂ).toContinuousLinearEquiv.toContinuousLinearMap

/-- Defining formula for `weylSwapOp`. -/
lemma weylSwapOp_def :
    weylSwapOp =
      (LinearIsometryEquiv.withLpProdComm 2 ℂ ℂ ℂ).toContinuousLinearEquiv.toContinuousLinearMap :=
  rfl

/-- Rank-two Weyl-swap Cayley intertwining operator $M_\alpha^{(2)}(s) = c_\alpha(s)\, J$. -/
noncomputable def weylSwapCayleyOp (α : ℝ) (s : ℂ) :
    WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) := cayleyUnitaryScalar α s • weylSwapOp

/-- Defining formula for `weylSwapCayleyOp`. -/
lemma weylSwapCayleyOp_def (α : ℝ) (s : ℂ) :
    weylSwapCayleyOp α s = cayleyUnitaryScalar α s • weylSwapOp := rfl

/-- For $\alpha > 0$, $c_\alpha(0) = -1$. -/
@[simp] theorem cayleyUnitaryScalar_zero {α : ℝ} (hα : 0 < α) : cayleyUnitaryScalar α 0 = -1 := by
  have hne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  simp [cayleyUnitaryScalar, div_self hne]

/-- Exact unit modulus $|c_\alpha(i t)| = 1$ along the entire imaginary axis for $\alpha > 0$. -/
theorem norm_cayleyUnitaryScalar_imagAxis {α : ℝ} (hα : 0 < α) (t : ℝ) :
    ‖cayleyUnitaryScalar α (Complex.I * (t : ℂ))‖ = 1 := by
  rw [cayleyUnitaryScalar, norm_neg, norm_div]
  have hden_pos : 0 < ‖(α : ℂ) + Complex.I * (t : ℂ)‖ := by
    rw [norm_pos_iff]
    intro hzero
    have hre := congrArg Complex.re hzero
    simp at hre
    linarith
  rw [div_eq_one_iff_eq hden_pos.ne']
  have hsq : ‖(α : ℂ) - Complex.I * (t : ℂ)‖ ^ 2 = ‖(α : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

/-- Contraction bound $|c_\alpha(\sigma + i t_0)| \le 1$ on $\sigma > 0$ for $\alpha > 0$. -/
theorem norm_cayleyUnitaryScalar_rightHalfPlane_le_one {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (t₀ : ℝ) : ‖cayleyUnitaryScalar α ((σ : ℂ) + Complex.I * (t₀ : ℂ))‖ ≤ 1 := by
  rw [cayleyUnitaryScalar, norm_neg, norm_div]
  have hden_pos : 0 < ‖(α : ℂ) + ((σ : ℂ) + Complex.I * (t₀ : ℂ))‖ := by
    rw [norm_pos_iff]
    intro hzero
    have hre := congrArg Complex.re hzero
    simp at hre
    linarith
  rw [div_le_one hden_pos]
  have hsq : ‖(α : ℂ) - ((σ : ℂ) + Complex.I * (t₀ : ℂ))‖ ^ 2 ≤
      ‖(α : ℂ) + ((σ : ℂ) + Complex.I * (t₀ : ℂ))‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `cayleyUnitaryOp` satisfies Maass–Selberg positivity on $\mathrm{Re}(s) = \sigma > 0$. -/
theorem maassSelberg_quotient_cayleyUnitaryOp_nonneg {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (t₀ : ℝ) (v : ℂ) :
    0 ≤ (‖v‖ ^ 2 - ‖cayleyUnitaryOp α ((σ : ℂ) + Complex.I * (t₀ : ℂ)) v‖ ^ 2) / (2 * σ) := by
  have hle : ‖cayleyUnitaryOp α ((σ : ℂ) + Complex.I * (t₀ : ℂ)) v‖ ≤ ‖v‖ := by
    change ‖cayleyUnitaryScalar α ((σ : ℂ) + Complex.I * (t₀ : ℂ)) • v‖ ≤ ‖v‖
    rw [norm_smul]
    calc
      ‖cayleyUnitaryScalar α ((σ : ℂ) + Complex.I * (t₀ : ℂ))‖ * ‖v‖ ≤ 1 * ‖v‖ :=
        mul_le_mul_of_nonneg_right
          (norm_cayleyUnitaryScalar_rightHalfPlane_le_one hα hσ t₀) (norm_nonneg v)
      _ = ‖v‖ := one_mul ‖v‖
  have hsq : ‖cayleyUnitaryOp α ((σ : ℂ) + Complex.I * (t₀ : ℂ)) v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
  exact div_nonneg (sub_nonneg.mpr hsq) (by positivity)

private lemma meromorphicAt_cayleyUnitaryScalar (α : ℝ) (z : ℂ) :
    MeromorphicAt (cayleyUnitaryScalar α) z := by
  unfold cayleyUnitaryScalar
  exact (((MeromorphicAt.const (α : ℂ) z).sub (MeromorphicAt.id z)).div
    ((MeromorphicAt.const (α : ℂ) z).add (MeromorphicAt.id z))).neg

/-- **Off-axis pole sharpness**: at $s = -\alpha < 0$, $\mathrm{ord}_{-\alpha}(c_\alpha) = -1$. -/
theorem meromorphicOrderAt_cayleyUnitaryScalar_neg_pole {α : ℝ} (hα : 0 < α) :
    meromorphicOrderAt (cayleyUnitaryScalar α) (-(α : ℂ)) = -1 := by
  change meromorphicOrderAt (cayleyUnitaryScalar α) (-(α : ℂ)) = ((-1 : ℤ) : WithTop ℤ)
  rw [meromorphicOrderAt_eq_int_iff (meromorphicAt_cayleyUnitaryScalar α (-(α : ℂ)))]
  refine ⟨fun z : ℂ ↦ z - (α : ℂ), analyticAt_id.sub analyticAt_const, ?_, ?_⟩
  · intro hzero
    have hre := congrArg Complex.re hzero
    simp at hre
    linarith
  · refine Eventually.of_forall fun z ↦ ?_
    simp only [cayleyUnitaryScalar, sub_neg_eq_add, add_comm z (α : ℂ), zpow_neg_one, smul_eq_mul,
      div_eq_mul_inv]
    ring

private lemma discrete_cayleyPoleSet (α : ℝ) (z : ℂ) :
    ∀ᶠ s in 𝓝[≠] z, s ∉ cayleyPoleSet α := by
  have hfin : (cayleyPoleSet α \ {z}).Finite := by
    rw [cayleyPoleSet]
    exact ((Set.finite_singleton (α : ℂ)).insert (-(α : ℂ))).sdiff
  have hopen : IsOpen (cayleyPoleSet α \ {z})ᶜ := hfin.isClosed.isOpen_compl
  have hmem : z ∈ (cayleyPoleSet α \ {z})ᶜ := by simp
  filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin] with s hs hne
  exact fun hs_pole ↦ hs ⟨hs_pole, hne⟩

private lemma cayleyUnitaryScalar_star (α : ℝ) (s : ℂ) :
    cayleyUnitaryScalar α (star s) = star (cayleyUnitaryScalar α s) := by simp [cayleyUnitaryScalar]

private lemma cayleyUnitaryScalar_neg_mul {α : ℝ} {s : ℂ} (hs : s ∉ cayleyPoleSet α) :
    cayleyUnitaryScalar α (-s) * cayleyUnitaryScalar α s = 1 := by
  simp only [cayleyPoleSet, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs
  have hadd : (α : ℂ) + s ≠ 0 := fun h0 ↦ hs.1 (by linear_combination h0)
  have hsub : (α : ℂ) - s ≠ 0 := fun h0 ↦ hs.2 (by linear_combination -h0)
  simp only [cayleyUnitaryScalar, sub_neg_eq_add, ← sub_eq_add_neg]
  field_simp [hadd, hsub]

/-- Rank-one Cayley family `cayleyUnitaryOp α` satisfies `IsMeromorphicUnitaryFamily`. -/
theorem isMeromorphicUnitaryFamily_cayleyUnitaryOp (α : ℝ) :
    IsMeromorphicUnitaryFamily (cayleyPoleSet α) (cayleyUnitaryOp α) := by
  have hid_adj : (ContinuousLinearMap.id ℂ ℂ).adjoint = ContinuousLinearMap.id ℂ ℂ := by
    ext
    refine ext_inner_right ℂ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    rfl
  refine ⟨fun z ↦ (meromorphicAt_cayleyUnitaryScalar α z).smul (MeromorphicAt.const _ z),
    discrete_cayleyPoleSet α, fun s _ _ ↦ ?_, fun s hs _ ↦ ?_⟩
  · rw [cayleyUnitaryOp, cayleyUnitaryOp, map_smulₛₗ, hid_adj, cayleyUnitaryScalar_star]
    rfl
  · rw [cayleyUnitaryOp, cayleyUnitaryOp, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, smul_smul, cayleyUnitaryScalar_neg_mul hs, one_smul]
    rfl

/-- Unconditional concrete producer #1: `cayleyUnitaryOp 1` on $\mathbb{C}$. -/
theorem isMeromorphicUnitaryFamily_cayleyUnitaryOp_one :
    IsMeromorphicUnitaryFamily (cayleyPoleSet 1) (cayleyUnitaryOp 1) :=
  isMeromorphicUnitaryFamily_cayleyUnitaryOp 1

/-- `weylSwapOp` is an involution ($J \circ J = \mathrm{id}$) on $\ell^2(\mathbb{C} \times
\mathbb{C})$. -/
@[simp] theorem weylSwapOp_comp_self :
    weylSwapOp.comp weylSwapOp = ContinuousLinearMap.id ℂ (WithLp 2 (ℂ × ℂ)) := by
  ext x
  exact (WithLp.ofLp_injective 2) rfl

/-- `weylSwapOp` is self-adjoint ($J^* = J$) on $\ell^2(\mathbb{C} \times \mathbb{C})$. -/
@[simp] theorem weylSwapOp_adjoint : weylSwapOp.adjoint = weylSwapOp := by
  ext u
  refine ext_inner_right ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  dsimp [weylSwapOp]
  exact add_comm _ _

/-- Rank-two Weyl-swap Cayley family `weylSwapCayleyOp α` satisfies `IsMeromorphicUnitaryFamily`. -/
theorem isMeromorphicUnitaryFamily_weylSwapCayleyOp (α : ℝ) :
    IsMeromorphicUnitaryFamily (cayleyPoleSet α) (weylSwapCayleyOp α) := by
  refine ⟨fun z ↦ (meromorphicAt_cayleyUnitaryScalar α z).smul (MeromorphicAt.const _ z),
    discrete_cayleyPoleSet α, fun s _ _ ↦ ?_, fun s hs _ ↦ ?_⟩
  · rw [weylSwapCayleyOp, weylSwapCayleyOp, map_smulₛₗ, weylSwapOp_adjoint,
      cayleyUnitaryScalar_star]
    rfl
  · rw [weylSwapCayleyOp, weylSwapCayleyOp, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, smul_smul, cayleyUnitaryScalar_neg_mul hs, one_smul,
      weylSwapOp_comp_self]

/-- Unconditional concrete producer #2: `weylSwapCayleyOp 1` on $\ell^2(\mathbb{C} \times
\mathbb{C})$. -/
theorem isMeromorphicUnitaryFamily_weylSwapCayleyOp_one :
    IsMeromorphicUnitaryFamily (cayleyPoleSet 1) (weylSwapCayleyOp 1) :=
  isMeromorphicUnitaryFamily_weylSwapCayleyOp 1

/-- Symmetric $(-1)$-eigenvector cancellation at $t = 0$ on $\ell^2(\mathbb{C} \times \mathbb{C})$.
-/
theorem weylSwapCayleyOp_zero_symm_cancel {α : ℝ} (hα : 0 < α) :
    let vPos : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (1, 1)
    vPos ≠ 0 ∧ weylSwapCayleyOp α 0 vPos = -vPos ∧
      ∀ a : ℝ, constantTermWave 0 vPos (weylSwapCayleyOp α 0 vPos) a = 0 := by
  dsimp only
  set vPos : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (1, 1)
  have hv_ne : vPos ≠ 0 := by
    intro h0
    have h1 : (WithLp.ofLp vPos).1 = 0 := by
      rw [h0]
      rfl
    exact one_ne_zero h1
  have hv_act : weylSwapCayleyOp α 0 vPos = -vPos := by
    let _ : AddCommGroup (WithLp 2 (ℂ × ℂ)) := inferInstance
    let _ : AddCommGroup (WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) := inferInstance
    rw [weylSwapCayleyOp, cayleyUnitaryScalar_zero hα, neg_one_smul]
    exact (WithLp.ofLp_injective 2) rfl
  exact ⟨hv_ne, hv_act,
    fun a ↦ constantTermWave_zero_eq_zero_of_neg (M := fun z x ↦ weylSwapCayleyOp α z x) hv_act a⟩

/-- Antisymmetric $(+1)$-eigenvector non-vanishing at $t = 0$ on $\ell^2(\mathbb{C} \times
\mathbb{C})$. -/
theorem weylSwapCayleyOp_zero_antisymm_nonvanishing {α : ℝ} (hα : 0 < α) :
    let vNeg : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (1, -1)
    vNeg ≠ 0 ∧ weylSwapCayleyOp α 0 vNeg = vNeg ∧
      ∀ a : ℝ, constantTermWave 0 vNeg (weylSwapCayleyOp α 0 vNeg) a ≠ 0 := by
  dsimp only
  set vNeg : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (1, -1)
  have hv_ne : vNeg ≠ 0 := by
    intro h0
    have h1 : (WithLp.ofLp vNeg).1 = 0 := by
      rw [h0]
      rfl
    exact one_ne_zero h1
  have hv_act : weylSwapCayleyOp α 0 vNeg = vNeg := by
    let _ : AddCommGroup (WithLp 2 (ℂ × ℂ)) := inferInstance
    let _ : AddCommGroup (WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) := inferInstance
    rw [weylSwapCayleyOp, cayleyUnitaryScalar_zero hα, neg_one_smul]
    refine (WithLp.ofLp_injective 2) ?_
    change (-(-1 : ℂ), -(1 : ℂ)) = ((1 : ℂ), (-1 : ℂ))
    simp
  refine ⟨hv_ne, hv_act, fun a hzero ↦ ?_⟩
  rw [constantTermWave_zero_freq, hv_act] at hzero
  have h1 : (WithLp.ofLp (vNeg + vNeg)).1 = 0 := by
    rw [hzero]
    rfl
  change (1 : ℂ) + 1 = 0 at h1
  norm_num at h1

/-- **Compiled sharpness for `IsMeromorphicUnitaryFamily`**: the constant dilation
$s \mapsto 2\, \mathrm{id}_{\mathbb{C}}$ fails `IsMeromorphicUnitaryFamily` for every discrete
$S \subset \mathbb{C}$. -/
theorem not_isMeromorphicUnitaryFamily_const_two (S : Set ℂ) :
    ¬ IsMeromorphicUnitaryFamily S (fun _ : ℂ ↦ (2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) := by
  intro hfam
  have hpos : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∉ S := hfam.2.1 0
  have htend0 : Tendsto (fun s : ℂ ↦ -s) (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa using continuous_neg.continuousWithinAt (x := (0 : ℂ)) (s := {(0 : ℂ)}ᶜ) |>.tendsto
  have hneg_tend : Tendsto (fun s : ℂ ↦ -s) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun s : ℂ ↦ -s) htend0
      (eventually_nhdsWithin_of_forall fun s hs ↦ neg_ne_zero.mpr hs)
  have hneg : ∀ᶠ s in 𝓝[≠] (0 : ℂ), -s ∉ S := hneg_tend.eventually (hfam.2.1 0)
  obtain ⟨s₀, hs₀, hns₀⟩ := (hpos.and hneg).exists
  have happ := DFunLike.congr_fun (hfam.2.2.2 s₀ hs₀ hns₀) (1 : ℂ)
  simp at happ
  norm_num at happ

/-- Joint non-vacuity and sharpness witness for `IsMeromorphicUnitaryFamily` on $\mathbb{C}$ and
$\ell^2(\mathbb{C} \times \mathbb{C})$. -/
theorem exists_isMeromorphicUnitaryFamily_witness :
    (∃ (S : Set ℂ) (M : ℂ → (ℂ →L[ℂ] ℂ)),
      IsMeromorphicUnitaryFamily S M ∧ M 0 = -ContinuousLinearMap.id ℂ ℂ) ∧
    (∃ (S : Set ℂ) (M : ℂ → (WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ))),
      IsMeromorphicUnitaryFamily S M ∧ M 0 ≠ -ContinuousLinearMap.id ℂ (WithLp 2 (ℂ × ℂ))) ∧
    ∃ M : ℂ → (ℂ →L[ℂ] ℂ), ∀ S : Set ℂ, ¬ IsMeromorphicUnitaryFamily S M := by
  refine ⟨⟨cayleyPoleSet 1, cayleyUnitaryOp 1, isMeromorphicUnitaryFamily_cayleyUnitaryOp_one, ?_⟩,
    ⟨cayleyPoleSet 1, weylSwapCayleyOp 1, isMeromorphicUnitaryFamily_weylSwapCayleyOp_one, ?_⟩,
    ⟨fun _ ↦ (2 : ℂ) • ContinuousLinearMap.id ℂ ℂ, not_isMeromorphicUnitaryFamily_const_two⟩⟩
  · let _ : AddCommGroup (ℂ →L[ℂ] ℂ) := inferInstance
    rw [cayleyUnitaryOp, cayleyUnitaryScalar_zero zero_lt_one, neg_one_smul]
  · intro heq
    have hv := (weylSwapCayleyOp_zero_antisymm_nonvanishing zero_lt_one).2.1
    rw [heq] at hv
    change -(WithLp.toLp 2 ((1 : ℂ), (-1 : ℂ))) = WithLp.toLp 2 ((1 : ℂ), (-1 : ℂ)) at hv
    have h1 : (-1 : ℂ) = 1 := congrArg (fun w : WithLp 2 (ℂ × ℂ) ↦ (WithLp.ofLp w).1) hv
    norm_num at h1

end CayleyProducers

end AutomorphicForm.LanglandsShahidi.ConstantTerm

end
