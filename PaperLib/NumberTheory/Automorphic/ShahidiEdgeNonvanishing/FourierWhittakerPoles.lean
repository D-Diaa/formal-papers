module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.NumberTheory.LocalField.TateIntegral

/-!
# Cuspidal Fourier-Whittaker Poles and Shahidi Edge Non-Vanishing

This module formalizes the local-to-global analytic mechanism of F. Shahidi (1981) relating the
meromorphic divisor of generic cuspidal Eisenstein Fourier-Whittaker coefficients on the unitary
axis $\mathrm{Re}(s) = 0$ to the non-vanishing of Langlands-Shahidi $L$-functions along the edge
$\mathrm{Re}(w) = 1$ of the critical strip. All theorems are proved from standard Lean axioms
without custom axioms.

## Mathematical overview

Let $P = M N$ be a maximal parabolic subgroup of a quasi-split reductive group $G$, let $\pi$ be a
$\psi$-generic irreducible unitary cuspidal automorphic representation of $M(\mathbb{A})$, and let
$r = \bigoplus_{j=1}^m r_j$ be the adjoint decomposition of ${}^L M$ on ${}^L \mathfrak{n}$. By the
Casselman-Shalika unramified Whittaker formula outside a finite set of places $S$, the global
$\psi$-Whittaker coefficient of the Eisenstein series $E(s, f, g)$ factors as
$$
  E_\psi(s, f, 1)
    = \frac{\prod_{v \in S} W_v(s, f_v, 1)}{\prod_{j=1}^m L^S(1 + j s, \pi, r_j)}.
$$
1. **Concrete Big-Cell Local Non-Vanishing (Shahidi 1981, Theorem 3.3)**:
   Supporting a test section in the open Bruhat cell $P w_0 N$ reduces the local Whittaker integral
   at $1$ to the Fourier transform of a compactly supported test function against
   $\overline{\psi_v}$.
   - On the archimedean place $\mathbb{R}$ (`MeasureTheory.volume`), the compactly supported wave
     packet $\phi_\xi(x) = \mathbf{1}_{[0, 1]}(x) \exp(2\pi i \xi x)$ is integrable and satisfies
     $\int_{[0, 1]} e^{2\pi i \xi x} \overline{e^{2\pi i \xi x}}\,dx = 1 \ne 0$ identically in $s$.
   - On a nonarchimedean local field $K$ (`TauCeti.localAddHaar K`), for any continuous unit-modulus
     character $\psi : K \to \mathbb{C}$, the Bruhat test function supported on
     $\mathcal{O}_K = B_K(0)$ (`TauCeti.valuationBall K 0`) is integrable and satisfies
     $\int_{B_K(0)} \psi(x)\overline{\psi(x)}\,d\mu_K(x) = 1 \ne 0$ identically in $s$.
   - Consequently, for any finite set of ramified and archimedean places $S$, the finite product
     $W_S(s) = \prod_{v \in S} W_v(s)$ of such big-cell local Whittaker integrals equals $1 \ne 0$,
     so $W_S$ is entire with `meromorphicOrderAt W_S s₀ = 0` at every $s_0 \in \mathbb{C}$.

2. **Exact Meromorphic Divisor Law**:
   For `shahidiDenominator m L s = ∏ j : Fin m, L j (1 + (j.1 + 1) * s)`, meromorphy of the factors
   and `E_ψ * shahidiDenominator m L =ᶠ[𝓝[≠] s₀] W_S` with `AnalyticAt ℂ W_S s₀` and `W_S s₀ ≠ 0`
   yield the exact divisor inversion
   `meromorphicOrderAt E_ψ s₀ + meromorphicOrderAt (shahidiDenominator m L) s₀ = 0`, equivalently
   `meromorphicOrderAt E_ψ s₀ = -meromorphicOrderAt (shahidiDenominator m L) s₀`, together with the
   quotient equivalence `E_ψ =ᶠ[𝓝[≠] s₀] W_S / shahidiDenominator m L`.

3. **Pole/Vanishing Equivalences and Edge Non-Vanishing (Shahidi 1981, Prop. 4.1 and Thm. 5.1)**:
   - Vanishing of $E_\psi$ at $s_0$ is equivalent to a pole of `shahidiDenominator m L` at $s_0$,
     and a zero of `shahidiDenominator m L` at $s_0$ is equivalent to a pole of $E_\psi$ at $s_0$.
   - On the unitary axis $s_0 = i t$ ($t \in \mathbb{R}$), Langlands' spectral theory ensures that
     the intertwining operator $M(w_0, s)$ has no poles on $i \mathbb{R}$, forcing
     `0 ≤ meromorphicOrderAt E_ψ (I * t)` and
     `meromorphicOrderAt (shahidiDenominator m L) (I * t) ≤ 0`.
   - When every $L_j$ is holomorphic at $1 + (j + 1) i t$ (for $t \ne 0$), every summand in the
     divisor of `shahidiDenominator m L` is non-negative, hence every summand vanishes:
     $L_j(1 + (j + 1) i t) \ne 0$ for all $j$, and in particular $L_1(1 + i t) \ne 0$.
   - More generally, in the $m$-step inductive setting, holomorphy of $L_1$ at $1 + i t$ together
     with pole-freeness (`0 ≤ meromorphicOrderAt`) of the higher adjoint factors $j \ge 2$ at $i t$
     already forces $L_1(1 + i t) \ne 0$.

4. **Concrete Analytic/Meromorphic Witnesses and $t = 0$ Sharpness**:
   Unconditional $m = 1$ and $m = 2$ witnesses inhabit every theorem, while an explicit $m = 2$
   sharpness construction at $t = 0$ (`L₀ w = w - 1`, `L₁ w = (w - 1)⁻¹`, `W_S = 1`, `E_ψ = 2`)
   exhibits pole-zero cancellation `(1 + s - 1) * (1 + 2s - 1)⁻¹ = 1 / 2` with `L₀ 1 = 0`, proving
   that holomorphy of the higher adjoint factors $L_j(1 + j i t)$ ($j \ge 2$) cannot be omitted.

## References

* F. Shahidi, *On certain $L$-functions*, Amer. J. Math. **103** (1981), no. 2, 297–355,
  Theorem 3.3, Proposition 4.1, and Theorem 5.1.
* R. P. Langlands, *Euler Products*, Yale Mathematical Monographs **1**, Yale University Press,
  1971.
* R. P. Langlands, *On the Functional Equations Satisfied by Eisenstein Series*, Lecture Notes in
  Mathematics **544**, Springer-Verlag, 1976.
* W. Casselman and J. Shalika, *The unramified principal series of $p$-adic groups. II. The
  Whittaker function*, Compositio Math. **41** (1980), no. 2, 207–231.
* S. Gelbart and F. Shahidi, *Analytic Properties of Automorphic $L$-Functions*, Perspectives in
  Mathematics **6**, Academic Press, 1988.
-/

@[expose] public section

open Filter MeasureTheory Measure Set Topology ValuativeRel WithTop.LinearOrderedAddCommGroup
open scoped ENNReal LaurentSeries

namespace AutomorphicForm.LanglandsShahidi.WhittakerPoles

/-! ### Private Algebraic and Analytic Order Helpers -/

private lemma complex_mul_star_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    z * star z = 1 := by
  rw [RCLike.star_def, RCLike.mul_conj, hz]
  norm_num

private lemma analyticAt_meromorphicOrderAt_eq_zero_iff {f : ℂ → ℂ} {s₀ : ℂ}
    (hf : AnalyticAt ℂ f s₀) :
    meromorphicOrderAt f s₀ = 0 ↔ f s₀ ≠ 0 := by
  rw [hf.meromorphicOrderAt_eq]
  have hmap : (analyticOrderAt f s₀).map Nat.cast = (0 : WithTop ℤ) ↔
      analyticOrderAt f s₀ = 0 := by
    cases h : analyticOrderAt f s₀ with
    | top => simp
    | coe n => simp
  rw [hmap, hf.analyticOrderAt_eq_zero]

private lemma withTop_int_eq_neg_of_add_eq_zero {a b : WithTop ℤ} (h : a + b = 0) :
    a = -b := by
  cases a with
  | top => simp at h
  | coe m =>
    cases b with
    | top => simp at h
    | coe n =>
      rw [← WithTop.coe_add, WithTop.coe_eq_zero] at h
      rw [← coe_neg, WithTop.coe_inj]
      omega

private lemma withTop_int_pos_iff_neg_of_add_eq_zero {a b : WithTop ℤ} (h : a + b = 0) :
    0 < a ↔ b < 0 := by
  cases a with
  | top => simp at h
  | coe m =>
    cases b with
    | top => simp at h
    | coe n =>
      rw [← WithTop.coe_add, WithTop.coe_eq_zero] at h
      rw [← WithTop.coe_zero, WithTop.coe_lt_coe, WithTop.coe_lt_coe]
      omega

private lemma withTop_int_nonpos_of_nonneg_of_add_eq_zero {a b : WithTop ℤ}
    (h : a + b = 0) (ha : 0 ≤ a) :
    b ≤ 0 := by
  cases a with
  | top => simp at h
  | coe m =>
    cases b with
    | top => simp at h
    | coe n =>
      rw [← WithTop.coe_add, WithTop.coe_eq_zero] at h
      rw [← WithTop.coe_zero, WithTop.coe_le_coe] at ha ⊢
      omega

private lemma withTop_int_eq_zero_of_add_eq_zero_of_right_eq_zero {a b : WithTop ℤ}
    (h : a + b = 0) (hb : b = 0) :
    a = 0 := by
  rw [hb, add_zero] at h
  exact h

private lemma finset_sum_withTop_int_eq_zero_of_nonneg_of_nonpos {ι : Type*} {s : Finset ι}
    {f : ι → WithTop ℤ} (hnonneg : ∀ i ∈ s, 0 ≤ f i) (hnonpos : ∑ i ∈ s, f i ≤ 0) :
    ∀ i ∈ s, f i = 0 := by
  intro i hi
  have hle : f i ≤ ∑ j ∈ s, f j := Finset.single_le_sum hnonneg hi
  exact le_antisymm (hle.trans hnonpos) (hnonneg i hi)

/-! ### 1. Concrete Big-Cell Local Whittaker Test Sections (`Theorem 3.3`) -/

section ArchimedeanBigCell

/-- Standard additive unitary character $\psi_\xi(x) = \exp(2 \pi i \xi x)$ on $\mathbb{R}$ at
frequency $\xi \in \mathbb{R}$. -/
noncomputable def archimedeanAddChar (ξ x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ξ * x)
/-- At $x = 0$, the archimedean additive character $\psi_\xi(0)$ equals $1$. -/
@[simp] theorem archimedeanAddChar_zero_right (ξ : ℝ) : archimedeanAddChar ξ 0 = 1 := by
  simp [archimedeanAddChar]
/-- Additivity $\psi_\xi(x + y) = \psi_\xi(x) \psi_\xi(y)$ of $\psi_\xi$ on $\mathbb{R}$. -/
theorem archimedeanAddChar_add (ξ x y : ℝ) :
    archimedeanAddChar ξ (x + y) = archimedeanAddChar ξ x * archimedeanAddChar ξ y := by
  unfold archimedeanAddChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
/-- Continuity of the archimedean additive character $x \mapsto \psi_\xi(x)$. -/
theorem continuous_archimedeanAddChar (ξ : ℝ) : Continuous (archimedeanAddChar ξ) := by
  unfold archimedeanAddChar
  fun_prop
/-- Unit modulus $\lvert \psi_\xi(x) \rvert = 1$ for every $\xi, x \in \mathbb{R}$. -/
@[simp] theorem norm_archimedeanAddChar (ξ x : ℝ) : ‖archimedeanAddChar ξ x‖ = 1 := by
  unfold archimedeanAddChar
  have h_arg : (2 : ℂ) * Real.pi * Complex.I * ξ * x =
      ((2 * Real.pi * ξ * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h_arg, Complex.norm_exp_ofReal_mul_I]
/-- Pointwise orthogonality $\psi_\xi(x)\,\overline{\psi_\xi(x)} = 1$ on $\mathbb{R}$. -/
theorem archimedeanAddChar_mul_star (ξ x : ℝ) :
    archimedeanAddChar ξ x * star (archimedeanAddChar ξ x) = 1 :=
  complex_mul_star_eq_one_of_norm_eq_one (norm_archimedeanAddChar ξ x)
/-- Compactly supported big-cell wave packet $\phi_\xi(x) = \mathbf{1}_{[0, 1]}(x) e^{2\pi i \xi x}$
on the unipotent radical $N(\mathbb{R}) \cong \mathbb{R}$. -/
noncomputable def archimedeanBigCellWavePacket (ξ : ℝ) : ℝ → ℂ :=
  Set.indicator (Set.Icc (0 : ℝ) 1) (archimedeanAddChar ξ)
/-- On $[0, 1]$, `archimedeanBigCellWavePacket ξ` agrees with $\exp(2\pi i \xi x)$. -/
theorem archimedeanBigCellWavePacket_apply_of_mem {ξ x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    archimedeanBigCellWavePacket ξ x = Complex.exp (2 * Real.pi * Complex.I * ξ * x) :=
  Set.indicator_of_mem hx (archimedeanAddChar ξ)
/-- Outside $[0, 1]$, `archimedeanBigCellWavePacket ξ` vanishes identically. -/
theorem archimedeanBigCellWavePacket_apply_of_notMem {ξ x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    archimedeanBigCellWavePacket ξ x = 0 :=
  Set.indicator_of_notMem hx (archimedeanAddChar ξ)
/-- The archimedean big-cell wave packet $\phi_\xi$ has compact topological support in
$\mathbb{R}$. -/
theorem hasCompactSupport_archimedeanBigCellWavePacket (ξ : ℝ) :
    HasCompactSupport (archimedeanBigCellWavePacket ξ) := by
  refine (isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset (isClosed_tsupport _) ?_
  refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
  by_contra hnot
  exact hx (Set.indicator_of_notMem hnot (archimedeanAddChar ξ))
/-- The archimedean big-cell wave packet $\phi_\xi$ is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_archimedeanBigCellWavePacket (ξ : ℝ) :
    Integrable (archimedeanBigCellWavePacket ξ) volume := by
  unfold archimedeanBigCellWavePacket
  rw [integrable_indicator_iff measurableSet_Icc]
  exact (continuous_archimedeanAddChar ξ).continuousOn.integrableOn_compact isCompact_Icc
/-- The Whittaker integrand $x \mapsto \phi_\xi(x)\,\overline{\psi_\xi(x)}$ is Lebesgue integrable
on $\mathbb{R}$. -/
theorem integrable_archimedeanBigCellWavePacket_mul_star (ξ : ℝ) :
    Integrable (fun x : ℝ ↦ archimedeanBigCellWavePacket ξ x * star (archimedeanAddChar ξ x))
      volume := by
  have h_ind : (fun x : ℝ ↦ archimedeanBigCellWavePacket ξ x * star (archimedeanAddChar ξ x)) =
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℂ)) := by
    ext x
    unfold archimedeanBigCellWavePacket
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx, archimedeanAddChar_mul_star, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, zero_mul, Set.indicator_of_notMem hx]
  rw [h_ind, integrable_indicator_iff measurableSet_Icc]
  exact continuousOn_const.integrableOn_compact isCompact_Icc
/-- Concrete archimedean big-cell oscillatory integral identity:
$\int_{[0, 1]} e^{2\pi i \xi x}\,\overline{e^{2\pi i \xi x}}\,dx = 1$ for every
$\xi \in \mathbb{R}$. -/
theorem setIntegral_exp_mul_star_Icc (ξ : ℝ) :
    ∫ x in Set.Icc (0 : ℝ) 1,
      Complex.exp (2 * Real.pi * Complex.I * ξ * x) *
        star (Complex.exp (2 * Real.pi * Complex.I * ξ * x)) = 1 := by
  have h_one : (fun x : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * ξ * x) *
        star (Complex.exp (2 * Real.pi * Complex.I * ξ * x))) = fun _ : ℝ ↦ (1 : ℂ) := by
    ext x
    exact archimedeanAddChar_mul_star ξ x
  rw [h_one, MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le zero_le_one]
  norm_num
/-- Big-cell archimedean local Whittaker integral $W_\infty(s, f_\xi, 1)$ attached to a section
supported in $P w_0 N$ restricting on $w_0 N$ to $\phi_\xi$ independently of $s \in \mathbb{C}$. -/
noncomputable def archimedeanBigCellWhittaker (ξ : ℝ) (_s : ℂ) : ℂ :=
  ∫ x : ℝ, archimedeanBigCellWavePacket ξ x * star (archimedeanAddChar ξ x)
/-- Reduction of `archimedeanBigCellWhittaker ξ s` to the unit-interval integral
$\int_{[0, 1]} e^{2\pi i \xi x}\,\overline{e^{2\pi i \xi x}}\,dx$. -/
theorem archimedeanBigCellWhittaker_eq_setIntegral_Icc (ξ : ℝ) (s : ℂ) :
    archimedeanBigCellWhittaker ξ s =
      ∫ x in Set.Icc (0 : ℝ) 1,
        Complex.exp (2 * Real.pi * Complex.I * ξ * x) *
          star (Complex.exp (2 * Real.pi * Complex.I * ξ * x)) := by
  unfold archimedeanBigCellWhittaker
  have h_ind : (fun x : ℝ ↦ archimedeanBigCellWavePacket ξ x * star (archimedeanAddChar ξ x)) =
      Set.indicator (Set.Icc (0 : ℝ) 1)
        (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ξ * x) *
          star (Complex.exp (2 * Real.pi * Complex.I * ξ * x))) := by
    ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp [archimedeanBigCellWavePacket, archimedeanAddChar, hx]
    · simp [archimedeanBigCellWavePacket, hx]
  rw [h_ind, MeasureTheory.integral_indicator measurableSet_Icc]
/-- Exact evaluation $W_\infty(s, f_\xi, 1) = 1$ for every $\xi \in \mathbb{R}$ and
$s \in \mathbb{C}$. -/
@[simp] theorem archimedeanBigCellWhittaker_eq_one (ξ : ℝ) (s : ℂ) :
    archimedeanBigCellWhittaker ξ s = 1 := by
  rw [archimedeanBigCellWhittaker_eq_setIntegral_Icc, setIntegral_exp_mul_star_Icc]
/-- Non-vanishing $W_\infty(s, f_\xi, 1) \ne 0$ for every $\xi \in \mathbb{R}$ and
$s \in \mathbb{C}$. -/
theorem archimedeanBigCellWhittaker_ne_zero (ξ : ℝ) (s : ℂ) :
    archimedeanBigCellWhittaker ξ s ≠ 0 := by
  rw [archimedeanBigCellWhittaker_eq_one]
  exact one_ne_zero
/-- Entire holomorphy of $s \mapsto W_\infty(s, f_\xi, 1)$ at every $s_0 \in \mathbb{C}$. -/
theorem analyticAt_archimedeanBigCellWhittaker (ξ : ℝ) (s₀ : ℂ) :
    AnalyticAt ℂ (archimedeanBigCellWhittaker ξ) s₀ := by
  have h_eq : archimedeanBigCellWhittaker ξ = fun _ : ℂ ↦ (1 : ℂ) := by
    ext s
    exact archimedeanBigCellWhittaker_eq_one ξ s
  rw [h_eq]
  exact analyticAt_const
/-- Vanishing meromorphic order `meromorphicOrderAt (archimedeanBigCellWhittaker ξ) s₀ = 0` at every
$s_0 \in \mathbb{C}$. -/
@[simp] theorem meromorphicOrderAt_archimedeanBigCellWhittaker (ξ : ℝ) (s₀ : ℂ) :
    meromorphicOrderAt (archimedeanBigCellWhittaker ξ) s₀ = 0 :=
  (analyticAt_meromorphicOrderAt_eq_zero_iff (analyticAt_archimedeanBigCellWhittaker ξ s₀)).mpr
    (archimedeanBigCellWhittaker_ne_zero ξ s₀)

end ArchimedeanBigCell

section NonarchimedeanAndFiniteProduct

section NonarchimedeanLocalField

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

private lemma isCompact_valuationBall_zero : IsCompact (TauCeti.valuationBall K 0) := by
  rw [TauCeti.valuationBall_zero]
  exact IsNonarchimedeanLocalField.isCompact_closedBall K 1

private lemma isClosed_valuationBall_zero : IsClosed (TauCeti.valuationBall K 0) :=
  (isCompact_valuationBall_zero K).isClosed

private lemma measurableSet_valuationBall_zero [MeasurableSpace K] [BorelSpace K] :
    MeasurableSet (TauCeti.valuationBall K 0) :=
  (isClosed_valuationBall_zero K).measurableSet
/-- Nonarchimedean Bruhat test function supported on $\mathcal{O}_K = B_K(0)$
(`TauCeti.valuationBall K 0`), matching $\psi(x)$ on $B_K(0)$ and vanishing outside $B_K(0)$. -/
noncomputable def nonarchimedeanBigCellBruhat (ψ : K → ℂ) : K → ℂ :=
  Set.indicator (TauCeti.valuationBall K 0) ψ
/-- On the valuation ring $B_K(0) = \mathcal{O}_K$, `nonarchimedeanBigCellBruhat K ψ` equals
$\psi(x)$. -/
theorem nonarchimedeanBigCellBruhat_apply_of_mem {ψ : K → ℂ} {x : K}
    (hx : x ∈ TauCeti.valuationBall K 0) :
    nonarchimedeanBigCellBruhat K ψ x = ψ x :=
  Set.indicator_of_mem hx ψ
/-- Outside $B_K(0) = \mathcal{O}_K$, `nonarchimedeanBigCellBruhat K ψ` vanishes. -/
theorem nonarchimedeanBigCellBruhat_apply_of_notMem {ψ : K → ℂ} {x : K}
    (hx : x ∉ TauCeti.valuationBall K 0) :
    nonarchimedeanBigCellBruhat K ψ x = 0 :=
  Set.indicator_of_notMem hx ψ
/-- Compact support of the Bruhat test function `nonarchimedeanBigCellBruhat K ψ` on $K$. -/
theorem hasCompactSupport_nonarchimedeanBigCellBruhat (ψ : K → ℂ) :
    HasCompactSupport (nonarchimedeanBigCellBruhat K ψ) := by
  refine (isCompact_valuationBall_zero K).of_isClosed_subset (isClosed_tsupport _) ?_
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_valuationBall_zero K)
  by_contra hnot
  exact hx (Set.indicator_of_notMem hnot ψ)

section HaarIntegration

variable [MeasurableSpace K] [BorelSpace K]

/-- For any continuous map $\psi : K \to \mathbb{C}$, the Bruhat test function
`nonarchimedeanBigCellBruhat K ψ` is integrable with respect to `TauCeti.localAddHaar K`. -/
theorem integrable_nonarchimedeanBigCellBruhat {ψ : K → ℂ} (hcont : Continuous ψ) :
    Integrable (nonarchimedeanBigCellBruhat K ψ) (TauCeti.localAddHaar K) := by
  unfold nonarchimedeanBigCellBruhat
  rw [integrable_indicator_iff (measurableSet_valuationBall_zero K)]
  exact hcont.continuousOn.integrableOn_compact (isCompact_valuationBall_zero K)
/-- Exact nonarchimedean big-cell integral identity on $B_K(0) = \mathcal{O}_K$: for any
unit-modulus function $\psi : K \to \mathbb{C}$,
$\int_{B_K(0)} \psi(x)\,\overline{\psi(x)}\,d\mu_K(x) = 1$. -/
theorem setIntegral_unitModulus_mul_star_valuationBall_zero {ψ : K → ℂ}
    (hnorm : ∀ x : K, ‖ψ x‖ = 1) :
    ∫ x in TauCeti.valuationBall K 0, ψ x * star (ψ x) ∂(TauCeti.localAddHaar K) = 1 := by
  have h_one : (fun x : K ↦ ψ x * star (ψ x)) = fun _ : K ↦ (1 : ℂ) := by
    ext x
    exact complex_mul_star_eq_one_of_norm_eq_one (hnorm x)
  rw [h_one, MeasureTheory.setIntegral_const, Measure.real_def, TauCeti.valuationBall_zero,
    TauCeti.localAddHaar_integer]
  simp
/-- Big-cell nonarchimedean local Whittaker integral $W_v(s, f_\psi, 1)$ over $K$ with respect to
`TauCeti.localAddHaar K`. -/
noncomputable def nonarchimedeanBigCellWhittaker (ψ : K → ℂ) (_s : ℂ) : ℂ :=
  ∫ x : K, nonarchimedeanBigCellBruhat K ψ x * star (ψ x) ∂(TauCeti.localAddHaar K)
/-- Combined integrability and unit local Whittaker evaluation for any continuous unit-modulus
character $\psi : K \to \mathbb{C}$ on a nonarchimedean local field $K$. -/
theorem integrable_and_setIntegral_nonarchimedeanBigCellBruhat {ψ : K → ℂ}
    (hcont : Continuous ψ) (hnorm : ∀ x : K, ‖ψ x‖ = 1) :
    Integrable (nonarchimedeanBigCellBruhat K ψ) (TauCeti.localAddHaar K) ∧
      ∫ x in TauCeti.valuationBall K 0, ψ x * star (ψ x) ∂(TauCeti.localAddHaar K) = 1 ∧
      ∫ x : K, nonarchimedeanBigCellBruhat K ψ x * star (ψ x) ∂(TauCeti.localAddHaar K) = 1 := by
  refine ⟨integrable_nonarchimedeanBigCellBruhat K hcont,
    setIntegral_unitModulus_mul_star_valuationBall_zero K hnorm, ?_⟩
  have h_ind : (fun x : K ↦ nonarchimedeanBigCellBruhat K ψ x * star (ψ x)) =
      Set.indicator (TauCeti.valuationBall K 0) (fun x : K ↦ ψ x * star (ψ x)) := by
    ext x
    unfold nonarchimedeanBigCellBruhat
    by_cases hx : x ∈ TauCeti.valuationBall K 0
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
  rw [h_ind, MeasureTheory.integral_indicator (measurableSet_valuationBall_zero K)]
  exact setIntegral_unitModulus_mul_star_valuationBall_zero K hnorm
/-- Exact evaluation $W_v(s, f_\psi, 1) = 1$ on $K$ for every unit-modulus $\psi : K \to \mathbb{C}$
and $s \in \mathbb{C}$. -/
theorem nonarchimedeanBigCellWhittaker_eq_one {ψ : K → ℂ} (hnorm : ∀ x : K, ‖ψ x‖ = 1) (s : ℂ) :
    nonarchimedeanBigCellWhittaker K ψ s = 1 := by
  unfold nonarchimedeanBigCellWhittaker
  have h_ind : (fun x : K ↦ nonarchimedeanBigCellBruhat K ψ x * star (ψ x)) =
      Set.indicator (TauCeti.valuationBall K 0) (fun x : K ↦ ψ x * star (ψ x)) := by
    ext x
    unfold nonarchimedeanBigCellBruhat
    by_cases hx : x ∈ TauCeti.valuationBall K 0
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
  rw [h_ind, MeasureTheory.integral_indicator (measurableSet_valuationBall_zero K)]
  exact setIntegral_unitModulus_mul_star_valuationBall_zero K hnorm
/-- Non-vanishing $W_v(s, f_\psi, 1) \ne 0$ for every unit-modulus $\psi : K \to \mathbb{C}$ and
$s \in \mathbb{C}$. -/
theorem nonarchimedeanBigCellWhittaker_ne_zero {ψ : K → ℂ} (hnorm : ∀ x : K, ‖ψ x‖ = 1) (s : ℂ) :
    nonarchimedeanBigCellWhittaker K ψ s ≠ 0 := by
  rw [nonarchimedeanBigCellWhittaker_eq_one K hnorm]
  exact one_ne_zero
/-- Entire holomorphy of $s \mapsto W_v(s, f_\psi, 1)$ at every $s_0 \in \mathbb{C}$. -/
theorem analyticAt_nonarchimedeanBigCellWhittaker {ψ : K → ℂ} (hnorm : ∀ x : K, ‖ψ x‖ = 1)
    (s₀ : ℂ) :
    AnalyticAt ℂ (nonarchimedeanBigCellWhittaker K ψ) s₀ := by
  have h_eq : nonarchimedeanBigCellWhittaker K ψ = fun _ : ℂ ↦ (1 : ℂ) := by
    ext s
    exact nonarchimedeanBigCellWhittaker_eq_one K hnorm s
  rw [h_eq]
  exact analyticAt_const
/-- Vanishing meromorphic order `meromorphicOrderAt (nonarchimedeanBigCellWhittaker K ψ) s₀ = 0` at
every $s_0 \in \mathbb{C}$. -/
theorem meromorphicOrderAt_nonarchimedeanBigCellWhittaker {ψ : K → ℂ}
    (hnorm : ∀ x : K, ‖ψ x‖ = 1) (s₀ : ℂ) :
    meromorphicOrderAt (nonarchimedeanBigCellWhittaker K ψ) s₀ = 0 :=
  (analyticAt_meromorphicOrderAt_eq_zero_iff
    (analyticAt_nonarchimedeanBigCellWhittaker K hnorm s₀)).mpr
    (nonarchimedeanBigCellWhittaker_ne_zero K hnorm s₀)

end HaarIntegration

end NonarchimedeanLocalField
/-- Finite-place ramified and archimedean local Whittaker product
$W_S(s) = \prod_{v \in S} W_v(s)$. -/
noncomputable def finitePlaceWhittakerProduct {ι : Type*} (S : Finset ι) (W : ι → ℂ → ℂ)
    (s : ℂ) : ℂ :=
  ∏ v ∈ S, W v s
/-- Over the empty set of places, `finitePlaceWhittakerProduct ∅ W s = 1`. -/
@[simp] theorem finitePlaceWhittakerProduct_empty {ι : Type*} (W : ι → ℂ → ℂ) (s : ℂ) :
    finitePlaceWhittakerProduct (∅ : Finset ι) W s = 1 := by
  simp [finitePlaceWhittakerProduct]
/-- Multiplicative insertion step for `finitePlaceWhittakerProduct`. -/
theorem finitePlaceWhittakerProduct_insert {ι : Type*} [DecidableEq ι] {v₀ : ι} {S : Finset ι}
    (hv₀ : v₀ ∉ S) (W : ι → ℂ → ℂ) (s : ℂ) :
    finitePlaceWhittakerProduct (insert v₀ S) W s =
      W v₀ s * finitePlaceWhittakerProduct S W s :=
  Finset.prod_insert hv₀
/-- When each local big-cell Whittaker factor $W_v(s) = 1$ for $v \in S$, the finite product
$W_S(s) = \prod_{v \in S} W_v(s)$ equals $1$ for every $s \in \mathbb{C}$. -/
theorem finitePlaceWhittakerProduct_eq_one {ι : Type*} (S : Finset ι) {W : ι → ℂ → ℂ}
    (hW : ∀ v ∈ S, ∀ s : ℂ, W v s = 1) (s : ℂ) :
    finitePlaceWhittakerProduct S W s = 1 :=
  Finset.prod_eq_one fun v hv ↦ hW v hv s
/-- Non-vanishing $W_S(s) \ne 0$ for any finite product of unit-normalized big-cell Whittaker
integrals. -/
theorem finitePlaceWhittakerProduct_ne_zero_of_eq_one {ι : Type*} (S : Finset ι) {W : ι → ℂ → ℂ}
    (hW : ∀ v ∈ S, ∀ s : ℂ, W v s = 1) (s : ℂ) :
    finitePlaceWhittakerProduct S W s ≠ 0 := by
  rw [finitePlaceWhittakerProduct_eq_one S hW]
  exact one_ne_zero
/-- Entire holomorphy of $W_S$ at $s_0$ for any finite product of unit-normalized big-cell
Whittaker integrals. -/
theorem analyticAt_finitePlaceWhittakerProduct_of_eq_one {ι : Type*} (S : Finset ι)
    {W : ι → ℂ → ℂ} (hW : ∀ v ∈ S, ∀ s : ℂ, W v s = 1) (s₀ : ℂ) :
    AnalyticAt ℂ (finitePlaceWhittakerProduct S W) s₀ := by
  have h_eq : finitePlaceWhittakerProduct S W = fun _ : ℂ ↦ (1 : ℂ) := by
    ext s
    exact finitePlaceWhittakerProduct_eq_one S hW s
  rw [h_eq]
  exact analyticAt_const
/-- Vanishing meromorphic order `meromorphicOrderAt (finitePlaceWhittakerProduct S W) s₀ = 0` for
any finite product of unit-normalized big-cell Whittaker integrals. -/
theorem meromorphicOrderAt_finitePlaceWhittakerProduct_of_eq_one {ι : Type*} (S : Finset ι)
    {W : ι → ℂ → ℂ} (hW : ∀ v ∈ S, ∀ s : ℂ, W v s = 1) (s₀ : ℂ) :
    meromorphicOrderAt (finitePlaceWhittakerProduct S W) s₀ = 0 :=
  (analyticAt_meromorphicOrderAt_eq_zero_iff
    (analyticAt_finitePlaceWhittakerProduct_of_eq_one S hW s₀)).mpr
    (finitePlaceWhittakerProduct_ne_zero_of_eq_one S hW s₀)
/-- General analyticity of $W_S = \prod_{v \in S} W_v$ at $s_0$ whenever each $W_v$ ($v \in S$) is
analytic at $s_0$. -/
theorem analyticAt_finitePlaceWhittakerProduct {ι : Type*} (S : Finset ι) {W : ι → ℂ → ℂ}
    {s₀ : ℂ} (hW : ∀ v ∈ S, AnalyticAt ℂ (W v) s₀) :
    AnalyticAt ℂ (finitePlaceWhittakerProduct S W) s₀ := by
  classical
  induction S using Finset.induction with
  | empty =>
    have h_eq : finitePlaceWhittakerProduct (∅ : Finset ι) W = fun _ : ℂ ↦ (1 : ℂ) := by
      ext s
      exact finitePlaceWhittakerProduct_empty W s
    rw [h_eq]
    exact analyticAt_const
  | insert v₀ T hv₀ ih =>
    have h_eq : finitePlaceWhittakerProduct (insert v₀ T) W =
        fun s : ℂ ↦ W v₀ s * finitePlaceWhittakerProduct T W s := by
      ext s
      exact finitePlaceWhittakerProduct_insert hv₀ W s
    rw [h_eq]
    exact (hW v₀ (Finset.mem_insert_self v₀ T)).mul
      (ih fun v hv ↦ hW v (Finset.mem_insert_of_mem hv))
/-- General non-vanishing $W_S(s_0) \ne 0$ whenever $W_v(s_0) \ne 0$ for all $v \in S$. -/
theorem finitePlaceWhittakerProduct_ne_zero {ι : Type*} (S : Finset ι) {W : ι → ℂ → ℂ}
    {s₀ : ℂ} (hW : ∀ v ∈ S, W v s₀ ≠ 0) :
    finitePlaceWhittakerProduct S W s₀ ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr hW
/-- General vanishing meromorphic order of `finitePlaceWhittakerProduct S W` at $s_0$ whenever each
local factor $W_v$ ($v \in S$) is analytic and non-vanishing at $s_0$. -/
theorem meromorphicOrderAt_finitePlaceWhittakerProduct_eq_zero {ι : Type*} (S : Finset ι)
    {W : ι → ℂ → ℂ} {s₀ : ℂ} (han : ∀ v ∈ S, AnalyticAt ℂ (W v) s₀)
    (hne : ∀ v ∈ S, W v s₀ ≠ 0) :
    meromorphicOrderAt (finitePlaceWhittakerProduct S W) s₀ = 0 :=
  (analyticAt_meromorphicOrderAt_eq_zero_iff
    (analyticAt_finitePlaceWhittakerProduct S han)).mpr
    (finitePlaceWhittakerProduct_ne_zero S hne)
/-- Concrete two-place `{∞, 2}` witness combining `archimedeanBigCellWhittaker 1` on $\mathbb{R}$
and a non-constant locally constant unit-modulus function on $\mathbb{Q}_2$. -/
theorem exists_padic_and_archimedean_bigCell_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
    have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
    ∃ ψ₂ : ℚ_[2] → ℂ,
      Continuous ψ₂ ∧
      (∀ x : ℚ_[2], ‖ψ₂ x‖ = 1) ∧
      (∃ x : ℚ_[2], ψ₂ x ≠ 1) ∧
      Integrable (nonarchimedeanBigCellBruhat ℚ_[2] ψ₂) (TauCeti.localAddHaar ℚ_[2]) ∧
      (∀ s : ℂ,
        finitePlaceWhittakerProduct (Finset.univ : Finset (Fin 2))
          ![archimedeanBigCellWhittaker 1, nonarchimedeanBigCellWhittaker ℚ_[2] ψ₂] s = 1) ∧
      meromorphicOrderAt
        (finitePlaceWhittakerProduct (Finset.univ : Finset (Fin 2))
          ![archimedeanBigCellWhittaker 1, nonarchimedeanBigCellWhittaker ℚ_[2] ψ₂]) 0 = 0 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
  have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
  classical
  have hclopen : IsClopen (𝒪[ℚ_[2]] : Set ℚ_[2]) :=
    ⟨(IsNonarchimedeanLocalField.isCompact_closedBall ℚ_[2] 1).isClosed,
      Valuation.isOpen_integer⟩
  let ψ₂ : ℚ_[2] → ℂ := fun x ↦ if x ∈ (𝒪[ℚ_[2]] : Set ℚ_[2]) then (1 : ℂ) else (-1 : ℂ)
  have hcont : Continuous ψ₂ := by
    refine Continuous.if (fun a ha ↦ ?_) continuous_const continuous_const
    have ha' : a ∈ frontier (𝒪[ℚ_[2]] : Set ℚ_[2]) := ha
    rw [hclopen.frontier_eq] at ha'
    exact False.elim ha'
  have hnorm : ∀ x : ℚ_[2], ‖ψ₂ x‖ = 1 := by
    intro x
    dsimp only [ψ₂]
    by_cases hx : x ∈ (𝒪[ℚ_[2]] : Set ℚ_[2])
    · simp [hx]
    · simp [hx]
  have hnonconst : ∃ x : ℚ_[2], ψ₂ x ≠ 1 := by
    refine ⟨(2 : ℚ_[2])⁻¹, ?_⟩
    have hnot : (2 : ℚ_[2])⁻¹ ∉ (𝒪[ℚ_[2]] : Set ℚ_[2]) := by
      let u2 : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) two_ne_zero
      change ((u2⁻¹ : ℚ_[2]ˣ) : ℚ_[2]) ∉ (𝒪[ℚ_[2]] : Set ℚ_[2])
      rw [SetLike.mem_coe, ← TauCeti.mem_integralUnitsLocus_iff_coe_mem_integer,
        TauCeti.mem_integralUnitsLocus_iff, map_inv, toAdd_inv]
      have h2 := _root_.Padic.toAdd_normalizedValuation_mk0_natCast_pow 2 1 (by norm_num)
      simp only [Nat.cast_ofNat, pow_one] at h2
      rw [h2]
      omega
    dsimp only [ψ₂]
    simp only [hnot, ↓reduceIte]
    norm_num
  have hprod : ∀ v ∈ (Finset.univ : Finset (Fin 2)), ∀ s : ℂ,
      (![archimedeanBigCellWhittaker 1, nonarchimedeanBigCellWhittaker ℚ_[2] ψ₂] :
        Fin 2 → ℂ → ℂ) v s = 1 := by
    intro v _ s
    fin_cases v
    · exact archimedeanBigCellWhittaker_eq_one 1 s
    · exact nonarchimedeanBigCellWhittaker_eq_one ℚ_[2] hnorm s
  exact ⟨ψ₂, hcont, hnorm, hnonconst, integrable_nonarchimedeanBigCellBruhat ℚ_[2] hcont,
    finitePlaceWhittakerProduct_eq_one Finset.univ hprod,
    meromorphicOrderAt_finitePlaceWhittakerProduct_of_eq_one Finset.univ hprod 0⟩

end NonarchimedeanAndFiniteProduct

/-! ### 2. `shahidiDenominator` and Exact Meromorphic Order Divisor Law -/

section DivisorLaw

/-- The $m$-step Langlands-Shahidi partial $L$-function denominator
$\prod_{j=0}^{m-1} L_j(1 + (j + 1) s)$ governing the global $\psi$-Whittaker coefficient
$E_\psi(s) = W_S(s) / \prod_{j=1}^m L^S(1 + j s, \pi, r_j)$. -/
noncomputable def shahidiDenominator (m : ℕ) (L : Fin m → ℂ → ℂ) (s : ℂ) : ℂ :=
  ∏ j : Fin m, L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)
/-- When $m = 0$, `shahidiDenominator 0 L s = 1`. -/
@[simp] theorem shahidiDenominator_zero (L : Fin 0 → ℂ → ℂ) (s : ℂ) :
    shahidiDenominator 0 L s = 1 := by
  simp [shahidiDenominator]
/-- When $m = 1$, `shahidiDenominator 1 L s = L 0 (1 + s)`. -/
@[simp] theorem shahidiDenominator_one (L : Fin 1 → ℂ → ℂ) (s : ℂ) :
    shahidiDenominator 1 L s = L 0 (1 + s) := by
  simp [shahidiDenominator]
/-- When $m = 2$, `shahidiDenominator 2 L s = L 0 (1 + s) * L 1 (1 + 2 * s)`. -/
theorem shahidiDenominator_two (L : Fin 2 → ℂ → ℂ) (s : ℂ) :
    shahidiDenominator 2 L s = L 0 (1 + s) * L 1 (1 + 2 * s) := by
  rw [shahidiDenominator, Fin.prod_univ_two]
  simp
/-- Peeling off the first adjoint factor $L_0(1 + s)$ from `shahidiDenominator (m + 1) L s`. -/
theorem shahidiDenominator_succ (m : ℕ) (L : Fin (m + 1) → ℂ → ℂ) (s : ℂ) :
    shahidiDenominator (m + 1) L s =
      L 0 (1 + s) * ∏ j : Fin m, L j.succ (1 + ((j.1 + 2 : ℕ) : ℂ) * s) := by
  rw [shahidiDenominator, Fin.prod_univ_succ]
  simp [Nat.add_assoc]
/-- Analyticity of the affine Langlands-Shahidi shift-dilation $s \mapsto 1 + (j + 1) s$. -/
theorem analyticAt_shahidiShift (m : ℕ) (j : Fin m) (s₀ : ℂ) :
    AnalyticAt ℂ (fun s : ℂ ↦ 1 + ((j.1 + 1 : ℕ) : ℂ) * s) s₀ := by
  fun_prop
/-- Non-vanishing derivative $((j + 1) : \mathbb{C}) \ne 0$ of $s \mapsto 1 + (j + 1) s$ at every
$s_0 \in \mathbb{C}$. -/
theorem deriv_shahidiShift_ne_zero (m : ℕ) (j : Fin m) (s₀ : ℂ) :
    deriv (fun s : ℂ ↦ 1 + ((j.1 + 1 : ℕ) : ℂ) * s) s₀ ≠ 0 := by
  have hd : HasDerivAt (fun s : ℂ ↦ 1 + ((j.1 + 1 : ℕ) : ℂ) * s)
      (((j.1 + 1 : ℕ) : ℂ)) s₀ := by
    simpa [Pi.add_def] using (hasDerivAt_const s₀ (1 : ℂ)).add
      ((hasDerivAt_id s₀).const_mul (((j.1 + 1 : ℕ) : ℂ)))
  rw [hd.deriv]
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j.1)
/-- Meromorphy of $s \mapsto L_j(1 + (j + 1) s)$ at $s_0$ is equivalent to meromorphy of $L_j$ at
$1 + (j + 1) s_0$. -/
theorem meromorphicAt_shiftedFactor_iff {m : ℕ} {L : Fin m → ℂ → ℂ} (j : Fin m) (s₀ : ℂ) :
    MeromorphicAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) s₀ ↔
      MeromorphicAt (L j) (1 + ((j.1 + 1 : ℕ) : ℂ) * s₀) :=
  meromorphicAt_comp_iff_of_deriv_ne_zero (analyticAt_shahidiShift m j s₀)
    (deriv_shahidiShift_ne_zero m j s₀)
/-- Because $s \mapsto 1 + (j + 1) s$ has non-zero derivative $j + 1 \ge 1$, the meromorphic order
of $s \mapsto L_j(1 + (j + 1) s)$ at $s_0$ equals that of $L_j$ at $1 + (j + 1) s_0$. -/
theorem meromorphicOrderAt_shiftedFactor_eq {m : ℕ} {L : Fin m → ℂ → ℂ} (j : Fin m) (s₀ : ℂ) :
    meromorphicOrderAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) s₀ =
      meromorphicOrderAt (L j) (1 + ((j.1 + 1 : ℕ) : ℂ) * s₀) :=
  meromorphicOrderAt_comp_of_deriv_ne_zero (analyticAt_shahidiShift m j s₀)
    (deriv_shahidiShift_ne_zero m j s₀)
/-- Analyticity of $L_j$ at $1 + (j + 1) s_0$ implies analyticity of $s \mapsto L_j(1 + (j + 1) s)$
at $s_0$. -/
theorem analyticAt_shiftedFactor {m : ℕ} {L : Fin m → ℂ → ℂ} {j : Fin m} {s₀ : ℂ}
    (hL : AnalyticAt ℂ (L j) (1 + ((j.1 + 1 : ℕ) : ℂ) * s₀)) :
    AnalyticAt ℂ (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) s₀ :=
  hL.fun_comp_of_eq (analyticAt_shahidiShift m j s₀) rfl
/-- `shahidiDenominator m L` is meromorphic at $s_0$ whenever each shifted $L$-factor
$s \mapsto L_j(1 + (j + 1) s)$ is meromorphic at $s_0$. -/
theorem meromorphicAt_shahidiDenominator {m : ℕ} {L : Fin m → ℂ → ℂ} {s₀ : ℂ}
    (hL : ∀ j : Fin m, MeromorphicAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) s₀) :
    MeromorphicAt (shahidiDenominator m L) s₀ := by
  unfold shahidiDenominator
  exact MeromorphicAt.fun_prod fun j _ ↦ hL j
/-- Exact meromorphic divisor sum formula for `shahidiDenominator m L`:
$\mathrm{ord}_{s_0}(\prod_{j=0}^{m-1} L_j(1 + (j + 1) s))
  = \sum_{j=0}^{m-1} \mathrm{ord}_{s_0}(L_j(1 + (j + 1) \cdot))$. -/
theorem meromorphicOrderAt_shahidiDenominator {m : ℕ} {L : Fin m → ℂ → ℂ} {s₀ : ℂ}
    (hL : ∀ j : Fin m, MeromorphicAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) s₀) :
    meromorphicOrderAt (shahidiDenominator m L) s₀ =
      ∑ j : Fin m, meromorphicOrderAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) s₀ := by
  unfold shahidiDenominator
  exact meromorphicOrderAt_fun_prod fun j _ ↦ hL j
/-- Finiteness (`≠ ⊤`) of the meromorphic order of `shahidiDenominator m L` at $s_0$ when each
shifted $L$-factor is meromorphic with finite order at $s_0$. -/
theorem meromorphicOrderAt_shahidiDenominator_ne_top {m : ℕ} {L : Fin m → ℂ → ℂ} {s₀ : ℂ}
    (hL : ∀ j : Fin m, MeromorphicAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) s₀)
    (hnt : ∀ j : Fin m, meromorphicOrderAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) s₀ ≠ ⊤) :
    meromorphicOrderAt (shahidiDenominator m L) s₀ ≠ ⊤ := by
  rw [meromorphicOrderAt_shahidiDenominator hL]
  intro htop
  rw [WithTop.sum_eq_top] at htop
  obtain ⟨j, _, hj⟩ := htop
  exact hnt j hj
/-- Punctured-neighborhood equivalence between the quotient identity
$E_\psi(s) = W_S(s) / \mathrm{shahidiDenominator}(s)$ and the cleared-denominator identity
$E_\psi(s) \cdot \mathrm{shahidiDenominator}(s) = W_S(s)$ when each shifted factor has finite
meromorphic order (`≠ ⊤`). -/
theorem eventuallyEq_div_shahidiDenominator_iff {m : ℕ} {L : Fin m → ℂ → ℂ}
    {W_S E_ψ : ℂ → ℂ} {s₀ : ℂ}
    (hL : ∀ j : Fin m, MeromorphicAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) s₀)
    (hnt : ∀ j : Fin m, meromorphicOrderAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) s₀ ≠ ⊤) :
    (E_ψ =ᶠ[𝓝[≠] s₀] fun s ↦ W_S s / shahidiDenominator m L s) ↔
      (E_ψ * shahidiDenominator m L =ᶠ[𝓝[≠] s₀] W_S) := by
  have hd_mer : MeromorphicAt (shahidiDenominator m L) s₀ := meromorphicAt_shahidiDenominator hL
  have hd_nt : meromorphicOrderAt (shahidiDenominator m L) s₀ ≠ ⊤ :=
    meromorphicOrderAt_shahidiDenominator_ne_top hL hnt
  have hd_ne : ∀ᶠ s in 𝓝[≠] s₀, shahidiDenominator m L s ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hd_mer).mp hd_nt
  refine ⟨fun hdiv ↦ ?_, fun hmul ↦ ?_⟩
  · filter_upwards [hdiv, hd_ne] with s hs hne
    change E_ψ s * shahidiDenominator m L s = W_S s
    rw [hs, div_mul_cancel₀ _ hne]
  · filter_upwards [hmul, hd_ne] with s hs hne
    exact eq_div_of_mul_eq hne hs
/-- Exact additive divisor cancellation law: when `E_ψ * shahidiDenominator m L =ᶠ[𝓝[≠] s₀] W_S`
with $W_S$ analytic and non-vanishing at $s_0$,
$\mathrm{ord}_{s_0}(E_\psi) + \mathrm{ord}_{s_0}(\mathrm{shahidiDenominator}) = 0$. -/
theorem meromorphicOrderAt_add_shahidiDenominator_eq_zero {m : ℕ} {L : Fin m → ℂ → ℂ}
    {W_S E_ψ : ℂ → ℂ} {s₀ : ℂ}
    (hL : ∀ j : Fin m, MeromorphicAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) s₀)
    (hW_an : AnalyticAt ℂ W_S s₀) (hW_ne : W_S s₀ ≠ 0) (hE : MeromorphicAt E_ψ s₀)
    (hrel : E_ψ * shahidiDenominator m L =ᶠ[𝓝[≠] s₀] W_S) :
    meromorphicOrderAt E_ψ s₀ + meromorphicOrderAt (shahidiDenominator m L) s₀ = 0 := by
  have hW_ord : meromorphicOrderAt W_S s₀ = 0 :=
    (analyticAt_meromorphicOrderAt_eq_zero_iff hW_an).mpr hW_ne
  rw [← meromorphicOrderAt_mul hE (meromorphicAt_shahidiDenominator hL),
    meromorphicOrderAt_congr hrel, hW_ord]
/-- Exact divisor sign-inversion law:
$\mathrm{ord}_{s_0}(E_\psi) = -\mathrm{ord}_{s_0}(\mathrm{shahidiDenominator})$. -/
theorem meromorphicOrderAt_eq_neg_shahidiDenominator {m : ℕ} {L : Fin m → ℂ → ℂ}
    {W_S E_ψ : ℂ → ℂ} {s₀ : ℂ}
    (hL : ∀ j : Fin m, MeromorphicAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) s₀)
    (hW_an : AnalyticAt ℂ W_S s₀) (hW_ne : W_S s₀ ≠ 0) (hE : MeromorphicAt E_ψ s₀)
    (hrel : E_ψ * shahidiDenominator m L =ᶠ[𝓝[≠] s₀] W_S) :
    meromorphicOrderAt E_ψ s₀ = -meromorphicOrderAt (shahidiDenominator m L) s₀ :=
  withTop_int_eq_neg_of_add_eq_zero
    (meromorphicOrderAt_add_shahidiDenominator_eq_zero hL hW_an hW_ne hE hrel)
/-- Quotient-form additive divisor cancellation law from
`E_ψ =ᶠ[𝓝[≠] s₀] fun s ↦ W_S s / shahidiDenominator m L s`. -/
theorem meromorphicOrderAt_add_shahidiDenominator_eq_zero_of_div {m : ℕ} {L : Fin m → ℂ → ℂ}
    {W_S E_ψ : ℂ → ℂ} {s₀ : ℂ}
    (hL : ∀ j : Fin m, MeromorphicAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) s₀)
    (hnt : ∀ j : Fin m, meromorphicOrderAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) s₀ ≠ ⊤)
    (hW_an : AnalyticAt ℂ W_S s₀) (hW_ne : W_S s₀ ≠ 0)
    (hdiv : E_ψ =ᶠ[𝓝[≠] s₀] fun s ↦ W_S s / shahidiDenominator m L s) :
    meromorphicOrderAt E_ψ s₀ + meromorphicOrderAt (shahidiDenominator m L) s₀ = 0 := by
  have hE : MeromorphicAt E_ψ s₀ :=
    (hW_an.meromorphicAt.div (meromorphicAt_shahidiDenominator hL)).congr hdiv.symm
  exact meromorphicOrderAt_add_shahidiDenominator_eq_zero hL hW_an hW_ne hE
    ((eventuallyEq_div_shahidiDenominator_iff hL hnt).mp hdiv)
/-- Quotient-form divisor sign-inversion law from
`E_ψ =ᶠ[𝓝[≠] s₀] fun s ↦ W_S s / shahidiDenominator m L s`. -/
theorem meromorphicOrderAt_eq_neg_shahidiDenominator_of_div {m : ℕ} {L : Fin m → ℂ → ℂ}
    {W_S E_ψ : ℂ → ℂ} {s₀ : ℂ}
    (hL : ∀ j : Fin m, MeromorphicAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) s₀)
    (hnt : ∀ j : Fin m, meromorphicOrderAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) s₀ ≠ ⊤)
    (hW_an : AnalyticAt ℂ W_S s₀) (hW_ne : W_S s₀ ≠ 0)
    (hdiv : E_ψ =ᶠ[𝓝[≠] s₀] fun s ↦ W_S s / shahidiDenominator m L s) :
    meromorphicOrderAt E_ψ s₀ = -meromorphicOrderAt (shahidiDenominator m L) s₀ :=
  withTop_int_eq_neg_of_add_eq_zero
    (meromorphicOrderAt_add_shahidiDenominator_eq_zero_of_div hL hnt hW_an hW_ne hdiv)

end DivisorLaw

/-! ### 3. Pole/Vanishing Equivalences and Shahidi's Edge Non-Vanishing (`Prop. 4.1`, `Thm. 5.1`) -/

section PoleVanishingAndEdgeNonvanishing

/-- **Shahidi Pole/Vanishing Equivalence I (Proposition 4.1(a))**:
vanishing of the cuspidal Fourier-Whittaker coefficient $E_\psi$ at $s_0$ (`0 < ord E_ψ`) is
equivalent to a pole of `shahidiDenominator m L` at $s_0$ (`ord shahidiDenominator < 0`). -/
theorem pos_meromorphicOrderAt_iff_shahidiDenominator_neg {m : ℕ} {L : Fin m → ℂ → ℂ}
    {W_S E_ψ : ℂ → ℂ} {s₀ : ℂ}
    (hL : ∀ j : Fin m, MeromorphicAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) s₀)
    (hW_an : AnalyticAt ℂ W_S s₀) (hW_ne : W_S s₀ ≠ 0) (hE : MeromorphicAt E_ψ s₀)
    (hrel : E_ψ * shahidiDenominator m L =ᶠ[𝓝[≠] s₀] W_S) :
    0 < meromorphicOrderAt E_ψ s₀ ↔ meromorphicOrderAt (shahidiDenominator m L) s₀ < 0 :=
  withTop_int_pos_iff_neg_of_add_eq_zero
    (meromorphicOrderAt_add_shahidiDenominator_eq_zero hL hW_an hW_ne hE hrel)
/-- **Shahidi Pole/Vanishing Equivalence II (Proposition 4.1(b))**:
vanishing of `shahidiDenominator m L` at $s_0$ (`0 < ord shahidiDenominator`) is equivalent to a
pole of the cuspidal Fourier-Whittaker coefficient $E_\psi$ at $s_0$ (`ord E_ψ < 0`). -/
theorem pos_shahidiDenominator_iff_meromorphicOrderAt_neg {m : ℕ} {L : Fin m → ℂ → ℂ}
    {W_S E_ψ : ℂ → ℂ} {s₀ : ℂ}
    (hL : ∀ j : Fin m, MeromorphicAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) s₀)
    (hW_an : AnalyticAt ℂ W_S s₀) (hW_ne : W_S s₀ ≠ 0) (hE : MeromorphicAt E_ψ s₀)
    (hrel : E_ψ * shahidiDenominator m L =ᶠ[𝓝[≠] s₀] W_S) :
    0 < meromorphicOrderAt (shahidiDenominator m L) s₀ ↔ meromorphicOrderAt E_ψ s₀ < 0 := by
  have hsum : meromorphicOrderAt (shahidiDenominator m L) s₀ + meromorphicOrderAt E_ψ s₀ = 0 := by
    rw [add_comm]
    exact meromorphicOrderAt_add_shahidiDenominator_eq_zero hL hW_an hW_ne hE hrel
  exact withTop_int_pos_iff_neg_of_add_eq_zero hsum
/-- Concrete producer of pole propagation from $E_\psi$ to the global intertwining operator
$M(w_0, s)$: whenever $E_\psi$ factors locally as $A \cdot M_{w_0}$ with $A$ holomorphic at $s_0$,
any pole of $E_\psi$ at $s_0$ forces a pole of $M_{w_0}$ at $s_0$. -/
theorem meromorphicOrderAt_neg_imp_intertwining_neg_of_analytic_mul
    {E_ψ A M_w0 : ℂ → ℂ} {s₀ : ℂ}
    (hA : AnalyticAt ℂ A s₀) (hM : MeromorphicAt M_w0 s₀)
    (hfac : E_ψ =ᶠ[𝓝[≠] s₀] A * M_w0)
    (hE_neg : meromorphicOrderAt E_ψ s₀ < 0) :
    meromorphicOrderAt M_w0 s₀ < 0 := by
  rw [meromorphicOrderAt_congr hfac, meromorphicOrderAt_mul hA.meromorphicAt hM] at hE_neg
  have hle : meromorphicOrderAt M_w0 s₀ ≤
      meromorphicOrderAt A s₀ + meromorphicOrderAt M_w0 s₀ :=
    le_add_of_nonneg_left hA.meromorphicOrderAt_nonneg
  exact lt_of_le_of_lt hle hE_neg
/-- Equivalence between vanishing of $E_\psi$ at $s_0$ and a pole of a normalized operator $N_{w_0}$
satisfying `N_w0 =ᶠ[𝓝[≠] s₀] shahidiDenominator m L * B_w0` with $B_{w_0}$ analytic and
non-vanishing at $s_0$. -/
theorem pos_meromorphicOrderAt_iff_normalizedIntertwining_neg {m : ℕ} {L : Fin m → ℂ → ℂ}
    {W_S E_ψ N_w0 B_w0 : ℂ → ℂ} {s₀ : ℂ}
    (hL : ∀ j : Fin m, MeromorphicAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) s₀)
    (hW_an : AnalyticAt ℂ W_S s₀) (hW_ne : W_S s₀ ≠ 0) (hE : MeromorphicAt E_ψ s₀)
    (hrel : E_ψ * shahidiDenominator m L =ᶠ[𝓝[≠] s₀] W_S)
    (hB_an : AnalyticAt ℂ B_w0 s₀) (hB_ne : B_w0 s₀ ≠ 0)
    (hN : N_w0 =ᶠ[𝓝[≠] s₀] shahidiDenominator m L * B_w0) :
    0 < meromorphicOrderAt E_ψ s₀ ↔ meromorphicOrderAt N_w0 s₀ < 0 := by
  have hB_ord : meromorphicOrderAt B_w0 s₀ = 0 :=
    (analyticAt_meromorphicOrderAt_eq_zero_iff hB_an).mpr hB_ne
  have hN_ord : meromorphicOrderAt N_w0 s₀ = meromorphicOrderAt (shahidiDenominator m L) s₀ := by
    rw [meromorphicOrderAt_congr hN,
      meromorphicOrderAt_mul (meromorphicAt_shahidiDenominator hL) hB_an.meromorphicAt,
      hB_ord, add_zero]
  rw [hN_ord]
  exact pos_meromorphicOrderAt_iff_shahidiDenominator_neg hL hW_an hW_ne hE hrel
/-- On the unitary axis $s_0 = i t$ ($t \in \mathbb{R}$), if every pole of $E_\psi$ forces a pole
of $M(w_0, s)$ and $M(w_0, s)$ has no pole at $i t$ (`0 ≤ meromorphicOrderAt M_w0 (I * t)`), then
$E_\psi$ is pole-free (`0 ≤ meromorphicOrderAt E_ψ (I * t)`) and `shahidiDenominator m L` has
non-positive meromorphic order (`meromorphicOrderAt (shahidiDenominator m L) (I * t) ≤ 0`). -/
theorem nonneg_order_and_shahidiDenominator_nonpos_of_intertwining_nonneg
    {m : ℕ} {L : Fin m → ℂ → ℂ} {W_S E_ψ M_w0 : ℂ → ℂ} {t : ℝ}
    (hL : ∀ j : Fin m,
      MeromorphicAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) (Complex.I * t))
    (hW_an : AnalyticAt ℂ W_S (Complex.I * t)) (hW_ne : W_S (Complex.I * t) ≠ 0)
    (hE : MeromorphicAt E_ψ (Complex.I * t))
    (hrel : E_ψ * shahidiDenominator m L =ᶠ[𝓝[≠] (Complex.I * t)] W_S)
    (hpole : meromorphicOrderAt E_ψ (Complex.I * t) < 0 →
      meromorphicOrderAt M_w0 (Complex.I * t) < 0)
    (hM_nonneg : 0 ≤ meromorphicOrderAt M_w0 (Complex.I * t)) :
    0 ≤ meromorphicOrderAt E_ψ (Complex.I * t) ∧
      meromorphicOrderAt (shahidiDenominator m L) (Complex.I * t) ≤ 0 := by
  have hE_nonneg : 0 ≤ meromorphicOrderAt E_ψ (Complex.I * t) := by
    rw [← not_lt]
    intro hlt
    exact (not_lt.mpr hM_nonneg) (hpole hlt)
  have hsum : meromorphicOrderAt E_ψ (Complex.I * t) +
      meromorphicOrderAt (shahidiDenominator m L) (Complex.I * t) = 0 :=
    meromorphicOrderAt_add_shahidiDenominator_eq_zero hL hW_an hW_ne hE hrel
  exact ⟨hE_nonneg, withTop_int_nonpos_of_nonneg_of_add_eq_zero hsum hE_nonneg⟩
/-- Core edge non-vanishing deduction at $s_0 = i t$ directly from
`0 ≤ meromorphicOrderAt E_ψ (Complex.I * t)` and holomorphy of every $L_j$ at
$1 + (j + 1) i t$. -/
theorem edge_nonvanishing_of_meromorphicOrderAt_nonneg
    {m : ℕ} {L : Fin m → ℂ → ℂ} {W_S E_ψ : ℂ → ℂ} {t : ℝ}
    (hE_nonneg : 0 ≤ meromorphicOrderAt E_ψ (Complex.I * t))
    (hL_an : ∀ j : Fin m, AnalyticAt ℂ (L j) (1 + ((j.1 + 1 : ℕ) : ℂ) * (Complex.I * t)))
    (hW_an : AnalyticAt ℂ W_S (Complex.I * t)) (hW_ne : W_S (Complex.I * t) ≠ 0)
    (hE : MeromorphicAt E_ψ (Complex.I * t))
    (hrel : E_ψ * shahidiDenominator m L =ᶠ[𝓝[≠] (Complex.I * t)] W_S) :
    (∀ j : Fin m,
      meromorphicOrderAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) (Complex.I * t) = 0) ∧
      (∀ j : Fin m, L j (1 + ((j.1 + 1 : ℕ) : ℂ) * (Complex.I * t)) ≠ 0) ∧
      meromorphicOrderAt E_ψ (Complex.I * t) = 0 ∧
      (AnalyticAt ℂ E_ψ (Complex.I * t) → E_ψ (Complex.I * t) ≠ 0) := by
  have hshift_an : ∀ j : Fin m,
      AnalyticAt ℂ (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) (Complex.I * t) :=
    fun j ↦ analyticAt_shiftedFactor (hL_an j)
  have hshift_mer : ∀ j : Fin m,
      MeromorphicAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) (Complex.I * t) :=
    fun j ↦ (hshift_an j).meromorphicAt
  have hsum_zero : meromorphicOrderAt E_ψ (Complex.I * t) +
      meromorphicOrderAt (shahidiDenominator m L) (Complex.I * t) = 0 :=
    meromorphicOrderAt_add_shahidiDenominator_eq_zero hshift_mer hW_an hW_ne hE hrel
  have hden_nonpos : meromorphicOrderAt (shahidiDenominator m L) (Complex.I * t) ≤ 0 :=
    withTop_int_nonpos_of_nonneg_of_add_eq_zero hsum_zero hE_nonneg
  rw [meromorphicOrderAt_shahidiDenominator hshift_mer] at hden_nonpos
  have hall_zero_mem : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      meromorphicOrderAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) (Complex.I * t) = 0 :=
    finset_sum_withTop_int_eq_zero_of_nonneg_of_nonpos
      (fun j _ ↦ (hshift_an j).meromorphicOrderAt_nonneg) hden_nonpos
  have hall_zero : ∀ j : Fin m,
      meromorphicOrderAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) (Complex.I * t) = 0 :=
    fun j ↦ hall_zero_mem j (Finset.mem_univ j)
  have hall_ne : ∀ j : Fin m, L j (1 + ((j.1 + 1 : ℕ) : ℂ) * (Complex.I * t)) ≠ 0 := by
    intro j
    have h_ord_Lj : meromorphicOrderAt (L j) (1 + ((j.1 + 1 : ℕ) : ℂ) * (Complex.I * t)) = 0 := by
      rw [← meromorphicOrderAt_shiftedFactor_eq j (Complex.I * t)]
      exact hall_zero j
    exact (analyticAt_meromorphicOrderAt_eq_zero_iff (hL_an j)).mp h_ord_Lj
  have hden_zero : meromorphicOrderAt (shahidiDenominator m L) (Complex.I * t) = 0 := by
    rw [meromorphicOrderAt_shahidiDenominator hshift_mer]
    exact Finset.sum_eq_zero hall_zero_mem
  have hE_zero : meromorphicOrderAt E_ψ (Complex.I * t) = 0 :=
    withTop_int_eq_zero_of_add_eq_zero_of_right_eq_zero hsum_zero hden_zero
  refine ⟨hall_zero, hall_ne, hE_zero, fun hE_an ↦ ?_⟩
  exact (analyticAt_meromorphicOrderAt_eq_zero_iff hE_an).mp hE_zero
/-- **Shahidi's Edge Non-Vanishing Theorem (Shahidi 1981, Theorem 5.1)**:
Suppose at $s_0 = i t$ ($t \in \mathbb{R}$) that the global intertwining operator $M(w_0, s)$ has
no pole (`0 ≤ meromorphicOrderAt M_w0 (I * t)` and every pole of $E_\psi$ at $i t$ would force a
pole of $M(w_0, s)$), every partial $L$-function $L_j$ is holomorphic at $1 + (j + 1) i t$, and
$E_\psi \cdot \mathrm{shahidiDenominator} = W_S$ locally around $i t$ with $W_S$ analytic and
$W_S(i t) \ne 0$. Then:
1. every shifted factor $s \mapsto L_j(1 + (j + 1) s)$ has meromorphic order $0$ at $i t$,
2. $L_j(1 + (j + 1) i t) \ne 0$ for every $j \in \mathrm{Fin}\ m$,
3. $E_\psi$ has meromorphic order $0$ at $i t$, and
4. if $E_\psi$ is analytic at $i t$, then $E_\psi(i t) \ne 0$. -/
theorem shahidi_edge_nonvanishing_of_holomorphic
    {m : ℕ} {L : Fin m → ℂ → ℂ} {W_S E_ψ M_w0 : ℂ → ℂ} {t : ℝ}
    (hpole : meromorphicOrderAt E_ψ (Complex.I * t) < 0 →
      meromorphicOrderAt M_w0 (Complex.I * t) < 0)
    (hM_nonneg : 0 ≤ meromorphicOrderAt M_w0 (Complex.I * t))
    (hL_an : ∀ j : Fin m, AnalyticAt ℂ (L j) (1 + ((j.1 + 1 : ℕ) : ℂ) * (Complex.I * t)))
    (hW_an : AnalyticAt ℂ W_S (Complex.I * t)) (hW_ne : W_S (Complex.I * t) ≠ 0)
    (hE : MeromorphicAt E_ψ (Complex.I * t))
    (hrel : E_ψ * shahidiDenominator m L =ᶠ[𝓝[≠] (Complex.I * t)] W_S) :
    (∀ j : Fin m,
      meromorphicOrderAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) (Complex.I * t) = 0) ∧
      (∀ j : Fin m, L j (1 + ((j.1 + 1 : ℕ) : ℂ) * (Complex.I * t)) ≠ 0) ∧
      meromorphicOrderAt E_ψ (Complex.I * t) = 0 ∧
      (AnalyticAt ℂ E_ψ (Complex.I * t) → E_ψ (Complex.I * t) ≠ 0) := by
  have hshift_mer : ∀ j : Fin m,
      MeromorphicAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) (Complex.I * t) :=
    fun j ↦ (analyticAt_shiftedFactor (hL_an j)).meromorphicAt
  have hE_nonneg : 0 ≤ meromorphicOrderAt E_ψ (Complex.I * t) :=
    (nonneg_order_and_shahidiDenominator_nonpos_of_intertwining_nonneg
      hshift_mer hW_an hW_ne hE hrel hpole hM_nonneg).1
  exact edge_nonvanishing_of_meromorphicOrderAt_nonneg hE_nonneg hL_an hW_an hW_ne hE hrel
/-- Quotient-form statement of `shahidi_edge_nonvanishing_of_holomorphic` starting from
`E_ψ =ᶠ[𝓝[≠] (Complex.I * t)] fun s ↦ W_S s / shahidiDenominator m L s` and finite order (`≠ ⊤`)
of each shifted $L$-factor. -/
theorem shahidi_edge_nonvanishing_of_holomorphic_div
    {m : ℕ} {L : Fin m → ℂ → ℂ} {W_S E_ψ M_w0 : ℂ → ℂ} {t : ℝ}
    (hpole : meromorphicOrderAt E_ψ (Complex.I * t) < 0 →
      meromorphicOrderAt M_w0 (Complex.I * t) < 0)
    (hM_nonneg : 0 ≤ meromorphicOrderAt M_w0 (Complex.I * t))
    (hL_an : ∀ j : Fin m, AnalyticAt ℂ (L j) (1 + ((j.1 + 1 : ℕ) : ℂ) * (Complex.I * t)))
    (hnt : ∀ j : Fin m,
      meromorphicOrderAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) (Complex.I * t) ≠ ⊤)
    (hW_an : AnalyticAt ℂ W_S (Complex.I * t)) (hW_ne : W_S (Complex.I * t) ≠ 0)
    (hdiv : E_ψ =ᶠ[𝓝[≠] (Complex.I * t)] fun s ↦ W_S s / shahidiDenominator m L s) :
    (∀ j : Fin m,
      meromorphicOrderAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) (Complex.I * t) = 0) ∧
      (∀ j : Fin m, L j (1 + ((j.1 + 1 : ℕ) : ℂ) * (Complex.I * t)) ≠ 0) ∧
      meromorphicOrderAt E_ψ (Complex.I * t) = 0 ∧
      (AnalyticAt ℂ E_ψ (Complex.I * t) → E_ψ (Complex.I * t) ≠ 0) := by
  have hshift_mer : ∀ j : Fin m,
      MeromorphicAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) (Complex.I * t) :=
    fun j ↦ (analyticAt_shiftedFactor (hL_an j)).meromorphicAt
  have hE : MeromorphicAt E_ψ (Complex.I * t) :=
    (hW_an.meromorphicAt.div (meromorphicAt_shahidiDenominator hshift_mer)).congr hdiv.symm
  have hrel : E_ψ * shahidiDenominator m L =ᶠ[𝓝[≠] (Complex.I * t)] W_S :=
    (eventuallyEq_div_shahidiDenominator_iff hshift_mer hnt).mp hdiv
  exact shahidi_edge_nonvanishing_of_holomorphic hpole hM_nonneg hL_an hW_an hW_ne hE hrel
/-- Specialization of `shahidi_edge_nonvanishing_of_holomorphic` to the fundamental first adjoint
representation ($j = 0$, when $0 < m$): $L_0(1 + i t) \ne 0$. -/
theorem shahidi_firstFactor_edge_nonvanishing
    {m : ℕ} (hm : 0 < m) {L : Fin m → ℂ → ℂ} {W_S E_ψ M_w0 : ℂ → ℂ} {t : ℝ}
    (hpole : meromorphicOrderAt E_ψ (Complex.I * t) < 0 →
      meromorphicOrderAt M_w0 (Complex.I * t) < 0)
    (hM_nonneg : 0 ≤ meromorphicOrderAt M_w0 (Complex.I * t))
    (hL_an : ∀ j : Fin m, AnalyticAt ℂ (L j) (1 + ((j.1 + 1 : ℕ) : ℂ) * (Complex.I * t)))
    (hW_an : AnalyticAt ℂ W_S (Complex.I * t)) (hW_ne : W_S (Complex.I * t) ≠ 0)
    (hE : MeromorphicAt E_ψ (Complex.I * t))
    (hrel : E_ψ * shahidiDenominator m L =ᶠ[𝓝[≠] (Complex.I * t)] W_S) :
    L ⟨0, hm⟩ (1 + Complex.I * t) ≠ 0 := by
  have h0 := (shahidi_edge_nonvanishing_of_holomorphic
    hpole hM_nonneg hL_an hW_an hW_ne hE hrel).2.1 ⟨0, hm⟩
  simpa using h0
/-- Non-vanishing of the cuspidal Fourier-Whittaker coefficient $E_\psi(i t) \ne 0$ when $E_\psi$
is analytic at $i t$ under the hypotheses of `shahidi_edge_nonvanishing_of_holomorphic`. -/
theorem shahidi_fourierWhittaker_edge_nonvanishing
    {m : ℕ} {L : Fin m → ℂ → ℂ} {W_S E_ψ M_w0 : ℂ → ℂ} {t : ℝ}
    (hpole : meromorphicOrderAt E_ψ (Complex.I * t) < 0 →
      meromorphicOrderAt M_w0 (Complex.I * t) < 0)
    (hM_nonneg : 0 ≤ meromorphicOrderAt M_w0 (Complex.I * t))
    (hL_an : ∀ j : Fin m, AnalyticAt ℂ (L j) (1 + ((j.1 + 1 : ℕ) : ℂ) * (Complex.I * t)))
    (hW_an : AnalyticAt ℂ W_S (Complex.I * t)) (hW_ne : W_S (Complex.I * t) ≠ 0)
    (hE_an : AnalyticAt ℂ E_ψ (Complex.I * t))
    (hrel : E_ψ * shahidiDenominator m L =ᶠ[𝓝[≠] (Complex.I * t)] W_S) :
    E_ψ (Complex.I * t) ≠ 0 :=
  (shahidi_edge_nonvanishing_of_holomorphic
    hpole hM_nonneg hL_an hW_an hW_ne hE_an.meromorphicAt hrel).2.2.2 hE_an
/-- **Shahidi Inductive Step Theorem ($m \ge 1$, in particular $m \ge 2$)**:
Suppose $L_0$ is holomorphic at $1 + i t$, while for every higher adjoint index $j \ne 0$
($j \ge 1$) we only assume that $s \mapsto L_j(1 + (j + 1) s)$ is meromorphic with non-negative
order (`0 ≤ meromorphicOrderAt`) at $i t$. If $E_\psi$ is meromorphic with
`0 ≤ meromorphicOrderAt E_ψ (I * t)` and `E_ψ * shahidiDenominator m L =ᶠ[𝓝[≠] (I * t)] W_S`
for analytic $W_S$ with $W_S(i t) \ne 0$, then $L_0(1 + i t) \ne 0$, every factor has order $0$
at $i t$, and $\mathrm{ord}_{i t}(E_\psi) = 0$. -/
theorem shahidi_inductive_edge_nonvanishing
    {m : ℕ} (hm : 0 < m) {L : Fin m → ℂ → ℂ} {W_S E_ψ : ℂ → ℂ} {t : ℝ}
    (hE_nonneg : 0 ≤ meromorphicOrderAt E_ψ (Complex.I * t))
    (hL0_an : AnalyticAt ℂ (L ⟨0, hm⟩) (1 + Complex.I * t))
    (hL_mer : ∀ j : Fin m, j ≠ ⟨0, hm⟩ →
      MeromorphicAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) (Complex.I * t))
    (hL_nonneg : ∀ j : Fin m, j ≠ ⟨0, hm⟩ →
      0 ≤ meromorphicOrderAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) (Complex.I * t))
    (hW_an : AnalyticAt ℂ W_S (Complex.I * t)) (hW_ne : W_S (Complex.I * t) ≠ 0)
    (hE : MeromorphicAt E_ψ (Complex.I * t))
    (hrel : E_ψ * shahidiDenominator m L =ᶠ[𝓝[≠] (Complex.I * t)] W_S) :
    L ⟨0, hm⟩ (1 + Complex.I * t) ≠ 0 ∧
      (∀ j : Fin m,
        meromorphicOrderAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) (Complex.I * t) = 0) ∧
      meromorphicOrderAt E_ψ (Complex.I * t) = 0 := by
  have h0_shift_an : AnalyticAt ℂ
      (fun s ↦ L ⟨0, hm⟩ (1 + ((0 + 1 : ℕ) : ℂ) * s)) (Complex.I * t) := by
    refine analyticAt_shiftedFactor (j := ⟨0, hm⟩) ?_
    simpa using hL0_an
  have hall_mer : ∀ j : Fin m,
      MeromorphicAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) (Complex.I * t) := by
    intro j
    by_cases hj : j = ⟨0, hm⟩
    · subst hj
      exact h0_shift_an.meromorphicAt
    · exact hL_mer j hj
  have hall_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ meromorphicOrderAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) (Complex.I * t) := by
    intro j _
    by_cases hj : j = ⟨0, hm⟩
    · subst hj
      exact h0_shift_an.meromorphicOrderAt_nonneg
    · exact hL_nonneg j hj
  have hsum_zero : meromorphicOrderAt E_ψ (Complex.I * t) +
      meromorphicOrderAt (shahidiDenominator m L) (Complex.I * t) = 0 :=
    meromorphicOrderAt_add_shahidiDenominator_eq_zero hall_mer hW_an hW_ne hE hrel
  have hden_nonpos : meromorphicOrderAt (shahidiDenominator m L) (Complex.I * t) ≤ 0 :=
    withTop_int_nonpos_of_nonneg_of_add_eq_zero hsum_zero hE_nonneg
  rw [meromorphicOrderAt_shahidiDenominator hall_mer] at hden_nonpos
  have hall_zero_mem := finset_sum_withTop_int_eq_zero_of_nonneg_of_nonpos hall_nonneg hden_nonpos
  have hall_zero : ∀ j : Fin m,
      meromorphicOrderAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) (Complex.I * t) = 0 :=
    fun j ↦ hall_zero_mem j (Finset.mem_univ j)
  have hL0_ord : meromorphicOrderAt (L ⟨0, hm⟩) (1 + Complex.I * t) = 0 := by
    have h0 := hall_zero ⟨0, hm⟩
    rw [meromorphicOrderAt_shiftedFactor_eq ⟨0, hm⟩ (Complex.I * t)] at h0
    simpa using h0
  have hL0_ne : L ⟨0, hm⟩ (1 + Complex.I * t) ≠ 0 :=
    (analyticAt_meromorphicOrderAt_eq_zero_iff hL0_an).mp hL0_ord
  have hden_zero : meromorphicOrderAt (shahidiDenominator m L) (Complex.I * t) = 0 := by
    rw [meromorphicOrderAt_shahidiDenominator hall_mer]
    exact Finset.sum_eq_zero hall_zero_mem
  have hE_zero : meromorphicOrderAt E_ψ (Complex.I * t) = 0 :=
    withTop_int_eq_zero_of_add_eq_zero_of_right_eq_zero hsum_zero hden_zero
  exact ⟨hL0_ne, hall_zero, hE_zero⟩
/-- Intertwining-operator version of `shahidi_inductive_edge_nonvanishing` for $m \ge 2$ when
$M(w_0, s)$ is pole-free at $i t$. -/
theorem shahidi_inductive_edge_nonvanishing_of_intertwining
    {m : ℕ} (hm2 : 2 ≤ m) {L : Fin m → ℂ → ℂ} {W_S E_ψ M_w0 : ℂ → ℂ} {t : ℝ}
    (hpole : meromorphicOrderAt E_ψ (Complex.I * t) < 0 →
      meromorphicOrderAt M_w0 (Complex.I * t) < 0)
    (hM_nonneg : 0 ≤ meromorphicOrderAt M_w0 (Complex.I * t))
    (hL0_an : AnalyticAt ℂ (L ⟨0, Nat.zero_lt_of_lt hm2⟩) (1 + Complex.I * t))
    (hL_mer : ∀ j : Fin m, j ≠ ⟨0, Nat.zero_lt_of_lt hm2⟩ →
      MeromorphicAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) (Complex.I * t))
    (hL_nonneg : ∀ j : Fin m, j ≠ ⟨0, Nat.zero_lt_of_lt hm2⟩ →
      0 ≤ meromorphicOrderAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) (Complex.I * t))
    (hW_an : AnalyticAt ℂ W_S (Complex.I * t)) (hW_ne : W_S (Complex.I * t) ≠ 0)
    (hE : MeromorphicAt E_ψ (Complex.I * t))
    (hrel : E_ψ * shahidiDenominator m L =ᶠ[𝓝[≠] (Complex.I * t)] W_S) :
    L ⟨0, Nat.zero_lt_of_lt hm2⟩ (1 + Complex.I * t) ≠ 0 := by
  have hE_nonneg : 0 ≤ meromorphicOrderAt E_ψ (Complex.I * t) := by
    rw [← not_lt]
    intro hlt
    exact (not_lt.mpr hM_nonneg) (hpole hlt)
  exact (shahidi_inductive_edge_nonvanishing (Nat.zero_lt_of_lt hm2) hE_nonneg hL0_an hL_mer
    hL_nonneg hW_an hW_ne hE hrel).1

end PoleVanishingAndEdgeNonvanishing

/-! ### 4. Concrete Witnesses (`m = 1`, `m = 2`) and Compiled $t = 0$ Sharpness Theorem -/

section ConcreteWitnessesAndSharpness

/-- Canonical rational model $L$-factor $L(w) = w / (w - 1)$ possessing a simple pole at $w = 1$
and holomorphy along $1 + i \mathbb{R} \setminus \{1\}$. -/
noncomputable def modelRankOneLFactor (w : ℂ) : ℂ :=
  w / (w - 1)
/-- Associated cuspidal Fourier-Whittaker coefficient $E_\psi(s) = s / (1 + s)$ matching
`archimedeanBigCellWhittaker 1 / modelRankOneLFactor (1 + ·)` away from $s = 0$. -/
noncomputable def modelRankOneWhittaker (s : ℂ) : ℂ :=
  s / (1 + s)

private lemma one_add_I_mul_ofReal_ne_zero (t : ℝ) :
    (1 : ℂ) + Complex.I * (t : ℂ) ≠ 0 := by
  intro h
  have hre : ((1 : ℂ) + Complex.I * (t : ℂ)).re = 0 := by
    rw [h]
    simp
  simp at hre

private lemma k_mul_I_mul_ofReal_ne_zero {k : ℕ} (hk : k ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    (k : ℂ) * (Complex.I * (t : ℂ)) ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr hk)
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht))

private lemma analyticAt_modelRankOneLFactor_of_sub_one_ne_zero {w₀ : ℂ} (hw₀ : w₀ - 1 ≠ 0) :
    AnalyticAt ℂ modelRankOneLFactor w₀ := by
  unfold modelRankOneLFactor
  exact analyticAt_id.div (analyticAt_id.sub analyticAt_const) hw₀

private lemma analyticAt_modelRankOneWhittaker_of_one_add_ne_zero {s₀ : ℂ} (hs₀ : 1 + s₀ ≠ 0) :
    AnalyticAt ℂ modelRankOneWhittaker s₀ := by
  unfold modelRankOneWhittaker
  exact analyticAt_id.div (analyticAt_const.add analyticAt_id) hs₀
/-- Concrete $m = 1$ witness at $s_0 = 0$ inhabiting Proposition 4.1(a): `modelRankOneWhittaker`
has a simple zero at $s_0 = 0$ (`0 < meromorphicOrderAt`) while `shahidiDenominator 1` has a simple
pole at $s_0 = 0$ (`meromorphicOrderAt < 0`). -/
theorem exists_oneStep_vanishing_at_zero_witness :
    let L : Fin 1 → ℂ → ℂ := fun _ ↦ modelRankOneLFactor
    let W_S : ℂ → ℂ := archimedeanBigCellWhittaker 1
    let E_ψ : ℂ → ℂ := modelRankOneWhittaker
    (E_ψ * shahidiDenominator 1 L =ᶠ[𝓝[≠] (0 : ℂ)] W_S) ∧
      0 < meromorphicOrderAt E_ψ 0 ∧
      meromorphicOrderAt (shahidiDenominator 1 L) 0 < 0 := by
  dsimp only
  have h10 : (1 : ℂ) + 0 ≠ 0 := by norm_num
  have hopen : IsOpen {s : ℂ | 1 + s ≠ 0} :=
    isOpen_compl_singleton.preimage (continuous_const.add continuous_id)
  have hev1 : ∀ᶠ s : ℂ in 𝓝[≠] (0 : ℂ), 1 + s ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds (hopen.mem_nhds h10)
  have hrel : modelRankOneWhittaker * shahidiDenominator 1 (fun _ ↦ modelRankOneLFactor)
      =ᶠ[𝓝[≠] (0 : ℂ)] archimedeanBigCellWhittaker 1 := by
    filter_upwards [self_mem_nhdsWithin, hev1] with s hs0 hs1
    change modelRankOneWhittaker s * shahidiDenominator 1 (fun _ ↦ modelRankOneLFactor) s =
      archimedeanBigCellWhittaker 1 s
    rw [shahidiDenominator_one, archimedeanBigCellWhittaker_eq_one]
    unfold modelRankOneWhittaker modelRankOneLFactor
    have hsub : (1 : ℂ) + s - 1 = s := by ring
    rw [hsub, div_mul_div_cancel₀ hs1, div_self hs0]
  have hE_an : AnalyticAt ℂ modelRankOneWhittaker 0 :=
    analyticAt_modelRankOneWhittaker_of_one_add_ne_zero h10
  have hE_pos : 0 < meromorphicOrderAt modelRankOneWhittaker 0 := by
    rw [← tendsto_zero_iff_meromorphicOrderAt_pos hE_an.meromorphicAt]
    have htend : Tendsto modelRankOneWhittaker (𝓝[≠] (0 : ℂ)) (𝓝 (modelRankOneWhittaker 0)) :=
      hE_an.continuousAt.continuousWithinAt.tendsto
    simpa [modelRankOneWhittaker] using htend
  have hshift_mer : ∀ j : Fin 1,
      MeromorphicAt (fun s ↦ modelRankOneLFactor (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) 0 := by
    intro j
    fin_cases j
    have h_eq : (fun s : ℂ ↦ modelRankOneLFactor (1 + ((0 + 1 : ℕ) : ℂ) * s)) =
        fun s : ℂ ↦ (1 + s) / s := by
      ext s
      unfold modelRankOneLFactor
      congr 1
      · ring
      · ring
    rw [h_eq]
    exact (analyticAt_const.add analyticAt_id).meromorphicAt.div analyticAt_id.meromorphicAt
  have hden_neg :
      meromorphicOrderAt (shahidiDenominator 1 (fun _ ↦ modelRankOneLFactor)) 0 < 0 :=
    (pos_meromorphicOrderAt_iff_shahidiDenominator_neg hshift_mer
      (analyticAt_archimedeanBigCellWhittaker 1 0) (archimedeanBigCellWhittaker_ne_zero 1 0)
      hE_an.meromorphicAt hrel).mp hE_pos
  exact ⟨hrel, hE_pos, hden_neg⟩
/-- Unconditional $m = 1$ analytic witness inhabiting every hypothesis and conclusion of
`shahidi_edge_nonvanishing_of_holomorphic` for every nonzero real $t \ne 0$, using the concrete
archimedean big-cell Whittaker integral `archimedeanBigCellWhittaker 1`. -/
theorem exists_oneStep_edge_nonvanishing_witness {t : ℝ} (ht : t ≠ 0) :
    ∃ (L : Fin 1 → ℂ → ℂ) (W_S E_ψ M_w0 : ℂ → ℂ),
      (meromorphicOrderAt E_ψ (Complex.I * t) < 0 →
        meromorphicOrderAt M_w0 (Complex.I * t) < 0) ∧
      0 ≤ meromorphicOrderAt M_w0 (Complex.I * t) ∧
      (∀ j : Fin 1, AnalyticAt ℂ (L j) (1 + ((j.1 + 1 : ℕ) : ℂ) * (Complex.I * t))) ∧
      (E_ψ * shahidiDenominator 1 L =ᶠ[𝓝[≠] (Complex.I * t)] W_S) ∧
      W_S (Complex.I * t) = 1 ∧
      L 0 (1 + Complex.I * t) ≠ 0 ∧
      E_ψ (Complex.I * t) ≠ 0 := by
  let L : Fin 1 → ℂ → ℂ := fun _ ↦ modelRankOneLFactor
  let W_S : ℂ → ℂ := archimedeanBigCellWhittaker 1
  let E_ψ : ℂ → ℂ := modelRankOneWhittaker
  have h1t : (1 : ℂ) + Complex.I * (t : ℂ) ≠ 0 := one_add_I_mul_ofReal_ne_zero t
  have hIt : Complex.I * (t : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht)
  have hE_an : AnalyticAt ℂ E_ψ (Complex.I * t) :=
    analyticAt_modelRankOneWhittaker_of_one_add_ne_zero h1t
  have hL_an : ∀ j : Fin 1, AnalyticAt ℂ (L j) (1 + ((j.1 + 1 : ℕ) : ℂ) * (Complex.I * t)) := by
    intro j
    fin_cases j
    refine analyticAt_modelRankOneLFactor_of_sub_one_ne_zero ?_
    simpa using hIt
  have hopen : IsOpen {s : ℂ | s ≠ 0 ∧ 1 + s ≠ 0} :=
    isOpen_compl_singleton.inter
      (isOpen_compl_singleton.preimage (continuous_const.add continuous_id))
  have hev : ∀ᶠ s : ℂ in 𝓝[≠] (Complex.I * t), s ≠ 0 ∧ 1 + s ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds (hopen.mem_nhds ⟨hIt, h1t⟩)
  have hrel : E_ψ * shahidiDenominator 1 L =ᶠ[𝓝[≠] (Complex.I * t)] W_S := by
    filter_upwards [hev] with s ⟨hs0, hs1⟩
    simp only [Pi.mul_apply, E_ψ, L, W_S]
    rw [shahidiDenominator_one, archimedeanBigCellWhittaker_eq_one]
    dsimp only [modelRankOneWhittaker, modelRankOneLFactor]
    have hsub : (1 : ℂ) + s - 1 = s := by ring
    rw [hsub, div_mul_div_cancel₀ hs1, div_self hs0]
  have hmain := shahidi_edge_nonvanishing_of_holomorphic (M_w0 := E_ψ)
    id hE_an.meromorphicOrderAt_nonneg hL_an
    (analyticAt_archimedeanBigCellWhittaker 1 (Complex.I * t))
    (archimedeanBigCellWhittaker_ne_zero 1 (Complex.I * t))
    hE_an.meromorphicAt hrel
  have hL0_ne : L 0 (1 + Complex.I * t) ≠ 0 := by
    simpa using hmain.2.1 0
  exact ⟨L, W_S, E_ψ, E_ψ, id, hE_an.meromorphicOrderAt_nonneg, hL_an, hrel,
    archimedeanBigCellWhittaker_eq_one 1 (Complex.I * t), hL0_ne, hmain.2.2.2 hE_an⟩
/-- Unconditional $m = 2$ analytic witness inhabiting every hypothesis and conclusion of
`shahidi_edge_nonvanishing_of_holomorphic` and `shahidi_inductive_edge_nonvanishing` for every
nonzero real $t \ne 0$. -/
theorem exists_twoStep_edge_nonvanishing_witness {t : ℝ} (ht : t ≠ 0) :
    ∃ (L : Fin 2 → ℂ → ℂ) (W_S E_ψ M_w0 : ℂ → ℂ),
      0 ≤ meromorphicOrderAt M_w0 (Complex.I * t) ∧
      (∀ j : Fin 2, AnalyticAt ℂ (L j) (1 + ((j.1 + 1 : ℕ) : ℂ) * (Complex.I * t))) ∧
      (E_ψ * shahidiDenominator 2 L =ᶠ[𝓝[≠] (Complex.I * t)] W_S) ∧
      W_S (Complex.I * t) = 1 ∧
      L 0 (1 + Complex.I * t) ≠ 0 ∧
      L 1 (1 + 2 * (Complex.I * t)) ≠ 0 ∧
      E_ψ (Complex.I * t) ≠ 0 := by
  let L₁ : ℂ → ℂ := fun w ↦ (w + 1) / (w - 1)
  let L : Fin 2 → ℂ → ℂ := ![modelRankOneLFactor, L₁]
  let W_S : ℂ → ℂ := archimedeanBigCellWhittaker 1
  let E_ψ : ℂ → ℂ := fun s ↦ (s / (1 + s)) ^ 2
  have h1t : (1 : ℂ) + Complex.I * (t : ℂ) ≠ 0 := one_add_I_mul_ofReal_ne_zero t
  have hIt : Complex.I * (t : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht)
  have h2It : (2 : ℂ) * (Complex.I * (t : ℂ)) ≠ 0 :=
    k_mul_I_mul_ofReal_ne_zero (by norm_num : (2 : ℕ) ≠ 0) ht
  have hE_an : AnalyticAt ℂ E_ψ (Complex.I * t) :=
    (analyticAt_modelRankOneWhittaker_of_one_add_ne_zero h1t).pow 2
  have hL_an : ∀ j : Fin 2, AnalyticAt ℂ (L j) (1 + ((j.1 + 1 : ℕ) : ℂ) * (Complex.I * t)) := by
    intro j
    fin_cases j
    · refine analyticAt_modelRankOneLFactor_of_sub_one_ne_zero ?_
      simpa using hIt
    · change AnalyticAt ℂ L₁ (1 + ((1 + 1 : ℕ) : ℂ) * (Complex.I * t))
      refine (analyticAt_id.add analyticAt_const).div (analyticAt_id.sub analyticAt_const) ?_
      simpa using h2It
  have hopen : IsOpen {s : ℂ | s ≠ 0 ∧ 1 + s ≠ 0} :=
    isOpen_compl_singleton.inter
      (isOpen_compl_singleton.preimage (continuous_const.add continuous_id))
  have hev : ∀ᶠ s : ℂ in 𝓝[≠] (Complex.I * t), s ≠ 0 ∧ 1 + s ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds (hopen.mem_nhds ⟨hIt, h1t⟩)
  have hrel : E_ψ * shahidiDenominator 2 L =ᶠ[𝓝[≠] (Complex.I * t)] W_S := by
    filter_upwards [hev] with s ⟨hs0, hs1⟩
    simp only [Pi.mul_apply, E_ψ, L, W_S]
    rw [shahidiDenominator_two, archimedeanBigCellWhittaker_eq_one]
    dsimp only [L₁, modelRankOneLFactor, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2s : (2 : ℂ) * s ≠ 0 := mul_ne_zero two_ne_zero hs0
    have h2s1 : (2 : ℂ) * (1 + s) ≠ 0 := mul_ne_zero two_ne_zero hs1
    field_simp [hs0, hs1, h2s, h2s1]
    ring
  have hmain := shahidi_edge_nonvanishing_of_holomorphic (M_w0 := E_ψ)
    id hE_an.meromorphicOrderAt_nonneg hL_an
    (analyticAt_archimedeanBigCellWhittaker 1 (Complex.I * t))
    (archimedeanBigCellWhittaker_ne_zero 1 (Complex.I * t))
    hE_an.meromorphicAt hrel
  have hL0 : L 0 (1 + Complex.I * t) ≠ 0 := by
    simpa using hmain.2.1 0
  have hL1 : L 1 (1 + 2 * (Complex.I * t)) ≠ 0 := by
    simpa using hmain.2.1 1
  exact ⟨L, W_S, E_ψ, E_ψ, hE_an.meromorphicOrderAt_nonneg, hL_an, hrel,
    archimedeanBigCellWhittaker_eq_one 1 (Complex.I * t), hL0, hL1, hmain.2.2.2 hE_an⟩
/-- **Compiled Sharpness Theorem at $t = 0$ ($m = 2$)**:
Explicitly exhibits $L_0(w) = w - 1$ (`AnalyticAt ℂ L₀ 1` with $L_0(1) = 0$) and
$L_1(w) = (w - 1)^{-1}$ (simple pole at $w = 1$, modeling $\zeta(1 + 2s)$ at $s = 0$), together
with $W_S(s) = 1$ and $E_\psi(s) = 2$:
- for every $s \ne 0$, $E_\psi(s) \cdot (L_0(1 + s) \cdot L_1(1 + 2s)) = 1 = W_S(s)$,
- $E_\psi$ is analytic at $0$ with `0 ≤ meromorphicOrderAt E_ψ 0`,
- $L_0$ is analytic at $1$,
- yet $L_0(1 + i \cdot 0) = 0$.
Thus holomorphy (or pole-freeness) of the higher adjoint factors $L_j(1 + j i t)$ ($j \ge 2$) —
ensured by $t \ne 0$ when all poles of $L_j$ lie at $w = 1$ — cannot be omitted! -/
theorem exists_twoStep_zero_at_one_of_secondFactor_pole :
    let L₀ : ℂ → ℂ := fun w ↦ w - 1
    let L₁ : ℂ → ℂ := fun w ↦ (w - 1)⁻¹
    let L : Fin 2 → ℂ → ℂ := ![L₀, L₁]
    let W_S : ℂ → ℂ := fun _ ↦ (1 : ℂ)
    let E_ψ : ℂ → ℂ := fun _ ↦ (2 : ℂ)
    (∀ s : ℂ, s ≠ 0 → E_ψ s * (L₀ (1 + s) * L₁ (1 + 2 * s)) = W_S s) ∧
      (E_ψ * shahidiDenominator 2 L =ᶠ[𝓝[≠] (0 : ℂ)] W_S) ∧
      AnalyticAt ℂ E_ψ 0 ∧
      0 ≤ meromorphicOrderAt E_ψ 0 ∧
      AnalyticAt ℂ L₀ 1 ∧
      L₀ (1 + Complex.I * (0 : ℝ)) = 0 := by
  dsimp only
  have hpoint : ∀ s : ℂ, s ≠ 0 →
      (2 : ℂ) * ((1 + s - 1) * (1 + 2 * s - 1)⁻¹) = (1 : ℂ) := by
    intro s hs
    have h1 : (1 : ℂ) + s - 1 = s := by ring
    have h2 : (1 : ℂ) + 2 * s - 1 = 2 * s := by ring
    rw [h1, h2, mul_inv]
    have hrew : (2 : ℂ) * (s * (2⁻¹ * s⁻¹)) = (2 * 2⁻¹) * (s * s⁻¹) := by ring
    rw [hrew, mul_inv_cancel₀ two_ne_zero, mul_inv_cancel₀ hs, one_mul]
  have hrel :
      ((fun _ : ℂ ↦ (2 : ℂ)) *
        shahidiDenominator 2 ![fun w : ℂ ↦ w - 1, fun w : ℂ ↦ (w - 1)⁻¹])
        =ᶠ[𝓝[≠] (0 : ℂ)] fun _ : ℂ ↦ (1 : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    change (2 : ℂ) * shahidiDenominator 2 ![fun w : ℂ ↦ w - 1, fun w : ℂ ↦ (w - 1)⁻¹] s = 1
    rw [shahidiDenominator_two]
    exact hpoint s hs
  have hE_an : AnalyticAt ℂ (fun _ : ℂ ↦ (2 : ℂ)) 0 := analyticAt_const
  have hL0_an : AnalyticAt ℂ (fun w : ℂ ↦ w - 1) 1 := analyticAt_id.sub analyticAt_const
  refine ⟨hpoint, hrel, hE_an, hE_an.meromorphicOrderAt_nonneg, hL0_an, ?_⟩
  simp
/-- Universal negation sharpness corollary: without requiring non-negative meromorphic order on the
second adjoint factor $s \mapsto L_1(1 + 2s)$ at $s = 0$, the remaining hypotheses of
`shahidi_inductive_edge_nonvanishing` do not imply $L_0(1 + i \cdot 0) \ne 0$. -/
theorem not_forall_twoStep_nonvanishing_without_secondFactor_nonneg :
    ¬ ∀ (L : Fin 2 → ℂ → ℂ) (W_S E_ψ : ℂ → ℂ),
      0 ≤ meromorphicOrderAt E_ψ (Complex.I * (0 : ℝ)) →
      AnalyticAt ℂ (L 0) (1 + Complex.I * (0 : ℝ)) →
      MeromorphicAt (fun s ↦ L 1 (1 + 2 * s)) (Complex.I * (0 : ℝ)) →
      AnalyticAt ℂ W_S (Complex.I * (0 : ℝ)) →
      W_S (Complex.I * (0 : ℝ)) ≠ 0 →
      AnalyticAt ℂ E_ψ (Complex.I * (0 : ℝ)) →
      (E_ψ * shahidiDenominator 2 L =ᶠ[𝓝[≠] (Complex.I * (0 : ℝ))] W_S) →
      L 0 (1 + Complex.I * (0 : ℝ)) ≠ 0 := by
  intro hall
  obtain ⟨_, hrel, hE_an, hE_nonneg, hL0_an, hL0_zero⟩ :=
    exists_twoStep_zero_at_one_of_secondFactor_pole
  let L₀ : ℂ → ℂ := fun w ↦ w - 1
  let L₁ : ℂ → ℂ := fun w ↦ (w - 1)⁻¹
  let L : Fin 2 → ℂ → ℂ := ![L₀, L₁]
  have h0 : Complex.I * ((0 : ℝ) : ℂ) = 0 := by simp
  have hL1_mer : MeromorphicAt (fun s : ℂ ↦ L 1 (1 + 2 * s)) (Complex.I * (0 : ℝ)) := by
    rw [h0]
    change MeromorphicAt (fun s : ℂ ↦ (1 + 2 * s - 1)⁻¹) 0
    exact ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).sub
      analyticAt_const).meromorphicAt.inv
  have hne := hall L (fun _ ↦ (1 : ℂ)) (fun _ ↦ (2 : ℂ))
    (by simpa [h0] using hE_nonneg)
    (by simpa [L, L₀, h0] using hL0_an)
    hL1_mer
    analyticAt_const
    one_ne_zero
    (by simpa [h0] using hE_an)
    (by simpa [L, L₀, L₁, h0] using hrel)
  exact hne hL0_zero

end ConcreteWitnessesAndSharpness

end AutomorphicForm.LanglandsShahidi.WhittakerPoles

end
