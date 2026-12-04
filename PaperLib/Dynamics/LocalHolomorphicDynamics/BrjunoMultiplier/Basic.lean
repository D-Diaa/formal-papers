module

public import PaperLib.Dynamics.Complex.Multiplier.Basin
public import PaperLib.Dynamics.Complex.Multiplier.Defs
public import PaperLib.Dynamics.Complex.Multiplier.Invariance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Irrationally Indifferent Points and the Small-Divisor Hierarchy

This module formalizes irrationally indifferent fixed and periodic points over nontrivially normed
fields, the minimal small-divisor scale $\omega(\mu, m)$, and the Diophantine–Brjuno–Cremer
small-divisor hierarchy over $\mathbb{C}$.

## Main declarations

- `Dynamics.IsIrrationallyIndifferentFixedPt`, `Dynamics.IsIrrationallyIndifferentPeriodicPt`:
  irrationally indifferent fixed and positive-period periodic points over $\mathbb{K}$, with
  explicit derivative characterization, parabolic/irrationally-indifferent dichotomy, orbit
  invariance, and local/global/affine-linear conjugacy invariance.
- `Dynamics.smallDivisorMin`: minimal small-divisor scale
  $\omega(\mu, m) := \min_{1 \le k \le m} \lVert \mu^k - 1 \rVert$ for $m \ge 1$ (with
  $\omega(\mu, 0) := 0$), together with attainment, antitonicity, positivity characterization, and
  unimodular upper bound $\omega(\mu, m) \le 2$.
- `Dynamics.IsDiophantineMultiplierWith`, `Dynamics.IsDiophantineMultiplier`,
  `Dynamics.IsBrjunoMultiplier`, `Dynamics.IsCremerMultiplier`: Diophantine, Brjuno, and
  degree-$d$ Cremer multiplier classes over $\mathbb{C}$.
- `Dynamics.IsDiophantineMultiplierWith.isBrjunoMultiplier`,
  `Dynamics.IsDiophantineMultiplier.isBrjunoMultiplier`,
  `Dynamics.IsBrjunoMultiplier.not_isCremerMultiplier`,
  `Dynamics.IsDiophantineMultiplier.not_isCremerMultiplier`: inclusion of Diophantine multipliers
  into Brjuno multipliers and disjointness from Cremer multipliers.
-/

@[expose] public section

open Filter Topology
open scoped Polynomial

namespace Dynamics

section IrrationallyIndifferent

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- An irrationally indifferent fixed point of $f \colon \mathbb{K} \to \mathbb{K}$ is an
indifferent fixed point that is not parabolic. -/
def IsIrrationallyIndifferentFixedPt (f : 𝕜 → 𝕜) (z : 𝕜) : Prop :=
  IsIndifferentFixedPt f z ∧ ¬ IsParabolicFixedPt f z

/-- Definitional equality expanding `Dynamics.IsIrrationallyIndifferentFixedPt f z`. -/
lemma isIrrationallyIndifferentFixedPt_def (f : 𝕜 → 𝕜) (z : 𝕜) :
    IsIrrationallyIndifferentFixedPt f z =
      (IsIndifferentFixedPt f z ∧ ¬ IsParabolicFixedPt f z) := rfl

/-- Simp characterization of `Dynamics.IsIrrationallyIndifferentFixedPt f z`. -/
@[simp, grind =] lemma isIrrationallyIndifferentFixedPt_iff {f : 𝕜 → 𝕜} {z : 𝕜} :
    IsIrrationallyIndifferentFixedPt f z ↔
      IsIndifferentFixedPt f z ∧ ¬ IsParabolicFixedPt f z := Iff.rfl

/-- Explicit derivative characterization of `Dynamics.IsIrrationallyIndifferentFixedPt`:
$f(z) = z$, differentiability at $z$, $\lVert f'(z) \rVert = 1$, and $f'(z)^m \ne 1$ ($m \ge 1$). -/
theorem isIrrationallyIndifferentFixedPt_iff_explicit {f : 𝕜 → 𝕜} {z : 𝕜} :
    IsIrrationallyIndifferentFixedPt f z ↔ Function.IsFixedPt f z ∧ DifferentiableAt 𝕜 f z ∧
      ‖deriv f z‖ = 1 ∧ ∀ m : ℕ, 1 ≤ m → deriv f z ^ m ≠ 1 := by
  simp only [isIrrationallyIndifferentFixedPt_iff, isIndifferentFixedPt_iff, isParabolicFixedPt_iff]
  exact ⟨fun ⟨⟨hf, hd, hn⟩, hnp⟩ ↦ ⟨hf, hd, hn, fun m hm hp ↦ hnp ⟨hf, hd, m, hm, hp⟩⟩,
    fun ⟨hf, hd, hn, hp⟩ ↦ ⟨⟨hf, hd, hn⟩, fun ⟨_, _, m, hm, he⟩ ↦ hp m hm he⟩⟩

/-- Every irrationally indifferent fixed point is an indifferent fixed point. -/
lemma IsIrrationallyIndifferentFixedPt.isIndifferentFixedPt {f : 𝕜 → 𝕜} {z : 𝕜}
    (h : IsIrrationallyIndifferentFixedPt f z) : IsIndifferentFixedPt f z := h.1

/-- An irrationally indifferent fixed point is not parabolic. -/
lemma IsIrrationallyIndifferentFixedPt.not_isParabolicFixedPt {f : 𝕜 → 𝕜} {z : 𝕜}
    (h : IsIrrationallyIndifferentFixedPt f z) : ¬ IsParabolicFixedPt f z := h.2

/-- An irrationally indifferent fixed point $z$ of $f$ satisfies $f(z) = z$. -/
lemma IsIrrationallyIndifferentFixedPt.isFixedPt {f : 𝕜 → 𝕜} {z : 𝕜}
    (h : IsIrrationallyIndifferentFixedPt f z) : Function.IsFixedPt f z := h.1.1

/-- A map with an irrationally indifferent fixed point at $z$ is differentiable at $z$. -/
lemma IsIrrationallyIndifferentFixedPt.differentiableAt {f : 𝕜 → 𝕜} {z : 𝕜}
    (h : IsIrrationallyIndifferentFixedPt f z) : DifferentiableAt 𝕜 f z := h.1.2.1

/-- An irrationally indifferent fixed point has unimodular multiplier $\lVert f'(z) \rVert = 1$. -/
lemma IsIrrationallyIndifferentFixedPt.norm_deriv_eq_one {f : 𝕜 → 𝕜} {z : 𝕜}
    (h : IsIrrationallyIndifferentFixedPt f z) : ‖deriv f z‖ = 1 := h.1.2.2

/-- No positive integer power of the multiplier at an irrationally indifferent fixed point equals
$1$. -/
lemma IsIrrationallyIndifferentFixedPt.deriv_pow_ne_one {f : 𝕜 → 𝕜} {z : 𝕜}
    (h : IsIrrationallyIndifferentFixedPt f z) {m : ℕ} (hm : 1 ≤ m) : deriv f z ^ m ≠ 1 :=
  (isIrrationallyIndifferentFixedPt_iff_explicit.mp h).2.2.2 m hm

/-- Parabolic and irrationally indifferent fixed points are disjoint. -/
lemma IsParabolicFixedPt.not_isIrrationallyIndifferentFixedPt {f : 𝕜 → 𝕜} {z : 𝕜}
    (h : IsParabolicFixedPt f z) : ¬ IsIrrationallyIndifferentFixedPt f z := fun hi ↦ hi.2 h

/-- Every indifferent fixed point is either parabolic or irrationally indifferent. -/
theorem IsIndifferentFixedPt.isParabolicFixedPt_or_isIrrationallyIndifferentFixedPt
    {f : 𝕜 → 𝕜} {z : 𝕜} (h : IsIndifferentFixedPt f z) :
    IsParabolicFixedPt f z ∨ IsIrrationallyIndifferentFixedPt f z := by
  by_cases hp : IsParabolicFixedPt f z
  · exact Or.inl hp
  · exact Or.inr ⟨h, hp⟩

/-- An irrationally indifferent $n$-periodic point has $n \ge 1$ and is an irrationally indifferent
fixed point of $f^{[n]}$. -/
def IsIrrationallyIndifferentPeriodicPt (f : 𝕜 → 𝕜) (n : ℕ) (z : 𝕜) : Prop :=
  0 < n ∧ IsIrrationallyIndifferentFixedPt (f^[n]) z

/-- Definitional equality expanding `Dynamics.IsIrrationallyIndifferentPeriodicPt f n z`. -/
lemma isIrrationallyIndifferentPeriodicPt_def (f : 𝕜 → 𝕜) (n : ℕ) (z : 𝕜) :
    IsIrrationallyIndifferentPeriodicPt f n z =
      (0 < n ∧ IsIrrationallyIndifferentFixedPt (f^[n]) z) := rfl

/-- Simp characterization of `Dynamics.IsIrrationallyIndifferentPeriodicPt f n z`. -/
@[simp, grind =] lemma isIrrationallyIndifferentPeriodicPt_iff {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜} :
    IsIrrationallyIndifferentPeriodicPt f n z ↔
      0 < n ∧ IsIrrationallyIndifferentFixedPt (f^[n]) z := Iff.rfl

/-- Period-$1$ irrationally indifferent periodicity coincides with
`Dynamics.IsIrrationallyIndifferentFixedPt`. -/
lemma isIrrationallyIndifferentPeriodicPt_one_iff {f : 𝕜 → 𝕜} {z : 𝕜} :
    IsIrrationallyIndifferentPeriodicPt f 1 z ↔ IsIrrationallyIndifferentFixedPt f z := by simp

/-- Period-$0$ is excluded from `Dynamics.IsIrrationallyIndifferentPeriodicPt`. -/
lemma not_isIrrationallyIndifferentPeriodicPt_zero (f : 𝕜 → 𝕜) (z : 𝕜) :
    ¬ IsIrrationallyIndifferentPeriodicPt f 0 z := by simp

/-- An irrationally indifferent $n$-periodic point is an $n$-periodic point. -/
lemma IsIrrationallyIndifferentPeriodicPt.isPeriodicPt {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (h : IsIrrationallyIndifferentPeriodicPt f n z) : Function.IsPeriodicPt f n z := h.2.isFixedPt

/-- An irrationally indifferent $n$-periodic point is an indifferent $n$-periodic point. -/
lemma IsIrrationallyIndifferentPeriodicPt.isIndifferentPeriodicPt {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (h : IsIrrationallyIndifferentPeriodicPt f n z) : IsIndifferentPeriodicPt f n z := ⟨h.1, h.2.1⟩

/-- An irrationally indifferent $n$-periodic point is not a parabolic $n$-periodic point. -/
lemma IsIrrationallyIndifferentPeriodicPt.not_isParabolicPeriodicPt {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (h : IsIrrationallyIndifferentPeriodicPt f n z) : ¬ IsParabolicPeriodicPt f n z :=
  fun hp ↦ h.2.2 hp.2

/-- Every indifferent $n$-periodic point is either parabolic or irrationally indifferent. -/
theorem IsIndifferentPeriodicPt.isParabolicPeriodicPt_or_isIrrationallyIndifferentPeriodicPt
    {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜} (h : IsIndifferentPeriodicPt f n z) :
    IsParabolicPeriodicPt f n z ∨ IsIrrationallyIndifferentPeriodicPt f n z :=
  h.2.isParabolicFixedPt_or_isIrrationallyIndifferentFixedPt.imp (⟨h.1, ·⟩) (⟨h.1, ·⟩)

/-- Orbit invariance of `Dynamics.IsIrrationallyIndifferentPeriodicPt` along an orbit. -/
theorem IsIrrationallyIndifferentPeriodicPt.iterate {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (h : IsIrrationallyIndifferentPeriodicPt f n z)
    (hd : ∀ k < n, DifferentiableAt 𝕜 f (f^[k] z)) (j : ℕ) :
    IsIrrationallyIndifferentPeriodicPt f n (f^[j] z) :=
  have hmul : deriv (f^[n]) (f^[j] z) = deriv (f^[n]) z :=
    periodicMultiplier_iterate_eq h.isPeriodicPt hd j
  ⟨h.1, (h.isIndifferentPeriodicPt.iterate hd j).2,
    fun ⟨_, _, m, hm, hp⟩ ↦ h.2.2 ⟨h.isPeriodicPt, h.2.differentiableAt, m, hm, hmul ▸ hp⟩⟩

/-- Local differentiable conjugacy with $\varphi'(z) \ne 0$ preserves
`Dynamics.IsIrrationallyIndifferentFixedPt`. -/
theorem IsIrrationallyIndifferentFixedPt.of_eventuallyEq_comp {f g φ : 𝕜 → 𝕜} {z : 𝕜}
    (h : IsIrrationallyIndifferentFixedPt f z) (hφ : DifferentiableAt 𝕜 φ z)
    (hφ' : deriv φ z ≠ 0) (hg : DifferentiableAt 𝕜 g (φ z)) (hconj : φ ∘ f =ᶠ[𝓝 z] g ∘ φ) :
    IsIrrationallyIndifferentFixedPt g (φ z) :=
  have hmul : deriv g (φ z) = deriv f z :=
    fixedPtMultiplier_eq_of_eventuallyEq_comp h.isFixedPt h.differentiableAt hφ hφ' hg hconj
  ⟨h.1.of_eventuallyEq_comp hφ hφ' hg hconj,
    fun ⟨_, _, m, hm, hp⟩ ↦ h.2 ⟨h.isFixedPt, h.differentiableAt, m, hm, hmul ▸ hp⟩⟩

/-- Local differentiable conjugacy of $n$-th iterates with $\varphi'(z) \ne 0$ preserves
`Dynamics.IsIrrationallyIndifferentPeriodicPt`. -/
theorem IsIrrationallyIndifferentPeriodicPt.of_eventuallyEq_comp {f g φ : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (h : IsIrrationallyIndifferentPeriodicPt f n z) (hφ : DifferentiableAt 𝕜 φ z)
    (hφ' : deriv φ z ≠ 0) (hg : DifferentiableAt 𝕜 (g^[n]) (φ z))
    (hconj : φ ∘ f^[n] =ᶠ[𝓝 z] g^[n] ∘ φ) : IsIrrationallyIndifferentPeriodicPt g n (φ z) :=
  ⟨h.1, h.2.of_eventuallyEq_comp hφ hφ' hg hconj⟩

/-- Global differentiable semiconjugacy with $\varphi'(z) \ne 0$ preserves
`Dynamics.IsIrrationallyIndifferentFixedPt`. -/
theorem _root_.Function.Semiconj.isIrrationallyIndifferentFixedPt {f g φ : 𝕜 → 𝕜} {z : 𝕜}
    (hsemi : Function.Semiconj φ f g) (h : IsIrrationallyIndifferentFixedPt f z)
    (hφ : DifferentiableAt 𝕜 φ z) (hφ' : deriv φ z ≠ 0) (hg : DifferentiableAt 𝕜 g (φ z)) :
    IsIrrationallyIndifferentFixedPt g (φ z) :=
  h.of_eventuallyEq_comp hφ hφ' hg (EventuallyEq.of_eq hsemi.comp_eq)

/-- Global differentiable semiconjugacy with $\varphi'(z) \ne 0$ preserves
`Dynamics.IsIrrationallyIndifferentPeriodicPt`. -/
theorem _root_.Function.Semiconj.isIrrationallyIndifferentPeriodicPt {f g φ : 𝕜 → 𝕜} {n : ℕ}
    {z : 𝕜} (hsemi : Function.Semiconj φ f g) (h : IsIrrationallyIndifferentPeriodicPt f n z)
    (hφ : DifferentiableAt 𝕜 φ z) (hφ' : deriv φ z ≠ 0) (hg : DifferentiableAt 𝕜 (g^[n]) (φ z)) :
    IsIrrationallyIndifferentPeriodicPt g n (φ z) :=
  h.of_eventuallyEq_comp hφ hφ' hg (EventuallyEq.of_eq (hsemi.iterate_right n).comp_eq)

/-- Affine-linear polynomial conjugacy preserves `Dynamics.IsIrrationallyIndifferentPeriodicPt`. -/
theorem _root_.Polynomial.IsLinearConjugacy.isIrrationallyIndifferentPeriodicPt_eval_iff
    {P Q : 𝕜[X]} {a b : 𝕜} (hlin : P.IsLinearConjugacy Q a b) (n : ℕ) (z : 𝕜) :
    IsIrrationallyIndifferentPeriodicPt Q.eval n (a * z + b) ↔
      IsIrrationallyIndifferentPeriodicPt P.eval n z := by
  have hi := hlin.isIndifferentPeriodicPt_eval_iff n z
  have hp := hlin.isParabolicPeriodicPt_eval_iff n z
  simp only [isIrrationallyIndifferentPeriodicPt_iff, isIrrationallyIndifferentFixedPt_iff,
    isIndifferentPeriodicPt_iff, isParabolicPeriodicPt_iff] at hi hp ⊢
  exact ⟨fun ⟨hn, h1, h2⟩ ↦ ⟨hn, (hi.mp ⟨hn, h1⟩).2, fun hpar ↦ h2 (hp.mpr ⟨hn, hpar⟩).2⟩,
    fun ⟨hn, h1, h2⟩ ↦ ⟨hn, (hi.mpr ⟨hn, h1⟩).2, fun hpar ↦ h2 (hp.mp ⟨hn, hpar⟩).2⟩⟩

/-- Over $\mathbb{C}$, $z \mapsto (\frac{3}{5} + \frac{4}{5}\mathrm{i}) z$ has an irrationally
indifferent fixed point at $0$. -/
theorem isIrrationallyIndifferentFixedPt_pythagorean_zero :
    IsIrrationallyIndifferentFixedPt
      (fun z : ℂ ↦ ((3 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I) * z) 0 :=
  ⟨isIndifferentFixedPt_pythagorean_zero, not_isParabolicFixedPt_pythagorean_zero⟩

/-- Over $\mathbb{C}$, the parabolic fixed point $0$ of $z \mapsto \mathrm{i} z$ is not irrationally
indifferent. -/
theorem not_isIrrationallyIndifferentFixedPt_mul_I_zero :
    ¬ IsIrrationallyIndifferentFixedPt (fun z : ℂ ↦ Complex.I * z) 0 :=
  isParabolicFixedPt_mul_I_zero.not_isIrrationallyIndifferentFixedPt

end IrrationallyIndifferent

section SmallDivisorHierarchy

/-- Minimal small-divisor scale $\omega(\mu, m) := \min_{1 \le k \le m} \lVert \mu^k - 1 \rVert$
for $m \ge 1$, with $\omega(\mu, 0) := 0$. -/
noncomputable def smallDivisorMin (μ : ℂ) (m : ℕ) : ℝ :=
  if hm : m = 0 then 0
  else ((Finset.Icc 1 m).image fun k : ℕ ↦ ‖μ ^ k - 1‖).min'
    (Finset.image_nonempty.mpr (Finset.nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr hm)))

/-- Definitional equality expanding `Dynamics.smallDivisorMin μ m`. -/
lemma smallDivisorMin_def (μ : ℂ) (m : ℕ) :
    smallDivisorMin μ m = if hm : m = 0 then 0
      else ((Finset.Icc 1 m).image fun k : ℕ ↦ ‖μ ^ k - 1‖).min'
        (Finset.image_nonempty.mpr (Finset.nonempty_Icc.mpr (Nat.one_le_iff_ne_zero.mpr hm))) := rfl

/-- Boundary value `smallDivisorMin μ 0 = 0`. -/
@[simp, grind =] lemma smallDivisorMin_zero (μ : ℂ) : smallDivisorMin μ 0 = 0 := by
  simp [smallDivisorMin]

/-- Base value `smallDivisorMin μ 1 = ‖μ - 1‖`. -/
@[simp, grind =] lemma smallDivisorMin_one (μ : ℂ) : smallDivisorMin μ 1 = ‖μ - 1‖ := by
  simp [smallDivisorMin]

/-- For $m \ge 1$, `Dynamics.smallDivisorMin` is attained at some $k \in \{1, \dots, m\}$. -/
theorem exists_mem_Icc_smallDivisorMin_eq (μ : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ k ∈ Finset.Icc 1 m, smallDivisorMin μ m = ‖μ ^ k - 1‖ := by
  have hm0 : m ≠ 0 := by omega
  simp only [smallDivisorMin, dite_eq_right hm0]
  rcases Finset.mem_image.mp (Finset.min'_mem ((Finset.Icc 1 m).image fun k : ℕ ↦ ‖μ ^ k - 1‖)
    (Finset.image_nonempty.mpr (Finset.nonempty_Icc.mpr hm))) with ⟨k, hk, heq⟩
  exact ⟨k, hk, heq.symm⟩

/-- `Dynamics.smallDivisorMin` bounds $\lVert \mu^k - 1 \rVert$ from below for $1 \le k \le m$. -/
theorem smallDivisorMin_le_norm_pow_sub_one (μ : ℂ) {k m : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    smallDivisorMin μ m ≤ ‖μ ^ k - 1‖ := by
  have hm0 : m ≠ 0 := by omega
  simp only [smallDivisorMin, dite_eq_right hm0]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkm⟩, rfl⟩)

/-- Lower-bound characterization of `Dynamics.smallDivisorMin` for $m \ge 1$. -/
theorem le_smallDivisorMin_iff (μ : ℂ) {m : ℕ} (hm : 1 ≤ m) {c : ℝ} :
    c ≤ smallDivisorMin μ m ↔ ∀ k : ℕ, 1 ≤ k → k ≤ m → c ≤ ‖μ ^ k - 1‖ := by
  refine ⟨fun hc _ hk1 hkm ↦ hc.trans (smallDivisorMin_le_norm_pow_sub_one μ hk1 hkm), fun h ↦ ?_⟩
  rcases exists_mem_Icc_smallDivisorMin_eq μ hm with ⟨k, hk, heq⟩
  exact heq ▸ h k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2

/-- `Dynamics.smallDivisorMin` is always nonnegative. -/
theorem smallDivisorMin_nonneg (μ : ℂ) (m : ℕ) : 0 ≤ smallDivisorMin μ m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · exact (le_smallDivisorMin_iff μ (Nat.one_le_iff_ne_zero.mpr hm0)).mpr fun _ _ _ ↦ norm_nonneg _

/-- `Dynamics.smallDivisorMin` is antitone on $\{m \in \mathbb{N} \mid 1 \le m\}$. -/
theorem smallDivisorMin_anti_of_le (μ : ℂ) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    smallDivisorMin μ n ≤ smallDivisorMin μ m :=
  (le_smallDivisorMin_iff μ hm).mpr fun _ hk1 hkm ↦
    smallDivisorMin_le_norm_pow_sub_one μ hk1 (hkm.trans hmn)

/-- Strict positivity characterization of `Dynamics.smallDivisorMin`: $\omega(\mu, m) > 0$ iff
$m \ge 1$ and $\mu^k \ne 1$ for all $1 \le k \le m$. -/
theorem smallDivisorMin_pos_iff {μ : ℂ} {m : ℕ} :
    0 < smallDivisorMin μ m ↔ 1 ≤ m ∧ ∀ k : ℕ, 1 ≤ k → k ≤ m → μ ^ k ≠ 1 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    refine ⟨fun hpos ↦ ⟨hm, fun k hk1 hkm hp ↦ ?_⟩, fun ⟨_, hne⟩ ↦ ?_⟩
    · have hle := smallDivisorMin_le_norm_pow_sub_one μ hk1 hkm
      rw [hp, sub_self, norm_zero] at hle; linarith
    · rcases exists_mem_Icc_smallDivisorMin_eq μ hm with ⟨k, hk, heq⟩
      rw [heq, norm_pos_iff, sub_ne_zero]
      exact hne k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2

/-- For unimodular $\mu \in \mathbb{C}$, `Dynamics.smallDivisorMin` is bounded above by $2$. -/
theorem smallDivisorMin_le_two {μ : ℂ} (hμ : ‖μ‖ = 1) (m : ℕ) : smallDivisorMin μ m ≤ 2 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · calc smallDivisorMin μ m
      _ ≤ ‖μ ^ 1 - 1‖ := smallDivisorMin_le_norm_pow_sub_one μ le_rfl (by omega)
      _ ≤ ‖μ‖ + ‖(1 : ℂ)‖ := by rw [pow_one]; exact norm_sub_le μ 1
      _ = 2 := by rw [hμ, norm_one]; norm_num

/-- A complex number $\mu \in \mathbb{C}$ is $(C, \tau)$-Diophantine if $\lVert \mu \rVert = 1$,
$C > 0$, $\tau > 0$, and $C k^{-\tau} \le \lVert \mu^k - 1 \rVert$ ($k \ge 1$). -/
def IsDiophantineMultiplierWith (μ : ℂ) (C τ : ℝ) : Prop :=
  ‖μ‖ = 1 ∧ 0 < C ∧ 0 < τ ∧ ∀ k : ℕ, 1 ≤ k → C * (k : ℝ) ^ (-τ) ≤ ‖μ ^ k - 1‖

/-- Definitional equality expanding `Dynamics.IsDiophantineMultiplierWith μ C τ`. -/
lemma isDiophantineMultiplierWith_def (μ : ℂ) (C τ : ℝ) :
    IsDiophantineMultiplierWith μ C τ =
      (‖μ‖ = 1 ∧ 0 < C ∧ 0 < τ ∧ ∀ k : ℕ, 1 ≤ k → C * (k : ℝ) ^ (-τ) ≤ ‖μ ^ k - 1‖) := rfl

/-- Simp characterization of `Dynamics.IsDiophantineMultiplierWith μ C τ`. -/
@[simp, grind =] lemma isDiophantineMultiplierWith_iff {μ : ℂ} {C τ : ℝ} :
    IsDiophantineMultiplierWith μ C τ ↔
      ‖μ‖ = 1 ∧ 0 < C ∧ 0 < τ ∧ ∀ k : ℕ, 1 ≤ k → C * (k : ℝ) ^ (-τ) ≤ ‖μ ^ k - 1‖ := Iff.rfl

/-- A complex number $\mu \in \mathbb{C}$ is a Diophantine multiplier if it is
$(C, \tau)$-Diophantine for some $C, \tau \in \mathbb{R}$. -/
def IsDiophantineMultiplier (μ : ℂ) : Prop := ∃ C τ : ℝ, IsDiophantineMultiplierWith μ C τ

/-- Definitional equality expanding `Dynamics.IsDiophantineMultiplier μ`. -/
lemma isDiophantineMultiplier_def (μ : ℂ) :
    IsDiophantineMultiplier μ = ∃ C τ : ℝ, IsDiophantineMultiplierWith μ C τ := rfl

/-- Simp characterization of `Dynamics.IsDiophantineMultiplier μ`. -/
@[simp, grind =] lemma isDiophantineMultiplier_iff {μ : ℂ} :
    IsDiophantineMultiplier μ ↔ ∃ C τ : ℝ, IsDiophantineMultiplierWith μ C τ := Iff.rfl

/-- A complex number $\mu \in \mathbb{C}$ is a Brjuno multiplier if $\lVert \mu \rVert = 1$,
$\mu^k \ne 1$ ($k \ge 1$), and $\sum_{j=0}^\infty 2^{-j} \log(2 / \omega(\mu, 2^{j + 1}))$ is
summable. -/
def IsBrjunoMultiplier (μ : ℂ) : Prop :=
  ‖μ‖ = 1 ∧ (∀ k : ℕ, 1 ≤ k → μ ^ k ≠ 1) ∧
    Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ j * Real.log (2 / smallDivisorMin μ (2 ^ (j + 1)))

/-- Definitional equality expanding `Dynamics.IsBrjunoMultiplier μ`. -/
lemma isBrjunoMultiplier_def (μ : ℂ) :
    IsBrjunoMultiplier μ = (‖μ‖ = 1 ∧ (∀ k : ℕ, 1 ≤ k → μ ^ k ≠ 1) ∧
      Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ j * Real.log (2 / smallDivisorMin μ (2 ^ (j + 1)))) := rfl

/-- Simp characterization of `Dynamics.IsBrjunoMultiplier μ`. -/
@[simp, grind =] lemma isBrjunoMultiplier_iff {μ : ℂ} :
    IsBrjunoMultiplier μ ↔ ‖μ‖ = 1 ∧ (∀ k : ℕ, 1 ≤ k → μ ^ k ≠ 1) ∧
      Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ j * Real.log (2 / smallDivisorMin μ (2 ^ (j + 1))) :=
  Iff.rfl

/-- A complex number $\mu \in \mathbb{C}$ is a degree-$d$ Cremer multiplier if $d \ge 2$,
$\lVert \mu \rVert = 1$, $\mu^q \ne 1$ ($q \ge 1$), and for every $\varepsilon > 0$ there exists
$q \ge 1$ with $\lVert \mu^q - 1 \rVert < \varepsilon^{d^q - 1}$. -/
def IsCremerMultiplier (d : ℕ) (μ : ℂ) : Prop :=
  2 ≤ d ∧ ‖μ‖ = 1 ∧ (∀ q : ℕ, 1 ≤ q → μ ^ q ≠ 1) ∧
    ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, 1 ≤ q ∧ ‖μ ^ q - 1‖ < ε ^ (d ^ q - 1)

/-- Definitional equality expanding `Dynamics.IsCremerMultiplier d μ`. -/
lemma isCremerMultiplier_def (d : ℕ) (μ : ℂ) :
    IsCremerMultiplier d μ = (2 ≤ d ∧ ‖μ‖ = 1 ∧ (∀ q : ℕ, 1 ≤ q → μ ^ q ≠ 1) ∧
      ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, 1 ≤ q ∧ ‖μ ^ q - 1‖ < ε ^ (d ^ q - 1)) := rfl

/-- Simp characterization of `Dynamics.IsCremerMultiplier d μ`. -/
@[simp, grind =] lemma isCremerMultiplier_iff {d : ℕ} {μ : ℂ} :
    IsCremerMultiplier d μ ↔ 2 ≤ d ∧ ‖μ‖ = 1 ∧ (∀ q : ℕ, 1 ≤ q → μ ^ q ≠ 1) ∧
      ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, 1 ≤ q ∧ ‖μ ^ q - 1‖ < ε ^ (d ^ q - 1) := Iff.rfl

/-- Every $(C, \tau)$-Diophantine multiplier is not a root of unity. -/
theorem IsDiophantineMultiplierWith.pow_ne_one {μ : ℂ} {C τ : ℝ}
    (h : IsDiophantineMultiplierWith μ C τ) {k : ℕ} (hk : 1 ≤ k) : μ ^ k ≠ 1 := by
  intro heq; have hle := h.2.2.2 k hk; rw [heq, sub_self, norm_zero] at hle
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  linarith [mul_pos h.2.1 (Real.rpow_pos_of_pos hkpos (-τ))]

/-- Negative witness for `Dynamics.IsDiophantineMultiplierWith`: the parabolic multiplier $1 \in
\mathbb{C}$ is not $(C, \tau)$-Diophantine for any $C, \tau \in \mathbb{R}$. -/
theorem not_isDiophantineMultiplierWith_one (C τ : ℝ) :
    ¬ IsDiophantineMultiplierWith 1 C τ :=
  fun h ↦ h.pow_ne_one le_rfl (pow_one 1)

/-- Every $(C, \tau)$-Diophantine multiplier is a Diophantine multiplier. -/
lemma IsDiophantineMultiplierWith.isDiophantineMultiplier {μ : ℂ} {C τ : ℝ}
    (h : IsDiophantineMultiplierWith μ C τ) : IsDiophantineMultiplier μ := ⟨C, τ, h⟩

/-- Every $(C, \tau)$-Diophantine multiplier is a Brjuno multiplier. -/
theorem IsDiophantineMultiplierWith.isBrjunoMultiplier {μ : ℂ} {C τ : ℝ}
    (h : IsDiophantineMultiplierWith μ C τ) : IsBrjunoMultiplier μ := by
  refine ⟨h.1, fun k hk ↦ h.pow_ne_one hk, ?_⟩
  have hC : 0 < C := h.2.1; have hτ : 0 < τ := h.2.2.1
  have hgeom : Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ j :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hlin : Summable fun j : ℕ ↦ (j : ℝ) * (1 / 2 : ℝ) ^ j := by
    simpa using (summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 2 : ℝ)) (by norm_num))
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_)
    ((hgeom.mul_left (|Real.log (2 / C)| + τ * Real.log 2)).add (hlin.mul_left (τ * Real.log 2)))
  · have hpos : 0 < smallDivisorMin μ (2 ^ (j + 1)) := smallDivisorMin_pos_iff.mpr
      ⟨Nat.one_le_pow (j + 1) 2 (by omega), fun k hk1 _ ↦ h.pow_ne_one hk1⟩
    exact mul_nonneg (by positivity)
      (Real.log_nonneg ((one_le_div hpos).mpr (smallDivisorMin_le_two h.1 _)))
  · have hmin_ge : C * ((2 ^ (j + 1) : ℕ) : ℝ) ^ (-τ) ≤ smallDivisorMin μ (2 ^ (j + 1)) := by
      rw [le_smallDivisorMin_iff μ (Nat.one_le_pow (j + 1) 2 (by omega))]; intro k hk1 hkm
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hkle : (k : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hkm
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hkpos hkle (by linarith))
        hC.le).trans (h.2.2.2 k hk1)
    have hc_pos : 0 < C * ((2 ^ (j + 1) : ℕ) : ℝ) ^ (-τ) :=
      mul_pos hC (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < 2 ^ (j + 1) by positivity)) _)
    have heq : 2 / (C * ((2 ^ (j + 1) : ℕ) : ℝ) ^ (-τ)) =
        (2 / C) * (2 : ℝ) ^ (τ * ((j : ℝ) + 1)) := by
      rw [div_mul_eq_div_div, div_eq_mul_inv, ← Real.rpow_neg (by positivity), neg_neg]
      push_cast; rw [← Real.rpow_natCast (2 : ℝ) (j + 1), ← Real.rpow_mul (by positivity)]
      push_cast; ring_nf
    have hlog_le : Real.log (2 / smallDivisorMin μ (2 ^ (j + 1))) ≤
        |Real.log (2 / C)| + τ * Real.log 2 + τ * Real.log 2 * (j : ℝ) := by
      calc Real.log (2 / smallDivisorMin μ (2 ^ (j + 1)))
        _ ≤ Real.log (2 / (C * ((2 ^ (j + 1) : ℕ) : ℝ) ^ (-τ))) :=
          Real.log_le_log (div_pos (by norm_num) (lt_of_lt_of_le hc_pos hmin_ge))
            (div_le_div_of_nonneg_left (by norm_num) hc_pos hmin_ge)
        _ = Real.log (2 / C) + τ * ((j : ℝ) + 1) * Real.log 2 := by
          rw [heq, Real.log_mul (div_pos (by norm_num) hC).ne'
            (Real.rpow_pos_of_pos (by norm_num) _).ne', Real.log_rpow (by norm_num)]
        _ ≤ |Real.log (2 / C)| + τ * Real.log 2 + τ * Real.log 2 * (j : ℝ) := by
          linarith [le_abs_self (Real.log (2 / C))]
    exact (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans_eq (by ring)

/-- Every Diophantine multiplier in $\mathbb{C}$ is a Brjuno multiplier. -/
theorem IsDiophantineMultiplier.isBrjunoMultiplier {μ : ℂ} (h : IsDiophantineMultiplier μ) :
    IsBrjunoMultiplier μ := let ⟨_, _, hCτ⟩ := h; hCτ.isBrjunoMultiplier

/-- No Brjuno multiplier is a degree-$d$ Cremer multiplier. -/
theorem IsBrjunoMultiplier.not_isCremerMultiplier {d : ℕ} {μ : ℂ}
    (hb : IsBrjunoMultiplier μ) : ¬ IsCremerMultiplier d μ := by
  rintro ⟨hd, _, _, hcremer⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hb.2.2.tendsto_atTop_zero (Real.log 2) hlog2
  set η : ℝ := min 1 (smallDivisorMin μ (2 ^ J))
  set ε : ℝ := η / 2
  have hε_pos : 0 < ε := half_pos (lt_min zero_lt_one
    (smallDivisorMin_pos_iff.mpr ⟨Nat.one_le_pow J 2 (by omega), fun k hk1 _ ↦ hb.2.1 k hk1⟩))
  have hε_le_half : ε ≤ 1 / 2 := by have : η ≤ 1 := min_le_left _ _; dsimp only [ε]; linarith
  obtain ⟨q, hq1, hq_lt⟩ := hcremer ε hε_pos
  have hdq_ge_q : q ≤ d ^ q - 1 := by
    have := Nat.pow_le_pow_left hd q; have := Nat.lt_two_pow_self (n := q); omega
  have hq_gt : 2 ^ J < q := by
    by_contra hq_le; push Not at hq_le
    have hpow_le : ε ^ (d ^ q - 1) ≤ ε :=
      (pow_le_pow_of_le_one hε_pos.le (by linarith) (by omega : 1 ≤ d ^ q - 1)).trans_eq (pow_one ε)
    have h2 : η ≤ smallDivisorMin μ (2 ^ J) := min_le_right _ _
    have hω_le := smallDivisorMin_le_norm_pow_sub_one μ hq1 hq_le
    dsimp only [ε] at hε_pos hpow_le hq_lt; linarith
  set j : ℕ := Nat.log 2 q
  have hj_ge : J ≤ j := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (hq_gt.trans (Nat.lt_pow_succ_log_self (by decide) q)); omega
  have h2j_le_q : 2 ^ j ≤ q := Nat.pow_log_le_self 2 (by omega)
  have hq_lt_2j1 : q < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) q
  have hω_pos : 0 < smallDivisorMin μ (2 ^ (j + 1)) :=
    smallDivisorMin_pos_iff.mpr ⟨by omega, fun k hk1 _ ↦ hb.2.1 k hk1⟩
  have hω_lt : smallDivisorMin μ (2 ^ (j + 1)) < (1 / 2 : ℝ) ^ (2 ^ j) := calc
    smallDivisorMin μ (2 ^ (j + 1)) ≤ ‖μ ^ q - 1‖ :=
      smallDivisorMin_le_norm_pow_sub_one μ hq1 (by omega)
    _ < ε ^ (d ^ q - 1) := hq_lt
    _ ≤ (1 / 2 : ℝ) ^ (d ^ q - 1) := pow_le_pow_left₀ hε_pos.le hε_le_half _
    _ ≤ (1 / 2 : ℝ) ^ (2 ^ j) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (h2j_le_q.trans hdq_ge_q)
  have hlog_gt : ((2 ^ j : ℕ) + 1 : ℝ) * Real.log 2 <
      Real.log (2 / smallDivisorMin μ (2 ^ (j + 1))) := by
    rw [show ((2 ^ j : ℕ) + 1 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (2 ^ j + 1)) by
      rw [Real.log_pow]; push_cast; ring]
    refine Real.log_lt_log (by positivity) ?_
    rw [show (2 : ℝ) ^ (2 ^ j + 1) = 2 / ((1 / 2 : ℝ) ^ (2 ^ j)) by
      rw [pow_succ, one_div, inv_pow, div_inv_eq_mul, mul_comm]]
    exact div_lt_div_of_pos_left (by norm_num) hω_pos hω_lt
  have hmul : (1 / 2 : ℝ) ^ j * (((2 ^ j : ℕ) + 1 : ℝ) * Real.log 2) =
      (1 + (1 / 2 : ℝ) ^ j) * Real.log 2 := by
    push_cast; have hc : (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
    linear_combination Real.log 2 * hc
  have hpos_half : 0 < (1 / 2 : ℝ) ^ j := by positivity
  have hterm_gt : Real.log 2 <
      (1 / 2 : ℝ) ^ j * Real.log (2 / smallDivisorMin μ (2 ^ (j + 1))) :=
    (by nlinarith : Real.log 2 < (1 + (1 / 2 : ℝ) ^ j) * Real.log 2).trans
      (hmul.symm ▸ mul_lt_mul_of_pos_left hlog_gt hpos_half)
  have hJ_bound := hJ j hj_ge
  rw [Real.dist_eq, sub_zero, abs_of_pos (lt_trans hlog2 hterm_gt)] at hJ_bound; linarith

/-- No Diophantine multiplier is a degree-$d$ Cremer multiplier. -/
theorem IsDiophantineMultiplier.not_isCremerMultiplier {d : ℕ} {μ : ℂ}
    (hd : IsDiophantineMultiplier μ) : ¬ IsCremerMultiplier d μ :=
  hd.isBrjunoMultiplier.not_isCremerMultiplier

end SmallDivisorHierarchy

end Dynamics
