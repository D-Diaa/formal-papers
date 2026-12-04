module

public import PaperLib.Probability.MarkovProcess.PoissonSemigroup

/-!
# Discrete-Time Difference Generators and Carré du Champ Calculus

This module develops the general algebraic bilinear carré du champ associated with a linear
operator on real observables, specializes it to the discrete-time difference generator of a Markov
transition kernel on an arbitrary measurable space, establishes the exact one-step and two-step
transition integral representations for the bilinear carré du champ $\Gamma_\kappa$ and iterated
carré du champ $\Gamma_{2,\kappa}$, and constructs the canonical two-state symmetric flip kernel on
`Bool` witnessing sharp positive Bakry–Émery curvature:

1. **General algebraic bilinear carré du champ** (`ProbabilityTheory.bilinearCarreDuChamp`):
   abstract polarization $\Gamma_L(f, g)(x) = \frac{1}{2}(L(f g)(x) - f(x) L g(x) - g(x) L f(x))$
   associated with an operator $L : (E \to \mathbb{R}) \to E \to \mathbb{R}$, symmetry, and
   diagonal square formula (`ProbabilityTheory.bilinearCarreDuChamp_self_eq`).
2. **Discrete-time difference generator** (`ProbabilityTheory.markovDiffGenerator`): one-step
   expectation increment $(\mathcal{L}_\kappa f)(x) = (P_\kappa f)(x) - f(x)$, integral increment
   representation (`ProbabilityTheory.markovDiffGenerator_eq_integral_sub`), linearity, and
   preservation of `MeasureTheory.IsBoundedMeasurable`
   (`ProbabilityTheory.isBoundedMeasurable_markovDiffGenerator`).
3. **Markov bilinear and iterated carré du champ** (`ProbabilityTheory.markovCarreDuChamp`,
   `ProbabilityTheory.markovCarreDuChampIter`): bilinearity on bounded measurable observables,
   annihilation of constants, preservation of bounded measurability, the exact one-step covariance
   identity $2\Gamma_\kappa(f, g)(x) = \int_E (f(y) - f(x))(g(y) - g(x))\,\kappa(x, \mathrm{d}y)$
   (`ProbabilityTheory.two_mul_markovCarreDuChamp_eq_integral`) and diagonal non-negativity
   (`ProbabilityTheory.markovCarreDuChamp_self_nonneg`), and the exact two-step second-difference
   identity for $4\Gamma_{2,\kappa}(f, f)(x)$
   (`ProbabilityTheory.four_mul_markovCarreDuChampIter_self_eq_integral`).
4. **Symmetric two-state flip kernel and curvature witnesses**
   (`ProbabilityTheory.boolFlipKernel`): transition kernel $\kappa_p(b, \cdot) = (1 - p)\delta_b +
   p\delta_{\neg b}$ on `Bool`, Markov kernel characterization on $[0, 1]$ together with negative
   witness `ProbabilityTheory.not_isMarkovKernel_boolFlipKernel_two`, closed-form evaluations of
   $P_{\kappa_p}$, $\mathcal{L}_{\kappa_p}$, $\Gamma_{\kappa_p}$, and $\Gamma_{2,\kappa_p}$, the
   exact curvature identity $\Gamma_{2,\kappa_p}(f, f) = 2 p\,\Gamma_{\kappa_p}(f, f)$
   (`ProbabilityTheory.markovCarreDuChampIter_boolFlipKernel_eq`), and strict positivity witness
   `ProbabilityTheory.markovCarreDuChamp_boolFlipKernel_pos`.

## Main declarations

* `ProbabilityTheory.bilinearCarreDuChamp`: abstract algebraic carré du champ operator associated
  with an operator $L : (E \to \mathbb{R}) \to E \to \mathbb{R}$.
* `ProbabilityTheory.markovDiffGenerator`: discrete-time difference generator
  $(\mathcal{L}_\kappa f)(x) = (P_\kappa f)(x) - f(x)$ of a transition kernel $\kappa$.
* `ProbabilityTheory.markovCarreDuChamp`, `ProbabilityTheory.markovCarreDuChampIter`: bilinear
  carré du champ $\Gamma_\kappa$ and iterated carré du champ $\Gamma_{2,\kappa}$ of a transition
  kernel $\kappa$.
* `ProbabilityTheory.two_mul_markovCarreDuChamp_eq_integral`,
  `ProbabilityTheory.two_mul_markovCarreDuChamp_self_eq_integral_sq`,
  `ProbabilityTheory.markovCarreDuChamp_self_nonneg`: one-step transition integral formulas and
  diagonal positivity of $\Gamma_\kappa$.
* `ProbabilityTheory.four_mul_markovCarreDuChampIter_self_eq_integral`: exact two-step transition
  integral identity for $4\Gamma_{2,\kappa}(f, f)$.
* `ProbabilityTheory.boolFlipKernel`, `ProbabilityTheory.isMarkovKernel_boolFlipKernel`,
  `ProbabilityTheory.not_isMarkovKernel_boolFlipKernel_two`,
  `ProbabilityTheory.markovCarreDuChampIter_boolFlipKernel_eq`,
  `ProbabilityTheory.markovCarreDuChamp_boolFlipKernel_pos`: symmetric two-state flip kernel on
  `Bool`, sharp Bakry–Émery curvature identity $\Gamma_{2,\kappa_p}(f, f) = 2p\,\Gamma_{\kappa_p}(f,
  f)$, and non-vacuity / non-tautology witnesses.
-/

@[expose] public section

section BilinearCarreDuChamp

namespace ProbabilityTheory

/-- For an operator $L : (E \to \mathbb{R}) \to E \to \mathbb{R}$ and observables
$f, g : E \to \mathbb{R}$, the algebraic bilinear carré du champ at $x \in E$ is
$\Gamma_L(f, g)(x) = \frac{1}{2}(L(f g)(x) - f(x)\,L g(x) - g(x)\,L f(x))$. -/
noncomputable def bilinearCarreDuChamp {E : Type*} (L : (E → ℝ) → E → ℝ)
    (f g : E → ℝ) (x : E) : ℝ :=
  (1 / 2 : ℝ) * (L (f * g) x - f x * L g x - g x * L f x)

/-- Definitional equality for `ProbabilityTheory.bilinearCarreDuChamp`. -/
lemma bilinearCarreDuChamp_def {E : Type*} (L : (E → ℝ) → E → ℝ) (f g : E → ℝ) :
    bilinearCarreDuChamp L f g =
      fun x ↦ (1 / 2 : ℝ) * (L (f * g) x - f x * L g x - g x * L f x) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.bilinearCarreDuChamp`. -/
@[simp, grind =]
lemma bilinearCarreDuChamp_apply {E : Type*} (L : (E → ℝ) → E → ℝ) (f g : E → ℝ) (x : E) :
    bilinearCarreDuChamp L f g x =
      (1 / 2 : ℝ) * (L (f * g) x - f x * L g x - g x * L f x) :=
  rfl

/-- Symmetry of the algebraic bilinear carré du champ in its two observable arguments. -/
lemma bilinearCarreDuChamp_symm {E : Type*} (L : (E → ℝ) → E → ℝ) (f g : E → ℝ) (x : E) :
    bilinearCarreDuChamp L f g x = bilinearCarreDuChamp L g f x := by
  rw [bilinearCarreDuChamp_apply, bilinearCarreDuChamp_apply, mul_comm f g]
  ring

/-- Diagonal formula $\Gamma_L(f, f)(x) = \frac{1}{2}(L(f^2)(x) - 2 f(x)\,L f(x))$ for the
algebraic carré du champ. -/
lemma bilinearCarreDuChamp_self_eq {E : Type*} (L : (E → ℝ) → E → ℝ) (f : E → ℝ) (x : E) :
    bilinearCarreDuChamp L f f x = (1 / 2 : ℝ) * (L (f ^ 2) x - 2 * f x * L f x) := by
  have hsq : f * f = f ^ 2 := (sq f).symm
  rw [bilinearCarreDuChamp_apply, hsq]
  ring

end ProbabilityTheory

end BilinearCarreDuChamp

section DifferenceGenerator

open MeasureTheory
open scoped ProbabilityTheory

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

/-- For a transition kernel $\kappa$ on $E$ and a real-valued observable $f : E \to \mathbb{R}$,
the discrete-time difference generator at $x \in E$ is
$(\mathcal{L}_\kappa f)(x) = (P_\kappa f)(x) - f(x) = \int_E f(y)\,\kappa(x, \mathrm{d}y) - f(x)$.
-/
noncomputable def markovDiffGenerator (κ : Kernel E E) (f : E → ℝ) (x : E) : ℝ :=
  markovStepOp κ f x - f x

/-- Definitional equality for `ProbabilityTheory.markovDiffGenerator`. -/
lemma markovDiffGenerator_def (κ : Kernel E E) (f : E → ℝ) :
    markovDiffGenerator κ f = fun x ↦ markovStepOp κ f x - f x :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.markovDiffGenerator`. -/
@[simp, grind =]
lemma markovDiffGenerator_apply (κ : Kernel E E) (f : E → ℝ) (x : E) :
    markovDiffGenerator κ f x = markovStepOp κ f x - f x :=
  rfl

/-- Applying `ProbabilityTheory.markovDiffGenerator` to the zero observable yields $0$. -/
lemma markovDiffGenerator_zero (κ : Kernel E E) (x : E) :
    markovDiffGenerator κ 0 x = 0 := by
  simp [markovDiffGenerator_apply]

/-- For a Markov kernel $\kappa$, `ProbabilityTheory.markovDiffGenerator` annihilates constant
observables. -/
lemma markovDiffGenerator_const (κ : Kernel E E) [IsMarkovKernel κ] (c : ℝ) (x : E) :
    markovDiffGenerator κ (fun _ ↦ c) x = 0 := by
  rw [markovDiffGenerator_apply, markovStepOp_const, sub_self]

/-- The difference generator of the identity kernel `Kernel.id` vanishes on measurable
observables. -/
lemma markovDiffGenerator_id (f : E → ℝ) (x : E) (hf : Measurable f) :
    markovDiffGenerator Kernel.id f x = 0 := by
  rw [markovDiffGenerator_apply, markovStepOp_id f x hf, sub_self]

/-- For a Markov transition kernel $\kappa$ and a $\kappa(x, \cdot)$-integrable observable $f$,
$(\mathcal{L}_\kappa f)(x) = \int_E (f(y) - f(x))\,\kappa(x, \mathrm{d}y)$. -/
lemma markovDiffGenerator_eq_integral_sub (κ : Kernel E E) [IsMarkovKernel κ]
    {f : E → ℝ} {x : E} (hf : Integrable f (κ x)) :
    markovDiffGenerator κ f x = ∫ y, (f y - f x) ∂(κ x) := by
  rw [markovDiffGenerator_apply, markovStepOp_apply, integral_sub hf (integrable_const (f x)),
    integral_const, probReal_univ, one_smul]

/-- Additivity of `ProbabilityTheory.markovDiffGenerator` on $\kappa(x, \cdot)$-integrable
observables. -/
lemma markovDiffGenerator_add (κ : Kernel E E) {f g : E → ℝ} {x : E}
    (hf : Integrable f (κ x)) (hg : Integrable g (κ x)) :
    markovDiffGenerator κ (f + g) x =
      markovDiffGenerator κ f x + markovDiffGenerator κ g x := by
  rw [markovDiffGenerator_apply, markovStepOp_add κ hf hg, Pi.add_apply,
    markovDiffGenerator_apply, markovDiffGenerator_apply]
  ring

/-- Subtractivity of `ProbabilityTheory.markovDiffGenerator` on $\kappa(x, \cdot)$-integrable
observables. -/
lemma markovDiffGenerator_sub (κ : Kernel E E) {f g : E → ℝ} {x : E}
    (hf : Integrable f (κ x)) (hg : Integrable g (κ x)) :
    markovDiffGenerator κ (f - g) x =
      markovDiffGenerator κ f x - markovDiffGenerator κ g x := by
  rw [markovDiffGenerator_apply, markovStepOp_sub κ hf hg, Pi.sub_apply,
    markovDiffGenerator_apply, markovDiffGenerator_apply]
  ring

/-- Homogeneity of `ProbabilityTheory.markovDiffGenerator` under left scalar multiplication. -/
lemma markovDiffGenerator_const_mul (κ : Kernel E E) (c : ℝ) (f : E → ℝ) (x : E) :
    markovDiffGenerator κ (fun y ↦ c * f y) x = c * markovDiffGenerator κ f x := by
  rw [markovDiffGenerator_apply, markovStepOp_const_mul, markovDiffGenerator_apply]
  ring

/-- Scalar homogeneity of `ProbabilityTheory.markovDiffGenerator`. -/
lemma markovDiffGenerator_smul (κ : Kernel E E) (c : ℝ) (f : E → ℝ) (x : E) :
    markovDiffGenerator κ (c • f) x = c * markovDiffGenerator κ f x :=
  markovDiffGenerator_const_mul κ c f x

/-- Negation equivariance of `ProbabilityTheory.markovDiffGenerator`. -/
lemma markovDiffGenerator_neg (κ : Kernel E E) (f : E → ℝ) (x : E) :
    markovDiffGenerator κ (-f) x = -markovDiffGenerator κ f x := by
  rw [markovDiffGenerator_apply, markovStepOp_neg, Pi.neg_apply, markovDiffGenerator_apply]
  ring

/-- Finite-sum linearity of `ProbabilityTheory.markovDiffGenerator` on $\kappa(x, \cdot)$-integrable
observables. -/
lemma markovDiffGenerator_finset_sum {ι : Type*} (κ : Kernel E E) (s : Finset ι)
    {f : ι → E → ℝ} {x : E} (hf : ∀ i ∈ s, Integrable (f i) (κ x)) :
    markovDiffGenerator κ (fun y ↦ ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, markovDiffGenerator κ (f i) x := by
  rw [markovDiffGenerator_apply, markovStepOp_finset_sum κ s hf, ← Finset.sum_sub_distrib]
  rfl

/-- For a Markov transition kernel $\kappa$ on $E$, the discrete-time difference generator
preserves bounded measurability. -/
lemma isBoundedMeasurable_markovDiffGenerator (κ : Kernel E E) [IsMarkovKernel κ]
    {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    IsBoundedMeasurable (markovDiffGenerator κ f) :=
  (isBoundedMeasurable_markovStepOp κ hf).sub hf

end ProbabilityTheory

end DifferenceGenerator

section CarreDuChamp

open MeasureTheory
open scoped ProbabilityTheory

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

/-- For a transition kernel $\kappa$ on $E$ and observables $f, g : E \to \mathbb{R}$, the
bilinear carré du champ operator associated with `ProbabilityTheory.markovDiffGenerator` at
$x \in E$ is $\Gamma_\kappa(f, g)(x) =
\frac{1}{2}(\mathcal{L}_\kappa(fg)(x) - f(x)\mathcal{L}_\kappa g(x) - g(x)\mathcal{L}_\kappa f(x))$.
-/
noncomputable def markovCarreDuChamp (κ : Kernel E E) (f g : E → ℝ) (x : E) : ℝ :=
  (1 / 2 : ℝ) * (markovDiffGenerator κ (f * g) x - f x * markovDiffGenerator κ g x -
    g x * markovDiffGenerator κ f x)

/-- Definitional equality for `ProbabilityTheory.markovCarreDuChamp`. -/
lemma markovCarreDuChamp_def (κ : Kernel E E) (f g : E → ℝ) :
    markovCarreDuChamp κ f g =
      fun x ↦ (1 / 2 : ℝ) * (markovDiffGenerator κ (f * g) x - f x * markovDiffGenerator κ g x -
        g x * markovDiffGenerator κ f x) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.markovCarreDuChamp`. -/
@[simp, grind =]
lemma markovCarreDuChamp_apply (κ : Kernel E E) (f g : E → ℝ) (x : E) :
    markovCarreDuChamp κ f g x =
      (1 / 2 : ℝ) * (markovDiffGenerator κ (f * g) x - f x * markovDiffGenerator κ g x -
        g x * markovDiffGenerator κ f x) :=
  rfl

/-- `ProbabilityTheory.markovCarreDuChamp` coincides with
`ProbabilityTheory.bilinearCarreDuChamp` applied to `ProbabilityTheory.markovDiffGenerator`. -/
lemma markovCarreDuChamp_eq_bilinearCarreDuChamp (κ : Kernel E E) (f g : E → ℝ) (x : E) :
    markovCarreDuChamp κ f g x = bilinearCarreDuChamp (markovDiffGenerator κ) f g x := by
  rw [markovCarreDuChamp_apply, bilinearCarreDuChamp_apply]

/-- `ProbabilityTheory.markovCarreDuChamp` vanishes when its first observable is $0$. -/
lemma markovCarreDuChamp_zero_left (κ : Kernel E E) (g : E → ℝ) (x : E) :
    markovCarreDuChamp κ 0 g x = 0 := by
  simp [markovCarreDuChamp_apply]

/-- `ProbabilityTheory.markovCarreDuChamp` vanishes when its second observable is $0$. -/
lemma markovCarreDuChamp_zero_right (κ : Kernel E E) (f : E → ℝ) (x : E) :
    markovCarreDuChamp κ f 0 x = 0 := by
  simp [markovCarreDuChamp_apply]

/-- Symmetry of `ProbabilityTheory.markovCarreDuChamp` in its two observable arguments. -/
lemma markovCarreDuChamp_symm (κ : Kernel E E) (f g : E → ℝ) (x : E) :
    markovCarreDuChamp κ f g x = markovCarreDuChamp κ g f x :=
  bilinearCarreDuChamp_symm (markovDiffGenerator κ) f g x

/-- For a Markov kernel $\kappa$, `ProbabilityTheory.markovCarreDuChamp` vanishes when its first
observable is constant. -/
lemma markovCarreDuChamp_const_left (κ : Kernel E E) [IsMarkovKernel κ] (c : ℝ) (g : E → ℝ)
    (x : E) :
    markovCarreDuChamp κ (fun _ ↦ c) g x = 0 := by
  have hmul : ((fun _ : E ↦ c) * g) = fun y ↦ c * g y := rfl
  rw [markovCarreDuChamp_apply, hmul, markovDiffGenerator_const_mul, markovDiffGenerator_const]
  ring

/-- For a Markov kernel $\kappa$, `ProbabilityTheory.markovCarreDuChamp` vanishes when its second
observable is constant. -/
lemma markovCarreDuChamp_const_right (κ : Kernel E E) [IsMarkovKernel κ] (f : E → ℝ) (c : ℝ)
    (x : E) :
    markovCarreDuChamp κ f (fun _ ↦ c) x = 0 := by
  rw [markovCarreDuChamp_symm, markovCarreDuChamp_const_left]

/-- Scalar homogeneity of `ProbabilityTheory.markovCarreDuChamp` in its first observable. -/
lemma markovCarreDuChamp_smul_left (κ : Kernel E E) (c : ℝ) (f g : E → ℝ) (x : E) :
    markovCarreDuChamp κ (c • f) g x = c * markovCarreDuChamp κ f g x := by
  have hmul : (c • f) * g = c • (f * g) := smul_mul_assoc c f g
  rw [markovCarreDuChamp_apply, hmul, markovDiffGenerator_smul, markovDiffGenerator_smul,
    Pi.smul_apply, smul_eq_mul, markovCarreDuChamp_apply]
  ring

/-- Scalar homogeneity of `ProbabilityTheory.markovCarreDuChamp` in its second observable. -/
lemma markovCarreDuChamp_smul_right (κ : Kernel E E) (c : ℝ) (f g : E → ℝ) (x : E) :
    markovCarreDuChamp κ f (c • g) x = c * markovCarreDuChamp κ f g x := by
  rw [markovCarreDuChamp_symm, markovCarreDuChamp_smul_left, markovCarreDuChamp_symm]

/-- Negation equivariance of `ProbabilityTheory.markovCarreDuChamp` in its first observable. -/
lemma markovCarreDuChamp_neg_left (κ : Kernel E E) (f g : E → ℝ) (x : E) :
    markovCarreDuChamp κ (-f) g x = -markovCarreDuChamp κ f g x := by
  simpa [neg_one_smul] using markovCarreDuChamp_smul_left κ (-1) f g x

/-- Negation equivariance of `ProbabilityTheory.markovCarreDuChamp` in its second observable. -/
lemma markovCarreDuChamp_neg_right (κ : Kernel E E) (f g : E → ℝ) (x : E) :
    markovCarreDuChamp κ f (-g) x = -markovCarreDuChamp κ f g x := by
  simpa [neg_one_smul] using markovCarreDuChamp_smul_right κ (-1) f g x

/-- Additivity of `ProbabilityTheory.markovCarreDuChamp` in its first observable for a Markov
kernel and bounded measurable observables. -/
lemma markovCarreDuChamp_add_left (κ : Kernel E E) [IsMarkovKernel κ]
    {f₁ f₂ g : E → ℝ} (hf₁ : IsBoundedMeasurable f₁) (hf₂ : IsBoundedMeasurable f₂)
    (hg : IsBoundedMeasurable g) (x : E) :
    markovCarreDuChamp κ (f₁ + f₂) g x =
      markovCarreDuChamp κ f₁ g x + markovCarreDuChamp κ f₂ g x := by
  have hmul : (f₁ + f₂) * g = f₁ * g + f₂ * g := add_mul f₁ f₂ g
  have hf₁g : Integrable (f₁ * g) (κ x) := (hf₁.mul hg).integrable_finite
  have hf₂g : Integrable (f₂ * g) (κ x) := (hf₂.mul hg).integrable_finite
  rw [markovCarreDuChamp_apply, hmul, markovDiffGenerator_add κ hf₁g hf₂g,
    markovDiffGenerator_add κ hf₁.integrable_finite hf₂.integrable_finite,
    Pi.add_apply, markovCarreDuChamp_apply, markovCarreDuChamp_apply]
  ring

/-- Additivity of `ProbabilityTheory.markovCarreDuChamp` in its second observable for a Markov
kernel and bounded measurable observables. -/
lemma markovCarreDuChamp_add_right (κ : Kernel E E) [IsMarkovKernel κ]
    {f g₁ g₂ : E → ℝ} (hf : IsBoundedMeasurable f) (hg₁ : IsBoundedMeasurable g₁)
    (hg₂ : IsBoundedMeasurable g₂) (x : E) :
    markovCarreDuChamp κ f (g₁ + g₂) x =
      markovCarreDuChamp κ f g₁ x + markovCarreDuChamp κ f g₂ x := by
  rw [markovCarreDuChamp_symm, markovCarreDuChamp_add_left κ hg₁ hg₂ hf x,
    markovCarreDuChamp_symm κ g₁ f x, markovCarreDuChamp_symm κ g₂ f x]

/-- Subtractivity of `ProbabilityTheory.markovCarreDuChamp` in its first observable for a Markov
kernel and bounded measurable observables. -/
lemma markovCarreDuChamp_sub_left (κ : Kernel E E) [IsMarkovKernel κ]
    {f₁ f₂ g : E → ℝ} (hf₁ : IsBoundedMeasurable f₁) (hf₂ : IsBoundedMeasurable f₂)
    (hg : IsBoundedMeasurable g) (x : E) :
    markovCarreDuChamp κ (f₁ - f₂) g x =
      markovCarreDuChamp κ f₁ g x - markovCarreDuChamp κ f₂ g x := by
  rw [sub_eq_add_neg, markovCarreDuChamp_add_left κ hf₁ hf₂.neg hg x,
    markovCarreDuChamp_neg_left, sub_eq_add_neg]

/-- Subtractivity of `ProbabilityTheory.markovCarreDuChamp` in its second observable for a Markov
kernel and bounded measurable observables. -/
lemma markovCarreDuChamp_sub_right (κ : Kernel E E) [IsMarkovKernel κ]
    {f g₁ g₂ : E → ℝ} (hf : IsBoundedMeasurable f) (hg₁ : IsBoundedMeasurable g₁)
    (hg₂ : IsBoundedMeasurable g₂) (x : E) :
    markovCarreDuChamp κ f (g₁ - g₂) x =
      markovCarreDuChamp κ f g₁ x - markovCarreDuChamp κ f g₂ x := by
  rw [sub_eq_add_neg, markovCarreDuChamp_add_right κ hf hg₁ hg₂.neg x,
    markovCarreDuChamp_neg_right, sub_eq_add_neg]

/-- Diagonal formula $\Gamma_\kappa(f, f)(x) =
\frac{1}{2}(\mathcal{L}_\kappa(f^2)(x) - 2 f(x)\,\mathcal{L}_\kappa f(x))$. -/
lemma markovCarreDuChamp_self_eq (κ : Kernel E E) (f : E → ℝ) (x : E) :
    markovCarreDuChamp κ f f x =
      (1 / 2 : ℝ) * (markovDiffGenerator κ (f ^ 2) x - 2 * f x * markovDiffGenerator κ f x) :=
  bilinearCarreDuChamp_self_eq (markovDiffGenerator κ) f x

/-- For a Markov transition kernel $\kappa$ on $E$, the bilinear carré du champ maps pairs of
bounded measurable observables to bounded measurable observables. -/
lemma isBoundedMeasurable_markovCarreDuChamp (κ : Kernel E E) [IsMarkovKernel κ]
    {f g : E → ℝ} (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    IsBoundedMeasurable (markovCarreDuChamp κ f g) := by
  have h1 := isBoundedMeasurable_markovDiffGenerator κ (hf.mul hg)
  have h2 := hf.mul (isBoundedMeasurable_markovDiffGenerator κ hg)
  have h3 := hg.mul (isBoundedMeasurable_markovDiffGenerator κ hf)
  exact ((h1.sub h2).sub h3).smul (1 / 2 : ℝ)

/-- Integral representation of the bilinear carré du champ of a Markov transition kernel:
$2 \Gamma_\kappa(f, g)(x) = \int_E (f(y) - f(x))(g(y) - g(x))\,\kappa(x, \mathrm{d}y)$. -/
theorem two_mul_markovCarreDuChamp_eq_integral (κ : Kernel E E) [IsMarkovKernel κ]
    {f g : E → ℝ} {x : E} (hf : Integrable f (κ x)) (hg : Integrable g (κ x))
    (hfg : Integrable (fun y ↦ f y * g y) (κ x)) :
    2 * markovCarreDuChamp κ f g x = ∫ y, (f y - f x) * (g y - g x) ∂(κ x) := by
  have hpt : (fun y ↦ (f y - f x) * (g y - g x)) =
      fun y ↦ ((f y * g y - f x * g y) - (g x * f y - f x * g x)) := by
    ext y
    ring
  have hint1 : Integrable (fun y ↦ f y * g y - f x * g y) (κ x) :=
    hfg.sub (hg.const_mul (f x))
  have hint2 : Integrable (fun y ↦ g x * f y - f x * g x) (κ x) :=
    (hf.const_mul (g x)).sub (integrable_const (f x * g x))
  rw [hpt, integral_sub hint1 hint2,
    integral_sub hfg (hg.const_mul (f x)),
    integral_sub (hf.const_mul (g x)) (integrable_const (f x * g x)),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
    markovCarreDuChamp_apply, markovDiffGenerator_apply, markovDiffGenerator_apply,
    markovDiffGenerator_apply, markovStepOp_apply, markovStepOp_apply, markovStepOp_apply,
    Pi.mul_apply]
  have hmul : ∫ y, (f * g) y ∂(κ x) = ∫ y, f y * g y ∂(κ x) := rfl
  rw [hmul]
  ring

/-- Diagonal transition-square integral representation of the carré du champ: if $f$ and $f^2$
are $\kappa(x, \cdot)$-integrable, then
$2 \Gamma_\kappa(f, f)(x) = \int_E (f(y) - f(x))^2\,\kappa(x, \mathrm{d}y)$. -/
lemma two_mul_markovCarreDuChamp_self_eq_integral_sq (κ : Kernel E E) [IsMarkovKernel κ]
    {f : E → ℝ} {x : E} (hf : Integrable f (κ x)) (hf2 : Integrable (fun y ↦ (f y) ^ 2) (κ x)) :
    2 * markovCarreDuChamp κ f f x = ∫ y, (f y - f x) ^ 2 ∂(κ x) := by
  have hfg : Integrable (fun y ↦ f y * f y) (κ x) := by simpa [sq] using hf2
  rw [two_mul_markovCarreDuChamp_eq_integral κ hf hf hfg]
  exact integral_congr_ae (ae_of_all _ fun y ↦ (sq (f y - f x)).symm)

/-- Algebraic expansion of $2\Gamma_\kappa(f, f)(x)$ in terms of `ProbabilityTheory.markovStepOp`:
$2\Gamma_\kappa(f, f)(x) = (P_\kappa(f^2))(x) - 2 f(x)(P_\kappa f)(x) + f(x)^2$. -/
lemma two_mul_markovCarreDuChamp_self_eq_step (κ : Kernel E E) (f : E → ℝ) (x : E) :
    2 * markovCarreDuChamp κ f f x =
      markovStepOp κ (f ^ 2) x - 2 * f x * markovStepOp κ f x + (f x) ^ 2 := by
  rw [markovCarreDuChamp_self_eq, markovDiffGenerator_apply, markovDiffGenerator_apply,
    Pi.pow_apply]
  ring

/-- Non-negativity of the diagonal carré du champ of a Markov transition kernel: if $f$ and $f^2$
are $\kappa(x, \cdot)$-integrable, then $0 \le \Gamma_\kappa(f, f)(x)$. -/
lemma markovCarreDuChamp_self_nonneg (κ : Kernel E E) [IsMarkovKernel κ]
    {f : E → ℝ} {x : E} (hf : Integrable f (κ x)) (hf2 : Integrable (fun y ↦ (f y) ^ 2) (κ x)) :
    0 ≤ markovCarreDuChamp κ f f x := by
  have h2 := two_mul_markovCarreDuChamp_self_eq_integral_sq κ hf hf2
  have hnn : 0 ≤ ∫ y, (f y - f x) ^ 2 ∂(κ x) := integral_nonneg fun y ↦ sq_nonneg _
  linarith

end ProbabilityTheory

end CarreDuChamp

section IteratedCarreDuChamp

open MeasureTheory
open scoped ProbabilityTheory

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

/-- For a transition kernel $\kappa$ on $E$ and observables $f, g : E \to \mathbb{R}$, the
iterated carré du champ operator at $x \in E$ is
$\Gamma_{2,\kappa}(f, g)(x) = \frac{1}{2}(\mathcal{L}_\kappa(\Gamma_\kappa(f, g))(x) -
\Gamma_\kappa(\mathcal{L}_\kappa f, g)(x) - \Gamma_\kappa(f, \mathcal{L}_\kappa g)(x))$. -/
noncomputable def markovCarreDuChampIter (κ : Kernel E E) (f g : E → ℝ) (x : E) : ℝ :=
  (1 / 2 : ℝ) * (markovDiffGenerator κ (markovCarreDuChamp κ f g) x -
    markovCarreDuChamp κ (markovDiffGenerator κ f) g x -
    markovCarreDuChamp κ f (markovDiffGenerator κ g) x)

/-- Definitional equality for `ProbabilityTheory.markovCarreDuChampIter`. -/
lemma markovCarreDuChampIter_def (κ : Kernel E E) (f g : E → ℝ) :
    markovCarreDuChampIter κ f g =
      fun x ↦ (1 / 2 : ℝ) * (markovDiffGenerator κ (markovCarreDuChamp κ f g) x -
        markovCarreDuChamp κ (markovDiffGenerator κ f) g x -
        markovCarreDuChamp κ f (markovDiffGenerator κ g) x) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.markovCarreDuChampIter`. -/
@[simp, grind =]
lemma markovCarreDuChampIter_apply (κ : Kernel E E) (f g : E → ℝ) (x : E) :
    markovCarreDuChampIter κ f g x =
      (1 / 2 : ℝ) * (markovDiffGenerator κ (markovCarreDuChamp κ f g) x -
        markovCarreDuChamp κ (markovDiffGenerator κ f) g x -
        markovCarreDuChamp κ f (markovDiffGenerator κ g) x) :=
  rfl

/-- `ProbabilityTheory.markovCarreDuChampIter` vanishes when its first observable is $0$. -/
lemma markovCarreDuChampIter_zero_left (κ : Kernel E E) (g : E → ℝ) (x : E) :
    markovCarreDuChampIter κ 0 g x = 0 := by
  have h0 : markovCarreDuChamp κ 0 g = 0 := by ext y; exact markovCarreDuChamp_zero_left κ g y
  have hL0 : markovDiffGenerator κ (0 : E → ℝ) = 0 := by ext y; exact markovDiffGenerator_zero κ y
  rw [markovCarreDuChampIter_apply, h0, markovDiffGenerator_zero, hL0,
    markovCarreDuChamp_zero_left, markovCarreDuChamp_zero_left]
  ring

/-- `ProbabilityTheory.markovCarreDuChampIter` vanishes when its second observable is $0$. -/
lemma markovCarreDuChampIter_zero_right (κ : Kernel E E) (f : E → ℝ) (x : E) :
    markovCarreDuChampIter κ f 0 x = 0 := by
  have h0 : markovCarreDuChamp κ f 0 = 0 := by ext y; exact markovCarreDuChamp_zero_right κ f y
  have hL0 : markovDiffGenerator κ (0 : E → ℝ) = 0 := by ext y; exact markovDiffGenerator_zero κ y
  rw [markovCarreDuChampIter_apply, h0, markovDiffGenerator_zero, hL0,
    markovCarreDuChamp_zero_right, markovCarreDuChamp_zero_right]
  ring

/-- Symmetry of `ProbabilityTheory.markovCarreDuChampIter` in its two observable arguments. -/
lemma markovCarreDuChampIter_symm (κ : Kernel E E) (f g : E → ℝ) (x : E) :
    markovCarreDuChampIter κ f g x = markovCarreDuChampIter κ g f x := by
  have hfg : markovCarreDuChamp κ f g = markovCarreDuChamp κ g f := by
    ext y; exact markovCarreDuChamp_symm κ f g y
  rw [markovCarreDuChampIter_apply, markovCarreDuChampIter_apply, hfg,
    markovCarreDuChamp_symm κ (markovDiffGenerator κ f) g x,
    markovCarreDuChamp_symm κ f (markovDiffGenerator κ g) x]
  ring

/-- For a Markov kernel $\kappa$, `ProbabilityTheory.markovCarreDuChampIter` vanishes when its first
observable is constant. -/
lemma markovCarreDuChampIter_const_left (κ : Kernel E E) [IsMarkovKernel κ] (c : ℝ) (g : E → ℝ)
    (x : E) :
    markovCarreDuChampIter κ (fun _ ↦ c) g x = 0 := by
  have hΓc : markovCarreDuChamp κ (fun _ ↦ c) g = 0 := by
    ext y; exact markovCarreDuChamp_const_left κ c g y
  have hLc : markovDiffGenerator κ (fun _ : E ↦ c) = 0 := by
    ext y; exact markovDiffGenerator_const κ c y
  rw [markovCarreDuChampIter_apply, hΓc, markovDiffGenerator_zero, hLc,
    markovCarreDuChamp_zero_left, markovCarreDuChamp_const_left]
  ring

/-- For a Markov kernel $\kappa$, `ProbabilityTheory.markovCarreDuChampIter` vanishes when its
second observable is constant. -/
lemma markovCarreDuChampIter_const_right (κ : Kernel E E) [IsMarkovKernel κ] (f : E → ℝ) (c : ℝ)
    (x : E) :
    markovCarreDuChampIter κ f (fun _ ↦ c) x = 0 := by
  rw [markovCarreDuChampIter_symm, markovCarreDuChampIter_const_left]

/-- Scalar homogeneity of `ProbabilityTheory.markovCarreDuChampIter` in its first observable. -/
lemma markovCarreDuChampIter_smul_left (κ : Kernel E E) (c : ℝ) (f g : E → ℝ) (x : E) :
    markovCarreDuChampIter κ (c • f) g x = c * markovCarreDuChampIter κ f g x := by
  have hΓ : markovCarreDuChamp κ (c • f) g = c • markovCarreDuChamp κ f g := by
    ext y; exact markovCarreDuChamp_smul_left κ c f g y
  have hL : markovDiffGenerator κ (c • f) = c • markovDiffGenerator κ f := by
    ext y; exact markovDiffGenerator_smul κ c f y
  rw [markovCarreDuChampIter_apply, hΓ, hL, markovDiffGenerator_smul,
    markovCarreDuChamp_smul_left, markovCarreDuChamp_smul_left, markovCarreDuChampIter_apply]
  ring

/-- Scalar homogeneity of `ProbabilityTheory.markovCarreDuChampIter` in its second observable. -/
lemma markovCarreDuChampIter_smul_right (κ : Kernel E E) (c : ℝ) (f g : E → ℝ) (x : E) :
    markovCarreDuChampIter κ f (c • g) x = c * markovCarreDuChampIter κ f g x := by
  rw [markovCarreDuChampIter_symm, markovCarreDuChampIter_smul_left, markovCarreDuChampIter_symm]

/-- Negation equivariance of `ProbabilityTheory.markovCarreDuChampIter` in its first observable. -/
lemma markovCarreDuChampIter_neg_left (κ : Kernel E E) (f g : E → ℝ) (x : E) :
    markovCarreDuChampIter κ (-f) g x = -markovCarreDuChampIter κ f g x := by
  simpa [neg_one_smul] using markovCarreDuChampIter_smul_left κ (-1) f g x

/-- Negation equivariance of `ProbabilityTheory.markovCarreDuChampIter` in its second observable. -/
lemma markovCarreDuChampIter_neg_right (κ : Kernel E E) (f g : E → ℝ) (x : E) :
    markovCarreDuChampIter κ f (-g) x = -markovCarreDuChampIter κ f g x := by
  simpa [neg_one_smul] using markovCarreDuChampIter_smul_right κ (-1) f g x

/-- Additivity of `ProbabilityTheory.markovCarreDuChampIter` in its first observable for a Markov
kernel and bounded measurable observables. -/
lemma markovCarreDuChampIter_add_left (κ : Kernel E E) [IsMarkovKernel κ]
    {f₁ f₂ g : E → ℝ} (hf₁ : IsBoundedMeasurable f₁) (hf₂ : IsBoundedMeasurable f₂)
    (hg : IsBoundedMeasurable g) (x : E) :
    markovCarreDuChampIter κ (f₁ + f₂) g x =
      markovCarreDuChampIter κ f₁ g x + markovCarreDuChampIter κ f₂ g x := by
  have hΓ : markovCarreDuChamp κ (f₁ + f₂) g =
      markovCarreDuChamp κ f₁ g + markovCarreDuChamp κ f₂ g := by
    ext y; exact markovCarreDuChamp_add_left κ hf₁ hf₂ hg y
  have hL : markovDiffGenerator κ (f₁ + f₂) =
      markovDiffGenerator κ f₁ + markovDiffGenerator κ f₂ := by
    ext y; exact markovDiffGenerator_add κ hf₁.integrable_finite hf₂.integrable_finite
  rw [markovCarreDuChampIter_apply, hΓ, hL,
    markovDiffGenerator_add κ (isBoundedMeasurable_markovCarreDuChamp κ hf₁ hg).integrable_finite
      (isBoundedMeasurable_markovCarreDuChamp κ hf₂ hg).integrable_finite,
    markovCarreDuChamp_add_left κ (isBoundedMeasurable_markovDiffGenerator κ hf₁)
      (isBoundedMeasurable_markovDiffGenerator κ hf₂) hg x,
    markovCarreDuChamp_add_left κ hf₁ hf₂ (isBoundedMeasurable_markovDiffGenerator κ hg) x,
    markovCarreDuChampIter_apply, markovCarreDuChampIter_apply]
  ring

/-- Additivity of `ProbabilityTheory.markovCarreDuChampIter` in its second observable for a Markov
kernel and bounded measurable observables. -/
lemma markovCarreDuChampIter_add_right (κ : Kernel E E) [IsMarkovKernel κ]
    {f g₁ g₂ : E → ℝ} (hf : IsBoundedMeasurable f) (hg₁ : IsBoundedMeasurable g₁)
    (hg₂ : IsBoundedMeasurable g₂) (x : E) :
    markovCarreDuChampIter κ f (g₁ + g₂) x =
      markovCarreDuChampIter κ f g₁ x + markovCarreDuChampIter κ f g₂ x := by
  rw [markovCarreDuChampIter_symm, markovCarreDuChampIter_add_left κ hg₁ hg₂ hf x,
    markovCarreDuChampIter_symm κ g₁ f x, markovCarreDuChampIter_symm κ g₂ f x]

/-- Subtractivity of `ProbabilityTheory.markovCarreDuChampIter` in its first observable for a
Markov kernel and bounded measurable observables. -/
lemma markovCarreDuChampIter_sub_left (κ : Kernel E E) [IsMarkovKernel κ]
    {f₁ f₂ g : E → ℝ} (hf₁ : IsBoundedMeasurable f₁) (hf₂ : IsBoundedMeasurable f₂)
    (hg : IsBoundedMeasurable g) (x : E) :
    markovCarreDuChampIter κ (f₁ - f₂) g x =
      markovCarreDuChampIter κ f₁ g x - markovCarreDuChampIter κ f₂ g x := by
  rw [sub_eq_add_neg, markovCarreDuChampIter_add_left κ hf₁ hf₂.neg hg x,
    markovCarreDuChampIter_neg_left, sub_eq_add_neg]

/-- Subtractivity of `ProbabilityTheory.markovCarreDuChampIter` in its second observable for a
Markov kernel and bounded measurable observables. -/
lemma markovCarreDuChampIter_sub_right (κ : Kernel E E) [IsMarkovKernel κ]
    {f g₁ g₂ : E → ℝ} (hf : IsBoundedMeasurable f) (hg₁ : IsBoundedMeasurable g₁)
    (hg₂ : IsBoundedMeasurable g₂) (x : E) :
    markovCarreDuChampIter κ f (g₁ - g₂) x =
      markovCarreDuChampIter κ f g₁ x - markovCarreDuChampIter κ f g₂ x := by
  rw [sub_eq_add_neg, markovCarreDuChampIter_add_right κ hf hg₁ hg₂.neg x,
    markovCarreDuChampIter_neg_right, sub_eq_add_neg]

/-- Diagonal formula $\Gamma_{2,\kappa}(f, f)(x) =
\frac{1}{2}\mathcal{L}_\kappa(\Gamma_\kappa(f, f))(x) -
\Gamma_\kappa(f, \mathcal{L}_\kappa f)(x)$. -/
lemma markovCarreDuChampIter_self_eq (κ : Kernel E E) (f : E → ℝ) (x : E) :
    markovCarreDuChampIter κ f f x =
      (1 / 2 : ℝ) * markovDiffGenerator κ (markovCarreDuChamp κ f f) x -
        markovCarreDuChamp κ f (markovDiffGenerator κ f) x := by
  rw [markovCarreDuChampIter_apply, markovCarreDuChamp_symm κ (markovDiffGenerator κ f) f x]
  ring

/-- For a Markov transition kernel $\kappa$ on $E$, the iterated carré du champ maps pairs of
bounded measurable observables to bounded measurable observables. -/
lemma isBoundedMeasurable_markovCarreDuChampIter (κ : Kernel E E) [IsMarkovKernel κ]
    {f g : E → ℝ} (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    IsBoundedMeasurable (markovCarreDuChampIter κ f g) := by
  have hΓ := isBoundedMeasurable_markovCarreDuChamp κ hf hg
  have hLf := isBoundedMeasurable_markovDiffGenerator κ hf
  have hLg := isBoundedMeasurable_markovDiffGenerator κ hg
  have h1 := isBoundedMeasurable_markovDiffGenerator κ hΓ
  have h2 := isBoundedMeasurable_markovCarreDuChamp κ hLf hg
  have h3 := isBoundedMeasurable_markovCarreDuChamp κ hf hLg
  exact ((h1.sub h2).sub h3).smul (1 / 2 : ℝ)

/-- Exact two-step integral representation of the diagonal iterated carré du champ: for a Markov
transition kernel $\kappa$ and bounded measurable $f : E \to \mathbb{R}$,
$4 \Gamma_{2,\kappa}(f, f)(x) = \int_E \bigl(\int_E (f(z) - 2 f(y) + f(x))^2\,
\kappa(y, \mathrm{d}z)\bigr)\,\kappa(x, \mathrm{d}y) -
2\bigl(\int_E f(y)^2\,\kappa(x, \mathrm{d}y) -
\bigl(\int_E f(y)\,\kappa(x, \mathrm{d}y)\bigr)^2\bigr)$. -/
theorem four_mul_markovCarreDuChampIter_self_eq_integral (κ : Kernel E E) [IsMarkovKernel κ]
    {f : E → ℝ} (hf : IsBoundedMeasurable f) (x : E) :
    4 * markovCarreDuChampIter κ f f x =
      (∫ y, (∫ z, (f z - 2 * f y + f x) ^ 2 ∂(κ y)) ∂(κ x)) -
        2 * ((∫ y, (f y) ^ 2 ∂(κ x)) - (∫ y, f y ∂(κ x)) ^ 2) := by
  let P : (E → ℝ) → E → ℝ := markovStepOp κ
  have hf2 : IsBoundedMeasurable (f ^ 2) := hf.pow 2
  have hPf : IsBoundedMeasurable (P f) := isBoundedMeasurable_markovStepOp κ hf
  have hPf2 : IsBoundedMeasurable (P (f ^ 2)) := isBoundedMeasurable_markovStepOp κ hf2
  have hfPf : IsBoundedMeasurable (fun u ↦ f u * P f u) := hf.mul hPf
  have h_int_f : ∀ u, Integrable f (κ u) := fun _ ↦ hf.integrable_finite
  have h_int_f2 : ∀ u, Integrable (fun v ↦ (f v) ^ 2) (κ u) := fun _ ↦ hf2.integrable_finite
  have h_int_Pf : ∀ u, Integrable (P f) (κ u) := fun _ ↦ hPf.integrable_finite
  have h_int_Pf2 : ∀ u, Integrable (P (f ^ 2)) (κ u) := fun _ ↦ hPf2.integrable_finite
  have h_int_fPf : ∀ u, Integrable (fun v ↦ f v * P f v) (κ u) := fun _ ↦ hfPf.integrable_finite
  have hinner : ∀ y : E,
      (∫ z, (f z - 2 * f y + f x) ^ 2 ∂(κ y)) =
        P (f ^ 2) y - 4 * (f y * P f y) + 2 * f x * P f y + 4 * (f y) ^ 2 -
          4 * f x * f y + (f x) ^ 2 := by
    intro y
    have hpt : (fun z ↦ (f z - 2 * f y + f x) ^ 2) =
        fun z ↦ (((f z) ^ 2 + (2 * f x - 4 * f y) * f z) +
          (4 * (f y) ^ 2 - 4 * f x * f y + (f x) ^ 2)) := by
      ext z; ring
    have hi1 : Integrable (fun z ↦ (f z) ^ 2 + (2 * f x - 4 * f y) * f z) (κ y) :=
      (h_int_f2 y).add ((h_int_f y).const_mul _)
    rw [hpt, integral_add hi1 (integrable_const _),
      integral_add (h_int_f2 y) ((h_int_f y).const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    have hsq : ∫ z, (f z) ^ 2 ∂(κ y) = P (f ^ 2) y := by
      dsimp only [P]
      simp_rw [markovStepOp_apply, Pi.pow_apply]
    have hf_step : ∫ z, f z ∂(κ y) = P f y := (markovStepOp_apply κ f y).symm
    rw [hsq, hf_step]
    ring
  have hI1 : (∫ y, (∫ z, (f z - 2 * f y + f x) ^ 2 ∂(κ y)) ∂(κ x)) =
      P (P (f ^ 2)) x - 4 * P (fun u ↦ f u * P f u) x + 2 * f x * P (P f) x +
        4 * P (f ^ 2) x - 4 * f x * P f x + (f x) ^ 2 := by
    have hpt : (fun y ↦ ∫ z, (f z - 2 * f y + f x) ^ 2 ∂(κ y)) =
        fun y ↦ (((P (f ^ 2) y - 4 * (f y * P f y)) + (2 * f x * P f y + 4 * (f y) ^ 2)) +
          (-4 * f x * f y + (f x) ^ 2)) := by
      ext y
      rw [hinner y]
      ring
    have ha1 : Integrable (fun y ↦ P (f ^ 2) y - 4 * (f y * P f y)) (κ x) :=
      (h_int_Pf2 x).sub ((h_int_fPf x).const_mul 4)
    have ha2 : Integrable (fun y ↦ 2 * f x * P f y + 4 * (f y) ^ 2) (κ x) :=
      ((h_int_Pf x).const_mul _).add ((h_int_f2 x).const_mul 4)
    have ha12 : Integrable
        (fun y ↦ (P (f ^ 2) y - 4 * (f y * P f y)) + (2 * f x * P f y + 4 * (f y) ^ 2)) (κ x) :=
      ha1.add ha2
    have ha3 : Integrable (fun y ↦ -4 * f x * f y + (f x) ^ 2) (κ x) :=
      ((h_int_f x).const_mul _).add (integrable_const _)
    rw [hpt, integral_add ha12 ha3, integral_add ha1 ha2,
      integral_sub (h_int_Pf2 x) ((h_int_fPf x).const_mul 4),
      integral_add ((h_int_Pf x).const_mul _) ((h_int_f2 x).const_mul 4),
      integral_add ((h_int_f x).const_mul _) (integrable_const _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul]
    have e1 : ∫ y, P (f ^ 2) y ∂(κ x) = P (P (f ^ 2)) x := (markovStepOp_apply κ _ x).symm
    have e2 : ∫ y, f y * P f y ∂(κ x) = P (fun u ↦ f u * P f u) x :=
      (markovStepOp_apply κ _ x).symm
    have e3 : ∫ y, P f y ∂(κ x) = P (P f) x := (markovStepOp_apply κ _ x).symm
    have e4 : ∫ y, (f y) ^ 2 ∂(κ x) = P (f ^ 2) x := by
      dsimp only [P]
      simp_rw [markovStepOp_apply, Pi.pow_apply]
    have e5 : ∫ y, f y ∂(κ x) = P f x := (markovStepOp_apply κ f x).symm
    rw [e1, e2, e3, e4, e5]
    ring
  have hΓ_eq : markovCarreDuChamp κ f f =
      fun y ↦ (1 / 2 : ℝ) * (P (f ^ 2) y - 2 * (f y * P f y) + (f y) ^ 2) := by
    ext y
    have h := two_mul_markovCarreDuChamp_self_eq_step κ f y
    dsimp only [P] at h ⊢
    linarith
  have hPΓ : P (markovCarreDuChamp κ f f) x =
      (1 / 2 : ℝ) * (P (P (f ^ 2)) x - 2 * P (fun u ↦ f u * P f u) x + P (f ^ 2) x) := by
    have hb1 : Integrable (fun y ↦ P (f ^ 2) y - 2 * (f y * P f y)) (κ x) :=
      (h_int_Pf2 x).sub ((h_int_fPf x).const_mul 2)
    dsimp only [P] at hb1 ⊢
    rw [hΓ_eq, markovStepOp_const_mul, markovStepOp_apply,
      integral_add hb1 (h_int_f2 x),
      integral_sub (h_int_Pf2 x) ((h_int_fPf x).const_mul 2), integral_const_mul]
    dsimp only [P]
    simp_rw [markovStepOp_apply, Pi.pow_apply]
  have hfLf_eq : f * markovDiffGenerator κ f = fun y ↦ f y * P f y - (f y) ^ 2 := by
    ext y
    rw [Pi.mul_apply, markovDiffGenerator_apply]
    dsimp only [P]
    ring
  have hPfLf : P (f * markovDiffGenerator κ f) x =
      P (fun u ↦ f u * P f u) x - P (f ^ 2) x := by
    dsimp only [P]
    rw [hfLf_eq, markovStepOp_apply, integral_sub (h_int_fPf x) (h_int_f2 x)]
    dsimp only [P]
    simp_rw [markovStepOp_apply, Pi.pow_apply]
  have hPLf : P (markovDiffGenerator κ f) x = P (P f) x - P f x := by
    dsimp only [P]
    rw [markovDiffGenerator_def, markovStepOp_apply, integral_sub (h_int_Pf x) (h_int_f x),
      ← markovStepOp_apply, ← markovStepOp_apply]
  have hΓx : markovCarreDuChamp κ f f x =
      (1 / 2 : ℝ) * (P (f ^ 2) x - 2 * (f x * P f x) + (f x) ^ 2) :=
    congrFun hΓ_eq x
  have hLf_x : markovDiffGenerator κ f x = P f x - f x := rfl
  have hfLf_x : (f * markovDiffGenerator κ f) x = f x * P f x - (f x) ^ 2 :=
    congrFun hfLf_eq x
  rw [markovCarreDuChampIter_self_eq, markovDiffGenerator_apply,
    markovCarreDuChamp_apply κ f (markovDiffGenerator κ f) x,
    markovDiffGenerator_apply, markovDiffGenerator_apply]
  dsimp only [P] at hPΓ hΓx hPfLf hfLf_x hPLf hLf_x hI1
  rw [hPΓ, hΓx, hPfLf, hfLf_x, hPLf, hLf_x, hI1]
  have he4 : ∫ y, (f y) ^ 2 ∂(κ x) = markovStepOp κ (f ^ 2) x := by
    simp_rw [markovStepOp_apply, Pi.pow_apply]
  have he5 : ∫ y, f y ∂(κ x) = markovStepOp κ f x := (markovStepOp_apply κ f x).symm
  rw [he4, he5]
  ring

end ProbabilityTheory

end IteratedCarreDuChamp

section CanonicalSymmetricBoolFlipWitness

open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

/-- For a flip weight $p \in \mathbb{R}$ (clamped into $[0, \infty]$ via `ENNReal.ofReal`), the
symmetric two-state transition kernel on `Bool` sends $b$ to $\neg b$ with weight $p$ and keeps $b$
unchanged with weight $1 - p$. For $p \in [0, 1]$,
`ProbabilityTheory.isMarkovKernel_boolFlipKernel` establishes that it is a Markov kernel. -/
noncomputable def boolFlipKernel (p : ℝ) : Kernel Bool Bool where
  toFun b := ENNReal.ofReal (1 - p) • Measure.dirac b + ENNReal.ofReal p • Measure.dirac (!b)
  measurable' := Measurable.of_discrete

/-- Definitional equality for `ProbabilityTheory.boolFlipKernel`. -/
lemma boolFlipKernel_def (p : ℝ) :
    (boolFlipKernel p : Bool → Measure Bool) =
      fun b ↦ ENNReal.ofReal (1 - p) • Measure.dirac b + ENNReal.ofReal p • Measure.dirac (!b) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.boolFlipKernel`. -/
@[simp, grind =]
lemma boolFlipKernel_apply (p : ℝ) (b : Bool) :
    boolFlipKernel p b =
      ENNReal.ofReal (1 - p) • Measure.dirac b + ENNReal.ofReal p • Measure.dirac (!b) :=
  rfl

/-- At flip weight $p = 0$, `ProbabilityTheory.boolFlipKernel` stays at $b$ with probability $1$.
-/
lemma boolFlipKernel_zero (b : Bool) :
    boolFlipKernel 0 b = Measure.dirac b := by
  simp [boolFlipKernel_apply]

/-- At flip weight $p = 1$, `ProbabilityTheory.boolFlipKernel` deterministically flips $b$ to
$\neg b$. -/
lemma boolFlipKernel_one (b : Bool) :
    boolFlipKernel 1 b = Measure.dirac (!b) := by
  simp [boolFlipKernel_apply]

/-- When $p \in [0, 1]$, `ProbabilityTheory.boolFlipKernel` $p$ is a Markov transition kernel on
`Bool`. -/
lemma isMarkovKernel_boolFlipKernel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsMarkovKernel (boolFlipKernel p) := by
  refine ⟨fun b ↦ ⟨?_⟩⟩
  rw [boolFlipKernel_apply, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, Pi.one_apply, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]

/-- Non-tautology witness: for $p = 2 \notin [0, 1]$, `ProbabilityTheory.boolFlipKernel` $2$ has
total mass $2$ on each row and is therefore not a Markov kernel. -/
theorem not_isMarkovKernel_boolFlipKernel_two : ¬ IsMarkovKernel (boolFlipKernel 2) := by
  intro h
  have hprob : IsProbabilityMeasure (boolFlipKernel 2 false) := h.isProbabilityMeasure false
  have huniv : boolFlipKernel 2 false Set.univ = 1 := hprob.measure_univ
  rw [boolFlipKernel_apply, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, Pi.one_apply, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ENNReal.ofReal_of_nonpos (by norm_num : (1 : ℝ) - 2 ≤ 0), zero_add,
    ENNReal.ofReal_ofNat] at huniv
  norm_num at huniv

/-- Single-step transition expectation of `ProbabilityTheory.boolFlipKernel` $p$ for $p \in [0, 1]$:
$(P_{\kappa_p} f)(b) = (1 - p) f(b) + p f(\neg b)$. -/
lemma markovStepOp_boolFlipKernel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → ℝ) (b : Bool) :
    markovStepOp (boolFlipKernel p) f b = (1 - p) * f b + p * f (!b) := by
  have hmeas : Measurable f := Measurable.of_discrete
  have hint_b : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac b) :=
    (integrable_dirac (a := b) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint_nb : Integrable f (ENNReal.ofReal p • Measure.dirac (!b)) :=
    (integrable_dirac (a := !b) (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [markovStepOp_apply, boolFlipKernel_apply, integral_add_measure hint_b hint_nb,
    integral_smul_measure, integral_smul_measure,
    integral_dirac' f b hmeas.stronglyMeasurable,
    integral_dirac' f (!b) hmeas.stronglyMeasurable,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), ENNReal.toReal_ofReal hp0,
    smul_eq_mul, smul_eq_mul]

/-- Difference generator of `ProbabilityTheory.boolFlipKernel` $p$ for $p \in [0, 1]$:
$(\mathcal{L}_{\kappa_p} f)(b) = p\,(f(\neg b) - f(b))$. -/
lemma markovDiffGenerator_boolFlipKernel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : Bool → ℝ) (b : Bool) :
    markovDiffGenerator (boolFlipKernel p) f b = p * (f (!b) - f b) := by
  rw [markovDiffGenerator_apply, markovStepOp_boolFlipKernel hp0 hp1]
  ring

/-- Diagonal carré du champ of `ProbabilityTheory.boolFlipKernel` $p$ for $p \in [0, 1]$:
$\Gamma_{\kappa_p}(f, f)(b) = \frac{p}{2}\,(f(\neg b) - f(b))^2$. -/
lemma markovCarreDuChamp_boolFlipKernel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : Bool → ℝ) (b : Bool) :
    markovCarreDuChamp (boolFlipKernel p) f f b = (p / 2) * (f (!b) - f b) ^ 2 := by
  have hstep := two_mul_markovCarreDuChamp_self_eq_step (boolFlipKernel p) f b
  rw [markovStepOp_boolFlipKernel hp0 hp1, markovStepOp_boolFlipKernel hp0 hp1,
    Pi.pow_apply, Pi.pow_apply] at hstep
  linarith

/-- Diagonal iterated carré du champ of `ProbabilityTheory.boolFlipKernel` $p$ for $p \in [0, 1]$:
$\Gamma_{2,\kappa_p}(f, f)(b) = p^2\,(f(\neg b) - f(b))^2$. -/
lemma markovCarreDuChampIter_boolFlipKernel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : Bool → ℝ) (b : Bool) :
    markovCarreDuChampIter (boolFlipKernel p) f f b = p ^ 2 * (f (!b) - f b) ^ 2 := by
  have hΓ_const : markovCarreDuChamp (boolFlipKernel p) f f =
      fun _ ↦ (p / 2) * (f true - f false) ^ 2 := by
    ext x
    rw [markovCarreDuChamp_boolFlipKernel hp0 hp1]
    cases x
    · rfl
    · simp only [Bool.not_true]
      ring
  have hL_eq : markovDiffGenerator (boolFlipKernel p) f = fun x ↦ p * (f (!x) - f x) := by
    ext x
    exact markovDiffGenerator_boolFlipKernel hp0 hp1 f x
  have : IsMarkovKernel (boolFlipKernel p) := isMarkovKernel_boolFlipKernel hp0 hp1
  rw [markovCarreDuChampIter_self_eq, hΓ_const, markovDiffGenerator_const, mul_zero, zero_sub,
    hL_eq, markovCarreDuChamp_apply,
    markovDiffGenerator_boolFlipKernel hp0 hp1, markovDiffGenerator_boolFlipKernel hp0 hp1,
    markovDiffGenerator_boolFlipKernel hp0 hp1, Pi.mul_apply, Pi.mul_apply, Bool.not_not]
  ring

/-- Sharp Bakry–Émery curvature identity on the nontrivial state space `Bool`: for any
$p \in [0, 1]$, `ProbabilityTheory.boolFlipKernel` $p$ satisfies
$\Gamma_{2,\kappa_p}(f, f) = 2 p\,\Gamma_{\kappa_p}(f, f)$. -/
theorem markovCarreDuChampIter_boolFlipKernel_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : Bool → ℝ) (b : Bool) :
    markovCarreDuChampIter (boolFlipKernel p) f f b =
      (2 * p) * markovCarreDuChamp (boolFlipKernel p) f f b := by
  rw [markovCarreDuChampIter_boolFlipKernel hp0 hp1, markovCarreDuChamp_boolFlipKernel hp0 hp1]
  ring

/-- Strict positivity witness: at flip rate $p = 1/2$, the diagonal carré du champ of the
indicator observable $b \mapsto \mathbf{1}_{b = \mathrm{true}}$ at `false` is strictly positive
($\Gamma_{\kappa_{1/2}}(f, f)(\mathrm{false}) = 1/4 > 0$). -/
theorem markovCarreDuChamp_boolFlipKernel_pos :
    0 < markovCarreDuChamp (boolFlipKernel (1 / 2))
      (fun b ↦ if b then 1 else 0) (fun b ↦ if b then 1 else 0) false := by
  rw [markovCarreDuChamp_boolFlipKernel (by norm_num) (by norm_num)]
  norm_num

end ProbabilityTheory

end CanonicalSymmetricBoolFlipWitness
