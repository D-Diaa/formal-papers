module

public import PaperLib.Analysis.Gabor.Ambiguity
public import Mathlib.Algebra.MvPolynomial.Eval

import PaperLib.Geometry.RealAlgebraic.LebesgueZero
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Continuous STFT Phase Retrieval and Polynomial-Gaussian Ambiguity Nonvanishing

Continuous phase retrieval for the short-time Fourier transform (STFT) on an arbitrary
finite-dimensional real inner product space $E$ and almost-everywhere nonvanishing of the
auto-ambiguity function for polynomial-Gaussian windows on $\mathbb{R}^d$, proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **General phase retrieval sets (`Gabor`)**: `IsPhaseRetrievalSet F S` characterizing when
   pointwise moduli on $S \subseteq X$ determine elements of $F \subseteq (X \to \mathbb{C})$ up
   to a global unimodular scalar factor, equivalence with `Gabor.PhaseEquiv`, monotonicity and
   antitonicity, degenerate cases, and separating witnesses.
2. **Symplectic Fourier--ambiguity identity and Alaifari--Wellershoff uniqueness
   (`Gabor.Euclidean`)**: the exact phase-space identity equating the symplectic Fourier transform
   of $|V_w f(x, \omega)|^2$ to $A(f, f)(y, \eta)\, \overline{A(w, w)(y, \eta)}$, together with
   continuous STFT phase retrieval (`LpPhaseEquiv f g`) whenever $A(w, w) \neq 0$ almost
   everywhere on $E \times E$.
3. **Almost-everywhere nonvanishing ambiguity of polynomial-Gaussian windows
   (`Gabor.Euclidean`)**: for every nonzero polynomial $P \in \mathbb{C}[x_1, \dots, x_d]$, the
   polynomial-Gaussian window $w(x) = e^{-\pi \|x\|^2} P(x)$ lies in $L^2(\mathbb{R}^d,
   \mathbb{C})$, has auto-ambiguity $e^{-(\pi/2)(\|y\|^2 + \|\eta\|^2)} Q(y, \eta)$ for a
   multivariate polynomial $Q$, and satisfies $A(w, w)(y, \eta) \neq 0$ for Lebesgue-almost every
   $(y, \eta) \in \mathbb{R}^d \times \mathbb{R}^d$, yielding continuous STFT phase retrieval for
   all polynomial-Gaussian windows.

## Main declarations

- General phase retrieval sets (`Gabor`): `IsPhaseRetrievalSet`, `isPhaseRetrievalSet_def`,
  `isPhaseRetrievalSet_iff`, `isPhaseRetrievalSet_iff_phaseEquiv`, `IsPhaseRetrievalSet.mono_set`,
  `IsPhaseRetrievalSet.anti_class`, `isPhaseRetrievalSet_empty_left`,
  `isPhaseRetrievalSet_subsingleton`, `isPhaseRetrievalSet_singleton`, and witnesses.
- Symplectic Fourier--ambiguity identity and phase retrieval (`Gabor.Euclidean`):
  `integrable_norm_stft_sq_mul_symplectic_exp`, `integral_norm_stft_sq_mul_symplectic_exp`,
  `lpPhaseEquiv_of_forall_norm_stft_eq`, `lpPhaseEquiv_iff_forall_norm_stft_eq`,
  `lpPhaseEquiv_of_forall_norm_ambiguity_eq`,
  `lpPhaseEquiv_of_forall_norm_stft_eq_gaussianWindowLp`, `isPhaseRetrievalSet_range_stft`.
- Polynomial-Gaussian moments and a.e. nonvanishing (`Gabor.Euclidean`):
  `integral_pow_mul_cexp_neg_two_pi_sq_add`, `integral_pow_mul_cexp_neg_two_pi_sq_sub_I`,
  `memLp_two_exp_mul_mvPolynomial`, `exists_mvPolynomial_ambiguity_exp_mul_mvPolynomial`,
  `ae_ambiguity_self_ne_zero_of_exp_mul_mvPolynomial`,
  `lpPhaseEquiv_of_forall_norm_stft_eq_exp_mul_mvPolynomial`,
  `lpPhaseEquiv_iff_forall_norm_stft_eq_exp_mul_mvPolynomial`, and witnesses.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace Gabor

/-! ### 1. General phase retrieval sets -/

section PhaseRetrievalSet

/-- A class of complex-valued functions `F : Set (X → ℂ)` does **phase retrieval on `S : Set X`**
if agreement of pointwise magnitudes `‖f s‖ = ‖g s‖` across all `s ∈ S` forces `f = θ • g` for
some unimodular scalar `θ : ℂ` (`‖θ‖ = 1`). -/
def IsPhaseRetrievalSet {X : Type*} (F : Set (X → ℂ)) (S : Set X) : Prop :=
  ∀ f ∈ F, ∀ g ∈ F, (∀ s ∈ S, ‖f s‖ = ‖g s‖) → ∃ θ : ℂ, ‖θ‖ = 1 ∧ f = θ • g

/-- Definitional unfolding of `Gabor.IsPhaseRetrievalSet`. -/
theorem isPhaseRetrievalSet_def {X : Type*} (F : Set (X → ℂ)) (S : Set X) :
    IsPhaseRetrievalSet F S =
      (∀ f ∈ F, ∀ g ∈ F, (∀ s ∈ S, ‖f s‖ = ‖g s‖) → ∃ θ : ℂ, ‖θ‖ = 1 ∧ f = θ • g) := by
  rfl

/-- Logical equivalence unfolding `Gabor.IsPhaseRetrievalSet`. -/
@[simp, grind =]
theorem isPhaseRetrievalSet_iff {X : Type*} {F : Set (X → ℂ)} {S : Set X} :
    IsPhaseRetrievalSet F S ↔
      ∀ f ∈ F, ∀ g ∈ F, (∀ s ∈ S, ‖f s‖ = ‖g s‖) → ∃ θ : ℂ, ‖θ‖ = 1 ∧ f = θ • g := by
  rfl

/-- Characterization of `IsPhaseRetrievalSet` via `Gabor.PhaseEquiv` using `Complex.arg`. -/
theorem isPhaseRetrievalSet_iff_phaseEquiv {X : Type*} {F : Set (X → ℂ)} {S : Set X} :
    IsPhaseRetrievalSet F S ↔
      ∀ f ∈ F, ∀ g ∈ F, (∀ s ∈ S, ‖f s‖ = ‖g s‖) → PhaseEquiv f g := by
  rw [isPhaseRetrievalSet_iff]
  constructor
  · intro h f hf g hg hnorm
    obtain ⟨θ, hθ_norm, rfl⟩ := h f hf g hg hnorm
    rw [phaseEquiv_iff]
    refine ⟨Complex.arg θ, fun x ↦ ?_⟩
    have hpol := Complex.norm_mul_exp_arg_mul_I θ
    rw [hθ_norm, Complex.ofReal_one, one_mul, mul_comm] at hpol
    rw [Pi.smul_apply, smul_eq_mul, hpol]
  · intro h f hf g hg hnorm
    obtain ⟨α, hα⟩ := (phaseEquiv_iff).mp (h f hf g hg hnorm)
    refine ⟨Complex.exp (Complex.I * (α : ℂ)), ?_, funext fun x ↦ ?_⟩
    · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    · rw [Pi.smul_apply, smul_eq_mul, hα x]

/-- Enlarging the measurement set preserves `IsPhaseRetrievalSet`. -/
theorem IsPhaseRetrievalSet.mono_set {X : Type*} {F : Set (X → ℂ)} {S₁ S₂ : Set X}
    (hF : IsPhaseRetrievalSet F S₁) (hS : S₁ ⊆ S₂) : IsPhaseRetrievalSet F S₂ := by
  rw [isPhaseRetrievalSet_iff] at hF ⊢
  intro f hf g hg heq
  exact hF f hf g hg fun s hs ↦ heq s (hS hs)

/-- Shrinking the signal class preserves `IsPhaseRetrievalSet`. -/
theorem IsPhaseRetrievalSet.anti_class {X : Type*} {F₁ F₂ : Set (X → ℂ)} {S : Set X}
    (hF : IsPhaseRetrievalSet F₂ S) (hsub : F₁ ⊆ F₂) : IsPhaseRetrievalSet F₁ S := by
  rw [isPhaseRetrievalSet_iff] at hF ⊢
  intro f hf g hg heq
  exact hF f (hsub hf) g (hsub hg) heq

/-- The empty signal class is a phase retrieval set on any `S`. -/
theorem isPhaseRetrievalSet_empty_left {X : Type*} (S : Set X) :
    IsPhaseRetrievalSet (∅ : Set (X → ℂ)) S := by
  rw [isPhaseRetrievalSet_iff]
  intro _ hf
  exact False.elim (Set.notMem_empty _ hf)

/-- Every subsingleton signal class is a phase retrieval set on any `S`. -/
theorem isPhaseRetrievalSet_subsingleton {X : Type*} {F : Set (X → ℂ)} (hF : F.Subsingleton)
    (S : Set X) : IsPhaseRetrievalSet F S := by
  rw [isPhaseRetrievalSet_iff]
  intro f hf g hg _
  refine ⟨1, norm_one, ?_⟩
  rw [hF hf hg, one_smul]

/-- Every singleton signal class is a phase retrieval set on any `S`. -/
theorem isPhaseRetrievalSet_singleton {X : Type*} (f : X → ℂ) (S : Set X) :
    IsPhaseRetrievalSet ({f} : Set (X → ℂ)) S :=
  isPhaseRetrievalSet_subsingleton Set.subsingleton_singleton S

/-! #### Positive and negative witnesses for `IsPhaseRetrievalSet` -/

/-- Positive witness: `{x ↦ (x : ℂ)}` is a phase retrieval set on `{1}`. -/
theorem isPhaseRetrievalSet_singleton_ofReal_one :
    IsPhaseRetrievalSet ({fun x : ℝ ↦ (x : ℂ)} : Set (ℝ → ℂ)) {(1 : ℝ)} :=
  isPhaseRetrievalSet_singleton _ _

/-- Positive witness: the complex ray `{x ↦ c * x | c : ℂ}` does phase retrieval on `{1}`. -/
theorem isPhaseRetrievalSet_const_mul_ofReal_one :
    IsPhaseRetrievalSet {f : ℝ → ℂ | ∃ c : ℂ, f = fun x : ℝ ↦ c * (x : ℂ)} {(1 : ℝ)} := by
  rw [isPhaseRetrievalSet_iff]
  rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ heq
  have h1 : ‖c₁‖ = ‖c₂‖ := by simpa using heq (1 : ℝ) (Set.mem_singleton (1 : ℝ))
  by_cases hc₂ : c₂ = 0
  · subst hc₂
    have hc₁ : c₁ = 0 := norm_eq_zero.mp (by simpa using h1)
    subst hc₁
    exact ⟨1, norm_one, funext fun x ↦ by simp⟩
  · refine ⟨c₁ / c₂, ?_, funext fun x ↦ ?_⟩
    · rw [norm_div, h1, div_self (norm_ne_zero_iff.mpr hc₂)]
    · rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hc₂]

private lemma not_phase_eq_id_conj (θ : ℂ) :
    (id : ℂ → ℂ) ≠ θ • (starRingEnd ℂ : ℂ → ℂ) := by
  intro heq
  have h1 := congrFun heq (1 : ℂ)
  have hI := congrFun heq Complex.I
  simp only [id_eq, Pi.smul_apply, smul_eq_mul, map_one, mul_one] at h1
  simp only [id_eq, Pi.smul_apply, smul_eq_mul, Complex.conj_I] at hI
  rw [← h1] at hI
  have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination hI
  exact mul_ne_zero (by norm_num) Complex.I_ne_zero h2I

/-- Negative witness: `{id, conj}` fails phase retrieval on `{0}`. -/
theorem not_isPhaseRetrievalSet_id_conj_zero :
    ¬ IsPhaseRetrievalSet ({(id : ℂ → ℂ), (starRingEnd ℂ : ℂ → ℂ)} : Set (ℂ → ℂ)) {(0 : ℂ)} := by
  rw [isPhaseRetrievalSet_iff]
  push Not
  refine ⟨id, Set.mem_insert _ _, starRingEnd ℂ, Set.mem_insert_of_mem _ (Set.mem_singleton _),
    fun s _ ↦ ?_, fun θ _ ↦ not_phase_eq_id_conj θ⟩
  simp

/-- Negative witness: `{id, conj}` fails phase retrieval on `{1}`. -/
theorem not_isPhaseRetrievalSet_id_conj_one :
    ¬ IsPhaseRetrievalSet ({(id : ℂ → ℂ), (starRingEnd ℂ : ℂ → ℂ)} : Set (ℂ → ℂ)) {(1 : ℂ)} := by
  rw [isPhaseRetrievalSet_iff]
  push Not
  refine ⟨id, Set.mem_insert _ _, starRingEnd ℂ, Set.mem_insert_of_mem _ (Set.mem_singleton _),
    fun s _ ↦ ?_, fun θ _ ↦ not_phase_eq_id_conj θ⟩
  simp

/-- Negative witness: `{id, conj}` fails phase retrieval even on all of `ℝ ⊆ ℂ`. -/
theorem not_isPhaseRetrievalSet_id_conj_real :
    ¬ IsPhaseRetrievalSet ({(id : ℂ → ℂ), (starRingEnd ℂ : ℂ → ℂ)} : Set (ℂ → ℂ))
      (Set.range (Complex.ofReal : ℝ → ℂ)) := by
  rw [isPhaseRetrievalSet_iff]
  push Not
  refine ⟨id, Set.mem_insert _ _, starRingEnd ℂ, Set.mem_insert_of_mem _ (Set.mem_singleton _),
    fun s _ ↦ ?_, fun θ _ ↦ not_phase_eq_id_conj θ⟩
  simp

private lemma not_phase_eq_ofReal_abs (θ : ℂ) :
    (fun x : ℝ ↦ (x : ℂ)) ≠ θ • (fun x : ℝ ↦ ((|x| : ℝ) : ℂ)) := by
  intro heq
  have h1 := congrFun heq (1 : ℝ)
  have hm1 := congrFun heq (-1 : ℝ)
  simp only [Pi.smul_apply, smul_eq_mul, abs_one, Complex.ofReal_one, mul_one,
    abs_neg, Complex.ofReal_neg] at h1 hm1
  rw [← h1] at hm1
  have h2 : (2 : ℂ) = 0 := by linear_combination -hm1
  norm_num at h2

/-- Negative witness on `ℝ`: `{x ↦ (x : ℂ), x ↦ (|x| : ℂ)}` fails phase retrieval on `{0}`. -/
theorem not_isPhaseRetrievalSet_ofReal_abs_zero :
    ¬ IsPhaseRetrievalSet
      ({(fun x : ℝ ↦ (x : ℂ)), (fun x : ℝ ↦ ((|x| : ℝ) : ℂ))} : Set (ℝ → ℂ)) {(0 : ℝ)} := by
  rw [isPhaseRetrievalSet_iff]
  push Not
  refine ⟨fun x : ℝ ↦ (x : ℂ), Set.mem_insert _ _, fun x : ℝ ↦ ((|x| : ℝ) : ℂ),
    Set.mem_insert_of_mem _ (Set.mem_singleton _), fun s _ ↦ ?_,
    fun θ _ ↦ not_phase_eq_ofReal_abs θ⟩
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (abs_nonneg s)]

/-- Negative witness on `ℝ`: `{x ↦ (x : ℂ), x ↦ (|x| : ℂ)}` fails phase retrieval on `{1}`. -/
theorem not_isPhaseRetrievalSet_ofReal_abs_one :
    ¬ IsPhaseRetrievalSet
      ({(fun x : ℝ ↦ (x : ℂ)), (fun x : ℝ ↦ ((|x| : ℝ) : ℂ))} : Set (ℝ → ℂ)) {(1 : ℝ)} := by
  rw [isPhaseRetrievalSet_iff]
  push Not
  refine ⟨fun x : ℝ ↦ (x : ℂ), Set.mem_insert _ _, fun x : ℝ ↦ ((|x| : ℝ) : ℂ),
    Set.mem_insert_of_mem _ (Set.mem_singleton _), fun s _ ↦ ?_,
    fun θ _ ↦ not_phase_eq_ofReal_abs θ⟩
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (abs_nonneg s)]

end PhaseRetrievalSet

/-! ### 2. Symplectic Fourier--ambiguity identity and Alaifari--Wellershoff uniqueness -/

namespace Euclidean

section Symplectic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma stft_timeFreqShiftLp_both (w f : Lp ℂ 2 (volume : Measure E)) (y η x ω : E) :
    stft (timeFreqShiftLp y η w) (timeFreqShiftLp y η f) x ω =
      Complex.exp (2 * Real.pi * Complex.I * ((⟪x, η⟫_ℝ : ℂ) - (⟪y, ω⟫_ℝ : ℂ))) *
        stft w f x ω := by
  rw [stft_timeFreqShiftLp_left, stft_timeFreqShiftLp_right]
  have hx : x + y - y = x := add_sub_cancel_right x y
  have hω : ω + η - η = ω := add_sub_cancel_right ω η
  rw [hx, hω, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

private lemma stft_mul_star_timeFreqShiftLp (w f : Lp ℂ 2 (volume : Measure E))
    (y η : E) (p : E × E) :
    stft w f p.1 p.2 * star (stft (timeFreqShiftLp y η w) (timeFreqShiftLp y η f) p.1 p.2) =
      ((‖stft w f p.1 p.2‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((⟪p.1, η⟫_ℝ : ℂ) - (⟪p.2, y⟫_ℝ : ℂ))) := by
  rw [stft_timeFreqShiftLp_both, star_mul', Complex.star_def, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I *
      ((⟪p.1, η⟫_ℝ : ℂ) - (⟪p.2, y⟫_ℝ : ℂ))) =
      -2 * Real.pi * Complex.I * ((⟪p.1, η⟫_ℝ : ℂ) - (⟪p.2, y⟫_ℝ : ℂ)) := by
    simp only [map_mul, map_sub, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [real_inner_comm p.2 y, hconj, mul_left_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, mul_comm]

/-- Integrability of the symplectic Fourier integrand of `‖stft w f‖ ^ 2` on `E × E`. -/
theorem integrable_norm_stft_sq_mul_symplectic_exp (w f : Lp ℂ 2 (volume : Measure E))
    (y η : E) :
    Integrable (fun p : E × E ↦ ((‖stft w f p.1 p.2‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * ((⟪p.1, η⟫_ℝ : ℂ) - (⟪p.2, y⟫_ℝ : ℂ))))
      (volume : Measure (E × E)) := by
  simpa only [← stft_mul_star_timeFreqShiftLp] using
    integrable_stft_mul_star w f (timeFreqShiftLp y η w) (timeFreqShiftLp y η f)

/-- **Symplectic Fourier--ambiguity identity**: for all `w, f ∈ L²(E, ℂ)` and `(y, η) ∈ E × E`,
the symplectic Fourier transform of `‖stft w f‖ ^ 2` equals
`ambiguity f f y η * star (ambiguity w w y η)`. -/
theorem integral_norm_stft_sq_mul_symplectic_exp (w f : Lp ℂ 2 (volume : Measure E))
    (y η : E) :
    (∫ p : E × E, ((‖stft w f p.1 p.2‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * ((⟪p.1, η⟫_ℝ : ℂ) - (⟪p.2, y⟫_ℝ : ℂ)))) =
      ambiguity f f y η * star (ambiguity w w y η) := by
  have h := integral_stft_mul_star w f (timeFreqShiftLp y η w) (timeFreqShiftLp y η f)
  simp_rw [stft_mul_star_timeFreqShiftLp] at h
  rw [h, ← stft_apply f f y η, ← inner_conj_symm w (timeFreqShiftLp y η w), starRingEnd_apply,
    ← stft_apply w w y η, ambiguity_apply, ambiguity_apply, star_mul', Complex.star_def,
    ← Complex.exp_conj]
  have hconj : starRingEnd ℂ ((Real.pi : ℂ) * Complex.I * (⟪y, η⟫_ℝ : ℂ)) =
      -Real.pi * Complex.I * (⟪y, η⟫_ℝ : ℂ) := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hconj, ← Complex.star_def]
  calc stft f f y η * star (stft w w y η)
      = (Complex.exp (Real.pi * Complex.I * (⟪y, η⟫_ℝ : ℂ)) *
          Complex.exp (-Real.pi * Complex.I * (⟪y, η⟫_ℝ : ℂ))) *
          (stft f f y η * star (stft w w y η)) := by
          rw [← Complex.exp_add, show (Real.pi : ℂ) * Complex.I * (⟪y, η⟫_ℝ : ℂ) +
            -Real.pi * Complex.I * (⟪y, η⟫_ℝ : ℂ) = 0 by ring, Complex.exp_zero, one_mul]
    _ = _ := by ring

/-- **Alaifari--Wellershoff continuous STFT phase-retrieval theorem**: if `w ∈ L²(E, ℂ)` has
almost-everywhere nonvanishing auto-ambiguity on `E × E`, then `‖stft w f‖ = ‖stft w g‖`
everywhere on `E × E` forces `Gabor.LpPhaseEquiv f g`. -/
theorem lpPhaseEquiv_of_forall_norm_stft_eq {w f g : Lp ℂ 2 (volume : Measure E)}
    (hw : ∀ᵐ p : E × E ∂(volume : Measure (E × E)), ambiguity w w p.1 p.2 ≠ 0)
    (heq : ∀ x ω : E, ‖stft w f x ω‖ = ‖stft w g x ω‖) :
    Gabor.LpPhaseEquiv f g := by
  have hmul : ∀ y η : E,
      ambiguity f f y η * star (ambiguity w w y η) =
        ambiguity g g y η * star (ambiguity w w y η) := fun y η ↦ by
    rw [← integral_norm_stft_sq_mul_symplectic_exp w f y η,
      ← integral_norm_stft_sq_mul_symplectic_exp w g y η]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    rw [heq p.1 p.2]
  let S : Set (E × E) := {p : E × E | ambiguity w w p.1 p.2 ≠ 0}
  have hS_dense : Dense S := by
    rw [dense_iff_closure_eq, eq_univ_iff_forall]
    intro p
    by_contra hp
    have hU_open : IsOpen (closure S)ᶜ := isClosed_closure.isOpen_compl
    have hU_ne : (closure S)ᶜ.Nonempty := ⟨p, hp⟩
    have hU_pos : 0 < (volume : Measure (E × E)) (closure S)ᶜ :=
      hU_open.measure_pos (volume : Measure (E × E)) hU_ne
    have hSc : (volume : Measure (E × E)) Sᶜ = 0 := by
      change (volume : Measure (E × E)) {p : E × E | ¬ ambiguity w w p.1 p.2 ≠ 0} = 0
      rwa [ae_iff] at hw
    have hsub : (closure S)ᶜ ⊆ Sᶜ :=
      Set.compl_subset_compl.mpr subset_closure
    exact hU_pos.ne' (measure_mono_null hsub hSc)
  have hEqOn : Set.EqOn (fun p : E × E ↦ ambiguity f f p.1 p.2)
      (fun p : E × E ↦ ambiguity g g p.1 p.2) S := fun p hp ↦
    mul_right_cancel₀ (star_ne_zero.mpr hp) (hmul p.1 p.2)
  have hfun : (fun p : E × E ↦ ambiguity f f p.1 p.2) =
      fun p : E × E ↦ ambiguity g g p.1 p.2 :=
    Continuous.ext_on hS_dense (continuous_ambiguity f f) (continuous_ambiguity g g) hEqOn
  exact lpPhaseEquiv_of_ambiguity_self_eq (funext fun y ↦ funext fun η ↦
    congrFun hfun (y, η))

/-- Characterization of `LpPhaseEquiv` via everywhere equality of `‖stft w ·‖` whenever
`ambiguity w w ≠ 0` almost everywhere on `E × E`. -/
theorem lpPhaseEquiv_iff_forall_norm_stft_eq {w f g : Lp ℂ 2 (volume : Measure E)}
    (hw : ∀ᵐ p : E × E ∂(volume : Measure (E × E)), ambiguity w w p.1 p.2 ≠ 0) :
    Gabor.LpPhaseEquiv f g ↔ ∀ x ω : E, ‖stft w f x ω‖ = ‖stft w g x ω‖ :=
  ⟨fun h x ω ↦ norm_stft_of_lpPhaseEquiv w h x ω,
    fun heq ↦ lpPhaseEquiv_of_forall_norm_stft_eq hw heq⟩

/-- Equivalent version assuming almost-everywhere nonvanishing of `stft w w` rather than
`ambiguity w w`. -/
theorem lpPhaseEquiv_of_forall_norm_ambiguity_eq {w f g : Lp ℂ 2 (volume : Measure E)}
    (hw : ∀ᵐ p : E × E ∂(volume : Measure (E × E)), stft w w p.1 p.2 ≠ 0)
    (heq : ∀ x ω : E, ‖stft w f x ω‖ = ‖stft w g x ω‖) :
    Gabor.LpPhaseEquiv f g := by
  refine lpPhaseEquiv_of_forall_norm_stft_eq (hw.mono fun p hp ↦ ?_) heq
  rw [← norm_ne_zero_iff, norm_ambiguity, norm_ne_zero_iff]
  exact hp

/-- Unconditional continuous STFT phase retrieval for the canonical Gaussian window
`gaussianWindowLp E`. -/
theorem lpPhaseEquiv_of_forall_norm_stft_eq_gaussianWindowLp {f g : Lp ℂ 2 (volume : Measure E)}
    (heq : ∀ x ω : E,
      ‖stft (gaussianWindowLp E) f x ω‖ = ‖stft (gaussianWindowLp E) g x ω‖) :
    Gabor.LpPhaseEquiv f g :=
  lpPhaseEquiv_of_forall_norm_stft_eq
    (.of_forall fun p ↦ ambiguity_gaussianWindowLp_ne_zero p.1 p.2) heq

/-- Bridge to `Gabor.IsPhaseRetrievalSet`: the image `{V_w f | f ∈ L²(E, ℂ)}` is a phase
retrieval set on `E × E` whenever `ambiguity w w ≠ 0` almost everywhere. -/
theorem isPhaseRetrievalSet_range_stft {w : Lp ℂ 2 (volume : Measure E)}
    (hw : ∀ᵐ p : E × E ∂(volume : Measure (E × E)), ambiguity w w p.1 p.2 ≠ 0) :
    Gabor.IsPhaseRetrievalSet
      (Set.range fun f : Lp ℂ 2 (volume : Measure E) ↦ fun p : E × E ↦ stft w f p.1 p.2)
      Set.univ := by
  rw [Gabor.isPhaseRetrievalSet_iff]
  rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩ heq
  have hph := lpPhaseEquiv_of_forall_norm_stft_eq hw fun x ω ↦ heq (x, ω) (Set.mem_univ _)
  obtain ⟨θ, rfl⟩ := (Gabor.lpPhaseEquiv_iff).mp hph
  refine ⟨Complex.exp (Complex.I * (θ : ℂ)), ?_, funext fun p ↦ ?_⟩
  · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  · dsimp only
    rw [Pi.smul_apply, smul_eq_mul, stft_smul_right]

end Symplectic

/-! ### 3. Polynomial-Gaussian windows and a.e. nonvanishing ambiguity -/

section PolynomialGaussian

private lemma integrable_finset_sum_fun {α ι F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] (s : Finset ι) {f : ι → α → F}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (integrable_zero _ _ _).congr (.of_forall fun _ ↦ by simp)
  | insert a s ha ih =>
    have hf' : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; rw [Finset.sum_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih hf')

private lemma integral_finset_sum_fun {α ι F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) {f : ι → α → F}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ a, ∑ i ∈ s, f i a ∂μ) = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf' : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; rw [Finset.sum_insert ha]
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s)) (integrable_finset_sum_fun s hf'),
      Finset.sum_insert ha, ih hf']

private lemma integrable_abs_pow_mul_exp_neg_mul_sq (m : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun t : ℝ ↦ |t| ^ m * Real.exp (-b * t ^ 2)) volume := by
  have hb2 : 0 < b / 2 := half_pos hb
  have hpow : ∀ t : ℝ, |t| ^ m ≤ 1 + (t ^ 2) ^ m := fun t ↦ by
    by_cases ht : |t| ≤ 1
    · exact (pow_le_one₀ (abs_nonneg t) ht).trans (le_add_of_nonneg_right (by positivity))
    · have ht1 : 1 ≤ |t| := le_of_not_ge ht
      calc |t| ^ m ≤ |t| ^ (2 * m) := pow_le_pow_right₀ ht1 (by omega)
        _ = (|t| ^ 2) ^ m := by rw [pow_mul]
        _ = (t ^ 2) ^ m := by rw [sq_abs]
        _ ≤ 1 + (t ^ 2) ^ m := le_add_of_nonneg_left zero_le_one
  let C : ℝ := (Nat.factorial m : ℝ) / (b / 2) ^ m
  have hint_dom : Integrable
      (fun t : ℝ ↦ Real.exp (-b * t ^ 2) + C * Real.exp (-(b / 2) * t ^ 2)) volume :=
    (integrable_exp_neg_mul_sq hb).add ((integrable_exp_neg_mul_sq hb2).const_mul C)
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ |t| ^ m * Real.exp (-b * t ^ 2)) volume :=
    (Continuous.aestronglyMeasurable (by fun_prop))
  refine hint_dom.mono' hmeas (.of_forall fun t ↦ ?_)
  have hnonneg : 0 ≤ |t| ^ m * Real.exp (-b * t ^ 2) := by positivity
  rw [Real.norm_of_nonneg hnonneg]
  have hfact := Real.pow_div_factorial_le_exp ((b / 2) * t ^ 2) (by positivity) m
  have hpow2 : (t ^ 2) ^ m ≤ C * Real.exp ((b / 2) * t ^ 2) := by
    have hmul : (t ^ 2) ^ m = ((b / 2) ^ m)⁻¹ * ((b / 2) * t ^ 2) ^ m := by
      rw [mul_pow, inv_mul_cancel_left₀ (pow_ne_zero m hb2.ne')]
    rw [hmul]
    calc ((b / 2) ^ m)⁻¹ * ((b / 2) * t ^ 2) ^ m
        = C * (((b / 2) * t ^ 2) ^ m / (Nat.factorial m : ℝ)) := by
          dsimp only [C]; field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos m)).ne']
      _ ≤ C * Real.exp ((b / 2) * t ^ 2) :=
          mul_le_mul_of_nonneg_left hfact (by positivity)
  calc |t| ^ m * Real.exp (-b * t ^ 2)
      ≤ (1 + (t ^ 2) ^ m) * Real.exp (-b * t ^ 2) :=
        mul_le_mul_of_nonneg_right (hpow t) (Real.exp_pos _).le
    _ = Real.exp (-b * t ^ 2) + (t ^ 2) ^ m * Real.exp (-b * t ^ 2) := by ring
    _ ≤ Real.exp (-b * t ^ 2) + (C * Real.exp ((b / 2) * t ^ 2)) * Real.exp (-b * t ^ 2) := by
        gcongr
    _ = Real.exp (-b * t ^ 2) + C * Real.exp (-(b / 2) * t ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2; ring_nf

private lemma norm_pow_mul_cexp_neg_two_pi_sq_add_le (m : ℕ) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R)
    (t : ℝ) :
    ‖(t : ℂ) ^ m * Complex.exp (-2 * Real.pi * (t : ℂ) ^ 2 + z * (t : ℂ))‖ ≤
      Real.exp (R ^ 2 / (4 * Real.pi)) * (|t| ^ m * Real.exp (-Real.pi * t ^ 2)) := by
  rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_exp]
  have hre : (-2 * (Real.pi : ℂ) * (t : ℂ) ^ 2 + z * (t : ℂ)).re =
      -2 * Real.pi * t ^ 2 + z.re * t := by
    rw [show -2 * (Real.pi : ℂ) * (t : ℂ) ^ 2 = ((-2 * Real.pi * t ^ 2 : ℝ) : ℂ) by
        push_cast; ring,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have hquad : -2 * Real.pi * t ^ 2 + z.re * t ≤ -Real.pi * t ^ 2 + R ^ 2 / (4 * Real.pi) := by
    have hzre : z.re * t ≤ R * |t| :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul ((Complex.abs_re_le_norm z).trans hz) le_rfl (abs_nonneg t)
          ((norm_nonneg z).trans hz))
    have hsq : 0 ≤ Real.pi * (|t| - R / (2 * Real.pi)) ^ 2 := by positivity
    have hsq_eq : Real.pi * (|t| - R / (2 * Real.pi)) ^ 2 =
        Real.pi * t ^ 2 - R * |t| + R ^ 2 / (4 * Real.pi) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      ring_nf
      rw [sq_abs]
      field_simp [hpi]
      ring
    linarith
  rw [hre]
  calc |t| ^ m * Real.exp (-2 * Real.pi * t ^ 2 + z.re * t)
      ≤ |t| ^ m * Real.exp (-Real.pi * t ^ 2 + R ^ 2 / (4 * Real.pi)) := by
        gcongr
    _ = Real.exp (R ^ 2 / (4 * Real.pi)) * (|t| ^ m * Real.exp (-Real.pi * t ^ 2)) := by
        rw [Real.exp_add]; ring

private lemma integrable_pow_mul_cexp_neg_two_pi_sq_add (m : ℕ) (z : ℂ) :
    Integrable (fun t : ℝ ↦
      (t : ℂ) ^ m * Complex.exp (-2 * Real.pi * (t : ℂ) ^ 2 + z * (t : ℂ))) volume := by
  have hdom : Integrable (fun t : ℝ ↦
      Real.exp (‖z‖ ^ 2 / (4 * Real.pi)) * (|t| ^ m * Real.exp (-Real.pi * t ^ 2))) volume :=
    (integrable_abs_pow_mul_exp_neg_mul_sq m Real.pi_pos).const_mul _
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun t ↦ ?_)
  exact norm_pow_mul_cexp_neg_two_pi_sq_add_le m le_rfl t

private lemma hasDerivAt_integral_pow_mul_cexp_neg_two_pi_sq_add (m : ℕ) (z₀ : ℂ) :
    HasDerivAt
      (fun z : ℂ ↦ ∫ t : ℝ,
        (t : ℂ) ^ m * Complex.exp (-2 * Real.pi * (t : ℂ) ^ 2 + z * (t : ℂ)))
      (∫ t : ℝ,
        (t : ℂ) ^ (m + 1) * Complex.exp (-2 * Real.pi * (t : ℂ) ^ 2 + z₀ * (t : ℂ)))
      z₀ := by
  let F : ℂ → ℝ → ℂ := fun z t ↦
    (t : ℂ) ^ m * Complex.exp (-2 * Real.pi * (t : ℂ) ^ 2 + z * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z t ↦
    (t : ℂ) ^ (m + 1) * Complex.exp (-2 * Real.pi * (t : ℂ) ^ 2 + z * (t : ℂ))
  let bound : ℝ → ℝ := fun t ↦
    Real.exp ((‖z₀‖ + 1) ^ 2 / (4 * Real.pi)) * (|t| ^ (m + 1) * Real.exp (-Real.pi * t ^ 2))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := bound) (Metric.ball_mem_nhds z₀ one_pos)
    (.of_forall fun z ↦ Continuous.aestronglyMeasurable (by fun_prop))
    (integrable_pow_mul_cexp_neg_two_pi_sq_add m z₀)
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    ((integrable_abs_pow_mul_exp_neg_mul_sq (m + 1) Real.pi_pos).const_mul _) ?_).2
  · filter_upwards with t z hz
    have hlt : ‖z - z₀‖ < 1 := by rwa [← dist_eq_norm]
    have hnorm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have htri : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - z₀) z₀
      linarith
    exact norm_pow_mul_cexp_neg_two_pi_sq_add_le (m + 1) hnorm t
  · filter_upwards with t z _
    have hd_arg : HasDerivAt (fun w : ℂ ↦ -2 * Real.pi * (t : ℂ) ^ 2 + w * (t : ℂ))
        (t : ℂ) z := by
      simpa using ((hasDerivAt_id z).mul_const (t : ℂ)).const_add (-2 * Real.pi * (t : ℂ) ^ 2)
    have hd_exp := (hd_arg.cexp).const_mul ((t : ℂ) ^ m)
    refine hd_exp.congr_deriv ?_
    dsimp only [F']
    rw [pow_succ]
    ring

/-- **One-dimensional Gaussian moment Fourier identity (complex parameter)**: for every `m : ℕ`,
there exists a univariate polynomial `R : Polynomial ℂ` such that for all `z : ℂ`,
`∫ t : ℝ, (t : ℂ) ^ m * exp (-2π t² + z t) = exp (z² / (8π)) * R.eval z`. -/
theorem integral_pow_mul_cexp_neg_two_pi_sq_add (m : ℕ) :
    ∃ R : Polynomial ℂ, ∀ z : ℂ,
      (∫ t : ℝ, (t : ℂ) ^ m * Complex.exp (-2 * Real.pi * (t : ℂ) ^ 2 + z * (t : ℂ))) =
        Complex.exp (z ^ 2 / (8 * Real.pi)) * R.eval z := by
  induction m with
  | zero =>
    refine ⟨Polynomial.C ((1 / 2 : ℂ) ^ (1 / 2 : ℂ)), fun z ↦ ?_⟩
    have hb : (-2 * (Real.pi : ℂ)).re < 0 := by
      simp [Real.pi_pos]
    have hint := integral_cexp_quadratic hb z 0
    have heq : (fun t : ℝ ↦ (t : ℂ) ^ 0 *
        Complex.exp (-2 * Real.pi * (t : ℂ) ^ 2 + z * (t : ℂ))) =
        fun t : ℝ ↦ Complex.exp ((-2 * (Real.pi : ℂ)) * (t : ℂ) ^ 2 + z * (t : ℂ) + 0) := by
      funext t; simp [mul_assoc]
    rw [heq, hint]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hratio : (Real.pi : ℂ) / -(-2 * (Real.pi : ℂ)) = 1 / 2 := by
      field_simp [hpi]
    have hexp : 0 - z ^ 2 / (4 * (-2 * (Real.pi : ℂ))) = z ^ 2 / (8 * (Real.pi : ℂ)) := by
      field_simp [hpi]; ring
    rw [hratio, hexp, Polynomial.eval_C, mul_comm]
  | succ m ih =>
    obtain ⟨R, hR⟩ := ih
    let R' : Polynomial ℂ :=
      Polynomial.C (1 / (4 * (Real.pi : ℂ))) * Polynomial.X * R + R.derivative
    refine ⟨R', fun z ↦ ?_⟩
    have hd_int := hasDerivAt_integral_pow_mul_cexp_neg_two_pi_sq_add m z
    have hd_fn : HasDerivAt (fun w : ℂ ↦ Complex.exp (w ^ 2 / (8 * Real.pi)) * R.eval w)
        (Complex.exp (z ^ 2 / (8 * Real.pi)) * R'.eval z) z := by
      have hd_sq : HasDerivAt (fun w : ℂ ↦ w ^ 2 / (8 * (Real.pi : ℂ)))
          (z / (4 * (Real.pi : ℂ))) z := by
        have h1 := ((hasDerivAt_pow 2 z).div_const (8 * (Real.pi : ℂ)))
        refine h1.congr_deriv ?_
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast
        field_simp [hpi]
        ring
      have hd_exp := hd_sq.cexp
      have hd_pol := R.hasDerivAt z
      refine (hd_exp.mul hd_pol).congr_deriv ?_
      dsimp only [R']
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
    have hd_int' : HasDerivAt (fun w : ℂ ↦ Complex.exp (w ^ 2 / (8 * Real.pi)) * R.eval w)
        (∫ t : ℝ, (t : ℂ) ^ (m + 1) *
          Complex.exp (-2 * Real.pi * (t : ℂ) ^ 2 + z * (t : ℂ))) z :=
      hd_int.congr_of_eventuallyEq (.of_forall fun w ↦ (hR w).symm)
    exact (hd_int'.unique hd_fn)

/-- **One-dimensional Gaussian moment Fourier transform**: for every `m : ℕ`, there exists
`Q : Polynomial ℂ` such that for all `η : ℝ`,
`∫ t : ℝ, (t : ℂ) ^ m * exp (-2π t² - 2π i t η) = exp (-π / 2 * η²) * Q.eval (η : ℂ)`. -/
theorem integral_pow_mul_cexp_neg_two_pi_sq_sub_I (m : ℕ) :
    ∃ Q : Polynomial ℂ, ∀ η : ℝ,
      (∫ t : ℝ, (t : ℂ) ^ m *
        Complex.exp (-2 * Real.pi * (t : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (t : ℂ) * (η : ℂ))) =
        Complex.exp (-(Real.pi / 2 * (η : ℂ) ^ 2)) * Q.eval (η : ℂ) := by
  obtain ⟨R, hR⟩ := integral_pow_mul_cexp_neg_two_pi_sq_add m
  refine ⟨R.comp (Polynomial.C (-2 * Real.pi * Complex.I) * Polynomial.X), fun η ↦ ?_⟩
  have heq : (fun t : ℝ ↦ (t : ℂ) ^ m *
      Complex.exp (-2 * Real.pi * (t : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (t : ℂ) * (η : ℂ))) =
      fun t : ℝ ↦ (t : ℂ) ^ m *
        Complex.exp (-2 * Real.pi * (t : ℂ) ^ 2 +
          (-2 * Real.pi * Complex.I * (η : ℂ)) * (t : ℂ)) := by
    funext t; congr 2; ring
  rw [heq, hR (-2 * Real.pi * Complex.I * (η : ℂ)), Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  congr 1
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [mul_pow, mul_pow, Complex.I_sq]
  field_simp [hpi]
  ring

private def realPartMvPoly {σ : Type*} (p : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m).re

private def imagPartMvPoly {σ : Type*} (p : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m).im

private lemma eval_realPartMvPoly {σ : Type*} (p : MvPolynomial σ ℂ) (x : σ → ℝ) :
    MvPolynomial.eval x (realPartMvPoly p) =
      (MvPolynomial.eval (fun i ↦ (x i : ℂ)) p).re := by
  dsimp only [realPartMvPoly]
  rw [MvPolynomial.eval_sum]
  conv_rhs => rw [MvPolynomial.as_sum p, MvPolynomial.eval_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  have hprod : (m.prod fun i e ↦ (x i : ℂ) ^ e) = ((m.prod fun i e ↦ x i ^ e : ℝ) : ℂ) := by
    dsimp only [Finsupp.prod]
    push_cast
    rfl
  rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private lemma eval_imagPartMvPoly {σ : Type*} (p : MvPolynomial σ ℂ) (x : σ → ℝ) :
    MvPolynomial.eval x (imagPartMvPoly p) =
      (MvPolynomial.eval (fun i ↦ (x i : ℂ)) p).im := by
  dsimp only [imagPartMvPoly]
  rw [MvPolynomial.eval_sum]
  conv_rhs => rw [MvPolynomial.as_sum p, MvPolynomial.eval_sum, Complex.im_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  have hprod : (m.prod fun i e ↦ (x i : ℂ) ^ e) = ((m.prod fun i e ↦ x i ^ e : ℝ) : ℂ) := by
    dsimp only [Finsupp.prod]
    push_cast
    rfl
  rw [hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

private lemma realPartMvPoly_or_imagPartMvPoly_ne_zero {σ : Type*} {p : MvPolynomial σ ℂ}
    (hp : p ≠ 0) : realPartMvPoly p ≠ 0 ∨ imagPartMvPoly p ≠ 0 := by
  by_contra h
  push Not at h
  apply hp
  ext m
  by_cases hm : m ∈ p.support
  · have hre : (realPartMvPoly p).coeff m = 0 := by rw [h.1]; simp
    have him : (imagPartMvPoly p).coeff m = 0 := by rw [h.2]; simp
    dsimp only [realPartMvPoly] at hre
    dsimp only [imagPartMvPoly] at him
    rw [MvPolynomial.coeff_sum] at hre him
    have hsum_re : (∑ x ∈ p.support, (MvPolynomial.monomial x (p.coeff x).re).coeff m) =
        (p.coeff m).re := by
      classical
      rw [Finset.sum_eq_single m]
      · rw [MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · intro b _ hbm
        rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h hbm]
      · intro hnm; exact False.elim (hnm hm)
    have hsum_im : (∑ x ∈ p.support, (MvPolynomial.monomial x (p.coeff x).im).coeff m) =
        (p.coeff m).im := by
      classical
      rw [Finset.sum_eq_single m]
      · rw [MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · intro b _ hbm
        rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h hbm]
      · intro hnm; exact False.elim (hnm hm)
    rw [hsum_re] at hre
    rw [hsum_im] at him
    exact Complex.ext hre him
  · exact MvPolynomial.notMem_support_iff.mp hm

private lemma star_aeval_ofReal {σ : Type*} (P : MvPolynomial σ ℂ) (u : σ → ℝ) :
    star (MvPolynomial.aeval (fun i ↦ (u i : ℂ)) P) =
      MvPolynomial.eval (fun i ↦ (u i : ℂ)) (MvPolynomial.map (starRingEnd ℂ) P) := by
  rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
  change star (MvPolynomial.eval (fun i ↦ (u i : ℂ)) P) = _
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval_C, MvPolynomial.map_C, MvPolynomial.eval_C, Complex.star_def]
  | add p q hp hq =>
    simp only [map_add, star_add, hp, hq]
  | mul_X p i hp =>
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_X, star_mul', hp, map_mul,
      MvPolynomial.map_X, MvPolynomial.eval_mul, MvPolynomial.eval_X, Complex.star_def,
      Complex.conj_ofReal, mul_comm]

private lemma continuous_aeval_ofReal {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.aeval (fun i ↦ (x i : ℂ)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
    have heq :
        (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.aeval (fun i ↦ (x i : ℂ)) (p + q)) =
        fun x ↦ MvPolynomial.aeval (fun i ↦ (x i : ℂ)) p +
          MvPolynomial.aeval (fun i ↦ (x i : ℂ)) q := by
      funext x; simp
    rw [heq]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hp.mul (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i))

private lemma integrable_cexp_neg_mul_pi_sq_mul_mvPolynomial {d : ℕ} {c : ℝ} (hc : 0 < c)
    (P : MvPolynomial (Fin d) ℂ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-(c * Real.pi * ‖x‖ ^ 2)) * MvPolynomial.aeval (fun i ↦ (x i : ℂ)) P)
      volume := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-(c * Real.pi * ‖x‖ ^ 2)) * MvPolynomial.aeval (fun i ↦ (x i : ℂ)) P) =
      fun x : EuclideanSpace ℝ (Fin d) ↦
        ∑ m ∈ P.support, P.coeff m *
          ∏ j : Fin d, ((x j : ℂ) ^ m j * Complex.exp (-(c * Real.pi * (x j : ℂ) ^ 2))) := by
    funext x
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
    change _ * MvPolynomial.eval (fun i ↦ (x i : ℂ)) P = _
    conv_lhs => rw [MvPolynomial.as_sum P, MvPolynomial.eval_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
        (fun _ _ ↦ by simp),
      Finset.prod_mul_distrib, ← Complex.exp_sum]
    have hexpR : (‖x‖ ^ 2 : ℝ) = ∑ j : Fin d, x j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hexpC : Complex.exp (-(c * (Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)) =
        Complex.exp (∑ j : Fin d, -(c * (Real.pi : ℂ) * (x j : ℂ) ^ 2)) := by
      congr 1
      have hcast := congrArg (Complex.ofReal : ℝ → ℂ) hexpR
      push_cast at hcast ⊢
      rw [hcast, Finset.mul_sum, Finset.sum_neg_distrib]
    rw [hexpC]
    ring
  rw [hfun]
  refine integrable_finset_sum_fun _ fun m _ ↦ Integrable.const_mul ?_ _
  have hcomp : (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∏ j : Fin d, ((x j : ℂ) ^ m j * Complex.exp (-(c * Real.pi * (x j : ℂ) ^ 2)))) =
      (fun u : Fin d → ℝ ↦
        ∏ j : Fin d, ((u j : ℂ) ^ m j * Complex.exp (-(c * Real.pi * (u j : ℂ) ^ 2)))) ∘ e := by
    funext x; rfl
  rw [hcomp, hmp.integrable_comp_emb e.measurableEmbedding,
    MeasureTheory.volume_pi (α := fun _ : Fin d ↦ ℝ)]
  refine Integrable.fintype_prod
    (f := fun j (t : ℝ) ↦ (t : ℂ) ^ m j * Complex.exp (-(c * Real.pi * (t : ℂ) ^ 2)))
    fun j ↦ ?_
  refine (integrable_abs_pow_mul_exp_neg_mul_sq (m j) (mul_pos hc Real.pi_pos)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun t ↦ ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  have hre : (-(c * (Real.pi : ℂ) * (t : ℂ) ^ 2)).re = -(c * Real.pi) * t ^ 2 := by
    rw [show -(c * (Real.pi : ℂ) * (t : ℂ) ^ 2) = ((-(c * Real.pi) * t ^ 2 : ℝ) : ℂ) by
      push_cast; ring]
    exact Complex.ofReal_re _
  rw [hre]

/-- Every polynomial-Gaussian function `x ↦ exp (-π ‖x‖²) * P(x)` belongs to
`L²(EuclideanSpace ℝ (Fin d), ℂ)`. -/
theorem memLp_two_exp_mul_mvPolynomial {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-(Real.pi * ‖x‖ ^ 2)) * MvPolynomial.aeval (fun i ↦ (x i : ℂ)) P) 2
      volume := by
  have hexp_cont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-(Real.pi * ‖x‖ ^ 2)) :=
    Complex.continuous_exp.comp
      ((continuous_const.mul ((Complex.continuous_ofReal.comp continuous_norm).pow 2)).neg)
  have hcont := hexp_cont.mul (continuous_aeval_ofReal P)
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
  let Q : MvPolynomial (Fin d) ℂ := P * MvPolynomial.map (starRingEnd ℂ) P
  have hint := integrable_cexp_neg_mul_pi_sq_mul_mvPolynomial (by norm_num : (0 : ℝ) < 2) Q
  refine hint.norm.congr (.of_forall fun x ↦ ?_)
  dsimp only
  have hre2 : (-(2 * (Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)).re = -2 * Real.pi * ‖x‖ ^ 2 := by
    rw [show -(2 * (Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) = ((-2 * Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ) by
      push_cast; ring]
    exact Complex.ofReal_re _
  have hre1 : (-(Real.pi * (‖x‖ : ℂ) ^ 2)).re = -(Real.pi * ‖x‖ ^ 2) := by
    rw [show -(Real.pi * (‖x‖ : ℂ) ^ 2) = ((-(Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ) by
      push_cast; ring]
    exact Complex.ofReal_re _
  have hlhs : ‖Complex.exp (-(2 * Real.pi * ‖x‖ ^ 2)) *
      MvPolynomial.aeval (fun i ↦ (x i : ℂ)) Q‖ =
      Real.exp (-2 * Real.pi * ‖x‖ ^ 2) *
        ‖MvPolynomial.aeval (fun i ↦ (x i : ℂ)) P‖ ^ 2 := by
    rw [norm_mul, Complex.norm_exp, hre2]
    congr 1
    dsimp only [Q]
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
    change ‖MvPolynomial.eval (fun i ↦ (x i : ℂ)) (P * MvPolynomial.map (starRingEnd ℂ) P)‖ = _
    have haev : MvPolynomial.eval (fun i ↦ (x i : ℂ)) P =
        MvPolynomial.aeval (fun i ↦ (x i : ℂ)) P := by
      rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]; rfl
    rw [MvPolynomial.eval_mul, ← star_aeval_ofReal, haev, ← starRingEnd_apply,
      Complex.mul_conj, Complex.norm_real, Real.norm_of_nonneg (Complex.normSq_nonneg _),
      Complex.normSq_eq_norm_sq]
  have hrhs : ‖Complex.exp (-(Real.pi * ‖x‖ ^ 2)) *
      MvPolynomial.aeval (fun i ↦ (x i : ℂ)) P‖ ^ 2 =
      Real.exp (-2 * Real.pi * ‖x‖ ^ 2) *
        ‖MvPolynomial.aeval (fun i ↦ (x i : ℂ)) P‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_exp, hre1, ← Real.exp_nat_mul]
    congr 2
    ring
  exact hlhs.trans hrhs.symm

private lemma eval_polynomial_eval₂_mvPolynomial {σ : Type*} (ψ : σ → ℂ) (x : σ)
    (p : Polynomial ℂ) :
    MvPolynomial.eval ψ (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X x) p) =
      p.eval (ψ x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add, MvPolynomial.eval_add, Polynomial.eval_add, hp, hq]
  | monomial n a =>
    simp only [Polynomial.eval₂_monomial, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_pow, MvPolynomial.eval_X, Polynomial.eval_monomial]

private lemma eval_mvPolynomial_bind₁ {σ τ : Type*} (f : σ → MvPolynomial τ ℂ)
    (p : MvPolynomial σ ℂ) (x : τ → ℂ) :
    MvPolynomial.eval x (MvPolynomial.bind₁ f p) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval x (f i)) p :=
  MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℂ) x f p

/-- **Polynomial-Gaussian auto-ambiguity structure**: for every `P : MvPolynomial (Fin d) ℂ`,
the pointwise auto-ambiguity of `w₀(x) = exp (-π ‖x‖²) * P(x)` equals
`exp (-(π / 2) * (‖y‖² + ‖η‖²)) * Q(y, η)` for a polynomial `Q : MvPolynomial (Fin d ⊕ Fin d) ℂ`.
-/
theorem exists_mvPolynomial_ambiguity_exp_mul_mvPolynomial {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    ∃ Q : MvPolynomial (Fin d ⊕ Fin d) ℂ,
      ∀ y η : EuclideanSpace ℝ (Fin d),
        ambiguityFun
          (fun x ↦ Complex.exp (-(Real.pi * ‖x‖ ^ 2)) *
            MvPolynomial.aeval (fun i ↦ (x i : ℂ)) P)
          (fun x ↦ Complex.exp (-(Real.pi * ‖x‖ ^ 2)) *
            MvPolynomial.aeval (fun i ↦ (x i : ℂ)) P)
          y η =
          Complex.exp (-(Real.pi / 2 * (‖y‖ ^ 2 + ‖η‖ ^ 2) : ℝ)) *
            MvPolynomial.eval (Sum.elim (fun i ↦ (y i : ℂ)) (fun i ↦ (η i : ℂ))) Q := by
  let Φ₁ : Fin d → MvPolynomial (Fin d ⊕ Fin d) ℂ := fun j ↦
    MvPolynomial.X (Sum.inl j) + MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X (Sum.inr j)
  let Φ₂ : Fin d → MvPolynomial (Fin d ⊕ Fin d) ℂ := fun j ↦
    MvPolynomial.X (Sum.inl j) - MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X (Sum.inr j)
  let F : MvPolynomial (Fin d ⊕ Fin d) ℂ :=
    MvPolynomial.bind₁ Φ₁ P * MvPolynomial.bind₁ Φ₂ (MvPolynomial.map (starRingEnd ℂ) P)
  choose R hR using integral_pow_mul_cexp_neg_two_pi_sq_sub_I
  let Q : MvPolynomial (Fin d ⊕ Fin d) ℂ :=
    ∑ α ∈ F.support, MvPolynomial.C (F.coeff α) *
      (∏ j : Fin d, MvPolynomial.X (Sum.inl j) ^ α (Sum.inr j)) *
      (∏ j : Fin d, Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (Sum.inr j))
        (R (α (Sum.inl j))))
  refine ⟨Q, fun y η ↦ ?_⟩
  rw [ambiguityFun_apply]
  have hpar : ∀ t : EuclideanSpace ℝ (Fin d),
      ‖t + (1 / 2 : ℝ) • y‖ ^ 2 + ‖t - (1 / 2 : ℝ) • y‖ ^ 2 =
        2 * ‖t‖ ^ 2 + 1 / 2 * ‖y‖ ^ 2 := fun t ↦ by
    have hs : ‖(1 / 2 : ℝ) • y‖ = (1 / 2 : ℝ) * ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_add_sq_real t ((1 / 2 : ℝ) • y), norm_sub_sq_real t ((1 / 2 : ℝ) • y),
      sq_nonneg ‖y‖, congrArg (· ^ 2) hs]
  have hint_integrand : (fun t : EuclideanSpace ℝ (Fin d) ↦
      (Complex.exp (-(Real.pi * ‖t + (1 / 2 : ℝ) • y‖ ^ 2)) *
        MvPolynomial.aeval (fun i ↦ ((t + (1 / 2 : ℝ) • y) i : ℂ)) P) *
      star (Complex.exp (-(Real.pi * ‖t - (1 / 2 : ℝ) • y‖ ^ 2)) *
        MvPolynomial.aeval (fun i ↦ ((t - (1 / 2 : ℝ) • y) i : ℂ)) P) *
      Complex.exp (-2 * Real.pi * Complex.I * (⟪t, η⟫_ℝ : ℂ))) =
      fun t : EuclideanSpace ℝ (Fin d) ↦
        ∑ α ∈ F.support,
          (F.coeff α * (∏ j : Fin d, (y j : ℂ) ^ α (Sum.inr j)) *
            Complex.exp (-(Real.pi / 2 * ‖y‖ ^ 2 : ℝ))) *
          ∏ j : Fin d, ((t j : ℂ) ^ α (Sum.inl j) *
            Complex.exp (-2 * Real.pi * (t j : ℂ) ^ 2 -
              2 * Real.pi * Complex.I * (t j : ℂ) * (η j : ℂ))) := by
    funext t
    have hexp_star : star (Complex.exp (-(Real.pi * (‖t - (1 / 2 : ℝ) • y‖ : ℂ) ^ 2))) =
        Complex.exp (-(Real.pi * (‖t - (1 / 2 : ℝ) • y‖ : ℂ) ^ 2)) := by
      rw [show -(Real.pi * (‖t - (1 / 2 : ℝ) • y‖ : ℂ) ^ 2) =
          ((-(Real.pi * ‖t - (1 / 2 : ℝ) • y‖ ^ 2) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Complex.star_def, Complex.conj_ofReal]
    have hexp_prod : Complex.exp (-(Real.pi * (‖t + (1 / 2 : ℝ) • y‖ : ℂ) ^ 2)) *
        Complex.exp (-(Real.pi * (‖t - (1 / 2 : ℝ) • y‖ : ℂ) ^ 2)) *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪t, η⟫_ℝ : ℂ)) =
        Complex.exp (-(Real.pi / 2 * ‖y‖ ^ 2 : ℝ)) *
          ∏ j : Fin d, Complex.exp (-2 * Real.pi * (t j : ℂ) ^ 2 -
            2 * Real.pi * Complex.I * (t j : ℂ) * (η j : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sum, ← Complex.exp_add]
      congr 1
      have hp := congrArg (fun u : ℝ ↦ ((Real.pi * u : ℝ) : ℂ)) (hpar t)
      have htsq : (‖t‖ ^ 2 : ℝ) = ∑ j : Fin d, t j ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      have hinner : (⟪t, η⟫_ℝ : ℝ) = ∑ j : Fin d, t j * η j := by
        simp [PiLp.inner_apply, mul_comm]
      rw [htsq] at hp
      push_cast at hp ⊢
      rw [hinner]
      push_cast
      simp only [Finset.sum_sub_distrib]
      have hp' : -((Real.pi : ℂ) * (‖t + (1 / 2 : ℝ) • y‖ : ℂ) ^ 2) +
          -((Real.pi : ℂ) * (‖t - (1 / 2 : ℝ) • y‖ : ℂ) ^ 2) =
          -(2 * (Real.pi : ℂ) * ∑ j : Fin d, (t j : ℂ) ^ 2) -
            (Real.pi : ℂ) / 2 * (‖y‖ : ℂ) ^ 2 := by
        linear_combination -hp
      rw [hp']
      have hsum1 : ∑ j : Fin d, (-2 * (Real.pi : ℂ) * (t j : ℂ) ^ 2) =
          -(2 * (Real.pi : ℂ) * ∑ j : Fin d, (t j : ℂ) ^ 2) := by
        rw [← Finset.mul_sum]; ring
      have hsum2 : ∑ j : Fin d, 2 * (Real.pi : ℂ) * Complex.I * (t j : ℂ) * (η j : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin d, (t j : ℂ) * (η j : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum1, hsum2]
      ring
    have hpoly : MvPolynomial.aeval (fun i ↦ ((t + (1 / 2 : ℝ) • y) i : ℂ)) P *
        star (MvPolynomial.aeval (fun i ↦ ((t - (1 / 2 : ℝ) • y) i : ℂ)) P) =
        ∑ α ∈ F.support, F.coeff α * (∏ j : Fin d, (t j : ℂ) ^ α (Sum.inl j)) *
          (∏ j : Fin d, (y j : ℂ) ^ α (Sum.inr j)) := by
      let ψ : Fin d ⊕ Fin d → ℂ := Sum.elim (fun j ↦ (t j : ℂ)) (fun j ↦ (y j : ℂ))
      have h1 : MvPolynomial.aeval (fun i ↦ ((t + (1 / 2 : ℝ) • y) i : ℂ)) P =
          MvPolynomial.eval ψ (MvPolynomial.bind₁ Φ₁ P) := by
        rw [MvPolynomial.aeval_def, Algebra.algebraMap_self, eval_mvPolynomial_bind₁]
        exact congrArg (fun g ↦ MvPolynomial.eval g P) (funext fun j ↦ by
          simp only [Φ₁, ψ, MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_C,
            MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul]
          push_cast; ring)
      have h2 : star (MvPolynomial.aeval (fun i ↦ ((t - (1 / 2 : ℝ) • y) i : ℂ)) P) =
          MvPolynomial.eval ψ (MvPolynomial.bind₁ Φ₂ (MvPolynomial.map (starRingEnd ℂ) P)) := by
        rw [star_aeval_ofReal, eval_mvPolynomial_bind₁]
        exact congrArg (fun g ↦ MvPolynomial.eval g (MvPolynomial.map (starRingEnd ℂ) P))
          (funext fun j ↦ by
            simp only [Φ₂, ψ, map_sub, map_mul, MvPolynomial.eval_C,
              MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr, PiLp.sub_apply, PiLp.smul_apply,
              smul_eq_mul]
            push_cast; ring)
      rw [h1, h2]
      change MvPolynomial.eval ψ (MvPolynomial.bind₁ Φ₁ P) *
          MvPolynomial.eval ψ (MvPolynomial.bind₁ Φ₂ (MvPolynomial.map (starRingEnd ℂ) P)) = _
      rw [← MvPolynomial.eval_mul]
      change MvPolynomial.eval ψ F = _
      conv_lhs => rw [MvPolynomial.as_sum F, MvPolynomial.eval_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [MvPolynomial.eval_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
          (fun _ _ ↦ by simp),
        Fintype.prod_sum_type]
      simp only [ψ, Sum.elim_inl, Sum.elim_inr]
      ring
    rw [star_mul, hexp_star]
    rw [show (Complex.exp (-(Real.pi * (‖t + (1 / 2 : ℝ) • y‖ : ℂ) ^ 2)) *
          MvPolynomial.aeval (fun i ↦ ((t + (1 / 2 : ℝ) • y) i : ℂ)) P) *
        (star (MvPolynomial.aeval (fun i ↦ ((t - (1 / 2 : ℝ) • y) i : ℂ)) P) *
          Complex.exp (-(Real.pi * (‖t - (1 / 2 : ℝ) • y‖ : ℂ) ^ 2))) *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪t, η⟫_ℝ : ℂ)) =
        (MvPolynomial.aeval (fun i ↦ ((t + (1 / 2 : ℝ) • y) i : ℂ)) P *
          star (MvPolynomial.aeval (fun i ↦ ((t - (1 / 2 : ℝ) • y) i : ℂ)) P)) *
        (Complex.exp (-(Real.pi * (‖t + (1 / 2 : ℝ) • y‖ : ℂ) ^ 2)) *
          Complex.exp (-(Real.pi * (‖t - (1 / 2 : ℝ) • y‖ : ℂ) ^ 2)) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪t, η⟫_ℝ : ℂ))) by ring,
      hpoly, hexp_prod, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    ring
  rw [hint_integrand]
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let φ : (Fin d ⊕ Fin d →₀ ℕ) → Fin d → ℝ → ℂ := fun α j s ↦
    (s : ℂ) ^ α (Sum.inl j) *
      Complex.exp (-2 * Real.pi * (s : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (s : ℂ) * (η j : ℂ))
  have hφ_int : ∀ α j, Integrable (φ α j) volume := fun α j ↦ by
    have heq : φ α j = fun s : ℝ ↦ (s : ℂ) ^ α (Sum.inl j) *
        Complex.exp (-2 * Real.pi * (s : ℂ) ^ 2 +
          (-2 * Real.pi * Complex.I * (η j : ℂ)) * (s : ℂ)) := by
      funext s; dsimp only [φ]; congr 2; ring
    rw [heq]
    exact integrable_pow_mul_cexp_neg_two_pi_sq_add (α (Sum.inl j)) _
  have hg_int : ∀ α, Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      ∏ j : Fin d, φ α j (t j)) volume := fun α ↦ by
    have hcomp : (fun t : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin d, φ α j (t j)) =
        (fun u : Fin d → ℝ ↦ ∏ j : Fin d, φ α j (u j)) ∘ e := by
      funext t; rfl
    rw [hcomp, hmp.integrable_comp_emb e.measurableEmbedding,
      MeasureTheory.volume_pi (α := fun _ : Fin d ↦ ℝ)]
    exact Integrable.fintype_prod fun j ↦ hφ_int α j
  rw [integral_finset_sum_fun F.support fun α _ ↦ (hg_int α).const_mul _]
  have hterm : ∀ α ∈ F.support,
      (∫ t : EuclideanSpace ℝ (Fin d),
        (F.coeff α * (∏ j : Fin d, (y j : ℂ) ^ α (Sum.inr j)) *
          Complex.exp (-(Real.pi / 2 * ‖y‖ ^ 2 : ℝ))) *
        ∏ j : Fin d, φ α j (t j)) =
      Complex.exp (-(Real.pi / 2 * (‖y‖ ^ 2 + ‖η‖ ^ 2) : ℝ)) *
        (F.coeff α * (∏ j : Fin d, (y j : ℂ) ^ α (Sum.inr j)) *
          (∏ j : Fin d, (R (α (Sum.inl j))).eval (η j : ℂ))) := by
    intro α _
    rw [integral_const_mul]
    have hcomp_int : (∫ t : EuclideanSpace ℝ (Fin d), ∏ j : Fin d, φ α j (t j)) =
        ∫ u : Fin d → ℝ, ∏ j : Fin d, φ α j (u j) :=
      hmp.integral_comp' (fun u : Fin d → ℝ ↦ ∏ j : Fin d, φ α j (u j))
    rw [hcomp_int, MeasureTheory.volume_pi (α := fun _ : Fin d ↦ ℝ),
      integral_fintype_prod_eq_prod]
    have hprod_eval : (∏ j : Fin d, ∫ s : ℝ, φ α j s) =
        Complex.exp (-(Real.pi / 2 * ‖η‖ ^ 2 : ℝ)) *
          ∏ j : Fin d, (R (α (Sum.inl j))).eval (η j : ℂ) := by
      have hpt : ∀ j : Fin d, (∫ s : ℝ, φ α j s) =
          Complex.exp (-(Real.pi / 2 * (η j : ℂ) ^ 2)) * (R (α (Sum.inl j))).eval (η j : ℂ) :=
        fun j ↦ hR (α (Sum.inl j)) (η j)
      simp_rw [hpt]
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
      congr 2
      have hηsq : (‖η‖ ^ 2 : ℝ) = ∑ j : Fin d, η j ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      have hcast := congrArg (Complex.ofReal : ℝ → ℂ) hηsq
      push_cast at hcast ⊢
      rw [hcast, Finset.mul_sum, Finset.sum_neg_distrib]
    rw [hprod_eval]
    have hexp_comb : Complex.exp (-(Real.pi / 2 * ‖y‖ ^ 2 : ℝ)) *
        Complex.exp (-(Real.pi / 2 * ‖η‖ ^ 2 : ℝ)) =
        Complex.exp (-(Real.pi / 2 * (‖y‖ ^ 2 + ‖η‖ ^ 2) : ℝ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    calc F.coeff α * (∏ j : Fin d, (y j : ℂ) ^ α (Sum.inr j)) *
          Complex.exp (-(Real.pi / 2 * ‖y‖ ^ 2 : ℝ)) *
          (Complex.exp (-(Real.pi / 2 * ‖η‖ ^ 2 : ℝ)) *
            ∏ j : Fin d, (R (α (Sum.inl j))).eval (η j : ℂ))
        = (Complex.exp (-(Real.pi / 2 * ‖y‖ ^ 2 : ℝ)) *
            Complex.exp (-(Real.pi / 2 * ‖η‖ ^ 2 : ℝ))) *
          (F.coeff α * (∏ j : Fin d, (y j : ℂ) ^ α (Sum.inr j)) *
            ∏ j : Fin d, (R (α (Sum.inl j))).eval (η j : ℂ)) := by ring
      _ = _ := by rw [hexp_comb]
  calc (∑ α ∈ F.support,
        ∫ t : EuclideanSpace ℝ (Fin d),
          (F.coeff α * (∏ j : Fin d, (y j : ℂ) ^ α (Sum.inr j)) *
            Complex.exp (-(Real.pi / 2 * ‖y‖ ^ 2 : ℝ))) *
          ∏ j : Fin d, ((t j : ℂ) ^ α (Sum.inl j) *
            Complex.exp (-2 * Real.pi * (t j : ℂ) ^ 2 -
              2 * Real.pi * Complex.I * (t j : ℂ) * (η j : ℂ))))
      = ∑ α ∈ F.support,
          Complex.exp (-(Real.pi / 2 * (‖y‖ ^ 2 + ‖η‖ ^ 2) : ℝ)) *
            (F.coeff α * (∏ j : Fin d, (y j : ℂ) ^ α (Sum.inr j)) *
              (∏ j : Fin d, (R (α (Sum.inl j))).eval (η j : ℂ))) :=
        Finset.sum_congr rfl fun α hα ↦ hterm α hα
    _ = Complex.exp (-(Real.pi / 2 * (‖y‖ ^ 2 + ‖η‖ ^ 2) : ℝ)) *
          ∑ α ∈ F.support, F.coeff α * (∏ j : Fin d, (y j : ℂ) ^ α (Sum.inr j)) *
            (∏ j : Fin d, (R (α (Sum.inl j))).eval (η j : ℂ)) := by
        rw [Finset.mul_sum]
    _ = Complex.exp (-(Real.pi / 2 * (‖y‖ ^ 2 + ‖η‖ ^ 2) : ℝ)) *
          MvPolynomial.eval (Sum.elim (fun i ↦ (y i : ℂ)) (fun i ↦ (η i : ℂ))) Q := by
        congr 1
        dsimp only [Q]
        rw [MvPolynomial.eval_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_prod,
          MvPolynomial.eval_pow, MvPolynomial.eval_X, Sum.elim_inl]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        simpa using (eval_polynomial_eval₂_mvPolynomial
          (Sum.elim (fun i ↦ (y i : ℂ)) (fun i ↦ (η i : ℂ))) (Sum.inr j)
          (R (α (Sum.inl j)))).symm

/-- **Almost-everywhere nonvanishing ambiguity of polynomial-Gaussian windows**: for every `d : ℕ`
and every nonzero polynomial `P : MvPolynomial (Fin d) ℂ`, if
`w ∈ L²(EuclideanSpace ℝ (Fin d), ℂ)` agrees a.e. with `x ↦ exp (-π ‖x‖²) * P(x)`, then
`ambiguity w w p.1 p.2 ≠ 0` for almost every
`p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`. -/
theorem ae_ambiguity_self_ne_zero_of_exp_mul_mvPolynomial
    {d : ℕ} {P : MvPolynomial (Fin d) ℂ} (hP : P ≠ 0)
    {w : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hw : (⇑w : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun x ↦
      Complex.exp (-(Real.pi * ‖x‖ ^ 2)) * MvPolynomial.aeval (fun i ↦ (x i : ℂ)) P) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))),
      ambiguity w w p.1 p.2 ≠ 0 := by
  let w₀ : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦
    Complex.exp (-(Real.pi * ‖x‖ ^ 2)) * MvPolynomial.aeval (fun i ↦ (x i : ℂ)) P
  have hw₀ : MemLp w₀ 2 volume := memLp_two_exp_mul_mvPolynomial P
  have hw_eq : w = hw₀.toLp w₀ := Lp.ext (hw.trans hw₀.coeFn_toLp.symm)
  have hamb : ∀ y η : EuclideanSpace ℝ (Fin d), ambiguity w w y η = ambiguityFun w₀ w₀ y η :=
    fun y η ↦ by rw [hw_eq, ambiguity_toLp_eq_ambiguityFun hw₀ hw₀]
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hw_zero : (⇑w : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] 0 := by
      rw [hw0]; exact Lp.coeFn_zero _ _ _
    have hw₀_zero : w₀ =ᵐ[volume] 0 := hw.symm.trans hw_zero
    have haeval : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
        MvPolynomial.aeval (fun i ↦ (x i : ℂ)) P = 0 := hw₀_zero.mono fun x hx ↦ by
      dsimp only [w₀, Pi.zero_apply] at hx
      exact (mul_eq_zero.mp hx).resolve_left (Complex.exp_ne_zero _)
    have hmp_symm : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
    have heval_u : ∀ᵐ u : Fin d → ℝ ∂volume, MvPolynomial.eval (fun i ↦ (u i : ℂ)) P = 0 := by
      filter_upwards [hmp_symm.quasiMeasurePreserving.ae haeval] with u hu
      rw [MvPolynomial.aeval_def, Algebra.algebraMap_self] at hu
      exact hu
    have hfalse : ∀ᵐ u : Fin d → ℝ ∂volume, False := by
      rcases realPartMvPoly_or_imagPartMvPoly_ne_zero hP with hre | him
      · filter_upwards [heval_u, MvPolynomial.ae_eval_ne_zero hre] with u hu hne
        exact hne (by rw [eval_realPartMvPoly, hu, Complex.zero_re])
      · filter_upwards [heval_u, MvPolynomial.ae_eval_ne_zero him] with u hu hne
        exact hne (by rw [eval_imagPartMvPoly, hu, Complex.zero_im])
    have h0 : (volume : Measure (Fin d → ℝ)) Set.univ = 0 := by
      simpa only [ae_iff, not_false_eq_true, Set.ofPred_true] using hfalse
    exact (NeZero.ne (volume : Measure (Fin d → ℝ))) (Measure.measure_univ_eq_zero.mp h0)
  have hnorm_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  obtain ⟨Q, hQ⟩ := exists_mvPolynomial_ambiguity_exp_mul_mvPolynomial P
  have hQ0 : MvPolynomial.eval 0 (realPartMvPoly Q) = ‖w‖ ^ 2 := by
    have h00 := hQ 0 0
    rw [← hamb 0 0, ambiguity_self_zero_zero] at h00
    have hsum0 : Sum.elim (fun i : Fin d ↦ ((0 : EuclideanSpace ℝ (Fin d)) i : ℂ))
        (fun i : Fin d ↦ ((0 : EuclideanSpace ℝ (Fin d)) i : ℂ)) = 0 := by
      funext s; cases s <;> simp
    have hexp0 : Complex.exp (-(Real.pi / 2 *
        (‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2) : ℝ)) =
        1 := by
      simp
    rw [hsum0, hexp0, one_mul] at h00
    rw [eval_realPartMvPoly]
    change (MvPolynomial.eval 0 Q).re = ‖w‖ ^ 2
    rw [← h00, Complex.ofReal_re]
  have hQre_ne : realPartMvPoly Q ≠ 0 :=
    MvPolynomial.ne_zero_of_exists_eval_ne_zero ⟨0, by rw [hQ0]; exact hnorm_pos.ne'⟩
  have hQre_ae : ∀ᵐ z : Fin d ⊕ Fin d → ℝ ∂volume,
      MvPolynomial.eval z (realPartMvPoly Q) ≠ 0 :=
    MvPolynomial.ae_eval_ne_zero hQre_ne
  let e₁ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ≃ᵐ
      (Fin d → ℝ) × (Fin d → ℝ) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  let e₂ : (Fin d → ℝ) × (Fin d → ℝ) ≃ᵐ (Fin d ⊕ Fin d → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d ↦ ℝ)).symm
  have hmp₁ : MeasurePreserving e₁
      (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ))) := by
    rw [Measure.volume_eq_prod (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)),
      Measure.volume_eq_prod (Fin d → ℝ) (Fin d → ℝ)]
    exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
  have hmp₂ : MeasurePreserving e₂
      (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ)))
      (volume : Measure (Fin d ⊕ Fin d → ℝ)) :=
    MeasureTheory.volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin d ⊕ Fin d ↦ ℝ)
  have hψ : MeasurePreserving (e₁.trans e₂)
      (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (volume : Measure (Fin d ⊕ Fin d → ℝ)) := hmp₂.comp hmp₁
  filter_upwards [hψ.quasiMeasurePreserving.ae hQre_ae] with p hp
  have hψp : (e₁.trans e₂) p = Sum.elim (fun i ↦ p.1 i) (fun i ↦ p.2 i) := by
    funext s
    simp only [MeasurableEquiv.coe_trans, Function.comp_apply, e₁, e₂,
      MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.sumPiEquivProdPi_symm_apply]
    cases s <;> rfl
  rw [hψp, eval_realPartMvPoly] at hp
  have hQ_ne : MvPolynomial.eval
      (Sum.elim (fun i ↦ (p.1 i : ℂ)) (fun i ↦ (p.2 i : ℂ))) Q ≠ 0 := by
    intro heq
    apply hp
    change (MvPolynomial.eval
      (fun i ↦ ((Sum.elim (fun j ↦ p.1 j) (fun j ↦ p.2 j)) i : ℂ)) Q).re = 0
    have hfun : (fun i : Fin d ⊕ Fin d ↦
        ((Sum.elim (fun j ↦ p.1 j) (fun j ↦ p.2 j)) i : ℂ)) =
        Sum.elim (fun i ↦ (p.1 i : ℂ)) (fun i ↦ (p.2 i : ℂ)) := by
      funext s; cases s <;> rfl
    rw [hfun, heq, Complex.zero_re]
  rw [hamb p.1 p.2, hQ p.1 p.2]
  exact mul_ne_zero (Complex.exp_ne_zero _) hQ_ne

/-- **Continuous STFT phase retrieval for polynomial-Gaussian windows**: every nonzero
polynomial-Gaussian window `w(x) = exp (-π ‖x‖²) * P(x)` (`P ≠ 0`) achieves continuous STFT
phase retrieval on `L²(EuclideanSpace ℝ (Fin d), ℂ)`. -/
theorem lpPhaseEquiv_of_forall_norm_stft_eq_exp_mul_mvPolynomial
    {d : ℕ} {P : MvPolynomial (Fin d) ℂ} (hP : P ≠ 0)
    {w f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hw : (⇑w : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun x ↦
      Complex.exp (-(Real.pi * ‖x‖ ^ 2)) * MvPolynomial.aeval (fun i ↦ (x i : ℂ)) P)
    (heq : ∀ x ω : EuclideanSpace ℝ (Fin d), ‖stft w f x ω‖ = ‖stft w g x ω‖) :
    Gabor.LpPhaseEquiv f g :=
  lpPhaseEquiv_of_forall_norm_stft_eq
    (ae_ambiguity_self_ne_zero_of_exp_mul_mvPolynomial hP hw) heq

/-- Equivalence form of `lpPhaseEquiv_of_forall_norm_stft_eq_exp_mul_mvPolynomial`. -/
theorem lpPhaseEquiv_iff_forall_norm_stft_eq_exp_mul_mvPolynomial
    {d : ℕ} {P : MvPolynomial (Fin d) ℂ} (hP : P ≠ 0)
    {w f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hw : (⇑w : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun x ↦
      Complex.exp (-(Real.pi * ‖x‖ ^ 2)) * MvPolynomial.aeval (fun i ↦ (x i : ℂ)) P) :
    Gabor.LpPhaseEquiv f g ↔
      ∀ x ω : EuclideanSpace ℝ (Fin d), ‖stft w f x ω‖ = ‖stft w g x ω‖ :=
  lpPhaseEquiv_iff_forall_norm_stft_eq
    (ae_ambiguity_self_ne_zero_of_exp_mul_mvPolynomial hP hw)

/-! #### Non-vacuity and sharpness witnesses -/

/-- Non-Gaussian polynomial-Gaussian witness (`d = 1`, `P = X 0`): the first coordinate-weighted
Gaussian `x ↦ exp (-π ‖x‖²) * x 0` lies in `L²` and has a.e. nonvanishing auto-ambiguity. -/
theorem ae_ambiguity_self_ne_zero_coord_gaussian :
    ∀ᵐ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))),
      ambiguity ((memLp_two_exp_mul_mvPolynomial (MvPolynomial.X (0 : Fin 1))).toLp _)
        ((memLp_two_exp_mul_mvPolynomial (MvPolynomial.X (0 : Fin 1))).toLp _)
        p.1 p.2 ≠ 0 :=
  ae_ambiguity_self_ne_zero_of_exp_mul_mvPolynomial (MvPolynomial.X_ne_zero 0)
    (memLp_two_exp_mul_mvPolynomial (MvPolynomial.X (0 : Fin 1))).coeFn_toLp

/-- Non-Gaussian phase-retrieval witness: the coordinate-weighted Gaussian window `w(x) =
exp (-π ‖x‖²) * x 0` achieves continuous STFT phase retrieval on `L²(EuclideanSpace ℝ (Fin 1))`.
-/
theorem lpPhaseEquiv_of_forall_norm_stft_eq_coord_gaussian
    {f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))}
    (heq : ∀ x ω : EuclideanSpace ℝ (Fin 1),
      ‖stft ((memLp_two_exp_mul_mvPolynomial (MvPolynomial.X (0 : Fin 1))).toLp _) f x ω‖ =
      ‖stft ((memLp_two_exp_mul_mvPolynomial (MvPolynomial.X (0 : Fin 1))).toLp _) g x ω‖) :
    Gabor.LpPhaseEquiv f g :=
  lpPhaseEquiv_of_forall_norm_stft_eq_exp_mul_mvPolynomial (MvPolynomial.X_ne_zero 0)
    (memLp_two_exp_mul_mvPolynomial (MvPolynomial.X (0 : Fin 1))).coeFn_toLp heq

/-- Sharpness witness: when `P = 0` (so `w = 0`), equal STFT magnitudes do not imply
`LpPhaseEquiv`, showing that `P ≠ 0` (and `hw`) cannot be dropped. -/
theorem exists_not_lpPhaseEquiv_zero_window :
    ∃ f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))),
      (∀ x ω : EuclideanSpace ℝ (Fin 1),
        ‖stft (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) f x ω‖ =
        ‖stft (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) g x ω‖) ∧
      ¬ Gabor.LpPhaseEquiv f g := by
  refine ⟨gaussianWindowLp (EuclideanSpace ℝ (Fin 1)),
    (2 : ℂ) • gaussianWindowLp (EuclideanSpace ℝ (Fin 1)), fun x ω ↦ by simp, fun hph ↦ ?_⟩
  obtain ⟨θ, hθ⟩ := (Gabor.lpPhaseEquiv_iff).mp hph
  have hnorm := congrArg norm hθ
  rw [norm_smul, norm_smul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_gaussianWindowLp] at hnorm
  norm_num at hnorm

end PolynomialGaussian

end Euclidean

end Gabor
