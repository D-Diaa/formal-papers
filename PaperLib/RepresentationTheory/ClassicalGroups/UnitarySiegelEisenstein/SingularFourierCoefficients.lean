module

public import PaperLib.RepresentationTheory.ClassicalGroups.UnitarySiegelEisenstein.RegularizingOperator
public import PaperLib.RepresentationTheory.ClassicalGroups.UnitarySiegelEisenstein.SiegelFourierRank
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Singular Fourier Coefficients, Weil-Range Submodules, and Degenerate Principal Series

This module develops the Hermitian Gram-matrix rank barrier, the parabolic Weil representation
action at the Siegel-Weil point $s_0 = (m - n) / 2$, the Rallis map into the degenerate principal
series $I_n(s_0, \chi_V)$ and its Weil-range image $R_n(V)$, unconditional vanishing of singular
Fourier coefficients of rank strictly exceeding $m$, and the ascending rank filtration and local
socle/irreducibility structure of $I_n(s, \chi)$. All theorems are proved unconditionally from
standard Lean axioms.

## Main declarations

* **Section 1 (Hermitian Gram matrices and sharp rank bound)**: `hermGramMatrix`,
  `hermGramMatrix_mul_right`, `hermGramMatrix_unitary_left`, `rank_hermGramMatrix_le_dim`,
  `rank_hermGramMatrix_le_form`, `IsRepresentedBy`, `gramFiber`,
  `not_isRepresentedBy_of_rank_gt`, `gramFiber_eq_empty_of_rank_gt`,
  `isRepresentedBy_hermCongruence`.
* **Section 2 (Parabolic Weil action and Rallis submodule `R_n(V)`)**:
  `siegelWeilPoint_add_half`, `siegelFactor_siegelWeilPoint`, `weilUnipotentAction`,
  `weilLeviAction`, `weilLeviAction_weilUnipotentAction`, `rallisSection`, `rallisMap`,
  `rallisMap_equivariant`, `rallisImage`, `rallisImage_mul_invariant`.
* **Section 3 (Fourier coefficient vanishing, rank filtration, and local socle)**:
  `hermChar`, `hermChar_orthogonality`, `thetaFiniteSum`, `siegelFourierCoeff_thetaFiniteSum`,
  `siegelFourierCoeff_thetaFiniteSum_eq_zero_of_rank_gt`,
  `siegelFourierCoeff_eq_zero_of_gram_support_rank_gt`, `vanishingAboveRank`,
  `vanishingAboveRank_mono`, `vanishingAboveRank_top`, `rallisImage_le_vanishingAboveRank`,
  `rallisImage_lt_top_of_fullRank_coeff`, `IsGInvariantSubmodule`, `IsIrreducibleGSubmodule`,
  `rallisImage_isGInvariant`, `isIrreducible_rallisImage_of_cyclic_equivariant`,
  `eq_rallisImage_of_le_of_isIrreducible`, `fullRank_functional_factors_through_quotient`.

## References

* Daniel Bump, *Automorphic Forms and Representations*, Cambridge University Press, 1997
  (DOI: `10.1017/cbo9780511609572`).
* Stephen S. Kudla and Stephen Rallis, *Degenerate principal series and invariant distributions*,
  1990 (DOI: `10.1007/bf02764727`).
* Stephen S. Kudla and Stephen Rallis, *Ramified degenerate principal series representations for
  Sp(n)*, 1992 (DOI: `10.1007/bf02808058`).
* Atsushi Ichino, *A regularized Siegel-Weil formula for unitary groups*, 2004
  (DOI: `10.1007/s00209-003-0580-5`).
-/

public section

open Matrix MeasureTheory

namespace PaperLib.UnitarySiegelEisenstein

/-! ### Section 1: Hermitian Gram Matrices and Sharp Rank Bound -/

section HermitianGram

variable {m n : ℕ} {E : Type*} [CommRing E] [StarRing E]

/-- The Hermitian Gram matrix $T_H(x) = x^{\mathrm{H}} H x \in \mathrm{Herm}_n(E)$ associated to
an $m \times m$ Hermitian form $H$ and an $m \times n$ matrix $x$. -/
def hermGramMatrix (H : HermitianMat m E) (x : Matrix (Fin m) (Fin n) E) : HermitianMat n E :=
  ⟨xᴴ * H.1 * x, by
    rw [mem_hermitianMat_iff]
    change (xᴴ * H.1 * x)ᴴ = xᴴ * H.1 * x
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, hermitianMat_conjTranspose H]⟩

theorem hermGramMatrix_def (H : HermitianMat m E) (x : Matrix (Fin m) (Fin n) E) :
    hermGramMatrix H x =
      ⟨xᴴ * H.1 * x, by
        rw [mem_hermitianMat_iff]
        change (xᴴ * H.1 * x)ᴴ = xᴴ * H.1 * x
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, hermitianMat_conjTranspose H]⟩ := by
  rfl

@[simp] theorem hermGramMatrix_coe (H : HermitianMat m E) (x : Matrix (Fin m) (Fin n) E) :
    (hermGramMatrix H x : Matrix (Fin n) (Fin n) E) = xᴴ * H.1 * x := by
  rfl

@[simp] theorem hermGramMatrix_zero (H : HermitianMat m E) :
    hermGramMatrix H (0 : Matrix (Fin m) (Fin n) E) = 0 := by
  ext i j
  simp

@[simp] theorem hermGramMatrix_zero_form (x : Matrix (Fin m) (Fin n) E) :
    hermGramMatrix (0 : HermitianMat m E) x = 0 := by
  ext i j
  simp

/-- Right multiplication by $a \in M_n(E)$ acts on Gram matrices by Hermitian congruence by
$a^{\mathrm{H}}$: $T_H(xa) = a^{\mathrm{H}} T_H(x) a$. -/
theorem hermGramMatrix_mul_right (H : HermitianMat m E) (x : Matrix (Fin m) (Fin n) E)
    (a : Matrix (Fin n) (Fin n) E) :
    hermGramMatrix H (x * a) = hermCongruence aᴴ (hermGramMatrix H x) := by
  ext i j
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Left invariance of the Hermitian Gram matrix under the unitary group
$U(H) = \{ h \in \mathrm{GL}_m(E) \mid h H h^{\mathrm{H}} = H \}$ via
$x \mapsto h^{\mathrm{H}} x$. -/
theorem hermGramMatrix_unitary_left (H : HermitianMat m E) {h : GL (Fin m) E}
    (hh : h ∈ UnitarySimilitude.U H.1) (x : Matrix (Fin m) (Fin n) E) :
    hermGramMatrix H (h.valᴴ * x) = hermGramMatrix H x := by
  have hU : h.val * H.1 * h.valᴴ = H.1 := UnitarySimilitude.mem_U_iff.mp hh
  apply Subtype.ext
  calc (hermGramMatrix H (h.valᴴ * x) : Matrix (Fin n) (Fin n) E)
      = (h.valᴴ * x)ᴴ * H.1 * (h.valᴴ * x) := rfl
    _ = xᴴ * (h.val * H.1 * h.valᴴ) * x := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = xᴴ * H.1 * x := by rw [hU]

/-- Left action form of $U(H)$-invariance of the Hermitian Gram matrix via
$x \mapsto (h^{-1})^{\mathrm{H}} x$. -/
theorem hermGramMatrix_unitary_inv_left (H : HermitianMat m E) {h : GL (Fin m) E}
    (hh : h ∈ UnitarySimilitude.U H.1) (x : Matrix (Fin m) (Fin n) E) :
    hermGramMatrix H ((h⁻¹).valᴴ * x) = hermGramMatrix H x :=
  hermGramMatrix_unitary_left H ((UnitarySimilitude.U H.1).inv_mem hh) x

/-- Left invariance under any matrix $h \in M_m(E)$ satisfying $h^{\mathrm{H}} H h = H$. -/
theorem hermGramMatrix_mul_left_of_conjTranspose (H : HermitianMat m E)
    {h : Matrix (Fin m) (Fin m) E} (hh : hᴴ * H.1 * h = H.1)
    (x : Matrix (Fin m) (Fin n) E) :
    hermGramMatrix H (h * x) = hermGramMatrix H x := by
  apply Subtype.ext
  calc (hermGramMatrix H (h * x) : Matrix (Fin n) (Fin n) E)
      = (h * x)ᴴ * H.1 * (h * x) := rfl
    _ = xᴴ * (hᴴ * H.1 * h) * x := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = xᴴ * H.1 * x := by rw [hh]

/-- Predicate asserting that an $n \times n$ Hermitian matrix $\beta$ is represented by the
$m$-dimensional Hermitian form $H$: there exists $x \in M_{m, n}(E)$ with
$x^{\mathrm{H}} H x = \beta$. -/
def IsRepresentedBy (H : HermitianMat m E) (β : HermitianMat n E) : Prop :=
  ∃ x : Matrix (Fin m) (Fin n) E, hermGramMatrix H x = β

theorem isRepresentedBy_def (H : HermitianMat m E) (β : HermitianMat n E) :
    IsRepresentedBy H β ↔ ∃ x : Matrix (Fin m) (Fin n) E, hermGramMatrix H x = β :=
  Iff.rfl

@[grind =] theorem isRepresentedBy_iff {H : HermitianMat m E} {β : HermitianMat n E} :
    IsRepresentedBy H β ↔ ∃ x : Matrix (Fin m) (Fin n) E, hermGramMatrix H x = β :=
  Iff.rfl

/-- The representation fiber $\{ x \in M_{m, n}(E) \mid x^{\mathrm{H}} H x = \beta \}$. -/
def gramFiber (H : HermitianMat m E) (β : HermitianMat n E) : Set (Matrix (Fin m) (Fin n) E) :=
  { x | hermGramMatrix H x = β }

theorem gramFiber_def (H : HermitianMat m E) (β : HermitianMat n E) :
    gramFiber H β = { x | hermGramMatrix H x = β } := by
  rfl

@[simp, grind =] theorem mem_gramFiber_iff {H : HermitianMat m E} {β : HermitianMat n E}
    {x : Matrix (Fin m) (Fin n) E} :
    x ∈ gramFiber H β ↔ hermGramMatrix H x = β :=
  Iff.rfl

/-- A Hermitian matrix $\beta$ is represented by $H$ if and only if its Gram fiber is nonempty. -/
theorem isRepresentedBy_iff_gramFiber_nonempty (H : HermitianMat m E) (β : HermitianMat n E) :
    IsRepresentedBy H β ↔ (gramFiber H β).Nonempty :=
  Iff.rfl

/-- The zero Hermitian matrix is always represented by any Hermitian form $H$. -/
theorem isRepresentedBy_zero (H : HermitianMat m E) :
    IsRepresentedBy H (0 : HermitianMat n E) :=
  ⟨0, hermGramMatrix_zero H⟩

/-- Representability is preserved under arbitrary Hermitian congruence $a \beta a^{\mathrm{H}}$. -/
theorem isRepresentedBy_hermCongruence_of_isRepresentedBy (H : HermitianMat m E)
    {β : HermitianMat n E} (a : Matrix (Fin n) (Fin n) E) (hβ : IsRepresentedBy H β) :
    IsRepresentedBy H (hermCongruence a β) := by
  rcases hβ with ⟨x, rfl⟩
  refine ⟨x * aᴴ, ?_⟩
  rw [hermGramMatrix_mul_right, Matrix.conjTranspose_conjTranspose]

/-- Representability by $H$ is invariant under $\mathrm{GL}_n(E)$-congruence. -/
theorem isRepresentedBy_hermCongruence (H : HermitianMat m E) (β : HermitianMat n E)
    (a : GL (Fin n) E) :
    IsRepresentedBy H (hermCongruence a.val β) ↔ IsRepresentedBy H β := by
  constructor
  · intro h
    have hinv := isRepresentedBy_hermCongruence_of_isRepresentedBy H a⁻¹.val h
    rwa [← hermCongruence_mul, Units.inv_mul, hermCongruence_one] at hinv
  · exact isRepresentedBy_hermCongruence_of_isRepresentedBy H a.val

/-- The unitary group $U(H)$ preserves every Gram fiber via $x \mapsto h^{\mathrm{H}} x$. -/
theorem unitary_mem_gramFiber (H : HermitianMat m E) (β : HermitianMat n E)
    {h : GL (Fin m) E} (hh : h ∈ UnitarySimilitude.U H.1)
    {x : Matrix (Fin m) (Fin n) E} (hx : x ∈ gramFiber H β) :
    h.valᴴ * x ∈ gramFiber H β := by
  rw [mem_gramFiber_iff, hermGramMatrix_unitary_left H hh x]
  exact hx

end HermitianGram

section HermitianGramRank

variable {m n : ℕ} {E : Type*} [Field E] [StarRing E]

/-- The rank of a Gram matrix $x^{\mathrm{H}} H x$ is bounded above by the rank of $x$. -/
theorem rank_hermGramMatrix_le_right (H : HermitianMat m E) (x : Matrix (Fin m) (Fin n) E) :
    (hermGramMatrix H x).1.rank ≤ x.rank := by
  rw [hermGramMatrix_coe]
  exact Matrix.rank_mul_le_right (xᴴ * H.1) x

/-- **Sharp Dimension Rank Bound**: for any $m \times m$ Hermitian form $H$ over a field $E$
and any $x \in M_{m, n}(E)$, $\mathrm{rk}(x^{\mathrm{H}} H x) \le m$. -/
theorem rank_hermGramMatrix_le_dim (H : HermitianMat m E) (x : Matrix (Fin m) (Fin n) E) :
    (hermGramMatrix H x).1.rank ≤ m :=
  le_trans (rank_hermGramMatrix_le_right H x) (Matrix.rank_le_height x)

/-- **Form-Rank Upper Bound**: for any $m \times m$ Hermitian form $H$ over a field $E$ and any
$x \in M_{m, n}(E)$, $\mathrm{rk}(x^{\mathrm{H}} H x) \le \mathrm{rk}(H)$. -/
theorem rank_hermGramMatrix_le_form (H : HermitianMat m E) (x : Matrix (Fin m) (Fin n) E) :
    (hermGramMatrix H x).1.rank ≤ H.1.rank := by
  rw [hermGramMatrix_coe]
  calc (xᴴ * H.1 * x).rank
      ≤ (xᴴ * H.1).rank := Matrix.rank_mul_le_left (xᴴ * H.1) x
    _ ≤ H.1.rank := Matrix.rank_mul_le_right xᴴ H.1

/-- **Rank Barrier for Representability**: no Hermitian matrix $\beta \in \mathrm{Herm}_n(E)$ of
rank strictly greater than $m$ is represented by an $m$-dimensional Hermitian form $H$. -/
theorem not_isRepresentedBy_of_rank_gt {H : HermitianMat m E} {β : HermitianMat n E}
    (hβ : m < β.1.rank) : ¬ IsRepresentedBy H β := by
  rintro ⟨x, rfl⟩
  exact Nat.not_lt.mpr (rank_hermGramMatrix_le_dim H x) hβ

/-- No Hermitian matrix $\beta$ of rank strictly greater than $\mathrm{rk}(H)$ is represented by
$H$. -/
theorem not_isRepresentedBy_of_form_rank_gt {H : HermitianMat m E} {β : HermitianMat n E}
    (hβ : H.1.rank < β.1.rank) : ¬ IsRepresentedBy H β := by
  rintro ⟨x, rfl⟩
  exact Nat.not_lt.mpr (rank_hermGramMatrix_le_form H x) hβ

/-- Every Hermitian matrix $\beta$ of rank strictly greater than $m$ has empty Gram fiber. -/
theorem gramFiber_eq_empty_of_rank_gt {H : HermitianMat m E} {β : HermitianMat n E}
    (hβ : m < β.1.rank) : gramFiber H β = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  exact not_isRepresentedBy_of_rank_gt hβ ⟨x, hx⟩

end HermitianGramRank

/-! ### Section 2: Parabolic Weil Action, Siegel-Weil Exponent Matching, and Rallis Submodule -/

section ParabolicWeilAction

/-- Exact exponent matching at the Siegel-Weil point $s_0 = (m - n) / 2$:
$s_0 + n / 2 = m / 2$. -/
@[simp] theorem siegelWeilPoint_add_half (m n : ℕ) :
    siegelWeilPoint m n + (n : ℂ) / 2 = (m : ℂ) / 2 := by
  rw [siegelWeilPoint_def]
  ring

/-- The Siegel parabolic induction factor at the Siegel-Weil point $s_0 = (m - n) / 2$ matches
the parabolic Weil Levi factor $\chi(p)\,|\nu(p)|^{m/2}$. -/
theorem siegelFactor_siegelWeilPoint {G : Type*} [Group G] (P : Subgroup G)
    (χ : P →* ℂˣ) (ν : P →* ℝˣ) (m n : ℕ) (p : P) :
    siegelFactor P χ ν n (siegelWeilPoint m n) p =
      (χ p : ℂ) * (((|(ν p : ℝ)| : ℝ) : ℂ) ^ ((m : ℂ) / 2)) := by
  rw [siegelFactor_def, siegelWeilPoint_add_half]

variable {m n : ℕ} {E : Type*} [CommRing E] [StarRing E]

/-- Unipotent parabolic Weil action on functions $\Phi : M_{m, n}(E) \to \mathbb{C}$:
$(\omega(u(b)) \Phi)(x) = \psi(\mathrm{tr}(b\, x^{\mathrm{H}} H x))\,\Phi(x)$. -/
def weilUnipotentAction (H : HermitianMat m E) (ψ : E → ℂ) (b : HermitianMat n E)
    (Φ : Matrix (Fin m) (Fin n) E → ℂ) : Matrix (Fin m) (Fin n) E → ℂ :=
  fun x => ψ (hermTracePairing b (hermGramMatrix H x)) * Φ x

theorem weilUnipotentAction_def (H : HermitianMat m E) (ψ : E → ℂ) (b : HermitianMat n E)
    (Φ : Matrix (Fin m) (Fin n) E → ℂ) :
    weilUnipotentAction H ψ b Φ =
      fun x => ψ (hermTracePairing b (hermGramMatrix H x)) * Φ x := by
  rfl

@[simp] theorem weilUnipotentAction_apply (H : HermitianMat m E) (ψ : E → ℂ)
    (b : HermitianMat n E) (Φ : Matrix (Fin m) (Fin n) E → ℂ) (x : Matrix (Fin m) (Fin n) E) :
    weilUnipotentAction H ψ b Φ x = ψ (hermTracePairing b (hermGramMatrix H x)) * Φ x := by
  rfl

/-- Identity law for the unipotent Weil action when $\psi(0) = 1$. -/
theorem weilUnipotentAction_zero (H : HermitianMat m E) (ψ : E → ℂ) (hψ0 : ψ 0 = 1)
    (Φ : Matrix (Fin m) (Fin n) E → ℂ) :
    weilUnipotentAction H ψ 0 Φ = Φ := by
  funext x
  rw [weilUnipotentAction_apply, hermTracePairing_comm, hermTracePairing_zero_right, hψ0, one_mul]

/-- Group action composition law for the unipotent Weil action under an additive character
$\psi$. -/
theorem weilUnipotentAction_add (H : HermitianMat m E) (ψ : E → ℂ)
    (hψadd : ∀ u v : E, ψ (u + v) = ψ u * ψ v)
    (b₁ b₂ : HermitianMat n E) (Φ : Matrix (Fin m) (Fin n) E → ℂ) :
    weilUnipotentAction H ψ (b₁ + b₂) Φ =
      weilUnipotentAction H ψ b₁ (weilUnipotentAction H ψ b₂ Φ) := by
  funext x
  rw [weilUnipotentAction_apply, weilUnipotentAction_apply, weilUnipotentAction_apply,
    hermTracePairing_add_left, hψadd, mul_assoc]

/-- Evaluation at $x = 0$ is invariant under the unipotent Weil action whenever $\psi(0) = 1$. -/
theorem weilUnipotentAction_eval_zero (H : HermitianMat m E) (ψ : E → ℂ) (hψ0 : ψ 0 = 1)
    (b : HermitianMat n E) (Φ : Matrix (Fin m) (Fin n) E → ℂ) :
    weilUnipotentAction H ψ b Φ 0 = Φ 0 := by
  rw [weilUnipotentAction_apply, hermGramMatrix_zero, hermTracePairing_zero_right, hψ0, one_mul]

/-- Levi parabolic Weil action on functions $\Phi : M_{m, n}(E) \to \mathbb{C}$:
$(\omega(m(a)) \Phi)(x) = \chi_V(a)\,|\nu(a)|^{m/2}\,\Phi(x a)$. -/
noncomputable def weilLeviAction (χ_V : GL (Fin n) E →* ℂˣ) (ν : GL (Fin n) E →* ℝˣ) (m : ℕ)
    (a : GL (Fin n) E) (Φ : Matrix (Fin m) (Fin n) E → ℂ) : Matrix (Fin m) (Fin n) E → ℂ :=
  fun x => (χ_V a : ℂ) * (((|(ν a : ℝ)| : ℝ) : ℂ) ^ ((m : ℂ) / 2)) * Φ (x * a.val)

omit [StarRing E] in
theorem weilLeviAction_def (χ_V : GL (Fin n) E →* ℂˣ) (ν : GL (Fin n) E →* ℝˣ) (m : ℕ)
    (a : GL (Fin n) E) (Φ : Matrix (Fin m) (Fin n) E → ℂ) :
    weilLeviAction χ_V ν m a Φ =
      fun x => (χ_V a : ℂ) * (((|(ν a : ℝ)| : ℝ) : ℂ) ^ ((m : ℂ) / 2)) * Φ (x * a.val) := by
  rfl

omit [StarRing E] in
@[simp] theorem weilLeviAction_apply (χ_V : GL (Fin n) E →* ℂˣ) (ν : GL (Fin n) E →* ℝˣ) (m : ℕ)
    (a : GL (Fin n) E) (Φ : Matrix (Fin m) (Fin n) E → ℂ) (x : Matrix (Fin m) (Fin n) E) :
    weilLeviAction χ_V ν m a Φ x =
      (χ_V a : ℂ) * (((|(ν a : ℝ)| : ℝ) : ℂ) ^ ((m : ℂ) / 2)) * Φ (x * a.val) := by
  rfl

omit [StarRing E] in
/-- Identity law for the Levi Weil action. -/
@[simp] theorem weilLeviAction_one (χ_V : GL (Fin n) E →* ℂˣ) (ν : GL (Fin n) E →* ℝˣ) (m : ℕ)
    (Φ : Matrix (Fin m) (Fin n) E → ℂ) :
    weilLeviAction χ_V ν m 1 Φ = Φ := by
  funext x
  simp [weilLeviAction_apply]

omit [StarRing E] in
/-- Multiplicativity of the Levi Weil action: $\omega(m(a_1 a_2)) = \omega(m(a_1)) \circ
\omega(m(a_2))$. -/
theorem weilLeviAction_mul (χ_V : GL (Fin n) E →* ℂˣ) (ν : GL (Fin n) E →* ℝˣ) (m : ℕ)
    (a₁ a₂ : GL (Fin n) E) (Φ : Matrix (Fin m) (Fin n) E → ℂ) :
    weilLeviAction χ_V ν m (a₁ * a₂) Φ =
      weilLeviAction χ_V ν m a₁ (weilLeviAction χ_V ν m a₂ Φ) := by
  funext x
  simp only [weilLeviAction_apply, map_mul, Units.val_mul, abs_mul, Complex.ofReal_mul,
    Matrix.mul_assoc]
  rw [Complex.mul_cpow_ofReal_nonneg (abs_nonneg _) (abs_nonneg _)]
  ring

/-- Semidirect commutation law for the parabolic Weil action matching
$m(a)\, u(b) = u(a b a^{\mathrm{H}})\, m(a)$:
$\omega(m(a)) \circ \omega(u(b)) = \omega(u(a b a^{\mathrm{H}})) \circ \omega(m(a))$. -/
theorem weilLeviAction_weilUnipotentAction (H : HermitianMat m E) (ψ : E → ℂ)
    (χ_V : GL (Fin n) E →* ℂˣ) (ν : GL (Fin n) E →* ℝˣ)
    (a : GL (Fin n) E) (b : HermitianMat n E) (Φ : Matrix (Fin m) (Fin n) E → ℂ) :
    weilLeviAction χ_V ν m a (weilUnipotentAction H ψ b Φ) =
      weilUnipotentAction H ψ (hermCongruence a.val b) (weilLeviAction χ_V ν m a Φ) := by
  funext x
  simp only [weilLeviAction_apply, weilUnipotentAction_apply, hermGramMatrix_mul_right,
    hermTracePairing_congruence, Matrix.conjTranspose_conjTranspose]
  ring

/-- Conjugate form of the parabolic Weil commutation law:
$\omega(m(a)) \circ \omega(u(b)) \circ \omega(m(a))^{-1} = \omega(u(a b a^{\mathrm{H}}))$. -/
theorem weilLeviAction_conj_weilUnipotentAction (H : HermitianMat m E) (ψ : E → ℂ)
    (χ_V : GL (Fin n) E →* ℂˣ) (ν : GL (Fin n) E →* ℝˣ)
    (a : GL (Fin n) E) (b : HermitianMat n E) (Φ : Matrix (Fin m) (Fin n) E → ℂ) :
    weilLeviAction χ_V ν m a (weilUnipotentAction H ψ b (weilLeviAction χ_V ν m a⁻¹ Φ)) =
      weilUnipotentAction H ψ (hermCongruence a.val b) Φ := by
  rw [weilLeviAction_weilUnipotentAction, ← weilLeviAction_mul, mul_inv_cancel, weilLeviAction_one]

omit [StarRing E] in
/-- Evaluation at $x = 0$ under the Levi Weil action extracts the Siegel-Weil factor
$\chi_V(a)\,|\nu(a)|^{m/2}$. -/
theorem weilLeviAction_eval_zero (χ_V : GL (Fin n) E →* ℂˣ) (ν : GL (Fin n) E →* ℝˣ)
    (m : ℕ) (a : GL (Fin n) E) (Φ : Matrix (Fin m) (Fin n) E → ℂ) :
    weilLeviAction χ_V ν m a Φ 0 =
      (χ_V a : ℂ) * (((|(ν a : ℝ)| : ℝ) : ℂ) ^ ((m : ℂ) / 2)) * Φ 0 := by
  simp [weilLeviAction_apply]

/-- Combined parabolic evaluation at $x = 0$ matching `siegelFactor` at `siegelWeilPoint m n`. -/
theorem weilParabolic_eval_zero (H : HermitianMat m E) (ψ : E → ℂ) (hψ0 : ψ 0 = 1)
    (χ_V : GL (Fin n) E →* ℂˣ) (ν : GL (Fin n) E →* ℝˣ)
    (χ_P : siegelParabolic n E →* ℂˣ) (ν_P : siegelParabolic n E →* ℝˣ)
    (b : HermitianMat n E) (a : GL (Fin n) E)
    (hχ : χ_P ⟨siegelUnipotent b * siegelLeviHom n E a,
      (siegelParabolic n E).mul_mem (siegelUnipotent_mem_siegelParabolic b)
        (siegelLeviHom_mem_siegelParabolic a)⟩ = χ_V a)
    (hν : ν_P ⟨siegelUnipotent b * siegelLeviHom n E a,
      (siegelParabolic n E).mul_mem (siegelUnipotent_mem_siegelParabolic b)
        (siegelLeviHom_mem_siegelParabolic a)⟩ = ν a)
    (Φ : Matrix (Fin m) (Fin n) E → ℂ) :
    weilUnipotentAction H ψ b (weilLeviAction χ_V ν m a Φ) 0 =
      siegelFactor (siegelParabolic n E) χ_P ν_P n (siegelWeilPoint m n)
        ⟨siegelUnipotent b * siegelLeviHom n E a,
          (siegelParabolic n E).mul_mem (siegelUnipotent_mem_siegelParabolic b)
            (siegelLeviHom_mem_siegelParabolic a)⟩ * Φ 0 := by
  rw [weilUnipotentAction_eval_zero H ψ hψ0, weilLeviAction_eval_zero,
    siegelFactor_siegelWeilPoint, hχ, hν]

end ParabolicWeilAction

section RallisMap

variable {G W : Type*} [Group G] [AddCommGroup W] [Module ℂ W]
variable (P : Subgroup G) (χ : P →* ℂˣ) (ν : P →* ℝˣ) (m n : ℕ)

/-- The raw Rallis section $g \mapsto \mathrm{ev}_0(\omega(g)\,\Phi)$ associated to a
$G$-representation $\omega$ and an evaluation functional $\mathrm{ev}_0 : W \to \mathbb{C}$. -/
def rallisSection (ω : Representation ℂ G W) (ev₀ : W →ₗ[ℂ] ℂ) (Φ : W) : G → ℂ :=
  fun g => ev₀ (ω g Φ)

theorem rallisSection_def (ω : Representation ℂ G W) (ev₀ : W →ₗ[ℂ] ℂ) (Φ : W) :
    rallisSection ω ev₀ Φ = fun g => ev₀ (ω g Φ) := by
  rfl

@[simp] theorem rallisSection_apply (ω : Representation ℂ G W) (ev₀ : W →ₗ[ℂ] ℂ) (Φ : W)
    (g : G) : rallisSection ω ev₀ Φ g = ev₀ (ω g Φ) := by
  rfl

/-- Whenever $\mathrm{ev}_0$ transforms on the left by `siegelFactor` at the Siegel-Weil point
$s_0 = (m - n) / 2$, every Rallis section lies in $I_n(s_0, \chi)$. -/
theorem rallisSection_mem_siegelSection (ω : Representation ℂ G W) (ev₀ : W →ₗ[ℂ] ℂ)
    (hP : ∀ (p : P) (Φ : W),
      ev₀ (ω (p : G) Φ) = siegelFactor P χ ν n (siegelWeilPoint m n) p * ev₀ Φ)
    (Φ : W) :
    rallisSection ω ev₀ Φ ∈ SiegelSection G P χ ν n (siegelWeilPoint m n) := by
  rw [mem_siegelSection_iff]
  intro p g
  rw [rallisSection_apply, rallisSection_apply, map_mul, mul_apply_eq_comp, hP p (ω g Φ)]

/-- The $\mathbb{C}$-linear Rallis map $\Phi \mapsto (g \mapsto \mathrm{ev}_0(\omega(g)\Phi))$
from $W$ into the degenerate principal series $I_n(s_0, \chi)$ at $s_0 = (m - n) / 2$. -/
noncomputable def rallisMap (ω : Representation ℂ G W) (ev₀ : W →ₗ[ℂ] ℂ)
    (hP : ∀ (p : P) (Φ : W),
      ev₀ (ω (p : G) Φ) = siegelFactor P χ ν n (siegelWeilPoint m n) p * ev₀ Φ) :
    W →ₗ[ℂ] SiegelSection G P χ ν n (siegelWeilPoint m n) where
  toFun Φ := ⟨rallisSection ω ev₀ Φ, rallisSection_mem_siegelSection P χ ν m n ω ev₀ hP Φ⟩
  map_add' Φ₁ Φ₂ := by
    ext g
    simp [rallisSection_apply]
  map_smul' c Φ := by
    ext g
    simp [rallisSection_apply]

@[simp] theorem rallisMap_apply_coe (ω : Representation ℂ G W) (ev₀ : W →ₗ[ℂ] ℂ)
    (hP : ∀ (p : P) (Φ : W),
      ev₀ (ω (p : G) Φ) = siegelFactor P χ ν n (siegelWeilPoint m n) p * ev₀ Φ)
    (Φ : W) (g : G) :
    ((rallisMap P χ ν m n ω ev₀ hP Φ : SiegelSection G P χ ν n (siegelWeilPoint m n)) : G → ℂ) g =
      ev₀ (ω g Φ) := by
  rfl

/-- $G$-equivariance of the Rallis map: $\lambda(\omega(g)\Phi) = R(g)\,\lambda(\Phi)$. -/
theorem rallisMap_equivariant (ω : Representation ℂ G W) (ev₀ : W →ₗ[ℂ] ℂ)
    (hP : ∀ (p : P) (Φ : W),
      ev₀ (ω (p : G) Φ) = siegelFactor P χ ν n (siegelWeilPoint m n) p * ev₀ Φ)
    (g : G) (Φ : W) :
    rallisMap P χ ν m n ω ev₀ hP (ω g Φ) =
      siegelPrincipalSeriesRep G P χ ν n (siegelWeilPoint m n) g
        (rallisMap P χ ν m n ω ev₀ hP Φ) := by
  ext x
  simp [rallisMap_apply_coe, siegelPrincipalSeriesRep_apply, map_mul]

/-- The Weil-range submodule $R_n(V) = \mathrm{im}(\lambda) \le I_n(s_0, \chi)$ at the
Siegel-Weil point $s_0 = (m - n) / 2$. -/
noncomputable def rallisImage (ω : Representation ℂ G W) (ev₀ : W →ₗ[ℂ] ℂ)
    (hP : ∀ (p : P) (Φ : W),
      ev₀ (ω (p : G) Φ) = siegelFactor P χ ν n (siegelWeilPoint m n) p * ev₀ Φ) :
    Submodule ℂ (SiegelSection G P χ ν n (siegelWeilPoint m n)) :=
  LinearMap.range (rallisMap P χ ν m n ω ev₀ hP)

theorem rallisImage_def (ω : Representation ℂ G W) (ev₀ : W →ₗ[ℂ] ℂ)
    (hP : ∀ (p : P) (Φ : W),
      ev₀ (ω (p : G) Φ) = siegelFactor P χ ν n (siegelWeilPoint m n) p * ev₀ Φ) :
    rallisImage P χ ν m n ω ev₀ hP = LinearMap.range (rallisMap P χ ν m n ω ev₀ hP) := by
  rfl

@[grind =] theorem mem_rallisImage_iff (ω : Representation ℂ G W) (ev₀ : W →ₗ[ℂ] ℂ)
    (hP : ∀ (p : P) (Φ : W),
      ev₀ (ω (p : G) Φ) = siegelFactor P χ ν n (siegelWeilPoint m n) p * ev₀ Φ)
    {f : SiegelSection G P χ ν n (siegelWeilPoint m n)} :
    f ∈ rallisImage P χ ν m n ω ev₀ hP ↔ ∃ Φ : W, rallisMap P χ ν m n ω ev₀ hP Φ = f :=
  Iff.rfl

/-- The Weil-range submodule $R_n(V)$ is invariant under the right-translation action of $G$. -/
theorem rallisImage_mul_invariant (ω : Representation ℂ G W) (ev₀ : W →ₗ[ℂ] ℂ)
    (hP : ∀ (p : P) (Φ : W),
      ev₀ (ω (p : G) Φ) = siegelFactor P χ ν n (siegelWeilPoint m n) p * ev₀ Φ)
    (g : G) {f : SiegelSection G P χ ν n (siegelWeilPoint m n)}
    (hf : f ∈ rallisImage P χ ν m n ω ev₀ hP) :
    siegelPrincipalSeriesRep G P χ ν n (siegelWeilPoint m n) g f ∈
      rallisImage P χ ν m n ω ev₀ hP := by
  rcases (mem_rallisImage_iff P χ ν m n ω ev₀ hP).mp hf with ⟨Φ, rfl⟩
  exact ⟨ω g Φ, rallisMap_equivariant P χ ν m n ω ev₀ hP g Φ⟩

end RallisMap

/-! ### Section 3: Vanishing of Fourier Coefficients for Rank `> m`, Rank Filtration, and Socle -/

section ThetaFourierVanishing

variable {m n : ℕ} {E : Type*} [CommRing E] [StarRing E]

/-- The additive character $b \mapsto \psi(\mathrm{tr}(\beta b))$ on $\mathrm{Herm}_n(E)$ indexed
by $\beta \in \mathrm{Herm}_n(E)$. -/
def hermChar (ψ : E → ℂ) (β : HermitianMat n E) : HermitianMat n E → ℂ :=
  fun b => ψ (hermTracePairing β b)

theorem hermChar_def (ψ : E → ℂ) (β : HermitianMat n E) :
    hermChar ψ β = fun b => ψ (hermTracePairing β b) := by
  rfl

@[simp] theorem hermChar_apply (ψ : E → ℂ) (β b : HermitianMat n E) :
    hermChar ψ β b = ψ (hermTracePairing β b) := by
  rfl

theorem hermChar_add (ψ : E → ℂ) (hψadd : ∀ u v : E, ψ (u + v) = ψ u * ψ v)
    (β b₁ b₂ : HermitianMat n E) :
    hermChar ψ β (b₁ + b₂) = hermChar ψ β b₁ * hermChar ψ β b₂ := by
  rw [hermChar_apply, hermTracePairing_add_right, hψadd, hermChar_apply, hermChar_apply]

/-- Character orthogonality for Hermitian trace characters against a left-invariant probability
Haar measure $\mu$ on $\mathrm{Herm}_n(E)$. -/
theorem hermChar_orthogonality [MeasurableSpace (HermitianMat n E)]
    [MeasurableAdd (HermitianMat n E)]
    (μ : Measure (HermitianMat n E)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (ψ : E → ℂ) (hψadd : ∀ u v : E, ψ (u + v) = ψ u * ψ v)
    (hψunit : ∀ u : E, ψ u * star (ψ u) = 1)
    (γ β : HermitianMat n E)
    (hsep : γ ≠ β → ∃ b₀ : HermitianMat n E, hermChar ψ γ b₀ * star (hermChar ψ β b₀) ≠ 1)
    [Decidable (γ = β)] :
    (∫ b, hermChar ψ γ b * star (hermChar ψ β b) ∂μ) = if γ = β then 1 else 0 := by
  by_cases hEq : γ = β
  · subst hEq
    simp only [↓reduceIte, hermChar_apply, hψunit, integral_const, probReal_univ, one_smul]
  · simp only [hEq, ↓reduceIte]
    rcases hsep hEq with ⟨b₀, hb₀⟩
    set c : ℂ := hermChar ψ γ b₀ * star (hermChar ψ β b₀)
    have hshift :
        (∫ b, hermChar ψ γ b * star (hermChar ψ β b) ∂μ) =
          c * (∫ b, hermChar ψ γ b * star (hermChar ψ β b) ∂μ) := by
      rw [← integral_const_mul,
        ← MeasureTheory.integral_add_left_eq_self (μ := μ)
          (fun b => hermChar ψ γ b * star (hermChar ψ β b)) b₀]
      congr 1
      funext b
      rw [hermChar_add ψ hψadd γ b₀ b, hermChar_add ψ hψadd β b₀ b, star_mul]
      dsimp only [c]
      ring
    have hmul : (1 - c) * (∫ b, hermChar ψ γ b * star (hermChar ψ β b) ∂μ) = 0 := by
      linear_combination hshift
    have hne : (1 : ℂ) - c ≠ 0 := by
      intro h0
      exact hb₀ (sub_eq_zero.mp h0).symm
    exact (mul_eq_zero.mp hmul).resolve_left hne

/-- Finite-support theta sum over a finite subset $S \subseteq M_{m, n}(E)$:
$\theta_S(b; \Phi) = \sum_{x \in S} \psi(\mathrm{tr}(b\, x^{\mathrm{H}} H x))\,\Phi(x)$. -/
def thetaFiniteSum (S : Finset (Matrix (Fin m) (Fin n) E)) (H : HermitianMat m E) (ψ : E → ℂ)
    (b : HermitianMat n E) (Φ : Matrix (Fin m) (Fin n) E → ℂ) : ℂ :=
  ∑ x ∈ S, weilUnipotentAction H ψ b Φ x

theorem thetaFiniteSum_def (S : Finset (Matrix (Fin m) (Fin n) E)) (H : HermitianMat m E)
    (ψ : E → ℂ) (b : HermitianMat n E) (Φ : Matrix (Fin m) (Fin n) E → ℂ) :
    thetaFiniteSum S H ψ b Φ = ∑ x ∈ S, weilUnipotentAction H ψ b Φ x := by
  rfl

theorem thetaFiniteSum_zero (S : Finset (Matrix (Fin m) (Fin n) E)) (H : HermitianMat m E)
    (ψ : E → ℂ) (hψ0 : ψ 0 = 1) (Φ : Matrix (Fin m) (Fin n) E → ℂ) :
    thetaFiniteSum S H ψ 0 Φ = ∑ x ∈ S, Φ x := by
  rw [thetaFiniteSum_def]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [weilUnipotentAction_zero H ψ hψ0]

private lemma bochner_integral_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have hsum_int : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun x => ∑ i ∈ t, f i x) μ := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert b u hb ihu =>
      intro htu
      have hfb : Integrable (f b) μ := htu b (Finset.mem_insert_self b u)
      have hfu : Integrable (fun x => ∑ i ∈ u, f i x) μ :=
        ihu (fun i hi => htu i (Finset.mem_insert_of_mem hi))
      have hrew : (fun x => ∑ i ∈ insert b u, f i x) = fun x => f b x + ∑ i ∈ u, f i x := by
        funext x; exact Finset.sum_insert hb
      rw [hrew]
      exact hfb.add hfu
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, Integrable (f i) μ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hrew : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hrew, integral_add hfa (hsum_int t hft), ih hft, Finset.sum_insert ha]

/-- **Theta-Gram Fourier Expansion**: for any function $\Theta : G \to \mathbb{C}$ whose unipotent
translate equals a finite-support theta sum $\theta_S(b; \Phi)$, its $\beta$-th Siegel Fourier
coefficient equals the Gram-fiber sum $\sum_{x \in S,\, x^{\mathrm{H}} H x = \beta} \Phi(x)$. -/
theorem siegelFourierCoeff_thetaFiniteSum {G : Type*} [Mul G]
    [MeasurableSpace (HermitianMat n E)] (μ : Measure (HermitianMat n E))
    (lift : HermitianMat n E → G) (H : HermitianMat m E) (ψ : E → ℂ)
    (S : Finset (Matrix (Fin m) (Fin n) E)) (Φ : Matrix (Fin m) (Fin n) E → ℂ)
    (Θ : G → ℂ) (g : G) (β : HermitianMat n E) [DecidablePred (fun x => hermGramMatrix H x = β)]
    (hΘ : ∀ b : HermitianMat n E, Θ (lift b * g) = thetaFiniteSum S H ψ b Φ)
    (hint : ∀ x ∈ S, Integrable (fun b => weilUnipotentAction H ψ b Φ x * star (hermChar ψ β b)) μ)
    (h_orth : ∀ x ∈ S,
      (∫ b, hermChar ψ (hermGramMatrix H x) b * star (hermChar ψ β b) ∂μ) =
        if hermGramMatrix H x = β then 1 else 0) :
    siegelFourierCoeff μ lift (hermChar ψ β) Θ g =
      ∑ x ∈ S.filter (fun x => hermGramMatrix H x = β), Φ x := by
  rw [siegelFourierCoeff_def]
  have hrew : (fun b => Θ (lift b * g) * star (hermChar ψ β b)) =
      fun b => ∑ x ∈ S, weilUnipotentAction H ψ b Φ x * star (hermChar ψ β b) := by
    funext b
    rw [hΘ b, thetaFiniteSum_def, Finset.sum_mul]
  rw [hrew, bochner_integral_finset_sum S hint]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hterm :
      (fun b => weilUnipotentAction H ψ b Φ x * star (hermChar ψ β b)) =
        fun b => Φ x * (hermChar ψ (hermGramMatrix H x) b * star (hermChar ψ β b)) := by
    funext b
    simp only [weilUnipotentAction_apply, hermChar_apply]
    rw [hermTracePairing_comm]
    ring
  rw [hterm, integral_const_mul, h_orth x hx]
  split_ifs <;> ring

/-- **Unconditional Vanishing of Singular Theta Fourier Coefficients for Rank $> m$**:
over a field $E$, the $\beta$-th Fourier coefficient of a finite-support theta sum vanishes
identically whenever $m < \mathrm{rk}(\beta)$. -/
theorem siegelFourierCoeff_thetaFiniteSum_eq_zero_of_rank_gt {G : Type*} [Mul G]
    {F : Type*} [Field F] [StarRing F]
    [MeasurableSpace (HermitianMat n F)] (μ : Measure (HermitianMat n F))
    (lift : HermitianMat n F → G) (H : HermitianMat m F) (ψ : F → ℂ)
    (S : Finset (Matrix (Fin m) (Fin n) F)) (Φ : Matrix (Fin m) (Fin n) F → ℂ)
    (Θ : G → ℂ) (g : G) (β : HermitianMat n F)
    (hβ : m < β.1.rank)
    (hΘ : ∀ b : HermitianMat n F, Θ (lift b * g) = thetaFiniteSum S H ψ b Φ)
    (hint : ∀ x ∈ S, Integrable (fun b => weilUnipotentAction H ψ b Φ x * star (hermChar ψ β b)) μ)
    (h_orth : ∀ x ∈ S, hermGramMatrix H x ≠ β →
      (∫ b, hermChar ψ (hermGramMatrix H x) b * star (hermChar ψ β b) ∂μ) = 0) :
    siegelFourierCoeff μ lift (hermChar ψ β) Θ g = 0 := by
  classical
  have h_orth' : ∀ x ∈ S,
      (∫ b, hermChar ψ (hermGramMatrix H x) b * star (hermChar ψ β b) ∂μ) =
        if hermGramMatrix H x = β then 1 else 0 := by
    intro x hx
    have hne : hermGramMatrix H x ≠ β := fun hEq => not_isRepresentedBy_of_rank_gt hβ ⟨x, hEq⟩
    simp only [hne, ↓reduceIte]
    exact h_orth x hx hne
  rw [siegelFourierCoeff_thetaFiniteSum μ lift H ψ S Φ Θ g β hΘ hint h_orth']
  refine Finset.sum_eq_zero fun x hx => ?_
  exfalso
  exact not_isRepresentedBy_of_rank_gt hβ ⟨x, (Finset.mem_filter.mp hx).2⟩

/-- **General Bochner-Integral Vanishing for Rank $> m$**: if a function $\Theta : G \to \mathbb{C}$
admits a Gram-supported integral representation
$\Theta(\mathrm{lift}(b)\, g) = \int_{M_{m, n}(F)} \psi(\mathrm{tr}(b\, x^{\mathrm{H}} H x))\,
\Phi(x)\, d\nu_X(x)$, then its $\beta$-th Siegel Fourier coefficient vanishes identically for
every $\beta \in \mathrm{Herm}_n(F)$ with $m < \mathrm{rk}(\beta)$. -/
theorem siegelFourierCoeff_eq_zero_of_gram_support_rank_gt {G : Type*} [Mul G]
    {F : Type*} [Field F] [StarRing F]
    [MeasurableSpace (HermitianMat n F)] [MeasurableSpace (Matrix (Fin m) (Fin n) F)]
    (μ : Measure (HermitianMat n F)) (νX : Measure (Matrix (Fin m) (Fin n) F))
    [SFinite μ] [SFinite νX]
    (lift : HermitianMat n F → G) (H : HermitianMat m F) (ψ : F → ℂ)
    (Φ : Matrix (Fin m) (Fin n) F → ℂ) (Θ : G → ℂ) (g : G) (β : HermitianMat n F)
    (hβ : m < β.1.rank)
    (hΘ : ∀ b : HermitianMat n F, Θ (lift b * g) = ∫ x, weilUnipotentAction H ψ b Φ x ∂νX)
    (hint : Integrable
      (Function.uncurry fun (b : HermitianMat n F) (x : Matrix (Fin m) (Fin n) F) =>
        weilUnipotentAction H ψ b Φ x * star (hermChar ψ β b))
      (μ.prod νX))
    (h_orth : ∀ γ : HermitianMat n F, γ ≠ β →
      (∫ b, hermChar ψ γ b * star (hermChar ψ β b) ∂μ) = 0) :
    siegelFourierCoeff μ lift (hermChar ψ β) Θ g = 0 := by
  rw [siegelFourierCoeff_def]
  have h1 :
      (∫ b, Θ (lift b * g) * star (hermChar ψ β b) ∂μ) =
        ∫ b, ∫ x, weilUnipotentAction H ψ b Φ x * star (hermChar ψ β b) ∂νX ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
    dsimp only
    rw [hΘ b, ← integral_mul_const]
  rw [h1, MeasureTheory.integral_integral_swap hint]
  have hzero :
      (fun x : Matrix (Fin m) (Fin n) F =>
        ∫ b, weilUnipotentAction H ψ b Φ x * star (hermChar ψ β b) ∂μ) = fun _ => 0 := by
    funext x
    have hne : hermGramMatrix H x ≠ β := fun hEq => not_isRepresentedBy_of_rank_gt hβ ⟨x, hEq⟩
    have hrew :
        (fun b => weilUnipotentAction H ψ b Φ x * star (hermChar ψ β b)) =
          fun b => Φ x * (hermChar ψ (hermGramMatrix H x) b * star (hermChar ψ β b)) := by
      funext b
      simp only [weilUnipotentAction_apply, hermChar_apply]
      rw [hermTracePairing_comm]
      ring
    rw [hrew, integral_const_mul, h_orth (hermGramMatrix H x) hne, mul_zero]
  rw [hzero, integral_zero]

end ThetaFourierVanishing

section RankFiltrationAndSocle

variable {G : Type*} [Group G] (P : Subgroup G) (χ : P →* ℂˣ) (ν : P →* ℝˣ) (n : ℕ) (s : ℂ)
variable {E : Type*} [Field E] [StarRing E]

/-- The ascending rank filtration submodule
$\mathcal{F}_r(I_n(s, \chi)) = \{ f \in I_n(s, \chi) \mid \forall \beta,\;
r < \mathrm{rk}(\beta) \implies F_\beta(f) = 0 \}$
associated to a family of $\beta$-th Fourier coefficient linear functionals $F_\beta$. -/
def vanishingAboveRank
    (F : HermitianMat n E → (SiegelSection G P χ ν n s →ₗ[ℂ] ℂ)) (r : ℕ) :
    Submodule ℂ (SiegelSection G P χ ν n s) where
  carrier := { f | ∀ β : HermitianMat n E, r < β.1.rank → F β f = 0 }
  zero_mem' := by
    intro β _
    simp
  add_mem' := by
    intro f₁ f₂ h₁ h₂ β hβ
    rw [map_add, h₁ β hβ, h₂ β hβ, add_zero]
  smul_mem' := by
    intro c f hf β hβ
    rw [map_smul, hf β hβ, smul_zero]

theorem vanishingAboveRank_def
    (F : HermitianMat n E → (SiegelSection G P χ ν n s →ₗ[ℂ] ℂ)) (r : ℕ) :
    (vanishingAboveRank P χ ν n s F r : Set (SiegelSection G P χ ν n s)) =
      { f | ∀ β : HermitianMat n E, r < β.1.rank → F β f = 0 } := by
  rfl

@[grind =] theorem mem_vanishingAboveRank_iff
    {F : HermitianMat n E → (SiegelSection G P χ ν n s →ₗ[ℂ] ℂ)} {r : ℕ}
    {f : SiegelSection G P χ ν n s} :
    f ∈ vanishingAboveRank P χ ν n s F r ↔
      ∀ β : HermitianMat n E, r < β.1.rank → F β f = 0 :=
  Iff.rfl

/-- Monotonicity of the rank filtration: $r_1 \le r_2 \implies \mathcal{F}_{r_1} \le
\mathcal{F}_{r_2}$. -/
theorem vanishingAboveRank_mono
    (F : HermitianMat n E → (SiegelSection G P χ ν n s →ₗ[ℂ] ℂ)) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    vanishingAboveRank P χ ν n s F r₁ ≤ vanishingAboveRank P χ ν n s F r₂ := by
  intro f hf β hβ
  exact hf β (lt_of_le_of_lt hr hβ)

/-- The top step of the rank filtration exhausts the entire principal series:
$\mathcal{F}_n(I_n(s, \chi)) = \top$. -/
@[simp] theorem vanishingAboveRank_top
    (F : HermitianMat n E → (SiegelSection G P χ ν n s →ₗ[ℂ] ℂ)) :
    vanishingAboveRank P χ ν n s F n = ⊤ := by
  rw [eq_top_iff]
  intro f _ β hβ
  have hle : β.1.rank ≤ n := by
    simpa using Matrix.rank_le_height β.1
  exact absurd hβ (Nat.not_lt.mpr hle)

/-- Strict properness of the $r$-th filtration step when $r < n$ and some section has a nonzero
full-rank Fourier coefficient. -/
theorem vanishingAboveRank_lt_top_of_fullRank_coeff
    (F : HermitianMat n E → (SiegelSection G P χ ν n s →ₗ[ℂ] ℂ)) {r : ℕ} (hrn : r < n)
    (f : SiegelSection G P χ ν n s) (β : HermitianMat n E)
    (hβ : β.1.rank = n) (hF : F β f ≠ 0) :
    vanishingAboveRank P χ ν n s F r < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  have hmem : f ∈ vanishingAboveRank P χ ν n s F r := by
    rw [htop]
    trivial
  exact hF (hmem β (by omega))

/-- Predicate asserting that a $\mathbb{C}$-submodule $M \le I_n(s, \chi)$ is invariant under the
right-translation action of $G$. -/
def IsGInvariantSubmodule (M : Submodule ℂ (SiegelSection G P χ ν n s)) : Prop :=
  ∀ (g : G) (f : SiegelSection G P χ ν n s),
    f ∈ M → siegelPrincipalSeriesRep G P χ ν n s g f ∈ M

theorem isGInvariantSubmodule_def (M : Submodule ℂ (SiegelSection G P χ ν n s)) :
    IsGInvariantSubmodule P χ ν n s M ↔
      ∀ (g : G) (f : SiegelSection G P χ ν n s),
        f ∈ M → siegelPrincipalSeriesRep G P χ ν n s g f ∈ M :=
  Iff.rfl

@[grind =] theorem isGInvariantSubmodule_iff {M : Submodule ℂ (SiegelSection G P χ ν n s)} :
    IsGInvariantSubmodule P χ ν n s M ↔
      ∀ (g : G) (f : SiegelSection G P χ ν n s),
        f ∈ M → siegelPrincipalSeriesRep G P χ ν n s g f ∈ M :=
  Iff.rfl

theorem isGInvariantSubmodule_bot :
    IsGInvariantSubmodule P χ ν n s (⊥ : Submodule ℂ (SiegelSection G P χ ν n s)) := by
  intro g f hf
  rw [Submodule.mem_bot] at hf ⊢
  rw [hf, map_zero]

theorem isGInvariantSubmodule_top :
    IsGInvariantSubmodule P χ ν n s (⊤ : Submodule ℂ (SiegelSection G P χ ν n s)) := by
  intro _ _ _
  trivial

theorem isGInvariantSubmodule_inf {M₁ M₂ : Submodule ℂ (SiegelSection G P χ ν n s)}
    (h₁ : IsGInvariantSubmodule P χ ν n s M₁) (h₂ : IsGInvariantSubmodule P χ ν n s M₂) :
    IsGInvariantSubmodule P χ ν n s (M₁ ⊓ M₂) := by
  intro g f hf
  exact ⟨h₁ g f hf.1, h₂ g f hf.2⟩

theorem isGInvariantSubmodule_sup {M₁ M₂ : Submodule ℂ (SiegelSection G P χ ν n s)}
    (h₁ : IsGInvariantSubmodule P χ ν n s M₁) (h₂ : IsGInvariantSubmodule P χ ν n s M₂) :
    IsGInvariantSubmodule P χ ν n s (M₁ ⊔ M₂) := by
  intro g f hf
  rcases Submodule.mem_sup.mp hf with ⟨f₁, hf₁, f₂, hf₂, rfl⟩
  rw [map_add]
  exact Submodule.add_mem_sup (h₁ g f₁ hf₁) (h₂ g f₂ hf₂)

/-- Predicate asserting that $M \le I_n(s, \chi)$ is an irreducible $G$-submodule: it is
$G$-invariant, nonzero, and contains no proper nonzero $G$-invariant submodules. -/
def IsIrreducibleGSubmodule (M : Submodule ℂ (SiegelSection G P χ ν n s)) : Prop :=
  IsGInvariantSubmodule P χ ν n s M ∧ M ≠ ⊥ ∧
    ∀ N : Submodule ℂ (SiegelSection G P χ ν n s),
      IsGInvariantSubmodule P χ ν n s N → N ≤ M → N = ⊥ ∨ N = M

theorem isIrreducibleGSubmodule_def (M : Submodule ℂ (SiegelSection G P χ ν n s)) :
    IsIrreducibleGSubmodule P χ ν n s M ↔
      IsGInvariantSubmodule P χ ν n s M ∧ M ≠ ⊥ ∧
        ∀ N : Submodule ℂ (SiegelSection G P χ ν n s),
          IsGInvariantSubmodule P χ ν n s N → N ≤ M → N = ⊥ ∨ N = M :=
  Iff.rfl

/-- Inclusion of the Weil-range submodule $R_n(V)$ inside the rank-$m$ filtration step
$\mathcal{F}_m(I_n(s_0, \chi))$ whenever Fourier coefficients of Rallis sections vanish off
$H$-represented matrices. -/
theorem rallisImage_le_vanishingAboveRank {W : Type*} [AddCommGroup W] [Module ℂ W]
    (m : ℕ) (H : HermitianMat m E)
    (ω : Representation ℂ G W) (ev₀ : W →ₗ[ℂ] ℂ)
    (hP : ∀ (p : P) (Φ : W),
      ev₀ (ω (p : G) Φ) = siegelFactor P χ ν n (siegelWeilPoint m n) p * ev₀ Φ)
    (F : HermitianMat n E → (SiegelSection G P χ ν n (siegelWeilPoint m n) →ₗ[ℂ] ℂ))
    (hvan : ∀ f ∈ rallisImage P χ ν m n ω ev₀ hP,
      ∀ β : HermitianMat n E, ¬ IsRepresentedBy H β → F β f = 0) :
    rallisImage P χ ν m n ω ev₀ hP ≤ vanishingAboveRank P χ ν n (siegelWeilPoint m n) F m := by
  intro f hf β hβ
  exact hvan f hf β (not_isRepresentedBy_of_rank_gt hβ)

/-- **Strict Properness and Reducibility in the Degenerate Range ($m < n$)**: if $m < n$, Rallis
sections vanish on non-represented Fourier coefficients, and some section in $I_n(s_0, \chi)$ has
a nonzero full-rank Fourier coefficient, then $R_n(V) < \top$. -/
theorem rallisImage_lt_top_of_fullRank_coeff {W : Type*} [AddCommGroup W] [Module ℂ W]
    (m : ℕ) (H : HermitianMat m E) (hmn : m < n)
    (ω : Representation ℂ G W) (ev₀ : W →ₗ[ℂ] ℂ)
    (hP : ∀ (p : P) (Φ : W),
      ev₀ (ω (p : G) Φ) = siegelFactor P χ ν n (siegelWeilPoint m n) p * ev₀ Φ)
    (F : HermitianMat n E → (SiegelSection G P χ ν n (siegelWeilPoint m n) →ₗ[ℂ] ℂ))
    (hvan : ∀ f ∈ rallisImage P χ ν m n ω ev₀ hP,
      ∀ β : HermitianMat n E, ¬ IsRepresentedBy H β → F β f = 0)
    (f : SiegelSection G P χ ν n (siegelWeilPoint m n)) (β : HermitianMat n E)
    (hβ : β.1.rank = n) (hF : F β f ≠ 0) :
    rallisImage P χ ν m n ω ev₀ hP < ⊤ :=
  lt_of_le_of_lt
    (rallisImage_le_vanishingAboveRank P χ ν n m H ω ev₀ hP F hvan)
    (vanishingAboveRank_lt_top_of_fullRank_coeff P χ ν n (siegelWeilPoint m n) F hmn f β hβ hF)

/-- The Weil-range submodule $R_n(V)$ is a $G$-invariant submodule of $I_n(s_0, \chi)$. -/
theorem rallisImage_isGInvariant {W : Type*} [AddCommGroup W] [Module ℂ W]
    (m : ℕ) (ω : Representation ℂ G W) (ev₀ : W →ₗ[ℂ] ℂ)
    (hP : ∀ (p : P) (Φ : W),
      ev₀ (ω (p : G) Φ) = siegelFactor P χ ν n (siegelWeilPoint m n) p * ev₀ Φ) :
    IsGInvariantSubmodule P χ ν n (siegelWeilPoint m n) (rallisImage P χ ν m n ω ev₀ hP) :=
  fun g _ hf => rallisImage_mul_invariant P χ ν m n ω ev₀ hP g hf

/-- **Cyclic Irreducibility Criterion for $R_n(V)$**: if $R_n(V) \neq 0$ and every nonzero element
of $R_n(V)$ is $G$-cyclic for $R_n(V)$, then $R_n(V)$ is an irreducible $G$-submodule of
$I_n(s_0, \chi)$. -/
theorem isIrreducible_rallisImage_of_cyclic_equivariant {W : Type*} [AddCommGroup W] [Module ℂ W]
    (m : ℕ) (ω : Representation ℂ G W) (ev₀ : W →ₗ[ℂ] ℂ)
    (hP : ∀ (p : P) (Φ : W),
      ev₀ (ω (p : G) Φ) = siegelFactor P χ ν n (siegelWeilPoint m n) p * ev₀ Φ)
    (hne : rallisImage P χ ν m n ω ev₀ hP ≠ ⊥)
    (hcyc : ∀ f ∈ rallisImage P χ ν m n ω ev₀ hP, f ≠ 0 →
      rallisImage P χ ν m n ω ev₀ hP ≤
        Submodule.span ℂ { h | ∃ g : G, h = siegelPrincipalSeriesRep G P χ ν n
          (siegelWeilPoint m n) g f }) :
    IsIrreducibleGSubmodule P χ ν n (siegelWeilPoint m n) (rallisImage P χ ν m n ω ev₀ hP) := by
  refine ⟨rallisImage_isGInvariant P χ ν n m ω ev₀ hP, hne, ?_⟩
  intro N hN hNle
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ f ∈ N, f ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hbot
      rw [eq_bot_iff]
      intro f hf
      rw [Submodule.mem_bot]
      exact hall f hf
    rcases hex with ⟨f, hfN, hf0⟩
    have hspan :
        Submodule.span ℂ { h | ∃ g : G, h = siegelPrincipalSeriesRep G P χ ν n
          (siegelWeilPoint m n) g f } ≤ N := by
      rw [Submodule.span_le]
      rintro h ⟨g, rfl⟩
      exact hN g f hfN
    exact le_antisymm hNle (le_trans (hcyc f (hNle hfN) hf0) hspan)

/-- Every nonzero $G$-invariant submodule contained in an irreducible Weil-range submodule
$R_n(V)$ equals $R_n(V)$. -/
theorem eq_rallisImage_of_le_of_isIrreducible {W : Type*} [AddCommGroup W] [Module ℂ W]
    (m : ℕ) (ω : Representation ℂ G W) (ev₀ : W →ₗ[ℂ] ℂ)
    (hP : ∀ (p : P) (Φ : W),
      ev₀ (ω (p : G) Φ) = siegelFactor P χ ν n (siegelWeilPoint m n) p * ev₀ Φ)
    (hirr : IsIrreducibleGSubmodule P χ ν n (siegelWeilPoint m n)
      (rallisImage P χ ν m n ω ev₀ hP))
    {N : Submodule ℂ (SiegelSection G P χ ν n (siegelWeilPoint m n))}
    (hN : IsGInvariantSubmodule P χ ν n (siegelWeilPoint m n) N)
    (hNle : N ≤ rallisImage P χ ν m n ω ev₀ hP)
    (hNne : N ≠ ⊥) :
    N = rallisImage P χ ν m n ω ev₀ hP :=
  (hirr.2.2 N hN hNle).resolve_left hNne

/-- When $m < n$ and Rallis sections vanish off $H$-represented matrices, every full-rank Fourier
functional $F_\beta$ ($\mathrm{rk}(\beta) = n$) annihilates $R_n(V)$. -/
theorem rallisImage_le_ker_fullRank_functional {W : Type*} [AddCommGroup W] [Module ℂ W]
    (m : ℕ) (H : HermitianMat m E) (hmn : m < n)
    (ω : Representation ℂ G W) (ev₀ : W →ₗ[ℂ] ℂ)
    (hP : ∀ (p : P) (Φ : W),
      ev₀ (ω (p : G) Φ) = siegelFactor P χ ν n (siegelWeilPoint m n) p * ev₀ Φ)
    (F : HermitianMat n E → (SiegelSection G P χ ν n (siegelWeilPoint m n) →ₗ[ℂ] ℂ))
    (hvan : ∀ f ∈ rallisImage P χ ν m n ω ev₀ hP,
      ∀ β : HermitianMat n E, ¬ IsRepresentedBy H β → F β f = 0)
    (β : HermitianMat n E) (hβ : β.1.rank = n) :
    rallisImage P χ ν m n ω ev₀ hP ≤ LinearMap.ker (F β) := by
  intro f hf
  rw [LinearMap.mem_ker]
  exact (rallisImage_le_vanishingAboveRank P χ ν n m H ω ev₀ hP F hvan hf) β (by omega)

/-- **Quotient Factorization of Full-Rank Functionals**: when $m < n$, every full-rank Fourier
functional $F_\beta$ ($\mathrm{rk}(\beta) = n$) vanishes on $R_n(V)$ and descends to a linear
functional on the quotient $I_n(s_0, \chi) / R_n(V)$, which is nonzero whenever $F_\beta$ is
nonzero on $I_n(s_0, \chi)$. -/
theorem fullRank_functional_factors_through_quotient {W : Type*} [AddCommGroup W] [Module ℂ W]
    (m : ℕ) (H : HermitianMat m E) (hmn : m < n)
    (ω : Representation ℂ G W) (ev₀ : W →ₗ[ℂ] ℂ)
    (hP : ∀ (p : P) (Φ : W),
      ev₀ (ω (p : G) Φ) = siegelFactor P χ ν n (siegelWeilPoint m n) p * ev₀ Φ)
    (F : HermitianMat n E → (SiegelSection G P χ ν n (siegelWeilPoint m n) →ₗ[ℂ] ℂ))
    (hvan : ∀ f ∈ rallisImage P χ ν m n ω ev₀ hP,
      ∀ β : HermitianMat n E, ¬ IsRepresentedBy H β → F β f = 0)
    (β : HermitianMat n E) (hβ : β.1.rank = n)
    (f : SiegelSection G P χ ν n (siegelWeilPoint m n)) (hF : F β f ≠ 0) :
    ∃ φ : (SiegelSection G P χ ν n (siegelWeilPoint m n) ⧸
        rallisImage P χ ν m n ω ev₀ hP) →ₗ[ℂ] ℂ,
      φ.comp (rallisImage P χ ν m n ω ev₀ hP).mkQ = F β ∧ φ ≠ 0 := by
  have hker := rallisImage_le_ker_fullRank_functional P χ ν n m H hmn ω ev₀ hP F hvan β hβ
  refine ⟨Submodule.liftQ (rallisImage P χ ν m n ω ev₀ hP) (F β) hker,
    Submodule.liftQ_mkQ _ _ hker, ?_⟩
  intro hzero
  apply hF
  have hval := LinearMap.congr_fun (Submodule.liftQ_mkQ (rallisImage P χ ν m n ω ev₀ hP) (F β) hker)
    f
  rw [hzero] at hval
  simpa using hval.symm

end RankFiltrationAndSocle

/-! ### Section 4: Concrete Instantiated Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-! #### Witness 1: `m = 1, n = 2`, `s₀ = -1/2` over `ℂ` -/

/-- The standard one-dimensional Hermitian form $H = (1)$ on $\mathbb{C}^1$. -/
private def stdHermOne : HermitianMat 1 ℂ :=
  ⟨1, mem_hermitianMat_iff.mpr Matrix.isHermitian_one⟩

/-- The rank-$2$ identity matrix $\beta_2 = I_2 \in \mathrm{Herm}_2(\mathbb{C})$. -/
private def stdHermIdTwo : HermitianMat 2 ℂ :=
  ⟨1, mem_hermitianMat_iff.mpr Matrix.isHermitian_one⟩

/-- The rank-$1$ diagonal Hermitian matrix $\beta_1 = \mathrm{diag}(1, 0) \in
\mathrm{Herm}_2(\mathbb{C})$. -/
private def stdHermDiagOneZero : HermitianMat 2 ℂ :=
  ⟨Matrix.diagonal ![(1 : ℂ), 0], by
    rw [mem_hermitianMat_iff]
    change (Matrix.diagonal ![(1 : ℂ), 0])ᴴ = Matrix.diagonal ![(1 : ℂ), 0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp⟩

/-- The Siegel-Weil point for $(m, n) = (1, 2)$ is $s_0 = -1/2$. -/
private theorem witness_m1_n2_siegelWeilPoint : siegelWeilPoint 1 2 = -(1 : ℂ) / 2 := by
  rw [siegelWeilPoint_def]
  norm_num

/-- The $2 \times 2$ identity Hermitian matrix has rank $2$. -/
private theorem witness_m1_n2_rank_id : stdHermIdTwo.1.rank = 2 := by
  change (1 : Matrix (Fin 2) (Fin 2) ℂ).rank = 2
  rw [Matrix.rank_one]
  exact Fintype.card_fin 2

/-- For $m = 1, n = 2$, the identity matrix $\beta_2 = I_2$ is not represented by $H = (1)$ on
$\mathbb{C}^1$. -/
private theorem witness_m1_n2_not_represented : ¬ IsRepresentedBy stdHermOne stdHermIdTwo :=
  not_isRepresentedBy_of_rank_gt (by rw [witness_m1_n2_rank_id]; omega)

/-- For $m = 1, n = 2$, the Gram fiber of $\beta_2 = I_2$ over $H = (1)$ is empty. -/
private theorem witness_m1_n2_gramFiber_empty : gramFiber stdHermOne stdHermIdTwo = ∅ :=
  gramFiber_eq_empty_of_rank_gt (by rw [witness_m1_n2_rank_id]; omega)

private def witnessX0 : Matrix (Fin 1) (Fin 2) ℂ :=
  Matrix.of ![![(1 : ℂ), 0]]

private lemma witnessGram_x0 :
    hermGramMatrix stdHermOne witnessX0 = stdHermDiagOneZero := by
  apply Subtype.ext
  rw [hermGramMatrix_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stdHermOne, stdHermDiagOneZero, witnessX0, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- The matrix $\beta_1 = \mathrm{diag}(1, 0)$ is represented by $H = (1)$ via $x = (1, 0)$. -/
private theorem witness_m1_n2_represented_diag :
    IsRepresentedBy stdHermOne stdHermDiagOneZero :=
  ⟨witnessX0, witnessGram_x0⟩

/-- The diagonal matrix $\beta_1 = \mathrm{diag}(1, 0)$ has exact rank $1$. -/
private theorem witness_m1_n2_rank_diag : stdHermDiagOneZero.1.rank = 1 := by
  have hle : stdHermDiagOneZero.1.rank ≤ 1 := by
    rcases witness_m1_n2_represented_diag with ⟨x, hx⟩
    rw [← hx]
    exact rank_hermGramMatrix_le_dim stdHermOne x
  have hne : stdHermDiagOneZero.1.rank ≠ 0 := by
    intro h0
    have hbot : LinearMap.range stdHermDiagOneZero.1.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp h0
    have hmem : stdHermDiagOneZero.1.mulVecLin ![(1 : ℂ), 0] ∈
        (⊥ : Submodule ℂ (Fin 2 → ℂ)) :=
      hbot ▸ LinearMap.mem_range_self _ _
    rw [Submodule.mem_bot] at hmem
    have h00 := congrFun hmem 0
    simp [stdHermDiagOneZero, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h00
  omega

/-- The standard additive character $\psi_{\mathrm{std}}(z) = e^{2 \pi i z}$ on $\mathbb{C}$. -/
private noncomputable def stdAddChar : ℂ → ℂ :=
  fun z => Complex.exp (2 * Real.pi * Complex.I * z)

private def diagTorusMap : ℝ → HermitianMat 2 ℂ :=
  fun t =>
    ⟨Matrix.diagonal ![0, (t : ℂ)], by
      rw [mem_hermitianMat_iff]
      change (Matrix.diagonal ![0, (t : ℂ)])ᴴ = Matrix.diagonal ![0, (t : ℂ)]
      ext i j
      fin_cases i <;> fin_cases j <;> simp⟩

private lemma measurable_diagTorusMap : Measurable diagTorusMap := by
  refine Measurable.subtype_mk ?_
  rw [Matrix.measurable_iff]
  intro i j
  fin_cases i <;> fin_cases j
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const
  · simpa [diagTorusMap] using Complex.continuous_ofReal.measurable

private lemma measurable_hermChar_std (β : HermitianMat 2 ℂ) :
    Measurable (hermChar stdAddChar β) := by
  have htr : Measurable (fun b : HermitianMat 2 ℂ => hermTracePairing β b) := by
    have hrew : (fun b : HermitianMat 2 ℂ => hermTracePairing β b) =
        fun b => ∑ i : Fin 2, ∑ j : Fin 2, β.1 i j * b.1 j i := by
      funext b
      simp [hermTracePairing_def, Matrix.trace, Matrix.mul_apply]
    rw [hrew]
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    exact measurable_const.mul ((Matrix.measurable_apply (i := j) (j := i)).comp
      measurable_subtype_coe)
  have hrew : hermChar stdAddChar β =
      fun b => Complex.exp (2 * Real.pi * Complex.I * hermTracePairing β b) := by
    funext b; rfl
  rw [hrew]
  exact Complex.continuous_exp.measurable.comp (measurable_const.mul htr)

/-- Probability measure on $\mathrm{Herm}_2(\mathbb{C})$ supported on the compact diagonal
circle $t \mapsto \mathrm{diag}(0, t)$ for $t \in [0, 1]$. -/
private noncomputable def diagTorusMeasure : Measure (HermitianMat 2 ℂ) :=
  Measure.map diagTorusMap (volume.restrict (Set.Icc (0 : ℝ) 1))

private lemma hermTracePairing_diagOneZero_diagTorus (t : ℝ) :
    hermTracePairing stdHermDiagOneZero (diagTorusMap t) = 0 := by
  rw [hermTracePairing_def, Matrix.trace]
  simp [stdHermDiagOneZero, diagTorusMap, Fin.sum_univ_two]

private lemma hermTracePairing_idTwo_diagTorus (t : ℝ) :
    hermTracePairing stdHermIdTwo (diagTorusMap t) = (t : ℂ) := by
  rw [hermTracePairing_def, Matrix.trace]
  simp [stdHermIdTwo, diagTorusMap, Fin.sum_univ_two]

private lemma integral_diagTorus_one :
    (∫ b, hermChar stdAddChar stdHermDiagOneZero b *
      star (hermChar stdAddChar stdHermDiagOneZero b) ∂diagTorusMeasure) = 1 := by
  rw [diagTorusMeasure, MeasureTheory.integral_map measurable_diagTorusMap.aemeasurable]
  · have hfn : (fun t : ℝ =>
        hermChar stdAddChar stdHermDiagOneZero (diagTorusMap t) *
          star (hermChar stdAddChar stdHermDiagOneZero (diagTorusMap t))) = fun _ => (1 : ℂ) := by
      funext t
      simp [hermChar_apply, hermTracePairing_diagOneZero_diagTorus, stdAddChar]
    rw [hfn, integral_const]
    simp [Measure.real, Real.volume_Icc]
  · exact ((measurable_hermChar_std _).mul
      (continuous_star.measurable.comp (measurable_hermChar_std _))).aestronglyMeasurable

private lemma integral_diagTorus_orth :
    (∫ b, hermChar stdAddChar stdHermDiagOneZero b *
      star (hermChar stdAddChar stdHermIdTwo b) ∂diagTorusMeasure) = 0 := by
  have hcomp :
      (fun t : ℝ =>
        hermChar stdAddChar stdHermDiagOneZero (diagTorusMap t) *
          star (hermChar stdAddChar stdHermIdTwo (diagTorusMap t))) =
        fun t : ℝ => Complex.exp ((-(2 * Real.pi * Complex.I)) * (t : ℂ)) := by
    funext t
    rw [hermChar_apply, hermChar_apply, hermTracePairing_diagOneZero_diagTorus,
      hermTracePairing_idTwo_diagTorus, stdAddChar, stdAddChar, mul_zero, Complex.exp_zero, one_mul]
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  rw [diagTorusMeasure, MeasureTheory.integral_map measurable_diagTorusMap.aemeasurable]
  · rw [hcomp, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hne : -(2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [integral_exp_mul_complex hne]
    have hexp : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * (1 : ℝ)) = 1 := by
      have harg : -(2 * (Real.pi : ℂ) * Complex.I) * (1 : ℝ) =
          ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]
  · exact ((measurable_hermChar_std _).mul
      (continuous_star.measurable.comp (measurable_hermChar_std _))).aestronglyMeasurable

/-- Concrete finite-support theta function on $\mathrm{U}(2, 2)(\mathbb{C})$ built from
$x_0 = (1, 0) \in M_{1, 2}(\mathbb{C})$ and $\Phi_1 \equiv 1$. -/
private noncomputable def witnessThetaM1N2 (g : unitaryGroupNN 2 ℂ) : ℂ :=
  by
    classical
    exact if h : g.1.val.toBlocks₁₂.IsHermitian then
      thetaFiniteSum ({ witnessX0 } : Finset (Matrix (Fin 1) (Fin 2) ℂ))
        stdHermOne stdAddChar ⟨g.1.val.toBlocks₁₂, mem_hermitianMat_iff.mpr h⟩ (fun _ => 1)
    else 0

private lemma witnessThetaM1N2_unipotent (b : HermitianMat 2 ℂ) :
    witnessThetaM1N2 (siegelUnipotent b * 1) =
      thetaFiniteSum ({ witnessX0 } : Finset (Matrix (Fin 1) (Fin 2) ℂ))
        stdHermOne stdAddChar b (fun _ => 1) := by
  classical
  have hblk : (siegelUnipotent b * 1).1.val.toBlocks₁₂ = b.1 := by
    simp [siegelUnipotent_coe]
  have hh : (siegelUnipotent b * 1).1.val.toBlocks₁₂.IsHermitian := by
    rw [hblk]
    exact mem_hermitianMat_iff.mp b.2
  simp only [witnessThetaM1N2, hh, ↓reduceDIte]
  congr 1
  exact Subtype.ext hblk

/-- **Witness 1 (Vanishing at Rank $2 > 1$)**: the rank-$2$ identity Fourier coefficient of the
concrete $m = 1, n = 2$ theta sum on $\mathrm{U}(2, 2)(\mathbb{C})$ vanishes identically. -/
private theorem witness_m1_n2_thetaFourier_rank2_eq_zero :
    siegelFourierCoeff diagTorusMeasure siegelUnipotent (hermChar stdAddChar stdHermIdTwo)
      witnessThetaM1N2 1 = 0 := by
  refine siegelFourierCoeff_thetaFiniteSum_eq_zero_of_rank_gt diagTorusMeasure siegelUnipotent
    stdHermOne stdAddChar { witnessX0 } (fun _ => 1) witnessThetaM1N2 1 stdHermIdTwo
    (by rw [witness_m1_n2_rank_id]; omega) witnessThetaM1N2_unipotent ?_ ?_
  · intro x hx
    rw [Finset.mem_singleton.mp hx]
    have hrew : (fun b => weilUnipotentAction stdHermOne stdAddChar b (fun _ => 1) witnessX0 *
        star (hermChar stdAddChar stdHermIdTwo b)) =
        fun b => hermChar stdAddChar stdHermDiagOneZero b *
          star (hermChar stdAddChar stdHermIdTwo b) := by
      funext b
      simp [weilUnipotentAction_apply, hermTracePairing_comm, witnessGram_x0, hermChar_apply]
    rw [hrew, diagTorusMeasure]
    rw [integrable_map_measure]
    · have hcomp :
          (fun t : ℝ =>
            hermChar stdAddChar stdHermDiagOneZero (diagTorusMap t) *
              star (hermChar stdAddChar stdHermIdTwo (diagTorusMap t))) =
            fun t : ℝ => Complex.exp ((-(2 * Real.pi * Complex.I)) * (t : ℂ)) := by
        funext t
        rw [hermChar_apply, hermChar_apply, hermTracePairing_diagOneZero_diagTorus,
          hermTracePairing_idTwo_diagTorus, stdAddChar, stdAddChar, mul_zero, Complex.exp_zero,
          one_mul, Complex.star_def, ← Complex.exp_conj]
        congr 1
        simp [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      change Integrable ((fun t : ℝ => hermChar stdAddChar stdHermDiagOneZero (diagTorusMap t) *
        star (hermChar stdAddChar stdHermIdTwo (diagTorusMap t)))) _
      rw [hcomp]
      exact (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).continuousOn.integrableOn_Icc
    · exact ((measurable_hermChar_std _).mul
        (continuous_star.measurable.comp (measurable_hermChar_std _))).aestronglyMeasurable
    · exact measurable_diagTorusMap.aemeasurable
  · intro x hx _
    rw [Finset.mem_singleton.mp hx, witnessGram_x0]
    exact integral_diagTorus_orth

/-- **Witness 1 (Nonvanishing at Rank $1$)**: the rank-$1$ diagonal Fourier coefficient of the
same $m = 1, n = 2$ theta sum equals $1 \neq 0$. -/
private theorem witness_m1_n2_thetaFourier_rank1_eq_one :
    siegelFourierCoeff diagTorusMeasure siegelUnipotent (hermChar stdAddChar stdHermDiagOneZero)
      witnessThetaM1N2 1 = 1 := by
  classical
  rw [siegelFourierCoeff_thetaFiniteSum diagTorusMeasure siegelUnipotent stdHermOne stdAddChar
    { witnessX0 } (fun _ => 1) witnessThetaM1N2 1 stdHermDiagOneZero
    witnessThetaM1N2_unipotent]
  · simp [Finset.filter_singleton, witnessGram_x0]
  · intro x hx
    rw [Finset.mem_singleton.mp hx]
    have hrew : (fun b => weilUnipotentAction stdHermOne stdAddChar b (fun _ => 1) witnessX0 *
        star (hermChar stdAddChar stdHermDiagOneZero b)) =
        fun b => hermChar stdAddChar stdHermDiagOneZero b *
          star (hermChar stdAddChar stdHermDiagOneZero b) := by
      funext b
      simp [weilUnipotentAction_apply, hermTracePairing_comm, witnessGram_x0, hermChar_apply]
    rw [hrew, diagTorusMeasure]
    rw [integrable_map_measure]
    · have hconst : (fun t : ℝ =>
          hermChar stdAddChar stdHermDiagOneZero (diagTorusMap t) *
            star (hermChar stdAddChar stdHermDiagOneZero (diagTorusMap t))) =
          fun _ => (1 : ℂ) := by
        funext t
        simp [hermChar_apply, hermTracePairing_diagOneZero_diagTorus, stdAddChar]
      change Integrable (fun t : ℝ =>
        hermChar stdAddChar stdHermDiagOneZero (diagTorusMap t) *
          star (hermChar stdAddChar stdHermDiagOneZero (diagTorusMap t))) _
      rw [hconst]
      exact continuousOn_const.integrableOn_Icc
    · exact ((measurable_hermChar_std _).mul
        (continuous_star.measurable.comp (measurable_hermChar_std _))).aestronglyMeasurable
    · exact measurable_diagTorusMap.aemeasurable
  · intro x hx
    rw [Finset.mem_singleton.mp hx, witnessGram_x0]
    simp only [↓reduceIte]
    exact integral_diagTorus_one

private theorem witness_m1_n2_thetaFourier_rank1_ne_zero :
    siegelFourierCoeff diagTorusMeasure siegelUnipotent (hermChar stdAddChar stdHermDiagOneZero)
      witnessThetaM1N2 1 ≠ 0 := by
  rw [witness_m1_n2_thetaFourier_rank1_eq_one]
  exact one_ne_zero

/-! #### Witness 2: `m = 2, n = 1`, `s₀ = 1/2` over `ℂ` -/

/-- The Siegel-Weil point for $(m, n) = (2, 1)$ is $s_0 = 1/2$. -/
private theorem witness_m2_n1_siegelWeilPoint : siegelWeilPoint 2 1 = (1 : ℂ) / 2 := by
  rw [siegelWeilPoint_def]
  norm_num

/-- The $1 \times 1$ identity Hermitian matrix $\beta = (1)$ is represented by $H = I_2$ on
$\mathbb{C}^2$ via $x = (1, 0)^{\mathrm{T}}$. -/
private theorem witness_m2_n1_represented : IsRepresentedBy stdHermIdTwo stdHermOne := by
  refine ⟨Matrix.of ![![(1 : ℂ)], ![0]], ?_⟩
  apply Subtype.ext
  rw [hermGramMatrix_coe]
  ext i j
  fin_cases i; fin_cases j
  simp [stdHermIdTwo, stdHermOne, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private lemma trivialSiegelFactor_eq_one (m n : ℕ) (p : siegelParabolic n ℂ) :
    siegelFactor (siegelParabolic n ℂ) 1 1 n (siegelWeilPoint m n) p = 1 := by
  simp [siegelFactor_def]

/-- **Witness 2 (Nontrivial Weil-Range Submodule $R_1(V) \le I_1(1/2, 1)$)**: on
$\mathrm{U}(1, 1)(\mathbb{C})$, the Rallis map associated to the trivial representation on
$\mathbb{C}$ with $\mathrm{ev}_0 = \mathrm{id}$ has a nonzero image in $I_1(1/2, 1)$. -/
private theorem witness_m2_n1_rallisImage_ne_bot :
    rallisImage (siegelParabolic 1 ℂ) 1 1 2 1
      (Representation.trivial ℂ (unitaryGroupNN 1 ℂ) ℂ) LinearMap.id
      (fun p z => by simp [trivialSiegelFactor_eq_one]) ≠ ⊥ := by
  intro hbot
  have hmem :
      rallisMap (siegelParabolic 1 ℂ) 1 1 2 1
        (Representation.trivial ℂ (unitaryGroupNN 1 ℂ) ℂ) LinearMap.id
        (fun p z => by simp [trivialSiegelFactor_eq_one]) (1 : ℂ) ∈
        (⊥ : Submodule ℂ (SiegelSection (unitaryGroupNN 1 ℂ) (siegelParabolic 1 ℂ) 1 1 1
          (siegelWeilPoint 2 1))) := by
    rw [← hbot]
    exact ⟨(1 : ℂ), rfl⟩
  rw [Submodule.mem_bot] at hmem
  have hval := congrFun (congrArg (fun f : SiegelSection (unitaryGroupNN 1 ℂ)
    (siegelParabolic 1 ℂ) 1 1 1 (siegelWeilPoint 2 1) => (f : unitaryGroupNN 1 ℂ → ℂ)) hmem) 1
  change LinearMap.id (Representation.trivial ℂ (unitaryGroupNN 1 ℂ) ℂ 1 (1 : ℂ)) = 0 at hval
  simp at hval

/-! #### Witness 3: `m = 1, n = 2` Strict Properness of `R_2(V)` and `vanishingAboveRank` -/

/-- Full-rank Fourier functional family on $I_2(-1/2, 1)$ for $\mathrm{U}(2, 2)(\mathbb{C})$,
probing the difference between evaluation at the long Weyl element $w_2$ and at $1$ at
$\beta = I_2$. -/
private noncomputable def witnessFullRankFunctional (β : HermitianMat 2 ℂ) :
    SiegelSection (unitaryGroupNN 2 ℂ) (siegelParabolic 2 ℂ) 1 1 2 (siegelWeilPoint 1 2) →ₗ[ℂ]
      ℂ := by
  classical
  exact if β = stdHermIdTwo then
    { toFun := fun f => f.1 (bruhatWeyl 2 2 ℂ) - f.1 1
      map_add' := fun f₁ f₂ => by simp; ring
      map_smul' := fun c f => by simp; ring }
  else 0

private noncomputable def witnessOpenBruhatSection :
    SiegelSection (unitaryGroupNN 2 ℂ) (siegelParabolic 2 ℂ) 1 1 2 (siegelWeilPoint 1 2) := by
  classical
  refine ⟨fun g => if g ∈ siegelParabolic 2 ℂ then 0 else 1, ?_⟩
  rw [mem_siegelSection_iff]
  intro p g
  rw [trivialSiegelFactor_eq_one, one_mul]
  have hiff : (p : unitaryGroupNN 2 ℂ) * g ∈ siegelParabolic 2 ℂ ↔ g ∈ siegelParabolic 2 ℂ :=
    (siegelParabolic 2 ℂ).mul_mem_cancel_left p.2
  simp [hiff]

private lemma bruhatWeyl_two_not_mem_siegelParabolic :
    bruhatWeyl 2 2 ℂ ∉ siegelParabolic 2 ℂ := by
  rw [mem_siegelParabolic_iff, bruhatWeyl_toBlocks₂₁, diagProj_self]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp at h00

private lemma witnessFullRankFunctional_openSection :
    witnessFullRankFunctional stdHermIdTwo witnessOpenBruhatSection = 1 := by
  classical
  simp only [witnessFullRankFunctional, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk,
    witnessOpenBruhatSection, bruhatWeyl_two_not_mem_siegelParabolic,
    (siegelParabolic 2 ℂ).one_mem, sub_zero]

/-- **Witness 3a**: for $(m, n) = (1, 2)$, the rank-$1$ filtration step
`vanishingAboveRank` is strictly proper inside $I_2(-1/2, 1)$. -/
private theorem witness_m1_n2_vanishingAboveRank_lt_top :
    vanishingAboveRank (siegelParabolic 2 ℂ) 1 1 2 (siegelWeilPoint 1 2)
      witnessFullRankFunctional 1 < ⊤ :=
  vanishingAboveRank_lt_top_of_fullRank_coeff (siegelParabolic 2 ℂ) 1 1 2 (siegelWeilPoint 1 2)
    witnessFullRankFunctional (by omega) witnessOpenBruhatSection stdHermIdTwo
    witness_m1_n2_rank_id (by rw [witnessFullRankFunctional_openSection]; exact one_ne_zero)

/-- **Witness 3b**: for $(m, n) = (1, 2)$, the Weil-range submodule $R_2(V)$ is a nonzero,
strictly proper $G$-invariant submodule of $I_2(-1/2, 1)$ (`⊥ < R_2(V) < ⊤`), witnessing
reducibility of the degenerate principal series. -/
private theorem witness_m1_n2_rallisImage_lt_top :
    rallisImage (siegelParabolic 2 ℂ) 1 1 1 2
      (Representation.trivial ℂ (unitaryGroupNN 2 ℂ) ℂ) LinearMap.id
      (fun p z => by simp [trivialSiegelFactor_eq_one]) < ⊤ := by
  refine rallisImage_lt_top_of_fullRank_coeff (siegelParabolic 2 ℂ) 1 1 2 1 stdHermOne (by omega)
    (Representation.trivial ℂ (unitaryGroupNN 2 ℂ) ℂ) LinearMap.id
    (fun p z => by simp [trivialSiegelFactor_eq_one])
    witnessFullRankFunctional ?_ witnessOpenBruhatSection stdHermIdTwo
    witness_m1_n2_rank_id (by rw [witnessFullRankFunctional_openSection]; exact one_ne_zero)
  intro f hf β _
  rcases (mem_rallisImage_iff (siegelParabolic 2 ℂ) 1 1 1 2
    (Representation.trivial ℂ (unitaryGroupNN 2 ℂ) ℂ) LinearMap.id
    (fun p z => by simp [trivialSiegelFactor_eq_one])).mp hf with ⟨c, rfl⟩
  classical
  simp only [witnessFullRankFunctional]
  split_ifs
  · change LinearMap.id (Representation.trivial ℂ (unitaryGroupNN 2 ℂ) ℂ (bruhatWeyl 2 2 ℂ) c) -
      LinearMap.id (Representation.trivial ℂ (unitaryGroupNN 2 ℂ) ℂ 1 c) = 0
    simp
  · simp

/-- **Witness 3c**: the full-rank functional at $\beta = I_2$ descends to a nonzero functional on
the quotient $I_2(-1/2, 1) / R_2(V)$. -/
private theorem witness_m1_n2_quotient_functional :
    ∃ φ : (SiegelSection (unitaryGroupNN 2 ℂ) (siegelParabolic 2 ℂ) 1 1 2 (siegelWeilPoint 1 2) ⧸
        rallisImage (siegelParabolic 2 ℂ) 1 1 1 2
          (Representation.trivial ℂ (unitaryGroupNN 2 ℂ) ℂ) LinearMap.id
          (fun p z => by simp [trivialSiegelFactor_eq_one])) →ₗ[ℂ] ℂ,
      φ.comp (rallisImage (siegelParabolic 2 ℂ) 1 1 1 2
        (Representation.trivial ℂ (unitaryGroupNN 2 ℂ) ℂ) LinearMap.id
        (fun p z => by simp [trivialSiegelFactor_eq_one])).mkQ =
        witnessFullRankFunctional stdHermIdTwo ∧ φ ≠ 0 := by
  refine fullRank_functional_factors_through_quotient (siegelParabolic 2 ℂ) 1 1 2 1 stdHermOne
    (by omega) (Representation.trivial ℂ (unitaryGroupNN 2 ℂ) ℂ) LinearMap.id
    (fun p z => by simp [trivialSiegelFactor_eq_one]) witnessFullRankFunctional ?_
    stdHermIdTwo witness_m1_n2_rank_id witnessOpenBruhatSection
    (by rw [witnessFullRankFunctional_openSection]; exact one_ne_zero)
  intro f hf β _
  rcases (mem_rallisImage_iff (siegelParabolic 2 ℂ) 1 1 1 2
    (Representation.trivial ℂ (unitaryGroupNN 2 ℂ) ℂ) LinearMap.id
    (fun p z => by simp [trivialSiegelFactor_eq_one])).mp hf with ⟨c, rfl⟩
  classical
  simp only [witnessFullRankFunctional]
  split_ifs
  · change LinearMap.id (Representation.trivial ℂ (unitaryGroupNN 2 ℂ) ℂ (bruhatWeyl 2 2 ℂ) c) -
      LinearMap.id (Representation.trivial ℂ (unitaryGroupNN 2 ℂ) ℂ 1 c) = 0
    simp
  · simp

end ConcreteWitnesses

end PaperLib.UnitarySiegelEisenstein
