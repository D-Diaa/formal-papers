/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.HalfPlane
public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Structured Matrix Pseudospectra and the Hinrichsen–Pritchard Theorem

For a nominal state matrix $A \in M_{n \times n}(\mathbb{C})$, input weight matrix
$B \in M_{n \times p}(\mathbb{C})$, and output weight matrix $C \in M_{q \times n}(\mathbb{C})$,
equipped with the Euclidean $\ell^2$ operator norm $\|\cdot\|_{2 \to 2}$, this module develops
under standard Lean axioms the theory of closed structured $\varepsilon$-pseudospectra
$$\sigma_\varepsilon(A; B, C) = \{z \in \mathbb{C} : 0 \le \varepsilon \text{ and }
  \exists \Delta \in M_{p \times q}(\mathbb{C}),\, \|\Delta\|_{2 \to 2} \le \varepsilon,\,
  z \in \sigma(A + B \Delta C)\}$$
and the associated structured pseudospectral abscissa
$\alpha_\varepsilon(A; B, C) = \sup_{z \in \sigma_\varepsilon(A; B, C)} \mathrm{Re}\, z$:

- **Algebraic & monotonicity API**: exact reduction to $\sigma(A)$ when $\varepsilon = 0$,
  $B = 0$, or $C = 0$, emptiness for $\varepsilon < 0$, nesting in $\varepsilon$, and comparison
  with `Matrix.spectralAbscissa`.
- **Hinrichsen–Pritchard resolvent characterization**: for $\varepsilon > 0$,
  $z \in \sigma_\varepsilon(A; B, C)$ if and only if $z \in \sigma(A)$ or
  $\varepsilon^{-1} \le \|C (z I - A)^{-1} B\|_{2 \to 2}$, proved via norm-attaining right
  singular vectors and explicit rank-one feedback perturbations.
- **Compactness & attainment**: norm enclosure
  $\|z\| \le \|A\|_{2 \to 2} + \varepsilon \|B\|_{2 \to 2} \|C\|_{2 \to 2}$, closedness and
  compactness of $\sigma_\varepsilon(A; B, C)$ in $\mathbb{C}$, and attainment of
  $\alpha_\varepsilon(A; B, C)$ when $n$ is nonempty and $\varepsilon \ge 0$.
- **Hurwitz right-half-plane avoidance & $\mathcal{H}_\infty$ transfer-norm supremum**: resolvent
  norm bound $\|(s I - A)^{-1}\|_{2 \to 2} \le (\|s\| - \|A\|_{2 \to 2})^{-1}$ for
  $\|A\|_{2 \to 2} < \|s\|$, decay $\|C (s I - A)^{-1} B\|_{2 \to 2} \to 0$ as $\|s\| \to \infty$,
  boundedness on the closed right half-plane $\{s \in \mathbb{C} : 0 \le \mathrm{Re}\, s\}$ when
  $A$ is Hurwitz, and equivalence of $\alpha_\varepsilon(A; B, C) < 0$, disjointness of
  $\sigma_\varepsilon(A; B, C)$ from $\{s : 0 \le \mathrm{Re}\, s\}$, and
  $\sup_{\mathrm{Re}\, s \ge 0} \|C (s I - A)^{-1} B\|_{2 \to 2} < \varepsilon^{-1}$.
- **Non-vacuity & sharpness on `Fin 2`**: a non-normal Hurwitz Jordan witness attaining transfer
  norm supremum $1$, and an unobservable non-Hurwitz counterexample demonstrating that the Hurwitz
  hypothesis on $A$ is indispensable for the transfer-norm characterization.

## Main declarations

- `Matrix.structuredPseudospectrum`, `Matrix.mem_structuredPseudospectrum_iff`,
  `Matrix.structuredPseudospectrum_zero`, `Matrix.spectrum_subset_structuredPseudospectrum`,
  `Matrix.structuredPseudospectrum_mono`, `Matrix.structuredPseudospectrum_zero_left`,
  `Matrix.structuredPseudospectrum_zero_right`.
- `Matrix.structuredPseudospectralAbscissa`, `Matrix.structuredPseudospectralAbscissa_zero`,
  `Matrix.spectralAbscissa_le_structuredPseudospectralAbscissa`,
  `Matrix.structuredPseudospectralAbscissa_mono`.
- `Matrix.mem_structuredPseudospectrum_iff_resolvent`,
  `Matrix.mem_structuredPseudospectrum_of_notMem_spectrum_iff`.
- `Matrix.norm_le_of_mem_structuredPseudospectrum`, `Matrix.isClosed_structuredPseudospectrum`,
  `Matrix.isCompact_structuredPseudospectrum`, `Matrix.nonempty_structuredPseudospectrum`,
  `Matrix.bddAbove_re_structuredPseudospectrum`, `Matrix.re_le_structuredPseudospectralAbscissa`,
  `Matrix.exists_mem_structuredPseudospectrum_re_eq`.
- `Matrix.structuredPseudospectralAbscissa_lt_zero_iff_disjoint_rhp`,
  `Matrix.l2_opNorm_resolvent_le_of_norm_lt`,
  `Matrix.tendsto_l2_opNorm_resolvent_transfer_cobounded`,
  `Matrix.bddAbove_l2_opNorm_resolvent_rhp`,
  `Matrix.disjoint_structuredPseudospectrum_rhp_iff_forall_resolvent_lt`,
  `Matrix.disjoint_structuredPseudospectrum_rhp_iff_sSup_resolvent_lt`,
  `Matrix.structuredPseudospectralAbscissa_lt_zero_iff_sSup_resolvent_lt`.
- `Matrix.structuredPseudospectrum_hurwitz_fin_two_example`,
  `Matrix.not_disjoint_structuredPseudospectrum_rhp_of_not_hurwitz_fin_two`.

## Source correspondence

- D. Hinrichsen and A. J. Pritchard, "Stability radii of linear systems,"
  *Systems & Control Letters* 7(1):1–10, 1986; L. N. Trefethen and M. Embree,
  *Spectra and Pseudospectra: The Behavior of Nonnormal Matrices and Operators*,
  Princeton University Press, 2005, Ch. 50.
-/

public section

noncomputable section

open Filter NormedSpace Set
open scoped InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Matrix

/-! ### Private Euclidean Operator Helpers for Rectangular Matrices -/

section Helpers

private def rectCLM {l m : Type*} [Fintype l] [Fintype m] [DecidableEq m]
    (M : Matrix l m ℂ) : EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ l :=
  (toEuclideanLin (𝕜 := ℂ) (m := l) (n := m)).trans LinearMap.toContinuousLinearMap M

private lemma norm_rectCLM {l m : Type*} [Fintype l] [Fintype m] [DecidableEq m]
    (M : Matrix l m ℂ) : ‖rectCLM M‖ = ‖M‖ :=
  (Matrix.l2_opNorm_def M).symm

private lemma ofLp_rectCLM {l m : Type*} [Fintype l] [Fintype m] [DecidableEq m]
    (M : Matrix l m ℂ) (x : EuclideanSpace ℂ m) :
    (rectCLM M x).ofLp = M *ᵥ x.ofLp := rfl

private lemma norm_rectCLM_apply_le {l m : Type*} [Fintype l] [Fintype m] [DecidableEq m]
    (M : Matrix l m ℂ) (x : EuclideanSpace ℂ m) :
    ‖rectCLM M x‖ ≤ ‖M‖ * ‖x‖ := by
  simpa only [norm_rectCLM] using (rectCLM M).le_opNorm x

private lemma rectCLM_mul_apply {k l m : Type*} [Fintype k] [Fintype l] [DecidableEq l]
    [Fintype m] [DecidableEq m] (M : Matrix k l ℂ) (N : Matrix l m ℂ)
    (x : EuclideanSpace ℂ m) :
    rectCLM (M * N) x = rectCLM M (rectCLM N x) := by
  apply WithLp.ofLp_injective 2
  exact (Matrix.mulVec_mulVec x.ofLp M N).symm

private lemma rectCLM_one_apply {n : Type*} [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℂ n) :
    rectCLM (1 : Matrix n n ℂ) x = x := by
  apply WithLp.ofLp_injective 2
  exact Matrix.one_mulVec x.ofLp

private lemma rectCLM_sub_apply {l m : Type*} [Fintype l] [Fintype m] [DecidableEq m]
    (M N : Matrix l m ℂ) (x : EuclideanSpace ℂ m) :
    rectCLM (M - N) x = rectCLM M x - rectCLM N x := by
  apply WithLp.ofLp_injective 2
  exact Matrix.sub_mulVec M N x.ofLp

private lemma rectCLM_smul_apply {l m : Type*} [Fintype l] [Fintype m] [DecidableEq m]
    (c : ℂ) (M : Matrix l m ℂ) (x : EuclideanSpace ℂ m) :
    rectCLM (c • M) x = c • rectCLM M x := by
  apply WithLp.ofLp_injective 2
  exact Matrix.smul_mulVec c M x.ofLp

private lemma norm_le_of_mem_spectrum {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} {z : ℂ} (hz : z ∈ spectrum ℂ M) : ‖z‖ ≤ ‖M‖ := by
  have hdet : (z • (1 : Matrix n n ℂ) - M).det = 0 := by
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero] using hz
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let x : EuclideanSpace ℂ n := WithLp.toLp 2 v
  have hx0 : x ≠ 0 := fun h ↦ hv0 (congrArg WithLp.ofLp h)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hMx : rectCLM M x = z • x := by
    apply WithLp.ofLp_injective 2
    have hsub : (z • (1 : Matrix n n ℂ)) *ᵥ v - M *ᵥ v = 0 := by simpa [sub_mulVec] using hv
    rw [smul_mulVec, one_mulVec, sub_eq_zero] at hsub
    exact hsub.symm
  have hbound : ‖z‖ * ‖x‖ ≤ ‖M‖ * ‖x‖ := by
    calc ‖z‖ * ‖x‖
      _ = ‖z • x‖ := (norm_smul z x).symm
      _ = ‖rectCLM M x‖ := by rw [hMx]
      _ ≤ ‖M‖ * ‖x‖ := norm_rectCLM_apply_le M x
  exact le_of_mul_le_mul_right hbound hx_pos

private lemma continuousAt_resolvent_transfer {n p q : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] [Fintype q]
    (A : Matrix n n ℂ) (B : Matrix n p ℂ) (C : Matrix q n ℂ)
    {z₀ : ℂ} (hz₀ : z₀ ∉ spectrum ℂ A) :
    ContinuousAt (fun z : ℂ ↦ ‖C * (z • 1 - A)⁻¹ * B‖) z₀ := by
  have hdet₀ : (z₀ • (1 : Matrix n n ℂ) - A).det ≠ 0 := by
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero] using hz₀
  have hg : Continuous (fun z : ℂ ↦ z • (1 : Matrix n n ℂ) - A) :=
    (continuous_id.smul continuous_const).sub continuous_const
  have hinv_eq : (fun z : ℂ ↦ (z • (1 : Matrix n n ℂ) - A)⁻¹) =
      fun z : ℂ ↦ ((z • (1 : Matrix n n ℂ) - A).det)⁻¹ •
        (z • (1 : Matrix n n ℂ) - A).adjugate := by
    ext z i j
    simp [Matrix.inv_def]
  have hcont_inv : ContinuousAt (fun z : ℂ ↦ (z • (1 : Matrix n n ℂ) - A)⁻¹) z₀ := by
    rw [hinv_eq]
    exact (hg.matrix_det.continuousAt.inv₀ hdet₀).smul hg.matrix_adjugate.continuousAt
  have hmul : Continuous (fun X : Matrix n n ℂ ↦ C * X * B) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  exact (hmul.continuousAt.comp hcont_inv).norm

end Helpers

/-! ### 1. Structured Pseudospectrum and Structured Pseudospectral Abscissa -/

section BasicAPI

variable {n p q : Type*} [Fintype n] [DecidableEq n] [Fintype p] [Fintype q] [DecidableEq q]

/-- The closed structured $\varepsilon$-pseudospectrum $\sigma_\varepsilon(A; B, C)$ of a complex
square matrix `A : Matrix n n ℂ` with input weight `B : Matrix n p ℂ` and output weight
`C : Matrix q n ℂ` with respect to the Euclidean $\ell^2$ operator norm, returning `∅` when
`ε < 0`. -/
def structuredPseudospectrum (A : Matrix n n ℂ) (B : Matrix n p ℂ) (C : Matrix q n ℂ)
    (ε : ℝ) : Set ℂ :=
  {z : ℂ | 0 ≤ ε ∧ ∃ Δ : Matrix p q ℂ, ‖Δ‖ ≤ ε ∧ z ∈ spectrum ℂ (A + B * Δ * C)}

/-- Definitional expansion of `Matrix.structuredPseudospectrum`. -/
theorem structuredPseudospectrum_def (A : Matrix n n ℂ) (B : Matrix n p ℂ) (C : Matrix q n ℂ)
    (ε : ℝ) :
    structuredPseudospectrum A B C ε =
      {z : ℂ | 0 ≤ ε ∧ ∃ Δ : Matrix p q ℂ, ‖Δ‖ ≤ ε ∧ z ∈ spectrum ℂ (A + B * Δ * C)} := by
  rfl

/-- Membership in `Matrix.structuredPseudospectrum` unfolds to nonnegativity of `ε` and existence
of a feedback perturbation `Δ` with `‖Δ‖ ≤ ε` placing `z` in `spectrum ℂ (A + B * Δ * C)`. -/
@[simp, grind =]
theorem mem_structuredPseudospectrum_iff {A : Matrix n n ℂ} {B : Matrix n p ℂ}
    {C : Matrix q n ℂ} {ε : ℝ} {z : ℂ} :
    z ∈ structuredPseudospectrum A B C ε ↔
      0 ≤ ε ∧ ∃ Δ : Matrix p q ℂ, ‖Δ‖ ≤ ε ∧ z ∈ spectrum ℂ (A + B * Δ * C) := by
  rfl

/-- For negative radius `ε < 0`, `Matrix.structuredPseudospectrum` is empty. -/
theorem structuredPseudospectrum_of_neg (A : Matrix n n ℂ) (B : Matrix n p ℂ)
    (C : Matrix q n ℂ) {ε : ℝ} (hε : ε < 0) :
    structuredPseudospectrum A B C ε = ∅ := by
  ext z
  simp only [mem_structuredPseudospectrum_iff, mem_empty_iff_false, iff_false, not_and]
  exact fun h _ ↦ absurd h hε.not_ge

/-- At radius `ε = 0`, the structured pseudospectrum coincides with the spectrum of `A`. -/
@[simp]
theorem structuredPseudospectrum_zero (A : Matrix n n ℂ) (B : Matrix n p ℂ)
    (C : Matrix q n ℂ) :
    structuredPseudospectrum A B C 0 = spectrum ℂ A := by
  ext z
  simp only [mem_structuredPseudospectrum_iff, le_refl, true_and, norm_le_zero_iff]
  constructor
  · rintro ⟨Δ, rfl, hz⟩
    simpa using hz
  · exact fun hz ↦ ⟨0, rfl, by simpa using hz⟩

/-- For `0 ≤ ε`, `spectrum ℂ A` is contained in `structuredPseudospectrum A B C ε`. -/
theorem spectrum_subset_structuredPseudospectrum (A : Matrix n n ℂ) (B : Matrix n p ℂ)
    (C : Matrix q n ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    spectrum ℂ A ⊆ structuredPseudospectrum A B C ε :=
  fun _ hz ↦ ⟨hε, 0, by simp [hε], by simpa using hz⟩

/-- Monotonicity of `Matrix.structuredPseudospectrum` with respect to the perturbation radius. -/
theorem structuredPseudospectrum_mono (A : Matrix n n ℂ) (B : Matrix n p ℂ)
    (C : Matrix q n ℂ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    structuredPseudospectrum A B C ε₁ ⊆ structuredPseudospectrum A B C ε₂ := by
  rintro z ⟨hε₁, Δ, hΔ, hz⟩
  exact ⟨hε₁.trans hε, Δ, hΔ.trans hε, hz⟩

/-- With zero input matrix `B = 0` and `0 ≤ ε`, the structured pseudospectrum equals
`spectrum ℂ A`. -/
@[simp]
theorem structuredPseudospectrum_zero_left (A : Matrix n n ℂ) (C : Matrix q n ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    structuredPseudospectrum A (0 : Matrix n p ℂ) C ε = spectrum ℂ A := by
  ext z
  simp only [mem_structuredPseudospectrum_iff, Matrix.zero_mul, add_zero]
  exact ⟨fun ⟨_, _, _, hz⟩ ↦ hz, fun hz ↦ ⟨hε, 0, by simp [hε], hz⟩⟩

/-- With zero output matrix `C = 0` and `0 ≤ ε`, the structured pseudospectrum equals
`spectrum ℂ A`. -/
@[simp]
theorem structuredPseudospectrum_zero_right (A : Matrix n n ℂ) (B : Matrix n p ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    structuredPseudospectrum A B (0 : Matrix q n ℂ) ε = spectrum ℂ A := by
  ext z
  simp only [mem_structuredPseudospectrum_iff, Matrix.mul_zero, add_zero]
  exact ⟨fun ⟨_, _, _, hz⟩ ↦ hz, fun hz ↦ ⟨hε, 0, by simp [hε], hz⟩⟩

/-- The structured $\varepsilon$-pseudospectral abscissa
$\alpha_\varepsilon(A; B, C) = \sup_{z \in \sigma_\varepsilon(A; B, C)} \mathrm{Re}\, z$
(evaluating to `0` when the structured pseudospectrum is empty). -/
def structuredPseudospectralAbscissa (A : Matrix n n ℂ) (B : Matrix n p ℂ) (C : Matrix q n ℂ)
    (ε : ℝ) : ℝ :=
  sSup (Complex.re '' structuredPseudospectrum A B C ε)

/-- Definitional expansion of `Matrix.structuredPseudospectralAbscissa`. -/
theorem structuredPseudospectralAbscissa_def (A : Matrix n n ℂ) (B : Matrix n p ℂ)
    (C : Matrix q n ℂ) (ε : ℝ) :
    structuredPseudospectralAbscissa A B C ε =
      sSup (Complex.re '' structuredPseudospectrum A B C ε) := by
  rfl

/-- For negative radius `ε < 0`, `Matrix.structuredPseudospectralAbscissa` evaluates to `0`. -/
theorem structuredPseudospectralAbscissa_of_neg (A : Matrix n n ℂ) (B : Matrix n p ℂ)
    (C : Matrix q n ℂ) {ε : ℝ} (hε : ε < 0) :
    structuredPseudospectralAbscissa A B C ε = 0 := by
  simp [structuredPseudospectralAbscissa_def, structuredPseudospectrum_of_neg A B C hε]

/-- At radius `ε = 0`, `Matrix.structuredPseudospectralAbscissa` coincides with
`Matrix.spectralAbscissa`. -/
@[simp]
theorem structuredPseudospectralAbscissa_zero (A : Matrix n n ℂ) (B : Matrix n p ℂ)
    (C : Matrix q n ℂ) :
    structuredPseudospectralAbscissa A B C 0 = A.spectralAbscissa := by
  rw [structuredPseudospectralAbscissa_def, structuredPseudospectrum_zero,
    spectralAbscissa_complex_eq]

end BasicAPI

/-! ### 2. Hinrichsen–Pritchard Resolvent Characterization -/

section HinrichsenPritchard

variable {n p q : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]

/-- **Hinrichsen–Pritchard resolvent characterization of the structured pseudospectrum**: for
`0 < ε`, a complex number `z` belongs to `structuredPseudospectrum A B C ε` if and only if
`z ∈ spectrum ℂ A` or `ε⁻¹ ≤ ‖C * (z • 1 - A)⁻¹ * B‖`. -/
theorem mem_structuredPseudospectrum_iff_resolvent {A : Matrix n n ℂ} {B : Matrix n p ℂ}
    {C : Matrix q n ℂ} {ε : ℝ} (hε : 0 < ε) {z : ℂ} :
    z ∈ structuredPseudospectrum A B C ε ↔
      z ∈ spectrum ℂ A ∨ ε⁻¹ ≤ ‖C * (z • 1 - A)⁻¹ * B‖ := by
  constructor
  · rintro ⟨_, Δ, hΔ, hz⟩
    by_cases hzA : z ∈ spectrum ℂ A
    · exact Or.inl hzA
    · right
      have hdet : (z • (1 : Matrix n n ℂ) - (A + B * Δ * C)).det = 0 := by
        simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
          isUnit_iff_ne_zero] using hz
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      let x : EuclideanSpace ℂ n := WithLp.toLp 2 v
      have hx0 : x ≠ 0 := fun h ↦ hv0 (congrArg WithLp.ofLp h)
      have hact : rectCLM (z • (1 : Matrix n n ℂ) - A) x = rectCLM (B * Δ * C) x := by
        apply WithLp.ofLp_injective 2
        have hsub : (z • (1 : Matrix n n ℂ) - A) *ᵥ v - (B * Δ * C) *ᵥ v = 0 := by
          simpa [show z • (1 : Matrix n n ℂ) - (A + B * Δ * C) =
            (z • 1 - A) - B * Δ * C by abel, sub_mulVec] using hv
        exact sub_eq_zero.mp hsub
      let R : Matrix n n ℂ := (z • (1 : Matrix n n ℂ) - A)⁻¹
      have hR_mul : R * (z • (1 : Matrix n n ℂ) - A) = 1 := by
        refine Matrix.nonsing_inv_mul _ ?_
        simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
          using hzA
      let y : EuclideanSpace ℂ q := rectCLM C x
      have hx_eq : x = rectCLM (R * B) (rectCLM Δ y) := by
        have h1 := congrArg (rectCLM R) hact
        rw [← rectCLM_mul_apply, hR_mul, rectCLM_one_apply, Matrix.mul_assoc,
          rectCLM_mul_apply B (Δ * C), rectCLM_mul_apply Δ C, ← rectCLM_mul_apply R B] at h1
        exact h1
      have hy0 : y ≠ 0 := by
        intro hy
        apply hx0
        rw [hx_eq, hy, map_zero, map_zero]
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hy_eq : y = rectCLM (C * R * B) (rectCLM Δ y) := by
        calc y = rectCLM C x := rfl
          _ = rectCLM C (rectCLM (R * B) (rectCLM Δ y)) := by rw [hx_eq]
          _ = rectCLM (C * (R * B)) (rectCLM Δ y) := (rectCLM_mul_apply _ _ _).symm
          _ = rectCLM (C * R * B) (rectCLM Δ y) := by rw [Matrix.mul_assoc]
      have hy_le : ‖y‖ ≤ (‖C * R * B‖ * ε) * ‖y‖ := by
        calc ‖y‖
          _ = ‖rectCLM (C * R * B) (rectCLM Δ y)‖ := by rw [← hy_eq]
          _ ≤ ‖C * R * B‖ * ‖rectCLM Δ y‖ := norm_rectCLM_apply_le _ _
          _ ≤ ‖C * R * B‖ * (‖Δ‖ * ‖y‖) := by
              gcongr; exact norm_rectCLM_apply_le Δ y
          _ ≤ ‖C * R * B‖ * (ε * ‖y‖) := by gcongr
          _ = (‖C * R * B‖ * ε) * ‖y‖ := by ring
      have h1 : 1 ≤ ‖C * R * B‖ * ε :=
        le_of_mul_le_mul_right (by linarith : 1 * ‖y‖ ≤ (‖C * R * B‖ * ε) * ‖y‖) hy_pos
      exact (inv_le_iff_one_le_mul₀ hε).mpr (mul_comm ε ‖C * R * B‖ ▸ h1)
  · intro hor
    by_cases hzA : z ∈ spectrum ℂ A
    · exact spectrum_subset_structuredPseudospectrum A B C hε.le hzA
    · have hM : ε⁻¹ ≤ ‖C * (z • 1 - A)⁻¹ * B‖ := hor.resolve_left hzA
      set R : Matrix n n ℂ := (z • (1 : Matrix n n ℂ) - A)⁻¹
      set M : Matrix q p ℂ := C * R * B
      have hM_pos : 0 < ‖M‖ := (inv_pos.mpr hε).trans_le hM
      have hp : Nonempty p := by
        by_contra! hempty
        have : IsEmpty p := hempty
        rw [Subsingleton.elim M 0, norm_zero] at hM_pos
        exact lt_irrefl 0 hM_pos
      obtain ⟨u₀, hu₀_norm, _, hu₀_M⟩ := exists_unit_eigenvector_conjTranspose_mul_self M
      let y₀ : EuclideanSpace ℂ q := rectCLM M u₀
      have hy₀_norm : ‖y₀‖ = ‖M‖ := hu₀_M
      let Δ : Matrix p q ℂ :=
        Matrix.of fun i j ↦ (((‖M‖ ^ 2 : ℝ) : ℂ)⁻¹ * u₀.ofLp i) * star (y₀.ofLp j)
      have hΔ_act : ∀ w : EuclideanSpace ℂ q,
          rectCLM Δ w = (((‖M‖ ^ 2 : ℝ) : ℂ)⁻¹ * ⟪y₀, w⟫_ℂ) • u₀ := by
        intro w
        apply WithLp.ofLp_injective 2
        ext i
        simp only [ofLp_rectCLM, mulVec, dotProduct, Δ, Matrix.of_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
        have hrhs : (((‖M‖ ^ 2 : ℝ) : ℂ)⁻¹ * ∑ x, w.ofLp x * star (y₀.ofLp x)) * u₀.ofLp i =
            ∑ x, ((‖M‖ ^ 2 : ℝ) : ℂ)⁻¹ * (w.ofLp x * star (y₀.ofLp x)) * u₀.ofLp i := by
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hrhs]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hΔ_norm : ‖Δ‖ ≤ ε := by
        have hle : ‖Δ‖ ≤ ‖M‖⁻¹ := by
          rw [← norm_rectCLM]
          refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hM_pos.le) fun w ↦ ?_
          rw [hΔ_act w, norm_smul, hu₀_norm, mul_one, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (sq_nonneg ‖M‖)]
          calc (‖M‖ ^ 2)⁻¹ * ‖⟪y₀, w⟫_ℂ‖
            _ ≤ (‖M‖ ^ 2)⁻¹ * (‖y₀‖ * ‖w‖) := by
                gcongr; exact norm_inner_le_norm y₀ w
            _ = (‖M‖ ^ 2)⁻¹ * (‖M‖ * ‖w‖) := by rw [hy₀_norm]
            _ = ‖M‖⁻¹ * ‖w‖ := by field_simp [hM_pos.ne']
        exact hle.trans (inv_le_of_inv_le₀ hε hM)
      have hΔ_y₀ : rectCLM Δ y₀ = u₀ := by
        rw [hΔ_act y₀, inner_self_eq_norm_sq_to_K, hy₀_norm]
        have hscalar : ((‖M‖ ^ 2 : ℝ) : ℂ)⁻¹ * (RCLike.ofReal ‖M‖ : ℂ) ^ 2 = 1 := by
          change ((‖M‖ ^ 2 : ℝ) : ℂ)⁻¹ * (‖M‖ : ℂ) ^ 2 = 1
          have hne : (‖M‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
          push_cast
          exact inv_mul_cancel₀ (pow_ne_zero 2 hne)
        rw [hscalar, one_smul]
      have hmul_R : (z • (1 : Matrix n n ℂ) - A) * R = 1 := by
        refine Matrix.mul_nonsing_inv _ ?_
        simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
          using hzA
      let x₀ : EuclideanSpace ℂ n := rectCLM (R * B) u₀
      have hCx₀ : rectCLM C x₀ = y₀ := by
        change rectCLM C (rectCLM (R * B) u₀) = rectCLM (C * R * B) u₀
        rw [← rectCLM_mul_apply, Matrix.mul_assoc]
      have hx₀_ne : x₀ ≠ 0 := by
        intro hx0
        have hy0 : y₀ = 0 := by rw [← hCx₀, hx0, map_zero]
        rw [hy0, norm_zero] at hy₀_norm
        exact hM_pos.ne hy₀_norm
      have hker : rectCLM (z • (1 : Matrix n n ℂ) - (A + B * Δ * C)) x₀ = 0 := by
        have h1 : rectCLM (z • (1 : Matrix n n ℂ) - A) x₀ = rectCLM B u₀ := by
          change rectCLM (z • (1 : Matrix n n ℂ) - A) (rectCLM (R * B) u₀) = rectCLM B u₀
          rw [← rectCLM_mul_apply, ← Matrix.mul_assoc, hmul_R, Matrix.one_mul]
        have h2 : rectCLM (B * Δ * C) x₀ = rectCLM B u₀ := by
          rw [Matrix.mul_assoc, rectCLM_mul_apply B (Δ * C), rectCLM_mul_apply Δ C, hCx₀, hΔ_y₀]
        rw [show z • (1 : Matrix n n ℂ) - (A + B * Δ * C) = (z • 1 - A) - B * Δ * C by abel,
          rectCLM_sub_apply, h1, h2, sub_self]
      refine ⟨hε.le, Δ, hΔ_norm, ?_⟩
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
        isUnit_iff_ne_zero, not_not, ← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨x₀.ofLp, fun h ↦ hx₀_ne (WithLp.ofLp_injective 2 h), ?_⟩
      exact congrArg WithLp.ofLp hker

/-- Outside the spectrum of `A`, membership in `structuredPseudospectrum A B C ε` for `0 < ε`
is equivalent to `ε⁻¹ ≤ ‖C * (z • 1 - A)⁻¹ * B‖`. -/
theorem mem_structuredPseudospectrum_of_notMem_spectrum_iff
    {A : Matrix n n ℂ} {B : Matrix n p ℂ} {C : Matrix q n ℂ} {ε : ℝ} {z : ℂ}
    (hz : z ∉ spectrum ℂ A) (hε : 0 < ε) :
    z ∈ structuredPseudospectrum A B C ε ↔ ε⁻¹ ≤ ‖C * (z • 1 - A)⁻¹ * B‖ := by
  rw [mem_structuredPseudospectrum_iff_resolvent hε, or_iff_right hz]

end HinrichsenPritchard

/-! ### 3. Norm Enclosure, Compactness, and Abscissa Attainment -/

section Compactness

/-- Every point `z` in `structuredPseudospectrum A B C ε` satisfies
`‖z‖ ≤ ‖A‖ + ε * ‖B‖ * ‖C‖`. -/
theorem norm_le_of_mem_structuredPseudospectrum
    {n p q : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q]
    {A : Matrix n n ℂ} {B : Matrix n p ℂ} {C : Matrix q n ℂ} {ε : ℝ} {z : ℂ}
    (hz : z ∈ structuredPseudospectrum A B C ε) :
    ‖z‖ ≤ ‖A‖ + ε * ‖B‖ * ‖C‖ := by
  rcases hz with ⟨_, Δ, hΔ, hz_spec⟩
  calc ‖z‖
    _ ≤ ‖A + B * Δ * C‖ := norm_le_of_mem_spectrum hz_spec
    _ ≤ ‖A‖ + ‖B * Δ * C‖ := norm_add_le _ _
    _ ≤ ‖A‖ + ‖B * Δ‖ * ‖C‖ := by gcongr; exact Matrix.l2_opNorm_mul (B * Δ) C
    _ ≤ ‖A‖ + (‖B‖ * ‖Δ‖) * ‖C‖ := by gcongr; exact Matrix.l2_opNorm_mul B Δ
    _ ≤ ‖A‖ + (‖B‖ * ε) * ‖C‖ := by gcongr
    _ = ‖A‖ + ε * ‖B‖ * ‖C‖ := by ring

variable {n p q : Type*} [Fintype n] [DecidableEq n] [Fintype p] [Fintype q] [DecidableEq q]

private lemma isClosed_spectrum_complex (A : Matrix n n ℂ) : IsClosed (spectrum ℂ A) := by
  have hspec : spectrum ℂ A = {z : ℂ | (z • (1 : Matrix n n ℂ) - A).det = 0} := by
    ext z
    simp [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero]
  rw [hspec]
  exact isClosed_eq (((continuous_id.smul continuous_const).sub continuous_const).matrix_det)
    continuous_const

/-- The structured pseudospectrum `structuredPseudospectrum A B C ε` is closed in `ℂ`. -/
theorem isClosed_structuredPseudospectrum (A : Matrix n n ℂ) (B : Matrix n p ℂ)
    (C : Matrix q n ℂ) (ε : ℝ) :
    IsClosed (structuredPseudospectrum A B C ε) := by
  rcases lt_trichotomy ε 0 with hneg | rfl | hpos
  · rw [structuredPseudospectrum_of_neg A B C hneg]
    exact isClosed_empty
  · rw [structuredPseudospectrum_zero]
    exact isClosed_spectrum_complex A
  · classical
    rw [← isOpen_compl_iff]
    let f : ℂ → ℝ := fun z ↦ ‖C * (z • 1 - A)⁻¹ * B‖
    have hU : IsOpen (spectrum ℂ A)ᶜ := (isClosed_spectrum_complex A).isOpen_compl
    have hf : ContinuousOn f (spectrum ℂ A)ᶜ := fun z hz ↦
      (continuousAt_resolvent_transfer A B C hz).continuousWithinAt
    have hcompl : (structuredPseudospectrum A B C ε)ᶜ =
        (spectrum ℂ A)ᶜ ∩ f ⁻¹' Set.Iio ε⁻¹ := by
      ext z
      simp only [mem_compl_iff, mem_structuredPseudospectrum_iff_resolvent hpos, not_or, not_le,
        mem_inter_iff, mem_preimage, mem_Iio, f]
    rw [hcompl]
    exact hf.isOpen_inter_preimage hU isOpen_Iio

/-- The structured pseudospectrum `structuredPseudospectrum A B C ε` is compact in `ℂ`. -/
theorem isCompact_structuredPseudospectrum (A : Matrix n n ℂ) (B : Matrix n p ℂ)
    (C : Matrix q n ℂ) (ε : ℝ) :
    IsCompact (structuredPseudospectrum A B C ε) := by
  classical
  refine IsCompact.of_isClosed_subset
    (isCompact_closedBall (0 : ℂ) (‖A‖ + ε * ‖B‖ * ‖C‖))
    (isClosed_structuredPseudospectrum A B C ε) ?_
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_of_mem_structuredPseudospectrum hz

/-- When `n` is nonempty and `0 ≤ ε`, `structuredPseudospectrum A B C ε` is nonempty. -/
theorem nonempty_structuredPseudospectrum [Nonempty n] (A : Matrix n n ℂ) (B : Matrix n p ℂ)
    (C : Matrix q n ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    (structuredPseudospectrum A B C ε).Nonempty := by
  have hspec : (spectrum ℂ A).Nonempty := by
    simpa only [toComplex_complex] using nonempty_spectrum_toComplex A
  exact hspec.mono (spectrum_subset_structuredPseudospectrum A B C hε)

/-- The set of real parts of `structuredPseudospectrum A B C ε` is bounded above. -/
theorem bddAbove_re_structuredPseudospectrum (A : Matrix n n ℂ) (B : Matrix n p ℂ)
    (C : Matrix q n ℂ) (ε : ℝ) :
    BddAbove (Complex.re '' structuredPseudospectrum A B C ε) :=
  ((isCompact_structuredPseudospectrum A B C ε).image Complex.continuous_re).bddAbove

/-- Every point `z ∈ structuredPseudospectrum A B C ε` has
`z.re ≤ structuredPseudospectralAbscissa A B C ε`. -/
theorem re_le_structuredPseudospectralAbscissa {A : Matrix n n ℂ} {B : Matrix n p ℂ}
    {C : Matrix q n ℂ} {ε : ℝ} {z : ℂ} (hz : z ∈ structuredPseudospectrum A B C ε) :
    z.re ≤ structuredPseudospectralAbscissa A B C ε :=
  le_csSup (bddAbove_re_structuredPseudospectrum A B C ε) (mem_image_of_mem Complex.re hz)

/-- When `n` is nonempty and `0 ≤ ε`, `structuredPseudospectralAbscissa A B C ε` is attained at
some point of `structuredPseudospectrum A B C ε`. -/
theorem exists_mem_structuredPseudospectrum_re_eq [Nonempty n] (A : Matrix n n ℂ)
    (B : Matrix n p ℂ) (C : Matrix q n ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ z ∈ structuredPseudospectrum A B C ε,
      z.re = structuredPseudospectralAbscissa A B C ε := by
  have him : IsCompact (Complex.re '' structuredPseudospectrum A B C ε) :=
    (isCompact_structuredPseudospectrum A B C ε).image Complex.continuous_re
  have hne : (Complex.re '' structuredPseudospectrum A B C ε).Nonempty :=
    (nonempty_structuredPseudospectrum A B C hε).image Complex.re
  exact him.sSup_mem hne

/-- For `0 ≤ ε`, `A.spectralAbscissa ≤ structuredPseudospectralAbscissa A B C ε`. -/
theorem spectralAbscissa_le_structuredPseudospectralAbscissa (A : Matrix n n ℂ)
    (B : Matrix n p ℂ) (C : Matrix q n ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    A.spectralAbscissa ≤ structuredPseudospectralAbscissa A B C ε := by
  rcases isEmpty_or_nonempty n with hempty | hne
  · have hempty : structuredPseudospectrum A B C ε = ∅ := by
      ext z
      simp [mem_structuredPseudospectrum_iff, spectrum.of_subsingleton]
    simp [structuredPseudospectralAbscissa_def, hempty]
  · rw [spectralAbscissa_complex_eq, structuredPseudospectralAbscissa_def]
    have hspec : (spectrum ℂ A).Nonempty := by
      simpa only [toComplex_complex] using nonempty_spectrum_toComplex A
    exact csSup_le_csSup (bddAbove_re_structuredPseudospectrum A B C ε)
      (hspec.image Complex.re)
      (image_mono (spectrum_subset_structuredPseudospectrum A B C hε))

/-- Monotonicity of `Matrix.structuredPseudospectralAbscissa` for `0 ≤ ε₁ ≤ ε₂` when `n` is
nonempty. -/
theorem structuredPseudospectralAbscissa_mono [Nonempty n] (A : Matrix n n ℂ)
    (B : Matrix n p ℂ) (C : Matrix q n ℂ) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) :
    structuredPseudospectralAbscissa A B C ε₁ ≤ structuredPseudospectralAbscissa A B C ε₂ :=
  csSup_le_csSup (bddAbove_re_structuredPseudospectrum A B C ε₂)
    ((nonempty_structuredPseudospectrum A B C hε₁).image Complex.re)
    (image_mono (structuredPseudospectrum_mono A B C hε))

end Compactness

/-! ### 4. Hurwitz Right-Half-Plane Avoidance and Transfer-Norm Supremum -/

section HurwitzRHP

/-- On a nonempty index type with `0 ≤ ε`, the structured pseudospectral abscissa is strictly
negative if and only if `structuredPseudospectrum A B C ε` is disjoint from
`Complex.closedRightHalfPlane`. -/
theorem structuredPseudospectralAbscissa_lt_zero_iff_disjoint_rhp
    {n p q : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype p] [Fintype q]
    [DecidableEq q] (A : Matrix n n ℂ) (B : Matrix n p ℂ) (C : Matrix q n ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    structuredPseudospectralAbscissa A B C ε < 0 ↔
      Disjoint (structuredPseudospectrum A B C ε) Complex.closedRightHalfPlane := by
  constructor
  · intro hlt
    rw [Set.disjoint_left]
    intro s hs hre
    rw [Complex.mem_closedRightHalfPlane_iff] at hre
    have hle : s.re ≤ structuredPseudospectralAbscissa A B C ε :=
      re_le_structuredPseudospectralAbscissa hs
    exact (hle.trans_lt hlt).not_ge hre
  · intro hdisj
    obtain ⟨z, hz, hre⟩ := exists_mem_structuredPseudospectrum_re_eq A B C hε
    rw [← hre]
    have hnot : z ∉ Complex.closedRightHalfPlane := Set.disjoint_left.mp hdisj hz
    rwa [Complex.mem_closedRightHalfPlane_iff, not_le] at hnot

/-- **Neumann-series resolvent norm bound**: whenever `‖A‖ < ‖s‖`, `s ∉ spectrum ℂ A` and
`‖(s • 1 - A)⁻¹‖ ≤ (‖s‖ - ‖A‖)⁻¹`. -/
theorem l2_opNorm_resolvent_le_of_norm_lt {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) {s : ℂ} (hs : ‖A‖ < ‖s‖) :
    ‖(s • 1 - A)⁻¹‖ ≤ (‖s‖ - ‖A‖)⁻¹ := by
  have hs_not : s ∉ spectrum ℂ A := fun hmem ↦ (norm_le_of_mem_spectrum hmem).not_gt hs
  have hsub_pos : 0 < ‖s‖ - ‖A‖ := sub_pos.mpr hs
  let R : Matrix n n ℂ := (s • (1 : Matrix n n ℂ) - A)⁻¹
  have hmul : (s • (1 : Matrix n n ℂ) - A) * R = 1 := by
    refine Matrix.mul_nonsing_inv _ ?_
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
      using hs_not
  rw [← norm_rectCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hsub_pos.le) fun v ↦ ?_
  let x : EuclideanSpace ℂ n := rectCLM R v
  have hsx : s • x = v + rectCLM A x := by
    have h1 : rectCLM ((s • (1 : Matrix n n ℂ) - A) * R) v = v := by
      rw [hmul, rectCLM_one_apply]
    rw [rectCLM_mul_apply, rectCLM_sub_apply, rectCLM_smul_apply, rectCLM_one_apply] at h1
    exact eq_add_of_sub_eq h1
  have htri : ‖s‖ * ‖x‖ ≤ ‖v‖ + ‖A‖ * ‖x‖ := by
    calc ‖s‖ * ‖x‖
      _ = ‖s • x‖ := (norm_smul s x).symm
      _ = ‖v + rectCLM A x‖ := by rw [hsx]
      _ ≤ ‖v‖ + ‖rectCLM A x‖ := norm_add_le _ _
      _ ≤ ‖v‖ + ‖A‖ * ‖x‖ := by gcongr; exact norm_rectCLM_apply_le A x
  have hdiff : (‖s‖ - ‖A‖) * ‖x‖ ≤ ‖v‖ := by linarith
  exact (le_inv_mul_iff₀ hsub_pos).mpr hdiff

section TransferBounds

variable {n p q : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] [Fintype q]

private lemma resolvent_transfer_le_div_of_norm_lt (A : Matrix n n ℂ) (B : Matrix n p ℂ)
    (C : Matrix q n ℂ) {s : ℂ} (hs : ‖A‖ < ‖s‖) :
    ‖C * (s • 1 - A)⁻¹ * B‖ ≤ (‖B‖ * ‖C‖) / (‖s‖ - ‖A‖) := by
  calc ‖C * (s • 1 - A)⁻¹ * B‖
    _ ≤ ‖C * (s • 1 - A)⁻¹‖ * ‖B‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖C‖ * ‖(s • 1 - A)⁻¹‖) * ‖B‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (‖C‖ * (‖s‖ - ‖A‖)⁻¹) * ‖B‖ := by
        gcongr; exact l2_opNorm_resolvent_le_of_norm_lt A hs
    _ = (‖B‖ * ‖C‖) / (‖s‖ - ‖A‖) := by rw [div_eq_mul_inv]; ring

/-- The transfer resolvent norm `‖C * (s • 1 - A)⁻¹ * B‖` decays to `0` as `‖s‖ → ∞`. -/
theorem tendsto_l2_opNorm_resolvent_transfer_cobounded (A : Matrix n n ℂ) (B : Matrix n p ℂ)
    (C : Matrix q n ℂ) :
    Tendsto (fun s : ℂ ↦ ‖C * (s • 1 - A)⁻¹ * B‖) (Bornology.cobounded ℂ) (𝓝 0) := by
  have hlim_sub : Tendsto (fun s : ℂ ↦ ‖s‖ - ‖A‖) (Bornology.cobounded ℂ) atTop :=
    tendsto_atTop_add_const_right _ (-‖A‖) tendsto_norm_cobounded_atTop
  have hlim_inv : Tendsto (fun s : ℂ ↦ (‖s‖ - ‖A‖)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlim_sub
  have hlim_upper : Tendsto (fun s : ℂ ↦ (‖B‖ * ‖C‖) / (‖s‖ - ‖A‖))
      (Bornology.cobounded ℂ) (𝓝 0) := by
    have hmul := tendsto_const_nhds (x := ‖B‖ * ‖C‖).mul hlim_inv
    simpa only [mul_zero, div_eq_mul_inv, Function.comp_def] using hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_upper
    (.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop ‖A‖] with s hs
  exact resolvent_transfer_le_div_of_norm_lt A B C hs

/-- For a Hurwitz-stable complex matrix `A` (`∀ z ∈ spectrum ℂ A, z.re < 0`), the transfer
resolvent norm `s ↦ ‖C * (s • 1 - A)⁻¹ * B‖` is bounded above on `Complex.closedRightHalfPlane`.
-/
theorem bddAbove_l2_opNorm_resolvent_rhp (A : Matrix n n ℂ) (B : Matrix n p ℂ)
    (C : Matrix q n ℂ) (hA : ∀ z ∈ spectrum ℂ A, z.re < 0) :
    BddAbove ((fun s : ℂ ↦ ‖C * (s • 1 - A)⁻¹ * B‖) '' Complex.closedRightHalfPlane) := by
  let f : ℂ → ℝ := fun s ↦ ‖C * (s • 1 - A)⁻¹ * B‖
  let R : ℝ := ‖A‖ + 1
  let K : Set ℂ := Complex.closedRightHalfPlane ∩ Metric.closedBall (0 : ℂ) R
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R).inter_left Complex.isClosed_closedRightHalfPlane
  have hf_cont : ContinuousOn f K := fun s hs ↦
    (continuousAt_resolvent_transfer A B C fun hmem ↦
      (hA s hmem).not_ge (Complex.mem_closedRightHalfPlane_iff.mp hs.1)).continuousWithinAt
  obtain ⟨M, hM⟩ := (hK_comp.image_of_continuousOn hf_cont).bddAbove
  refine ⟨max M (‖B‖ * ‖C‖), ?_⟩
  rintro _ ⟨s, hs_re, rfl⟩
  by_cases hs_ball : s ∈ Metric.closedBall (0 : ℂ) R
  · exact (hM ⟨s, ⟨hs_re, hs_ball⟩, rfl⟩).trans (le_max_left _ _)
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hs_ball
    have hsA : ‖A‖ < ‖s‖ := by linarith
    have hsub1 : 1 ≤ ‖s‖ - ‖A‖ := by linarith
    have hdiv : (‖B‖ * ‖C‖) / (‖s‖ - ‖A‖) ≤ ‖B‖ * ‖C‖ :=
      div_le_self (by positivity) hsub1
    exact (resolvent_transfer_le_div_of_norm_lt A B C hsA).trans
      (hdiv.trans (le_max_right _ _))

end TransferBounds

variable {n p q : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]

/-- For `0 < ε` and Hurwitz-stable `A` (`∀ z ∈ spectrum ℂ A, z.re < 0`), the structured
pseudospectrum `structuredPseudospectrum A B C ε` is disjoint from `Complex.closedRightHalfPlane`
if and only if `‖C * (s • 1 - A)⁻¹ * B‖ < ε⁻¹` for all `s ∈ Complex.closedRightHalfPlane`. -/
theorem disjoint_structuredPseudospectrum_rhp_iff_forall_resolvent_lt
    (A : Matrix n n ℂ) (B : Matrix n p ℂ) (C : Matrix q n ℂ)
    {ε : ℝ} (hε : 0 < ε) (hA : ∀ z ∈ spectrum ℂ A, z.re < 0) :
    Disjoint (structuredPseudospectrum A B C ε) Complex.closedRightHalfPlane ↔
      ∀ s ∈ Complex.closedRightHalfPlane, ‖C * (s • 1 - A)⁻¹ * B‖ < ε⁻¹ := by
  rw [Set.disjoint_right]
  refine forall_congr' fun s ↦ imp_congr_right fun hs_re ↦ ?_
  rw [Complex.mem_closedRightHalfPlane_iff] at hs_re
  have hs_not : s ∉ spectrum ℂ A := fun hmem ↦ (hA s hmem).not_ge hs_re
  rw [mem_structuredPseudospectrum_of_notMem_spectrum_iff hs_not hε, not_le]

/-- **Transfer-norm supremum criterion for right-half-plane structured pseudospectral avoidance**:
for `0 < ε` and Hurwitz-stable `A` (`∀ z ∈ spectrum ℂ A, z.re < 0`),
`structuredPseudospectrum A B C ε` is disjoint from `Complex.closedRightHalfPlane` if and only if
`sSup ((fun s : ℂ ↦ ‖C * (s • 1 - A)⁻¹ * B‖) '' Complex.closedRightHalfPlane) < ε⁻¹`. -/
theorem disjoint_structuredPseudospectrum_rhp_iff_sSup_resolvent_lt
    (A : Matrix n n ℂ) (B : Matrix n p ℂ) (C : Matrix q n ℂ)
    {ε : ℝ} (hε : 0 < ε) (hA : ∀ z ∈ spectrum ℂ A, z.re < 0) :
    Disjoint (structuredPseudospectrum A B C ε) Complex.closedRightHalfPlane ↔
      sSup ((fun s : ℂ ↦ ‖C * (s • 1 - A)⁻¹ * B‖) '' Complex.closedRightHalfPlane) < ε⁻¹ := by
  rw [disjoint_structuredPseudospectrum_rhp_iff_forall_resolvent_lt A B C hε hA]
  let f : ℂ → ℝ := fun s ↦ ‖C * (s • 1 - A)⁻¹ * B‖
  constructor
  · intro hall
    let R : ℝ := ‖A‖ + 2 * ε * (‖B‖ * ‖C‖) + 1
    have hR_nonneg : 0 ≤ R := by positivity
    let K : Set ℂ := Complex.closedRightHalfPlane ∩ Metric.closedBall (0 : ℂ) R
    have hK_comp : IsCompact K :=
      (isCompact_closedBall (0 : ℂ) R).inter_left Complex.isClosed_closedRightHalfPlane
    have hK_ne : K.Nonempty :=
      ⟨0, by simp, by simp [Metric.mem_closedBall, hR_nonneg]⟩
    have hf_cont : ContinuousOn f K := fun s hs ↦
      (continuousAt_resolvent_transfer A B C fun hmem ↦
        (hA s hmem).not_ge (Complex.mem_closedRightHalfPlane_iff.mp hs.1)).continuousWithinAt
    obtain ⟨s₀, hs₀, hmax⟩ := hK_comp.exists_isMaxOn hK_ne hf_cont
    have h_inv_pos : 0 < ε⁻¹ := inv_pos.mpr hε
    have hbound : sSup (f '' Complex.closedRightHalfPlane) ≤ max (f s₀) (2⁻¹ * ε⁻¹) := by
      refine csSup_le ⟨f 0, 0, by simp, rfl⟩ ?_
      rintro _ ⟨s, hs_re, rfl⟩
      by_cases hs_ball : s ∈ Metric.closedBall (0 : ℂ) R
      · exact (hmax ⟨hs_re, hs_ball⟩).trans (le_max_left _ _)
      · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hs_ball
        have hsA : ‖A‖ < ‖s‖ := by
          have : 0 ≤ 2 * ε * (‖B‖ * ‖C‖) := by positivity
          linarith
        have hsub_pos : 0 < ‖s‖ - ‖A‖ := sub_pos.mpr hsA
        have htail : (‖B‖ * ‖C‖) / (‖s‖ - ‖A‖) ≤ 2⁻¹ * ε⁻¹ := by
          rw [div_le_iff₀ hsub_pos]
          have hgt : 2 * ε * (‖B‖ * ‖C‖) + 1 < ‖s‖ - ‖A‖ := by linarith
          have hm := mul_lt_mul_of_pos_left hgt (by positivity : 0 < 2⁻¹ * ε⁻¹)
          have hcancel : (2⁻¹ * ε⁻¹) * (2 * ε * (‖B‖ * ‖C‖) + 1) =
              ‖B‖ * ‖C‖ + 2⁻¹ * ε⁻¹ := by
            field_simp [hε.ne']
          linarith
        exact (resolvent_transfer_le_div_of_norm_lt A B C hsA).trans
          (htail.trans (le_max_right _ _))
    exact hbound.trans_lt (max_lt (hall s₀ hs₀.1) (by linarith))
  · intro hsSup s hs_re
    exact (le_csSup (bddAbove_l2_opNorm_resolvent_rhp A B C hA) ⟨s, hs_re, rfl⟩).trans_lt hsSup

/-- On a nonempty index type with `0 < ε` and Hurwitz-stable `A`
(`∀ z ∈ spectrum ℂ A, z.re < 0`), `structuredPseudospectralAbscissa A B C ε < 0` holds if and
only if `sSup ((fun s : ℂ ↦ ‖C * (s • 1 - A)⁻¹ * B‖) '' Complex.closedRightHalfPlane) < ε⁻¹`.
-/
theorem structuredPseudospectralAbscissa_lt_zero_iff_sSup_resolvent_lt [Nonempty n]
    (A : Matrix n n ℂ) (B : Matrix n p ℂ) (C : Matrix q n ℂ)
    {ε : ℝ} (hε : 0 < ε) (hA : ∀ z ∈ spectrum ℂ A, z.re < 0) :
    structuredPseudospectralAbscissa A B C ε < 0 ↔
      sSup ((fun s : ℂ ↦ ‖C * (s • 1 - A)⁻¹ * B‖) '' Complex.closedRightHalfPlane) < ε⁻¹ := by
  rw [structuredPseudospectralAbscissa_lt_zero_iff_disjoint_rhp A B C hε.le,
    disjoint_structuredPseudospectrum_rhp_iff_sSup_resolvent_lt A B C hε hA]

end HurwitzRHP

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

private lemma l2_opNorm_fin_one (M : Matrix (Fin 1) (Fin 1) ℂ) : ‖M‖ = ‖M 0 0‖ := by
  have hdiag : M = diagonal (fun _ : Fin 1 ↦ M 0 0) := by
    ext i j
    fin_cases i; fin_cases j; simp
  conv_lhs => rw [hdiag]
  rw [Matrix.l2_opNorm_diagonal]
  simp [Pi.norm_def]

/-- **Concrete `Fin 2` non-normal Hurwitz witness**: for the upper-triangular Jordan block
`A = ![![-1, 1], ![0, -1]]` with `B = ![![0], ![1]]` and `C = ![![1, 0]]`, `A` is Hurwitz-stable,
the right-half-plane transfer norm supremum equals `1`, the structured pseudospectral abscissa at
radius `1 / 2` is strictly negative, and at critical radius `1` the origin enters the structured
pseudospectrum so the abscissa is nonnegative. -/
theorem structuredPseudospectrum_hurwitz_fin_two_example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![-1, 1], ![0, -1]]
    let B : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![0], ![1]]
    let C : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1, 0]]
    (∀ z ∈ spectrum ℂ A, z.re < 0) ∧
      sSup ((fun s : ℂ ↦ ‖C * (s • 1 - A)⁻¹ * B‖) '' Complex.closedRightHalfPlane) = 1 ∧
      structuredPseudospectralAbscissa A B C (1 / 2) < 0 ∧
      0 ≤ structuredPseudospectralAbscissa A B C 1 := by
  intro A B C
  have hdet_formula : ∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A).det = (z + 1) ^ 2 := by
    intro z
    rw [Matrix.det_fin_two]
    simp [A]
    ring
  have hA : ∀ z ∈ spectrum ℂ A, z.re < 0 := by
    intro z hz
    have hdet0 : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A).det = 0 := by
      simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
        isUnit_iff_ne_zero] using hz
    rw [hdet_formula] at hdet0
    have hz1 : z = -1 := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hdet0)
    subst hz1
    norm_num
  have htrans : ∀ s : ℂ, 0 ≤ s.re → ‖C * (s • 1 - A)⁻¹ * B‖ = (‖s + 1‖ ^ 2)⁻¹ := by
    intro s hs_re
    have hs1_re : 1 ≤ (s + 1).re := by simp; linarith
    have hs1_ne : s + 1 ≠ 0 := fun h ↦ by simp [h] at hs1_re; linarith
    let R : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![(s + 1)⁻¹, ((s + 1) ^ 2)⁻¹], ![0, (s + 1)⁻¹]]
    have hinv : (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A)⁻¹ = R := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, R, Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp [hs1_ne]
      ring
    rw [hinv, l2_opNorm_fin_one]
    have hentry : (C * R * B) 0 0 = ((s + 1) ^ 2)⁻¹ := by
      simp [B, C, R, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hentry, norm_inv, norm_pow]
  have hsSup : sSup ((fun s : ℂ ↦ ‖C * (s • 1 - A)⁻¹ * B‖) '' Complex.closedRightHalfPlane) =
      1 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨‖C * ((0 : ℂ) • 1 - A)⁻¹ * B‖, 0, by simp, rfl⟩ ?_
      rintro _ ⟨s, hs_re, rfl⟩
      rw [Complex.mem_closedRightHalfPlane_iff] at hs_re
      dsimp only
      rw [htrans s hs_re]
      have h1_le_norm : 1 ≤ ‖s + 1‖ := by
        have hre : 1 ≤ (s + 1).re := by simp; linarith
        exact hre.trans (Complex.re_le_norm (s + 1))
      have h1_le_sq : 1 ≤ ‖s + 1‖ ^ 2 := by nlinarith
      exact inv_le_one_of_one_le₀ h1_le_sq
    · have h0 : ‖C * ((0 : ℂ) • 1 - A)⁻¹ * B‖ = 1 := by
        rw [htrans 0 (by simp)]
        simp
      rw [← h0]
      exact le_csSup (bddAbove_l2_opNorm_resolvent_rhp A B C hA) ⟨0, by simp, rfl⟩
  have hlt_half : structuredPseudospectralAbscissa A B C (1 / 2) < 0 := by
    rw [structuredPseudospectralAbscissa_lt_zero_iff_sSup_resolvent_lt A B C (by norm_num) hA,
      hsSup]
    norm_num
  have hge_one : 0 ≤ structuredPseudospectralAbscissa A B C 1 := by
    have h0_mem : (0 : ℂ) ∈ structuredPseudospectrum A B C 1 := by
      rw [mem_structuredPseudospectrum_iff_resolvent (by norm_num)]
      right
      rw [htrans 0 (by simp)]
      norm_num
    simpa using re_le_structuredPseudospectralAbscissa h0_mem
  exact ⟨hA, hsSup, hlt_half, hge_one⟩

/-- **Sharpness of the Hurwitz hypothesis (`Fin 2` unobservable counterexample)**: for
`A = ![![0, 0], ![0, -1]]`, `B = ![![0], ![1]]`, and `C = ![![0, 1]]`, the unstable mode at `0`
is decoupled from `B` and `C`, so the right-half-plane transfer norm supremum equals
`1 < (1 / 2)⁻¹`, yet `0 ∈ structuredPseudospectrum A B C (1 / 2)` and the structured
pseudospectrum is not disjoint from `Complex.closedRightHalfPlane`. -/
theorem not_disjoint_structuredPseudospectrum_rhp_of_not_hurwitz_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![0, -1]]
    let B : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![0], ![1]]
    let C : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![0, 1]]
    (0 : ℂ) ∈ structuredPseudospectrum A B C (1 / 2) ∧
      0 ≤ structuredPseudospectralAbscissa A B C (1 / 2) ∧
      ¬ Disjoint (structuredPseudospectrum A B C (1 / 2)) Complex.closedRightHalfPlane ∧
      sSup ((fun s : ℂ ↦ ‖C * (s • 1 - A)⁻¹ * B‖) '' Complex.closedRightHalfPlane) = 1 := by
  intro A B C
  have h0_spec : (0 : ℂ) ∈ spectrum ℂ A := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not, Matrix.det_fin_two]
    simp [A]
  have h0_mem : (0 : ℂ) ∈ structuredPseudospectrum A B C (1 / 2) :=
    spectrum_subset_structuredPseudospectrum A B C (by norm_num) h0_spec
  have h0_absc : 0 ≤ structuredPseudospectralAbscissa A B C (1 / 2) := by
    simpa using re_le_structuredPseudospectralAbscissa h0_mem
  have hnot_disj :
      ¬ Disjoint (structuredPseudospectrum A B C (1 / 2)) Complex.closedRightHalfPlane := by
    intro hdisj
    exact Set.disjoint_left.mp hdisj h0_mem (by simp)
  have htrans_ne : ∀ s : ℂ, 0 ≤ s.re → s ≠ 0 →
      ‖C * (s • 1 - A)⁻¹ * B‖ = ‖s + 1‖⁻¹ := by
    intro s hs_re hs0
    have hs1_re : 1 ≤ (s + 1).re := by simp; linarith
    have hs1_ne : s + 1 ≠ 0 := fun h ↦ by simp [h] at hs1_re; linarith
    let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![s⁻¹, 0], ![0, (s + 1)⁻¹]]
    have hinv : (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A)⁻¹ = R := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, R, Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp [hs0, hs1_ne]
    rw [hinv, l2_opNorm_fin_one]
    have hentry : (C * R * B) 0 0 = (s + 1)⁻¹ := by
      simp [B, C, R, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hentry, norm_inv]
  have htrans_le_one : ∀ s : ℂ, 0 ≤ s.re → ‖C * (s • 1 - A)⁻¹ * B‖ ≤ 1 := by
    intro s hs_re
    by_cases hs0 : s = 0
    · subst hs0
      have hdet0 : ¬ IsUnit (((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A).det) := by
        rw [isUnit_iff_ne_zero, not_not, Matrix.det_fin_two]
        simp [A]
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet0]
      simp
    · rw [htrans_ne s hs_re hs0]
      have hre : 1 ≤ (s + 1).re := by simp; linarith
      exact inv_le_one_of_one_le₀ (hre.trans (Complex.re_le_norm (s + 1)))
  have hbdd : BddAbove ((fun s : ℂ ↦ ‖C * (s • 1 - A)⁻¹ * B‖) '' Complex.closedRightHalfPlane) :=
    ⟨1, by
      rintro _ ⟨s, hs_re, rfl⟩
      exact htrans_le_one s (Complex.mem_closedRightHalfPlane_iff.mp hs_re)⟩
  have hsSup : sSup ((fun s : ℂ ↦ ‖C * (s • 1 - A)⁻¹ * B‖) '' Complex.closedRightHalfPlane) =
      1 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨‖C * ((0 : ℂ) • 1 - A)⁻¹ * B‖, 0, by simp, rfl⟩ ?_
      rintro _ ⟨s, hs_re, rfl⟩
      exact htrans_le_one s (Complex.mem_closedRightHalfPlane_iff.mp hs_re)
    · refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
      let t : ℝ := δ / 2
      have ht_pos : 0 < t := by positivity
      have ht_re : 0 ≤ (t : ℂ).re := by simp [ht_pos.le]
      have ht_ne : (t : ℂ) ≠ 0 := by exact_mod_cast ht_pos.ne'
      have hval : ‖C * ((t : ℂ) • 1 - A)⁻¹ * B‖ = (t + 1)⁻¹ := by
        rw [htrans_ne (t : ℂ) ht_re ht_ne]
        have hcast : ((t : ℂ) + 1) = ((t + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hmem_le : (t + 1)⁻¹ ≤
          sSup ((fun s : ℂ ↦ ‖C * (s • 1 - A)⁻¹ * B‖) '' Complex.closedRightHalfPlane) := by
        rw [← hval]
        exact le_csSup hbdd ⟨(t : ℂ), Complex.mem_closedRightHalfPlane_iff.mpr ht_re, rfl⟩
      have h1_sub : 1 - δ / 2 ≤ (t + 1)⁻¹ := by
        change 1 - t ≤ (t + 1)⁻¹
        rw [← one_div, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg t]
      linarith
  exact ⟨h0_mem, h0_absc, hnot_disj, hsSup⟩

end Witnesses

end Matrix
