module

public import PaperLib.LinearAlgebra.Basis.DysonDynamics.Nonstationary
public import Mathlib.Analysis.InnerProductSpace.Trace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Rank-One Dyadic State Projectors and Biorthonormal Spectral Decomposition

Operator-theoretic infrastructure for rank-one outer-product dyads, metric-adapted dyadic state
projectors, Liouville–von Neumann commutator evolution, $\Theta$-biorthonormal bases, resolutions of
the identity, and spectral decompositions of $\Theta$-quasi-Hermitian observables on complex Hilbert
spaces:

1. **Algebraic calculus of outer-product dyads**: composition, left/right operator action,
   adjoints, cyclic trace identities, and faithfulness of $\mathrm{tr}(M^\dagger M) = 0 \iff M = 0$.
2. **Rank-one dyadic state projectors**: oblique rank-one projector
   $\pi_\psi = \frac{|\psi\rangle\langle\!\langle \psi|}{\langle\!\langle \psi | \psi \rangle}$,
   idempotence, $\Theta$-orthogonal kernel, unit trace, $\Theta$-quasi-Hermiticity, expectation
   trace identity, and Dyson conjugation to the physical orthogonal projector.
3. **Liouville–von Neumann commutator evolution and uniqueness**: differentiation of rank-one dyad
   curves, $\mathrm{i}\dot{\pi}_\psi(t) = [G(t), \pi_\psi(t)]$, uniqueness via the Hilbert–Schmidt
   norm, and invariance of stationary eigenstate projectors.
4. **Metric-biorthonormal bases and completeness**: biorthonormal bases, coordinate expansions,
   resolutions of the identity, dyadic decompositions of $\Theta$ and $\Theta^{-1}$, and pullback of
   orthonormal bases along Dyson maps.
5. **Biorthonormal spectral decomposition and comoving eigenbases**: existence of biorthonormal
   eigenbases, biorthonormal orthogonality of distinct eigenspaces, spectral projector expansions,
   Parseval and expectation identities, and Coriolis evolution of comoving eigenbases.

## Main definitions

* `PaperLib.ContinuousLinearMap.dysonProjector`,
  `PaperLib.ContinuousLinearMap.IsBiorthonormal`,
  `PaperLib.ContinuousLinearMap.IsBiorthonormal.basis`,
  `PaperLib.ContinuousLinearMap.IsBiorthonormal.doubleKetBasis`.

## Main results

* `PaperLib.ContinuousLinearMap.rankOne_comp_rankOne`,
  `PaperLib.ContinuousLinearMap.trace_comp_comm`,
  `PaperLib.ContinuousLinearMap.trace_adjoint_comp_self_eq_zero`.
* `PaperLib.ContinuousLinearMap.dysonProjector_idem`,
  `PaperLib.ContinuousLinearMap.mem_range_dysonProjector_iff`,
  `PaperLib.ContinuousLinearMap.mem_ker_dysonProjector_iff`,
  `PaperLib.ContinuousLinearMap.isQuasiHermitianWith_dysonProjector`,
  `PaperLib.ContinuousLinearMap.trace_dysonProjector`,
  `PaperLib.ContinuousLinearMap.trace_dysonProjector_comp`,
  `PaperLib.ContinuousLinearMap.conj_dysonProjector_dysonMetric`.
* `PaperLib.ContinuousLinearMap.deriv_rankOne`,
  `PaperLib.ContinuousLinearMap.dysonProjector_commutator_deriv`,
  `PaperLib.ContinuousLinearMap.dysonGenerator_commutator_unique`,
  `PaperLib.ContinuousLinearMap.dysonProjector_evolution_unique`,
  `PaperLib.ContinuousLinearMap.dysonProjector_stationary_eigenstate`.
* `PaperLib.ContinuousLinearMap.IsBiorthonormal.linearIndependent`,
  `PaperLib.ContinuousLinearMap.IsBiorthonormal.repr_eq`,
  `PaperLib.ContinuousLinearMap.IsBiorthonormal.sum_rankOne_eq_id`,
  `PaperLib.ContinuousLinearMap.IsBiorthonormal.sum_dysonProjector_eq_id`,
  `PaperLib.ContinuousLinearMap.IsBiorthonormal.dysonMetric_eq_sum_rankOne`,
  `PaperLib.ContinuousLinearMap.IsBiorthonormal.dysonMetric_inv_eq_sum_rankOne`,
  `PaperLib.ContinuousLinearMap.IsBiorthonormal.of_orthonormalBasis`.
* `PaperLib.ContinuousLinearMap.exists_biorthonormal_eigenbasis`,
  `PaperLib.ContinuousLinearMap.biorthonormal_eigenvectors_orthogonal`,
  `PaperLib.ContinuousLinearMap.spectral_decomposition_of_biorthonormal`,
  `PaperLib.ContinuousLinearMap.comoving_eigenbasis_evol`,
  `PaperLib.ContinuousLinearMap.comoving_spectral_expansion`.

## References

* F. G. Scholtz, H. B. Geyer, and F. J. W. Hahne, *Quasi-Hermitian operators in quantum mechanics
  and the variational principle*, Annals of Physics **213** (1992), no. 1, 74–101,
  DOI `10.1016/0003-4916(92)90284-s`.
* A. Mostafazadeh, *Pseudo-Hermitian representation of quantum mechanics*, International Journal
  of Geometric Methods in Modern Physics **7** (2010), no. 7, 1191–1306,
  DOI `10.1142/s0219887810004816`.
* A. Fring and M. H. Y. Moussa, *Unitary quantum evolution for time-dependent quasi-Hermitian
  systems with nonobservable Hamiltonians*, Physical Review A **93** (2016), no. 4, 042114,
  DOI `10.1103/physreva.93.042114`.
* T. Kato, *Perturbation Theory for Linear Operators*, Classics in Mathematics, Springer-Verlag,
  Berlin, 1995, DOI `10.1007/978-3-642-66282-9`.
* J. Weidmann, *Linear Operators in Hilbert Spaces*, Graduate Texts in Mathematics **68**,
  Springer, New York, 1980, DOI `10.1007/978-1-4612-6027-1`.
-/

public section

open scoped InnerProductSpace

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

/-! ### Part 1: Algebraic Calculus of Outer-Product Dyads -/

section DyadAlgebra

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- **Composition of outer-product dyads**:
`(|u₁⟩⟨v₁|) ∘ (|u₂⟩⟨v₂|) = ⟨v₁, u₂⟩ |u₁⟩⟨v₂|`. -/
theorem rankOne_comp_rankOne (u₁ : E) (v₁ u₂ : F) (v₂ : G) :
    InnerProductSpace.rankOne ℂ u₁ v₁ ∘L InnerProductSpace.rankOne ℂ u₂ v₂ =
      ⟪v₁, u₂⟫_ℂ • InnerProductSpace.rankOne ℂ u₁ v₂ := by
  ext χ
  simp only [comp_apply, smul_apply, InnerProductSpace.rankOne_apply, inner_smul_right, smul_smul]
  rw [mul_comm]

/-- **Left operator action on an outer-product dyad**: `A ∘ |u⟩⟨v| = |A u⟩⟨v|`. -/
theorem comp_rankOne (A : E →L[ℂ] F) (u : E) (v : G) :
    A ∘L InnerProductSpace.rankOne ℂ u v = InnerProductSpace.rankOne ℂ (A u) v :=
  InnerProductSpace.comp_rankOne u v A

end DyadAlgebra

section DyadAdjoint

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- **Right operator action on an outer-product dyad**: `|u⟩⟨v| ∘ A = |u⟩⟨A† v|`. -/
theorem rankOne_comp_eq (u : F) (v : E) (A : G →L[ℂ] E) :
    InnerProductSpace.rankOne ℂ u v ∘L A = InnerProductSpace.rankOne ℂ u (adjoint A v) :=
  InnerProductSpace.rankOne_comp u v A

/-- **Adjoint of an outer-product dyad**: `(|u⟩⟨v|)† = |v⟩⟨u|`. -/
theorem adjoint_rankOne [CompleteSpace F] (u : E) (v : F) :
    adjoint (InnerProductSpace.rankOne ℂ u v) = InnerProductSpace.rankOne ℂ v u :=
  InnerProductSpace.adjoint_rankOne u v

end DyadAdjoint

section DyadTrace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- **Cyclic invariance of the trace for bounded linear endomorphisms**:
`tr(A ∘ B) = tr(B ∘ A)`. -/
theorem trace_comp_comm (A B : H →L[ℂ] H) :
    ((A ∘L B : H →L[ℂ] H) : H →ₗ[ℂ] H).trace ℂ H =
      ((B ∘L A : H →L[ℂ] H) : H →ₗ[ℂ] H).trace ℂ H := by
  rw [toLinearMap_comp, LinearMap.trace_comp_comm', ← toLinearMap_comp]

/-- **Trace of a right-composed dyad**: `tr(|u⟩⟨v| ∘ A) = ⟨v, A u⟩`. -/
theorem trace_rankOne_comp (u v : H) (A : H →L[ℂ] H) :
    ((InnerProductSpace.rankOne ℂ u v ∘L A : H →L[ℂ] H) : H →ₗ[ℂ] H).trace ℂ H =
      ⟪v, A u⟫_ℂ := by
  rw [trace_comp_comm, comp_rankOne]
  exact InnerProductSpace.trace_rankOne (A u) v

/-- **Trace of a left-composed dyad**: `tr(A ∘ |u⟩⟨v|) = ⟨v, A u⟩`. -/
theorem trace_comp_rankOne (A : H →L[ℂ] H) (u v : H) :
    ((A ∘L InnerProductSpace.rankOne ℂ u v : H →L[ℂ] H) : H →ₗ[ℂ] H).trace ℂ H =
      ⟪v, A u⟫_ℂ := by
  rw [comp_rankOne]
  exact InnerProductSpace.trace_rankOne (A u) v

end DyadTrace

section FiniteDimTrace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

/-- **Faithfulness of the Hilbert–Schmidt trace norm**: on a finite-dimensional complex Hilbert
space, `tr(M† ∘ M) = 0` if and only if `M = 0`. -/
theorem trace_adjoint_comp_self_eq_zero (M : H →L[ℂ] H) :
    ((adjoint M ∘L M : H →L[ℂ] H) : H →ₗ[ℂ] H).trace ℂ H = 0 ↔ M = 0 := by
  let b := stdOrthonormalBasis ℂ H
  have htr : ((adjoint M ∘L M : H →L[ℂ] H) : H →ₗ[ℂ] H).trace ℂ H =
      ((∑ i, ‖M (b i)‖ ^ 2 : ℝ) : ℂ) := by
    rw [LinearMap.trace_eq_sum_inner _ b, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪b i, (adjoint M ∘L M) (b i)⟫_ℂ = ((‖M (b i)‖ ^ 2 : ℝ) : ℂ)
    rw [comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [htr, Complex.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ‖M (b i)‖]
  simp only [Finset.mem_univ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff,
    norm_eq_zero, true_implies]
  refine ⟨fun h ↦ _root_.ContinuousLinearMap.coe_injective (b.toBasis.ext fun i ↦ h i), ?_⟩
  intro h i
  rw [h, zero_apply]

end FiniteDimTrace

/-! ### Part 2: Rank-One Dyadic State Projectors -/

section DyadicProjectorBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The **rank-one dyadic state projector**
$\pi_\psi = \frac{|\psi\rangle\langle\!\langle \psi|}{\langle\!\langle \psi | \psi \rangle}
\in \mathcal{B}(H)$ associated with a metric $\Theta \in \mathcal{B}(H)$ and vector
$\psi \in H$. -/
@[expose] noncomputable def dysonProjector (Θ : H →L[ℂ] H) (ψ : H) : H →L[ℂ] H :=
  (dysonDoubleBra Θ ψ ψ)⁻¹ • InnerProductSpace.rankOne ℂ ψ (dysonDoubleKet Θ ψ)

/-- Definitional expansion of `PaperLib.ContinuousLinearMap.dysonProjector`. -/
theorem dysonProjector_def (Θ : H →L[ℂ] H) (ψ : H) :
    dysonProjector Θ ψ =
      (dysonDoubleBra Θ ψ ψ)⁻¹ • InnerProductSpace.rankOne ℂ ψ (dysonDoubleKet Θ ψ) := rfl

@[simp, grind =]
theorem dysonProjector_apply (Θ : H →L[ℂ] H) (ψ χ : H) :
    dysonProjector Θ ψ χ = ((⟪ψ, Θ ψ⟫_ℂ)⁻¹ * ⟪Θ ψ, χ⟫_ℂ) • ψ := by
  rw [dysonProjector_def, smul_apply, InnerProductSpace.rankOne_apply, dysonDoubleKet_apply,
    dysonDoubleBra_apply, smul_smul]

@[simp]
theorem dysonProjector_zero (Θ : H →L[ℂ] H) :
    dysonProjector Θ 0 = 0 := by
  ext χ
  simp

end DyadicProjectorBasic

section DyadicProjectorProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Action of `dysonProjector Θ ψ` when $\Theta$ is self-adjoint:
$\pi_\psi(\chi) = \frac{\langle\!\langle \psi | \chi \rangle}{\langle\!\langle \psi | \psi \rangle}
|\psi\rangle$. -/
theorem dysonProjector_apply_of_isSelfAdjoint {Θ : H →L[ℂ] H} (hΘ : IsSelfAdjoint Θ)
    (ψ χ : H) :
    dysonProjector Θ ψ χ = (dysonDoubleBra Θ ψ χ / dysonDoubleBra Θ ψ ψ) • ψ := by
  rw [dysonProjector_apply, dysonDoubleBra_apply, dysonDoubleBra_apply,
    ← dysonDoubleKet_apply Θ ψ, ← dysonDoubleBra_eq_inner_doubleKet hΘ, dysonDoubleBra_apply,
    div_eq_inv_mul]

/-- **Idempotence of `dysonProjector` (composition form)**: $\pi_\psi \circ \pi_\psi = \pi_\psi$
for a positive-definite metric $\Theta$ and nonzero $\psi$. -/
theorem dysonProjector_idem {Θ : H →L[ℂ] H} (hΘ : IsPosDefMetric Θ)
    {ψ : H} (hψ : ψ ≠ 0) :
    dysonProjector Θ ψ ∘L dysonProjector Θ ψ = dysonProjector Θ ψ := by
  have hN : dysonDoubleBra Θ ψ ψ ≠ 0 := hΘ.inner_ne_zero hψ
  have hinner : ⟪dysonDoubleKet Θ ψ, ψ⟫_ℂ = dysonDoubleBra Θ ψ ψ :=
    (dysonDoubleBra_eq_inner_doubleKet hΘ.isSelfAdjoint ψ ψ).symm
  rw [dysonProjector_def, smul_comp, comp_smul, rankOne_comp_rankOne, hinner, smul_smul,
    smul_smul, mul_assoc, inv_mul_cancel₀ hN, mul_one]

/-- **Idempotence of `dysonProjector` (algebra product form)**: $\pi_\psi^2 = \pi_\psi$. -/
theorem dysonProjector_mul_self {Θ : H →L[ℂ] H} (hΘ : IsPosDefMetric Θ)
    {ψ : H} (hψ : ψ ≠ 0) :
    dysonProjector Θ ψ * dysonProjector Θ ψ = dysonProjector Θ ψ :=
  dysonProjector_idem hΘ hψ

/-- **Idempotence predicate for `dysonProjector`**: `IsIdempotentElem (dysonProjector Θ ψ)`. -/
theorem isIdempotentElem_dysonProjector {Θ : H →L[ℂ] H} (hΘ : IsPosDefMetric Θ)
    {ψ : H} (hψ : ψ ≠ 0) :
    IsIdempotentElem (dysonProjector Θ ψ) :=
  dysonProjector_idem hΘ hψ

/-- **Fixed vector property**: $\pi_\psi(\psi) = \psi$ for a positive-definite metric $\Theta$
and nonzero $\psi$. -/
theorem dysonProjector_apply_self {Θ : H →L[ℂ] H} (hΘ : IsPosDefMetric Θ)
    {ψ : H} (hψ : ψ ≠ 0) :
    dysonProjector Θ ψ ψ = ψ := by
  have hN : ⟪ψ, Θ ψ⟫_ℂ ≠ 0 := hΘ.inner_ne_zero hψ
  have hinner : ⟪Θ ψ, ψ⟫_ℂ = ⟪ψ, Θ ψ⟫_ℂ :=
    (isSelfAdjoint_iff_isSymmetric.mp hΘ.isSelfAdjoint) ψ ψ
  rw [dysonProjector_apply, hinner, inv_mul_cancel₀ hN, one_smul]

/-- **Range characterization of `dysonProjector`**: $\chi \in \mathrm{ran}(\pi_\psi)$ if and
only if $\chi = c \cdot \psi$ for some $c \in \mathbb{C}$. -/
theorem mem_range_dysonProjector_iff {Θ : H →L[ℂ] H} (hΘ : IsPosDefMetric Θ)
    {ψ : H} (hψ : ψ ≠ 0) (χ : H) :
    χ ∈ (dysonProjector Θ ψ).range ↔ ∃ c : ℂ, χ = c • ψ := by
  rw [LinearMap.mem_range]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, ?_⟩
  · refine ⟨(⟪ψ, Θ ψ⟫_ℂ)⁻¹ * ⟪Θ ψ, y⟫_ℂ, ?_⟩
    change dysonProjector Θ ψ y = χ at hy
    rw [← hy, dysonProjector_apply]
  · rintro ⟨c, rfl⟩
    refine ⟨c • ψ, ?_⟩
    change dysonProjector Θ ψ (c • ψ) = c • ψ
    rw [map_smul, dysonProjector_apply_self hΘ hψ]

/-- **Kernel characterization of `dysonProjector`**: $\chi \in \ker(\pi_\psi)$ if and only if
$\langle\!\langle \psi | \chi \rangle = 0$ (the $\Theta$-orthogonal complement of $\psi$). -/
theorem mem_ker_dysonProjector_iff {Θ : H →L[ℂ] H} (hΘ : IsPosDefMetric Θ)
    {ψ : H} (hψ : ψ ≠ 0) (χ : H) :
    χ ∈ (dysonProjector Θ ψ).ker ↔ dysonDoubleBra Θ ψ χ = 0 := by
  have hN : ⟪ψ, Θ ψ⟫_ℂ ≠ 0 := hΘ.inner_ne_zero hψ
  change χ ∈ (dysonProjector Θ ψ : H →ₗ[ℂ] H).ker ↔ dysonDoubleBra Θ ψ χ = 0
  rw [LinearMap.mem_ker]
  change dysonProjector Θ ψ χ = 0 ↔ dysonDoubleBra Θ ψ χ = 0
  rw [dysonProjector_apply, smul_eq_zero, or_iff_left hψ, mul_eq_zero,
    or_iff_right (inv_ne_zero hN), ← dysonDoubleKet_apply Θ ψ,
    ← dysonDoubleBra_eq_inner_doubleKet hΘ.isSelfAdjoint]

/-- **Metric intertwining of `dysonProjector`**: $\pi_\psi^\dagger \Theta = \Theta \pi_\psi$
whenever $\Theta$ is self-adjoint. -/
theorem adjoint_dysonProjector_comp {Θ : H →L[ℂ] H} (hΘ : IsSelfAdjoint Θ) (ψ : H) :
    adjoint (dysonProjector Θ ψ) ∘L Θ = Θ ∘L dysonProjector Θ ψ := by
  have hconj : starRingEnd ℂ (dysonDoubleBra Θ ψ ψ)⁻¹ = (dysonDoubleBra Θ ψ ψ)⁻¹ := by
    rw [map_inv₀, dysonDoubleBra_apply, inner_eq_re_of_isSelfAdjoint hΘ ψ, Complex.conj_ofReal]
  rw [dysonProjector_def, map_smulₛₗ, hconj, adjoint_rankOne, smul_comp, comp_smul,
    rankOne_comp_eq, comp_rankOne, hΘ.adjoint_eq, dysonDoubleKet_apply]

/-- **Quasi-Hermiticity of `dysonProjector`**: $\pi_\psi$ is $\Theta$-quasi-Hermitian for any
positive-definite metric $\Theta$. -/
theorem isQuasiHermitianWith_dysonProjector {Θ : H →L[ℂ] H} (hΘ : IsPosDefMetric Θ) (ψ : H) :
    IsQuasiHermitianWith (dysonProjector Θ ψ) Θ :=
  ⟨hΘ, adjoint_dysonProjector_comp hΘ.isSelfAdjoint ψ⟩

/-- **Dyson similarity conjugation of `dysonProjector`**: for an invertible Dyson map
$\Omega : H \simeq_L[\mathbb{C}] L$ with induced metric $\Theta = \Omega^\dagger \Omega$,
$\Omega \circ \pi_\psi \circ \Omega^{-1} = \pi_{\Omega \psi}^{(L)}$ is the orthogonal dyadic
projector on $L$ with respect to the identity metric. -/
theorem conj_dysonProjector_dysonMetric {L : Type*}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (Ω : H ≃L[ℂ] L) (ψ : H) :
    (Ω : H →L[ℂ] L) ∘L dysonProjector (dysonMetric Ω) ψ ∘L (Ω.symm : L →L[ℂ] H) =
      dysonProjector (_root_.ContinuousLinearMap.id ℂ L) (Ω ψ) := by
  have hbra : dysonDoubleBra (dysonMetric Ω) ψ ψ =
      dysonDoubleBra (_root_.ContinuousLinearMap.id ℂ L) (Ω ψ) (Ω ψ) := by
    rw [dysonDoubleBra_apply, inner_dysonMetric, dysonDoubleBra_apply, id_apply]
  have hket : adjoint (Ω.symm : L →L[ℂ] H) (dysonDoubleKet (dysonMetric Ω) ψ) =
      dysonDoubleKet (_root_.ContinuousLinearMap.id ℂ L) (Ω ψ) := by
    rw [dysonDoubleKet_apply, dysonMetric_apply, dysonDoubleKet_apply, id_apply]
    exact (adjointEquiv Ω).left_inv (Ω ψ)
  rw [dysonProjector_def, dysonProjector_def, smul_comp, comp_smul, rankOne_comp_eq, comp_rankOne,
    ContinuousLinearEquiv.coe_apply, hbra, hket]

end DyadicProjectorProperties

section DyadicProjectorTrace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

/-- **Unit trace of `dysonProjector`**: $\mathrm{tr}(\pi_\psi) = 1$ for a positive-definite
metric $\Theta$ and nonzero $\psi$. -/
theorem trace_dysonProjector {Θ : H →L[ℂ] H} (hΘ : IsPosDefMetric Θ)
    {ψ : H} (hψ : ψ ≠ 0) :
    ((dysonProjector Θ ψ : H →L[ℂ] H) : H →ₗ[ℂ] H).trace ℂ H = 1 := by
  have hN : dysonDoubleBra Θ ψ ψ ≠ 0 := hΘ.inner_ne_zero hψ
  have hinner : ⟪dysonDoubleKet Θ ψ, ψ⟫_ℂ = dysonDoubleBra Θ ψ ψ :=
    (dysonDoubleBra_eq_inner_doubleKet hΘ.isSelfAdjoint ψ ψ).symm
  rw [dysonProjector_def, toLinearMap_smul, map_smul,
    InnerProductSpace.trace_rankOne, hinner, smul_eq_mul, inv_mul_cancel₀ hN]

/-- **Expectation trace identity (right composition)**:
$\mathrm{tr}(\pi_\psi \circ A) = \frac{\langle\!\langle \psi | A | \psi \rangle}
{\langle\!\langle \psi | \psi \rangle}$. -/
theorem trace_dysonProjector_comp {Θ : H →L[ℂ] H} (hΘ : IsSelfAdjoint Θ) (ψ : H)
    (A : H →L[ℂ] H) :
    ((dysonProjector Θ ψ ∘L A : H →L[ℂ] H) : H →ₗ[ℂ] H).trace ℂ H =
      dysonDoubleBra Θ ψ (A ψ) / dysonDoubleBra Θ ψ ψ := by
  rw [dysonProjector_def, smul_comp, toLinearMap_smul, map_smul,
    trace_rankOne_comp, ← dysonDoubleBra_eq_inner_doubleKet hΘ, smul_eq_mul, div_eq_inv_mul]

/-- **Expectation trace identity (left composition)**:
$\mathrm{tr}(A \circ \pi_\psi) = \frac{\langle\!\langle \psi | A | \psi \rangle}
{\langle\!\langle \psi | \psi \rangle}$. -/
theorem trace_comp_dysonProjector {Θ : H →L[ℂ] H} (hΘ : IsSelfAdjoint Θ) (ψ : H)
    (A : H →L[ℂ] H) :
    ((A ∘L dysonProjector Θ ψ : H →L[ℂ] H) : H →ₗ[ℂ] H).trace ℂ H =
      dysonDoubleBra Θ ψ (A ψ) / dysonDoubleBra Θ ψ ψ := by
  rw [trace_comp_comm, trace_dysonProjector_comp hΘ ψ A]

end DyadicProjectorTrace

/-! ### Part 3: Liouville–von Neumann Commutator Evolution -/

section RankOneCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma isBoundedBilinearMap_rankOneReal (E F : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    IsBoundedBilinearMap ℝ
      (fun p : E × F ↦ InnerProductSpace.rankOne ℂ p.1 p.2) where
  add_left x₁ x₂ y := by ext z; simp [InnerProductSpace.rankOne_apply]
  smul_left c x y := by
    ext z
    have h1 : c • x = (c : ℂ) • x := (algebraMap_smul ℂ c x).symm
    have h2 : c • InnerProductSpace.rankOne ℂ x y z =
        (c : ℂ) • InnerProductSpace.rankOne ℂ x y z :=
      (algebraMap_smul ℂ c (InnerProductSpace.rankOne ℂ x y z)).symm
    rw [smul_apply, h1, h2, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      smul_comm]
  add_right x y₁ y₂ := by ext z; simp [InnerProductSpace.rankOne_apply]
  smul_right c x y := by
    ext z
    have h1 : c • y = (c : ℂ) • y := (algebraMap_smul ℂ c y).symm
    have h2 : c • InnerProductSpace.rankOne ℂ x y z =
        (c : ℂ) • InnerProductSpace.rankOne ℂ x y z :=
      (algebraMap_smul ℂ c (InnerProductSpace.rankOne ℂ x y z)).symm
    rw [smul_apply, h1, h2, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      inner_smul_left, Complex.conj_ofReal, smul_smul]
  bound := ⟨1, zero_lt_one, fun x y ↦ by rw [one_mul, InnerProductSpace.norm_rankOne]⟩

private lemma isBoundedBilinearMap_applyReal (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] :
    IsBoundedBilinearMap ℝ (fun p : (E →L[ℂ] F) × E ↦ p.1 p.2) where
  add_left f₁ f₂ x := add_apply f₁ f₂ x
  smul_left _ _ _ := rfl
  add_right f x₁ x₂ := map_add f x₁ x₂
  smul_right c f x := by
    have h1 : c • x = (c : ℂ) • x := (algebraMap_smul ℂ c x).symm
    have h2 : c • f x = (c : ℂ) • f x := (algebraMap_smul ℂ c (f x)).symm
    rw [h1, h2, map_smul]
  bound := ⟨1, zero_lt_one, fun f x ↦ by simpa using le_opNorm f x⟩

private lemma isBoundedBilinearMap_compReal (E F G : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G] :
    IsBoundedBilinearMap ℝ (fun p : (F →L[ℂ] G) × (E →L[ℂ] F) ↦ p.1 ∘L p.2) where
  add_left f₁ f₂ g := add_comp f₁ f₂ g
  smul_left c f g := smul_comp c f g
  add_right f g₁ g₂ := comp_add f g₁ g₂
  smul_right c f g := comp_smul f c g
  bound := ⟨1, zero_lt_one, fun f g ↦ by simpa using opNorm_comp_le f g⟩

private lemma hasDerivAt_compReal {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {c : ℝ → F →L[ℂ] G} {c' : F →L[ℂ] G} {d : ℝ → E →L[ℂ] F} {d' : E →L[ℂ] F} {t : ℝ}
    (hc : HasDerivAt c c' t) (hd : HasDerivAt d d' t) :
    HasDerivAt (fun s ↦ c s ∘L d s) (c' ∘L d t + c t ∘L d') t := by
  have h := ((isBoundedBilinearMap_compReal E F G).hasFDerivAt (c t, d t)).comp_hasDerivAt
    t (hc.prodMk hd)
  exact h.congr_deriv (by rw [IsBoundedBilinearMap.deriv_apply, add_comm])

private lemma differentiableAt_compReal {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {c : ℝ → F →L[ℂ] G} {d : ℝ → E →L[ℂ] F} {t : ℝ}
    (hc : DifferentiableAt ℝ c t) (hd : DifferentiableAt ℝ d t) :
    DifferentiableAt ℝ (fun s ↦ c s ∘L d s) t :=
  (hasDerivAt_compReal hc.hasDerivAt hd.hasDerivAt).differentiableAt

private lemma deriv_compReal {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {c : ℝ → F →L[ℂ] G} {d : ℝ → E →L[ℂ] F} {t : ℝ}
    (hc : DifferentiableAt ℝ c t) (hd : DifferentiableAt ℝ d t) :
    deriv (fun s ↦ c s ∘L d s) t = deriv c t ∘L d t + c t ∘L deriv d t :=
  (hasDerivAt_compReal hc.hasDerivAt hd.hasDerivAt).deriv

/-- Real differentiability of a curve of outer-product dyads `t ↦ |u(t)⟩⟨v(t)|`. -/
theorem differentiableOn_rankOne {u v : ℝ → H} {I : Set ℝ}
    (hu : DifferentiableOn ℝ u I) (hv : DifferentiableOn ℝ v I) :
    DifferentiableOn ℝ (fun s ↦ InnerProductSpace.rankOne ℂ (u s) (v s)) I :=
  (isBoundedBilinearMap_rankOneReal H H).differentiable.comp_differentiableOn (hu.prodMk hv)

/-- Pointwise derivative (`HasDerivAt`) of `t ↦ |u(t)⟩⟨v(t)|`. -/
theorem hasDerivAt_rankOne {u v : ℝ → H} {u' v' : H} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ InnerProductSpace.rankOne ℂ (u s) (v s))
      (InnerProductSpace.rankOne ℂ u' (v t) + InnerProductSpace.rankOne ℂ (u t) v') t := by
  have h := ((isBoundedBilinearMap_rankOneReal H H).hasFDerivAt (u t, v t)).comp_hasDerivAt
    t (hu.prodMk hv)
  exact h.congr_deriv (by rw [IsBoundedBilinearMap.deriv_apply, add_comm])

/-- Product rule for the derivative of outer-product dyads on an open set `I ⊆ ℝ`:
$\frac{d}{dt}\bigl(|u(t)\rangle\langle v(t)|\bigr) =
|\dot{u}(t)\rangle\langle v(t)| + |u(t)\rangle\langle \dot{v}(t)|$. -/
theorem deriv_rankOne {u v : ℝ → H} {I : Set ℝ} (hI : IsOpen I)
    (hu : DifferentiableOn ℝ u I) (hv : DifferentiableOn ℝ v I) {t : ℝ} (ht : t ∈ I) :
    deriv (fun s ↦ InnerProductSpace.rankOne ℂ (u s) (v s)) t =
      InnerProductSpace.rankOne ℂ (deriv u t) (v t) +
        InnerProductSpace.rankOne ℂ (u t) (deriv v t) := by
  have hut : HasDerivAt u (deriv u t) t :=
    ((hu t ht).differentiableAt (hI.mem_nhds ht)).hasDerivAt
  have hvt : HasDerivAt v (deriv v t) t :=
    ((hv t ht).differentiableAt (hI.mem_nhds ht)).hasDerivAt
  exact (hasDerivAt_rankOne hut hvt).deriv

private lemma smul_rankOne_left (c : ℂ) (u w : H) :
    c • InnerProductSpace.rankOne ℂ u w = InnerProductSpace.rankOne ℂ (c • u) w := by
  ext χ
  simp [InnerProductSpace.rankOne_apply, smul_smul]

private lemma smul_rankOne_right (c : ℂ) (u w : H) :
    c • InnerProductSpace.rankOne ℂ u w =
      InnerProductSpace.rankOne ℂ u (starRingEnd ℂ c • w) := by
  ext χ
  simp [InnerProductSpace.rankOne_apply, smul_smul]

private lemma I_smul_rankOne_right (u w : H) :
    Complex.I • InnerProductSpace.rankOne ℂ u w =
      -InnerProductSpace.rankOne ℂ u (Complex.I • w) := by
  rw [smul_rankOne_right, Complex.conj_I, neg_smul]
  ext χ
  simp [InnerProductSpace.rankOne_apply]

end RankOneCalculus

section DyadicEvolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma dysonDoubleBra_const_along_flow {I : Set ℝ} (hI : IsOpen I)
    (hIconn : IsPreconnected I) {Θ G : ℝ → (H →L[ℂ] H)} (hΘ_diff : DifferentiableOn ℝ Θ I)
    (hΘ_pos : ∀ t ∈ I, IsPosDefMetric (Θ t))
    (hinter : ∀ t ∈ I, adjoint (G t) ∘L Θ t - Θ t ∘L G t = Complex.I • deriv Θ t)
    {ψ : ℝ → H} (hψ_diff : DifferentiableOn ℝ ψ I)
    (hψ_eq : ∀ t ∈ I, Complex.I • deriv ψ t = G t (ψ t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hψ₀ : ψ t₀ ≠ 0) {t : ℝ} (ht : t ∈ I) :
    ψ t ≠ 0 ∧
      dysonDoubleBra (Θ t) (ψ t) (ψ t) = dysonDoubleBra (Θ t₀) (ψ t₀) (ψ t₀) ∧
      dysonDoubleBra (Θ t) (ψ t) (ψ t) ≠ 0 := by
  have hconst : dysonDoubleBra (Θ t) (ψ t) (ψ t) = dysonDoubleBra (Θ t₀) (ψ t₀) (ψ t₀) :=
    dysonDoubleBra_nonstationary_const hI hIconn hΘ_diff hinter hψ_diff hψ_diff
      hψ_eq hψ_eq ht ht₀
  have hne0 : dysonDoubleBra (Θ t₀) (ψ t₀) (ψ t₀) ≠ 0 :=
    (hΘ_pos t₀ ht₀).inner_ne_zero hψ₀
  have hne : dysonDoubleBra (Θ t) (ψ t) (ψ t) ≠ 0 := hconst ▸ hne0
  have hψt : ψ t ≠ 0 := by
    intro h0
    apply hne
    rw [h0, dysonDoubleBra_apply, inner_zero_left]
  exact ⟨hψt, hconst, hne⟩

/-- **Differentiability of the time-dependent rank-one dyadic projector**: along any nonzero
solution $\psi$ of $\mathrm{i}\dot{\psi}(t) = G(t)\psi(t)$ on a connected open set $I$ with
metric intertwining $G^\dagger(t)\Theta(t) - \Theta(t)G(t) = \mathrm{i}\dot{\Theta}(t)$, the
dyadic projector $\pi_\psi(t)$ is differentiable on $I$. -/
theorem differentiableOn_dysonProjector {I : Set ℝ} (hI : IsOpen I)
    (hIconn : IsPreconnected I) {Θ G : ℝ → (H →L[ℂ] H)} (hΘ_diff : DifferentiableOn ℝ Θ I)
    (hΘ_pos : ∀ t ∈ I, IsPosDefMetric (Θ t))
    (hinter : ∀ t ∈ I, adjoint (G t) ∘L Θ t - Θ t ∘L G t = Complex.I • deriv Θ t)
    {ψ : ℝ → H} (hψ_diff : DifferentiableOn ℝ ψ I)
    (hψ_eq : ∀ t ∈ I, Complex.I • deriv ψ t = G t (ψ t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hψ₀ : ψ t₀ ≠ 0) :
    DifferentiableOn ℝ (fun s ↦ dysonProjector (Θ s) (ψ s)) I := by
  let c₀ : ℂ := dysonDoubleBra (Θ t₀) (ψ t₀) (ψ t₀)
  let φ : ℝ → H := fun s ↦ Θ s (ψ s)
  have hφ_diff : DifferentiableOn ℝ φ I :=
    (isBoundedBilinearMap_applyReal H H).differentiable.comp_differentiableOn
      (hΘ_diff.prodMk hψ_diff)
  have hdyad_diff : DifferentiableOn ℝ
      (fun s ↦ c₀⁻¹ • InnerProductSpace.rankOne ℂ (ψ s) (φ s)) I :=
    (differentiableOn_rankOne hψ_diff hφ_diff).const_smul c₀⁻¹
  intro t ht
  have hev : (fun s ↦ dysonProjector (Θ s) (ψ s)) =ᶠ[nhds t]
      (fun s ↦ c₀⁻¹ • InnerProductSpace.rankOne ℂ (ψ s) (φ s)) := by
    filter_upwards [hI.mem_nhds ht] with s hs
    have hconst := (dysonDoubleBra_const_along_flow hI hIconn hΘ_diff hΘ_pos hinter hψ_diff
      hψ_eq ht₀ hψ₀ hs).2.1
    rw [dysonProjector_def, hconst, dysonDoubleKet_apply]
  exact ((hev.differentiableAt_iff.mpr
    ((hdyad_diff t ht).differentiableAt (hI.mem_nhds ht)))).differentiableWithinAt

/-- **Liouville–von Neumann commutator equation for rank-one dyadic projectors**: along a nonzero
solution $\psi$ of $\mathrm{i}\dot{\psi}(t) = G(t)\psi(t)$ on a connected open set
$I \subseteq \mathbb{R}$ with $G^\dagger(t)\Theta(t) - \Theta(t)G(t) = \mathrm{i}\dot{\Theta}(t)$,
the norm $\langle\!\langle \psi(t) | \psi(t) \rangle$ is constant and nonzero, $\psi(t) \neq 0$,
and $\mathrm{i}\dot{\pi}_\psi(t) = G(t)\pi_\psi(t) - \pi_\psi(t)G(t)$ for all $t \in I$. -/
theorem dysonProjector_commutator_deriv {I : Set ℝ} (hI : IsOpen I)
    (hIconn : IsPreconnected I) {Θ G : ℝ → (H →L[ℂ] H)} (hΘ_diff : DifferentiableOn ℝ Θ I)
    (hΘ_pos : ∀ t ∈ I, IsPosDefMetric (Θ t))
    (hinter : ∀ t ∈ I, adjoint (G t) ∘L Θ t - Θ t ∘L G t = Complex.I • deriv Θ t)
    {ψ : ℝ → H} (hψ_diff : DifferentiableOn ℝ ψ I)
    (hψ_eq : ∀ t ∈ I, Complex.I • deriv ψ t = G t (ψ t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hψ₀ : ψ t₀ ≠ 0) {t : ℝ} (ht : t ∈ I) :
    ψ t ≠ 0 ∧
      dysonDoubleBra (Θ t) (ψ t) (ψ t) = dysonDoubleBra (Θ t₀) (ψ t₀) (ψ t₀) ∧
      dysonDoubleBra (Θ t) (ψ t) (ψ t) ≠ 0 ∧
      Complex.I • deriv (fun s ↦ dysonProjector (Θ s) (ψ s)) t =
        G t ∘L dysonProjector (Θ t) (ψ t) - dysonProjector (Θ t) (ψ t) ∘L G t := by
  obtain ⟨hψt, hconst, hne⟩ :=
    dysonDoubleBra_const_along_flow hI hIconn hΘ_diff hΘ_pos hinter hψ_diff hψ_eq ht₀ hψ₀ ht
  refine ⟨hψt, hconst, hne, ?_⟩
  let c₀ : ℂ := dysonDoubleBra (Θ t₀) (ψ t₀) (ψ t₀)
  let φ : ℝ → H := fun s ↦ Θ s (ψ s)
  have hΘt : HasDerivAt Θ (deriv Θ t) t :=
    ((hΘ_diff t ht).differentiableAt (hI.mem_nhds ht)).hasDerivAt
  have hψt_deriv : HasDerivAt ψ (deriv ψ t) t :=
    ((hψ_diff t ht).differentiableAt (hI.mem_nhds ht)).hasDerivAt
  have hφt : HasDerivAt φ (Θ t (deriv ψ t) + deriv Θ t (ψ t)) t := by
    have h := ((isBoundedBilinearMap_applyReal H H).hasFDerivAt (Θ t, ψ t)).comp_hasDerivAt
      t (hΘt.prodMk hψt_deriv)
    exact h.congr_deriv (IsBoundedBilinearMap.deriv_apply _ _ _)
  have hdφ : Complex.I • deriv φ t = adjoint (G t) (φ t) := by
    rw [hφt.deriv, smul_add, ← map_smul, hψ_eq t ht]
    have happ := DFunLike.congr_fun (hinter t ht) (ψ t)
    simp only [sub_apply, comp_apply, smul_apply] at happ
    change Θ t (G t (ψ t)) + Complex.I • deriv Θ t (ψ t) = adjoint (G t) (Θ t (ψ t))
    rw [← happ]
    abel
  have hev : (fun s ↦ dysonProjector (Θ s) (ψ s)) =ᶠ[nhds t]
      (fun s ↦ c₀⁻¹ • InnerProductSpace.rankOne ℂ (ψ s) (φ s)) := by
    filter_upwards [hI.mem_nhds ht] with s hs
    have hcs := (dysonDoubleBra_const_along_flow hI hIconn hΘ_diff hΘ_pos hinter hψ_diff
      hψ_eq ht₀ hψ₀ hs).2.1
    rw [dysonProjector_def, hcs, dysonDoubleKet_apply]
  have hdyad_at : HasDerivAt (fun s ↦ InnerProductSpace.rankOne ℂ (ψ s) (φ s))
      (InnerProductSpace.rankOne ℂ (deriv ψ t) (φ t) +
        InnerProductSpace.rankOne ℂ (ψ t) (deriv φ t)) t :=
    hasDerivAt_rankOne hψt_deriv (hφt.deriv ▸ hφt)
  have hsmul_at : HasDerivAt (fun s ↦ c₀⁻¹ • InnerProductSpace.rankOne ℂ (ψ s) (φ s))
      (c₀⁻¹ • (InnerProductSpace.rankOne ℂ (deriv ψ t) (φ t) +
        InnerProductSpace.rankOne ℂ (ψ t) (deriv φ t))) t :=
    hdyad_at.const_smul c₀⁻¹
  rw [hev.deriv_eq, hsmul_at.deriv, smul_comm Complex.I c₀⁻¹, smul_add, smul_rankOne_left,
    hψ_eq t ht, I_smul_rankOne_right, hdφ, ← comp_rankOne, ← rankOne_comp_eq,
    ← sub_eq_add_neg, smul_sub, ← comp_smul, ← smul_comp]
  have hproj : c₀⁻¹ • InnerProductSpace.rankOne ℂ (ψ t) (φ t) = dysonProjector (Θ t) (ψ t) := by
    rw [dysonProjector_def, hconst, dysonDoubleKet_apply]
  rw [hproj]

/-- **Uniqueness for the Dyson generator commutator initial-value problem**: on a
finite-dimensional complex Hilbert space, any differentiable family $\Delta : I \to \mathcal{B}(H)$
on a connected open set $I \subseteq \mathbb{R}$ solving
$\mathrm{i}\dot{\Delta}(t) = [G(t), \Delta(t)]$ with $\Delta(t_0) = 0$ vanishes identically on
$I$. -/
theorem dysonGenerator_commutator_unique {L : Type*}
    [FiniteDimensional ℂ H]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    {I : Set ℝ} (hI : IsOpen I) (hIconn : IsPreconnected I)
    {Ω : ℝ → (H ≃L[ℂ] L)} (hΩ : DifferentiableOn ℝ (fun s ↦ (Ω s : H →L[ℂ] L)) I)
    {h : ℝ → (L →L[ℂ] L)} (hh : ∀ t ∈ I, IsSelfAdjoint (h t))
    {Δ : ℝ → (H →L[ℂ] H)} (hΔ_diff : DifferentiableOn ℝ Δ I)
    (hΔ_eq : ∀ t ∈ I, Complex.I • deriv Δ t =
      dysonGenerator Ω h t ∘L Δ t - Δ t ∘L dysonGenerator Ω h t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hΔ₀ : Δ t₀ = 0) {t : ℝ} (ht : t ∈ I) :
    Δ t = 0 := by
  have hfinL : FiniteDimensional ℂ L := (Ω t₀).toLinearEquiv.finiteDimensional
  have hfinEnd : FiniteDimensional ℝ (L →L[ℂ] L) := FiniteDimensional.trans ℝ ℂ (L →L[ℂ] L)
  let trLinear : (L →L[ℂ] L) →ₗ[ℝ] ℂ :=
    { toFun := fun T ↦ (T : L →ₗ[ℂ] L).trace ℂ L
      map_add' := fun T₁ T₂ ↦ by rw [toLinearMap_add, map_add]
      map_smul' := fun c T ↦ by
        change ((c • T : L →L[ℂ] L) : L →ₗ[ℂ] L).trace ℂ L = c • (T : L →ₗ[ℂ] L).trace ℂ L
        rw [← algebraMap_smul ℂ c T, toLinearMap_smul, map_smul, algebraMap_smul] }
  let trCLM : (L →L[ℂ] L) →L[ℝ] ℂ :=
    { trLinear with cont := trLinear.continuous_of_finiteDimensional }
  let Δtilde : ℝ → (L →L[ℂ] L) := fun s ↦
    (Ω s : H →L[ℂ] L) ∘L Δ s ∘L ((Ω s).symm : L →L[ℂ] H)
  let adjΔtilde : ℝ → (L →L[ℂ] L) := fun s ↦ adjoint (Δtilde s)
  let M : ℝ → (L →L[ℂ] L) := fun s ↦ adjΔtilde s ∘L Δtilde s
  let f : ℝ → ℂ := fun s ↦ trCLM (M s)
  have hinv_diff : DifferentiableOn ℝ (fun s ↦ ((Ω s).symm : L →L[ℂ] H)) I :=
    differentiableOn_dysonInv hI hΩ
  let adjCLM : (L →L[ℂ] L) →L[ℝ] (L →L[ℂ] L) :=
    { toFun := adjoint
      map_add' := map_add _
      map_smul' := fun c T ↦ by
        rw [← algebraMap_smul ℂ c T, map_smulₛₗ]
        change starRingEnd ℂ (c : ℂ) • adjoint T = (c : ℂ) • adjoint T
        rw [Complex.conj_ofReal]
      cont := adjoint.continuous }
  have hΔtilde_diff : DifferentiableOn ℝ Δtilde I :=
    (isBoundedBilinearMap_compReal L H L).differentiable.comp_differentiableOn
      (hΩ.prodMk ((isBoundedBilinearMap_compReal L H H).differentiable.comp_differentiableOn
        (hΔ_diff.prodMk hinv_diff)))
  have hadjΔ_diff : DifferentiableOn ℝ adjΔtilde I :=
    adjCLM.differentiable.comp_differentiableOn hΔtilde_diff
  have hM_diff : DifferentiableOn ℝ M I :=
    (isBoundedBilinearMap_compReal L L L).differentiable.comp_differentiableOn
      (hadjΔ_diff.prodMk hΔtilde_diff)
  have hf_diff : DifferentiableOn ℝ f I :=
    trCLM.differentiable.comp_differentiableOn hM_diff
  have hf_deriv : ∀ s ∈ I, deriv f s = 0 := by
    intro s hs
    have hΩ_at : DifferentiableAt ℝ (fun u ↦ (Ω u : H →L[ℂ] L)) s :=
      (hΩ s hs).differentiableAt (hI.mem_nhds hs)
    have hΔ_at : DifferentiableAt ℝ Δ s := (hΔ_diff s hs).differentiableAt (hI.mem_nhds hs)
    have hinv_at : DifferentiableAt ℝ (fun u ↦ ((Ω u).symm : L →L[ℂ] H)) s :=
      (hinv_diff s hs).differentiableAt (hI.mem_nhds hs)
    have hΔinv_at : DifferentiableAt ℝ (fun u ↦ Δ u ∘L ((Ω u).symm : L →L[ℂ] H)) s :=
      differentiableAt_compReal hΔ_at hinv_at
    have hΔt_at : DifferentiableAt ℝ Δtilde s := differentiableAt_compReal hΩ_at hΔinv_at
    have hadj_at : DifferentiableAt ℝ adjΔtilde s := adjCLM.differentiableAt.comp s hΔt_at
    have hM_at : DifferentiableAt ℝ M s := differentiableAt_compReal hadj_at hΔt_at
    have h2 : Complex.I • deriv (fun u ↦ ((Ω u).symm : L →L[ℂ] H)) s =
        -(dysonCoriolis Ω s ∘L ((Ω s).symm : L →L[ℂ] H)) := by
      rw [deriv_dysonInv_eq_coriolis hI hΩ hs, smul_smul, Complex.I_mul_I, neg_one_smul]
    have hdΔt : Complex.I • deriv Δtilde s = h s ∘L Δtilde s - Δtilde s ∘L h s := by
      have hd1 : deriv Δtilde s =
          deriv (fun u ↦ (Ω u : H →L[ℂ] L)) s ∘L (Δ s ∘L ((Ω s).symm : L →L[ℂ] H)) +
            (Ω s : H →L[ℂ] L) ∘L (deriv Δ s ∘L ((Ω s).symm : L →L[ℂ] H) +
              Δ s ∘L deriv (fun u ↦ ((Ω u).symm : L →L[ℂ] H)) s) := by
        change deriv (fun u ↦ (Ω u : H →L[ℂ] L) ∘L (Δ u ∘L ((Ω u).symm : L →L[ℂ] H))) s = _
        rw [deriv_compReal hΩ_at hΔinv_at, deriv_compReal hΔ_at hinv_at]
      have ht1 : Complex.I • (deriv (fun u ↦ (Ω u : H →L[ℂ] L)) s ∘L
          (Δ s ∘L ((Ω s).symm : L →L[ℂ] H))) =
          (Ω s : H →L[ℂ] L) ∘L dysonCoriolis Ω s ∘L Δ s ∘L ((Ω s).symm : L →L[ℂ] H) := by
        ext v
        simp
      have ht2 : Complex.I • ((Ω s : H →L[ℂ] L) ∘L (deriv Δ s ∘L ((Ω s).symm : L →L[ℂ] H))) =
          (Ω s : H →L[ℂ] L) ∘L (dysonGenerator Ω h s ∘L Δ s - Δ s ∘L dysonGenerator Ω h s) ∘L
            ((Ω s).symm : L →L[ℂ] H) := by
        ext v
        have hv := DFunLike.congr_fun (hΔ_eq s hs) ((Ω s).symm v)
        simp only [smul_apply, comp_apply, sub_apply, ContinuousLinearEquiv.coe_coe]
        rw [← map_smul, ← smul_apply, hv]
        simp [comp_apply, sub_apply]
      have ht3 : Complex.I • ((Ω s : H →L[ℂ] L) ∘L
          (Δ s ∘L deriv (fun u ↦ ((Ω u).symm : L →L[ℂ] H)) s)) =
          -((Ω s : H →L[ℂ] L) ∘L Δ s ∘L dysonCoriolis Ω s ∘L ((Ω s).symm : L →L[ℂ] H)) := by
        ext v
        have hv := DFunLike.congr_fun h2 v
        simp only [smul_apply, neg_apply, comp_apply, ContinuousLinearEquiv.coe_coe] at hv ⊢
        rw [← map_smul, ← map_smul, hv]
        simp
      have hpull : h s = (Ω s : H →L[ℂ] L) ∘L
          (dysonGenerator Ω h s + dysonCoriolis Ω s) ∘L ((Ω s).symm : L →L[ℂ] H) := by
        rw [← dysonPullDown_eq_dysonGenerator_add_dysonCoriolis]
        ext y
        simp [dysonPullDown_apply]
      rw [hd1, comp_add, smul_add, smul_add, ht1, ht2, ht3, hpull]
      ext v
      simp only [Δtilde, add_comp, comp_add, sub_comp, comp_sub, add_apply, sub_apply, neg_apply,
        comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
      abel
    have hdadj : Complex.I • deriv adjΔtilde s =
        h s ∘L adjΔtilde s - adjΔtilde s ∘L h s := by
      have hderiv_adj : deriv adjΔtilde s = adjoint (deriv Δtilde s) :=
        (adjCLM.hasFDerivAt.comp_hasDerivAt s hΔt_at.hasDerivAt).deriv
      rw [hderiv_adj]
      have hcomm : Complex.I • adjoint (deriv Δtilde s) =
          -adjoint (Complex.I • deriv Δtilde s) := by
        rw [map_smulₛₗ, Complex.conj_I, neg_smul, neg_neg]
      rw [hcomm, hdΔt, map_sub, adjoint_comp (h s) (Δtilde s),
        adjoint_comp (Δtilde s) (h s), (hh s hs).adjoint_eq, neg_sub]
    have hdM : Complex.I • deriv M s = h s ∘L M s - M s ∘L h s := by
      change Complex.I • deriv (fun u ↦ adjΔtilde u ∘L Δtilde u) s = h s ∘L M s - M s ∘L h s
      rw [deriv_compReal hadj_at hΔt_at, smul_add, ← smul_comp, ← comp_smul, hdadj, hdΔt]
      dsimp [M]
      simp only [sub_comp, comp_sub, comp_assoc]
      abel
    have hmul : Complex.I * deriv f s = 0 := by
      have hf_at : HasDerivAt (fun u ↦ trCLM (M u)) (trCLM (deriv M s)) s :=
        trCLM.hasFDerivAt.comp_hasDerivAt s hM_at.hasDerivAt
      change Complex.I * deriv (fun u ↦ trCLM (M u)) s = 0
      rw [hf_at.deriv]
      dsimp [trCLM, trLinear]
      rw [← smul_eq_mul, ← LinearMap.map_smul, ← toLinearMap_smul, hdM, toLinearMap_sub, map_sub,
        trace_comp_comm (h s) (M s), sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left Complex.I_ne_zero
  have hfeq : f t = f t₀ := hI.is_const_of_deriv_eq_zero hIconn hf_diff hf_deriv ht ht₀
  have hf0 : f t₀ = 0 := by
    simp [f, trCLM, trLinear, M, adjΔtilde, Δtilde, hΔ₀]
  have htr0 : ((adjoint (Δtilde t) ∘L Δtilde t : L →L[ℂ] L) : L →ₗ[ℂ] L).trace ℂ L = 0 := by
    simpa [f, trCLM, trLinear, M, adjΔtilde] using hfeq.trans hf0
  have hΔt0 : Δtilde t = 0 := (trace_adjoint_comp_self_eq_zero (Δtilde t)).mp htr0
  ext v
  have hv := DFunLike.congr_fun hΔt0 ((Ω t) v)
  simp only [Δtilde, comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, zero_apply] at hv
  exact (Ω t).injective (by simpa using hv)

/-- **Uniqueness of rank-one dyadic projector evolution**: on a finite-dimensional complex Hilbert
space, any differentiable operator family $\rho : I \to \mathcal{B}(H)$ solving the
Liouville–von Neumann equation $\mathrm{i}\dot{\rho}(t) = [G(t), \rho(t)]$ with
$\rho(t_0) = \pi_\psi(t_0)$ coincides with $\pi_\psi(t)$ for all $t \in I$. -/
theorem dysonProjector_evolution_unique {L : Type*}
    [FiniteDimensional ℂ H]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    {I : Set ℝ} (hI : IsOpen I) (hIconn : IsPreconnected I)
    {Ω : ℝ → (H ≃L[ℂ] L)} (hΩ : DifferentiableOn ℝ (fun s ↦ (Ω s : H →L[ℂ] L)) I)
    {h : ℝ → (L →L[ℂ] L)} (hh : ∀ t ∈ I, IsSelfAdjoint (h t))
    {ψ : ℝ → H} (hψ_diff : DifferentiableOn ℝ ψ I)
    (hψ_eq : ∀ t ∈ I, Complex.I • deriv ψ t = dysonGenerator Ω h t (ψ t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hψ₀ : ψ t₀ ≠ 0)
    {ρ : ℝ → (H →L[ℂ] H)} (hρ_diff : DifferentiableOn ℝ ρ I)
    (hρ_eq : ∀ t ∈ I, Complex.I • deriv ρ t =
      dysonGenerator Ω h t ∘L ρ t - ρ t ∘L dysonGenerator Ω h t)
    (hρ₀ : ρ t₀ = dysonProjector (dysonMetric (Ω t₀)) (ψ t₀))
    {t : ℝ} (ht : t ∈ I) :
    ρ t = dysonProjector (dysonMetric (Ω t)) (ψ t) := by
  let π : ℝ → (H →L[ℂ] H) := fun s ↦ dysonProjector (dysonMetric (Ω s)) (ψ s)
  have hΘ_diff := differentiableOn_dysonMetric hΩ
  have hΘ_pos : ∀ s ∈ I, IsPosDefMetric (dysonMetric (Ω s)) :=
    fun s _ ↦ dysonMetric_isPosDefMetric (Ω s)
  have hinter : ∀ s ∈ I,
      adjoint (dysonGenerator Ω h s) ∘L dysonMetric (Ω s) -
        dysonMetric (Ω s) ∘L dysonGenerator Ω h s =
      Complex.I • deriv (fun u ↦ dysonMetric (Ω u)) s :=
    fun s hs ↦ dysonGenerator_metric_intertwining hI hΩ hs (hh s hs)
  have hπ_diff : DifferentiableOn ℝ π I :=
    differentiableOn_dysonProjector hI hIconn hΘ_diff hΘ_pos hinter hψ_diff hψ_eq ht₀ hψ₀
  have hπ_eq : ∀ s ∈ I, Complex.I • deriv π s =
      dysonGenerator Ω h s ∘L π s - π s ∘L dysonGenerator Ω h s :=
    fun s hs ↦ (dysonProjector_commutator_deriv hI hIconn hΘ_diff hΘ_pos hinter hψ_diff hψ_eq
      ht₀ hψ₀ hs).2.2.2
  have hΔ_diff : DifferentiableOn ℝ (fun s ↦ ρ s - π s) I := hρ_diff.sub hπ_diff
  have hΔ_eq : ∀ s ∈ I, Complex.I • deriv (fun u ↦ ρ u - π u) s =
      dysonGenerator Ω h s ∘L (ρ s - π s) - (ρ s - π s) ∘L dysonGenerator Ω h s := by
    intro s hs
    have hρ_at := ((hρ_diff s hs).differentiableAt (hI.mem_nhds hs)).hasDerivAt
    have hπ_at := ((hπ_diff s hs).differentiableAt (hI.mem_nhds hs)).hasDerivAt
    rw [(hρ_at.fun_sub hπ_at).deriv, smul_sub, hρ_eq s hs, hπ_eq s hs, comp_sub, sub_comp]
    abel
  have hΔ₀ : ρ t₀ - π t₀ = 0 := sub_eq_zero.mpr hρ₀
  exact sub_eq_zero.mp
    (dysonGenerator_commutator_unique hI hIconn hΩ hh hΔ_diff hΔ_eq ht₀ hΔ₀ ht)

private lemma stationary_intertwining {H₀ Θ : H →L[ℂ] H}
    (hH : IsQuasiHermitianWith H₀ Θ) (I : Set ℝ) :
    ∀ s ∈ I, adjoint H₀ ∘L Θ - Θ ∘L H₀ = Complex.I • deriv (fun _ : ℝ ↦ Θ) s := by
  intro s _
  rw [deriv_const, smul_zero, sub_eq_zero]
  exact hH.adjoint_comp_eq

/-- **Stationary eigenstate invariance**: if $H_0$ is $\Theta$-quasi-Hermitian and $\psi(t)$
solves $\mathrm{i}\dot{\psi}(t) = H_0 \psi(t)$ on a connected open set $I$ starting from a
nonzero eigenstate $\psi(t_0) = \psi_0$ with $H_0 \psi_0 = E \psi_0$ ($E \in \mathbb{R}$), then
$[H_0, \pi_\psi(t)] = 0$ and $\dot{\pi}_\psi(t) = 0$ for all $t \in I$. -/
theorem dysonProjector_stationary_eigenstate {H₀ Θ : H →L[ℂ] H}
    (hH : IsQuasiHermitianWith H₀ Θ) {ψ₀ : H} {E : ℝ}
    (heig : H₀ ψ₀ = (E : ℂ) • ψ₀) (hψ₀ : ψ₀ ≠ 0)
    {I : Set ℝ} (hI : IsOpen I) (hIconn : IsPreconnected I)
    {ψ : ℝ → H} (hψ_diff : DifferentiableOn ℝ ψ I)
    (hψ_eq : ∀ t ∈ I, Complex.I • deriv ψ t = H₀ (ψ t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hψt₀ : ψ t₀ = ψ₀) {t : ℝ} (ht : t ∈ I) :
    (H₀ ∘L dysonProjector Θ (ψ t) - dysonProjector Θ (ψ t) ∘L H₀ = 0) ∧
      deriv (fun s ↦ dysonProjector Θ (ψ s)) t = 0 := by
  have hinter := stationary_intertwining hH I
  have hcomm_deriv : Complex.I • deriv (fun s ↦ dysonProjector Θ (ψ s)) t =
      H₀ ∘L dysonProjector Θ (ψ t) - dysonProjector Θ (ψ t) ∘L H₀ :=
    (dysonProjector_commutator_deriv hI hIconn (differentiableOn_const Θ)
      (fun _ _ ↦ hH.isPosDefMetric) hinter hψ_diff hψ_eq ht₀ (hψt₀ ▸ hψ₀) ht).2.2.2
  let φ : ℝ → H := fun s ↦ H₀ (ψ s) - (E : ℂ) • ψ s
  have hφ_diff : DifferentiableOn ℝ φ I :=
    ((H₀.restrictScalars ℝ).differentiable.comp_differentiableOn hψ_diff).sub
      (hψ_diff.const_smul (E : ℂ))
  have hφ_eq : ∀ s ∈ I, Complex.I • deriv φ s = H₀ (φ s) := by
    intro s hs
    have hψ_at : HasDerivAt ψ (deriv ψ s) s :=
      ((hψ_diff s hs).differentiableAt (hI.mem_nhds hs)).hasDerivAt
    have h1_at : HasDerivAt (fun u ↦ H₀ (ψ u)) (H₀ (deriv ψ s)) s :=
      (H₀.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hψ_at
    have h2_at : HasDerivAt (fun u ↦ (E : ℂ) • ψ u) ((E : ℂ) • deriv ψ s) s :=
      hψ_at.const_smul (E : ℂ)
    change Complex.I • deriv (fun u ↦ H₀ (ψ u) - (E : ℂ) • ψ u) s = H₀ (φ s)
    rw [(h1_at.fun_sub h2_at).deriv, smul_sub, ← map_smul, smul_comm Complex.I (E : ℂ),
      hψ_eq s hs, map_sub, map_smul]
  have hφ_const : dysonDoubleBra Θ (φ t) (φ t) = dysonDoubleBra Θ (φ t₀) (φ t₀) :=
    dysonDoubleBra_stationary_const hH.adjoint_comp_eq hI hIconn hφ_diff hφ_diff
      hφ_eq hφ_eq ht ht₀
  have hφt₀ : φ t₀ = 0 := by simp [φ, hψt₀, heig]
  have hφt : φ t = 0 := by
    by_contra hne
    have hne0 := hH.isPosDefMetric.inner_ne_zero hne
    rw [← dysonDoubleBra_apply, hφ_const, hφt₀, dysonDoubleBra_apply, inner_zero_left] at hne0
    exact hne0 rfl
  have heig_t : H₀ (ψ t) = (E : ℂ) • ψ t := sub_eq_zero.mp hφt
  have hadj_t : adjoint H₀ (dysonDoubleKet Θ (ψ t)) = (E : ℂ) • dysonDoubleKet Θ (ψ t) := by
    rw [dysonDoubleKet_apply, ← comp_apply (adjoint H₀), hH.adjoint_comp_eq, comp_apply, heig_t,
      map_smul]
  have hcomm0 : H₀ ∘L dysonProjector Θ (ψ t) - dysonProjector Θ (ψ t) ∘L H₀ = 0 := by
    rw [dysonProjector_def, comp_smul, smul_comp, comp_rankOne, rankOne_comp_eq, heig_t, hadj_t]
    ext χ
    simp only [sub_apply, smul_apply, InnerProductSpace.rankOne_apply, inner_smul_left,
      Complex.conj_ofReal, smul_smul, zero_apply]
    rw [← sub_smul]
    convert zero_smul ℂ (ψ t)
    ring
  refine ⟨hcomm0, ?_⟩
  rw [hcomm0] at hcomm_deriv
  exact (smul_eq_zero.mp hcomm_deriv).resolve_left Complex.I_ne_zero

/-- **Constancy of a stationary eigenstate projector**: under the hypotheses of
`dysonProjector_stationary_eigenstate`, $\pi_\psi(t) = \pi_{\psi_0}$ for all $t \in I$. -/
theorem dysonProjector_stationary_eigenstate_eq {H₀ Θ : H →L[ℂ] H}
    (hH : IsQuasiHermitianWith H₀ Θ) {ψ₀ : H} {E : ℝ}
    (heig : H₀ ψ₀ = (E : ℂ) • ψ₀) (hψ₀ : ψ₀ ≠ 0)
    {I : Set ℝ} (hI : IsOpen I) (hIconn : IsPreconnected I)
    {ψ : ℝ → H} (hψ_diff : DifferentiableOn ℝ ψ I)
    (hψ_eq : ∀ t ∈ I, Complex.I • deriv ψ t = H₀ (ψ t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hψt₀ : ψ t₀ = ψ₀) {t : ℝ} (ht : t ∈ I) :
    dysonProjector Θ (ψ t) = dysonProjector Θ ψ₀ := by
  have hdiff : DifferentiableOn ℝ (fun s ↦ dysonProjector Θ (ψ s)) I :=
    differentiableOn_dysonProjector hI hIconn (differentiableOn_const Θ)
      (fun _ _ ↦ hH.isPosDefMetric) (stationary_intertwining hH I) hψ_diff hψ_eq ht₀
      (hψt₀ ▸ hψ₀)
  have hderiv : ∀ s ∈ I, deriv (fun u ↦ dysonProjector Θ (ψ u)) s = 0 := fun s hs ↦
    (dysonProjector_stationary_eigenstate hH heig hψ₀ hI hIconn hψ_diff hψ_eq ht₀ hψt₀ hs).2
  rw [hI.is_const_of_deriv_eq_zero hIconn hdiff hderiv ht ht₀, hψt₀]

end DyadicEvolution

/-! ### Part 4: Metric-Biorthonormal Bases and Completeness -/

section BiorthonormalBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A family of vectors $\{|m\rangle\}_{m \in \iota} \subset H$ is **$\Theta$-biorthonormal**
if $\langle\!\langle m_i | m_j \rangle = \langle m_i, \Theta m_j \rangle = \delta_{ij}$ for all
$i, j \in \iota$. -/
@[expose] def IsBiorthonormal (Θ : H →L[ℂ] H) {ι : Type*} (m : ι → H) : Prop :=
  ∀ i j : ι, dysonDoubleBra Θ (m i) (m j) =
    @ite ℂ (i = j) (Classical.propDecidable (i = j)) 1 0

/-- Definitional expansion of `PaperLib.ContinuousLinearMap.IsBiorthonormal`. -/
theorem isBiorthonormal_def (Θ : H →L[ℂ] H) {ι : Type*} (m : ι → H) :
    IsBiorthonormal Θ m =
      ∀ i j : ι, dysonDoubleBra Θ (m i) (m j) =
        @ite ℂ (i = j) (Classical.propDecidable (i = j)) 1 0 := rfl

@[grind =]
theorem isBiorthonormal_iff {Θ : H →L[ℂ] H} {ι : Type*} [DecidableEq ι] {m : ι → H} :
    IsBiorthonormal Θ m ↔
      ∀ i j : ι, dysonDoubleBra Θ (m i) (m j) = if i = j then 1 else 0 := by
  simp only [isBiorthonormal_def]
  refine forall₂_congr fun i j ↦ ?_
  by_cases hij : i = j <;> simp [hij]

theorem IsBiorthonormal.inner_self {Θ : H →L[ℂ] H} {ι : Type*} {m : ι → H}
    (hm : IsBiorthonormal Θ m) (i : ι) :
    dysonDoubleBra Θ (m i) (m i) = 1 := by
  classical
  simpa [isBiorthonormal_def] using hm i i

/-- Off-diagonal vanishing of a $\Theta$-biorthonormal system:
$\langle\!\langle m_i | m_j \rangle = 0$ for $i \neq j$. -/
theorem IsBiorthonormal.inner_ne {Θ : H →L[ℂ] H} {ι : Type*} {m : ι → H}
    (hm : IsBiorthonormal Θ m) {i j : ι} (hij : i ≠ j) :
    dysonDoubleBra Θ (m i) (m j) = 0 := by
  classical
  simpa [isBiorthonormal_def, hij] using hm i j

/-- Every vector in a $\Theta$-biorthonormal system is nonzero. -/
theorem IsBiorthonormal.ne_zero {Θ : H →L[ℂ] H} {ι : Type*} {m : ι → H}
    (hm : IsBiorthonormal Θ m) (i : ι) :
    m i ≠ 0 := by
  intro h0
  have h1 := hm.inner_self i
  rw [h0, dysonDoubleBra_apply, inner_zero_left] at h1
  exact zero_ne_one h1

private lemma dysonDoubleBra_sum_smul {Θ : H →L[ℂ] H} {ι : Type*} {m : ι → H}
    (hm : IsBiorthonormal Θ m) (s : Finset ι) (g : ι → ℂ) {i : ι} (hi : i ∈ s) :
    dysonDoubleBra Θ (m i) (∑ j ∈ s, g j • m j) = g i := by
  rw [dysonDoubleBra_apply, map_sum, inner_sum, Finset.sum_eq_single i]
  · rw [map_smul, inner_smul_right, ← dysonDoubleBra_apply, hm.inner_self i, mul_one]
  · intro j _ hji
    rw [map_smul, inner_smul_right, ← dysonDoubleBra_apply, hm.inner_ne hji.symm, mul_zero]
  · intro hi'
    exact (hi' hi).elim

/-- Every $\Theta$-biorthonormal family is $\mathbb{C}$-linearly independent. -/
theorem IsBiorthonormal.linearIndependent {Θ : H →L[ℂ] H} {ι : Type*} {m : ι → H}
    (hm : IsBiorthonormal Θ m) :
    LinearIndependent ℂ m := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  have h0 : dysonDoubleBra Θ (m i) (∑ j ∈ s, g j • m j) = 0 := by
    rw [hsum, dysonDoubleBra_apply, map_zero, inner_zero_right]
  rwa [dysonDoubleBra_sum_smul hm s g hi] at h0

/-- For a $\Theta$-biorthonormal system, $\pi_{m_i} = |m_i\rangle\langle\!\langle m_i|$. -/
theorem IsBiorthonormal.dysonProjector_eq_rankOne {Θ : H →L[ℂ] H} {ι : Type*} {m : ι → H}
    (hm : IsBiorthonormal Θ m) (i : ι) :
    dysonProjector Θ (m i) = InnerProductSpace.rankOne ℂ (m i) (dysonDoubleKet Θ (m i)) := by
  rw [dysonProjector_def, hm.inner_self i, inv_one, one_smul]

/-- Upgrade a $\Theta$-biorthonormal system of cardinality $\dim_{\mathbb{C}} H$ to a
$\mathbb{C}$-basis of $H$. -/
@[expose] noncomputable def IsBiorthonormal.basis [FiniteDimensional ℂ H] {ι : Type*} [Fintype ι]
    {Θ : H →L[ℂ] H} {m : ι → H} (hm : IsBiorthonormal Θ m)
    (hcard : Fintype.card ι = Module.finrank ℂ H) :
    Module.Basis ι ℂ H :=
  basisOfLinearIndependentOfCardEqFinrank' m hm.linearIndependent hcard

@[simp]
theorem IsBiorthonormal.coe_basis [FiniteDimensional ℂ H] {ι : Type*} [Fintype ι]
    {Θ : H →L[ℂ] H} {m : ι → H} (hm : IsBiorthonormal Θ m)
    (hcard : Fintype.card ι = Module.finrank ℂ H) :
    ⇑(hm.basis hcard) = m :=
  coe_basisOfLinearIndependentOfCardEqFinrank' m hm.linearIndependent hcard

/-- **Biorthonormal coordinate expansion**: every $\psi \in H$ expands uniquely as
$\psi = \sum_{i} \langle\!\langle m_i | \psi \rangle \, m_i$. -/
theorem IsBiorthonormal.repr_eq [FiniteDimensional ℂ H] {ι : Type*} [Fintype ι]
    {Θ : H →L[ℂ] H} {m : ι → H} (hm : IsBiorthonormal Θ m)
    (hcard : Fintype.card ι = Module.finrank ℂ H) (ψ : H) :
    ψ = ∑ i, dysonDoubleBra Θ (m i) ψ • m i := by
  let b := hm.basis hcard
  have hsum : ψ = ∑ i, b.repr ψ i • m i := by simpa [b] using (b.sum_repr ψ).symm
  have hcoord : ∀ j, dysonDoubleBra Θ (m j) ψ = b.repr ψ j := fun j ↦ by
    conv_lhs => rw [hsum]
    exact dysonDoubleBra_sum_smul hm Finset.univ (b.repr ψ) (Finset.mem_univ j)
  simp_rw [hcoord]
  exact hsum

/-- **Double-ket biorthonormal expansion**:
$|\psi\rangle\!\rangle = \sum_{i} \langle\!\langle m_i | \psi \rangle \, |m_i\rangle\!\rangle$. -/
theorem IsBiorthonormal.doubleKet_repr_eq [FiniteDimensional ℂ H] {ι : Type*} [Fintype ι]
    {Θ : H →L[ℂ] H} {m : ι → H} (hm : IsBiorthonormal Θ m)
    (hcard : Fintype.card ι = Module.finrank ℂ H) (ψ : H) :
    dysonDoubleKet Θ ψ = ∑ i, dysonDoubleBra Θ (m i) ψ • dysonDoubleKet Θ (m i) := by
  rw [dysonDoubleKet_apply]
  conv_lhs => rw [hm.repr_eq hcard ψ]
  simp only [map_sum, map_smul, dysonDoubleKet_apply]

end BiorthonormalBasic

section BiorthonormalComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a positive-definite metric $\Theta$, the double-ket family
$\{|m_i\rangle\!\rangle = \Theta m_i\}$ of a $\Theta$-biorthonormal system is $\mathbb{C}$-linearly
independent. -/
theorem IsBiorthonormal.doubleKet_linearIndependent {Θ : H →L[ℂ] H}
    (hΘ : IsPosDefMetric Θ) {ι : Type*} {m : ι → H} (hm : IsBiorthonormal Θ m) :
    LinearIndependent ℂ (fun i ↦ dysonDoubleKet Θ (m i)) := by
  change LinearIndependent ℂ (fun i ↦ (Θ : H →ₗ[ℂ] H) (m i))
  exact hm.linearIndependent.map' (Θ : H →ₗ[ℂ] H) (LinearMap.ker_eq_bot.mpr hΘ.injective)

/-- Upgrade the double-ket partners $\{|m_i\rangle\!\rangle = \Theta m_i\}$ of a complete
$\Theta$-biorthonormal system to a $\mathbb{C}$-basis of $H$. -/
@[expose] noncomputable def IsBiorthonormal.doubleKetBasis [FiniteDimensional ℂ H]
    {ι : Type*} [Fintype ι] {Θ : H →L[ℂ] H} (hΘ : IsPosDefMetric Θ) {m : ι → H}
    (hm : IsBiorthonormal Θ m) (hcard : Fintype.card ι = Module.finrank ℂ H) :
    Module.Basis ι ℂ H :=
  basisOfLinearIndependentOfCardEqFinrank' (fun i ↦ dysonDoubleKet Θ (m i))
    (hm.doubleKet_linearIndependent hΘ) hcard

@[simp]
theorem IsBiorthonormal.coe_doubleKetBasis [FiniteDimensional ℂ H] {ι : Type*} [Fintype ι]
    {Θ : H →L[ℂ] H} (hΘ : IsPosDefMetric Θ) {m : ι → H} (hm : IsBiorthonormal Θ m)
    (hcard : Fintype.card ι = Module.finrank ℂ H) :
    ⇑(hm.doubleKetBasis hΘ hcard) = fun i ↦ dysonDoubleKet Θ (m i) :=
  coe_basisOfLinearIndependentOfCardEqFinrank' (fun i ↦ dysonDoubleKet Θ (m i))
    (hm.doubleKet_linearIndependent hΘ) hcard

/-- **Dual expansion in the double-ket basis**: for a positive-definite metric $\Theta$,
$\psi = \sum_{i} \langle m_i, \psi \rangle \, |m_i\rangle\!\rangle$. -/
theorem IsBiorthonormal.repr_doubleKet_eq [FiniteDimensional ℂ H] {ι : Type*} [Fintype ι]
    {Θ : H →L[ℂ] H} (hΘ : IsPosDefMetric Θ) {m : ι → H} (hm : IsBiorthonormal Θ m)
    (hcard : Fintype.card ι = Module.finrank ℂ H) (ψ : H) :
    ψ = ∑ i, ⟪m i, ψ⟫_ℂ • dysonDoubleKet Θ (m i) := by
  have hinv := hm.repr_eq hcard (hΘ.toEquiv.symm ψ)
  have hcoord : ∀ i, dysonDoubleBra Θ (m i) (hΘ.toEquiv.symm ψ) = ⟪m i, ψ⟫_ℂ := fun i ↦ by
    rw [dysonDoubleBra_apply, hΘ.apply_symm_apply]
  simp_rw [hcoord] at hinv
  calc ψ = Θ (hΘ.toEquiv.symm ψ) := (hΘ.apply_symm_apply ψ).symm
    _ = Θ (∑ i, ⟪m i, ψ⟫_ℂ • m i) := by rw [← hinv]
    _ = ∑ i, ⟪m i, ψ⟫_ℂ • dysonDoubleKet Θ (m i) := by
        simp only [map_sum, map_smul, dysonDoubleKet_apply]

/-- **Resolution of the identity (ket–double-ket form)**:
$\sum_{i} |m_i\rangle\langle\!\langle m_i| = \mathrm{id}_H$. -/
theorem IsBiorthonormal.sum_rankOne_eq_id [FiniteDimensional ℂ H] {ι : Type*} [Fintype ι]
    {Θ : H →L[ℂ] H} (hΘ : IsPosDefMetric Θ) {m : ι → H} (hm : IsBiorthonormal Θ m)
    (hcard : Fintype.card ι = Module.finrank ℂ H) :
    ∑ i, InnerProductSpace.rankOne ℂ (m i) (dysonDoubleKet Θ (m i)) =
      _root_.ContinuousLinearMap.id ℂ H := by
  ext ψ
  simp only [FunLike.coe_sum, Finset.sum_apply, InnerProductSpace.rankOne_apply,
    dysonDoubleKet_apply, id_apply]
  have hinner : ∀ i, ⟪Θ (m i), ψ⟫_ℂ = dysonDoubleBra Θ (m i) ψ := fun i ↦ by
    rw [← dysonDoubleKet_apply Θ (m i), ← dysonDoubleBra_eq_inner_doubleKet hΘ.isSelfAdjoint]
  simp_rw [hinner]
  exact (hm.repr_eq hcard ψ).symm

/-- **Resolution of the identity (double-ket–ket form)**:
$\sum_{i} |m_i\rangle\!\rangle\langle m_i| = \mathrm{id}_H$. -/
theorem IsBiorthonormal.sum_doubleKet_rankOne_eq_id [FiniteDimensional ℂ H]
    {ι : Type*} [Fintype ι] {Θ : H →L[ℂ] H} (hΘ : IsPosDefMetric Θ)
    {m : ι → H} (hm : IsBiorthonormal Θ m) (hcard : Fintype.card ι = Module.finrank ℂ H) :
    ∑ i, InnerProductSpace.rankOne ℂ (dysonDoubleKet Θ (m i)) (m i) =
      _root_.ContinuousLinearMap.id ℂ H := by
  have hadj := congrArg adjoint (hm.sum_rankOne_eq_id hΘ hcard)
  rw [map_sum, _root_.ContinuousLinearMap.adjoint_id] at hadj
  simpa only [adjoint_rankOne] using hadj

/-- **Self-idempotence of biorthonormal rank-one dyads**:
$(|m_i\rangle\langle\!\langle m_i|) \circ (|m_i\rangle\langle\!\langle m_i|) =
|m_i\rangle\langle\!\langle m_i|$. -/
theorem IsBiorthonormal.rankOne_comp_self {Θ : H →L[ℂ] H} (hΘ : IsPosDefMetric Θ)
    {ι : Type*} {m : ι → H} (hm : IsBiorthonormal Θ m) (i : ι) :
    InnerProductSpace.rankOne ℂ (m i) (dysonDoubleKet Θ (m i)) ∘L
        InnerProductSpace.rankOne ℂ (m i) (dysonDoubleKet Θ (m i)) =
      InnerProductSpace.rankOne ℂ (m i) (dysonDoubleKet Θ (m i)) := by
  rw [rankOne_comp_rankOne, ← dysonDoubleBra_eq_inner_doubleKet hΘ.isSelfAdjoint,
    hm.inner_self i, one_smul]

/-- **Mutual orthogonality of distinct biorthonormal rank-one dyads**:
$(|m_i\rangle\langle\!\langle m_i|) \circ (|m_j\rangle\langle\!\langle m_j|) = 0$ for
$i \neq j$. -/
theorem IsBiorthonormal.rankOne_comp_ne {Θ : H →L[ℂ] H} (hΘ : IsPosDefMetric Θ)
    {ι : Type*} {m : ι → H} (hm : IsBiorthonormal Θ m) {i j : ι} (hij : i ≠ j) :
    InnerProductSpace.rankOne ℂ (m i) (dysonDoubleKet Θ (m i)) ∘L
        InnerProductSpace.rankOne ℂ (m j) (dysonDoubleKet Θ (m j)) = 0 := by
  rw [rankOne_comp_rankOne, ← dysonDoubleBra_eq_inner_doubleKet hΘ.isSelfAdjoint,
    hm.inner_ne hij, zero_smul]

/-- **Mutual idempotence and orthogonality of biorthonormal rank-one dyads**:
$(|m_i\rangle\langle\!\langle m_i|) \circ (|m_j\rangle\langle\!\langle m_j|) =
\delta_{ij} |m_i\rangle\langle\!\langle m_i|$. -/
theorem IsBiorthonormal.rankOne_comp_rankOne {Θ : H →L[ℂ] H} (hΘ : IsPosDefMetric Θ)
    {ι : Type*} [DecidableEq ι] {m : ι → H} (hm : IsBiorthonormal Θ m) (i j : ι) :
    InnerProductSpace.rankOne ℂ (m i) (dysonDoubleKet Θ (m i)) ∘L
        InnerProductSpace.rankOne ℂ (m j) (dysonDoubleKet Θ (m j)) =
      if i = j then InnerProductSpace.rankOne ℂ (m i) (dysonDoubleKet Θ (m i)) else 0 := by
  split_ifs with hij
  · subst hij; exact hm.rankOne_comp_self hΘ i
  · exact hm.rankOne_comp_ne hΘ hij

/-- **Resolution of the identity into dyadic state projectors**:
$\sum_{i} \pi_{m_i} = \mathrm{id}_H$. -/
theorem IsBiorthonormal.sum_dysonProjector_eq_id [FiniteDimensional ℂ H]
    {ι : Type*} [Fintype ι] {Θ : H →L[ℂ] H} (hΘ : IsPosDefMetric Θ)
    {m : ι → H} (hm : IsBiorthonormal Θ m) (hcard : Fintype.card ι = Module.finrank ℂ H) :
    ∑ i, dysonProjector Θ (m i) = _root_.ContinuousLinearMap.id ℂ H := by
  simp_rw [hm.dysonProjector_eq_rankOne]
  exact hm.sum_rankOne_eq_id hΘ hcard

/-- **Dyadic decomposition of the metric $\Theta$**:
$\Theta = \sum_{i} |m_i\rangle\!\rangle\langle\!\langle m_i|$. -/
theorem IsBiorthonormal.dysonMetric_eq_sum_rankOne [FiniteDimensional ℂ H]
    {ι : Type*} [Fintype ι] {Θ : H →L[ℂ] H} (hΘ : IsPosDefMetric Θ)
    {m : ι → H} (hm : IsBiorthonormal Θ m) (hcard : Fintype.card ι = Module.finrank ℂ H) :
    Θ = ∑ i, InnerProductSpace.rankOne ℂ (dysonDoubleKet Θ (m i)) (dysonDoubleKet Θ (m i)) := by
  have hid := congrArg (fun T : H →L[ℂ] H ↦ Θ ∘L T) (hm.sum_rankOne_eq_id hΘ hcard)
  rw [comp_id] at hid
  conv_lhs => rw [← hid]
  ext v
  simp only [comp_apply, FunLike.coe_sum, Finset.sum_apply, map_sum,
    InnerProductSpace.rankOne_apply, map_smul, dysonDoubleKet_apply]

/-- **Dyadic decomposition of the inverse metric $\Theta^{-1}$**:
$\Theta^{-1} = \sum_{i} |m_i\rangle\langle m_i|$. -/
theorem IsBiorthonormal.dysonMetric_inv_eq_sum_rankOne [FiniteDimensional ℂ H]
    {ι : Type*} [Fintype ι] {Θ : H →L[ℂ] H} (hΘ : IsPosDefMetric Θ)
    {m : ι → H} (hm : IsBiorthonormal Θ m) (hcard : Fintype.card ι = Module.finrank ℂ H) :
    (hΘ.toEquiv.symm : H →L[ℂ] H) = ∑ i, InnerProductSpace.rankOne ℂ (m i) (m i) := by
  have hid := congrArg (fun T : H →L[ℂ] H ↦ T ∘L (hΘ.toEquiv.symm : H →L[ℂ] H))
    (hm.sum_rankOne_eq_id hΘ hcard)
  rw [id_comp] at hid
  conv_lhs => rw [← hid]
  ext v
  simp only [comp_apply, FunLike.coe_sum, Finset.sum_apply,
    InnerProductSpace.rankOne_apply, dysonDoubleKet_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsym := isSelfAdjoint_iff_isSymmetric.mp hΘ.inv_isPosDefMetric.isSelfAdjoint
  have hsym_eq : ⟪(hΘ.toEquiv.symm : H →L[ℂ] H) (Θ (m i)), v⟫_ℂ =
      ⟪Θ (m i), (hΘ.toEquiv.symm : H →L[ℂ] H) v⟫_ℂ := hsym (Θ (m i)) v
  have hinner : ⟪Θ (m i), (hΘ.toEquiv.symm : H →L[ℂ] H) v⟫_ℂ = ⟪m i, v⟫_ℂ := by
    rw [← hsym_eq]
    exact congrArg (⟪·, v⟫_ℂ) (hΘ.symm_apply_apply (m i))
  rw [hinner]

/-- **Biorthonormal basis induced by a Dyson map**: for an invertible Dyson map
$\Omega : H \simeq_L[\mathbb{C}] L$ and an orthonormal basis $\{e_i\}$ of $L$, the vectors
$m_i = \Omega^{-1} e_i$ form a $\Theta$-biorthonormal system for $\Theta = \Omega^\dagger \Omega$.
-/
theorem IsBiorthonormal.of_orthonormalBasis {L : Type*}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    {ι : Type*} [Fintype ι] (Ω : H ≃L[ℂ] L) (b : OrthonormalBasis ι ℂ L) :
    IsBiorthonormal (dysonMetric Ω) (fun i ↦ Ω.symm (b i)) := by
  classical
  rw [isBiorthonormal_iff]
  intro i j
  rw [dysonDoubleBra_apply, inner_dysonMetric, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  exact orthonormal_iff_ite.mp b.orthonormal i j

/-- Double-ket vectors of a Dyson-pulled-back orthonormal basis:
$|m_i\rangle\!\rangle = \Omega^\dagger e_i$. -/
theorem IsBiorthonormal.doubleKet_of_orthonormalBasis {L : Type*}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    {ι : Type*} [Fintype ι] (Ω : H ≃L[ℂ] L) (b : OrthonormalBasis ι ℂ L) (i : ι) :
    dysonDoubleKet (dysonMetric Ω) (Ω.symm (b i)) = adjoint (Ω : H →L[ℂ] L) (b i) :=
  dysonDoubleKet_dysonMetric_symm Ω (b i)

end BiorthonormalComplete

/-! ### Part 5: Biorthonormal Spectral Decomposition and Comoving Eigenbases -/

section SpectralDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Biorthonormal orthogonality of distinct eigenspaces**: if $\Theta$ is a positive-definite
metric, $A u = \mu u$, $A^\dagger |v\rangle\!\rangle = \nu |v\rangle\!\rangle$ with
$\mu, \nu \in \mathbb{R}$ and $\mu \neq \nu$, then $\langle\!\langle v | u \rangle = 0$. -/
theorem biorthonormal_eigenvectors_orthogonal {Θ A : H →L[ℂ] H} (hΘ : IsPosDefMetric Θ)
    {u v : H} {μ ν : ℝ} (hu : A u = (μ : ℂ) • u)
    (hv : adjoint A (dysonDoubleKet Θ v) = (ν : ℂ) • dysonDoubleKet Θ v) (hne : μ ≠ ν) :
    dysonDoubleBra Θ v u = 0 := by
  have h1 : (μ : ℂ) * dysonDoubleBra Θ v u = (ν : ℂ) * dysonDoubleBra Θ v u := by
    rw [dysonDoubleBra_eq_inner_doubleKet hΘ.isSelfAdjoint v u]
    calc (μ : ℂ) * ⟪dysonDoubleKet Θ v, u⟫_ℂ
        = ⟪dysonDoubleKet Θ v, (μ : ℂ) • u⟫_ℂ := (inner_smul_right _ _ _).symm
      _ = ⟪dysonDoubleKet Θ v, A u⟫_ℂ := by rw [hu]
      _ = ⟪adjoint A (dysonDoubleKet Θ v), u⟫_ℂ := (adjoint_inner_left A _ _).symm
      _ = ⟪(ν : ℂ) • dysonDoubleKet Θ v, u⟫_ℂ := by rw [hv]
      _ = (ν : ℂ) * ⟪dysonDoubleKet Θ v, u⟫_ℂ := by
          rw [inner_smul_left, Complex.conj_ofReal]
  have hdiff : ((μ - ν : ℝ) : ℂ) * dysonDoubleBra Θ v u = 0 := by
    rw [Complex.ofReal_sub, sub_mul, sub_eq_zero]
    exact h1
  exact (mul_eq_zero.mp hdiff).resolve_left (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne))

/-- **Biorthonormal orthogonality of right eigenvectors of a $\Theta$-quasi-Hermitian operator**:
if $A$ is $\Theta$-quasi-Hermitian, $A u = \mu u$, $A v = \nu v$ with $\mu, \nu \in \mathbb{R}$
and $\mu \neq \nu$, then $\langle\!\langle v | u \rangle = 0$. -/
theorem biorthonormal_eigenvectors_orthogonal_of_quasiHermitian {Θ A : H →L[ℂ] H}
    (hA : IsQuasiHermitianWith A Θ) {u v : H} {μ ν : ℝ}
    (hu : A u = (μ : ℂ) • u) (hv : A v = (ν : ℂ) • v) (hne : μ ≠ ν) :
    dysonDoubleBra Θ v u = 0 := by
  have hv_adj : adjoint A (dysonDoubleKet Θ v) = (ν : ℂ) • dysonDoubleKet Θ v := by
    rw [dysonDoubleKet_apply, ← comp_apply (adjoint A), hA.adjoint_comp_eq, comp_apply, hv,
      map_smul]
  exact biorthonormal_eigenvectors_orthogonal hA.isPosDefMetric hu hv_adj hne

/-- **Coriolis evolution of a comoving eigenbasis**: for a differentiable Dyson map family
$\Omega : I \to (H \simeq_L[\mathbb{C}] L)$ on an open set $I \subseteq \mathbb{R}$ and a
stationary orthonormal basis $\{e_k\}$ of $L$, the comoving kets $m_k(t) = \Omega^{-1}(t) e_k$
are differentiable on $I$, satisfy $\mathrm{i}\frac{d}{dt} m_k(t) = -\Sigma(t) m_k(t)$, and
form a $\Theta(t)$-biorthonormal system at every instant $t$. -/
theorem comoving_eigenbasis_evol {L : Type*}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    {I : Set ℝ} (hI : IsOpen I)
    {Ω : ℝ → (H ≃L[ℂ] L)} (hΩ : DifferentiableOn ℝ (fun s ↦ (Ω s : H →L[ℂ] L)) I)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ L) (k : ι) :
    DifferentiableOn ℝ (fun s ↦ (Ω s).symm (b k)) I ∧
      (∀ t ∈ I, Complex.I • deriv (fun s ↦ (Ω s).symm (b k)) t =
        -(dysonCoriolis Ω t ((Ω t).symm (b k)))) ∧
      (∀ t, IsBiorthonormal (dysonMetric (Ω t)) (fun j ↦ (Ω t).symm (b j))) := by
  have hinv_diff : DifferentiableOn ℝ (fun s ↦ ((Ω s).symm : L →L[ℂ] H)) I :=
    differentiableOn_dysonInv hI hΩ
  refine ⟨?_, ?_, fun t ↦ IsBiorthonormal.of_orthonormalBasis (Ω t) b⟩
  · exact (isBoundedBilinearMap_applyReal L H).differentiable.comp_differentiableOn
      (hinv_diff.prodMk (differentiableOn_const (b k)))
  · intro t ht
    have hinv_at : HasDerivAt (fun s ↦ ((Ω s).symm : L →L[ℂ] H))
        (deriv (fun s ↦ ((Ω s).symm : L →L[ℂ] H)) t) t :=
      ((hinv_diff t ht).differentiableAt (hI.mem_nhds ht)).hasDerivAt
    have happly_at := (isBoundedBilinearMap_applyReal L H).hasFDerivAt
      (((Ω t).symm : L →L[ℂ] H), b k) |>.comp_hasDerivAt t
      (hinv_at.prodMk (hasDerivAt_const t (b k)))
    have hderiv : deriv (fun s ↦ (Ω s).symm (b k)) t =
        deriv (fun s ↦ ((Ω s).symm : L →L[ℂ] H)) t (b k) := by
      have hd := happly_at.deriv
      rw [IsBoundedBilinearMap.deriv_apply, map_zero, zero_add] at hd
      exact hd
    rw [hderiv, ← smul_apply, deriv_dysonInv_eq_coriolis hI hΩ ht, smul_smul, Complex.I_mul_I,
      neg_one_smul, neg_apply, comp_apply]
    rfl

section FiniteDimSpectral

variable [FiniteDimensional ℂ H]

/-- **Spectral expansion of an operator in a $\Theta$-biorthonormal eigenbasis (dyadic form)**:
$A = \sum_k \lambda_k \, |m_k\rangle\langle\!\langle m_k|$. -/
theorem IsBiorthonormal.spectral_decomposition_rankOne {ι : Type*} [Fintype ι]
    {Θ A : H →L[ℂ] H} (hΘ : IsPosDefMetric Θ) {m : ι → H} (hm : IsBiorthonormal Θ m)
    (hcard : Fintype.card ι = Module.finrank ℂ H) {ev : ι → ℝ}
    (hA : ∀ k, A (m k) = (ev k : ℂ) • m k) :
    A = ∑ k, (ev k : ℂ) • InnerProductSpace.rankOne ℂ (m k) (dysonDoubleKet Θ (m k)) := by
  have hid := congrArg (fun T : H →L[ℂ] H ↦ A ∘L T) (hm.sum_rankOne_eq_id hΘ hcard)
  rw [comp_id] at hid
  conv_lhs => rw [← hid]
  ext v
  simp only [comp_apply, FunLike.coe_sum, Finset.sum_apply, map_sum,
    InnerProductSpace.rankOne_apply, map_smul, smul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hA k, smul_comm]

/-- **Spectral expansion of an operator in a $\Theta$-biorthonormal eigenbasis (projector form)**:
$A = \sum_k \lambda_k \, \pi_{m_k}$. -/
theorem IsBiorthonormal.spectral_decomposition {ι : Type*} [Fintype ι]
    {Θ A : H →L[ℂ] H} (hΘ : IsPosDefMetric Θ) {m : ι → H} (hm : IsBiorthonormal Θ m)
    (hcard : Fintype.card ι = Module.finrank ℂ H) {ev : ι → ℝ}
    (hA : ∀ k, A (m k) = (ev k : ℂ) • m k) :
    A = ∑ k, (ev k : ℂ) • dysonProjector Θ (m k) := by
  simp_rw [hm.dysonProjector_eq_rankOne]
  exact hm.spectral_decomposition_rankOne hΘ hcard hA

/-- **Spectral expectation-value formula**: for any $\Theta$-biorthonormal eigenbasis
$\{m_k\}$ of $A$ with eigenvalues $\lambda_k \in \mathbb{R}$,
$\langle\!\langle \psi | A | \psi \rangle = \sum_k \lambda_k |\langle\!\langle m_k | \psi
\rangle|^2$. -/
theorem IsBiorthonormal.expectation_dysonDoubleBra {ι : Type*} [Fintype ι]
    {Θ A : H →L[ℂ] H} (hΘ : IsPosDefMetric Θ) {m : ι → H} (hm : IsBiorthonormal Θ m)
    (hcard : Fintype.card ι = Module.finrank ℂ H) {ev : ι → ℝ}
    (hA : ∀ k, A (m k) = (ev k : ℂ) • m k) (ψ : H) :
    dysonDoubleBra Θ ψ (A ψ) =
      ∑ k, (ev k : ℂ) • (Complex.normSq (dysonDoubleBra Θ (m k) ψ) : ℂ) := by
  conv_lhs => rw [hm.spectral_decomposition_rankOne hΘ hcard hA]
  conv_lhs =>
    simp only [dysonDoubleBra_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      InnerProductSpace.rankOne_apply, dysonDoubleKet_apply, map_sum, map_smul, inner_sum,
      inner_smul_right, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : ⟪Θ (m k), ψ⟫_ℂ = dysonDoubleBra Θ (m k) ψ := by
    rw [← dysonDoubleKet_apply Θ (m k), ← dysonDoubleBra_eq_inner_doubleKet hΘ.isSelfAdjoint]
  have h2 : ⟪ψ, Θ (m k)⟫_ℂ = starRingEnd ℂ (dysonDoubleBra Θ (m k) ψ) := by
    rw [← inner_conj_symm, h1]
  rw [h1, h2, Complex.mul_conj, smul_eq_mul]

/-- **Biorthonormal Parseval identity**:
$\langle\!\langle \psi | \psi \rangle = \sum_k |\langle\!\langle m_k | \psi \rangle|^2$. -/
theorem IsBiorthonormal.parseval_dysonDoubleBra {ι : Type*} [Fintype ι]
    {Θ : H →L[ℂ] H} (hΘ : IsPosDefMetric Θ) {m : ι → H} (hm : IsBiorthonormal Θ m)
    (hcard : Fintype.card ι = Module.finrank ℂ H) (ψ : H) :
    dysonDoubleBra Θ ψ ψ =
      ∑ k, (Complex.normSq (dysonDoubleBra Θ (m k) ψ) : ℂ) := by
  have hexp := hm.expectation_dysonDoubleBra hΘ hcard (A := _root_.ContinuousLinearMap.id ℂ H)
    (ev := fun _ ↦ (1 : ℝ)) (fun k ↦ by simp) ψ
  simpa using hexp

/-- **Existence of a $\Theta$-biorthonormal eigenbasis**: on a finite-dimensional complex Hilbert
space of dimension $n$, every $\Theta$-quasi-Hermitian operator $A$ admits real eigenvalues
$\lambda_1, \dots, \lambda_n \in \mathbb{R}$ and a $\Theta$-biorthonormal basis
$\{m_k\}_{k=1}^n$ satisfying $A m_k = \lambda_k m_k$,
$A^\dagger |m_k\rangle\!\rangle = \lambda_k |m_k\rangle\!\rangle$, the spectral expansion
$A = \sum_k \lambda_k |m_k\rangle\langle\!\langle m_k|$, and the Parseval and expectation
formulas. -/
theorem exists_biorthonormal_eigenbasis {Θ A : H →L[ℂ] H}
    (hΘ : IsPosDefMetric Θ) (hA : IsQuasiHermitianWith A Θ) :
    let n := Module.finrank ℂ H
    ∃ (ev : Fin n → ℝ) (m : Fin n → H),
      IsBiorthonormal Θ m ∧
      (∀ k, A (m k) = (ev k : ℂ) • m k) ∧
      (∀ k, adjoint A (dysonDoubleKet Θ (m k)) = (ev k : ℂ) • dysonDoubleKet Θ (m k)) ∧
      A = ∑ k, (ev k : ℂ) • InnerProductSpace.rankOne ℂ (m k) (dysonDoubleKet Θ (m k)) ∧
      (∀ ψ, dysonDoubleBra Θ ψ ψ =
        ∑ k, (Complex.normSq (dysonDoubleBra Θ (m k) ψ) : ℂ)) ∧
      (∀ ψ, dysonDoubleBra Θ ψ (A ψ) =
        ∑ k, (ev k : ℂ) • (Complex.normSq (dysonDoubleBra Θ (m k) ψ) : ℂ)) := by
  intro n
  let hS := posDefSqrt_isPosDefMetric Θ hΘ
  let Ω := hS.toEquiv
  have hmet : dysonMetric Ω = Θ := dysonMetric_posDefSqrt Θ hΘ
  let aSP : H →L[ℂ] H := (Ω : H →L[ℂ] H) ∘L A ∘L (Ω.symm : H →L[ℂ] H)
  have hpull : dysonPullDown Ω aSP = A := by ext v; simp [aSP, dysonPullDown_apply]
  have haSP_qh : IsQuasiHermitianWith (dysonPullDown Ω aSP) (dysonMetric Ω) := by
    rw [hmet, hpull]
    exact hA
  have haSP_sa : IsSelfAdjoint aSP := (isQuasiHermitianWith_dysonPullDown_iff Ω aSP).mp haSP_qh
  let hsym := isSelfAdjoint_iff_isSymmetric.mp haSP_sa
  let ev : Fin n → ℝ := hsym.eigenvalues rfl
  let b : OrthonormalBasis (Fin n) ℂ H := hsym.eigenvectorBasis rfl
  let m : Fin n → H := fun k ↦ Ω.symm (b k)
  have hm : IsBiorthonormal Θ m := by
    rw [← hmet]
    exact IsBiorthonormal.of_orthonormalBasis Ω b
  have heig_b : ∀ k, aSP (b k) = (ev k : ℂ) • b k := fun k ↦ hsym.apply_eigenvectorBasis rfl k
  have hm_eig : ∀ k, A (m k) = (ev k : ℂ) • m k := fun k ↦ by
    calc A (m k)
        = dysonPullDown Ω aSP (Ω.symm (b k)) := by rw [hpull]
      _ = Ω.symm (aSP (b k)) := by simp [dysonPullDown_apply]
      _ = Ω.symm ((ev k : ℂ) • b k) := by rw [heig_b k]
      _ = (ev k : ℂ) • m k := map_smul Ω.symm _ _
  have hm_adj : ∀ k, adjoint A (dysonDoubleKet Θ (m k)) = (ev k : ℂ) • dysonDoubleKet Θ (m k) :=
    fun k ↦ by
      rw [dysonDoubleKet_apply, ← comp_apply (adjoint A), hA.adjoint_comp_eq, comp_apply,
        hm_eig k, map_smul]
  have hcard : Fintype.card (Fin n) = Module.finrank ℂ H := Fintype.card_fin n
  exact ⟨ev, m, hm, hm_eig, hm_adj,
    hm.spectral_decomposition_rankOne hΘ hcard hm_eig,
    hm.parseval_dysonDoubleBra hΘ hcard,
    hm.expectation_dysonDoubleBra hΘ hcard hm_eig⟩

/-- **Spectral decomposition and projector properties for any $\Theta$-biorthonormal eigenbasis**:
given any complete $\Theta$-biorthonormal system $\{m_k\}_{k \in \iota}$ of eigenvectors of $A$
with real eigenvalues $\lambda_k$, $A = \sum_k \lambda_k \pi_{m_k}$ where the eigenprojectors
$\pi_{m_k}$ are mutually orthogonal idempotents of trace $1$ that are $\Theta$-quasi-Hermitian,
resolve the identity, and yield the Parseval and expectation formulas. -/
theorem spectral_decomposition_of_biorthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ A : H →L[ℂ] H} (hΘ : IsPosDefMetric Θ) {m : ι → H} (hm : IsBiorthonormal Θ m)
    (hcard : Fintype.card ι = Module.finrank ℂ H) {ev : ι → ℝ}
    (hA : ∀ k, A (m k) = (ev k : ℂ) • m k) :
    A = ∑ k, (ev k : ℂ) • dysonProjector Θ (m k) ∧
      (∀ k, dysonProjector Θ (m k) ∘L dysonProjector Θ (m k) = dysonProjector Θ (m k)) ∧
      (∀ j k, dysonProjector Θ (m j) ∘L dysonProjector Θ (m k) =
        if j = k then dysonProjector Θ (m j) else 0) ∧
      (∀ k, ((dysonProjector Θ (m k) : H →L[ℂ] H) : H →ₗ[ℂ] H).trace ℂ H = 1) ∧
      (∀ k, IsQuasiHermitianWith (dysonProjector Θ (m k)) Θ) ∧
      ∑ k, dysonProjector Θ (m k) = _root_.ContinuousLinearMap.id ℂ H ∧
      (∀ ψ, dysonDoubleBra Θ ψ ψ =
        ∑ k, (Complex.normSq (dysonDoubleBra Θ (m k) ψ) : ℂ)) ∧
      (∀ ψ, dysonDoubleBra Θ ψ (A ψ) =
        ∑ k, (ev k : ℂ) • (Complex.normSq (dysonDoubleBra Θ (m k) ψ) : ℂ)) := by
  refine ⟨hm.spectral_decomposition hΘ hcard hA, ?_, ?_, ?_, ?_,
    hm.sum_dysonProjector_eq_id hΘ hcard,
    hm.parseval_dysonDoubleBra hΘ hcard,
    hm.expectation_dysonDoubleBra hΘ hcard hA⟩
  · exact fun k ↦ dysonProjector_idem hΘ (hm.ne_zero k)
  · intro j k
    simp_rw [hm.dysonProjector_eq_rankOne]
    exact hm.rankOne_comp_rankOne hΘ j k
  · exact fun k ↦ trace_dysonProjector hΘ (hm.ne_zero k)
  · exact fun k ↦ isQuasiHermitianWith_dysonProjector hΘ (m k)

/-- **Instantaneous comoving spectral expansion**: for a stationary operator
$\mathfrak{a}^{(SP)} \in \mathcal{B}(L)$ with orthonormal eigenbasis $\{e_k\}$ and real
eigenvalues $\lambda_k$, the pulled-down observable $A(t) = \Omega^{-1}(t)\mathfrak{a}^{(SP)}
\Omega(t)$ admits the instantaneous dyadic spectral expansion
$A(t) = \sum_k \lambda_k |m_k(t)\rangle\langle\!\langle m_k(t)|$ and expectation-value formula
$\langle\!\langle \psi(t) | A(t) | \psi(t) \rangle = \sum_k \lambda_k
|\langle\!\langle m_k(t) | \psi(t) \rangle|^2$ along $m_k(t) = \Omega^{-1}(t) e_k$. -/
theorem comoving_spectral_expansion {L : Type*}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (Ω : ℝ → (H ≃L[ℂ] L)) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ L)
    {aSP : L →L[ℂ] L} {ev : ι → ℝ} (haSP : ∀ k, aSP (b k) = (ev k : ℂ) • b k)
    (t : ℝ) :
    let m : ι → H := fun k ↦ (Ω t).symm (b k)
    IsBiorthonormal (dysonMetric (Ω t)) m ∧
      (∀ k, dysonPullDown (Ω t) aSP (m k) = (ev k : ℂ) • m k) ∧
      dysonPullDown (Ω t) aSP =
        ∑ k, (ev k : ℂ) •
          InnerProductSpace.rankOne ℂ (m k) (dysonDoubleKet (dysonMetric (Ω t)) (m k)) ∧
      dysonPullDown (Ω t) aSP =
        ∑ k, (ev k : ℂ) • dysonProjector (dysonMetric (Ω t)) (m k) ∧
      (∀ ψ : ℝ → H,
        dysonDoubleBra (dysonMetric (Ω t)) (ψ t) (dysonPullDown (Ω t) aSP (ψ t)) =
          ∑ k, (ev k : ℂ) •
            (Complex.normSq (dysonDoubleBra (dysonMetric (Ω t)) (m k) (ψ t)) : ℂ)) := by
  intro m
  have hcard : Fintype.card ι = Module.finrank ℂ H :=
    (Module.finrank_eq_card_basis b.toBasis).symm.trans (Ω t).toLinearEquiv.finrank_eq.symm
  have hΘ : IsPosDefMetric (dysonMetric (Ω t)) := dysonMetric_isPosDefMetric (Ω t)
  have hm : IsBiorthonormal (dysonMetric (Ω t)) m := IsBiorthonormal.of_orthonormalBasis (Ω t) b
  have hm_eig : ∀ k, dysonPullDown (Ω t) aSP (m k) = (ev k : ℂ) • m k := fun k ↦ by
    simp only [m, dysonPullDown_apply, ContinuousLinearEquiv.apply_symm_apply, haSP, map_smul]
  exact ⟨hm, hm_eig,
    hm.spectral_decomposition_rankOne hΘ hcard hm_eig,
    hm.spectral_decomposition hΘ hcard hm_eig,
    fun ψ ↦ hm.expectation_dysonDoubleBra hΘ hcard hm_eig (ψ t)⟩

end FiniteDimSpectral

end SpectralDecomposition

end PaperLib.ContinuousLinearMap
