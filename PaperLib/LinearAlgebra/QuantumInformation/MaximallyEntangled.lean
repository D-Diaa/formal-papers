/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Maximally Entangled States, Anti-Unitary Equivalences, and Operator Correlations

This module develops anti-unitary equivalences between complex Hilbert spaces, anti-unitary
operator conjugation, maximally entangled bipartite states, basis-independence, exact observable
correlation identities across tensor factors, invariance under local unitary equivalences, closure
under tensor products, and positive and negative witnesses on `EuclideanSpace ℂ (Fin 2)`, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Canonical anti-unitary equivalence**: construction of `QuantumInformation.antiUnitaryOfBases`
   sending an orthonormal basis `{φ i}` of `H` to `{ψ i}` of `H'`, uniqueness, and the complex
   polarization proof of inner-product conjugate preservation
   (`QuantumInformation.inner_antiUnitary`).
2. **Anti-unitary operator conjugation**: `QuantumInformation.antiUnitaryConj` sending
   `O ↦ U ∘ O ∘ U⁻¹`, its `ℝ`-linear algebraic calculus, preservation of operator symmetry, and
   real eigenvalue/eigenvector correspondence.
3. **Maximally entangled states and bipartite correlations**: unit normalization, overlap formula,
   basis-independence (`QuantumInformation.sum_antiUnitary_tmul_eq_of_orthonormalBasis`), exact
   correlation identities across tensor factors, local isometric invariance, tensor-product closure
   via `QuantumInformation.tensorSwapIsometry`, and separation witnesses on
   `EuclideanSpace ℂ (Fin 2)`.

## Main definitions

* `QuantumInformation.antiUnitaryOfBases`: canonical anti-unitary equivalence
  `H ≃ₗᵢ⋆[ℂ] H'` sending an orthonormal basis `φ` of `H` to `ψ` of `H'`.
* `QuantumInformation.antiUnitaryConj`: anti-unitary operator conjugation
  `O ↦ U ∘ O ∘ U⁻¹` on `ℂ`-linear endomorphisms.
* `QuantumInformation.maximallyEntangledState`: normalized maximally entangled vector
  `(|ι|⁻¹/²) • ∑ i, ψ i ⊗ₜ φ i` in `H ⊗[ℂ] H`.
* `QuantumInformation.IsMaximallyEntangled`: predicate asserting `Ψ = maximallyEntangledState ψ φ`
  for some finite orthonormal bases `ψ, φ` of `H`.
* `QuantumInformation.tensorSwapIsometry`: fourfold tensor-product exchange isometry
  `(H₁ ⊗[ℂ] H₁) ⊗[ℂ] (H₂ ⊗[ℂ] H₂) ≃ₗᵢ[ℂ] (H₁ ⊗[ℂ] H₂) ⊗[ℂ] (H₁ ⊗[ℂ] H₂)`.

## Main results

* `QuantumInformation.antiUnitaryOfBases_eq_sum`, `QuantumInformation.antiUnitaryOfBases_unique`,
  `QuantumInformation.inner_antiUnitary`, `QuantumInformation.orthonormal_antiUnitary`:
  basis expansion, uniqueness, inner-product conjugation, and orthonormality preservation.
* `QuantumInformation.isSymmetric_antiUnitaryConj`,
  `QuantumInformation.isSymmetric_antiUnitaryConj_iff`,
  `QuantumInformation.antiUnitaryConj_eigenvector`,
  `QuantumInformation.hasEigenvalue_antiUnitaryConj_iff`: symmetry and real spectral preservation
  under anti-unitary conjugation.
* `QuantumInformation.norm_maximallyEntangledState`,
  `QuantumInformation.isNormalizedState_maximallyEntangledState`,
  `QuantumInformation.inner_tmul_maximallyEntangledState`,
  `QuantumInformation.sum_antiUnitary_tmul_eq_of_orthonormalBasis`,
  `QuantumInformation.maximallyEntangledState_eq_antiUnitary`: normalization, overlaps, and
  basis-independence of the anti-unitary Schmidt sum.
* `QuantumInformation.antiUnitaryConj_rTensor_maximallyEntangledState`,
  `QuantumInformation.rTensor_maximallyEntangledState_eq_antiUnitaryConj_symm`,
  `QuantumInformation.sub_rTensor_lTensor_maximallyEntangledState_eq_zero`,
  `QuantumInformation.rTensor_sub_lTensor_antiUnitaryConj_symm_maximallyEntangledState_eq_zero`:
  exact observable correlation identities on maximally entangled states.
* `QuantumInformation.isMaximallyEntangled_maximallyEntangledState`,
  `QuantumInformation.IsMaximallyEntangled.norm_eq_one`,
  `QuantumInformation.IsMaximallyEntangled.isNormalizedState`,
  `QuantumInformation.IsMaximallyEntangled.exists_antiUnitary`,
  `QuantumInformation.IsMaximallyEntangled.exists_selfAdjoint_correlated`,
  `QuantumInformation.IsMaximallyEntangled.exists_selfAdjoint_correlated_right`,
  `QuantumInformation.IsMaximallyEntangled.exists_selfAdjoint_correlated_left`,
  `QuantumInformation.IsMaximallyEntangled.map`,
  `QuantumInformation.IsMaximallyEntangled.map_linearMap`,
  `QuantumInformation.IsMaximallyEntangled.tensor`,
  `QuantumInformation.exists_isMaximallyEntangled_fin_two`,
  `QuantumInformation.not_isMaximallyEntangled_zero`,
  `QuantumInformation.not_isMaximallyEntangled_tmul`,
  `QuantumInformation.exists_not_isMaximallyEntangled_fin_two`: structural properties, correlated
  self-adjoint observable existence, isometric invariance, tensor-product closure, and separation
  witnesses on `EuclideanSpace ℂ (Fin 2)`.

## References

* [P. Jordan and J. von Neumann, *On inner products in linear, metric spaces*][Jordan1935] (1935),
  Annals of Mathematics 36(3), 719--723, doi:10.2307/1968653.
* [J. Weidmann, *Linear operators in Hilbert spaces*][weidmann_linear] (1980), Graduate Texts in
  Mathematics 68, Chapters 3, 4, and 7, ISBN 0-387-90427-1.
* M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information* (2010), Cambridge
  University Press, Chapter 2 (Sections 2.2 and 2.5), ISBN 978-1-107-00217-3.

## Tags

maximally entangled state, anti-unitary equivalence, operator correlation, tensor swap,
Hilbert space
-/

public section

open scoped TensorProduct InnerProductSpace

namespace QuantumInformation

noncomputable section

section AntiUnitaryEquivalence

variable {ι H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- The canonical anti-unitary equivalence $U_{\varphi, \psi} : H \simeq_{\mathbb{C}}^\star H'$
sending an orthonormal basis $\{\varphi_i\}_{i \in \iota}$ of $H$ to an orthonormal basis
$\{\psi_i\}_{i \in \iota}$ of $H'$ via coordinatewise complex conjugation on
`EuclideanSpace ℂ ι`. -/
@[expose] def antiUnitaryOfBases [Fintype ι]
    (φ : OrthonormalBasis ι ℂ H) (ψ : OrthonormalBasis ι ℂ H') :
    H ≃ₗᵢ⋆[ℂ] H' where
  toFun x := ψ.repr.symm (WithLp.toLp 2 fun i ↦ star (φ.repr x i))
  invFun y := φ.repr.symm (WithLp.toLp 2 fun i ↦ star (ψ.repr y i))
  left_inv x := by
    dsimp only
    have h : (WithLp.toLp 2 fun i ↦ star (ψ.repr (ψ.repr.symm
        (WithLp.toLp 2 fun j ↦ star (φ.repr x j))) i)) = φ.repr x := by
      ext i
      simp
    rw [h, LinearIsometryEquiv.symm_apply_apply]
  right_inv y := by
    dsimp only
    have h : (WithLp.toLp 2 fun i ↦ star (φ.repr (φ.repr.symm
        (WithLp.toLp 2 fun j ↦ star (ψ.repr y j))) i)) = ψ.repr y := by
      ext i
      simp
    rw [h, LinearIsometryEquiv.symm_apply_apply]
  map_add' x y := by
    have h : (WithLp.toLp 2 fun i ↦ star (φ.repr (x + y) i)) =
        (WithLp.toLp 2 fun i ↦ star (φ.repr x i)) +
        (WithLp.toLp 2 fun i ↦ star (φ.repr y i)) := by
      ext i
      simp
    rw [h, map_add]
  map_smul' c x := by
    have h : (WithLp.toLp 2 fun i ↦ star (φ.repr (c • x) i)) =
        starRingEnd ℂ c • (WithLp.toLp 2 fun i ↦ star (φ.repr x i)) := by
      ext i
      simp
    rw [h, map_smul]
  norm_map' x := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_eq, ← φ.repr.norm_map x,
      EuclideanSpace.norm_eq]
    simp

/-- Definitional coordinate formula for `antiUnitaryOfBases φ ψ` evaluated at $x \in H$. -/
lemma antiUnitaryOfBases_def [Fintype ι]
    (φ : OrthonormalBasis ι ℂ H) (ψ : OrthonormalBasis ι ℂ H') (x : H) :
    antiUnitaryOfBases φ ψ x =
      ψ.repr.symm (WithLp.toLp 2 fun i ↦ star (φ.repr x i)) :=
  rfl

/-- Applying `antiUnitaryOfBases φ ψ` to the $i$-th basis vector $\varphi_i$ yields $\psi_i$. -/
@[simp, grind =]
lemma antiUnitaryOfBases_apply [Fintype ι]
    (φ : OrthonormalBasis ι ℂ H) (ψ : OrthonormalBasis ι ℂ H') (i : ι) :
    antiUnitaryOfBases φ ψ (φ i) = ψ i := by
  classical
  rw [antiUnitaryOfBases_def]
  have h : (WithLp.toLp 2 fun j ↦ star (φ.repr (φ i) j)) =
      EuclideanSpace.single i (1 : ℂ) := by
    ext j
    simp [φ.repr_self]
  rw [h, ψ.repr_symm_single]

/-- The inverse of `antiUnitaryOfBases φ ψ` is `antiUnitaryOfBases ψ φ`. -/
lemma antiUnitaryOfBases_symm [Fintype ι]
    (φ : OrthonormalBasis ι ℂ H) (ψ : OrthonormalBasis ι ℂ H') :
    (antiUnitaryOfBases φ ψ).symm = antiUnitaryOfBases ψ φ :=
  rfl

/-- Applying `(antiUnitaryOfBases φ ψ).symm` to the $i$-th basis vector $\psi_i$ yields
$\varphi_i$. -/
@[simp, grind =]
lemma antiUnitaryOfBases_symm_apply [Fintype ι]
    (φ : OrthonormalBasis ι ℂ H) (ψ : OrthonormalBasis ι ℂ H') (i : ι) :
    (antiUnitaryOfBases φ ψ).symm (ψ i) = φ i := by
  rw [antiUnitaryOfBases_symm, antiUnitaryOfBases_apply]

/-- Explicit inner-product sum expansion of `antiUnitaryOfBases φ ψ`:
$U_{\varphi, \psi}(x) = \sum_{i \in \iota} \overline{\langle \varphi_i, x \rangle_{\mathbb{C}}}\,
\psi_i$. -/
theorem antiUnitaryOfBases_eq_sum [Fintype ι]
    (φ : OrthonormalBasis ι ℂ H) (ψ : OrthonormalBasis ι ℂ H') (x : H) :
    antiUnitaryOfBases φ ψ x = ∑ i : ι, star ⟪φ i, x⟫_ℂ • ψ i := by
  rw [antiUnitaryOfBases_def, ← ψ.sum_repr_symm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [φ.repr_apply_apply]

/-- Uniqueness of `antiUnitaryOfBases`: any anti-unitary equivalence
$U : H \simeq_{\mathbb{C}}^\star H'$ mapping $\varphi_i \mapsto \psi_i$ for every $i \in \iota$
coincides with `antiUnitaryOfBases φ ψ`. -/
theorem antiUnitaryOfBases_unique [Fintype ι]
    (φ : OrthonormalBasis ι ℂ H) (ψ : OrthonormalBasis ι ℂ H')
    (U : H ≃ₗᵢ⋆[ℂ] H') (hU : ∀ i, U (φ i) = ψ i) :
    U = antiUnitaryOfBases φ ψ := by
  ext x
  conv_lhs => rw [← φ.sum_repr x]
  rw [map_sum, antiUnitaryOfBases_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smulₛₗ, hU i, φ.repr_apply_apply, starRingEnd_apply]

/-- Every anti-unitary equivalence $U : H \simeq_{\mathbb{C}}^\star H'$ conjugates the complex
inner product: $\langle U x, U y \rangle_{\mathbb{C}} =
\overline{\langle x, y \rangle_{\mathbb{C}}}$, proved via the complex polarization identity. -/
theorem inner_antiUnitary (U : H ≃ₗᵢ⋆[ℂ] H') (x y : H) :
    ⟪U x, U y⟫_ℂ = star ⟪x, y⟫_ℂ := by
  have hI : U ((RCLike.I : ℂ) • y) = (-RCLike.I : ℂ) • U y := by
    rw [map_smulₛₗ, RCLike.I_to_complex, Complex.conj_I]
  have hadd : ‖U x + U y‖ = ‖x + y‖ := by
    rw [← map_add U x y, U.norm_map]
  have hsub : ‖U x - U y‖ = ‖x - y‖ := by
    rw [← map_sub U x y, U.norm_map]
  have hsubI : ‖U x - (RCLike.I : ℂ) • U y‖ = ‖x + (RCLike.I : ℂ) • y‖ := by
    have h : U (x + (RCLike.I : ℂ) • y) = U x - (RCLike.I : ℂ) • U y := by
      rw [map_add U, hI, neg_smul, ← sub_eq_add_neg]
    rw [← h, U.norm_map]
  have haddI : ‖U x + (RCLike.I : ℂ) • U y‖ = ‖x - (RCLike.I : ℂ) • y‖ := by
    have h : U (x - (RCLike.I : ℂ) • y) = U x + (RCLike.I : ℂ) • U y := by
      rw [map_sub U, hI, neg_smul, sub_neg_eq_add]
    rw [← h, U.norm_map]
  rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (U x) (U y),
    inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) x y, hadd, hsub, hsubI, haddI]
  simp only [star_div₀, star_add, star_sub, star_mul, star_pow, RCLike.star_def,
    RCLike.conj_ofReal, RCLike.I_to_complex, Complex.conj_I, star_ofNat]
  ring

private lemma inner_antiUnitary_symm (U : H ≃ₗᵢ⋆[ℂ] H') (x y : H) :
    ⟪U x, U y⟫_ℂ = ⟪y, x⟫_ℂ := by
  rw [inner_antiUnitary, ← starRingEnd_apply, inner_conj_symm]

private lemma inner_antiUnitary_left (U : H ≃ₗᵢ⋆[ℂ] H') (x : H) (y : H') :
    ⟪U x, y⟫_ℂ = ⟪U.symm y, x⟫_ℂ := by
  conv_lhs => rw [← U.apply_symm_apply y, inner_antiUnitary_symm]

private lemma inner_antiUnitary_right (U : H ≃ₗᵢ⋆[ℂ] H') (x : H') (y : H) :
    ⟪x, U y⟫_ℂ = ⟪y, U.symm x⟫_ℂ := by
  conv_lhs => rw [← U.apply_symm_apply x, inner_antiUnitary_symm]

/-- An anti-unitary equivalence preserves orthonormality of indexed families. -/
theorem orthonormal_antiUnitary (U : H ≃ₗᵢ⋆[ℂ] H') {κ : Type*} {v : κ → H}
    (hv : Orthonormal ℂ v) : Orthonormal ℂ (fun k ↦ U (v k)) := by
  classical
  rw [orthonormal_iff_ite] at hv ⊢
  intro i j
  rw [inner_antiUnitary, hv i j]
  split_ifs <;> simp

end AntiUnitaryEquivalence

section AntiUnitaryConjugation

variable {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- Anti-unitary operator conjugation sending a $\mathbb{C}$-linear operator
$O : H \to_{\mathbb{C}} H$ and an anti-unitary equivalence $U : H \simeq_{\mathbb{C}}^\star H'$
to the $\mathbb{C}$-linear operator $U \circ O \circ U^{-1} : H' \to_{\mathbb{C}} H'$. -/
@[expose] def antiUnitaryConj (U : H ≃ₗᵢ⋆[ℂ] H') (O : H →ₗ[ℂ] H) : H' →ₗ[ℂ] H' where
  toFun y := U (O (U.symm y))
  map_add' y₁ y₂ := by simp only [map_add]
  map_smul' c y := by
    simp only [map_smulₛₗ, RingHom.id_apply, starRingEnd_self_apply]

/-- Definitional action of `antiUnitaryConj U O` on $y \in H'$:
`(antiUnitaryConj U O) y = U (O (U.symm y))`. -/
lemma antiUnitaryConj_def (U : H ≃ₗᵢ⋆[ℂ] H') (O : H →ₗ[ℂ] H) (y : H') :
    antiUnitaryConj U O y = U (O (U.symm y)) :=
  rfl

/-- Evaluation lemma for `antiUnitaryConj U O`. -/
@[simp, grind =]
lemma antiUnitaryConj_apply (U : H ≃ₗᵢ⋆[ℂ] H') (O : H →ₗ[ℂ] H) (y : H') :
    antiUnitaryConj U O y = U (O (U.symm y)) :=
  rfl

/-- Anti-unitary conjugation preserves the identity operator:
$U \circ \mathrm{id}_H \circ U^{-1} = \mathrm{id}_{H'}$. -/
@[simp]
lemma antiUnitaryConj_id (U : H ≃ₗᵢ⋆[ℂ] H') :
    antiUnitaryConj U (LinearMap.id : H →ₗ[ℂ] H) = LinearMap.id := by
  ext y
  simp

/-- Anti-unitary conjugation respects operator composition:
$U (O_1 \circ O_2) U^{-1} = (U O_1 U^{-1}) \circ (U O_2 U^{-1})$. -/
lemma antiUnitaryConj_comp (U : H ≃ₗᵢ⋆[ℂ] H') (O₁ O₂ : H →ₗ[ℂ] H) :
    antiUnitaryConj U (O₁ ∘ₗ O₂) = antiUnitaryConj U O₁ ∘ₗ antiUnitaryConj U O₂ := by
  ext y
  simp

/-- Anti-unitary conjugation is additive in the operator argument:
$U (O_1 + O_2) U^{-1} = U O_1 U^{-1} + U O_2 U^{-1}$. -/
lemma antiUnitaryConj_add (U : H ≃ₗᵢ⋆[ℂ] H') (O₁ O₂ : H →ₗ[ℂ] H) :
    antiUnitaryConj U (O₁ + O₂) = antiUnitaryConj U O₁ + antiUnitaryConj U O₂ := by
  ext y
  simp

/-- Anti-unitary conjugation is conjugate-linear under complex scalar multiplication:
$U (c \cdot O) U^{-1} = \overline{c} \cdot U O U^{-1}$. -/
lemma antiUnitaryConj_smul (U : H ≃ₗᵢ⋆[ℂ] H') (c : ℂ) (O : H →ₗ[ℂ] H) :
    antiUnitaryConj U (c • O) = star c • antiUnitaryConj U O := by
  ext y
  simp [map_smulₛₗ]

/-- Anti-unitary conjugation is $\mathbb{R}$-linear under complex-coerced real scalar
multiplication: $U (r \cdot O) U^{-1} = r \cdot U O U^{-1}$ for $r \in \mathbb{R}$. -/
lemma antiUnitaryConj_smul_real (U : H ≃ₗᵢ⋆[ℂ] H') (r : ℝ) (O : H →ₗ[ℂ] H) :
    antiUnitaryConj U ((r : ℂ) • O) = (r : ℂ) • antiUnitaryConj U O := by
  rw [antiUnitaryConj_smul, Complex.star_def, Complex.conj_ofReal]

/-- Conjugating by $U^{-1}$ inverts conjugation by $U$:
$U^{-1} (U O U^{-1}) U = O$. -/
@[simp]
lemma antiUnitaryConj_symm_antiUnitaryConj (U : H ≃ₗᵢ⋆[ℂ] H') (O : H →ₗ[ℂ] H) :
    antiUnitaryConj U.symm (antiUnitaryConj U O) = O := by
  ext x
  simp

/-- Conjugating by $U$ inverts conjugation by $U^{-1}$:
$U (U^{-1} O' U) U^{-1} = O'$. -/
@[simp]
lemma antiUnitaryConj_antiUnitaryConj_symm (U : H ≃ₗᵢ⋆[ℂ] H') (O' : H' →ₗ[ℂ] H') :
    antiUnitaryConj U (antiUnitaryConj U.symm O') = O' := by
  ext y
  simp

/-- Anti-unitary conjugation preserves symmetric (self-adjoint) linear operators: if $O$ is
symmetric, then $U \circ O \circ U^{-1}$ is symmetric. -/
theorem isSymmetric_antiUnitaryConj
    {O : H →ₗ[ℂ] H} (hO : O.IsSymmetric) (U : H ≃ₗᵢ⋆[ℂ] H') :
    (antiUnitaryConj U O).IsSymmetric := by
  intro x y
  simp only [antiUnitaryConj_apply]
  rw [inner_antiUnitary_left, ← hO (U.symm y) (U.symm x), inner_antiUnitary_right, U.symm_symm]

/-- An operator $O$ is symmetric if and only if its anti-unitary conjugate $U \circ O \circ U^{-1}$
is symmetric. -/
theorem isSymmetric_antiUnitaryConj_iff (U : H ≃ₗᵢ⋆[ℂ] H') (O : H →ₗ[ℂ] H) :
    (antiUnitaryConj U O).IsSymmetric ↔ O.IsSymmetric := by
  refine ⟨fun h ↦ ?_, fun h ↦ isSymmetric_antiUnitaryConj h U⟩
  simpa only [antiUnitaryConj_symm_antiUnitaryConj] using isSymmetric_antiUnitaryConj h U.symm

/-- Anti-unitary conjugation preserves eigenvectors with real eigenvalues: if
$O x = \mu x$ with $\mu \in \mathbb{R}$, then $(U O U^{-1})(U x) = \mu (U x)$. -/
lemma antiUnitaryConj_eigenvector (U : H ≃ₗᵢ⋆[ℂ] H') {O : H →ₗ[ℂ] H} {x : H} {μ : ℝ}
    (hx : O x = (μ : ℂ) • x) :
    antiUnitaryConj U O (U x) = (μ : ℂ) • U x := by
  rw [antiUnitaryConj_apply, U.symm_apply_apply, hx, map_smulₛₗ, Complex.conj_ofReal]

/-- Characterization of real eigenvectors under anti-unitary conjugation:
$(U O U^{-1})(U x) = \mu (U x)$ if and only if $O x = \mu x$ ($\mu \in \mathbb{R}$). -/
lemma antiUnitaryConj_eigenvector_iff (U : H ≃ₗᵢ⋆[ℂ] H') (O : H →ₗ[ℂ] H) (x : H) (μ : ℝ) :
    antiUnitaryConj U O (U x) = (μ : ℂ) • U x ↔ O x = (μ : ℂ) • x := by
  refine ⟨fun h ↦ ?_, antiUnitaryConj_eigenvector U⟩
  apply U.injective
  rw [map_smulₛₗ, Complex.conj_ofReal]
  simpa only [antiUnitaryConj_apply, U.symm_apply_apply] using h

/-- Real eigenvalues are preserved and reflected by anti-unitary conjugation: for
$\mu \in \mathbb{R}$, $U O U^{-1}$ has eigenvalue $\mu$ if and only if $O$ has eigenvalue $\mu$. -/
theorem hasEigenvalue_antiUnitaryConj_iff (U : H ≃ₗᵢ⋆[ℂ] H') (O : Module.End ℂ H) (μ : ℝ) :
    Module.End.HasEigenvalue (antiUnitaryConj U O) (μ : ℂ) ↔
      Module.End.HasEigenvalue O (μ : ℂ) := by
  constructor
  · intro h
    obtain ⟨y, hy₁, hy₂⟩ := h.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hy₁
    have hx_eig : O (U.symm y) = (μ : ℂ) • U.symm y := by
      rw [← antiUnitaryConj_eigenvector_iff U O (U.symm y) μ, U.apply_symm_apply, hy₁]
    have hx_ne : U.symm y ≠ 0 := U.symm.map_eq_zero_iff.not.mpr hy₂
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hx_eig, hx_ne⟩
  · intro h
    obtain ⟨x, hx₁, hx₂⟩ := h.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hx₁
    have hy_eig : antiUnitaryConj U O (U x) = (μ : ℂ) • U x :=
      antiUnitaryConj_eigenvector U hx₁
    have hy_ne : U x ≠ 0 := U.map_eq_zero_iff.not.mpr hx₂
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hy_eig, hy_ne⟩

end AntiUnitaryConjugation

section MaximallyEntangledStates

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The maximally entangled state $\Psi_{\psi, \varphi} =
\frac{1}{\sqrt{|\iota|}} \sum_{i \in \iota} \psi_i \otimes \varphi_i \in H \otimes_{\mathbb{C}} H$
associated with two orthonormal bases $\{\psi_i\}_{i \in \iota}$ and $\{\varphi_i\}_{i \in \iota}$
of $H$. -/
@[expose] def maximallyEntangledState [Fintype ι]
    (ψ φ : OrthonormalBasis ι ℂ H) : H ⊗[ℂ] H :=
  ((1 / Real.sqrt (Fintype.card ι) : ℝ) : ℂ) • ∑ i : ι, ψ i ⊗ₜ[ℂ] φ i

/-- Definitional expansion of `maximallyEntangledState ψ φ`. -/
lemma maximallyEntangledState_def [Fintype ι]
    (ψ φ : OrthonormalBasis ι ℂ H) :
    maximallyEntangledState ψ φ =
      ((1 / Real.sqrt (Fintype.card ι) : ℝ) : ℂ) • ∑ i : ι, ψ i ⊗ₜ[ℂ] φ i :=
  rfl

private lemma inner_sum_orthonormalBasis_tmul_self [Fintype ι]
    (ψ φ : OrthonormalBasis ι ℂ H) :
    ⟪∑ i : ι, ψ i ⊗ₜ[ℂ] φ i, ∑ j : ι, ψ j ⊗ₜ[ℂ] φ j⟫_ℂ = (Fintype.card ι : ℂ) := by
  classical
  rw [sum_inner]
  have hterm : ∀ i : ι, ⟪ψ i ⊗ₜ[ℂ] φ i, ∑ j : ι, ψ j ⊗ₜ[ℂ] φ j⟫_ℂ = (1 : ℂ) := by
    intro i
    rw [inner_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [TensorProduct.inner_tmul, ψ.inner_eq_one, φ.inner_eq_one, mul_one]
    · intro j _ hij
      rw [TensorProduct.inner_tmul, ψ.inner_eq_zero hij.symm, zero_mul]
  simp [hterm]

private lemma norm_sum_orthonormalBasis_tmul [Fintype ι]
    (ψ φ : OrthonormalBasis ι ℂ H) :
    ‖∑ i : ι, ψ i ⊗ₜ[ℂ] φ i‖ = Real.sqrt (Fintype.card ι) := by
  have hsq : ‖∑ i : ι, ψ i ⊗ₜ[ℂ] φ i‖ ^ 2 = (Fintype.card ι : ℝ) := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_sum_orthonormalBasis_tmul_self]
    simp
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- For any nonempty finite index type $\iota$ and orthonormal bases $\psi, \varphi$ of $H$, the
maximally entangled state `maximallyEntangledState ψ φ` has unit norm $1$. -/
theorem norm_maximallyEntangledState [Fintype ι] [Nonempty ι]
    (ψ φ : OrthonormalBasis ι ℂ H) :
    ‖maximallyEntangledState ψ φ‖ = 1 := by
  rw [maximallyEntangledState_def, norm_smul, norm_sum_orthonormalBasis_tmul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpos : 0 < Real.sqrt (Fintype.card ι) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  exact one_div_mul_cancel hpos.ne'

/-- For any nonempty finite index type $\iota$ and orthonormal bases $\psi, \varphi$ of $H$,
`maximallyEntangledState ψ φ` is a normalized quantum state (`IsNormalizedState`). -/
theorem isNormalizedState_maximallyEntangledState [Fintype ι] [Nonempty ι]
    (ψ φ : OrthonormalBasis ι ℂ H) :
    IsNormalizedState (maximallyEntangledState ψ φ) :=
  (isNormalizedState_iff _).mpr (norm_maximallyEntangledState ψ φ)

/-- Inner product of a product basis vector $\psi_a \otimes \varphi_b$ with
`maximallyEntangledState ψ φ`: equals $\frac{1}{\sqrt{|\iota|}}$ when $a = b$ and $0$ when
$a \ne b$. -/
lemma inner_tmul_maximallyEntangledState [Fintype ι] [DecidableEq ι]
    (ψ φ : OrthonormalBasis ι ℂ H) (a b : ι) :
    ⟪ψ a ⊗ₜ[ℂ] φ b, maximallyEntangledState ψ φ⟫_ℂ =
      if a = b then ((1 / Real.sqrt (Fintype.card ι) : ℝ) : ℂ) else 0 := by
  rw [maximallyEntangledState_def, inner_smul_right, inner_sum]
  have hsum : (∑ i : ι, ⟪ψ a ⊗ₜ[ℂ] φ b, ψ i ⊗ₜ[ℂ] φ i⟫_ℂ) = if a = b then 1 else 0 := by
    split_ifs with hab
    · subst hab
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
      · rw [TensorProduct.inner_tmul, ψ.inner_eq_one, φ.inner_eq_one, mul_one]
      · intro i _ hia
        rw [TensorProduct.inner_tmul, ψ.inner_eq_zero hia.symm, zero_mul]
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [TensorProduct.inner_tmul]
      by_cases hai : a = i
      · subst hai
        rw [φ.inner_eq_zero (Ne.symm hab), mul_zero]
      · rw [ψ.inner_eq_zero hai, zero_mul]
  rw [hsum]
  split_ifs <;> simp

/-- **Basis-Independence of the Anti-Unitary Schmidt Sum**: for any anti-unitary equivalence
$U : H \simeq_{\mathbb{C}}^\star H$ and any two orthonormal bases $\{\varphi_{1,i}\}$ and
$\{\varphi_{2,j}\}$ of $H$ indexed by $\iota$,
$\sum_{i \in \iota} U(\varphi_{1,i}) \otimes \varphi_{1,i} =
\sum_{j \in \iota} U(\varphi_{2,j}) \otimes \varphi_{2,j}$. -/
theorem sum_antiUnitary_tmul_eq_of_orthonormalBasis [Fintype ι]
    (U : H ≃ₗᵢ⋆[ℂ] H) (φ₁ φ₂ : OrthonormalBasis ι ℂ H) :
    ∑ i : ι, U (φ₁ i) ⊗ₜ[ℂ] φ₁ i = ∑ j : ι, U (φ₂ j) ⊗ₜ[ℂ] φ₂ j := by
  classical
  have hexp : ∀ i : ι,
      U (φ₁ i) ⊗ₜ[ℂ] φ₁ i =
        ∑ k : ι, ∑ j : ι,
          (⟪φ₂ j, φ₁ i⟫_ℂ * ⟪φ₁ i, φ₂ k⟫_ℂ) • (U (φ₂ k) ⊗ₜ[ℂ] φ₂ j) := by
    intro i
    have h1 : φ₁ i = ∑ j : ι, ⟪φ₂ j, φ₁ i⟫_ℂ • φ₂ j := (φ₂.sum_repr' (φ₁ i)).symm
    have h2 : U (φ₁ i) = ∑ k : ι, ⟪φ₁ i, φ₂ k⟫_ℂ • U (φ₂ k) := by
      conv_lhs => rw [h1, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smulₛₗ, inner_conj_symm]
    rw [congrArg₂ (· ⊗ₜ[ℂ] ·) h2 h1, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_comm]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j ↦ (⟪φ₂ j, φ₁ i⟫_ℂ * ⟪φ₁ i, φ₂ _⟫_ℂ) • (U (φ₂ _) ⊗ₜ[ℂ] φ₂ j))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinner : ∀ k : ι,
      (∑ i : ι, (⟪φ₂ j, φ₁ i⟫_ℂ * ⟪φ₁ i, φ₂ k⟫_ℂ) • (U (φ₂ k) ⊗ₜ[ℂ] φ₂ j)) =
        (if j = k then (1 : ℂ) else 0) • (U (φ₂ k) ⊗ₜ[ℂ] φ₂ j) := by
    intro k
    rw [← Finset.sum_smul, φ₁.sum_inner_mul_inner (φ₂ j) (φ₂ k), φ₂.inner_eq_ite j k]
  simp_rw [hinner]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp
  · intro k _ hkj
    simp [Ne.symm hkj]

/-- Representation of `maximallyEntangledState ψ φ` in terms of the canonical anti-unitary
equivalence $U = U_{\varphi, \psi}$:
$\Psi_{\psi, \varphi} = \frac{1}{\sqrt{|\iota|}} \sum_{i \in \iota} U(\varphi_i) \otimes
\varphi_i$. -/
theorem maximallyEntangledState_eq_antiUnitary [Fintype ι]
    (ψ φ : OrthonormalBasis ι ℂ H) :
    maximallyEntangledState ψ φ =
      ((1 / Real.sqrt (Fintype.card ι) : ℝ) : ℂ) •
        ∑ i : ι, (antiUnitaryOfBases φ ψ) (φ i) ⊗ₜ[ℂ] φ i := by
  rw [maximallyEntangledState_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [antiUnitaryOfBases_apply]

private lemma antiUnitaryConj_rTensor_sum_antiUnitary_tmul [Fintype ι] [FiniteDimensional ℂ H]
    (U : H ≃ₗᵢ⋆[ℂ] H) (φ : OrthonormalBasis ι ℂ H) {O : H →ₗ[ℂ] H} (hO : O.IsSymmetric) :
    ((antiUnitaryConj U O).rTensor H) (∑ i : ι, U (φ i) ⊗ₜ[ℂ] φ i) =
      (O.lTensor H) (∑ i : ι, U (φ i) ⊗ₜ[ℂ] φ i) := by
  let n := Module.finrank ℂ H
  let e : OrthonormalBasis (Fin n) ℂ H := hO.eigenvectorBasis rfl
  have hcard : Module.finrank ℂ H = Fintype.card ι :=
    Module.finrank_eq_card_basis φ.toBasis
  let σ : Fin n ≃ ι := (finCongr hcard).trans (Fintype.equivFin ι).symm
  let e' : OrthonormalBasis ι ℂ H := e.reindex σ
  rw [sum_antiUnitary_tmul_eq_of_orthonormalBasis U φ e', map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heig : O (e' j) = (hO.eigenvalues rfl (σ.symm j) : ℂ) • e' j := by
    simp [e', OrthonormalBasis.reindex_apply, e]
  rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    antiUnitaryConj_eigenvector U heig, heig, TensorProduct.smul_tmul]

/-- **Exact Bipartite Correlation Identity**: for any symmetric (self-adjoint) linear operator
$O : H \to_{\mathbb{C}} H$ on a finite-dimensional complex Hilbert space $H$,
$((U O U^{-1}) \otimes \mathrm{id}_H)\Psi_{\psi, \varphi} =
(\mathrm{id}_H \otimes O)\Psi_{\psi, \varphi}$ where $U = U_{\varphi, \psi}$. -/
theorem antiUnitaryConj_rTensor_maximallyEntangledState [Fintype ι]
    [FiniteDimensional ℂ H] (ψ φ : OrthonormalBasis ι ℂ H) {O : H →ₗ[ℂ] H}
    (hO : O.IsSymmetric) :
    ((antiUnitaryConj (antiUnitaryOfBases φ ψ) O).rTensor H) (maximallyEntangledState ψ φ) =
      (O.lTensor H) (maximallyEntangledState ψ φ) := by
  rw [maximallyEntangledState_eq_antiUnitary ψ φ, map_smul, map_smul,
    antiUnitaryConj_rTensor_sum_antiUnitary_tmul (antiUnitaryOfBases φ ψ) φ hO]

/-- **Symmetric Bipartite Correlation Identity**: for any symmetric (self-adjoint) linear operator
$O : H \to_{\mathbb{C}} H$ on a finite-dimensional complex Hilbert space $H$,
$(O \otimes \mathrm{id}_H)\Psi_{\psi, \varphi} =
(\mathrm{id}_H \otimes (U^{-1} O U))\Psi_{\psi, \varphi}$ where $U = U_{\varphi, \psi}$. -/
theorem rTensor_maximallyEntangledState_eq_antiUnitaryConj_symm [Fintype ι]
    [FiniteDimensional ℂ H] (ψ φ : OrthonormalBasis ι ℂ H) {O : H →ₗ[ℂ] H}
    (hO : O.IsSymmetric) :
    (O.rTensor H) (maximallyEntangledState ψ φ) =
      ((antiUnitaryConj (antiUnitaryOfBases φ ψ).symm O).lTensor H)
        (maximallyEntangledState ψ φ) := by
  have hsymm : (antiUnitaryConj (antiUnitaryOfBases φ ψ).symm O).IsSymmetric :=
    isSymmetric_antiUnitaryConj hO (antiUnitaryOfBases φ ψ).symm
  have hcorr := antiUnitaryConj_rTensor_maximallyEntangledState ψ φ hsymm
  rwa [antiUnitaryConj_antiUnitaryConj_symm] at hcorr

/-- Difference form of the exact correlation identity:
$((U O U^{-1}) \otimes \mathrm{id}_H - \mathrm{id}_H \otimes O)\Psi_{\psi, \varphi} = 0$. -/
lemma sub_rTensor_lTensor_maximallyEntangledState_eq_zero [Fintype ι]
    [FiniteDimensional ℂ H] (ψ φ : OrthonormalBasis ι ℂ H) {O : H →ₗ[ℂ] H}
    (hO : O.IsSymmetric) :
    ((antiUnitaryConj (antiUnitaryOfBases φ ψ) O).rTensor H - O.lTensor H)
      (maximallyEntangledState ψ φ) = 0 := by
  rw [LinearMap.sub_apply, antiUnitaryConj_rTensor_maximallyEntangledState ψ φ hO, sub_self]

/-- Difference form of the symmetric correlation identity:
$(O \otimes \mathrm{id}_H - \mathrm{id}_H \otimes (U^{-1} O U))\Psi_{\psi, \varphi} = 0$. -/
lemma rTensor_sub_lTensor_antiUnitaryConj_symm_maximallyEntangledState_eq_zero
    [Fintype ι] [FiniteDimensional ℂ H]
    (ψ φ : OrthonormalBasis ι ℂ H) {O : H →ₗ[ℂ] H} (hO : O.IsSymmetric) :
    (O.rTensor H - (antiUnitaryConj (antiUnitaryOfBases φ ψ).symm O).lTensor H)
      (maximallyEntangledState ψ φ) = 0 := by
  rw [LinearMap.sub_apply, rTensor_maximallyEntangledState_eq_antiUnitaryConj_symm ψ φ hO,
    sub_self]

/-- A bipartite vector $\Psi \in H \otimes_{\mathbb{C}} H$ is *maximally entangled* if there
exist $N \in \mathbb{N}$ and orthonormal bases $\{\psi_i\}_{i \in \mathrm{Fin}\,N}$ and
$\{\varphi_i\}_{i \in \mathrm{Fin}\,N}$ of $H$ such that $\Psi = \Psi_{\psi, \varphi}$. -/
@[expose] def IsMaximallyEntangled (Ψ : H ⊗[ℂ] H) : Prop :=
  ∃ (N : ℕ) (ψ φ : OrthonormalBasis (Fin N) ℂ H), Ψ = maximallyEntangledState ψ φ

/-- Definitional equality characterizing `IsMaximallyEntangled Ψ`. -/
lemma isMaximallyEntangled_def (Ψ : H ⊗[ℂ] H) :
    IsMaximallyEntangled Ψ =
      ∃ (N : ℕ) (ψ φ : OrthonormalBasis (Fin N) ℂ H), Ψ = maximallyEntangledState ψ φ :=
  rfl

/-- Unfolding characterization of `IsMaximallyEntangled Ψ`. -/
@[grind =]
lemma isMaximallyEntangled_iff (Ψ : H ⊗[ℂ] H) :
    IsMaximallyEntangled Ψ ↔
      ∃ (N : ℕ) (ψ φ : OrthonormalBasis (Fin N) ℂ H), Ψ = maximallyEntangledState ψ φ :=
  Iff.rfl

/-- For any finite index type $\iota$ and orthonormal bases $\psi, \varphi$ of $H$ indexed by
$\iota$, the state `maximallyEntangledState ψ φ` satisfies `IsMaximallyEntangled`. -/
theorem isMaximallyEntangled_maximallyEntangledState [Fintype ι]
    (ψ φ : OrthonormalBasis ι ℂ H) :
    IsMaximallyEntangled (maximallyEntangledState ψ φ) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨Fintype.card ι, ψ.reindex e, φ.reindex e, ?_⟩
  rw [maximallyEntangledState_def, maximallyEntangledState_def, Fintype.card_fin]
  congr 1
  refine (Fintype.sum_equiv e.symm _ _ fun i ↦ ?_).symm
  simp [OrthonormalBasis.reindex_apply]

/-- On any nontrivial Hilbert space $H$, every maximally entangled state has unit norm $1$. -/
theorem IsMaximallyEntangled.norm_eq_one [Nontrivial H] {Ψ : H ⊗[ℂ] H}
    (hΨ : IsMaximallyEntangled Ψ) : ‖Ψ‖ = 1 := by
  obtain ⟨N, ψ, φ, rfl⟩ := hΨ
  have hN : 0 < N := Nat.pos_of_ne_zero fun hN0 ↦ by
    subst hN0
    obtain ⟨x, y, hxy⟩ := exists_pair_ne H
    exact hxy (ψ.repr.injective (by ext i; exact Fin.elim0 i))
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact norm_maximallyEntangledState ψ φ

/-- On any nontrivial Hilbert space $H$, every maximally entangled state is a normalized quantum
state (`IsNormalizedState`). -/
theorem IsMaximallyEntangled.isNormalizedState [Nontrivial H] {Ψ : H ⊗[ℂ] H}
    (hΨ : IsMaximallyEntangled Ψ) : IsNormalizedState Ψ :=
  (isNormalizedState_iff _).mpr hΨ.norm_eq_one

/-- Anti-unitary Schmidt representation of a maximally entangled state: on a finite-dimensional
Hilbert space $H$ of dimension $N > 0$, any maximally entangled state $\Psi$ can be written as
$\frac{1}{\sqrt{N}} \sum_{i : \mathrm{Fin}\,N} U(\varphi_i) \otimes \varphi_i$ for an anti-unitary
equivalence $U : H \simeq_{\mathbb{C}}^\star H$ and an orthonormal basis $\varphi$. -/
theorem IsMaximallyEntangled.exists_antiUnitary
    {Ψ : H ⊗[ℂ] H} (hΨ : IsMaximallyEntangled Ψ) (hdim : 0 < Module.finrank ℂ H) :
    ∃ (N : ℕ) (_ : 0 < N) (U : H ≃ₗᵢ⋆[ℂ] H) (φ : OrthonormalBasis (Fin N) ℂ H),
      Ψ = ((1 / Real.sqrt N : ℝ) : ℂ) • ∑ i : Fin N, U (φ i) ⊗ₜ[ℂ] φ i := by
  obtain ⟨N, ψ, φ, rfl⟩ := hΨ
  have hN : 0 < N := by
    rwa [Module.finrank_eq_card_basis φ.toBasis, Fintype.card_fin] at hdim
  refine ⟨N, hN, antiUnitaryOfBases φ ψ, φ, ?_⟩
  simpa [Fintype.card_fin] using maximallyEntangledState_eq_antiUnitary ψ φ

/-- **Existence of Perfectly Correlated Self-Adjoint Observables**: for any maximally entangled
state $\Psi \in H \otimes_{\mathbb{C}} H$ on a finite-dimensional complex Hilbert space $H$ and
any symmetric (self-adjoint) operator $O : H \to_{\mathbb{C}} H$, there exist symmetric operators
$\widetilde{O}, \widehat{O} : H \to_{\mathbb{C}} H$ satisfying
$(O \otimes \mathrm{id}_H - \mathrm{id}_H \otimes \widetilde{O})\Psi = 0$ and
$(\widehat{O} \otimes \mathrm{id}_H - \mathrm{id}_H \otimes O)\Psi = 0$. -/
theorem IsMaximallyEntangled.exists_selfAdjoint_correlated [FiniteDimensional ℂ H]
    {Ψ : H ⊗[ℂ] H} (hΨ : IsMaximallyEntangled Ψ) {O : H →ₗ[ℂ] H} (hO : O.IsSymmetric) :
    ∃ Otilde Ohat : H →ₗ[ℂ] H, Otilde.IsSymmetric ∧ Ohat.IsSymmetric ∧
      (O.rTensor H - Otilde.lTensor H) Ψ = 0 ∧
      (Ohat.rTensor H - O.lTensor H) Ψ = 0 := by
  obtain ⟨N, ψ, φ, rfl⟩ := hΨ
  let U := antiUnitaryOfBases φ ψ
  exact ⟨antiUnitaryConj U.symm O, antiUnitaryConj U O,
    isSymmetric_antiUnitaryConj hO U.symm, isSymmetric_antiUnitaryConj hO U,
    rTensor_sub_lTensor_antiUnitaryConj_symm_maximallyEntangledState_eq_zero ψ φ hO,
    sub_rTensor_lTensor_maximallyEntangledState_eq_zero ψ φ hO⟩

/-- Right-factor correlated self-adjoint observable: for any maximally entangled state $\Psi$ and
symmetric $O$, there exists a symmetric $\widetilde{O}$ with
$(O \otimes \mathrm{id}_H - \mathrm{id}_H \otimes \widetilde{O})\Psi = 0$. -/
theorem IsMaximallyEntangled.exists_selfAdjoint_correlated_right [FiniteDimensional ℂ H]
    {Ψ : H ⊗[ℂ] H} (hΨ : IsMaximallyEntangled Ψ) {O : H →ₗ[ℂ] H} (hO : O.IsSymmetric) :
    ∃ Otilde : H →ₗ[ℂ] H, Otilde.IsSymmetric ∧ (O.rTensor H - Otilde.lTensor H) Ψ = 0 := by
  obtain ⟨Otilde, _, hOtilde, _, hright, _⟩ := hΨ.exists_selfAdjoint_correlated hO
  exact ⟨Otilde, hOtilde, hright⟩

/-- Left-factor correlated self-adjoint observable: for any maximally entangled state $\Psi$ and
symmetric $O$, there exists a symmetric $\widehat{O}$ with
$(\widehat{O} \otimes \mathrm{id}_H - \mathrm{id}_H \otimes O)\Psi = 0$. -/
theorem IsMaximallyEntangled.exists_selfAdjoint_correlated_left [FiniteDimensional ℂ H]
    {Ψ : H ⊗[ℂ] H} (hΨ : IsMaximallyEntangled Ψ) {O : H →ₗ[ℂ] H} (hO : O.IsSymmetric) :
    ∃ Ohat : H →ₗ[ℂ] H, Ohat.IsSymmetric ∧ (Ohat.rTensor H - O.lTensor H) Ψ = 0 := by
  obtain ⟨_, Ohat, _, hOhat, _, hleft⟩ := hΨ.exists_selfAdjoint_correlated hO
  exact ⟨Ohat, hOhat, hleft⟩

/-- Local isometric equivalences preserve maximal entanglement: if
$\Psi \in H \otimes_{\mathbb{C}} H$ is maximally entangled and $f : H \simeq_{\mathbb{C}} H'$ is
a linear isometric equivalence, then $(f \otimes f)(\Psi)$ is maximally entangled. -/
theorem IsMaximallyEntangled.map {H' : Type*}
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    {Ψ : H ⊗[ℂ] H} (hΨ : IsMaximallyEntangled Ψ) (f : H ≃ₗᵢ[ℂ] H') :
    IsMaximallyEntangled (TensorProduct.congrIsometry f f Ψ) := by
  obtain ⟨N, ψ, φ, rfl⟩ := hΨ
  refine ⟨N, ψ.map f, φ.map f, ?_⟩
  rw [maximallyEntangledState_def, maximallyEntangledState_def, map_smul, map_sum]
  rfl

/-- Linear-map version of local isometric invariance of maximal entanglement. -/
theorem IsMaximallyEntangled.map_linearMap {H' : Type*}
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    {Ψ : H ⊗[ℂ] H} (hΨ : IsMaximallyEntangled Ψ) (f : H ≃ₗᵢ[ℂ] H') :
    IsMaximallyEntangled (TensorProduct.map f.toLinearMap f.toLinearMap Ψ) :=
  hΨ.map f

/-- Canonical fourfold tensor-product exchange isometry
$(H_1 \otimes_{\mathbb{C}} H_1) \otimes_{\mathbb{C}} (H_2 \otimes_{\mathbb{C}} H_2)
\simeq_{\mathbb{C}}
(H_1 \otimes_{\mathbb{C}} H_2) \otimes_{\mathbb{C}} (H_1 \otimes_{\mathbb{C}} H_2)$
mapping $(a \otimes b) \otimes (c \otimes d) \mapsto (a \otimes c) \otimes (b \otimes d)$. -/
@[expose] def tensorSwapIsometry (H₁ H₂ : Type*)
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] :
    (H₁ ⊗[ℂ] H₁) ⊗[ℂ] (H₂ ⊗[ℂ] H₂) ≃ₗᵢ[ℂ] (H₁ ⊗[ℂ] H₂) ⊗[ℂ] (H₁ ⊗[ℂ] H₂) :=
  (TensorProduct.tensorTensorTensorComm ℂ H₁ H₁ H₂ H₂).isometryOfInner fun x y ↦ by
    have htmul (a b : H₁) (c d : H₂) :
        ⟪TensorProduct.tensorTensorTensorComm ℂ H₁ H₁ H₂ H₂ ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] d)),
            TensorProduct.tensorTensorTensorComm ℂ H₁ H₁ H₂ H₂ y⟫_ℂ =
          ⟪(a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] d), y⟫_ℂ := by
      induction y using TensorProduct.inductionOn with
      | tmul y₁ y₂ =>
        induction y₁ using TensorProduct.inductionOn with
        | tmul a' b' =>
          induction y₂ using TensorProduct.inductionOn with
          | tmul c' d' =>
            simp only [TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.inner_tmul]
            ring
          | add c₁' c₂' hc₁' hc₂' =>
            simp only [TensorProduct.tmul_add, map_add, inner_add_right, hc₁', hc₂']
        | add a₁' a₂' ha₁' ha₂' =>
          simp only [TensorProduct.add_tmul, map_add, inner_add_right, ha₁', ha₂']
      | add y₁ y₂ hy₁ hy₂ => simp only [map_add, inner_add_right, hy₁, hy₂]
    induction x using TensorProduct.inductionOn with
    | tmul x₁ x₂ =>
      induction x₁ using TensorProduct.inductionOn with
      | tmul a b =>
        induction x₂ using TensorProduct.inductionOn with
        | tmul c d => exact htmul a b c d
        | add c₁ c₂ hc₁ hc₂ =>
          simp only [TensorProduct.tmul_add, map_add, inner_add_left, hc₁, hc₂]
      | add a₁ a₂ ha₁ ha₂ =>
        simp only [TensorProduct.add_tmul, map_add, inner_add_left, ha₁, ha₂]
    | add x₁ x₂ hx₁ hx₂ => simp only [map_add, inner_add_left, hx₁, hx₂]

/-- Underlying linear equivalence of `tensorSwapIsometry H₁ H₂`. -/
lemma tensorSwapIsometry_def (H₁ H₂ : Type*)
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] :
    (tensorSwapIsometry H₁ H₂).toLinearEquiv =
      TensorProduct.tensorTensorTensorComm ℂ H₁ H₁ H₂ H₂ :=
  rfl

/-- Evaluation of `tensorSwapIsometry H₁ H₂` on pure tensors:
`(a ⊗ₜ b) ⊗ₜ (c ⊗ₜ d) ↦ (a ⊗ₜ c) ⊗ₜ (b ⊗ₜ d)`. -/
@[simp, grind =]
lemma tensorSwapIsometry_tmul {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (a b : H₁) (c d : H₂) :
    tensorSwapIsometry H₁ H₂ ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] d)) =
      (a ⊗ₜ[ℂ] c) ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] d) :=
  rfl

/-- Evaluation of `(tensorSwapIsometry H₁ H₂).symm` on pure tensors:
`(a ⊗ₜ c) ⊗ₜ (b ⊗ₜ d) ↦ (a ⊗ₜ b) ⊗ₜ (c ⊗ₜ d)`. -/
@[simp, grind =]
lemma tensorSwapIsometry_symm_tmul {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (a b : H₁) (c d : H₂) :
    (tensorSwapIsometry H₁ H₂).symm ((a ⊗ₜ[ℂ] c) ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] d)) =
      (a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] d) :=
  rfl

/-- **Tensor-Product Closure of Maximally Entangled States**: if
$\Psi_1 \in H_1 \otimes_{\mathbb{C}} H_1$ and $\Psi_2 \in H_2 \otimes_{\mathbb{C}} H_2$ are
maximally entangled, then the image of $\Psi_1 \otimes \Psi_2$ under `tensorSwapIsometry H₁ H₂` is
maximally entangled in $(H_1 \otimes_{\mathbb{C}} H_2) \otimes_{\mathbb{C}}
(H_1 \otimes_{\mathbb{C}} H_2)$. -/
theorem IsMaximallyEntangled.tensor {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {Ψ₁ : H₁ ⊗[ℂ] H₁} {Ψ₂ : H₂ ⊗[ℂ] H₂}
    (hΨ₁ : IsMaximallyEntangled Ψ₁) (hΨ₂ : IsMaximallyEntangled Ψ₂) :
    IsMaximallyEntangled (tensorSwapIsometry H₁ H₂ (Ψ₁ ⊗ₜ[ℂ] Ψ₂)) := by
  obtain ⟨N₁, ψ₁, φ₁, rfl⟩ := hΨ₁
  obtain ⟨N₂, ψ₂, φ₂, rfl⟩ := hΨ₂
  let ψ : OrthonormalBasis (Fin (N₁ * N₂)) ℂ (H₁ ⊗[ℂ] H₂) :=
    (ψ₁.tensorProduct ψ₂).reindex finProdFinEquiv
  let φ : OrthonormalBasis (Fin (N₁ * N₂)) ℂ (H₁ ⊗[ℂ] H₂) :=
    (φ₁.tensorProduct φ₂).reindex finProdFinEquiv
  refine ⟨N₁ * N₂, ψ, φ, ?_⟩
  simp only [maximallyEntangledState_def, Fintype.card_fin]
  rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, map_smul]
  have hscalar : ((1 / Real.sqrt N₁ : ℝ) : ℂ) * ((1 / Real.sqrt N₂ : ℝ) : ℂ) =
      ((1 / Real.sqrt ((N₁ * N₂ : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, ← Real.sqrt_mul (Nat.cast_nonneg N₁),
      ← Nat.cast_mul]
  rw [hscalar]
  congr 1
  rw [TensorProduct.sum_tmul]
  simp_rw [TensorProduct.tmul_sum, map_sum, tensorSwapIsometry_tmul]
  have hsum : (∑ k : Fin (N₁ * N₂), ψ k ⊗ₜ[ℂ] φ k) =
      ∑ p : Fin N₁ × Fin N₂, (ψ₁ p.1 ⊗ₜ[ℂ] ψ₂ p.2) ⊗ₜ[ℂ] (φ₁ p.1 ⊗ₜ[ℂ] φ₂ p.2) := by
    refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k ↦ ?_
    simp [ψ, φ, OrthonormalBasis.reindex_apply]
  rw [hsum, Fintype.sum_prod_type]

end MaximallyEntangledStates

section ConcreteWitnesses

/-- Concrete positive witness of a maximally entangled state on `EuclideanSpace ℂ (Fin 2)`:
the canonical two-qubit Bell state $\Phi^+ = \frac{1}{\sqrt{2}}(|00\rangle + |11\rangle)$. -/
theorem exists_isMaximallyEntangled_fin_two :
    ∃ Ψ : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2), IsMaximallyEntangled Ψ :=
  ⟨maximallyEntangledState (EuclideanSpace.basisFun (Fin 2) ℂ)
      (EuclideanSpace.basisFun (Fin 2) ℂ),
    isMaximallyEntangled_maximallyEntangledState
      (EuclideanSpace.basisFun (Fin 2) ℂ) (EuclideanSpace.basisFun (Fin 2) ℂ)⟩

/-- On any nontrivial complex Hilbert space $H$, the zero tensor $0 \in H \otimes_{\mathbb{C}} H$
is not maximally entangled. -/
theorem not_isMaximallyEntangled_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H] :
    ¬ IsMaximallyEntangled (0 : H ⊗[ℂ] H) := by
  intro h0
  have hnorm := h0.norm_eq_one
  rw [norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- On any complex Hilbert space $H$ of dimension at least $2$, every pure product tensor
$u \otimes v \in H \otimes_{\mathbb{C}} H$ fails to be maximally entangled. -/
theorem not_isMaximallyEntangled_tmul {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hdim : 2 ≤ Module.finrank ℂ H) (u v : H) :
    ¬ IsMaximallyEntangled (u ⊗ₜ[ℂ] v) := by
  intro huv
  obtain ⟨N, ψ, φ, hEq⟩ := huv
  have hN : N = Module.finrank ℂ H := by
    rw [Module.finrank_eq_card_basis φ.toBasis, Fintype.card_fin]
  have hN2 : 2 ≤ N := hN ▸ hdim
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hcoeff_ne_zero : ((1 / Real.sqrt N : ℝ) : ℂ) ≠ 0 := by
    have hpos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    exact Complex.ofReal_ne_zero.mpr (one_div_ne_zero hpos.ne')
  have hdiag : ∀ k : Fin N, ⟪ψ k, u⟫_ℂ * ⟪φ k, v⟫_ℂ = 0 → False := by
    intro k hk
    have hkk := congrArg (fun z ↦ ⟪ψ k ⊗ₜ[ℂ] φ k, z⟫_ℂ) hEq
    rw [TensorProduct.inner_tmul, hk, inner_tmul_maximallyEntangledState, Fintype.card_fin] at hkk
    simp only [↓reduceIte] at hkk
    exact hcoeff_ne_zero hkk.symm
  have h01 : ⟪ψ i₀, u⟫_ℂ * ⟪φ i₁, v⟫_ℂ = 0 := by
    have h1 := congrArg (fun z ↦ ⟪ψ i₀ ⊗ₜ[ℂ] φ i₁, z⟫_ℂ) hEq
    rw [TensorProduct.inner_tmul, inner_tmul_maximallyEntangledState, Fintype.card_fin] at h1
    simpa [hi₀₁] using h1
  rcases mul_eq_zero.mp h01 with hleft | hright
  · exact hdiag i₀ (by rw [hleft, zero_mul])
  · exact hdiag i₁ (by rw [hright, mul_zero])

/-- Concrete negative witness of a normalized separable state in
`EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)` that is not maximally entangled. -/
theorem exists_not_isMaximallyEntangled_fin_two :
    ∃ Ψ : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2), ¬ IsMaximallyEntangled Ψ := by
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  refine ⟨e 0 ⊗ₜ[ℂ] e 0, not_isMaximallyEntangled_tmul ?_ (e 0) (e 0)⟩
  simp

end ConcreteWitnesses

end

end QuantumInformation
