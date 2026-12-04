/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.CompactUnitaryTrace
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact Automorphic Trace Formula: $K$-Fixed Projections, Reproducing Kernels, and Orbital Sums

This module develops four unconditional operator-theoretic, spectral-geometric, and group-theoretic
pillars underlying Selberg's trace formula and Godement's admissibility theorem on compact
automorphic quotients $\Gamma \backslash G$ under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Unitary $K$-Fixed Orthogonal Projection and Finite-Subgroup Averaging (`compactFixedProj`)**:
   for any continuous representation $\pi$ of a group $G$ on a complex Hilbert space $H$ and any
   finite subgroup $K \le G$, the normalized $K$-averaging operator
   `compactFixedProj π K = |K|⁻¹ • ∑ k : K, π k.1` is left- and right-$K$-invariant, idempotent,
   self-adjoint whenever $\pi$ is unitary on a complete Hilbert space, contractive of operator norm
   at most $1$ (and equal to $1$ whenever a nonzero $K$-fixed vector exists), and has exact range
   $H^K = \{v \in H \mid \forall k \in K, \, \pi(k) v = v\}$ with orthogonal complement $\ker P_K$.
2. **Mercer–Selberg Finite-Rank $L^2(\mu)$ Kernel Trace Identity and Godement–Bergman Multiplicity
   Bound (`finiteRankKernel`, `gramMatrixL2`, `quotientReproducing`)**: over any measure space
   $(X, \mu)$, the finite-rank integral kernel $K_{\varphi, \psi}(x, y) = \sum_{j = 0}^{N - 1}
   \varphi_j(x) \overline{\psi_j(y)}$ of $L^2(\mu)$ functions integrates along the diagonal to
   $\mathrm{tr}(\mathrm{gramMatrixL2}\,\mu\,\varphi\,\psi)$ and composes by matrix multiplication
   against `gramMatrixL2`. Specializing to `extendIsometryToQuotientL2` and orthonormal families in
   $L^2(\Gamma \backslash G, \mu_U)$, Godement's reproducing-vector argument proves the pointwise
   Bergman bound $\sum_{j = 0}^{N - 1} \|\iota(w_j)(g)\|^2 \le B^2$ and finite-multiplicity bound
   $N \cdot C \le B^2 \, \mu_U(\Gamma \backslash G)$ whenever $\|\iota(u)(g)\| \le B \|u\|$.
3. **Selberg Conjugacy-Centralizer Orbital Regrouping (`selbergConjugacy`)**: orbit-stabilizer and
   centralizer cardinality identities $|[\gamma_0]| \cdot |Z_G(\gamma_0)| = |G|$, fiberwise and
   class-function regrouping over `ConjClasses G` and over finite conjugacy-invariant slices in
   arbitrary discrete groups $\Gamma$, conjugation invariance of normalized Haar orbital integrals
   on compact Hausdorff groups, and geometric diagonal trace regrouping into orbital integrals.
4. **Tight Realizations and Hypothesis-Sharpness Counterexamples**: tightness of Godement's
   reproducing and multiplicity bounds on finite groups, on $S^1 = \mathbb{R} / \mathbb{Z}$ via
   orthonormal Fourier modes, and on rank-one definite unitary quotients
   $\mathrm{U}(J)(E) \backslash \mathrm{U}(J)(\mathbb{A}_{E^+})$, paired with counterexamples when
   unitarity, finite quotient volume ($\mu_U(\mathrm{univ}) = \infty$), or orthonormality is
   dropped.

## Main definitions
- `compactFixedProj`, `finiteRankKernel`, `gramMatrixL2`, `selbergConjugacyClassLift`,
  `selbergConjugacyOrbitalIntegral`.

## Main results
- `compactFixedProj_idempotent`, `compactFixedProj_isSelfAdjoint`, `mem_range_compactFixedProj_iff`,
  `norm_compactFixedProj_le_one`, `compactFixedProj_pythagoras`.
- `finiteRankKernel_integral_diag_eq_trace_gramMatrixL2`, `finiteRankKernel_convolution_eq`,
  `quotientReproducing_gramMatrixL2_extendIsometry`,
  `quotientReproducing_integral_sum_leftCosetEval_norm_sq`,
  `quotientReproducing_pointwise_sum_norm_sq_le`,
  `quotientReproducing_multiplicity_mul_le_sq_mul_measureReal`.
- `selbergConjugacy_orbit_stabilizer_card`, `selbergConjugacy_sum_eq_sum_conjClasses`,
  `selbergConjugacy_sum_eq_card_div_stabilizer`, `selbergConjugacy_finset_sum_eq_sum_conjClasses`,
  `selbergConjugacy_integral_sum_diag_eq_orbital_sum`.
- `quotientReproducing_circle_fourier_tight`, `quotientReproducing_rankOneUnitary_mul_le_sq`,
  `quotientReproducing_infinite_measure_unbounded_orthonormal`,
  `quotientReproducing_not_orthonormal_unbounded`, `compactFixedProj_nonunitary_norm_gt_one`.

## References
- A. Selberg (1956), *Harmonic analysis and discontinuous groups in weakly symmetric Riemannian
  spaces with applications to Dirichlet series*, J. Indian Math. Soc. (N.S.) **20**, 47–87
  (`MR0088511`, `Zbl 0072.08201`).
- R. Godement (1963), *Domaines fondamentaux des groupes arithmétiques*, Séminaire Bourbaki **8**
  (1962/63), Exp. No. 257, 201–225 (`MR0170974`, `Zbl 0136.32903`).
- J. Arthur and L. Clozel (1989), *Simple Algebras, Base Change, and the Advanced Theory of the
  Trace Formula*, Annals of Mathematics Studies **120**, Princeton University Press, Ch. 1
  (`ISBN 978-0-691-08517-3`, `MR1007299`, `Zbl 0682.10022`).
- J.-P. Labesse (1999), *Cohomologie, stabilisation et changement de base*, Astérisque **257**,
  Société Mathématique de France, Ch. 2 & §4.1 (`MR1687096`, `Zbl 0958.11039`).
- J.-P. Labesse (2011), *Changement de base CM et séries discrètes*, Astérisque **336**, Société
  Mathématique de France, §2.1–2.4 (`ISBN 978-2-85629-304-1`).

## Tags
Selberg trace formula, compact automorphic quotient, finite-rank integral kernel, Godement
multiplicity bound, reproducing kernel, conjugacy classes, orbital integral, unitary representation
-/

public noncomputable section

open Complex Function Matrix MeasureTheory NumberField Set TopologicalSpace
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Unitary $K$-Fixed Orthogonal Projection and Finite-Subgroup Averaging -/

section CompactFixedProjection

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Normalized finite-subgroup averaging operator
`P_K = |K|⁻¹ • ∑ k : K, π k.1 : H →L[ℂ] H` projecting onto $K$-fixed vectors. -/
def compactFixedProj (π : ContRepresentation ℂ G H) (K : Subgroup G) [Fintype K] : H →L[ℂ] H :=
  ((Fintype.card K : ℂ))⁻¹ • ∑ k : K, π k.1

private lemma card_subgroup_ne_zero_complex (K : Subgroup G) [Fintype K] :
    (Fintype.card K : ℂ) ≠ 0 := by
  have hpos : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨⟨1, K.one_mem⟩⟩
  exact Nat.cast_ne_zero.mpr hpos.ne'

/-- Pointwise evaluation of `compactFixedProj π K` on a vector `v : H`. -/
theorem compactFixedProj_apply (π : ContRepresentation ℂ G H) (K : Subgroup G) [Fintype K]
    (v : H) : compactFixedProj π K v = ((Fintype.card K : ℂ))⁻¹ • ∑ k : K, π k.1 v := by
  simp only [compactFixedProj, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply]

/-- Left $K$-invariance `(π k₀.1).comp (compactFixedProj π K) = compactFixedProj π K`. -/
theorem compactFixedProj_elem_comp (π : ContRepresentation ℂ G H) (K : Subgroup G) [Fintype K]
    (k₀ : K) : (π k₀.1).comp (compactFixedProj π K) = compactFixedProj π K := by
  rw [← ContinuousLinearMap.mul_def]
  unfold compactFixedProj
  rw [mul_smul_comm, Finset.mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft k₀) _ _ fun k ↦ ?_
  change π k₀.1 * π k.1 = π (k₀ * k).1
  rw [Subgroup.coe_mul, map_mul]

/-- Right $K$-invariance `(compactFixedProj π K).comp (π k₀.1) = compactFixedProj π K`. -/
theorem compactFixedProj_comp_elem (π : ContRepresentation ℂ G H) (K : Subgroup G) [Fintype K]
    (k₀ : K) : (compactFixedProj π K).comp (π k₀.1) = compactFixedProj π K := by
  rw [← ContinuousLinearMap.mul_def]
  unfold compactFixedProj
  rw [smul_mul_assoc, Finset.sum_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight k₀) _ _ fun k ↦ ?_
  change π k.1 * π k₀.1 = π (k * k₀).1
  rw [Subgroup.coe_mul, map_mul]

/-- Every image vector `compactFixedProj π K v` is fixed by every element of `K`. -/
theorem compactFixedProj_apply_fixed (π : ContRepresentation ℂ G H) (K : Subgroup G) [Fintype K]
    (v : H) (k₀ : K) : π k₀.1 (compactFixedProj π K v) = compactFixedProj π K v := by
  simpa only [ContinuousLinearMap.comp_apply] using
    DFunLike.congr_fun (compactFixedProj_elem_comp π K k₀) v

/-- Any $K$-fixed vector `v : H` satisfies `compactFixedProj π K v = v`. -/
theorem compactFixedProj_eq_self_of_fixed (π : ContRepresentation ℂ G H) (K : Subgroup G)
    [Fintype K] {v : H} (hv : ∀ k : K, π k.1 v = v) : compactFixedProj π K v = v := by
  rw [compactFixedProj_apply]
  have hsum : (∑ k : K, π k.1 v) = (Fintype.card K : ℂ) • v := by
    simp only [hv, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [hsum, inv_smul_smul₀ (card_subgroup_ne_zero_complex K)]

/-- **Idempotence of the $K$-Fixed Averaging Operator**: `P_K ∘ P_K = P_K`. -/
theorem compactFixedProj_idempotent (π : ContRepresentation ℂ G H) (K : Subgroup G) [Fintype K] :
    (compactFixedProj π K).comp (compactFixedProj π K) = compactFixedProj π K := by
  rw [← ContinuousLinearMap.mul_def]
  nth_rw 1 [compactFixedProj]
  rw [smul_mul_assoc, Finset.sum_mul]
  have hsum : (∑ k : K, π k.1 * compactFixedProj π K) =
      (Fintype.card K : ℂ) • compactFixedProj π K := by
    simp only [ContinuousLinearMap.mul_def, compactFixedProj_elem_comp, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [hsum, inv_smul_smul₀ (card_subgroup_ne_zero_complex K)]

/-- Symmetric inner-product identity `⟪P_K u, v⟫ = ⟪u, P_K v⟫` for unitary representations. -/
theorem compactFixedProj_inner_left {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary)
    (K : Subgroup G) [Fintype K] (u v : H) :
    ⟪compactFixedProj π K u, v⟫_ℂ = ⟪u, compactFixedProj π K v⟫_ℂ := by
  rw [compactFixedProj_apply, compactFixedProj_apply, inner_smul_left, inner_smul_right,
    sum_inner, inner_sum]
  have hconj : conj ((Fintype.card K : ℂ))⁻¹ = ((Fintype.card K : ℂ))⁻¹ := by
    rw [map_inv₀, Complex.conj_natCast]
  rw [hconj]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv K) _ _ fun k ↦ ?_
  rw [Equiv.inv_apply, Subgroup.coe_inv, hπ.inner_map_left]

/-- **Self-Adjointness of `compactFixedProj`** for unitary representations on complete complex
Hilbert spaces. -/
theorem compactFixedProj_isSelfAdjoint [CompleteSpace H] {π : ContRepresentation ℂ G H}
    (hπ : π.IsUnitary) (K : Subgroup G) [Fintype K] :
    IsSelfAdjoint (compactFixedProj π K) := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
  unfold compactFixedProj
  rw [map_smulₛₗ, map_sum]
  have hstar : conj ((Fintype.card K : ℂ))⁻¹ = ((Fintype.card K : ℂ))⁻¹ := by
    rw [map_inv₀, Complex.conj_natCast]
  rw [hstar]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv K) _ _ fun k ↦ ?_
  rw [Equiv.inv_apply, hπ.adjoint_eq_inv, Subgroup.coe_inv]

/-- **Exact Range Characterization of `compactFixedProj`**:
`v ∈ range P_K ↔ ∀ k : K, π k.1 v = v`. -/
theorem mem_range_compactFixedProj_iff (π : ContRepresentation ℂ G H) (K : Subgroup G) [Fintype K]
    (v : H) : v ∈ Set.range (compactFixedProj π K) ↔ ∀ k : K, π k.1 v = v := by
  refine ⟨?_, fun hv ↦ ⟨v, compactFixedProj_eq_self_of_fixed π K hv⟩⟩
  rintro ⟨u, rfl⟩ k
  exact compactFixedProj_apply_fixed π K u k

/-- **Operator-Norm Contraction Bound**: `‖compactFixedProj π K‖ ≤ 1` for unitary `π`. -/
theorem norm_compactFixedProj_le_one {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary)
    (K : Subgroup G) [Fintype K] : ‖compactFixedProj π K‖ ≤ 1 := by
  refine (compactFixedProj π K).opNorm_le_bound zero_le_one fun v ↦ ?_
  rw [one_mul, compactFixedProj_apply, norm_smul, norm_inv, Complex.norm_natCast]
  have hpos : (0 : ℝ) < (Fintype.card K : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨1, K.one_mem⟩⟩)
  calc
    (Fintype.card K : ℝ)⁻¹ * ‖∑ k : K, π k.1 v‖
        ≤ (Fintype.card K : ℝ)⁻¹ * ∑ k : K, ‖π k.1 v‖ := by
          gcongr
          exact norm_sum_le Finset.univ fun k : K ↦ π k.1 v
    _ = (Fintype.card K : ℝ)⁻¹ * ((Fintype.card K : ℝ) * ‖v‖) := by
          simp only [hπ.norm_map, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ‖v‖ := inv_mul_cancel_left₀ hpos.ne' ‖v‖

/-- Whenever a nonzero $K$-fixed vector exists, `‖compactFixedProj π K‖ = 1`. -/
theorem compactFixedProj_norm_eq_one_of_exists_fixed {π : ContRepresentation ℂ G H}
    (hπ : π.IsUnitary) (K : Subgroup G) [Fintype K]
    (hex : ∃ v : H, v ≠ 0 ∧ ∀ k : K, π k.1 v = v) :
    ‖compactFixedProj π K‖ = 1 := by
  obtain ⟨v, hv_ne, hv_fix⟩ := hex
  refine le_antisymm (norm_compactFixedProj_le_one hπ K) ?_
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hle : ‖compactFixedProj π K v‖ ≤ ‖compactFixedProj π K‖ * ‖v‖ :=
    (compactFixedProj π K).le_opNorm v
  rw [compactFixedProj_eq_self_of_fixed π K hv_fix] at hle
  exact (le_mul_iff_one_le_left hv_pos).mp hle

/-- **Orthogonal Decomposition and Pythagorean Identity** for `compactFixedProj`:
`P_K v` and `v - P_K v` are orthogonal and `‖v‖² = ‖P_K v‖² + ‖v - P_K v‖²`. -/
theorem compactFixedProj_pythagoras {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary)
    (K : Subgroup G) [Fintype K] (v : H) :
    ⟪compactFixedProj π K v, v - compactFixedProj π K v⟫_ℂ = 0 ∧
      ‖v‖ ^ 2 = ‖compactFixedProj π K v‖ ^ 2 + ‖v - compactFixedProj π K v‖ ^ 2 := by
  have horth : ⟪compactFixedProj π K v, v - compactFixedProj π K v⟫_ℂ = 0 := by
    rw [inner_sub_right, ← compactFixedProj_inner_left hπ K (compactFixedProj π K v) v]
    have hidem : compactFixedProj π K (compactFixedProj π K v) = compactFixedProj π K v :=
      DFunLike.congr_fun (compactFixedProj_idempotent π K) v
    rw [hidem, sub_self]
  refine ⟨horth, ?_⟩
  have hsplit : v = compactFixedProj π K v + (v - compactFixedProj π K v) :=
    (add_sub_cancel _ _).symm
  conv_lhs => rw [hsplit]
  rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero]

end CompactFixedProjection

/-! ### 2. Finite-Rank $L^2(\mu)$ Integral Kernels and Godement–Bergman Multiplicity Bounds -/

section FiniteRankKernelAndReproducing

/-- Finite-rank integral kernel $K_{\varphi, \psi}(x, y) = \sum_{j = 0}^{N - 1}
\varphi_j(x) \overline{\psi_j(y)}$ associated to $N$-tuples $\varphi, \psi : \mathrm{Fin}\,N \to
X \to \mathbb{C}$. -/
def finiteRankKernel {X : Type*} {N : ℕ} (φ ψ : Fin N → X → ℂ) (x y : X) : ℂ :=
  ∑ j : Fin N, φ j x * star (ψ j y)

/-- Matrix of $L^2(\mu)$ inner products
$G_{i, j} = \int_X \overline{\psi_i(x)} \varphi_j(x)\,d\mu(x)$ of tuples
$\varphi : \mathrm{Fin}\,M \to X \to \mathbb{C}$ and
$\psi : \mathrm{Fin}\,N \to X \to \mathbb{C}$. -/
def gramMatrixL2 {X : Type*} [MeasurableSpace X] (μ : Measure X) {N M : ℕ}
    (φ : Fin M → X → ℂ) (ψ : Fin N → X → ℂ) : Matrix (Fin N) (Fin M) ℂ :=
  Matrix.of fun i j ↦ ∫ x, star (ψ i x) * φ j x ∂μ

/-- Conjugate-symmetry law $\overline{K_{\varphi, \psi}(x, y)} = K_{\psi, \varphi}(y, x)$. -/
theorem finiteRankKernel_conj_symm {X : Type*} {N : ℕ} (φ ψ : Fin N → X → ℂ) (x y : X) :
    star (finiteRankKernel φ ψ x y) = finiteRankKernel ψ φ y x := by
  unfold finiteRankKernel
  rw [star_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [star_mul', star_star, mul_comm]

/-- Non-negative real diagonal expansion
$K_{\varphi, \varphi}(x, x) = \sum_{j = 0}^{N - 1} \|\varphi_j(x)\|^2$. -/
theorem finiteRankKernel_diag_self_eq_ofReal {X : Type*} {N : ℕ} (φ : Fin N → X → ℂ) (x : X) :
    finiteRankKernel φ φ x x = ((∑ j : Fin N, ‖φ j x‖ ^ 2 : ℝ) : ℂ) := by
  unfold finiteRankKernel
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Conjugate-transpose symmetry `(gramMatrixL2 μ φ ψ)ᴴ = gramMatrixL2 μ ψ φ`. -/
theorem finiteRankKernel_conjTranspose_gramMatrixL2 {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {N M : ℕ} (φ : Fin M → X → ℂ) (ψ : Fin N → X → ℂ) :
    (gramMatrixL2 μ φ ψ)ᴴ = gramMatrixL2 μ ψ φ := by
  ext i j
  simp only [gramMatrixL2, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def,
    ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

private lemma integrable_star_mul_of_memLp_two {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ star (g x) * f x) μ := by
  let f₂ : Lp ℂ 2 μ := hf.toLp f
  let g₂ : Lp ℂ 2 μ := hg.toLp g
  have hint : Integrable (fun x ↦ ⟪g₂ x, f₂ x⟫_ℂ) μ := L2.integrable_inner g₂ f₂
  refine hint.congr ((hg.coeFn_toLp.and hf.coeFn_toLp).mono fun x ⟨hgx, hfx⟩ ↦ ?_)
  dsimp only [f₂, g₂] at hgx hfx ⊢
  rw [hgx, hfx, RCLike.inner_apply, RCLike.star_def, mul_comm]

/-- Integrability of the diagonal `x ↦ finiteRankKernel φ ψ x x` for $L^2(\mu)$ tuples. -/
theorem finiteRankKernel_integrable_diag {X : Type*} [MeasurableSpace X] (μ : Measure X) {N : ℕ}
    {φ ψ : Fin N → X → ℂ} (hφ : ∀ j : Fin N, MemLp (φ j) 2 μ)
    (hψ : ∀ j : Fin N, MemLp (ψ j) 2 μ) :
    Integrable (fun x ↦ finiteRankKernel φ ψ x x) μ := by
  unfold finiteRankKernel
  refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
  have h1 := integrable_star_mul_of_memLp_two (hφ j) (hψ j)
  exact h1.congr (Filter.Eventually.of_forall fun x ↦ mul_comm (star (ψ j x)) (φ j x))

/-- **Mercer–Selberg Diagonal Kernel Trace Identity**: for square-integrable tuples
$\varphi, \psi \in L^2(\mu)^N$, the diagonal integral of $K_{\varphi, \psi}$ equals the matrix trace
of `gramMatrixL2 μ φ ψ`. -/
theorem finiteRankKernel_integral_diag_eq_trace_gramMatrixL2 {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {N : ℕ} {φ ψ : Fin N → X → ℂ}
    (hφ : ∀ j : Fin N, MemLp (φ j) 2 μ) (hψ : ∀ j : Fin N, MemLp (ψ j) 2 μ) :
    ∫ x, finiteRankKernel φ ψ x x ∂μ = (gramMatrixL2 μ φ ψ).trace := by
  unfold finiteRankKernel gramMatrixL2
  rw [integral_finsetSum Finset.univ fun j _ ↦
    (integrable_star_mul_of_memLp_two (hφ j) (hψ j)).congr
      (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ ↦
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm (φ j x) (star (ψ j x)))

/-- **Finite-Rank Kernel Convolution Composition Formula**: integrating two finite-rank $L^2(\mu)$
kernels against each other contracts their inner indices via `gramMatrixL2`. -/
theorem finiteRankKernel_convolution_eq {X : Type*} [MeasurableSpace X] (μ : Measure X) {N M : ℕ}
    {φ₁ ψ₁ : Fin N → X → ℂ} {φ₂ ψ₂ : Fin M → X → ℂ}
    (hψ₁ : ∀ i : Fin N, MemLp (ψ₁ i) 2 μ) (hφ₂ : ∀ j : Fin M, MemLp (φ₂ j) 2 μ) (x y : X) :
    ∫ z, finiteRankKernel φ₁ ψ₁ x z * finiteRankKernel φ₂ ψ₂ z y ∂μ =
      ∑ i : Fin N, ∑ j : Fin M, gramMatrixL2 μ φ₂ ψ₁ i j * φ₁ i x * star (ψ₂ j y) := by
  have hexpand (z : X) : finiteRankKernel φ₁ ψ₁ x z * finiteRankKernel φ₂ ψ₂ z y =
      ∑ i : Fin N, ∑ j : Fin M, (φ₁ i x * star (ψ₂ j y)) * (star (ψ₁ i z) * φ₂ j z) := by
    unfold finiteRankKernel
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_star_mul_of_memLp_two (hφ₂ j) (hψ₁ i)).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦
    (integrable_star_mul_of_memLp_two (hφ₂ j) (hψ₁ i)).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul]
  simp only [gramMatrixL2, Matrix.of_apply]
  ring

/-- **Reproducing-Kernel Idempotence and Dimension Trace** for $L^2(\mu)$-orthonormal tuples
(`gramMatrixL2 μ φ φ = 1`). -/
theorem finiteRankKernel_reproducing_of_gramMatrixL2_eq_one {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {N : ℕ} {φ : Fin N → X → ℂ} (hφ : ∀ j : Fin N, MemLp (φ j) 2 μ)
    (horth : gramMatrixL2 μ φ φ = 1) :
    (∫ x, finiteRankKernel φ φ x x ∂μ = (N : ℂ)) ∧
      ∀ x y : X, ∫ z, finiteRankKernel φ φ x z * finiteRankKernel φ φ z y ∂μ =
        finiteRankKernel φ φ x y := by
  refine ⟨?_, fun x y ↦ ?_⟩
  · rw [finiteRankKernel_integral_diag_eq_trace_gramMatrixL2 μ hφ hφ, horth, Matrix.trace_one,
      Fintype.card_fin]
  · rw [finiteRankKernel_convolution_eq μ hφ hφ x y, horth]
    unfold finiteRankKernel
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i
      (fun j _ hji ↦ by simp [Matrix.one_apply_ne (Ne.symm hji)])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    simp

section QuotientReproducing

variable {G : Type*} [Group G] [TopologicalSpace G] (Γ : Subgroup G)
  [MeasurableSpace (AutomorphicForm.RightCosetQuotient Γ)]
  [OpensMeasurableSpace (AutomorphicForm.RightCosetQuotient Γ)]
  (μU : Measure (AutomorphicForm.RightCosetQuotient Γ))
  {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] {W : Submodule ℂ H₀}

/-- **Orthonormal Gram Identity and Diagonal Kernel Trace for `extendIsometryToQuotientL2`**:
any orthonormal tuple `e : Fin N → H₀` maps under `extendIsometryToQuotientL2` to an
$L^2(\Gamma \backslash G, \mu_U)$-orthonormal tuple with Gram matrix $I_N$ and diagonal kernel
integral $N$. -/
theorem quotientReproducing_gramMatrixL2_extendIsometry (hdense : Dense (W : Set H₀))
    (ι : W →ₗ[ℂ] (G → ℂ)) {C : ℝ} (hC : 0 < C) (hcont : ∀ w : W, Continuous (ι w))
    (hinv : ∀ w : W, AutomorphicForm.IsLeftSubgroupInvariant Γ (ι w))
    (hL2 : ∀ w : W,
      (∫ z, AutomorphicForm.leftCosetEval Γ (fun g ↦ (‖ι w g‖ ^ 2 : ℝ)) z ∂μU) = C * ‖w.1‖ ^ 2)
    {N : ℕ} {e : Fin N → H₀} (he : Orthonormal ℂ e) :
    let Φ := extendIsometryToQuotientL2 Γ μU hdense ι hC hcont hinv hL2
    gramMatrixL2 μU (fun j z ↦ Φ (e j) z) (fun j z ↦ Φ (e j) z) = 1 ∧
      (∫ z, finiteRankKernel (fun j x ↦ Φ (e j) x) (fun j x ↦ Φ (e j) x) z z ∂μU) = (N : ℂ) := by
  intro Φ
  have hmem : ∀ j : Fin N, MemLp (fun z ↦ Φ (e j) z) 2 μU := fun j ↦ Lp.memLp (Φ (e j))
  have hgram : gramMatrixL2 μU (fun j z ↦ Φ (e j) z) (fun j z ↦ Φ (e j) z) = 1 := by
    ext i j
    simp only [gramMatrixL2, Matrix.of_apply]
    have hinn : (∫ z, star (Φ (e i) z) * Φ (e j) z ∂μU) = ⟪Φ (e i), Φ (e j)⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [RCLike.inner_apply, RCLike.star_def, mul_comm]
    rw [hinn, Φ.inner_map_map, orthonormal_iff_ite.mp he i j, Matrix.one_apply]
  exact ⟨hgram, (finiteRankKernel_reproducing_of_gramMatrixL2_eq_one μU hmem hgram).1⟩

omit [TopologicalSpace G] [OpensMeasurableSpace (AutomorphicForm.RightCosetQuotient Γ)] in
private lemma integrable_leftCosetEval_normSq_of_unit (ι : W →ₗ[ℂ] (G → ℂ)) {C : ℝ} (hC : 0 < C)
    (hL2 : ∀ w : W,
      (∫ z, AutomorphicForm.leftCosetEval Γ (fun g ↦ (‖ι w g‖ ^ 2 : ℝ)) z ∂μU) = C * ‖w.1‖ ^ 2)
    {w : W} (hw : ‖w.1‖ = 1) :
    Integrable (AutomorphicForm.leftCosetEval Γ (fun g ↦ (‖ι w g‖ ^ 2 : ℝ))) μU := by
  by_contra hnot
  have hzero := MeasureTheory.integral_undef hnot
  have hval := hL2 w
  rw [hw, one_pow, mul_one] at hval
  linarith

omit [TopologicalSpace G] [OpensMeasurableSpace (AutomorphicForm.RightCosetQuotient Γ)] in
/-- **Quotient Diagonal Kernel Integral for Orthonormal Subspace Families**:
for `w : Fin N → W` with `Orthonormal ℂ (fun j ↦ (w j).1)`, the integral of the sum of squared
norms over $\Gamma \backslash G$ equals $C \cdot N$. -/
theorem quotientReproducing_integral_sum_leftCosetEval_norm_sq (ι : W →ₗ[ℂ] (G → ℂ)) {C : ℝ}
    (hC : 0 < C)
    (hL2 : ∀ w : W,
      (∫ z, AutomorphicForm.leftCosetEval Γ (fun g ↦ (‖ι w g‖ ^ 2 : ℝ)) z ∂μU) = C * ‖w.1‖ ^ 2)
    {N : ℕ} {w : Fin N → W} (hw : Orthonormal ℂ (fun j ↦ (w j).1)) :
    (∫ z, (∑ j : Fin N,
      AutomorphicForm.leftCosetEval Γ (fun g ↦ (‖ι (w j) g‖ ^ 2 : ℝ)) z) ∂μU) = C * (N : ℝ) := by
  rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_leftCosetEval_normSq_of_unit Γ μU ι hC hL2 (hw.norm_eq_one j)]
  have hterm : ∀ j : Fin N,
      (∫ z, AutomorphicForm.leftCosetEval Γ (fun g ↦ (‖ι (w j) g‖ ^ 2 : ℝ)) z ∂μU) = C :=
    fun j ↦ by rw [hL2 (w j), hw.norm_eq_one j, one_pow, mul_one]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

omit [TopologicalSpace G] [OpensMeasurableSpace (AutomorphicForm.RightCosetQuotient Γ)] in
/-- **Supremum-Norm Diagonal Kernel Bound** on finite-measure quotients $\Gamma \backslash G$
(specializing to `(N : ℝ) ≤ (M_sup ^ 2 / C) * (N : ℝ)` when `μU` is a probability measure). -/
theorem quotientReproducing_admissibility_sup_bound [IsFiniteMeasure μU] (ι : W →ₗ[ℂ] (G → ℂ))
    {C M_sup : ℝ} (hC : 0 < C) (hM : 0 ≤ M_sup)
    (hinv : ∀ w : W, AutomorphicForm.IsLeftSubgroupInvariant Γ (ι w))
    (hL2 : ∀ w : W,
      (∫ z, AutomorphicForm.leftCosetEval Γ (fun g ↦ (‖ι w g‖ ^ 2 : ℝ)) z ∂μU) = C * ‖w.1‖ ^ 2)
    {N : ℕ} {w : Fin N → W} (hw : Orthonormal ℂ (fun j ↦ (w j).1))
    (hsup : ∀ j : Fin N, ∀ g : G, ‖ι (w j) g‖ ≤ M_sup) :
    C * (N : ℝ) ≤ (N : ℝ) * (M_sup ^ 2 * μU.real Set.univ) ∧
      (N : ℝ) ≤ (M_sup ^ 2 * μU.real Set.univ / C) * (N : ℝ) := by
  have hint_sum : Integrable (fun z ↦ ∑ j : Fin N,
      AutomorphicForm.leftCosetEval Γ (fun g ↦ (‖ι (w j) g‖ ^ 2 : ℝ)) z) μU :=
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_leftCosetEval_normSq_of_unit Γ μU ι hC hL2 (hw.norm_eq_one j)
  have hpt : ∀ z : AutomorphicForm.RightCosetQuotient Γ,
      (∑ j : Fin N, AutomorphicForm.leftCosetEval Γ (fun g ↦ (‖ι (w j) g‖ ^ 2 : ℝ)) z) ≤
        (N : ℝ) * M_sup ^ 2 := fun z ↦ by
    refine Quotient.inductionOn z fun g ↦ ?_
    have hle : ∀ j : Fin N,
        AutomorphicForm.leftCosetEval Γ (fun x ↦ (‖ι (w j) x‖ ^ 2 : ℝ))
          (Quotient.mk (QuotientGroup.rightRel Γ) g) ≤ M_sup ^ 2 := fun j ↦ by
      have hinv_sq : AutomorphicForm.IsLeftSubgroupInvariant Γ (fun x ↦ (‖ι (w j) x‖ ^ 2 : ℝ)) :=
        fun γ hγ x ↦ by dsimp only; rw [hinv (w j) γ hγ x]
      rw [AutomorphicForm.leftCosetEval_mk hinv_sq]
      exact sq_le_sq' (by linarith [norm_nonneg (ι (w j) g)]) (hsup j g)
    calc
      (∑ j : Fin N, AutomorphicForm.leftCosetEval Γ (fun x ↦ (‖ι (w j) x‖ ^ 2 : ℝ))
          (Quotient.mk (QuotientGroup.rightRel Γ) g))
          ≤ ∑ _j : Fin N, M_sup ^ 2 := Finset.sum_le_sum fun j _ ↦ hle j
      _ = (N : ℝ) * M_sup ^ 2 := by simp [nsmul_eq_mul]
  have hint_bound : C * (N : ℝ) ≤ (N : ℝ) * (M_sup ^ 2 * μU.real Set.univ) := by
    rw [← quotientReproducing_integral_sum_leftCosetEval_norm_sq Γ μU ι hC hL2 hw]
    calc
      (∫ z, (∑ j : Fin N, AutomorphicForm.leftCosetEval Γ (fun g ↦ (‖ι (w j) g‖ ^ 2 : ℝ)) z) ∂μU)
          ≤ ∫ _z, (N : ℝ) * M_sup ^ 2 ∂μU :=
            integral_mono hint_sum (integrable_const _) hpt
      _ = (N : ℝ) * (M_sup ^ 2 * μU.real Set.univ) := by
            rw [integral_const, smul_eq_mul]; ring
  refine ⟨hint_bound, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hC]
  linarith

omit [TopologicalSpace G] [OpensMeasurableSpace (AutomorphicForm.RightCosetQuotient Γ)] in
/-- Probability-measure specialization `(N : ℝ) ≤ (M_sup ^ 2 / C) * (N : ℝ)` of
`quotientReproducing_admissibility_sup_bound`. -/
theorem quotientReproducing_admissibility_prob_bound [IsProbabilityMeasure μU]
    (ι : W →ₗ[ℂ] (G → ℂ)) {C M_sup : ℝ} (hC : 0 < C) (hM : 0 ≤ M_sup)
    (hinv : ∀ w : W, AutomorphicForm.IsLeftSubgroupInvariant Γ (ι w))
    (hL2 : ∀ w : W,
      (∫ z, AutomorphicForm.leftCosetEval Γ (fun g ↦ (‖ι w g‖ ^ 2 : ℝ)) z ∂μU) = C * ‖w.1‖ ^ 2)
    {N : ℕ} {w : Fin N → W} (hw : Orthonormal ℂ (fun j ↦ (w j).1))
    (hsup : ∀ j : Fin N, ∀ g : G, ‖ι (w j) g‖ ≤ M_sup) :
    (N : ℝ) ≤ (M_sup ^ 2 / C) * (N : ℝ) := by
  have h := (quotientReproducing_admissibility_sup_bound Γ μU ι hC hM hinv hL2 hw hsup).2
  rwa [probReal_univ, mul_one] at h

end QuotientReproducing

/-- **Godement–Bergman Pointwise Reproducing-Kernel Bound** (Godement 1963):
for any complex inner product space $H_0$, subspace $W \le H_0$, linear map
$\iota : W \to (G \to \mathbb{C})$, and uniform evaluation bound
$\|\iota(u)(g)\| \le B \|u\|$ ($u \in W$, $g \in G$), **every** orthonormal family
$w : \mathrm{Fin}\,N \to W$ satisfies $\sum_{j = 0}^{N - 1} \|\iota(w_j)(g)\|^2 \le B^2$ at every
point $g \in G$. -/
theorem quotientReproducing_pointwise_sum_norm_sq_le {G H₀ : Type*} [SeminormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] {W : Submodule ℂ H₀} (ι : W →ₗ[ℂ] (G → ℂ)) {B : ℝ}
    (hB : ∀ u : W, ∀ g : G, ‖ι u g‖ ≤ B * ‖u.1‖) {N : ℕ} {w : Fin N → W}
    (hw : Orthonormal ℂ (fun j ↦ (w j).1)) (g : G) :
    ∑ j : Fin N, ‖ι (w j) g‖ ^ 2 ≤ B ^ 2 := by
  set S : ℝ := ∑ j : Fin N, ‖ι (w j) g‖ ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hS_nonneg.eq_or_lt with hS0 | hS_pos
  · rw [← hS0]
    exact sq_nonneg B
  · -- Step 1: Form Godement's reproducing vector v₀ = ∑ j, conj(ι (w j) g) • w j ∈ W.
    let c : Fin N → ℂ := fun j ↦ conj (ι (w j) g)
    let v₀ : W := ∑ j : Fin N, c j • w j
    have hv₀_coe : v₀.1 = ∑ j : Fin N, c j • (w j).1 := Submodule.coe_sum W _ Finset.univ
    -- Step 2: Evaluate ι v₀ at g to obtain the real sum S.
    have h_eval : ι v₀ g = (S : ℂ) := by
      dsimp only [v₀, c, S]
      rw [map_sum, Finset.sum_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    have h_eval_norm : ‖ι v₀ g‖ = S := by
      rw [h_eval, Complex.norm_real, Real.norm_of_nonneg hS_nonneg]
    -- Step 3: Compute ‖v₀.1‖ = √S via orthonormality of w.
    have hv₀_norm_sq : ‖v₀.1‖ ^ 2 = S := by
      rw [@norm_sq_eq_re_inner ℂ, RCLike.re_eq_complex_re, hv₀_coe, hw.inner_sum c c Finset.univ]
      dsimp only [c, S]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    have hv₀_norm : ‖v₀.1‖ = Real.sqrt S := by
      rw [← Real.sqrt_sq (norm_nonneg v₀.1), hv₀_norm_sq]
    -- Step 4: Apply the point-evaluation bound at v₀ and cancel √S > 0.
    have h_ineq : S ≤ B * Real.sqrt S := by
      simpa only [h_eval_norm, hv₀_norm] using hB v₀ g
    have hsqrt_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS_pos
    have hsqrt_le : Real.sqrt S ≤ B :=
      (mul_le_mul_iff_left₀ hsqrt_pos).mp (by rwa [Real.mul_self_sqrt hS_nonneg])
    calc
      S = Real.sqrt S ^ 2 := (Real.sq_sqrt hS_nonneg).symm
      _ ≤ B ^ 2 := sq_le_sq' (by linarith [hsqrt_pos.le]) hsqrt_le

/-- **Godement–Selberg Finite-Multiplicity Inequality** (Godement 1963; Arthur–Clozel 1989, Ch. 1):
on a finite-measure automorphic quotient $(\Gamma \backslash G, \mu_U)$, any subspace $W \le H_0$
carrying a left-$\Gamma$-invariant realization $\iota : W \to (G \to \mathbb{C})$ with
$\int_{\Gamma \backslash G} \|\iota(u)\|^2\,d\mu_U = C \|u\|^2$ ($C > 0$) and uniform evaluation
bound $\|\iota(u)(g)\| \le B \|u\|$ has finite orthonormal dimension bounded by
$(N : \mathbb{R}) \cdot C \le B^2 \cdot \mu_U.\mathrm{real}(\mathrm{univ})$. -/
theorem quotientReproducing_multiplicity_mul_le_sq_mul_measureReal {G : Type*} [Group G]
    (Γ : Subgroup G) [MeasurableSpace (AutomorphicForm.RightCosetQuotient Γ)]
    (μU : Measure (AutomorphicForm.RightCosetQuotient Γ)) [IsFiniteMeasure μU]
    {H₀ : Type*} [SeminormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] {W : Submodule ℂ H₀}
    (ι : W →ₗ[ℂ] (G → ℂ)) {C B : ℝ} (hC : 0 < C)
    (hinv : ∀ w : W, AutomorphicForm.IsLeftSubgroupInvariant Γ (ι w))
    (hL2 : ∀ w : W,
      (∫ z, AutomorphicForm.leftCosetEval Γ (fun g ↦ (‖ι w g‖ ^ 2 : ℝ)) z ∂μU) = C * ‖w.1‖ ^ 2)
    (hB : ∀ u : W, ∀ g : G, ‖ι u g‖ ≤ B * ‖u.1‖)
    {N : ℕ} {w : Fin N → W} (hw : Orthonormal ℂ (fun j ↦ (w j).1)) :
    (N : ℝ) * C ≤ B ^ 2 * μU.real Set.univ ∧
      (N : ℝ) ≤ B ^ 2 * μU.real Set.univ / C := by
  have hint_j : ∀ j : Fin N,
      Integrable (AutomorphicForm.leftCosetEval Γ (fun g ↦ (‖ι (w j) g‖ ^ 2 : ℝ))) μU := fun j ↦ by
    by_contra hnot
    have hzero := MeasureTheory.integral_undef hnot
    have hval := hL2 (w j)
    rw [hw.norm_eq_one j, one_pow, mul_one] at hval
    linarith
  have hint_sum : Integrable (fun z ↦ ∑ j : Fin N,
      AutomorphicForm.leftCosetEval Γ (fun g ↦ (‖ι (w j) g‖ ^ 2 : ℝ)) z) μU :=
    integrable_finsetSum Finset.univ fun j _ ↦ hint_j j
  have hsum_int : (∫ z, (∑ j : Fin N,
      AutomorphicForm.leftCosetEval Γ (fun g ↦ (‖ι (w j) g‖ ^ 2 : ℝ)) z) ∂μU) = (N : ℝ) * C := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
    have hterm : ∀ j : Fin N,
        (∫ z, AutomorphicForm.leftCosetEval Γ (fun g ↦ (‖ι (w j) g‖ ^ 2 : ℝ)) z ∂μU) = C :=
      fun j ↦ by rw [hL2 (w j), hw.norm_eq_one j, one_pow, mul_one]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpt : ∀ z : AutomorphicForm.RightCosetQuotient Γ,
      (∑ j : Fin N, AutomorphicForm.leftCosetEval Γ (fun g ↦ (‖ι (w j) g‖ ^ 2 : ℝ)) z) ≤ B ^ 2 :=
    fun z ↦ by
      refine Quotient.inductionOn z fun g ↦ ?_
      have heval : ∀ j : Fin N,
          AutomorphicForm.leftCosetEval Γ (fun x ↦ (‖ι (w j) x‖ ^ 2 : ℝ))
            (Quotient.mk (QuotientGroup.rightRel Γ) g) = ‖ι (w j) g‖ ^ 2 := fun j ↦ by
        have hinv_sq : AutomorphicForm.IsLeftSubgroupInvariant Γ (fun x ↦ (‖ι (w j) x‖ ^ 2 : ℝ)) :=
          fun γ hγ x ↦ by dsimp only; rw [hinv (w j) γ hγ x]
        exact AutomorphicForm.leftCosetEval_mk hinv_sq g
      have hsum_eq : (∑ j : Fin N,
          AutomorphicForm.leftCosetEval Γ (fun x ↦ (‖ι (w j) x‖ ^ 2 : ℝ))
            (Quotient.mk (QuotientGroup.rightRel Γ) g)) = ∑ j : Fin N, ‖ι (w j) g‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ heval j
      rw [hsum_eq]
      exact quotientReproducing_pointwise_sum_norm_sq_le ι hB hw g
  have hmul : (N : ℝ) * C ≤ B ^ 2 * μU.real Set.univ := by
    rw [← hsum_int]
    calc
      (∫ z, (∑ j : Fin N, AutomorphicForm.leftCosetEval Γ (fun g ↦ (‖ι (w j) g‖ ^ 2 : ℝ)) z) ∂μU)
          ≤ ∫ _z, B ^ 2 ∂μU := integral_mono hint_sum (integrable_const (B ^ 2)) hpt
      _ = B ^ 2 * μU.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
  exact ⟨hmul, (le_div_iff₀ hC).mpr hmul⟩

end FiniteRankKernelAndReproducing

/-! ### 3. Selberg Orbital Conjugacy-Centralizer Regrouping Formula -/

section SelbergOrbitalRegrouping

/-- Characterization of conjugation-invariant functions (`∀ δ γ, f (δ * γ * δ⁻¹) = f γ`) via
`IsConj`. -/
theorem selbergConjugacy_isConj_invariant_iff {G α : Type*} [Group G] (f : G → α) :
    (∀ δ γ : G, f (δ * γ * δ⁻¹) = f γ) ↔ ∀ x y : G, IsConj x y → f x = f y := by
  refine ⟨fun hf x y hxy ↦ ?_, fun hf δ γ ↦ ?_⟩
  · obtain ⟨δ, rfl⟩ := isConj_iff.mp hxy
    exact (hf δ x).symm
  · exact hf (δ * γ * δ⁻¹) γ (isConj_iff.mpr ⟨δ, rfl⟩).symm

/-- Canonical descent of a conjugation-invariant class function `f : G → α` to `ConjClasses G`. -/
def selbergConjugacyClassLift {G α : Type*} [Group G] (f : G → α)
    (hf : ∀ δ γ : G, f (δ * γ * δ⁻¹) = f γ) : ConjClasses G → α :=
  Quotient.lift f ((selbergConjugacy_isConj_invariant_iff f).mp hf)

/-- Evaluating `selbergConjugacyClassLift` on `ConjClasses.mk γ` recovers `f γ`. -/
@[simp]
theorem selbergConjugacyClassLift_mk {G α : Type*} [Group G] (f : G → α)
    (hf : ∀ δ γ : G, f (δ * γ * δ⁻¹) = f γ) (γ : G) :
    selbergConjugacyClassLift f hf (ConjClasses.mk γ) = f γ := by
  let _ : Setoid G := IsConj.setoid G
  rw [← ConjClasses.quotient_mk_eq_mk]
  exact Quotient.lift_mk f ((selbergConjugacy_isConj_invariant_iff f).mp hf) γ

private def conjOrbitSubtypeEquiv {G : Type*} [Group G] (γ₀ : G) :
    {γ : G // ∃ δ : G, γ = δ * γ₀ * δ⁻¹} ≃ MulAction.orbit (ConjAct G) γ₀ where
  toFun x := ⟨x.1, by
    obtain ⟨δ, hδ⟩ := x.2
    exact ⟨ConjAct.toConjAct δ, hδ.symm⟩⟩
  invFun y := ⟨y.1, by
    obtain ⟨δ, hδ⟩ := y.2
    exact ⟨ConjAct.ofConjAct δ, hδ.symm⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- **Selberg Conjugacy Orbit-Stabilizer Cardinality Identity**:
the size of the conjugacy class of $\gamma_0 \in G$ times the size of its `ConjAct G`-stabilizer
equals $|G|$. -/
theorem selbergConjugacy_orbit_stabilizer_card {G : Type*} [Group G] (γ₀ : G) [Fintype G]
    [Fintype {γ : G // ∃ δ : G, γ = δ * γ₀ * δ⁻¹}]
    [Fintype (MulAction.stabilizer (ConjAct G) γ₀)] :
    Fintype.card {γ : G // ∃ δ : G, γ = δ * γ₀ * δ⁻¹} *
      Fintype.card (MulAction.stabilizer (ConjAct G) γ₀) = Fintype.card G := by
  classical
  have hcongr : Fintype.card {γ : G // ∃ δ : G, γ = δ * γ₀ * δ⁻¹} =
      Fintype.card (MulAction.orbit (ConjAct G) γ₀) :=
    Fintype.card_congr (conjOrbitSubtypeEquiv γ₀)
  rw [hcongr]
  have hcard := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G := ConjAct G) γ₀
  rwa [ConjAct.card] at hcard

/-- **Centralizer Subgroup Cardinality Identity**:
`|{γ : G // ∃ δ, γ = δ * γ₀ * δ⁻¹}| * |Subgroup.centralizer {γ₀}| = |G|`. -/
theorem selbergConjugacy_centralizer_card {G : Type*} [Group G] (γ₀ : G) [Fintype G]
    [Fintype {γ : G // ∃ δ : G, γ = δ * γ₀ * δ⁻¹}]
    [Fintype (Subgroup.centralizer ({γ₀} : Set G))] :
    Fintype.card {γ : G // ∃ δ : G, γ = δ * γ₀ * δ⁻¹} *
      Fintype.card (Subgroup.centralizer ({γ₀} : Set G)) = Fintype.card G := by
  classical
  let e : Subgroup.centralizer ({γ₀} : Set G) ≃ MulAction.stabilizer (ConjAct G) γ₀ :=
    { toFun := fun z ↦ ⟨ConjAct.toConjAct z.1, by
        rw [MulAction.mem_stabilizer_iff, ConjAct.toConjAct_smul, mul_inv_eq_iff_eq_mul]
        exact (Subgroup.mem_centralizer_iff.mp z.2 γ₀ (Set.mem_singleton γ₀)).symm⟩
      invFun := fun s ↦ ⟨ConjAct.ofConjAct s.1, Subgroup.mem_centralizer_iff.mpr fun x hx ↦ by
        rw [Set.mem_singleton_iff] at hx
        rw [hx]
        have hs : s.1 • γ₀ = γ₀ := s.2
        rwa [ConjAct.smul_def, mul_inv_eq_iff_eq_mul, eq_comm] at hs⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [Fintype.card_congr e]
  exact selbergConjugacy_orbit_stabilizer_card γ₀

/-- Fiber-cardinality identity for `ConjClasses.mk` fibers:
`|{γ : G // ConjClasses.mk γ = ConjClasses.mk γ₀}| * |stabilizer (ConjAct G) γ₀| = |G|`. -/
theorem selbergConjugacy_mk_fiber_mul_stabilizer_card {G : Type*} [Group G] (γ₀ : G) [Fintype G]
    [Fintype {γ : G // ConjClasses.mk γ = ConjClasses.mk γ₀}]
    [Fintype (MulAction.stabilizer (ConjAct G) γ₀)] :
    Fintype.card {γ : G // ConjClasses.mk γ = ConjClasses.mk γ₀} *
      Fintype.card (MulAction.stabilizer (ConjAct G) γ₀) = Fintype.card G := by
  classical
  let e : {γ : G // ConjClasses.mk γ = ConjClasses.mk γ₀} ≃
      {γ : G // ∃ δ : G, γ = δ * γ₀ * δ⁻¹} :=
    Equiv.subtypeEquivRight fun γ ↦ by
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_iff]
      exact ⟨fun ⟨δ, hδ⟩ ↦ ⟨δ, hδ.symm⟩, fun ⟨δ, hδ⟩ ↦ ⟨δ, hδ.symm⟩⟩
  rw [Fintype.card_congr e]
  exact selbergConjugacy_orbit_stabilizer_card γ₀

/-- **Fiberwise Orbital Regrouping over `ConjClasses G`** for any function `f : G → M` into a
commutative additive monoid `M`. -/
theorem selbergConjugacy_sum_fiberwise {G M : Type*} [Group G] [AddCommMonoid M] [Fintype G]
    [Fintype (ConjClasses G)] [∀ c : ConjClasses G, Fintype {γ : G // ConjClasses.mk γ = c}]
    (f : G → M) :
    ∑ γ : G, f γ = ∑ c : ConjClasses G, ∑ γ : {x : G // ConjClasses.mk x = c}, f γ.1 := by
  let σ : (Σ c : ConjClasses G, {x : G // ConjClasses.mk x = c}) ≃ G :=
    Equiv.sigmaFiberEquiv ConjClasses.mk
  rw [← Fintype.sum_equiv σ (fun p ↦ f (σ p)) f (fun _ ↦ rfl), Fintype.sum_sigma]
  rfl

/-- **Selberg Class-Function Conjugacy Regrouping Identity**:
for any finite group `G` and conjugation-invariant function `f : G → ℂ`,
`∑ γ : G, f γ = ∑ c : ConjClasses G, |c| * selbergConjugacyClassLift f hf c`. -/
theorem selbergConjugacy_sum_eq_sum_conjClasses {G : Type*} [Group G] [Fintype G]
    [Fintype (ConjClasses G)] [∀ c : ConjClasses G, Fintype {γ : G // ConjClasses.mk γ = c}]
    {f : G → ℂ} (hf : ∀ δ γ : G, f (δ * γ * δ⁻¹) = f γ) :
    ∑ γ : G, f γ =
      ∑ c : ConjClasses G,
        (Fintype.card {γ : G // ConjClasses.mk γ = c} : ℂ) *
          selbergConjugacyClassLift f hf c := by
  rw [selbergConjugacy_sum_fiberwise f]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hconst : ∀ γ : {x : G // ConjClasses.mk x = c},
      f γ.1 = selbergConjugacyClassLift f hf c := fun γ ↦ by
    conv_rhs => rw [← γ.2]
    exact (selbergConjugacyClassLift_mk f hf γ.1).symm
  simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Selberg Centralizer-Index Class Formula**:
`∑ γ : G, f γ = ∑ c : ConjClasses G, (|G| / |Z_G(γ_c)|) * f γ_c`. -/
theorem selbergConjugacy_sum_eq_card_div_stabilizer {G : Type*} [Group G] [Fintype G]
    [Fintype (ConjClasses G)]
    [∀ c : ConjClasses G, Fintype (MulAction.stabilizer (ConjAct G) (Quotient.out c))]
    {f : G → ℂ} (hf : ∀ δ γ : G, f (δ * γ * δ⁻¹) = f γ) :
    ∑ γ : G, f γ =
      ∑ c : ConjClasses G,
        ((Fintype.card G : ℂ) /
          (Fintype.card (MulAction.stabilizer (ConjAct G) (Quotient.out c)) : ℂ)) *
            f (Quotient.out c) := by
  classical
  rw [selbergConjugacy_sum_eq_sum_conjClasses hf]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  let γ_c : G := Quotient.out c
  have hmk : ConjClasses.mk γ_c = c := by
    let _ : Setoid G := IsConj.setoid G
    exact Quotient.out_eq' c
  have hval : selbergConjugacyClassLift f hf c = f γ_c := by
    rw [← hmk, selbergConjugacyClassLift_mk]
  have hstab_ne :
      (Fintype.card (MulAction.stabilizer (ConjAct G) γ_c) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr
      (Fintype.card_pos_iff.mpr ⟨⟨1, (MulAction.stabilizer (ConjAct G) γ_c).one_mem⟩⟩).ne'
  have hcard_eq : (Fintype.card {γ : G // ConjClasses.mk γ = c} : ℂ) *
      (Fintype.card (MulAction.stabilizer (ConjAct G) γ_c) : ℂ) = (Fintype.card G : ℂ) := by
    have heq_sub : Fintype.card {γ : G // ConjClasses.mk γ = c} =
        Fintype.card {γ : G // ConjClasses.mk γ = ConjClasses.mk γ_c} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun γ ↦ by rw [hmk])
    rw [heq_sub]
    exact_mod_cast selbergConjugacy_mk_fiber_mul_stabilizer_card γ_c
  have hdiv : (Fintype.card {γ : G // ConjClasses.mk γ = c} : ℂ) =
      (Fintype.card G : ℂ) / (Fintype.card (MulAction.stabilizer (ConjAct G) γ_c) : ℂ) :=
    eq_div_of_mul_eq hstab_ne hcard_eq
  rw [hval, hdiv]

/-- **Finite Conjugacy-Slice Orbital Regrouping** inside an arbitrary (possibly infinite) discrete
group `Γ`: for any finite subset `S : Finset Γ`, finite set of classes `C : Finset (ConjClasses Γ)`
covering `ConjClasses.mk '' S`, and class function `f : Γ → ℂ`, the sum over `S` regroups by
conjugacy fibers. -/
theorem selbergConjugacy_finset_sum_eq_sum_conjClasses {Γ : Type*} [Group Γ]
    [DecidableEq (ConjClasses Γ)] (S : Finset Γ) (C : Finset (ConjClasses Γ))
    (hSC : ∀ γ ∈ S, ConjClasses.mk γ ∈ C) {f : Γ → ℂ}
    (hf : ∀ δ γ : Γ, f (δ * γ * δ⁻¹) = f γ) :
    ∑ γ ∈ S, f γ =
      ∑ c ∈ C, ((S.filter fun γ ↦ ConjClasses.mk γ = c).card : ℂ) *
        selbergConjugacyClassLift f hf c := by
  rw [← Finset.sum_fiberwise_of_maps_to hSC f]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hconst : ∀ γ ∈ S.filter (fun x ↦ ConjClasses.mk x = c),
      f γ = selbergConjugacyClassLift f hf c := fun γ hγ ↦ by
    rw [← (Finset.mem_filter.mp hγ).2, selbergConjugacyClassLift_mk]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

/-- Normalized Haar orbital integral
$O_\gamma(F) = \int_G F(x^{-1} \gamma x)\,d\mu_{\mathrm{Haar}}(x)$ on a compact Hausdorff
topological group $G$. -/
def selbergConjugacyOrbitalIntegral {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (F : G → ℂ) (γ : G) : ℂ :=
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  ∫ x, F (x⁻¹ * γ * x) ∂(TauCeti.haarProb G)

/-- **Conjugation Invariance of `selbergConjugacyOrbitalIntegral`**:
$O_{\delta \gamma \delta^{-1}}(F) = O_\gamma(F)$ for every $\delta, \gamma \in G$. -/
theorem selbergConjugacyOrbitalIntegral_conj {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (F : G → ℂ) (δ γ : G) :
    selbergConjugacyOrbitalIntegral F (δ * γ * δ⁻¹) = selbergConjugacyOrbitalIntegral F γ := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  unfold selbergConjugacyOrbitalIntegral
  dsimp only
  have hinv (x : G) : (δ⁻¹ * x)⁻¹ = x⁻¹ * δ :=
    inv_eq_of_mul_eq_one_left (by simp [mul_assoc])
  have hrewrite : (fun x : G ↦ F (x⁻¹ * (δ * γ * δ⁻¹) * x)) =
      fun x : G ↦ F ((δ⁻¹ * x)⁻¹ * γ * (δ⁻¹ * x)) := by
    funext x
    simp only [hinv x, mul_assoc]
  rw [hrewrite, integral_mul_left_eq_self (fun y : G ↦ F (y⁻¹ * γ * y)) δ⁻¹]

/-- **Selberg Compact-Group Geometric Trace Regrouping Identity**:
integrating the diagonal sum $\sum_{\gamma \in \Gamma} F(x^{-1} \gamma x)$ of a continuous test
function $F : G \to \mathbb{C}$ over normalized Haar probability measure on a compact Hausdorff
group $G$ regroups into $\Gamma$-conjugacy classes weighted by `selbergConjugacyOrbitalIntegral`. -/
theorem selbergConjugacy_integral_sum_diag_eq_orbital_sum {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (Γ : Subgroup G) [Fintype Γ] [Fintype (ConjClasses Γ)]
    [∀ c : ConjClasses Γ, Fintype {γ : Γ // ConjClasses.mk γ = c}]
    {F : G → ℂ} (hF : Continuous F) :
    (let _ : MeasurableSpace G := borel G
      have _ : BorelSpace G := ⟨rfl⟩
      ∫ x, (∑ γ : Γ, F (x⁻¹ * γ.1 * x)) ∂(TauCeti.haarProb G)) =
      ∑ c : ConjClasses Γ,
        (Fintype.card {γ : Γ // ConjClasses.mk γ = c} : ℂ) *
          selbergConjugacyClassLift (fun γ : Γ ↦ selbergConjugacyOrbitalIntegral F γ.1)
            (fun δ γ ↦ by
              simp only [Subgroup.coe_mul, Subgroup.coe_inv]
              exact selbergConjugacyOrbitalIntegral_conj F δ.1 γ.1) c := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  dsimp only
  have hint : ∀ γ : Γ, Integrable (fun x : G ↦ F (x⁻¹ * γ.1 * x)) (TauCeti.haarProb G) :=
    fun γ ↦ by
      have hcont : Continuous (fun x : G ↦ F (x⁻¹ * γ.1 * x)) :=
        hF.comp ((continuous_inv.mul continuous_const).mul continuous_id)
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum Finset.univ fun γ _ ↦ hint γ]
  exact selbergConjugacy_sum_eq_sum_conjClasses fun δ γ ↦ by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    exact selbergConjugacyOrbitalIntegral_conj F δ.1 γ.1

end SelbergOrbitalRegrouping

/-! ### 4. Concrete Instantiations and Hypothesis-Sharpness Counterexamples -/

section WitnessesAndSharpness

/-- **Rank-One Definite Unitary Automorphic Quotient Multiplicity Bound**:
on $\mathrm{U}(J)(E) \backslash \mathrm{U}(J)(\mathbb{A}_{E^+})$ equipped with its canonical
normalized Borel Haar probability measure `rankOneUnitaryQuotientProbMeasure E hJ`, any orthonormal
family $w : \mathrm{Fin}\,N \to W$ of $\mathrm{U}(J)(E)$-invariant functions satisfying
$\int |\iota(u)|^2\,d\mu = C \|u\|^2$ ($C > 0$) and $\|\iota(u)(g)\| \le B \|u\|$ obeys
$(N : \mathbb{R}) \cdot C \le B^2$. -/
theorem quotientReproducing_rankOneUnitary_mul_le_sq (E : Type*) [Field E] [NumberField E]
    [IsCMField E] {J : Matrix (Fin 1) (Fin 1) E} (hJ : IsUnit J.det)
    {H₀ : Type*} [SeminormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] {W : Submodule ℂ H₀}
    (ι : W →ₗ[ℂ] (cmUnitaryGroup E J
      (AdeleRing (RingOfIntegers (maximalRealSubfield E)) (maximalRealSubfield E)) → ℂ))
    {C B : ℝ} (hC : 0 < C)
    (hinv : ∀ w : W, AutomorphicForm.IsLeftSubgroupInvariant (cmRatToAdelicU J).range (ι w))
    (hL2 : ∀ w : W,
      (let _ := cmUnitaryQuotientMeasurableSpace E J
        ∫ z, AutomorphicForm.leftCosetEval (cmRatToAdelicU J).range
          (fun g ↦ (‖ι w g‖ ^ 2 : ℝ)) z ∂(rankOneUnitaryQuotientProbMeasure E hJ)) =
        C * ‖w.1‖ ^ 2)
    (hB : ∀ u : W, ∀ g, ‖ι u g‖ ≤ B * ‖u.1‖)
    {N : ℕ} {w : Fin N → W} (hw : Orthonormal ℂ (fun j ↦ (w j).1)) :
    (N : ℝ) * C ≤ B ^ 2 ∧ (N : ℝ) ≤ B ^ 2 / C := by
  let _ := cmAdelicTensorTopology E
  let _ := cmUnitaryQuotientMeasurableSpace E J
  have hprob := (isRightInvariant_rankOneUnitaryQuotientProbMeasure E hJ).1
  have _ : IsProbabilityMeasure (rankOneUnitaryQuotientProbMeasure E hJ) := hprob
  have hbound := quotientReproducing_multiplicity_mul_le_sq_mul_measureReal
    (cmRatToAdelicU J).range (rankOneUnitaryQuotientProbMeasure E hJ) ι hC hinv hL2 hB hw
  simpa only [probReal_univ, mul_one] using hbound

/-- **Finite-Group Tightness of Godement's Multiplicity Bound**:
on any finite group $G$ equipped with counting measure over the trivial subgroup $\Gamma = \bot$,
the standard orthonormal basis of `EuclideanSpace ℂ G` realizes $C = 1$, $B = 1$, and exact
equality $|G| \cdot 1 = 1^2 \cdot \mu(\mathrm{univ})$ in Godement's bound. -/
theorem quotientReproducing_finiteGroup_tight (G : Type*) [Fintype G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] :
    ∃ (W : Submodule ℂ (EuclideanSpace ℂ G)) (ι : W →ₗ[ℂ] (G → ℂ))
      (w : Fin (Fintype.card G) → W),
      (∀ u : W, (∫ g : G, ‖ι u g‖ ^ 2 ∂(Measure.count : Measure G)) = 1 * ‖u.1‖ ^ 2) ∧
      (∀ u : W, ∀ g : G, ‖ι u g‖ ≤ 1 * ‖u.1‖) ∧
      Orthonormal ℂ (fun j ↦ (w j).1) ∧
      ((Fintype.card G : ℝ) * 1 = 1 ^ 2 * (Measure.count : Measure G).real Set.univ) := by
  classical
  let eG : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
  let ι : (⊤ : Submodule ℂ (EuclideanSpace ℂ G)) →ₗ[ℂ] (G → ℂ) :=
    { toFun := fun u g ↦ u.1.ofLp g
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let w : Fin (Fintype.card G) → (⊤ : Submodule ℂ (EuclideanSpace ℂ G)) :=
    fun j ↦ ⟨EuclideanSpace.single (eG j) (1 : ℂ), Submodule.mem_top⟩
  refine ⟨⊤, ι, w, ?_, ?_, ?_, ?_⟩
  · intro u
    rw [integral_fintype (Integrable.of_finite), one_mul, EuclideanSpace.norm_sq_eq]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul, ι]
    rfl
  · intro u g
    rw [one_mul]
    exact PiLp.norm_apply_le u.1 g
  · exact (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := G)).comp eG eG.injective
  · simp [Measure.real, Measure.count_univ]

/-- **Circle $S^1 = \mathbb{R} / \mathbb{Z}$ Tightness of Godement's Reproducing and Multiplicity
Bounds**: for every $N \in \mathbb{N}$, the $N$ Fourier modes $e^{2 \pi i j x}$ ($0 \le j < N$) in
$L^2(\mathbb{R} / \mathbb{Z}, \mu_{\mathrm{Haar}})$ form an orthonormal family on an $N$-dimensional
subspace $W_N$ where point evaluation satisfies $\|\iota(u)(x)\| \le \sqrt{N} \|u\|_{L^2}$ and
attains exact equality $\sum_{j = 0}^{N - 1} \|\iota(w_j)(0)\|^2 = (\sqrt{N})^2 = N$ at $x = 0$. -/
theorem quotientReproducing_circle_fourier_tight (N : ℕ) :
    let h1 : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    let μS1 : Measure (AddCircle (1 : ℝ)) := @AddCircle.haarAddCircle 1 h1
    ∃ (W : Submodule ℂ (Lp ℂ 2 μS1))
      (ι : W →ₗ[ℂ] (AddCircle (1 : ℝ) → ℂ))
      (w : Fin N → W),
      (∀ u : W, (∫ x, ‖ι u x‖ ^ 2 ∂μS1) = 1 * ‖u.1‖ ^ 2) ∧
      (∀ u : W, ∀ x : AddCircle (1 : ℝ), ‖ι u x‖ ≤ Real.sqrt (N : ℝ) * ‖u.1‖) ∧
      Orthonormal ℂ (fun j ↦ (w j).1) ∧
      (∑ j : Fin N, ‖ι (w j) 0‖ ^ 2 = (Real.sqrt (N : ℝ)) ^ 2) ∧
      ((N : ℝ) * 1 = (Real.sqrt (N : ℝ)) ^ 2 * μS1.real Set.univ) := by
  let h1 : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let μS1 : Measure (AddCircle (1 : ℝ)) := @AddCircle.haarAddCircle 1 h1
  have _ : Fact ((0 : ℝ) < 1) := h1
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := fact_one_le_two_ennreal
  let e_mode : Fin N → Lp ℂ 2 μS1 := fun j ↦ @fourierLp 1 h1 2 _ (j : ℤ)
  have he_orth : Orthonormal ℂ e_mode :=
    (@orthonormal_fourier 1 h1).comp (fun j : Fin N ↦ (j : ℤ))
      (fun i j hij ↦ Fin.ext (Int.ofNat.inj hij))
  let Φ_lin : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] Lp ℂ 2 μS1 :=
    { toFun := fun c ↦ ∑ j : Fin N, c.ofLp j • e_mode j
      map_add' := fun a b ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ add_smul (a.ofLp j) (b.ofLp j) (e_mode j)
      map_smul' := fun r a ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ mul_smul r (a.ofLp j) (e_mode j) }
  have hΦ_norm : ∀ c : EuclideanSpace ℂ (Fin N), ‖Φ_lin c‖ ^ 2 = ‖c‖ ^ 2 := fun c ↦ by
    rw [@norm_sq_eq_re_inner ℂ, RCLike.re_eq_complex_re,
      show Φ_lin c = ∑ j : Fin N, c.ofLp j • e_mode j from rfl,
      he_orth.inner_sum _ _ Finset.univ, Complex.re_sum, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hΦ_inj : Function.Injective Φ_lin := fun a b hab ↦ by
    have h0 : Φ_lin (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hsq : ‖a - b‖ ^ 2 = 0 := by
      rw [← hΦ_norm (a - b), h0, norm_zero, zero_pow two_ne_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  let W : Submodule ℂ (Lp ℂ 2 μS1) := LinearMap.range Φ_lin
  let eqv : EuclideanSpace ℂ (Fin N) ≃ₗ[ℂ] W := LinearEquiv.ofInjective Φ_lin hΦ_inj
  let eval_c : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] (AddCircle (1 : ℝ) → ℂ) :=
    { toFun := fun c x ↦ ∑ j : Fin N, c.ofLp j * @fourier 1 (j : ℤ) x
      map_add' := fun a b ↦ funext fun x ↦ by
        rw [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ add_mul (a.ofLp j) (b.ofLp j) _
      map_smul' := fun r a ↦ funext fun x ↦ by
        rw [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ mul_assoc r (a.ofLp j) _ }
  let ι : W →ₗ[ℂ] (AddCircle (1 : ℝ) → ℂ) := eval_c.comp eqv.symm.toLinearMap
  let w : Fin N → W := fun j ↦ eqv (EuclideanSpace.single j (1 : ℂ))
  have hw_coe : ∀ j : Fin N, (w j).1 = e_mode j := fun j ↦ by
    change ∑ k : Fin N, (EuclideanSpace.single j (1 : ℂ)).ofLp k • e_mode k = e_mode j
    rw [Finset.sum_eq_single j
      (fun k _ hkj ↦ by simp [hkj])
      (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
    simp
  refine ⟨W, ι, w, ?_, ?_, ?_, ?_, ?_⟩
  · -- L^2 norm identity: ι u agrees μS1-a.e. with u.1
    intro u
    let c := eqv.symm u
    have huc : Φ_lin c = u.1 := congrArg Subtype.val (eqv.apply_symm_apply u)
    have hae : (u.1 : AddCircle (1 : ℝ) → ℂ) =ᵐ[μS1] ι u := by
      rw [← huc]
      have h1_ae : ∀ j : Fin N,
          ((c.ofLp j • e_mode j : Lp ℂ 2 μS1) : AddCircle (1 : ℝ) → ℂ) =ᵐ[μS1]
            fun x ↦ c.ofLp j * @fourier 1 (j : ℤ) x := fun j ↦
        (Lp.coeFn_smul (c.ofLp j) (e_mode j)).trans
          ((@coeFn_fourierLp 1 h1 2 _ (j : ℤ)).mono fun x hx ↦ by
            dsimp only
            rw [Pi.smul_apply, smul_eq_mul, hx])
      have hsum_ae : ∀ s : Finset (Fin N),
          ((∑ j ∈ s, c.ofLp j • e_mode j : Lp ℂ 2 μS1) : AddCircle (1 : ℝ) → ℂ) =ᵐ[μS1]
            fun x ↦ ∑ j ∈ s, c.ofLp j * @fourier 1 (j : ℤ) x := fun s ↦ by
        classical
        refine Finset.induction_on s ?_ fun j t hjt iht ↦ ?_
        · exact (Lp.coeFn_zero ℂ 2 μS1).mono fun _ _ ↦ by simp
        · rw [Finset.sum_insert hjt]
          refine (Lp.coeFn_add _ _).trans (((h1_ae j).add iht).mono fun x hx ↦ ?_)
          dsimp only
          rw [Finset.sum_insert hjt]
          exact hx
      exact hsum_ae Finset.univ
    have hint_ae : (fun x ↦ ‖ι u x‖ ^ 2) =ᵐ[μS1] fun x ↦ RCLike.re ⟪u.1 x, u.1 x⟫_ℂ := by
      refine hae.mono fun x hx ↦ ?_
      dsimp only
      rw [← hx, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.re_eq_complex_re]
      change ‖u.1 x‖ ^ 2 = ((‖u.1 x‖ : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have h1_re : (∫ a, RCLike.re ⟪u.1 a, u.1 a⟫_ℂ ∂μS1) =
        RCLike.re (∫ a, ⟪u.1 a, u.1 a⟫_ℂ ∂μS1) :=
      integral_re (L2.integrable_inner u.1 u.1)
    have h2_re : ‖u.1‖ ^ 2 = RCLike.re (∫ a, ⟪u.1 a, u.1 a⟫_ℂ ∂μS1) :=
      @norm_sq_eq_re_inner ℂ _ _ _ _ u.1
    rw [one_mul, integral_congr_ae hint_ae, h1_re, h2_re]
  · -- Pointwise Cauchy–Schwarz evaluation bound ‖ι u x‖ ≤ √N ‖u.1‖
    intro u x
    let c := eqv.symm u
    have huc : ‖c‖ ^ 2 = ‖u.1‖ ^ 2 := by
      rw [← hΦ_norm c, show Φ_lin c = u.1 from congrArg Subtype.val (eqv.apply_symm_apply u)]
    have huc_norm : ‖c‖ = ‖u.1‖ :=
      (sq_eq_sq₀ (norm_nonneg c) (norm_nonneg u.1)).mp huc
    have hsum_le : (∑ j : Fin N, ‖c.ofLp j‖) ^ 2 ≤ (N : ℝ) * ∑ j : Fin N, ‖c.ofLp j‖ ^ 2 := by
      have hlagrange :
          (N : ℝ) * (∑ j : Fin N, ‖c.ofLp j‖ ^ 2) - (∑ j : Fin N, ‖c.ofLp j‖) ^ 2 =
            ((2 : ℝ))⁻¹ * ∑ i : Fin N, ∑ j : Fin N, (‖c.ofLp i‖ - ‖c.ofLp j‖) ^ 2 := by
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      have hnonneg :
          0 ≤ ((2 : ℝ))⁻¹ * ∑ i : Fin N, ∑ j : Fin N, (‖c.ofLp i‖ - ‖c.ofLp j‖) ^ 2 :=
        mul_nonneg (by norm_num)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith
    have hcs : ∑ j : Fin N, ‖c.ofLp j‖ ≤ Real.sqrt (N : ℝ) * ‖c‖ := by
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun j _ ↦ norm_nonneg (c.ofLp j)),
        ← Real.sqrt_sq (norm_nonneg c), ← Real.sqrt_mul (Nat.cast_nonneg N),
        EuclideanSpace.norm_sq_eq]
      exact Real.sqrt_le_sqrt hsum_le
    calc
      ‖ι u x‖ = ‖∑ j : Fin N, c.ofLp j * @fourier 1 (j : ℤ) x‖ := rfl
      _ ≤ ∑ j : Fin N, ‖c.ofLp j * @fourier 1 (j : ℤ) x‖ := norm_sum_le _ _
      _ = ∑ j : Fin N, ‖c.ofLp j‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
      _ ≤ Real.sqrt (N : ℝ) * ‖c‖ := hcs
      _ = Real.sqrt (N : ℝ) * ‖u.1‖ := by rw [huc_norm]
  · simpa only [hw_coe] using he_orth
  · have h0 : ∀ j : Fin N, ι (w j) 0 = 1 := fun j ↦ by
      change eval_c (eqv.symm (eqv (EuclideanSpace.single j (1 : ℂ)))) 0 = 1
      rw [eqv.symm_apply_apply]
      change ∑ k : Fin N, (EuclideanSpace.single j (1 : ℂ)).ofLp k * @fourier 1 (k : ℤ) 0 = 1
      rw [Finset.sum_eq_single j
        (fun k _ hkj ↦ by simp [hkj])
        (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
      rw [fourier_eval_zero]
      simp
    simp only [h0, norm_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Real.sq_sqrt (Nat.cast_nonneg N)]
  · rw [Real.sq_sqrt (Nat.cast_nonneg N), probReal_univ]

/-- **Sharpness of Finite Quotient Volume (`μU Set.univ < ⊤`) in Godement's Multiplicity Bound**:
on the infinite-volume group $G = \mathrm{Multiplicative}\,\mathbb{Z}$ with $\Gamma = \bot$ and
counting measure $\mu(\mathrm{univ}) = \infty$, a single Hilbert space
$H_0 = L^2(\mathrm{Multiplicative}\,\mathbb{Z}, \mathrm{count})$ carries an exact linear evaluation
map $\iota$ with $C = 1$ and uniform bound $B = 1$ (`‖ι u g‖ ≤ 1 * ‖u‖`) together with an
**infinite** `ℕ`-indexed orthonormal sequence of wavepackets (so orthonormal families of every
finite size $N$ exist in $H_0$). -/
theorem quotientReproducing_infinite_measure_unbounded_orthonormal :
    let μZ : Measure (Multiplicative ℤ) := Measure.count
    μZ Set.univ = ⊤ ∧
      ∃ (ι : (⊤ : Submodule ℂ (Lp ℂ 2 μZ)) →ₗ[ℂ] (Multiplicative ℤ → ℂ))
        (e : ℕ → (⊤ : Submodule ℂ (Lp ℂ 2 μZ))),
        (∀ u, (∫ g, ‖ι u g‖ ^ 2 ∂μZ) = 1 * ‖u.1‖ ^ 2) ∧
        (∀ u g, ‖ι u g‖ ≤ 1 * ‖u.1‖) ∧
        Orthonormal ℂ (fun n ↦ (e n).1) := by
  let μZ : Measure (Multiplicative ℤ) := Measure.count
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := fact_one_le_two_ennreal
  refine ⟨by simp, ?_⟩
  have hae_iff : ∀ {f₁ f₂ : Multiplicative ℤ → ℂ}, (f₁ =ᵐ[μZ] f₂) → ∀ g, f₁ g = f₂ g := by
    intro f₁ f₂ h g
    by_contra hne
    have hzero : μZ {x | f₁ x ≠ f₂ x} = 0 := ae_iff.mp h
    have hmem : ({g} : Set (Multiplicative ℤ)) ⊆ {x | f₁ x ≠ f₂ x} :=
      Set.singleton_subset_iff.mpr hne
    have h1 : (1 : ℝ≥0∞) ≤ 0 := by
      calc
        (1 : ℝ≥0∞) = μZ {g} := (Measure.count_singleton g).symm
        _ ≤ μZ {x | f₁ x ≠ f₂ x} := measure_mono hmem
        _ = 0 := hzero
    exact zero_lt_one.not_ge h1
  let ι : (⊤ : Submodule ℂ (Lp ℂ 2 μZ)) →ₗ[ℂ] (Multiplicative ℤ → ℂ) :=
    { toFun := fun u g ↦ u.1 g
      map_add' := fun u₁ u₂ ↦ funext (hae_iff (Lp.coeFn_add u₁.1 u₂.1))
      map_smul' := fun c u ↦ funext (hae_iff (Lp.coeFn_smul c u.1)) }
  let pt : ℕ → Multiplicative ℤ := fun n ↦ Multiplicative.ofAdd (n : ℤ)
  have hpt_inj : Function.Injective pt := fun m n h ↦
    Int.ofNat.inj (Multiplicative.ofAdd.injective h)
  have hsing_meas : ∀ n : ℕ, MeasurableSet ({pt n} : Set (Multiplicative ℤ)) :=
    fun _ ↦ MeasurableSet.singleton _
  have hsing_fin : ∀ n : ℕ, μZ {pt n} ≠ ⊤ := fun n ↦ by
    dsimp only [μZ]
    rw [Measure.count_singleton]
    exact ENNReal.one_ne_top
  let e : ℕ → (⊤ : Submodule ℂ (Lp ℂ 2 μZ)) :=
    fun n ↦ ⟨indicatorConstLp 2 (hsing_meas n) (hsing_fin n) (1 : ℂ), Submodule.mem_top⟩
  refine ⟨ι, e, ?_, ?_, ?_⟩
  · intro u
    have hre : (fun g ↦ ‖ι u g‖ ^ 2) = fun g ↦ RCLike.re ⟪u.1 g, u.1 g⟫_ℂ := funext fun g ↦ by
      dsimp only [ι]
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.re_eq_complex_re]
      change ‖u.1 g‖ ^ 2 = ((‖u.1 g‖ : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have h1_re : (∫ g, RCLike.re ⟪u.1 g, u.1 g⟫_ℂ ∂μZ) =
        RCLike.re (∫ g, ⟪u.1 g, u.1 g⟫_ℂ ∂μZ) :=
      integral_re (L2.integrable_inner u.1 u.1)
    have h2_re : ‖u.1‖ ^ 2 = RCLike.re (∫ g, ⟪u.1 g, u.1 g⟫_ℂ ∂μZ) :=
      @norm_sq_eq_re_inner ℂ _ _ _ _ u.1
    rw [one_mul, hre, h1_re, h2_re]
  · intro u g
    have hre : (fun x ↦ ‖u.1 x‖ ^ 2) = fun x ↦ RCLike.re ⟪u.1 x, u.1 x⟫_ℂ := funext fun x ↦ by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.re_eq_complex_re]
      change ‖u.1 x‖ ^ 2 = ((‖u.1 x‖ : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hint : Integrable (fun x ↦ ‖u.1 x‖ ^ 2) μZ := by
      rw [hre]
      exact (L2.integrable_inner u.1 u.1).re
    have hle_sq : ‖u.1 g‖ ^ 2 ≤ ‖u.1‖ ^ 2 := by
      have h1_re : (∫ x, RCLike.re ⟪u.1 x, u.1 x⟫_ℂ ∂μZ) =
          RCLike.re (∫ x, ⟪u.1 x, u.1 x⟫_ℂ ∂μZ) :=
        integral_re (L2.integrable_inner u.1 u.1)
      have h2_re : ‖u.1‖ ^ 2 = RCLike.re (∫ x, ⟪u.1 x, u.1 x⟫_ℂ ∂μZ) :=
        @norm_sq_eq_re_inner ℂ _ _ _ _ u.1
      have hnorm_int : (∫ x, ‖u.1 x‖ ^ 2 ∂μZ) = ‖u.1‖ ^ 2 := by
        rw [hre, h1_re, h2_re]
      rw [← hnorm_int]
      have hsing_int :
          (∫ x in ({g} : Set (Multiplicative ℤ)), ‖u.1 x‖ ^ 2 ∂μZ) = ‖u.1 g‖ ^ 2 := by
        dsimp only [μZ]
        rw [integral_singleton, Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
      rw [← hsing_int]
      exact setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    rw [one_mul, ← Real.sqrt_sq (norm_nonneg (ι u g)), ← Real.sqrt_sq (norm_nonneg u.1)]
    exact Real.sqrt_le_sqrt hle_sq
  · rw [orthonormal_iff_ite]
    intro m n
    dsimp only [e]
    rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one (hsing_meas m) (hsing_meas n)
      (hμs := hsing_fin m) (hμt := hsing_fin n)]
    by_cases hmn : m = n
    · subst hmn
      simp only [Set.inter_self, ↓reduceIte]
      dsimp only [μZ, Measure.real]
      rw [Measure.count_singleton, ENNReal.toReal_one, RCLike.ofReal_one]
    · have hdisj : ({pt m} : Set (Multiplicative ℤ)) ∩ {pt n} = ∅ :=
        Set.Subset.antisymm
          (fun x ⟨hxm, hxn⟩ ↦ (hmn (hpt_inj (hxm.symm.trans hxn))).elim)
          (Set.empty_subset _)
      simp [hdisj, hmn, Measure.real]

/-- **Sharpness of the `Orthonormal` Hypothesis in Godement's Multiplicity Bound**:
dropping pairwise orthogonality while keeping unit vectors `‖(w j).1‖ = 1`, probability quotient
measure `μU.real Set.univ = 1`, `C = 1`, and `B = 1` makes `(N : ℝ) * C = N > B ^ 2 * 1` for every
`N ≥ 2`. -/
theorem quotientReproducing_not_orthonormal_unbounded {N : ℕ} (hN : 2 ≤ N) :
    let μ₁ : Measure (AutomorphicForm.RightCosetQuotient (⊤ : Subgroup Unit)) :=
      compactGroupCosetProbMeasure (⊤ : Subgroup Unit)
    ∃ (W : Submodule ℂ ℂ) (ι : W →ₗ[ℂ] (Unit → ℂ)) (w : Fin N → W),
      (∀ u : W, AutomorphicForm.IsLeftSubgroupInvariant (⊤ : Subgroup Unit) (ι u)) ∧
      (∀ u : W,
        (∫ z, AutomorphicForm.leftCosetEval (⊤ : Subgroup Unit)
          (fun g ↦ (‖ι u g‖ ^ 2 : ℝ)) z ∂μ₁) = 1 * ‖u.1‖ ^ 2) ∧
      (∀ u : W, ∀ g : Unit, ‖ι u g‖ ≤ 1 * ‖u.1‖) ∧
      (∀ j : Fin N, ‖(w j).1‖ = 1) ∧
      1 ^ 2 * μ₁.real Set.univ < (N : ℝ) * 1 := by
  let μ₁ : Measure (AutomorphicForm.RightCosetQuotient (⊤ : Subgroup Unit)) :=
    compactGroupCosetProbMeasure (⊤ : Subgroup Unit)
  have hprob : IsProbabilityMeasure μ₁ :=
    (isRightInvariantProb_compactGroupCosetProbMeasure (⊤ : Subgroup Unit)).1
  have _ : IsProbabilityMeasure μ₁ := hprob
  let ι : (⊤ : Submodule ℂ ℂ) →ₗ[ℂ] (Unit → ℂ) :=
    { toFun := fun u _ ↦ u.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let w : Fin N → (⊤ : Submodule ℂ ℂ) := fun _ ↦ ⟨1, Submodule.mem_top⟩
  refine ⟨⊤, ι, w, fun _ _ _ _ ↦ rfl, ?_, fun u _ ↦ by simp [ι], fun _ ↦ by simp [w], ?_⟩
  · intro u
    have hconst : AutomorphicForm.leftCosetEval (⊤ : Subgroup Unit)
        (fun g ↦ (‖ι u g‖ ^ 2 : ℝ)) = fun _ ↦ ‖u.1‖ ^ 2 :=
      funext fun z ↦ Quotient.inductionOn z fun g ↦
        AutomorphicForm.leftCosetEval_mk (fun _ _ _ ↦ rfl) g
    rw [hconst, integral_const, probReal_univ, one_smul, one_mul]
  · rw [probReal_univ]
    have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith

/-- **Sharpness of Unitarity in `compactFixedProj_isSelfAdjoint` and
`norm_compactFixedProj_le_one`**: for a non-unitary involutive representation of `ℤˣ` on
`EuclideanSpace ℂ (Fin 2)` given by the shear reflection
$\begin{pmatrix} 1 & 2 \\ 0 & -1 \end{pmatrix}$, the finite-subgroup averaging projection
`compactFixedProj` has operator norm strictly greater than $1$ and is not self-adjoint. -/
theorem compactFixedProj_nonunitary_norm_gt_one :
    ∃ (K : Subgroup ℤˣ) (_ : Fintype K)
      (π : ContRepresentation ℂ ℤˣ (EuclideanSpace ℂ (Fin 2))),
      1 < ‖compactFixedProj π K‖ ∧ ¬ IsSelfAdjoint (compactFixedProj π K) := by
  let _ : Fintype (⊤ : Subgroup ℤˣ) :=
    Fintype.ofEquiv ℤˣ Subgroup.topEquiv.symm.toEquiv
  let S_lin : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ if i = 0 then v.ofLp 0 + 2 * v.ofLp 1 else -v.ofLp 1
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by
        ext i; fin_cases i <;> simp; ring }
  let S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := S_lin.toContinuousLinearMap
  have hS_sq : S * S = 1 := by
    ext v i
    change S_lin (S_lin v) i = v i
    fin_cases i <;> simp [S_lin]
  have hneg1_ne : (-1 : ℤˣ) ≠ 1 := fun h ↦ by
    have hv : (-1 : ℤ) = 1 := congrArg Units.val h
    norm_num at hv
  let hom : ℤˣ →* (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    { toFun := fun g ↦ if g = 1 then 1 else S
      map_one' := by simp
      map_mul' := fun a b ↦ by
        rcases Int.units_eq_one_or a with rfl | rfl <;>
          rcases Int.units_eq_one_or b with rfl | rfl
        · simp
        · simp [hneg1_ne]
        · simp [hneg1_ne]
        · have hprod : (-1 : ℤˣ) * (-1 : ℤˣ) = 1 := Units.ext (by norm_num)
          simp [hprod, hneg1_ne, hS_sq] }
  let π : ContRepresentation ℂ ℤˣ (EuclideanSpace ℂ (Fin 2)) :=
    ContRepresentation.ofMonoidHom hom
  have hP_apply : ∀ u : EuclideanSpace ℂ (Fin 2),
      compactFixedProj π ⊤ u =
        WithLp.toLp 2 (fun i ↦ if i = 0 then u.ofLp 0 + u.ofLp 1 else 0) := by
    intro u
    rw [compactFixedProj_apply]
    let g₀ : (⊤ : Subgroup ℤˣ) := ⟨1, trivial⟩
    let g₁ : (⊤ : Subgroup ℤˣ) := ⟨-1, trivial⟩
    have hg_ne : g₀ ≠ g₁ := fun h ↦ hneg1_ne (congrArg Subtype.val h).symm
    have huniv : (Finset.univ : Finset (⊤ : Subgroup ℤˣ)) = {g₀, g₁} := by
      ext ⟨g, _⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases Int.units_eq_one_or g with rfl | rfl
      · left; rfl
      · right; rfl
    have hcard : Fintype.card (⊤ : Subgroup ℤˣ) = 2 := by
      rw [← Finset.card_univ, huniv, Finset.card_pair hg_ne]
    rw [hcard, huniv, Finset.sum_pair hg_ne]
    have hπ0 : π g₀.1 u = u := by change hom 1 u = u; simp [hom]
    have hπ1 : π g₁.1 u = S_lin u := by change hom (-1) u = S_lin u; simp [hom, hneg1_ne, S]
    rw [hπ0, hπ1]
    ext i; fin_cases i <;> simp [S_lin]; ring
  refine ⟨⊤, inferInstance, π, ?_, ?_⟩
  · let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    have hv_norm_sq : ‖v‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v]; norm_num
    have hPv_norm_sq : ‖compactFixedProj π ⊤ v‖ ^ 2 = 4 := by
      rw [hP_apply v, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v]; norm_num
    have hle_op : ‖compactFixedProj π ⊤ v‖ ≤ ‖compactFixedProj π ⊤‖ * ‖v‖ :=
      (compactFixedProj π ⊤).le_opNorm v
    have hnn_rhs : 0 ≤ ‖compactFixedProj π ⊤‖ * ‖v‖ :=
      mul_nonneg (norm_nonneg (compactFixedProj π ⊤)) (norm_nonneg v)
    have hsq_le : ‖compactFixedProj π ⊤ v‖ ^ 2 ≤ ‖compactFixedProj π ⊤‖ ^ 2 * ‖v‖ ^ 2 := by
      calc
        ‖compactFixedProj π ⊤ v‖ ^ 2 ≤ (‖compactFixedProj π ⊤‖ * ‖v‖) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (compactFixedProj π ⊤ v), hnn_rhs]) hle_op
        _ = ‖compactFixedProj π ⊤‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2
    rw [hv_norm_sq, hPv_norm_sq] at hsq_le
    nlinarith [norm_nonneg (compactFixedProj π ⊤)]
  · intro hsa
    rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint] at hsa
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
    have hadj := ContinuousLinearMap.adjoint_inner_left (compactFixedProj π ⊤) e₁ e₀
    rw [hsa, hP_apply e₁, hP_apply e₀] at hadj
    have hPe₁ :
        WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then e₁.ofLp 0 + e₁.ofLp 1 else 0) = e₀ := by
      ext i; fin_cases i <;> simp [e₀, e₁]
    have hPe₀ :
        WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then e₀.ofLp 0 + e₀.ofLp 1 else 0) = e₀ := by
      ext i; fin_cases i <;> simp [e₀]
    rw [hPe₁, hPe₀] at hadj
    have h01 : ⟪e₀, e₁⟫_ℂ = 0 := by rw [EuclideanSpace.inner_single_left]; simp [e₁]
    have h00 : ⟪e₀, e₀⟫_ℂ = 1 := by rw [EuclideanSpace.inner_single_left]; simp [e₀]
    rw [h01, h00] at hadj
    exact zero_ne_one hadj

end WitnessesAndSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
