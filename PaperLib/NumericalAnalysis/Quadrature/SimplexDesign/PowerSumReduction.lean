module

public import PaperLib.NumericalAnalysis.Quadrature.SimplexDesign.OrbitSymmetry
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.GroupTheory.Perm.Fin
import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basis

/-!
# Power-Sum Quotient Reduction on the Simplex Hyperplane

Algebraic reduction modulo the affine simplex hyperplane relation $\sum_{i=1}^d x_i - 1$ for
symmetric polynomials on $\Delta^{d-1} \subset \mathbb{R}^d =
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$:

1. **Simplex hyperplane ideal and quotient algebra**:
   `PaperLib.Quadrature.simplexHyperplaneIdeal`, `PaperLib.Quadrature.SimplexHyperplaneQuotient`,
   and `PaperLib.Quadrature.toSimplexHyperplaneQuotient`, with $p_1 \equiv 1$ in $V$ and
   invariance of `simplexEval` on `Convex.simplexHyperplane (Fin d)` and integrals against
   `simplexProbMeasure d`.
2. **Sum-normalization syzygy**: $\sum_{j=1}^d F_G(\mathbf{k} + \delta_j) = p_1 F_G(\mathbf{k})$
   and $F_G(\mathbf{k}) \equiv \sum_{j=1}^d F_G(\mathbf{k} + \delta_j)$ in $V$.
3. **Power-sum quotient subspace and low-degree reduction**:
   `PaperLib.Quadrature.powerSumQuotientSpan` ($\mathrm{span}_{\mathbb{R}}\{1, p_2, \dots, p_t\}
   \le V$), its match with $\mathrm{span}_{\mathbb{R}}\{F_{\mathcal{S}_d}(j\delta_{i_0}) :
   j \le t\}$ ($d \ge 1$), membership for $\mathcal{S}_d$-symmetric polynomials of degree $\le t$
   when $t \le 3$, $d = 2$, or ($d = 3$ and $t \le 5$), and cubature transfer across
   `powerSumQuotientSpan`.

## Main declarations

* `PaperLib.Quadrature.simplexHyperplaneIdeal`,
  `PaperLib.Quadrature.SimplexHyperplaneQuotient`,
  `PaperLib.Quadrature.toSimplexHyperplaneQuotient`,
  `PaperLib.Quadrature.toSimplexHyperplaneQuotient_psum_one`,
  `PaperLib.Quadrature.simplexEval_eq_of_toSimplexHyperplaneQuotient_eq`,
  `PaperLib.Quadrature.integral_simplexEval_eq_of_toSimplexHyperplaneQuotient_eq`.
* `PaperLib.Quadrature.symmMonomial_sum_add_single_eq_psum_one_mul`,
  `PaperLib.Quadrature.toSimplexHyperplaneQuotient_symmMonomial_eq_sum_add_single`.
* `PaperLib.Quadrature.powerSumQuotientSpan`,
  `PaperLib.Quadrature.powerSumQuotientSpan_eq_span_symmMonomial_top_single`,
  `PaperLib.Quadrature.toSimplexHyperplaneQuotient_mem_powerSumQuotientSpan_of_le_three`,
  `PaperLib.Quadrature.toSimplexHyperplaneQuotient_mem_powerSumQuotientSpan_two`,
  `PaperLib.Quadrature.toSimplexHyperplaneQuotient_mem_powerSumQuotientSpan_three_of_le_five`,
  `PaperLib.Quadrature.toSimplexHyperplaneQuotient_mem_powerSumQuotientSpan`,
  `PaperLib.Quadrature.avg_simplexEval_eq_integral_of_mem_powerSumQuotientSpan`.

## References

* C. F. Dunkl and Y. Xu, *Orthogonal Polynomials of Several Variables*, 2nd ed.,
  Cambridge University Press (2014), doi:10.1017/cbo9781107786134.
* M. S. Baladram, *On Explicit Construction of Simplex t-designs*,
  Interdisciplinary Information Sciences **24** (2018), 181–184, doi:10.4036/iis.2018.s.02.
* J. Czartowski, *Comment and correction for "On Explicit Construction of Simplex t-designs"
  by M. S. Baladram*, arXiv:2505.05894 (2025).
-/

public section

noncomputable section

open Finset MeasureTheory MvPolynomial TauCeti
open scoped BigOperators

namespace PaperLib.Quadrature

/-! ### 1. Simplex Hyperplane Ideal and Quotient Algebra -/

/-- The affine hyperplane ideal
$\bigl(\sum_{i=1}^d x_i - 1\bigr) \trianglelefteq \mathbb{R}[x_1, \dots, x_d]$. -/
@[expose]
def simplexHyperplaneIdeal (d : ℕ) : Ideal (MvPolynomial (Fin d) ℝ) :=
  Ideal.span {MvPolynomial.psum (Fin d) ℝ 1 - 1}

/-- Definitional unfolding of `PaperLib.Quadrature.simplexHyperplaneIdeal`. -/
theorem simplexHyperplaneIdeal_def (d : ℕ) :
    simplexHyperplaneIdeal d = Ideal.span {MvPolynomial.psum (Fin d) ℝ 1 - 1} := by exact rfl

/-- Membership in `PaperLib.Quadrature.simplexHyperplaneIdeal` is divisibility by
$p_1 - 1$. -/
@[grind =]
theorem mem_simplexHyperplaneIdeal_iff {d : ℕ} {P : MvPolynomial (Fin d) ℝ} :
    P ∈ simplexHyperplaneIdeal d ↔ MvPolynomial.psum (Fin d) ℝ 1 - 1 ∣ P := by
  rw [simplexHyperplaneIdeal_def, Ideal.mem_span_singleton]

/-- The quotient $\mathbb{R}$-algebra
$V = \mathbb{R}[x_1, \dots, x_d] / \bigl(\sum_{i=1}^d x_i - 1\bigr)$. -/
abbrev SimplexHyperplaneQuotient (d : ℕ) : Type :=
  MvPolynomial (Fin d) ℝ ⧸ simplexHyperplaneIdeal d

/-- Canonical $\mathbb{R}$-algebra quotient map
$\mathbb{R}[x_1, \dots, x_d] \to V = \mathbb{R}[x_1, \dots, x_d] / (p_1 - 1)$. -/
@[expose]
def toSimplexHyperplaneQuotient (d : ℕ) :
    MvPolynomial (Fin d) ℝ →ₐ[ℝ] SimplexHyperplaneQuotient d :=
  Ideal.Quotient.mkₐ ℝ (simplexHyperplaneIdeal d)

/-- Definitional unfolding of `PaperLib.Quadrature.toSimplexHyperplaneQuotient`. -/
theorem toSimplexHyperplaneQuotient_def (d : ℕ) :
    toSimplexHyperplaneQuotient d = Ideal.Quotient.mkₐ ℝ (simplexHyperplaneIdeal d) := by exact rfl

/-- The canonical quotient map `toSimplexHyperplaneQuotient d` is surjective. -/
theorem toSimplexHyperplaneQuotient_surjective (d : ℕ) :
    Function.Surjective (toSimplexHyperplaneQuotient d) := by
  exact (Ideal.Quotient.mkₐ_surjective ℝ (simplexHyperplaneIdeal d))

/-- A polynomial maps to zero in `SimplexHyperplaneQuotient d` if and only if it belongs to
`simplexHyperplaneIdeal d`. -/
@[simp, grind =]
theorem toSimplexHyperplaneQuotient_eq_zero_iff {d : ℕ} {P : MvPolynomial (Fin d) ℝ} :
    toSimplexHyperplaneQuotient d P = 0 ↔ P ∈ simplexHyperplaneIdeal d := by
  rw [toSimplexHyperplaneQuotient_def, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]

/-- Two polynomials have the same image in `SimplexHyperplaneQuotient d` if and only if their
difference belongs to `simplexHyperplaneIdeal d`. -/
theorem toSimplexHyperplaneQuotient_eq_iff {d : ℕ} {P Q : MvPolynomial (Fin d) ℝ} :
    toSimplexHyperplaneQuotient d P = toSimplexHyperplaneQuotient d Q ↔
      P - Q ∈ simplexHyperplaneIdeal d := by
  rw [← sub_eq_zero, ← map_sub, toSimplexHyperplaneQuotient_eq_zero_iff]

/-- In `SimplexHyperplaneQuotient d`, the first power sum $p_1 = \sum_{i=1}^d x_i$ reduces to
$1$. -/
theorem toSimplexHyperplaneQuotient_psum_one (d : ℕ) :
    toSimplexHyperplaneQuotient d (MvPolynomial.psum (Fin d) ℝ 1) = 1 := by
  rw [← map_one (toSimplexHyperplaneQuotient d), toSimplexHyperplaneQuotient_eq_iff,
    simplexHyperplaneIdeal_def]
  exact Ideal.subset_span rfl

/-- Evaluating $p_1 = \sum_{i=1}^d x_i$ at any point of `Convex.simplexHyperplane (Fin d)` yields
$1$. -/
theorem simplexEval_psum_one_of_mem_simplexHyperplane {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Convex.simplexHyperplane (Fin d)) :
    simplexEval (MvPolynomial.psum (Fin d) ℝ 1) x = 1 := by
  rw [MvPolynomial.psum, simplexEval_sum]; simp_rw [pow_one, simplexEval_X]
  exact Convex.mem_simplexHyperplane_iff.mp hx

/-- Every polynomial in `simplexHyperplaneIdeal d` vanishes identically on
`Convex.simplexHyperplane (Fin d)`. -/
theorem simplexEval_eq_zero_of_mem_simplexHyperplaneIdeal {d : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : P ∈ simplexHyperplaneIdeal d) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Convex.simplexHyperplane (Fin d)) : simplexEval P x = 0 := by
  obtain ⟨Q, rfl⟩ := mem_simplexHyperplaneIdeal_iff.mp hP
  rw [simplexEval_mul, simplexEval_sub, simplexEval_psum_one_of_mem_simplexHyperplane hx,
    simplexEval_one, sub_self, zero_mul]

/-- Polynomials with the same residue class in `SimplexHyperplaneQuotient d` evaluate identically
at every point of `Convex.simplexHyperplane (Fin d)`. -/
theorem simplexEval_eq_of_toSimplexHyperplaneQuotient_eq {d : ℕ} {P Q : MvPolynomial (Fin d) ℝ}
    (hPQ : toSimplexHyperplaneQuotient d P = toSimplexHyperplaneQuotient d Q)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Convex.simplexHyperplane (Fin d)) :
    simplexEval P x = simplexEval Q x := by
  rw [← sub_eq_zero, ← simplexEval_sub]
  exact simplexEval_eq_zero_of_mem_simplexHyperplaneIdeal
    (toSimplexHyperplaneQuotient_eq_iff.mp hPQ) hx

/-- Polynomials with the same residue class in `SimplexHyperplaneQuotient d` have the same integral
against `simplexProbMeasure d`. -/
theorem integral_simplexEval_eq_of_toSimplexHyperplaneQuotient_eq {d : ℕ}
    {P Q : MvPolynomial (Fin d) ℝ}
    (hPQ : toSimplexHyperplaneQuotient d P = toSimplexHyperplaneQuotient d Q) :
    ∫ y, simplexEval P y ∂(simplexProbMeasure d) =
      ∫ y, simplexEval Q y ∂(simplexProbMeasure d) := by
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_simplexHyperplane_simplexProbMeasure d] with y hy
  exact simplexEval_eq_of_toSimplexHyperplaneQuotient_eq hPQ hy

/-! ### 2. Sum-Normalization Syzygy -/

/-- Polynomial identity underlying the sum-normalization syzygy: for every subgroup
$G \le \mathcal{S}_d$ and exponent tuple $\mathbf{k} \in \mathbb{N}^d$,
$\sum_{j=1}^d F_G(\mathbf{k} + \delta_j) = p_1 F_G(\mathbf{k})$. -/
theorem symmMonomial_sum_add_single_eq_psum_one_mul {d : ℕ}
    (G : Subgroup (Equiv.Perm (Fin d))) (k : Fin d → ℕ) :
    (∑ j : Fin d, symmMonomial G (fun i ↦ k i + if i = j then 1 else 0)) =
      MvPolynomial.psum (Fin d) ℝ 1 * symmMonomial G k := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hlhs : (∑ j : Fin d, symmMonomial G (fun i ↦ k i + if i = j then 1 else 0)) =
      ∑ π : G, ∑ j : Fin d,
        monomial (Finsupp.equivFunOnFinite.symm
          (permActExp π.1 (fun i ↦ k i + if i = j then 1 else 0))) (1 : ℝ) := by
    simp_rw [symmMonomial_def]; exact Finset.sum_comm
  have hrhs : MvPolynomial.psum (Fin d) ℝ 1 * symmMonomial G k =
      ∑ π : G, ∑ r : Fin d, (X r : MvPolynomial (Fin d) ℝ) *
        monomial (Finsupp.equivFunOnFinite.symm (permActExp π.1 k)) (1 : ℝ) := by
    rw [MvPolynomial.psum, symmMonomial_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by rw [pow_one]
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [← Fintype.sum_equiv π.1
    (fun r : Fin d ↦ monomial (Finsupp.equivFunOnFinite.symm
      (permActExp π.1 (fun i ↦ k i + if i = π.1 r then 1 else 0))) (1 : ℝ))
    (fun j : Fin d ↦ monomial (Finsupp.equivFunOnFinite.symm
      (permActExp π.1 (fun i ↦ k i + if i = j then 1 else 0))) (1 : ℝ)) (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hXr : (X r : MvPolynomial (Fin d) ℝ) = monomial (Finsupp.single r 1) (1 : ℝ) := by
    rw [← pow_one (X r : MvPolynomial (Fin d) ℝ), X_pow_eq_monomial]
  rw [hXr, monomial_mul_monomial, one_mul]
  refine congrArg (fun m ↦ monomial m (1 : ℝ)) (Finsupp.ext fun i ↦ ?_)
  have heq : (π.1 i = π.1 r) ↔ (r = i) := (π.1.injective.eq_iff).trans eq_comm
  simp [Finsupp.single_apply, heq, add_comm]

/-- **Sum-normalization syzygy**: in `SimplexHyperplaneQuotient d`,
$F_G(\mathbf{k}) \equiv \sum_{j=1}^d F_G(\mathbf{k} + \delta_j)$ for every subgroup
$G \le \mathcal{S}_d$ and every $\mathbf{k} \in \mathbb{N}^d$. -/
theorem toSimplexHyperplaneQuotient_symmMonomial_eq_sum_add_single {d : ℕ}
    (G : Subgroup (Equiv.Perm (Fin d))) (k : Fin d → ℕ) :
    toSimplexHyperplaneQuotient d (symmMonomial G k) =
      ∑ j : Fin d, toSimplexHyperplaneQuotient d
        (symmMonomial G (fun i ↦ k i + if i = j then 1 else 0)) := by
  rw [← map_sum, symmMonomial_sum_add_single_eq_psum_one_mul, map_mul,
    toSimplexHyperplaneQuotient_psum_one, one_mul]

/-! ### 3. Power-Sum Subspace and Low-Degree Symmetric Polynomial Reduction -/

/-- The $\mathbb{R}$-linear subspace $\mathrm{span}_{\mathbb{R}}\{1, p_2, \dots, p_t\}$ inside
`SimplexHyperplaneQuotient d` (reducing to $\mathrm{span}_{\mathbb{R}}\{1\}$ when $t \le 1$). -/
def powerSumQuotientSpan (d t : ℕ) : Submodule ℝ (SimplexHyperplaneQuotient d) :=
  Submodule.span ℝ
    (insert (1 : SimplexHyperplaneQuotient d)
      ((fun k ↦ toSimplexHyperplaneQuotient d (MvPolynomial.psum (Fin d) ℝ k)) '' Set.Icc 2 t))

/-- Definitional unfolding of `PaperLib.Quadrature.powerSumQuotientSpan`. -/
theorem powerSumQuotientSpan_def (d t : ℕ) :
    powerSumQuotientSpan d t = Submodule.span ℝ (insert (1 : SimplexHyperplaneQuotient d)
      ((fun k ↦ toSimplexHyperplaneQuotient d (MvPolynomial.psum (Fin d) ℝ k)) ''
        Set.Icc 2 t)) := by exact rfl

/-- Degree monotonicity of `PaperLib.Quadrature.powerSumQuotientSpan`. -/
theorem powerSumQuotientSpan_mono {d t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    powerSumQuotientSpan d t₁ ≤ powerSumQuotientSpan d t₂ := by
  exact Submodule.span_mono
    (Set.insert_subset_insert (Set.image_mono (Set.Icc_subset_Icc_right hle)))

/-- For $t \le 1$, `powerSumQuotientSpan d t` coincides with $\mathrm{span}_{\mathbb{R}}\{1\}$. -/
theorem powerSumQuotientSpan_of_le_one {d t : ℕ} (ht : t ≤ 1) :
    powerSumQuotientSpan d t = Submodule.span ℝ {(1 : SimplexHyperplaneQuotient d)} := by
  rw [powerSumQuotientSpan_def, Set.Icc_eq_empty (by omega)]; simp

/-- The unit residue class `1` belongs to `powerSumQuotientSpan d t` for all $d, t$. -/
theorem one_mem_powerSumQuotientSpan (d t : ℕ) :
    (1 : SimplexHyperplaneQuotient d) ∈ powerSumQuotientSpan d t := by
  exact (Submodule.subset_span (Set.mem_insert _ _))

/-- For every $k \le t$, the residue class of $p_k$ belongs to `powerSumQuotientSpan d t`
(including $k = 0$, where $p_0 = d \cdot 1$, and $k = 1$, where $p_1 \equiv 1$). -/
theorem toSimplexHyperplaneQuotient_psum_mem_powerSumQuotientSpan {d t k : ℕ} (hk : k ≤ t) :
    toSimplexHyperplaneQuotient d (MvPolynomial.psum (Fin d) ℝ k) ∈ powerSumQuotientSpan d t := by
  rcases k with _ | _ | k
  · have hp0 : MvPolynomial.psum (Fin d) ℝ 0 = (d : ℝ) • (1 : MvPolynomial (Fin d) ℝ) := by
      simp [MvPolynomial.psum, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rw [hp0, map_smul, map_one]
    exact (powerSumQuotientSpan d t).smul_mem (d : ℝ) (one_mem_powerSumQuotientSpan d t)
  · rw [toSimplexHyperplaneQuotient_psum_one]; exact one_mem_powerSumQuotientSpan d t
  · exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨k + 2, ⟨by omega, hk⟩, rfl⟩)

/-- Identification of `powerSumQuotientSpan d t` with the span of the single-coordinate full
symmetrizations $\{F_{\mathcal{S}_d}(j\delta_{i_0}) : 0 \le j \le t\}$ in
`SimplexHyperplaneQuotient d` for $d \ge 1$. -/
theorem powerSumQuotientSpan_eq_span_symmMonomial_top_single {d : ℕ} (hd : 1 ≤ d) (t : ℕ)
    (i₀ : Fin d) :
    powerSumQuotientSpan d t =
      Submodule.span ℝ ((fun j ↦ toSimplexHyperplaneQuotient d
        (symmMonomial (⊤ : Subgroup (Equiv.Perm (Fin d)))
          (fun r ↦ if r = i₀ then j else 0))) '' Set.Iic t) := by
  let _ : Fintype (⊤ : Subgroup (Equiv.Perm (Fin d))) := Fintype.ofFinite _
  let S := Submodule.span ℝ ((fun j ↦ toSimplexHyperplaneQuotient d
    (symmMonomial (⊤ : Subgroup (Equiv.Perm (Fin d)))
      (fun r ↦ if r = i₀ then j else 0))) '' Set.Iic t)
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro q (rfl | ⟨k, ⟨_, hkt⟩, rfl⟩)
    · have h0_mem : toSimplexHyperplaneQuotient d (symmMonomial
          (⊤ : Subgroup (Equiv.Perm (Fin d))) (fun r ↦ if r = i₀ then 0 else 0)) ∈ S :=
        Submodule.subset_span ⟨0, Nat.zero_le t, rfl⟩
      have h0_eq : toSimplexHyperplaneQuotient d (symmMonomial
          (⊤ : Subgroup (Equiv.Perm (Fin d))) (fun r ↦ if r = i₀ then 0 else 0)) =
          (d.factorial : ℝ) • (1 : SimplexHyperplaneQuotient d) := by
        rw [show (fun r : Fin d ↦ if r = i₀ then 0 else 0) = (0 : Fin d → ℕ) by ext r; simp,
          symmMonomial_zero, Nat.card_eq_fintype_card,
          show Fintype.card (⊤ : Subgroup (Equiv.Perm (Fin d))) = d.factorial by
            rw [Fintype.card_congr Subgroup.topEquiv.toEquiv, Fintype.card_perm, Fintype.card_fin],
          map_natCast, Nat.cast_smul_eq_nsmul ℝ, nsmul_one]
      rw [h0_eq] at h0_mem
      have hfac_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      simpa [inv_smul_smul₀ hfac_ne] using S.smul_mem (d.factorial : ℝ)⁻¹ h0_mem
    · have hk_mem : toSimplexHyperplaneQuotient d (symmMonomial
          (⊤ : Subgroup (Equiv.Perm (Fin d))) (fun r ↦ if r = i₀ then k else 0)) ∈ S :=
        Submodule.subset_span ⟨k, hkt, rfl⟩
      rw [symmMonomial_top_single hd k i₀, map_smul] at hk_mem
      have hfac_ne : ((d - 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simpa [inv_smul_smul₀ hfac_ne] using S.smul_mem (((d - 1).factorial : ℝ))⁻¹ hk_mem
  · rintro _ ⟨j, hjt, rfl⟩
    dsimp only; rw [symmMonomial_top_single hd j i₀, map_smul]
    exact (powerSumQuotientSpan d t).smul_mem _
      (toSimplexHyperplaneQuotient_psum_mem_powerSumQuotientSpan hjt)

/-- Helper reducing a symmetric polynomial of total degree $\le t$ to `psumPart` generators of
homogeneous degree $m \le t$. -/
private lemma mem_powerSumQuotientSpan_of_forall_psumPart {d t : ℕ}
    (hpart : ∀ (m : ℕ), m ≤ t → ∀ μ : m.Partition,
      toSimplexHyperplaneQuotient d (MvPolynomial.psumPart (Fin d) ℝ μ) ∈
        powerSumQuotientSpan d m)
    {P : MvPolynomial (Fin d) ℝ} (hPsym : P.IsSymmetric) (hPdeg : P.totalDegree ≤ t) :
    toSimplexHyperplaneQuotient d P ∈ powerSumQuotientSpan d t := by
  rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine (powerSumQuotientSpan d t).sum_mem fun m hm ↦ ?_
  have hmt : m ≤ t := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans hPdeg
  refine powerSumQuotientSpan_mono hmt ?_
  have hmem_hom : homogeneousComponent m P ∈ symmetricHomogeneousSubmodule (Fin d) ℝ m := by
    rw [mem_symmetricHomogeneousSubmodule]
    exact ⟨fun π ↦ by rw [rename_homogeneousComponent, hPsym π],
      homogeneousComponent_isHomogeneous m P⟩
  rw [← span_psumPart_eq_symmetricHomogeneousSubmodule (Fin d) ℝ m] at hmem_hom
  have hmap := Submodule.mem_map_of_mem (f := (toSimplexHyperplaneQuotient d).toLinearMap) hmem_hom
  rw [Submodule.map_span] at hmap
  refine Submodule.span_le.mpr ?_ hmap
  rintro _ ⟨_, ⟨μ, rfl⟩, rfl⟩
  exact hpart m hmt μ

/-- Filtering out parts equal to $1$ preserves the product of `psum` residue classes in
`SimplexHyperplaneQuotient d`. -/
private lemma prod_map_toSimplexHyperplaneQuotient_psum_filter_ne_one (d : ℕ) (s : Multiset ℕ) :
    (s.map fun k ↦ toSimplexHyperplaneQuotient d (MvPolynomial.psum (Fin d) ℝ k)).prod =
      ((s.filter fun k ↦ k ≠ 1).map
        fun k ↦ toSimplexHyperplaneQuotient d (MvPolynomial.psum (Fin d) ℝ k)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    by_cases ha : a = 1
    · subst ha
      rw [Multiset.filter_cons_of_neg s (by simp), toSimplexHyperplaneQuotient_psum_one,
        one_mul, ih]
    · rw [Multiset.filter_cons_of_pos s ha, Multiset.map_cons, Multiset.prod_cons, ih]

private lemma sum_filter_le_sum (s : Multiset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (s.filter p).sum ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : p a
    · rw [Multiset.filter_cons_of_pos s ha, Multiset.sum_cons, Multiset.sum_cons]; omega
    · rw [Multiset.filter_cons_of_neg s ha, Multiset.sum_cons]; omega

private lemma psumPart_filter_ne_one_setup {d m : ℕ} (μ : m.Partition) :
    toSimplexHyperplaneQuotient d (MvPolynomial.psumPart (Fin d) ℝ μ) =
        ((μ.parts.filter fun k ↦ k ≠ 1).map
          fun k ↦ toSimplexHyperplaneQuotient d (MvPolynomial.psum (Fin d) ℝ k)).prod ∧
      (∀ k ∈ μ.parts.filter fun k ↦ k ≠ 1, 2 ≤ k) ∧
      (μ.parts.filter fun k ↦ k ≠ 1).sum ≤ m := by
  refine ⟨?_, fun k hk ↦ ?_, (sum_filter_le_sum μ.parts (fun k ↦ k ≠ 1)).trans μ.parts_sum.le⟩
  · rw [MvPolynomial.psumPart, map_multiset_prod, Multiset.map_map, Function.comp_def,
      prod_map_toSimplexHyperplaneQuotient_psum_filter_ne_one]
  · have hk_pos := μ.parts_pos (Multiset.mem_filter.mp hk).1
    have hk_ne := (Multiset.mem_filter.mp hk).2
    omega

private lemma psum_singleton_mem_powerSumQuotientSpan {d m a : ℕ} (ha : a ≤ m) :
    ((a ::ₘ 0).map
      fun k ↦ toSimplexHyperplaneQuotient d (MvPolynomial.psum (Fin d) ℝ k)).prod ∈
      powerSumQuotientSpan d m := by
  rw [Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons, Multiset.prod_zero, mul_one]
  exact toSimplexHyperplaneQuotient_psum_mem_powerSumQuotientSpan ha

/-- **Low-degree power-sum reduction ($t \le 3$)**: for every ambient dimension $d \in \mathbb{N}$
and degree $t \le 3$, every $\mathcal{S}_d$-symmetric polynomial of total degree at most $t$ maps
into `powerSumQuotientSpan d t`. -/
theorem toSimplexHyperplaneQuotient_mem_powerSumQuotientSpan_of_le_three {d t : ℕ} (ht : t ≤ 3)
    {P : MvPolynomial (Fin d) ℝ} (hPsym : P.IsSymmetric) (hPdeg : P.totalDegree ≤ t) :
    toSimplexHyperplaneQuotient d P ∈ powerSumQuotientSpan d t := by
  refine mem_powerSumQuotientSpan_of_forall_psumPart (fun m hm μ ↦ ?_) hPsym hPdeg
  have hm3 : m ≤ 3 := hm.trans ht
  obtain ⟨hprod, hs_ge, hs_sum⟩ := psumPart_filter_ne_one_setup (d := d) μ
  rw [hprod]
  set s := μ.parts.filter fun k ↦ k ≠ 1
  rcases Multiset.empty_or_exists_mem s with hs0 | ⟨a, ha⟩
  · rw [hs0, Multiset.map_zero, Multiset.prod_zero]; exact one_mem_powerSumQuotientSpan d m
  · obtain ⟨s', hs'_eq⟩ := Multiset.exists_cons_of_mem ha
    rw [hs'_eq] at hs_ge hs_sum ⊢
    have ha2 : 2 ≤ a := hs_ge a (Multiset.mem_cons_self a s')
    rcases Multiset.empty_or_exists_mem s' with hs'0 | ⟨b, hb⟩
    · rw [hs'0] at hs_sum ⊢
      rw [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hs_sum
      exact psum_singleton_mem_powerSumQuotientSpan hs_sum
    · have hb2 : 2 ≤ b := hs_ge b (Multiset.mem_cons_of_mem hb)
      obtain ⟨s'', rfl⟩ := Multiset.exists_cons_of_mem hb
      rw [Multiset.sum_cons, Multiset.sum_cons] at hs_sum
      omega

/-- Binary power-sum recurrence in `SimplexHyperplaneQuotient 2`:
$p_2 p_k \equiv 2 p_{k+2} - 2 p_{k+1} + p_k$ for all $k \in \mathbb{N}$. -/
private lemma toSimplexHyperplaneQuotient_two_psum_two_mul (k : ℕ) :
    toSimplexHyperplaneQuotient 2 (MvPolynomial.psum (Fin 2) ℝ 2) *
        toSimplexHyperplaneQuotient 2 (MvPolynomial.psum (Fin 2) ℝ k) =
      (2 : ℝ) • toSimplexHyperplaneQuotient 2 (MvPolynomial.psum (Fin 2) ℝ (k + 2)) -
        (2 : ℝ) • toSimplexHyperplaneQuotient 2 (MvPolynomial.psum (Fin 2) ℝ (k + 1)) +
        toSimplexHyperplaneQuotient 2 (MvPolynomial.psum (Fin 2) ℝ k) := by
  have hpoly : MvPolynomial.psum (Fin 2) ℝ 2 * MvPolynomial.psum (Fin 2) ℝ k +
      (2 : MvPolynomial (Fin 2) ℝ) * MvPolynomial.psum (Fin 2) ℝ 1 *
        MvPolynomial.psum (Fin 2) ℝ (k + 1) =
      (2 : MvPolynomial (Fin 2) ℝ) * MvPolynomial.psum (Fin 2) ℝ (k + 2) +
        MvPolynomial.psum (Fin 2) ℝ 1 ^ 2 * MvPolynomial.psum (Fin 2) ℝ k := by
    simp only [MvPolynomial.psum, Fin.sum_univ_two, pow_add, pow_one]; ring
  have hq := congrArg (toSimplexHyperplaneQuotient 2) hpoly
  simp only [map_add, map_mul, map_pow, map_ofNat, toSimplexHyperplaneQuotient_psum_one] at hq ⊢
  simp only [Algebra.smul_def (A := SimplexHyperplaneQuotient 2), map_ofNat]
  linear_combination hq

/-- Multiplying `powerSumQuotientSpan 2 m` by $p_2$ lands in `powerSumQuotientSpan 2 (m + 2)`. -/
private lemma psum_two_mul_mem_powerSumQuotientSpan_two {m : ℕ}
    {z : SimplexHyperplaneQuotient 2} (hz : z ∈ powerSumQuotientSpan 2 m) :
    toSimplexHyperplaneQuotient 2 (MvPolynomial.psum (Fin 2) ℝ 2) * z ∈
      powerSumQuotientSpan 2 (m + 2) := by
  let M := powerSumQuotientSpan 2 (m + 2)
  rw [powerSumQuotientSpan_def] at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨k, ⟨_, hkm⟩, rfl⟩
    · rw [mul_one]; exact toSimplexHyperplaneQuotient_psum_mem_powerSumQuotientSpan (by omega)
    · rw [toSimplexHyperplaneQuotient_two_psum_two_mul]
      exact M.add_mem (M.sub_mem
        (M.smul_mem 2 (toSimplexHyperplaneQuotient_psum_mem_powerSumQuotientSpan (by omega)))
        (M.smul_mem 2 (toSimplexHyperplaneQuotient_psum_mem_powerSumQuotientSpan (by omega))))
        (toSimplexHyperplaneQuotient_psum_mem_powerSumQuotientSpan (by omega))
  | zero => rw [mul_zero]; exact M.zero_mem
  | add _ _ _ _ ihx ihy => rw [mul_add]; exact M.add_mem ihx ihy
  | smul c _ _ ihx => rw [mul_smul_comm]; exact M.smul_mem c ihx

/-- Multiplying `powerSumQuotientSpan 2 m` by $p_a$ lands in `powerSumQuotientSpan 2 (m + a)`. -/
private lemma psum_mul_mem_powerSumQuotientSpan_two (a : ℕ) :
    ∀ {m : ℕ} {z : SimplexHyperplaneQuotient 2}, z ∈ powerSumQuotientSpan 2 m →
      toSimplexHyperplaneQuotient 2 (MvPolynomial.psum (Fin 2) ℝ a) * z ∈
        powerSumQuotientSpan 2 (m + a) := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro m z hz
    rcases a with _ | _ | k
    · have hp0 : MvPolynomial.psum (Fin 2) ℝ 0 = (2 : ℝ) • (1 : MvPolynomial (Fin 2) ℝ) := by
        rw [MvPolynomial.psum_zero, Fintype.card_fin, Nat.cast_ofNat, Algebra.smul_def,
          MvPolynomial.algebraMap_eq, mul_one, map_ofNat]
      rw [hp0, map_smul, map_one, smul_mul_assoc, one_mul, Nat.add_zero]
      exact (powerSumQuotientSpan 2 m).smul_mem 2 hz
    · rw [toSimplexHyperplaneQuotient_psum_one, one_mul]
      exact powerSumQuotientSpan_mono (Nat.le_add_right m 1) hz
    · let M := powerSumQuotientSpan 2 (m + (k + 2))
      have h2 : (2 : ℝ) • (toSimplexHyperplaneQuotient 2
          (MvPolynomial.psum (Fin 2) ℝ (k + 2)) * z) =
          (2 : ℝ) • (toSimplexHyperplaneQuotient 2 (MvPolynomial.psum (Fin 2) ℝ (k + 1)) * z) -
            toSimplexHyperplaneQuotient 2 (MvPolynomial.psum (Fin 2) ℝ k) * z +
            toSimplexHyperplaneQuotient 2 (MvPolynomial.psum (Fin 2) ℝ 2) *
              (toSimplexHyperplaneQuotient 2 (MvPolynomial.psum (Fin 2) ℝ k) * z) := by
        have hmul := toSimplexHyperplaneQuotient_two_psum_two_mul k
        simp only [Algebra.smul_def (A := SimplexHyperplaneQuotient 2), map_ofNat] at hmul ⊢
        linear_combination -hmul * z
      have hmem2 : (2 : ℝ) • (toSimplexHyperplaneQuotient 2
          (MvPolynomial.psum (Fin 2) ℝ (k + 2)) * z) ∈ M := by
        rw [h2]
        refine M.add_mem (M.sub_mem
          (M.smul_mem 2 (powerSumQuotientSpan_mono (by omega) (ih (k + 1) (by omega) hz)))
          (powerSumQuotientSpan_mono (by omega) (ih k (by omega) hz))) ?_
        have h2_mem := psum_two_mul_mem_powerSumQuotientSpan_two (ih k (by omega) hz)
        rwa [Nat.add_assoc] at h2_mem
      simpa [inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] using M.smul_mem (2 : ℝ)⁻¹ hmem2

/-- **Binary power-sum reduction ($d = 2$, arbitrary $t$)**: in two variables, every
$\mathcal{S}_2$-symmetric polynomial of total degree at most $t$ maps into
`powerSumQuotientSpan 2 t`. -/
theorem toSimplexHyperplaneQuotient_mem_powerSumQuotientSpan_two {t : ℕ}
    {P : MvPolynomial (Fin 2) ℝ} (hPsym : P.IsSymmetric) (hPdeg : P.totalDegree ≤ t) :
    toSimplexHyperplaneQuotient 2 P ∈ powerSumQuotientSpan 2 t := by
  refine mem_powerSumQuotientSpan_of_forall_psumPart (fun m _ μ ↦ ?_) hPsym hPdeg
  rw [MvPolynomial.psumPart, map_multiset_prod, Multiset.map_map, Function.comp_def]
  have hsum : μ.parts.sum = m := μ.parts_sum
  suffices h : ∀ s : Multiset ℕ,
      (s.map fun k ↦ toSimplexHyperplaneQuotient 2 (MvPolynomial.psum (Fin 2) ℝ k)).prod ∈
        powerSumQuotientSpan 2 s.sum by
    simpa only [hsum] using h μ.parts
  intro s
  induction s using Multiset.induction_on with
  | empty => simp [one_mem_powerSumQuotientSpan]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Nat.add_comm]
    exact psum_mul_mem_powerSumQuotientSpan_two a ih

/-- Ternary degree-$4$ Newton relation in `SimplexHyperplaneQuotient 3`:
$p_2^2 \in \mathrm{span}_{\mathbb{R}}\{1, p_2, p_3, p_4\}$. -/
private lemma toSimplexHyperplaneQuotient_three_psum_two_sq_mem :
    toSimplexHyperplaneQuotient 3 (MvPolynomial.psum (Fin 3) ℝ 2) *
        toSimplexHyperplaneQuotient 3 (MvPolynomial.psum (Fin 3) ℝ 2) ∈
      powerSumQuotientSpan 3 4 := by
  have hpoly : (3 : MvPolynomial (Fin 3) ℝ) * (MvPolynomial.psum (Fin 3) ℝ 2 *
        MvPolynomial.psum (Fin 3) ℝ 2) =
      (6 : MvPolynomial (Fin 3) ℝ) * MvPolynomial.psum (Fin 3) ℝ 4 -
        (8 : MvPolynomial (Fin 3) ℝ) * (MvPolynomial.psum (Fin 3) ℝ 1 *
          MvPolynomial.psum (Fin 3) ℝ 3) +
        (6 : MvPolynomial (Fin 3) ℝ) * (MvPolynomial.psum (Fin 3) ℝ 1 ^ 2 *
          MvPolynomial.psum (Fin 3) ℝ 2) - MvPolynomial.psum (Fin 3) ℝ 1 ^ 4 := by
    simp only [MvPolynomial.psum, Fin.sum_univ_three]; ring
  have hq := congrArg (toSimplexHyperplaneQuotient 3) hpoly
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat,
    toSimplexHyperplaneQuotient_psum_one] at hq
  let M := powerSumQuotientSpan 3 4
  have hmem3 : (3 : ℝ) • (toSimplexHyperplaneQuotient 3 (MvPolynomial.psum (Fin 3) ℝ 2) *
      toSimplexHyperplaneQuotient 3 (MvPolynomial.psum (Fin 3) ℝ 2)) ∈ M := by
    have heq3 : (3 : ℝ) • (toSimplexHyperplaneQuotient 3 (MvPolynomial.psum (Fin 3) ℝ 2) *
        toSimplexHyperplaneQuotient 3 (MvPolynomial.psum (Fin 3) ℝ 2)) =
        (6 : ℝ) • toSimplexHyperplaneQuotient 3 (MvPolynomial.psum (Fin 3) ℝ 4) -
          (8 : ℝ) • toSimplexHyperplaneQuotient 3 (MvPolynomial.psum (Fin 3) ℝ 3) +
          (6 : ℝ) • toSimplexHyperplaneQuotient 3 (MvPolynomial.psum (Fin 3) ℝ 2) - 1 := by
      simp only [Algebra.smul_def (A := SimplexHyperplaneQuotient 3), map_ofNat]
      linear_combination hq
    rw [heq3]
    exact M.sub_mem (M.add_mem (M.sub_mem
      (M.smul_mem 6 (toSimplexHyperplaneQuotient_psum_mem_powerSumQuotientSpan (by omega)))
      (M.smul_mem 8 (toSimplexHyperplaneQuotient_psum_mem_powerSumQuotientSpan (by omega))))
      (M.smul_mem 6 (toSimplexHyperplaneQuotient_psum_mem_powerSumQuotientSpan (by omega))))
      (one_mem_powerSumQuotientSpan 3 4)
  simpa [inv_smul_smul₀ (by norm_num : (3 : ℝ) ≠ 0)] using M.smul_mem (3 : ℝ)⁻¹ hmem3

/-- Ternary degree-$5$ Newton relation in `SimplexHyperplaneQuotient 3`:
$p_2 p_3 \in \mathrm{span}_{\mathbb{R}}\{1, p_2, p_3, p_4, p_5\}$. -/
private lemma toSimplexHyperplaneQuotient_three_psum_two_mul_three_mem :
    toSimplexHyperplaneQuotient 3 (MvPolynomial.psum (Fin 3) ℝ 2) *
        toSimplexHyperplaneQuotient 3 (MvPolynomial.psum (Fin 3) ℝ 3) ∈
      powerSumQuotientSpan 3 5 := by
  have hpoly : (5 : MvPolynomial (Fin 3) ℝ) * (MvPolynomial.psum (Fin 3) ℝ 2 *
        MvPolynomial.psum (Fin 3) ℝ 3) =
      (6 : MvPolynomial (Fin 3) ℝ) * MvPolynomial.psum (Fin 3) ℝ 5 -
        (6 : MvPolynomial (Fin 3) ℝ) * (MvPolynomial.psum (Fin 3) ℝ 1 *
          MvPolynomial.psum (Fin 3) ℝ 4) +
        (3 : MvPolynomial (Fin 3) ℝ) * (MvPolynomial.psum (Fin 3) ℝ 1 ^ 2 *
          MvPolynomial.psum (Fin 3) ℝ 3) -
        MvPolynomial.psum (Fin 3) ℝ 1 ^ 3 * MvPolynomial.psum (Fin 3) ℝ 2 +
        (3 : MvPolynomial (Fin 3) ℝ) * (MvPolynomial.psum (Fin 3) ℝ 1 *
          (MvPolynomial.psum (Fin 3) ℝ 2 * MvPolynomial.psum (Fin 3) ℝ 2)) := by
    simp only [MvPolynomial.psum, Fin.sum_univ_three]; ring
  have hq := congrArg (toSimplexHyperplaneQuotient 3) hpoly
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat,
    toSimplexHyperplaneQuotient_psum_one] at hq
  let M := powerSumQuotientSpan 3 5
  have hmem5 : (5 : ℝ) • (toSimplexHyperplaneQuotient 3 (MvPolynomial.psum (Fin 3) ℝ 2) *
      toSimplexHyperplaneQuotient 3 (MvPolynomial.psum (Fin 3) ℝ 3)) ∈ M := by
    have heq5 : (5 : ℝ) • (toSimplexHyperplaneQuotient 3 (MvPolynomial.psum (Fin 3) ℝ 2) *
        toSimplexHyperplaneQuotient 3 (MvPolynomial.psum (Fin 3) ℝ 3)) =
        (6 : ℝ) • toSimplexHyperplaneQuotient 3 (MvPolynomial.psum (Fin 3) ℝ 5) -
          (6 : ℝ) • toSimplexHyperplaneQuotient 3 (MvPolynomial.psum (Fin 3) ℝ 4) +
          (3 : ℝ) • toSimplexHyperplaneQuotient 3 (MvPolynomial.psum (Fin 3) ℝ 3) -
          toSimplexHyperplaneQuotient 3 (MvPolynomial.psum (Fin 3) ℝ 2) +
          (3 : ℝ) • (toSimplexHyperplaneQuotient 3 (MvPolynomial.psum (Fin 3) ℝ 2) *
            toSimplexHyperplaneQuotient 3 (MvPolynomial.psum (Fin 3) ℝ 2)) := by
      simp only [Algebra.smul_def (A := SimplexHyperplaneQuotient 3), map_ofNat]
      linear_combination hq
    rw [heq5]
    exact M.add_mem (M.sub_mem (M.add_mem (M.sub_mem
      (M.smul_mem 6 (toSimplexHyperplaneQuotient_psum_mem_powerSumQuotientSpan (by omega)))
      (M.smul_mem 6 (toSimplexHyperplaneQuotient_psum_mem_powerSumQuotientSpan (by omega))))
      (M.smul_mem 3 (toSimplexHyperplaneQuotient_psum_mem_powerSumQuotientSpan (by omega))))
      (toSimplexHyperplaneQuotient_psum_mem_powerSumQuotientSpan (by omega)))
      (M.smul_mem 3
        (powerSumQuotientSpan_mono (by omega) toSimplexHyperplaneQuotient_three_psum_two_sq_mem))
  simpa [inv_smul_smul₀ (by norm_num : (5 : ℝ) ≠ 0)] using M.smul_mem (5 : ℝ)⁻¹ hmem5

/-- **Ternary power-sum reduction ($d = 3$, $t \le 5$)**: in three variables and degree $t \le 5$,
every $\mathcal{S}_3$-symmetric polynomial of total degree at most $t$ maps into
`powerSumQuotientSpan 3 t`. -/
theorem toSimplexHyperplaneQuotient_mem_powerSumQuotientSpan_three_of_le_five {t : ℕ} (ht : t ≤ 5)
    {P : MvPolynomial (Fin 3) ℝ} (hPsym : P.IsSymmetric) (hPdeg : P.totalDegree ≤ t) :
    toSimplexHyperplaneQuotient 3 P ∈ powerSumQuotientSpan 3 t := by
  refine mem_powerSumQuotientSpan_of_forall_psumPart (fun m hm μ ↦ ?_) hPsym hPdeg
  have hm5 : m ≤ 5 := hm.trans ht
  obtain ⟨hprod, hs_ge, hs_sum⟩ := psumPart_filter_ne_one_setup (d := 3) μ
  rw [hprod]
  set s := μ.parts.filter fun k ↦ k ≠ 1
  rcases Multiset.empty_or_exists_mem s with hs0 | ⟨a, ha⟩
  · rw [hs0, Multiset.map_zero, Multiset.prod_zero]; exact one_mem_powerSumQuotientSpan 3 m
  · obtain ⟨s', hs'_eq⟩ := Multiset.exists_cons_of_mem ha
    rw [hs'_eq] at hs_ge hs_sum ⊢
    have ha2 : 2 ≤ a := hs_ge a (Multiset.mem_cons_self a s')
    rcases Multiset.empty_or_exists_mem s' with hs'0 | ⟨b, hb⟩
    · rw [hs'0] at hs_sum ⊢
      rw [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hs_sum
      exact psum_singleton_mem_powerSumQuotientSpan hs_sum
    · have hb2 : 2 ≤ b := hs_ge b (Multiset.mem_cons_of_mem hb)
      obtain ⟨s'', hs''_eq⟩ := Multiset.exists_cons_of_mem hb
      rw [hs''_eq] at hs_ge hs_sum ⊢
      rcases Multiset.empty_or_exists_mem s'' with hs''0 | ⟨c, hc⟩
      · rw [hs''0] at hs_sum ⊢
        rw [Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_zero, add_zero] at hs_sum
        rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons,
          Multiset.prod_cons, Multiset.prod_zero, mul_one]
        rcases (by omega : (a = 2 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact powerSumQuotientSpan_mono (by omega)
            toSimplexHyperplaneQuotient_three_psum_two_sq_mem
        · exact powerSumQuotientSpan_mono (by omega)
            toSimplexHyperplaneQuotient_three_psum_two_mul_three_mem
        · rw [mul_comm]; exact powerSumQuotientSpan_mono (by omega)
            toSimplexHyperplaneQuotient_three_psum_two_mul_three_mem
      · have hc2 : 2 ≤ c := hs_ge c (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hc))
        obtain ⟨s''', rfl⟩ := Multiset.exists_cons_of_mem hc
        rw [Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons] at hs_sum; omega

/-- **Unified low-degree power-sum reduction**: whenever $t \le 3$, or $d = 2$, or
($d = 3$ and $t \le 5$), the residue class of every $\mathcal{S}_d$-symmetric polynomial of total
degree at most $t$ lies in `powerSumQuotientSpan d t`. -/
theorem toSimplexHyperplaneQuotient_mem_powerSumQuotientSpan {d t : ℕ}
    (ht : t ≤ 3 ∨ d = 2 ∨ (d = 3 ∧ t ≤ 5)) {P : MvPolynomial (Fin d) ℝ}
    (hPsym : P.IsSymmetric) (hPdeg : P.totalDegree ≤ t) :
    toSimplexHyperplaneQuotient d P ∈ powerSumQuotientSpan d t := by
  rcases ht with ht3 | rfl | ⟨rfl, ht5⟩
  · exact toSimplexHyperplaneQuotient_mem_powerSumQuotientSpan_of_le_three ht3 hPsym hPdeg
  · exact toSimplexHyperplaneQuotient_mem_powerSumQuotientSpan_two hPsym hPdeg
  · exact toSimplexHyperplaneQuotient_mem_powerSumQuotientSpan_three_of_le_five ht5 hPsym hPdeg

/-! ### 4. Transitive Orbit Criterion and Full-Symmetry Specialization -/

private lemma multiset_map_sum_add_real {α : Type*} (X : Multiset α) (f g : α → ℝ) :
    (X.map fun x ↦ f x + g x).sum = (X.map f).sum + (X.map g).sum := by
  induction X using Multiset.induction_on with
  | empty => simp | cons a m ih => simp [ih]; ring

private lemma multiset_map_sum_mul_left_real {α : Type*} (X : Multiset α) (c : ℝ) (f : α → ℝ) :
    (X.map fun x ↦ c * f x).sum = c * (X.map f).sum := by
  induction X using Multiset.induction_on with
  | empty => simp | cons a m ih => simp [ih]; ring

/-- Quotient-span cubature transfer: if a nonempty multiset $X$ on
`Convex.simplexHyperplane (Fin d)` ($d \ge 1$) integrates $p_k$ exactly for every $2 \le k \le t$,
then $X$ integrates every polynomial $P$ whose residue class in `SimplexHyperplaneQuotient d`
belongs to `powerSumQuotientSpan d t`. -/
theorem avg_simplexEval_eq_integral_of_mem_powerSumQuotientSpan {d t : ℕ} (hd : 1 ≤ d)
    {X : Multiset (EuclideanSpace ℝ (Fin d))} (hX : X ≠ 0)
    (hmem : ∀ p ∈ X, p ∈ Convex.simplexHyperplane (Fin d))
    (hpsum : ∀ k : ℕ, 2 ≤ k → k ≤ t →
      (X.card : ℝ)⁻¹ * (X.map (simplexEval (MvPolynomial.psum (Fin d) ℝ k))).sum =
        ∫ y, simplexEval (MvPolynomial.psum (Fin d) ℝ k) y ∂(simplexProbMeasure d))
    {P : MvPolynomial (Fin d) ℝ}
    (hP : toSimplexHyperplaneQuotient d P ∈ powerSumQuotientSpan d t) :
    (X.card : ℝ)⁻¹ * (X.map (simplexEval P)).sum =
      ∫ y, simplexEval P y ∂(simplexProbMeasure d) := by
  have _ : IsProbabilityMeasure (simplexProbMeasure d) :=
    isProbabilityMeasure_simplexProbMeasure_of_pos hd
  have hcongr : ∀ {Q₁ Q₂ : MvPolynomial (Fin d) ℝ},
      toSimplexHyperplaneQuotient d Q₁ = toSimplexHyperplaneQuotient d Q₂ →
      (X.card : ℝ)⁻¹ * (X.map (simplexEval Q₂)).sum =
        ∫ y, simplexEval Q₂ y ∂(simplexProbMeasure d) →
      (X.card : ℝ)⁻¹ * (X.map (simplexEval Q₁)).sum =
        ∫ y, simplexEval Q₁ y ∂(simplexProbMeasure d) := fun hQ12 hQ2 ↦ by
    have hmap := Multiset.map_congr rfl fun p hp ↦
      simplexEval_eq_of_toSimplexHyperplaneQuotient_eq hQ12 (hmem p hp)
    rwa [hmap, integral_simplexEval_eq_of_toSimplexHyperplaneQuotient_eq hQ12]
  rw [powerSumQuotientSpan_def] at hP
  suffices h : ∀ q ∈ Submodule.span ℝ (insert (1 : SimplexHyperplaneQuotient d)
        ((fun k ↦ toSimplexHyperplaneQuotient d (MvPolynomial.psum (Fin d) ℝ k)) ''
          Set.Icc 2 t)),
      ∀ Q : MvPolynomial (Fin d) ℝ, toSimplexHyperplaneQuotient d Q = q →
        (X.card : ℝ)⁻¹ * (X.map (simplexEval Q)).sum =
          ∫ y, simplexEval Q y ∂(simplexProbMeasure d) from h _ hP P rfl
  intro q hq
  induction hq using Submodule.span_induction with
  | mem q hq_mem =>
    intro Q hQ
    rcases hq_mem with rfl | ⟨k, ⟨hk2, hkt⟩, rfl⟩
    · refine hcongr (hQ.trans (map_one (toSimplexHyperplaneQuotient d)).symm) ?_
      have hcard_ne : (X.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Multiset.card_pos.mpr hX).ne'
      rw [show simplexEval (1 : MvPolynomial (Fin d) ℝ) = fun _ ↦ (1 : ℝ) from
          funext simplexEval_one,
        Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hcard_ne]
      simp [integral_const]
    · exact hcongr hQ (hpsum k hk2 hkt)
  | zero =>
    intro Q hQ
    refine hcongr (hQ.trans (map_zero (toSimplexHyperplaneQuotient d)).symm) ?_
    simp
  | add q₁ q₂ _ _ ih₁ ih₂ =>
    intro Q hQ
    obtain ⟨Q₁, rfl⟩ := toSimplexHyperplaneQuotient_surjective d q₁
    obtain ⟨Q₂, rfl⟩ := toSimplexHyperplaneQuotient_surjective d q₂
    refine hcongr (hQ.trans (map_add (toSimplexHyperplaneQuotient d) Q₁ Q₂).symm) ?_
    rw [show simplexEval (Q₁ + Q₂) = fun x ↦ simplexEval Q₁ x + simplexEval Q₂ x from
        funext (simplexEval_add Q₁ Q₂),
      multiset_map_sum_add_real, mul_add, ih₁ Q₁ rfl, ih₂ Q₂ rfl,
      ← integral_add (integrable_simplexEval d Q₁) (integrable_simplexEval d Q₂)]
  | smul c q₁ _ ih =>
    intro Q hQ
    obtain ⟨Q₁, rfl⟩ := toSimplexHyperplaneQuotient_surjective d q₁
    refine hcongr (hQ.trans (map_smul (toSimplexHyperplaneQuotient d) c Q₁).symm) ?_
    rw [show simplexEval (c • Q₁) = fun x ↦ c * simplexEval Q₁ x from
        funext (simplexEval_smul c Q₁),
      multiset_map_sum_mul_left_real, ← mul_assoc, mul_comm (X.card : ℝ)⁻¹ c, mul_assoc,
      ih Q₁ rfl, ← integral_const_mul]

end PaperLib.Quadrature

end
