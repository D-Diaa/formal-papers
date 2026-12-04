module

public import PaperLib.RepresentationTheory.ClassicalGroups.UnitarySiegelEisenstein.CasimirCenter
public import PaperLib.RepresentationTheory.ClassicalGroups.UnitarySiegelEisenstein.QuasiSplitUnitary
public import PaperLib.RepresentationTheory.ClassicalGroups.UnitarySiegelEisenstein.RegularizingOperator
public import PaperLib.RepresentationTheory.ClassicalGroups.UnitarySiegelEisenstein.SiegelFourierRank
public import PaperLib.RepresentationTheory.ClassicalGroups.UnitarySiegelEisenstein.SingularFourierCoefficients
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Unitary Siegel Eisenstein Series, Fourier Rank Stratification, and Regularization

This capstone module synthesizes the algebraic, analytic, and differential-operator components of
Siegel Eisenstein series on quasi-split unitary groups $\mathrm{U}(n, n)$ and Kudla-Rallis-Ichino
central regularization:

1. **Full-rank characterization and rank-stratified Fourier expansion**: characterization of the
   nonsingular Hermitian stratum $\mathrm{rk}(\beta) = n$ by $\det(\beta) \neq 0$, decomposition of
   any summable Hermitian Fourier expansion $\sum_{\beta \in \mathrm{Herm}_n(E)} E_\beta$ into the
   $n + 1$ rank strata $r \in \{0, \dots, n\}$, separation of nonsingular and singular terms,
   truncation to ranks $r \le \min(m, n)$ under rank-$m$ vanishing, and Euler-product Whittaker
   factorization with unramified rank-1 Siegel polynomials.
2. **Siegel intertwining equivariance and functional equation framework**: membership of
   $M(s) f \in I_n(-s, \chi')$, right-regular $G$-equivariance and linearity of $M(s)$, symmetry of
   the rank-1 constant term $f_s + M(s) f_s$ under involutive intertwining, and equivariance of the
   Siegel Eisenstein functional equation $E(g, s, f) = E(g, -s, M(s) f)$ under the even
   Kudla-Rallis eigenvalue polynomial $P_{m, n, r_0}(s)$.
3. **Unified Kudla-Rallis-Ichino regularization and Weil-range synthesis**: definition of the
   regularizing normalization scalar $P_{m, n, r_0}(s_0)^{-1}$, simultaneous boundary-stratum
   annihilation, even Siegel eigenvalue law, exact recovery of trivial-module evaluations from the
   regularized operator action, and rank truncation of Fourier expansions on the Rallis Weil-range
   submodule $R_n(V)$.

## Main declarations

* `PaperLib.UnitarySiegelEisenstein.mem_hermitianRankStratum_full_iff_det_ne_zero`
* `PaperLib.UnitarySiegelEisenstein.fourierRankSum`
* `PaperLib.UnitarySiegelEisenstein.fourierExpansion_eq_sum_rankStrata`
* `PaperLib.UnitarySiegelEisenstein.fourierExpansion_eq_nonsingular_add_singular`
* `PaperLib.UnitarySiegelEisenstein.fourierExpansion_eq_sum_le_rank_of_vanishing`
* `PaperLib.UnitarySiegelEisenstein.fullRank_whittaker_euler_siegelPoly`
* `PaperLib.UnitarySiegelEisenstein.siegelIntertwiningOp_mem_siegelSection`
* `PaperLib.UnitarySiegelEisenstein.siegelIntertwiningOp_right_mul`
* `PaperLib.UnitarySiegelEisenstein.siegelIntertwiningOp_add`
* `PaperLib.UnitarySiegelEisenstein.siegelIntertwiningOp_smul`
* `PaperLib.UnitarySiegelEisenstein.constantTermOne_functionalEq_symm`
* `PaperLib.UnitarySiegelEisenstein.siegelEisenstein_functionalEq_kudlaRallis_equivariance`
* `PaperLib.UnitarySiegelEisenstein.kudlaRallisRegScalar`
* `PaperLib.UnitarySiegelEisenstein.kudlaRallisReg_trivial_recovery`
* `PaperLib.UnitarySiegelEisenstein.kudlaRallisReg_unified_synthesis`
* `PaperLib.UnitarySiegelEisenstein.rallisImage_fourierExpansion_truncates`

## References

* Daniel Bump, *Automorphic Forms and Representations*, Cambridge University Press, 1997
  (DOI: `10.1017/cbo9780511609572`).
* Stephen S. Kudla and Stephen Rallis, *A Regularized Siegel-Weil Formula: The First Term Identity*,
  1994 (DOI: `10.2307/2118540`).
* Atsushi Ichino, *A regularized Siegel-Weil formula for unitary groups*, 2004
  (DOI: `10.1007/s00209-003-0580-5`).
-/

public section

open MeasureTheory Matrix
open scoped Matrix

namespace PaperLib.UnitarySiegelEisenstein

/-! ### Section 1: Full-Rank Hermitian Stratum and Rank-Stratified Fourier Expansion -/

section FourierRankExpansion

variable (n : ℕ) (E : Type*) [Field E] [StarRing E]

/-- Over a field $E$, an $n \times n$ Hermitian matrix lies in the full-rank stratum
$\mathrm{rk}(\beta) = n$ if and only if its determinant is a unit. -/
theorem mem_hermitianRankStratum_full_iff_isUnit_det {β : HermitianMat n E} :
    β ∈ hermitianRankStratum n n E ↔ IsUnit β.1.det := by
  rw [mem_hermitianRankStratum_iff]
  constructor
  · intro hrk
    have hker : Module.finrank E (LinearMap.ker β.1.mulVecLin) = 0 := by
      have hnull := LinearMap.finrank_range_add_finrank_ker β.1.mulVecLin
      rw [Module.finrank_pi_fintype] at hnull
      simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one] at hnull
      change Module.finrank E (LinearMap.range β.1.mulVecLin) = n at hrk
      omega
    have hinj : Function.Injective β.1.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
      exact hker
    have hdet : β.1.det ≠ 0 := by
      intro h0
      rcases Matrix.exists_mulVec_eq_zero_iff.mpr h0 with ⟨v, hv0, hmul⟩
      apply hv0
      apply hinj
      simpa [Matrix.mulVecLin_apply] using hmul
    exact hdet.isUnit
  · intro hdet
    have h1 := Matrix.rank_mul_eq_left_of_isUnit_det β.1 (1 : Matrix (Fin n) (Fin n) E) hdet
    rw [Matrix.one_mul, Matrix.rank_one, Fintype.card_fin] at h1
    exact h1

/-- Over a field $E$, an $n \times n$ Hermitian matrix has full rank $n$ if and only if
$\det(\beta) \neq 0$. -/
theorem mem_hermitianRankStratum_full_iff_det_ne_zero {β : HermitianMat n E} :
    β ∈ hermitianRankStratum n n E ↔ β.1.det ≠ 0 := by
  rw [mem_hermitianRankStratum_full_iff_isUnit_det, isUnit_iff_ne_zero]

/-- The rank-$r$ partial Fourier sum $\sum_{\beta \in \mathrm{Herm}_n(E),\, \mathrm{rk}(\beta) = r}
E_\beta$ over the $r$-th Hermitian rank stratum. -/
noncomputable def fourierRankSum (r : ℕ) (coeff : HermitianMat n E → ℂ) : ℂ :=
  ∑' β : hermitianRankStratum n r E, coeff β.1

theorem fourierRankSum_def (r : ℕ) (coeff : HermitianMat n E → ℂ) :
    fourierRankSum n E r coeff = ∑' β : hermitianRankStratum n r E, coeff β.1 := by
  rfl

/-- If every Fourier coefficient on the rank-$r$ stratum vanishes, then the rank-$r$ partial
Fourier sum vanishes. -/
theorem fourierRankSum_eq_zero_of_forall {r : ℕ} {coeff : HermitianMat n E → ℂ}
    (h : ∀ β : HermitianMat n E, β.1.rank = r → coeff β = 0) :
    fourierRankSum n E r coeff = 0 := by
  rw [fourierRankSum_def]
  have hz : (fun β : hermitianRankStratum n r E => coeff β.1) = fun _ => 0 := by
    funext β
    exact h β.1 (mem_hermitianRankStratum_iff.mp β.2)
  rw [hz, tsum_zero]

private noncomputable def hermitianRankSigmaEquiv :
    (Σ r : Fin (n + 1), hermitianRankStratum n r.val E) ≃ HermitianMat n E where
  toFun p := p.2.1
  invFun β :=
    ⟨⟨β.1.rank, Nat.lt_succ_of_le (by simpa using Matrix.rank_le_height β.1)⟩,
      ⟨β, mem_hermitianRankStratum_iff.mpr rfl⟩⟩
  left_inv := by
    rintro ⟨⟨r, hr⟩, ⟨β, hβ⟩⟩
    have hrk : β.1.rank = r := mem_hermitianRankStratum_iff.mp hβ
    subst hrk
    rfl
  right_inv β := rfl

/-- **Rank-Stratified Siegel Fourier Expansion**: any summable family of Hermitian Fourier
coefficients $E_\beta$ ($\beta \in \mathrm{Herm}_n(E)$) decomposes unconditionally as the finite
sum over matrix ranks $r \in \{0, \dots, n\}$:
\[
  \sum_{\beta \in \mathrm{Herm}_n(E)} E_\beta
  = \sum_{r = 0}^{n} \sum_{\substack{\beta \in \mathrm{Herm}_n(E) \\ \mathrm{rk}(\beta) = r}}
      E_\beta.
\] -/
theorem fourierExpansion_eq_sum_rankStrata (coeff : HermitianMat n E → ℂ)
    (hsum : Summable coeff) :
    (∑' β : HermitianMat n E, coeff β) =
      ∑ r : Fin (n + 1), fourierRankSum n E r.val coeff := by
  have hsigma : Summable (fun p : Σ r : Fin (n + 1), hermitianRankStratum n r.val E =>
      coeff p.2.1) :=
    hsum.comp_injective (hermitianRankSigmaEquiv n E).injective
  rw [← (hermitianRankSigmaEquiv n E).tsum_eq coeff]
  change (∑' p : Σ r : Fin (n + 1), hermitianRankStratum n r.val E, coeff p.2.1) = _
  rw [hsigma.tsum_sigma' (fun r => hsigma.comp_injective sigma_mk_injective), tsum_fintype]
  rfl

/-- **Nonsingular–Singular Fourier Decomposition**: any summable Hermitian Fourier expansion
splits into its full-rank nonsingular part ($\det \beta \neq 0$) plus the $n$ singular strata
$0 \le r < n$. -/
theorem fourierExpansion_eq_nonsingular_add_singular (coeff : HermitianMat n E → ℂ)
    (hsum : Summable coeff) :
    (∑' β : HermitianMat n E, coeff β) =
      (∑' β : { β : HermitianMat n E // β.1.det ≠ 0 }, coeff β.1) +
        ∑ r : Fin n, fourierRankSum n E r.val coeff := by
  rw [fourierExpansion_eq_sum_rankStrata n E coeff hsum, Fin.sum_univ_castSucc, add_comm]
  congr 1
  rw [fourierRankSum_def]
  let e : { β : HermitianMat n E // β.1.det ≠ 0 } ≃ hermitianRankStratum n n E :=
    Equiv.subtypeEquivRight fun β => (mem_hermitianRankStratum_full_iff_det_ne_zero n E).symm
  exact (e.tsum_eq (fun β => coeff β.1)).symm

/-- **Rank-Truncated Fourier Expansion**: if all Fourier coefficients of rank strictly exceeding
$m$ vanish, then the Hermitian Fourier expansion truncates to ranks $0 \le r \le \min(m, n)$. -/
theorem fourierExpansion_eq_sum_le_rank_of_vanishing (m : ℕ) (coeff : HermitianMat n E → ℂ)
    (hsum : Summable coeff)
    (hvan : ∀ β : HermitianMat n E, m < β.1.rank → coeff β = 0) :
    (∑' β : HermitianMat n E, coeff β) =
      ∑ r ∈ Finset.range (min m n + 1), fourierRankSum n E r coeff := by
  rw [fourierExpansion_eq_sum_rankStrata n E coeff hsum, Fin.sum_univ_eq_sum_range
    (fun r => fourierRankSum n E r coeff) (n + 1)]
  have hsub : Finset.range (min m n + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (Nat.succ_le_succ (Nat.min_le_right m n))
  rw [← Finset.sum_subset hsub]
  intro r hr hnotmem
  simp only [Finset.mem_range] at hr hnotmem
  have hgt : m < r := by omega
  exact fourierRankSum_eq_zero_of_forall n E fun β hβ => hvan β (hβ ▸ hgt)

/-- **Full-Rank Euler Factorization with Unramified Rank-1 Siegel Polynomials**: combining
finite-place Whittaker factorization with the unramified rank-1 Siegel polynomial identity
expresses a factorizable full-rank global Whittaker integral as a finite product of local
normalizing factors times Siegel polynomials. -/
theorem fullRank_whittaker_euler_siegelPoly {ι : Type*} [Fintype ι]
    {N : ι → Type*} [∀ i, MeasurableSpace (N i)]
    (μ : ∀ i, Measure (N i)) [∀ i, SigmaFinite (μ i)]
    (f ψ : ∀ i, N i → ℂ)
    (d : ι → ℕ) (q χVal εVal : ι → ℂ) (s : ℂ)
    (hloc : ∀ i, (∫ uᵢ, f i uᵢ * star (ψ i uᵢ) ∂(μ i)) =
      (1 - χVal i * (q i) ^ (-(2 * s + 1))) *
        siegelPolyOne (d i) (χVal i * (q i) ^ (-(2 * s)))) :
    (∫ u : ∀ i, N i, (∏ i, f i (u i)) * star (∏ i, ψ i (u i)) ∂(Measure.pi μ)) =
      ∏ i, (siegelNormalizingFactor 1 (q i) (χVal i) (εVal i) s)⁻¹ *
        siegelPolyOne (d i) (χVal i * (q i) ^ (-(2 * s))) := by
  rw [whittakerIntegral_pi_factorization μ f ψ]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hloc i, whittakerOne_unramified_eq_siegelPoly]

end FourierRankExpansion

/-! ### Section 2: Siegel Intertwining Equivariance and Functional Equation Framework -/

section FunctionalEquationFramework

/-- Membership of the Siegel intertwining integral $M(s) f$ in the dual degenerate principal series
$I_n(-s, \chi')$ under the parabolic Weyl conjugation and Jacobian transformation laws. -/
theorem siegelIntertwiningOp_mem_siegelSection {N G : Type*} [Group G] [MeasurableSpace N]
    (P : Subgroup G) (χ χ' : P →* ℂˣ) (ν : P →* ℝˣ) (n : ℕ) (s : ℂ)
    (μ : Measure N) (w : G) (u : N → G)
    {f : G → ℂ} (hf : f ∈ SiegelSection G P χ ν n s)
    (hconj : ∀ p : P, ∃ (p' : P) (φ : N → N),
      MeasurableEmbedding φ ∧
      (∀ b : N, w * u b * (p : G) = (p' : G) * (w * u (φ b))) ∧
      χ p' = χ' p ∧
      |(ν p' : ℝ)| = |(ν p : ℝ)|⁻¹ ∧
      Measure.map φ μ = ENNReal.ofReal (|(ν p : ℝ)| ^ n) • μ) :
    siegelIntertwiningOp μ w u f ∈ SiegelSection G P χ' ν n (-s) := by
  rw [mem_siegelSection_iff]
  intro p g
  rcases hconj p with ⟨p', φ, hφ, hlaw, hχ', hν', hjac⟩
  rw [siegelIntertwiningOp_left_mul P χ ν n s μ w u hf p p' φ hφ hlaw hν' hjac g,
    hχ', siegelFactor_def]

/-- Right-regular $G$-equivariance of the Siegel intertwining operator:
$M(s)(R(h) f)(g) = M(s)(f)(g h)$. -/
theorem siegelIntertwiningOp_right_mul {N G : Type*} [Group G] [MeasurableSpace N]
    (μ : Measure N) (w : G) (u : N → G) (f : G → ℂ) (g h : G) :
    siegelIntertwiningOp μ w u (fun x => f (x * h)) g =
      siegelIntertwiningOp μ w u f (g * h) := by
  simp only [siegelIntertwiningOp_def, mul_assoc]

/-- Additivity of the Siegel intertwining operator on integrable sections. -/
theorem siegelIntertwiningOp_add {N G : Type*} [Mul G] [MeasurableSpace N]
    (μ : Measure N) (w : G) (u : N → G) {f₁ f₂ : G → ℂ} (g : G)
    (hf₁ : Integrable (fun b => f₁ (w * u b * g)) μ)
    (hf₂ : Integrable (fun b => f₂ (w * u b * g)) μ) :
    siegelIntertwiningOp μ w u (f₁ + f₂) g =
      siegelIntertwiningOp μ w u f₁ g + siegelIntertwiningOp μ w u f₂ g := by
  rw [siegelIntertwiningOp_def, siegelIntertwiningOp_def, siegelIntertwiningOp_def]
  exact integral_add hf₁ hf₂

/-- $\mathbb{C}$-linearity of the Siegel intertwining operator under scalar multiplication. -/
theorem siegelIntertwiningOp_smul {N G : Type*} [Mul G] [MeasurableSpace N]
    (μ : Measure N) (w : G) (u : N → G) (c : ℂ) (f : G → ℂ) (g : G) :
    siegelIntertwiningOp μ w u (c • f) g = c * siegelIntertwiningOp μ w u f g := by
  simp only [siegelIntertwiningOp_def, Pi.smul_apply, smul_eq_mul, integral_const_mul]

/-- **Rank-1 Constant-Term Functional Equation Symmetry**: whenever an intertwining family
$M(s)$ satisfies the involutive functional equation $M(-s)(M(s) f_s) = f_s$, the rank-1
Siegel Eisenstein constant term $C(s, f_s) = f_s + M(s) f_s$ is invariant under the functional
equation reflection $(s, f_s) \mapsto (-s, M(s) f_s)$. -/
theorem constantTermOne_functionalEq_symm {G : Type*} (f : ℂ → G → ℂ)
    (M : ℂ → (G → ℂ) → (G → ℂ)) (s : ℂ)
    (hinv : M (-s) (M s (f s)) = f s) (g : G) :
    M s (f s) g + M (-s) (M s (f s)) g = f s g + M s (f s) g := by
  rw [hinv, add_comm]

/-- **Kudla-Rallis Equivariance of the Siegel Eisenstein Functional Equation**: because the
Kudla-Rallis Siegel eigenvalue polynomial $P_{m, n, r_0}(s)$ is even in $s$, any Siegel
Eisenstein series satisfying the functional equation $E(g, s, f) = E(g, -s, M(s) f)$
automatically satisfies the regularized functional equation
$P_{m, n, r_0}(s) E(g, s, f) = P_{m, n, r_0}(-s) E(g, -s, M(s) f)$. -/
theorem siegelEisenstein_functionalEq_kudlaRallis_equivariance {G : Type*}
    (m n r₀ : ℕ) (E : ℂ → (G → ℂ) → G → ℂ) (M : ℂ → (G → ℂ) → (G → ℂ))
    (f : ℂ → G → ℂ) (s : ℂ) (g : G)
    (hFE : E s (f s) g = E (-s) (M s (f s)) g) :
    Polynomial.eval s (kudlaRallisEigenPoly m n r₀) * E s (f s) g =
      Polynomial.eval (-s) (kudlaRallisEigenPoly m n r₀) * E (-s) (M s (f s)) g := by
  rw [kudlaRallisEigenPoly_eval_neg, hFE]

end FunctionalEquationFramework

/-! ### Section 3: Unified Kudla-Rallis-Ichino Regularization and Weil-Range Synthesis -/

section RegularizationSynthesis

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Kudla-Rallis regularizing normalization scalar $P_{m, n, r_0}(s_0)^{-1}$ at the
Siegel-Weil point $s_0 = (m - n)/2$. -/
noncomputable def kudlaRallisRegScalar (m n r₀ : ℕ) : ℂ :=
  (Polynomial.eval (siegelWeilPoint m n) (kudlaRallisEigenPoly m n r₀))⁻¹

theorem kudlaRallisRegScalar_def (m n r₀ : ℕ) :
    kudlaRallisRegScalar m n r₀ =
      (Polynomial.eval (siegelWeilPoint m n) (kudlaRallisEigenPoly m n r₀))⁻¹ := by
  rfl

/-- Whenever the Kudla-Rallis nonvanishing condition holds at the Siegel-Weil point, multiplying
the regularizing normalization scalar by $P_{m, n, r_0}(s_0)$ equals $1$. -/
theorem kudlaRallisRegScalar_mul_eval (m n r₀ : ℕ) (hn : 1 ≤ n)
    (hcond : ∀ r ∈ Finset.Icc 1 r₀, m ≠ n + r) :
    kudlaRallisRegScalar m n r₀ *
      Polynomial.eval (siegelWeilPoint m n) (kudlaRallisEigenPoly m n r₀) = 1 := by
  rw [kudlaRallisRegScalar_def]
  exact inv_mul_cancel₀
    ((kudlaRallisEigenPoly_eval_siegelWeilPoint_ne_zero_iff m n r₀ hn).mpr hcond)

/-- **Exact Trivial-Module Recovery via Regularization**: on any trivial
$\mathfrak{gl}_m(\mathbb{C})$-module $T$, applying the Kudla-Rallis central operator
$z \in Z(U(\mathfrak{gl}_m(\mathbb{C})))$ and normalizing by $P_{m, n, r_0}(s_0)^{-1}$ recovers
every element $x \in T$ identically. -/
theorem kudlaRallisReg_trivial_recovery (m n r₀ : ℕ) (hn : 1 ≤ n)
    (hcond : ∀ r ∈ Finset.Icc 1 r₀, m ≠ n + r)
    {T : Type*} [AddCommGroup T] [Module ℂ T]
    [LieRingModule (Matrix (Fin m) (Fin m) ℂ) T]
    [LieModule ℂ (Matrix (Fin m) (Fin m) ℂ) T]
    (hTriv : ∀ (A : Matrix (Fin m) (Fin m) ℂ) (w : T), ⁅A, w⁆ = 0) (x : T) :
    kudlaRallisRegScalar m n r₀ •
      TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin m) (Fin m) ℂ) T
        ((kudlaRallisOpV m n r₀ : Subalgebra.center ℂ (glUEA m ℂ)) : glUEA m ℂ) x = x := by
  rw [kudlaRallisOpV_trivial_eq_eigenPoly_siegelWeilPoint m n r₀ hTriv x,
    ← mul_smul, kudlaRallisRegScalar_mul_eval m n r₀ hn hcond, one_smul]

/-- **Unified Kudla-Rallis-Ichino Regularization Synthesis**: for any unitary dual pair
$(U(V), U(n, n))$ with $\dim V = m$, $n \ge 1$, Witt index bound $r_0$, and nonvanishing condition
$m \neq n + r$ for all $1 \le r \le r_0$, the matched central pair
$(z, z') = (\mathrm{kudlaRallisOpV}, \mathrm{kudlaRallisOpW})$ simultaneously satisfies:
1. $z$ annihilates every parabolic boundary stratum $r \in [1, r_0]$ with $2r \le m$;
2. $z'$ acts on every Siegel principal series functional of weight `siegelWeight n s` by the
   scalar $P_{m, n, r_0}(s)$, and $P_{m, n, r_0}(s) = P_{m, n, r_0}(-s)$ is even in $s$;
3. $P_{m, n, r_0}(s_0) \neq 0$ at the Siegel-Weil point $s_0 = (m - n)/2$, and
   $P_{m, n, r_0}(s_0)^{-1} \cdot (z \cdot x) = x$ on every trivial
   $\mathfrak{gl}_m(\mathbb{C})$-module $T$. -/
theorem kudlaRallisReg_unified_synthesis.{u, v, w} (m n r₀ : ℕ) (hn : 1 ≤ n)
    (hcond : ∀ r ∈ Finset.Icc 1 r₀, m ≠ n + r) :
    (∀ (r : ℕ), r ∈ Finset.Icc 1 r₀ → 2 * r ≤ m →
      ∀ (M : Type u) [AddCommGroup M] [Module ℂ M]
        [LieRingModule (Matrix (Fin m) (Fin m) ℂ) M]
        [LieModule ℂ (Matrix (Fin m) (Fin m) ℂ) M] (ev : M →ₗ[ℂ] ℂ),
        (∀ (i j : Fin m), i < j → ∀ v : M, ev ⁅glUnit m ℂ i j, v⁆ = 0) →
        (∀ (i : Fin m) (v : M),
          ev ⁅glUnit m ℂ i i, v⁆ = thetaBoundaryWeight m n r i * ev v) →
        ∀ v : M,
          ev (TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin m) (Fin m) ℂ) M
            ((kudlaRallisOpV m n r₀ : Subalgebra.center ℂ (glUEA m ℂ)) : glUEA m ℂ) v) = 0) ∧
    (∀ (s : ℂ) (M' : Type w) [AddCommGroup M'] [Module ℂ M']
      [LieRingModule (Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) M']
      [LieModule ℂ (Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) M'] (ev : M' →ₗ[ℂ] ℂ),
      (∀ (i j : Fin (2 * n)), i < j → ∀ v : M', ev ⁅glUnit (2 * n) ℂ i j, v⁆ = 0) →
      (∀ (i : Fin (2 * n)) (v : M'),
        ev ⁅glUnit (2 * n) ℂ i i, v⁆ = siegelWeight n s i * ev v) →
      ∀ v : M',
        ev (TauCeti.UniversalEnvelopingAlgebra.representation ℂ
          (Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) M'
          ((kudlaRallisOpW m n r₀ : Subalgebra.center ℂ (glUEA (2 * n) ℂ)) :
            glUEA (2 * n) ℂ) v) =
          (kudlaRallisEigenPoly m n r₀).eval s * ev v) ∧
    (∀ (s : ℂ),
      Polynomial.eval (-s) (kudlaRallisEigenPoly m n r₀) =
        Polynomial.eval s (kudlaRallisEigenPoly m n r₀)) ∧
    (Polynomial.eval (siegelWeilPoint m n) (kudlaRallisEigenPoly m n r₀) ≠ 0) ∧
    (∀ (T : Type v) [AddCommGroup T] [Module ℂ T]
      [LieRingModule (Matrix (Fin m) (Fin m) ℂ) T]
      [LieModule ℂ (Matrix (Fin m) (Fin m) ℂ) T],
      (∀ (A : Matrix (Fin m) (Fin m) ℂ) (w : T), ⁅A, w⁆ = 0) →
      ∀ x : T,
        kudlaRallisRegScalar m n r₀ •
          TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin m) (Fin m) ℂ) T
            ((kudlaRallisOpV m n r₀ : Subalgebra.center ℂ (glUEA m ℂ)) : glUEA m ℂ) x = x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr h2r M _ _ _ _ ev hUpper hCartan v
    exact kudlaRallisOpV_annihilates_boundary m n r₀ r hr h2r ev hUpper hCartan v
  · intro s M' _ _ _ _ ev hUpper hCartan v
    exact kudlaRallisOpW_eigenvalue_eq_poly m n r₀ s ev hUpper hCartan v
  · intro s
    exact kudlaRallisEigenPoly_eval_neg m n r₀ s
  · exact (kudlaRallisEigenPoly_eval_siegelWeilPoint_ne_zero_iff m n r₀ hn).mpr hcond
  · intro T _ _ _ _ hTriv x
    exact kudlaRallisReg_trivial_recovery m n r₀ hn hcond hTriv x

/-- **Fourier Rank Truncation on the Rallis Weil-Range Submodule $R_n(V)$**: for any section
$f \in R_n(V) \le I_n(s_0, \chi)$ whose Hermitian Fourier coefficients are summable and vanish on
non-represented matrices $\beta \in \mathrm{Herm}_n(F)$, its Fourier expansion truncates strictly
to matrix ranks $0 \le r \le \min(m, n)$. -/
theorem rallisImage_fourierExpansion_truncates
    {G W F : Type*} [Group G] [AddCommGroup W] [Module ℂ W] [Field F] [StarRing F]
    (P : Subgroup G) (χ : P →* ℂˣ) (ν : P →* ℝˣ) (m n : ℕ)
    (H : HermitianMat m F)
    (ω : Representation ℂ G W) (ev₀ : W →ₗ[ℂ] ℂ)
    (hP : ∀ (p : P) (Φ : W),
      ev₀ (ω (p : G) Φ) = siegelFactor P χ ν n (siegelWeilPoint m n) p * ev₀ Φ)
    (coeff : HermitianMat n F → SiegelSection G P χ ν n (siegelWeilPoint m n) →ₗ[ℂ] ℂ)
    (hvan : ∀ f ∈ rallisImage P χ ν m n ω ev₀ hP,
      ∀ β : HermitianMat n F, ¬ IsRepresentedBy H β → coeff β f = 0)
    {f : SiegelSection G P χ ν n (siegelWeilPoint m n)}
    (hf : f ∈ rallisImage P χ ν m n ω ev₀ hP)
    (hsum : Summable (fun β : HermitianMat n F => coeff β f)) :
    (∑' β : HermitianMat n F, coeff β f) =
      ∑ r ∈ Finset.range (min m n + 1), fourierRankSum n F r (fun β => coeff β f) := by
  have hle := rallisImage_le_vanishingAboveRank P χ ν n m H ω ev₀ hP coeff hvan
  have hmem : f ∈ vanishingAboveRank P χ ν n (siegelWeilPoint m n) coeff m := hle hf
  rw [mem_vanishingAboveRank_iff] at hmem
  exact fourierExpansion_eq_sum_le_rank_of_vanishing n F m (fun β => coeff β f) hsum hmem

end RegularizationSynthesis

/-! ### Section 4: Concrete Capstone Non-Vacuity Witnesses (`U(1, 1)` and `U(2, 1)`) -/

section CapstoneWitnesses

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Capstone Witness 1 ($\mathrm{U}(1, 1)$)**: simultaneously instantiates:
1. the $n = 1$ Bruhat rank stratification and two-coset constant-term functional-equation symmetry;
2. the Kudla-Rallis central regularizer for $U(1, 1)$ ($m = 2, n = 2, r_0 = 1$)
   with exact eigenvalue $P(0) = -4 \neq 0$, regularizing scalar $-1/4$, and exact identity
   recovery on `TraceCharModule 2 ℂ 0`. -/
private theorem witness_U11_regularized (x : TraceCharModule 2 ℂ 0) :
    (bruhatWeyl 1 0 ℂ = 1 ∧
      bruhatRank (bruhatWeyl 1 0 ℂ) = 0 ∧
      bruhatRank (bruhatWeyl 1 1 ℂ) = 1 ∧
      Disjoint (bruhatDoubleCoset 1 0 ℂ) (bruhatDoubleCoset 1 1 ℂ)) ∧
    (Polynomial.eval (siegelWeilPoint 2 2) (kudlaRallisEigenPoly 2 2 1) = -4) ∧
    (kudlaRallisRegScalar 2 2 1 = -(1 : ℂ) / 4) ∧
    (kudlaRallisRegScalar 2 2 1 •
      TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin 2) (Fin 2) ℂ)
        (TraceCharModule 2 ℂ 0)
        ((kudlaRallisOpV 2 2 1 : Subalgebra.center ℂ (glUEA 2 ℂ)) : glUEA 2 ℂ) x = x) ∧
    (let G := Equiv.Perm (Fin 2)
     let f : ℂ → G → ℂ := fun _ g => if g = 1 then 1 else 2
     let M : ℂ → (G → ℂ) → (G → ℂ) := fun _ φ g => φ (Equiv.swap 0 1 * g)
     M 1 (f 1) 1 + M (-1) (M 1 (f 1)) 1 = f 1 1 + M 1 (f 1) 1) := by
  refine ⟨⟨bruhatWeyl_zero 1 ℂ, bruhatRank_bruhatWeyl (Nat.zero_le 1),
    bruhatRank_bruhatWeyl (le_refl 1),
    bruhatDoubleCoset_disjoint (Nat.zero_le 1) (le_refl 1) Nat.zero_ne_one⟩,
    u11_n2_eigenPoly_eval_siegelWeilPoint, ?_, ?_, ?_⟩
  · rw [kudlaRallisRegScalar_def, u11_n2_eigenPoly_eval_siegelWeilPoint]
    norm_num
  · rw [kudlaRallisOpV_traceCharZero_apply, ← mul_smul,
      kudlaRallisRegScalar_mul_eval 2 2 1 (by omega)
        (fun r hr => by simp only [Finset.mem_Icc] at hr; omega),
      one_smul]
  · dsimp only
    refine constantTermOne_functionalEq_symm (fun _ g => if g = 1 then (1 : ℂ) else 2)
      (fun _ φ g => φ (Equiv.swap 0 1 * g)) 1 ?_ 1
    funext g
    simp [← mul_assoc]

/-- **Capstone Witness 2 ($\mathrm{U}(2, 1)$)**: simultaneously instantiates for
$(m, n, r_0) = (3, 1, 1)$:
1. the Siegel-Weil point $s_0 = 1$ and exact Siegel eigenvalue polynomial $P(s) = 2s^2$;
2. nonvanishing $P(1) = 2 \neq 0$ and regularizing normalization scalar $1/2$;
3. exact identity recovery $(1/2) \cdot (z \cdot x) = x$ on `TraceCharModule 3 ℂ 0`;
4. exact full-rank determinant characterization on $\beta = I_1 \in \mathrm{Herm}_1(\mathbb{C})$. -/
private theorem witness_U21_regularized (s : ℂ) (x : TraceCharModule 3 ℂ 0) :
    (siegelWeilPoint 3 1 = 1) ∧
    (Polynomial.eval s (kudlaRallisEigenPoly 3 1 1) = 2 * s ^ 2) ∧
    (Polynomial.eval (siegelWeilPoint 3 1) (kudlaRallisEigenPoly 3 1 1) = 2) ∧
    (kudlaRallisRegScalar 3 1 1 = (1 : ℂ) / 2) ∧
    (kudlaRallisRegScalar 3 1 1 •
      TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin 3) (Fin 3) ℂ)
        (TraceCharModule 3 ℂ 0)
        ((kudlaRallisOpV 3 1 1 : Subalgebra.center ℂ (glUEA 3 ℂ)) : glUEA 3 ℂ) x = x) ∧
    (let β₁ : HermitianMat 1 ℂ := ⟨1, mem_hermitianMat_iff.mpr Matrix.isHermitian_one⟩
     β₁ ∈ hermitianRankStratum 1 1 ℂ ∧ β₁.1.det ≠ 0) := by
  refine ⟨u21_n1_siegelWeilPoint, u21_n1_eigenPoly_eval s, u21_n1_eigenPoly_eval_siegelWeilPoint,
    ?_, ?_, ?_⟩
  · rw [kudlaRallisRegScalar_def, u21_n1_eigenPoly_eval_siegelWeilPoint]
    norm_num
  · rw [kudlaRallisOpV_traceCharZero_apply, ← mul_smul,
      kudlaRallisRegScalar_mul_eval 3 1 1 (by omega)
        (fun r hr => by simp only [Finset.mem_Icc] at hr; omega),
      one_smul]
  · dsimp only
    let β₁ : HermitianMat 1 ℂ := ⟨1, mem_hermitianMat_iff.mpr Matrix.isHermitian_one⟩
    have hdet : β₁.1.det ≠ 0 := by simp [β₁]
    exact ⟨(mem_hermitianRankStratum_full_iff_det_ne_zero 1 ℂ).mpr hdet, hdet⟩

end CapstoneWitnesses

end PaperLib.UnitarySiegelEisenstein
