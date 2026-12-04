module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Rev
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Polarized Frobenius Similitude Purity and Mazur Newton-Above-Hodge Admissibility

This module develops the unconditional linear-algebraic and combinatorial core comparing
archimedean Hodge--Riemann weight purity with $p$-adic Newton-above-Hodge polygon admissibility,
grounded in Deligne (1980, *Weil II*), Mazur (1972), Kottwitz (1985, 1992), Shin (2011, §§4, 6),
and Caraiani (2012, §§3, 7).

On primitive middle-degree cohomology $H^{n-1}_{\mathrm{prim}}(X)$ of a smooth projective PEL
unitary Shimura variety polarized by an ample line bundle, the Hodge--Riemann bilinear relations
induce a positive-definite Hermitian form $H \in M_n(\mathbb{C})$ with respect to which arithmetic
Frobenius $\Phi \in M_n(\mathbb{C})$ acts as a $q^w$-similitude $\Phi^{\mathrm{H}} H \Phi = q^w H$
($q > 1$, $w \in \mathbb{R}$). Under standard Lean axioms, we prove:

1. **Exact weight-$w$ purity and eigenspace orthogonality**: every complex eigenvalue $\lambda$ of
   $\Phi$ satisfies $\lVert \lambda \rVert^2 = q^w$, $\lVert \lambda \rVert = q^{w/2}$, and
   archimedean slope $\log_q \lVert \lambda \rVert = w / 2$; eigenvectors whose eigenvalues satisfy
   $\lambda_1 \overline{\lambda_2} \neq q^w$ (in particular, distinct eigenvalues) are strictly
   $H$-orthogonal.
2. **Invertibility, determinant purity, normalized isometry, and semisimplicity**: $\Phi$ is
   invertible with $\lVert \det \Phi \rVert = q^{n w / 2}$, the rescaled operator $q^{-w/2} \Phi$
   is $H$-unitary, and $\Phi$ is semisimple with zero nontrivial Jordan blocks.
3. **Mazur's inequality and polarized Newton polygon dominance**: for rational slope tuples
   $\mu, \nu : \mathrm{Fin}\, n \to \mathbb{Q}$, Mazur admissibility forms a convex partial order
   whose unique maximum on polarized weight-$w$ Hodge polygons is the constant basic
   (supersingular) polygon $w / 2$, while every $p$-adic Newton slope is confined to the extreme
   Hodge interval $[\mu_0, \mu_{n-1}]$.
4. **Concrete producers and sharpness counterexamples**: explicit Gaussian, non-diagonal elliptic,
   and three-dimensional unitary Frobenius similitudes, signature $(1, m + 1)$ and fourfold
   semi-ordinary Newton polygons, and indefinite Hermitian counterexamples breaking both Weil
   eigenvalue purity and Jordan-block semisimplicity when positive-definiteness is dropped.

## Main declarations

* `hermPairing`: the sesquilinear Hermitian pairing $\langle u, v \rangle_H = u^{\mathrm{H}} H v$.
* `PolarizedFrobeniusSpace`: a positive-definite Hermitian form $H$ equipped with a
  $q^w$-similitude Frobenius endomorphism $\Phi$.
* `PolarizedFrobeniusSpace.eigenvalue_norm_eq`: exact weight-$w$ purity
  $\lVert \mu \rVert = q^{w/2}$ for every Frobenius eigenvalue.
* `PolarizedFrobeniusSpace.eigenvector_orthogonal_of_mul_star_ne`: strict $H$-orthogonality of
  non-dual Frobenius eigenspaces.
* `PolarizedFrobeniusSpace.jordan_block_eq_zero`: unconditional vanishing of nontrivial Frobenius
  Jordan blocks.
* `prefixSlope`: cumulative $k$-term prefix sum of a rational slope tuple.
* `MazurAdmissible`: Mazur's Newton-above-Hodge polygon dominance relation with matching endpoint.
* `PolarizedSlope`: Poincaré / PEL duality symmetry $\nu_i + \nu_{n - 1 - i} = w$.
* `mazurAdmissible_basicSlope`: admissibility and maximality of the constant basic slope $w / 2$
  over polarized Hodge polygons.
* `mazurAdmissible_slope_bounds`: extreme-slope confinement $\mu_0 \le \nu_i \le \mu_{n-1}$ for
  every admissible Newton slope.
* `indefinite_similitude_purity_counterexample`: sharpness counterexample showing indefinite
  Hermitian similitudes violate Weil eigenvalue purity.

## Source correspondence

* `def:ag05-nhp-herm-pairing` ↔ `hermPairing`
* `def:ag05-nhp-polarized-space` ↔ `PolarizedFrobeniusSpace`
* `lem:ag05-nhp-pairing-similitude` ↔ `PolarizedFrobeniusSpace.hermPairing_frobenius`
* `thm:ag05-nhp-eigenvalue-purity` ↔ `PolarizedFrobeniusSpace.eigenvalue_purity_of_exists`
* `cor:ag05-nhp-archimedean-slope` ↔ `PolarizedFrobeniusSpace.archimedean_slope_eq`
* `prop:ag05-nhp-orthogonality` ↔ `PolarizedFrobeniusSpace.eigenvector_orthogonal_of_mul_star_ne`
* `thm:ag05-nhp-det-purity` ↔ `PolarizedFrobeniusSpace.norm_det_frobenius`
* `def:ag05-nhp-normalized-frob` ↔ `normalizedFrobenius`
* `prop:ag05-nhp-normalized-isometry` ↔ `normalizedFrobenius_isometry`
* `thm:ag05-nhp-jordan-vanishing` ↔ `PolarizedFrobeniusSpace.jordan_block_eq_zero`
* `cor:ag05-nhp-generalized-eigenspace` ↔ `PolarizedFrobeniusSpace.pow_sub_smul_mulVec_eq_zero_iff`
* `def:ag05-nhp-prefix-slope` ↔ `prefixSlope`
* `def:ag05-nhp-mazur-admissible` ↔ `MazurAdmissible`
* `prop:ag05-nhp-mazur-poset` ↔ `mazurAdmissible_antisymm`
* `prop:ag05-nhp-mazur-convex` ↔ `mazurAdmissible_convex_combo`
* `def:ag05-nhp-polarized-slope` ↔ `PolarizedSlope`
* `lem:ag05-nhp-polarized-endpoint` ↔ `polarizedSlope_prefixSlope_self`
* `def:ag05-nhp-basic-slope` ↔ `basicSlope`
* `thm:ag05-nhp-basic-maximal` ↔ `mazurAdmissible_basicSlope`
* `cor:ag05-nhp-basic-unique` ↔ `eq_basicSlope_of_mazurAdmissible_basicSlope`
* `thm:ag05-nhp-slope-squeeze` ↔ `mazurAdmissible_slope_bounds`
* `def:ag05-nhp-trivial-hodge` ↔ `trivialHodgeSlope`
* `cor:ag05-nhp-trivial-hodge-bounds` ↔ `mazurAdmissible_trivialHodgeSlope_bounds`
* `prop:ag05-nhp-concrete-frob` ↔ `ellipticRotationFrobeniusSpace`
* `prop:ag05-nhp-fourfold-polygon` ↔ `mazurAdmissible_fourfoldSemiOrdinarySlope`
* `thm:ag05-nhp-indefinite-counterexample` ↔ `indefinite_similitude_purity_counterexample`
* `thm:ag05-nhp-jordan-counterexample` ↔ `indefinite_similitude_jordan_counterexample`
-/

@[expose] public section

namespace GaloisRepresentations.RamanujanWeightPurity.NewtonHodgePurity

open Matrix
open scoped ComplexOrder

/-!
## 1. Sesquilinear Hermitian Pairing and Polarized Frobenius Similitude Spaces
-/

/-- The sesquilinear pairing $\langle u, v \rangle_H = u^{\mathrm{H}} H v$ associated to a complex
$n \times n$ matrix $H$. -/
def hermPairing {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) : ℂ :=
  star u ⬝ᵥ (H *ᵥ v)

/-- Unfolding characterization of `hermPairing`. -/
theorem hermPairing_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) :
    hermPairing H u v = star u ⬝ᵥ (H *ᵥ v) := rfl

@[simp]
theorem hermPairing_zero_left {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    hermPairing H 0 v = 0 := by simp [hermPairing]

@[simp]
theorem hermPairing_zero_right {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    hermPairing H u 0 = 0 := by simp [hermPairing]

@[simp]
theorem hermPairing_add_left {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (u₁ u₂ v : Fin n → ℂ) :
    hermPairing H (u₁ + u₂) v = hermPairing H u₁ v + hermPairing H u₂ v := by
  simp [hermPairing, add_dotProduct]

@[simp]
theorem hermPairing_add_right {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (u v₁ v₂ : Fin n → ℂ) :
    hermPairing H u (v₁ + v₂) = hermPairing H u v₁ + hermPairing H u v₂ := by
  simp [hermPairing, mulVec_add, dotProduct_add]

@[simp]
theorem hermPairing_smul_left {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (u v : Fin n → ℂ) :
    hermPairing H (c • u) v = star c * hermPairing H u v := by
  simp [hermPairing, star_smul, smul_dotProduct]

@[simp]
theorem hermPairing_smul_right {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (u v : Fin n → ℂ) :
    hermPairing H u (c • v) = c * hermPairing H u v := by
  simp [hermPairing, mulVec_smul, dotProduct_smul]

/-- Conjugate symmetry of `hermPairing` when `H` is Hermitian. -/
theorem hermPairing_conj_symm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (u v : Fin n → ℂ) :
    star (hermPairing H u v) = hermPairing H v u := by
  rw [hermPairing, star_dotProduct, star_star, star_mulVec, ← dotProduct_mulVec, hH.eq,
    ← hermPairing]

/-- Positive-definiteness of `H` implies strict positivity of the real part of diagonal pairings
on nonzero vectors. -/
theorem hermPairing_re_pos {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosDef)
    {v : Fin n → ℂ} (hv : v ≠ 0) :
    0 < RCLike.re (hermPairing H v v) :=
  hH.re_dotProduct_pos hv

/-- Positive-definiteness of `H` implies `hermPairing H v v ≠ 0` for every nonzero vector `v`. -/
theorem hermPairing_self_ne_zero {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosDef)
    {v : Fin n → ℂ} (hv : v ≠ 0) :
    hermPairing H v v ≠ 0 := by
  intro hzero
  have hpos : 0 < RCLike.re (hermPairing H v v) := hermPairing_re_pos hH hv
  rw [hzero, map_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Compatibility of `hermPairing` with simultaneous linear transformation `u ↦ A *ᵥ u`,
`v ↦ A *ᵥ v`. -/
theorem hermPairing_mulVec {n : ℕ} (H A : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) :
    hermPairing H (A *ᵥ u) (A *ᵥ v) = hermPairing (Aᴴ * H * A) u v := by
  simp only [hermPairing, star_mulVec, dotProduct_mulVec, vecMul_vecMul, mul_assoc]

/-- A polarized Frobenius similitude space of dimension `n`, residue base `q > 1`, and motivic
weight `w : ℝ`, consisting of a positive-definite Hermitian polarization `H ∈ M_n(ℂ)` and a
Frobenius operator `Φ ∈ M_n(ℂ)` satisfying the Hodge--Riemann similitude identity
`Φᴴ * H * Φ = (q ^ w) • H`. -/
@[ext]
structure PolarizedFrobeniusSpace (n : ℕ) (q w : ℝ) where
  /-- The polarizing positive-definite Hermitian matrix `H ∈ M_n(ℂ)`. -/
  polarization : Matrix (Fin n) (Fin n) ℂ
  /-- The arithmetic Frobenius endomorphism `Φ ∈ M_n(ℂ)`. -/
  frobenius : Matrix (Fin n) (Fin n) ℂ
  /-- The residue cardinality parameter satisfies `1 < q`. -/
  one_lt_base : 1 < q
  /-- Hodge--Riemann positive-definiteness of `polarization`. -/
  posDef_polarization : polarization.PosDef
  /-- Frobenius `q ^ w`-similitude equation `Φᴴ * H * Φ = (q ^ w) • H`. -/
  frobenius_similitude : frobeniusᴴ * polarization * frobenius = (q ^ w : ℝ) • polarization

namespace PolarizedFrobeniusSpace

/-- The residue base `q` of a `PolarizedFrobeniusSpace` is strictly positive. -/
theorem base_pos {n : ℕ} {q w : ℝ} (P : PolarizedFrobeniusSpace n q w) : 0 < q :=
  lt_trans zero_lt_one P.one_lt_base

/-- Every real power `q ^ s` of the residue base is strictly positive. -/
theorem rpow_base_pos {n : ℕ} {q w : ℝ} (P : PolarizedFrobeniusSpace n q w) (s : ℝ) : 0 < q ^ s :=
  Real.rpow_pos_of_pos P.base_pos s

/-- The polarization matrix of a `PolarizedFrobeniusSpace` is Hermitian. -/
theorem isHermitian_polarization {n : ℕ} {q w : ℝ} (P : PolarizedFrobeniusSpace n q w) :
    P.polarization.IsHermitian := P.posDef_polarization.isHermitian

/-- Sesquilinear form of the Frobenius similitude identity: applying `P.frobenius` to both
arguments scales `hermPairing P.polarization` by `q ^ w`. -/
theorem hermPairing_frobenius {n : ℕ} {q w : ℝ} (P : PolarizedFrobeniusSpace n q w)
    (u v : Fin n → ℂ) :
    hermPairing P.polarization (P.frobenius *ᵥ u) (P.frobenius *ᵥ v) =
      ((q ^ w : ℝ) : ℂ) * hermPairing P.polarization u v := by
  rw [hermPairing_mulVec, P.frobenius_similitude, hermPairing, ← Complex.coe_smul,
    smul_mulVec, dotProduct_smul, smul_eq_mul]
  rfl

/-!
## 2. Exact Weight-$w$ Eigenvalue Purity and Eigenspace Orthogonality
-/

private lemma star_mul_self_eq_norm_sq (μ : ℂ) :
    star μ * μ = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma mul_star_self_eq_norm_sq (μ : ℂ) :
    μ * star μ = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, star_mul_self_eq_norm_sq]

/-- Every eigenvalue `μ ∈ ℂ` of `P.frobenius` with a nonzero eigenvector `v` has squared complex
norm equal to `q ^ w`. -/
theorem eigenvalue_norm_sq_eq {n : ℕ} {q w : ℝ} (P : PolarizedFrobeniusSpace n q w)
    {μ : ℂ} {v : Fin n → ℂ} (hv : v ≠ 0) (heig : P.frobenius *ᵥ v = μ • v) :
    ‖μ‖ ^ 2 = q ^ w := by
  have hsim := P.hermPairing_frobenius v v
  rw [heig, hermPairing_smul_left, hermPairing_smul_right, ← mul_assoc,
    star_mul_self_eq_norm_sq] at hsim
  have hne : hermPairing P.polarization v v ≠ 0 :=
    hermPairing_self_ne_zero P.posDef_polarization hv
  exact Complex.ofReal_injective (mul_right_cancel₀ hne hsim)

/-- Every eigenvalue `μ ∈ ℂ` of `P.frobenius` with a nonzero eigenvector `v` has exact archimedean
weight-$w$ norm `‖μ‖ = q ^ (w / 2)`. -/
theorem eigenvalue_norm_eq {n : ℕ} {q w : ℝ} (P : PolarizedFrobeniusSpace n q w)
    {μ : ℂ} {v : Fin n → ℂ} (hv : v ≠ 0) (heig : P.frobenius *ᵥ v = μ • v) :
    ‖μ‖ = q ^ (w / 2) := by
  have hsq : ‖μ‖ ^ 2 = (q ^ (w / 2)) ^ 2 := by
    rw [P.eigenvalue_norm_sq_eq hv heig, ← Real.rpow_natCast (q ^ (w / 2)) 2,
      ← Real.rpow_mul P.base_pos.le]
    push_cast
    rw [div_mul_cancel₀ w two_ne_zero]
  exact (sq_eq_sq₀ (norm_nonneg μ) (Real.rpow_nonneg P.base_pos.le (w / 2))).mp hsq

/-- Existential formulation of Weil weight-$w$ purity: every complex eigenvalue of `P.frobenius`
satisfies `‖μ‖ ^ 2 = q ^ w` and `‖μ‖ = q ^ (w / 2)`. -/
theorem eigenvalue_purity_of_exists {n : ℕ} {q w : ℝ} (P : PolarizedFrobeniusSpace n q w)
    {μ : ℂ} (hμ : ∃ v : Fin n → ℂ, v ≠ 0 ∧ P.frobenius *ᵥ v = μ • v) :
    ‖μ‖ ^ 2 = q ^ w ∧ ‖μ‖ = q ^ (w / 2) := by
  rcases hμ with ⟨v, hv, heig⟩
  exact ⟨P.eigenvalue_norm_sq_eq hv heig, P.eigenvalue_norm_eq hv heig⟩

/-- Every complex eigenvalue of `P.frobenius` is nonzero. -/
theorem eigenvalue_ne_zero {n : ℕ} {q w : ℝ} (P : PolarizedFrobeniusSpace n q w)
    {μ : ℂ} {v : Fin n → ℂ} (hv : v ≠ 0) (heig : P.frobenius *ᵥ v = μ • v) :
    μ ≠ 0 := by
  intro hzero
  have hnorm := P.eigenvalue_norm_eq hv heig
  rw [hzero, norm_zero] at hnorm
  exact (ne_of_gt (P.rpow_base_pos (w / 2))) hnorm.symm

/-- Every complex eigenvalue `μ` of `P.frobenius` has pure archimedean base-`q` logarithmic slope
`Real.log ‖μ‖ / Real.log q = w / 2`. -/
theorem archimedean_slope_eq {n : ℕ} {q w : ℝ} (P : PolarizedFrobeniusSpace n q w)
    {μ : ℂ} {v : Fin n → ℂ} (hv : v ≠ 0) (heig : P.frobenius *ᵥ v = μ • v) :
    Real.log ‖μ‖ / Real.log q = w / 2 := by
  have hlogq : Real.log q ≠ 0 := ne_of_gt (Real.log_pos P.one_lt_base)
  rw [P.eigenvalue_norm_eq hv heig, Real.rpow_def_of_pos P.base_pos, Real.log_exp,
    mul_div_cancel_left₀ (w / 2) hlogq]

/-- Eigenvectors `v₁, v₂` of `P.frobenius` whose eigenvalues satisfy `μ₁ * star μ₂ ≠ q ^ w` are
strictly orthogonal under the Hermitian polarization `P.polarization`. -/
theorem eigenvector_orthogonal_of_mul_star_ne {n : ℕ} {q w : ℝ}
    (P : PolarizedFrobeniusSpace n q w) {μ₁ μ₂ : ℂ} {v₁ v₂ : Fin n → ℂ}
    (heig₁ : P.frobenius *ᵥ v₁ = μ₁ • v₁) (heig₂ : P.frobenius *ᵥ v₂ = μ₂ • v₂)
    (hne : μ₁ * star μ₂ ≠ ((q ^ w : ℝ) : ℂ)) :
    star v₁ ⬝ᵥ (P.polarization *ᵥ v₂) = 0 := by
  have hsim := P.hermPairing_frobenius v₁ v₂
  rw [heig₁, heig₂, hermPairing_smul_left, hermPairing_smul_right, ← mul_assoc,
    hermPairing_def] at hsim
  have hstar_ne : star μ₁ * μ₂ - ((q ^ w : ℝ) : ℂ) ≠ 0 := by
    intro hsub
    have heq : star μ₁ * μ₂ = ((q ^ w : ℝ) : ℂ) := sub_eq_zero.mp hsub
    have hconj : star (star μ₁ * μ₂) = star ((q ^ w : ℝ) : ℂ) := congrArg star heq
    rw [star_mul, star_star, mul_comm (star μ₂) μ₁, RCLike.star_def, Complex.conj_ofReal] at hconj
    exact hne hconj
  have hzero : (star μ₁ * μ₂ - ((q ^ w : ℝ) : ℂ)) * (star v₁ ⬝ᵥ (P.polarization *ᵥ v₂)) = 0 := by
    rw [sub_mul, hsim, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left hstar_ne

/-- Eigenvectors of `P.frobenius` belonging to distinct eigenvalues `μ₁ ≠ μ₂` (with `v₁ ≠ 0`) are
automatically orthogonal under `P.polarization`. -/
theorem eigenvector_orthogonal_of_ne {n : ℕ} {q w : ℝ}
    (P : PolarizedFrobeniusSpace n q w) {μ₁ μ₂ : ℂ} {v₁ v₂ : Fin n → ℂ}
    (hv₁ : v₁ ≠ 0) (heig₁ : P.frobenius *ᵥ v₁ = μ₁ • v₁) (heig₂ : P.frobenius *ᵥ v₂ = μ₂ • v₂)
    (hne : μ₁ ≠ μ₂) :
    star v₁ ⬝ᵥ (P.polarization *ᵥ v₂) = 0 := by
  refine P.eigenvector_orthogonal_of_mul_star_ne heig₁ heig₂ ?_
  intro hprod
  have hself : μ₁ * star μ₁ = ((q ^ w : ℝ) : ℂ) := by
    rw [mul_star_self_eq_norm_sq, P.eigenvalue_norm_sq_eq hv₁ heig₁]
  have hμ₁ : μ₁ ≠ 0 := P.eigenvalue_ne_zero hv₁ heig₁
  have hstar_eq : star μ₂ = star μ₁ := mul_left_cancel₀ hμ₁ (hprod.trans hself.symm)
  exact hne (star_injective hstar_eq).symm

/-!
## 3. Invertibility, Determinant Purity, Normalized Isometry, and Semisimplicity
-/

/-- The squared norm of `det P.frobenius` equals `q ^ (n * w)`. -/
theorem norm_det_frobenius_sq {n : ℕ} {q w : ℝ} (P : PolarizedFrobeniusSpace n q w) :
    ‖P.frobenius.det‖ ^ 2 = q ^ ((n : ℝ) * w) := by
  have hdet := congrArg Matrix.det P.frobenius_similitude
  rw [det_mul, det_mul, det_conjTranspose, mul_right_comm, star_mul_self_eq_norm_sq,
    ← Complex.coe_smul, det_smul, Fintype.card_fin] at hdet
  have hH_unit : IsUnit P.polarization := P.posDef_polarization.isUnit
  have hH_det_ne : P.polarization.det ≠ 0 :=
    IsUnit.ne_zero ((isUnit_iff_isUnit_det P.polarization).mp hH_unit)
  have hpow : (((q ^ w : ℝ) : ℂ) ^ n) = (((q ^ ((n : ℝ) * w)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast (q ^ w) n, ← Real.rpow_mul P.base_pos.le,
      mul_comm w (n : ℝ)]
  rw [hpow] at hdet
  exact Complex.ofReal_injective (mul_right_cancel₀ hH_det_ne hdet)

/-- Determinant purity: `‖P.frobenius.det‖ = q ^ ((n : ℝ) * w / 2)`. -/
theorem norm_det_frobenius {n : ℕ} {q w : ℝ} (P : PolarizedFrobeniusSpace n q w) :
    ‖P.frobenius.det‖ = q ^ ((n : ℝ) * w / 2) := by
  have hsq : ‖P.frobenius.det‖ ^ 2 = (q ^ ((n : ℝ) * w / 2)) ^ 2 := by
    rw [P.norm_det_frobenius_sq, ← Real.rpow_natCast (q ^ ((n : ℝ) * w / 2)) 2,
      ← Real.rpow_mul P.base_pos.le]
    push_cast
    rw [div_mul_cancel₀ ((n : ℝ) * w) two_ne_zero]
  exact (sq_eq_sq₀ (norm_nonneg P.frobenius.det)
    (Real.rpow_nonneg P.base_pos.le ((n : ℝ) * w / 2))).mp hsq

/-- The determinant of `P.frobenius` is a unit in `ℂ`. -/
theorem isUnit_det_frobenius {n : ℕ} {q w : ℝ} (P : PolarizedFrobeniusSpace n q w) :
    IsUnit P.frobenius.det := by
  rw [isUnit_iff_ne_zero]
  intro hzero
  have hnorm := P.norm_det_frobenius
  rw [hzero, norm_zero] at hnorm
  exact (ne_of_gt (P.rpow_base_pos ((n : ℝ) * w / 2))) hnorm.symm

/-- The Frobenius matrix `P.frobenius` is invertible in `Matrix (Fin n) (Fin n) ℂ`. -/
theorem isUnit_frobenius {n : ℕ} {q w : ℝ} (P : PolarizedFrobeniusSpace n q w) :
    IsUnit P.frobenius :=
  (isUnit_iff_isUnit_det P.frobenius).mpr P.isUnit_det_frobenius

/-- Jordan-block vanishing (semisimplicity): if `(P.frobenius - μ • 1) *ᵥ u = v` and
`P.frobenius *ᵥ v = μ • v`, then `v = 0`. In particular, `P.frobenius` admits no nontrivial
Jordan blocks of size `≥ 2`. -/
theorem jordan_block_eq_zero {n : ℕ} {q w : ℝ} (P : PolarizedFrobeniusSpace n q w)
    {μ : ℂ} {u v : Fin n → ℂ}
    (hu : (P.frobenius - μ • 1) *ᵥ u = v) (hv : P.frobenius *ᵥ v = μ • v) :
    v = 0 := by
  by_contra hv_ne
  have hnorm_sq : star μ * μ = ((q ^ w : ℝ) : ℂ) := by
    rw [star_mul_self_eq_norm_sq, P.eigenvalue_norm_sq_eq hv_ne hv]
  have hμ_ne : star μ ≠ 0 := star_ne_zero.mpr (P.eigenvalue_ne_zero hv_ne hv)
  have hfu : P.frobenius *ᵥ u = μ • u + v := by
    have hsub : P.frobenius *ᵥ u - μ • u = v := by
      simpa [sub_mulVec, smul_mulVec, one_mulVec] using hu
    exact sub_eq_iff_eq_add'.mp hsub
  have hsim := P.hermPairing_frobenius v u
  simp only [hv, hfu, hermPairing_add_right, hermPairing_smul_left, hermPairing_smul_right,
    ← mul_assoc] at hsim
  rw [mul_comm μ (star μ), hnorm_sq] at hsim
  have hcancel : star μ * hermPairing P.polarization v v = 0 := by
    linear_combination hsim
  have hvv_zero : hermPairing P.polarization v v = 0 :=
    (mul_eq_zero.mp hcancel).resolve_left hμ_ne
  exact hermPairing_self_ne_zero P.posDef_polarization hv_ne hvv_zero

/-- Squared nilpotent kernel collapse on eigenspaces:
`((P.frobenius - μ • 1) ^ 2) *ᵥ u = 0` iff `(P.frobenius - μ • 1) *ᵥ u = 0`. -/
theorem sq_sub_smul_mulVec_eq_zero_iff {n : ℕ} {q w : ℝ} (P : PolarizedFrobeniusSpace n q w)
    (μ : ℂ) (u : Fin n → ℂ) :
    ((P.frobenius - μ • 1) ^ 2) *ᵥ u = 0 ↔ (P.frobenius - μ • 1) *ᵥ u = 0 := by
  constructor
  · intro hsq
    set v : Fin n → ℂ := (P.frobenius - μ • 1) *ᵥ u
    have hstep : (P.frobenius - μ • 1) *ᵥ v = 0 := by
      simpa [sq, mulVec_mulVec, v] using hsq
    have hv_eig : P.frobenius *ᵥ v = μ • v := by
      have hsub : P.frobenius *ᵥ v - μ • v = 0 := by
        simpa [sub_mulVec, smul_mulVec, one_mulVec] using hstep
      exact sub_eq_zero.mp hsub
    exact P.jordan_block_eq_zero rfl hv_eig
  · intro hu
    rw [sq, ← mulVec_mulVec, hu, mulVec_zero]

/-- Generalized eigenspace collapse (full Jordan semisimplicity): for every `m ≥ 1`,
`((P.frobenius - μ • 1) ^ m) *ᵥ u = 0` iff `(P.frobenius - μ • 1) *ᵥ u = 0`. -/
theorem pow_sub_smul_mulVec_eq_zero_iff {n : ℕ} {q w : ℝ} (P : PolarizedFrobeniusSpace n q w)
    (μ : ℂ) {m : ℕ} (hm : 1 ≤ m) (u : Fin n → ℂ) :
    ((P.frobenius - μ • 1) ^ m) *ᵥ u = 0 ↔ (P.frobenius - μ • 1) *ᵥ u = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction k generalizing u with
  | zero =>
    simp
  | succ k ih =>
    constructor
    · intro hpow
      have hstep : ((P.frobenius - μ • 1) ^ (k + 1)) *ᵥ ((P.frobenius - μ • 1) *ᵥ u) = 0 := by
        rw [mulVec_mulVec, ← pow_succ]
        exact hpow
      have hsq : ((P.frobenius - μ • 1) ^ 2) *ᵥ u = 0 := by
        rw [sq, ← mulVec_mulVec]
        exact (ih ((P.frobenius - μ • 1) *ᵥ u)).mp hstep
      exact (P.sq_sub_smul_mulVec_eq_zero_iff μ u).mp hsq
    · intro hu
      rw [pow_succ, ← mulVec_mulVec, hu, mulVec_zero]

end PolarizedFrobeniusSpace

/-- The weight-normalized Frobenius operator `q ^ (-w / 2) • P.frobenius`, rescaled to have
archimedean weight zero. -/
noncomputable def normalizedFrobenius {n : ℕ} {q w : ℝ}
    (P : PolarizedFrobeniusSpace n q w) : Matrix (Fin n) (Fin n) ℂ :=
  (q ^ (-w / 2) : ℝ) • P.frobenius

/-- Unfolding characterization of `normalizedFrobenius`. -/
theorem normalizedFrobenius_def {n : ℕ} {q w : ℝ} (P : PolarizedFrobeniusSpace n q w) :
    normalizedFrobenius P = (q ^ (-w / 2) : ℝ) • P.frobenius := rfl

theorem normalizedFrobenius_mulVec {n : ℕ} {q w : ℝ} (P : PolarizedFrobeniusSpace n q w)
    (v : Fin n → ℂ) :
    normalizedFrobenius P *ᵥ v = (q ^ (-w / 2) : ℝ) • (P.frobenius *ᵥ v) := by
  rw [normalizedFrobenius, ← Complex.coe_smul, smul_mulVec, Complex.coe_smul]

/-- The rescaled operator `normalizedFrobenius P = (q ^ (-w / 2)) • P.frobenius` is an exact
isometry of the polarization `P.polarization`. -/
theorem normalizedFrobenius_isometry {n : ℕ} {q w : ℝ}
    (P : PolarizedFrobeniusSpace n q w) :
    (normalizedFrobenius P)ᴴ * P.polarization * normalizedFrobenius P = P.polarization := by
  rw [normalizedFrobenius, ← Complex.coe_smul, conjTranspose_smul, RCLike.star_def,
    Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    ← Complex.ofReal_mul, Complex.coe_smul, P.frobenius_similitude, smul_smul]
  have hexp : q ^ (-w / 2) * q ^ (-w / 2) * q ^ w = 1 := by
    rw [← Real.rpow_add P.base_pos, ← Real.rpow_add P.base_pos]
    have hsum : -w / 2 + -w / 2 + w = 0 := by ring
    rw [hsum, Real.rpow_zero]
  rw [hexp, one_smul]

/-- Unfolded matrix form of the `H$-isometry equation for `(q ^ (-w / 2)) • P.frobenius`. -/
theorem rpow_neg_half_smul_frobenius_isometry {n : ℕ} {q w : ℝ}
    (P : PolarizedFrobeniusSpace n q w) :
    ((q ^ (-w / 2) : ℝ) • P.frobenius)ᴴ * P.polarization *
        ((q ^ (-w / 2) : ℝ) • P.frobenius) = P.polarization :=
  normalizedFrobenius_isometry P

/-- Weight-zero polarized Frobenius space induced by `normalizedFrobenius P`. -/
noncomputable def toWeightZeroSpace {n : ℕ} {q w : ℝ}
    (P : PolarizedFrobeniusSpace n q w) : PolarizedFrobeniusSpace n q 0 where
  polarization := P.polarization
  frobenius := normalizedFrobenius P
  one_lt_base := P.one_lt_base
  posDef_polarization := P.posDef_polarization
  frobenius_similitude := by
    rw [Real.rpow_zero, one_smul]
    exact normalizedFrobenius_isometry P

/-- Unfolding characterization of `toWeightZeroSpace`. -/
theorem toWeightZeroSpace_def {n : ℕ} {q w : ℝ} (P : PolarizedFrobeniusSpace n q w) :
    (toWeightZeroSpace P).polarization = P.polarization ∧
      (toWeightZeroSpace P).frobenius = normalizedFrobenius P := ⟨rfl, rfl⟩

/-- Base-change iteration: the `k`-th power `P.frobenius ^ k` defines a polarized Frobenius
similitude space of motivic weight `k * w` over base `q`. -/
noncomputable def iterateFrobeniusSpace {n : ℕ} {q w : ℝ}
    (P : PolarizedFrobeniusSpace n q w) (k : ℕ) :
    PolarizedFrobeniusSpace n q ((k : ℝ) * w) where
  polarization := P.polarization
  frobenius := P.frobenius ^ k
  one_lt_base := P.one_lt_base
  posDef_polarization := P.posDef_polarization
  frobenius_similitude := by
    induction k with
    | zero =>
      simp
    | succ k ih =>
      have hstep : (P.frobenius ^ (k + 1))ᴴ * P.polarization * (P.frobenius ^ (k + 1)) =
          P.frobeniusᴴ * ((P.frobenius ^ k)ᴴ * P.polarization * P.frobenius ^ k) *
            P.frobenius := by
        rw [pow_succ, conjTranspose_mul]
        simp only [mul_assoc]
      rw [hstep, ih, ← Complex.coe_smul, Matrix.mul_smul, Matrix.smul_mul, Complex.coe_smul,
        P.frobenius_similitude, smul_smul, ← Real.rpow_add P.base_pos]
      congr 2
      push_cast
      ring

/-- Unfolding characterization of `iterateFrobeniusSpace`. -/
theorem iterateFrobeniusSpace_def {n : ℕ} {q w : ℝ}
    (P : PolarizedFrobeniusSpace n q w) (k : ℕ) :
    (iterateFrobeniusSpace P k).polarization = P.polarization ∧
      (iterateFrobeniusSpace P k).frobenius = P.frobenius ^ k := ⟨rfl, rfl⟩

/-!
## 4. Mazur's Inequality, Polarized Slope Polygons, and Basic Polygon Maximality
-/

/-- Cumulative sum of the first `k` slopes of a rational slope tuple `ν : Fin n → ℚ`. -/
def prefixSlope {n : ℕ} (k : ℕ) (ν : Fin n → ℚ) : ℚ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), ν i

/-- Unfolding characterization of `prefixSlope`. -/
theorem prefixSlope_def {n : ℕ} (k : ℕ) (ν : Fin n → ℚ) :
    prefixSlope k ν = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), ν i := rfl

@[simp]
theorem prefixSlope_zero {n : ℕ} (ν : Fin n → ℚ) : prefixSlope 0 ν = 0 := by simp [prefixSlope]

/-- When `n ≤ k`, `prefixSlope k ν` sums over all `n` coordinates. -/
theorem prefixSlope_of_ge {n k : ℕ} (hk : n ≤ k) (ν : Fin n → ℚ) :
    prefixSlope k ν = ∑ i : Fin n, ν i := by
  rw [prefixSlope]
  congr 1
  ext i
  simp [lt_of_lt_of_le i.isLt hk]

@[simp]
theorem prefixSlope_self {n : ℕ} (ν : Fin n → ℚ) :
    prefixSlope n ν = ∑ i : Fin n, ν i := prefixSlope_of_ge le_rfl ν

private lemma filter_lt_succ_eq_insert {n k : ℕ} (hk : k < n) :
    Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

/-- Single-step recurrence for `prefixSlope` at `k + 1` when `k < n`. -/
theorem prefixSlope_succ {n k : ℕ} (hk : k < n) (ν : Fin n → ℚ) :
    prefixSlope (k + 1) ν = prefixSlope k ν + ν ⟨k, hk⟩ := by
  rw [prefixSlope, filter_lt_succ_eq_insert hk, Finset.sum_insert, add_comm, ← prefixSlope]
  simp

private lemma card_filter_lt_eq {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k)).card = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < n := Nat.lt_of_succ_le hk
    rw [filter_lt_succ_eq_insert hlt, Finset.card_insert_of_notMem, ih (le_of_lt hlt)]
    simp

@[simp]
theorem prefixSlope_add {n : ℕ} (k : ℕ) (ν₁ ν₂ : Fin n → ℚ) :
    prefixSlope k (ν₁ + ν₂) = prefixSlope k ν₁ + prefixSlope k ν₂ := by
  simp [prefixSlope, Finset.sum_add_distrib]

@[simp]
theorem prefixSlope_smul {n : ℕ} (k : ℕ) (c : ℚ) (ν : Fin n → ℚ) :
    prefixSlope k (c • ν) = c * prefixSlope k ν := by simp [prefixSlope, Finset.mul_sum]

/-- Prefix slope sum of a constant tuple on `Fin n` for `k ≤ n`. -/
theorem prefixSlope_const {n k : ℕ} (hk : k ≤ n) (c : ℚ) :
    prefixSlope k (fun _ : Fin n ↦ c) = (k : ℚ) * c := by
  rw [prefixSlope, Finset.sum_const, card_filter_lt_eq hk, nsmul_eq_mul]

/-- Mazur's Newton-above-Hodge admissibility relation between a Hodge slope tuple `μ` and a
Newton slope tuple `ν`: `ν` is monotone nondecreasing, satisfies `prefixSlope k μ ≤ prefixSlope k ν`
for every `k ≤ n`, and shares the total endpoint `prefixSlope n μ = prefixSlope n ν`. -/
def MazurAdmissible {n : ℕ} (μ ν : Fin n → ℚ) : Prop :=
  Monotone ν ∧ (∀ k ≤ n, prefixSlope k μ ≤ prefixSlope k ν) ∧ prefixSlope n μ = prefixSlope n ν

/-- Unfolding characterization of `MazurAdmissible`. -/
theorem mazurAdmissible_def {n : ℕ} (μ ν : Fin n → ℚ) :
    MazurAdmissible μ ν ↔
      Monotone ν ∧ (∀ k ≤ n, prefixSlope k μ ≤ prefixSlope k ν) ∧
        prefixSlope n μ = prefixSlope n ν :=
  Iff.rfl

/-- Reflexivity of `MazurAdmissible`: every monotone Hodge polygon `μ` is Mazur-admissible as its
own ordinary Newton polygon. -/
theorem mazurAdmissible_refl {n : ℕ} {μ : Fin n → ℚ} (hμ : Monotone μ) : MazurAdmissible μ μ :=
  ⟨hμ, fun _ _ ↦ le_rfl, rfl⟩

/-- Transitivity of `MazurAdmissible` along chains of slope polygons. -/
theorem mazurAdmissible_trans {n : ℕ} {μ ν ρ : Fin n → ℚ}
    (h₁ : MazurAdmissible μ ν) (h₂ : MazurAdmissible ν ρ) : MazurAdmissible μ ρ :=
  ⟨h₂.1, fun k hk ↦ le_trans (h₁.2.1 k hk) (h₂.2.1 k hk), h₁.2.2.trans h₂.2.2⟩

/-- Antisymmetry of `MazurAdmissible`: mutual Newton-above-Hodge dominance forces equality of
slope tuples, making `MazurAdmissible` a partial order on monotone slope tuples. -/
theorem mazurAdmissible_antisymm {n : ℕ} {μ ν : Fin n → ℚ}
    (h₁ : MazurAdmissible μ ν) (h₂ : MazurAdmissible ν μ) :
    μ = ν := by
  funext i
  have hk_le : (i : ℕ) ≤ n := le_of_lt i.isLt
  have hk_succ_le : (i : ℕ) + 1 ≤ n := i.isLt
  have heq_k : prefixSlope (i : ℕ) μ = prefixSlope (i : ℕ) ν :=
    le_antisymm (h₁.2.1 (i : ℕ) hk_le) (h₂.2.1 (i : ℕ) hk_le)
  have heq_succ : prefixSlope ((i : ℕ) + 1) μ = prefixSlope ((i : ℕ) + 1) ν :=
    le_antisymm (h₁.2.1 ((i : ℕ) + 1) hk_succ_le) (h₂.2.1 ((i : ℕ) + 1) hk_succ_le)
  rw [prefixSlope_succ i.isLt μ, prefixSlope_succ i.isLt ν, heq_k] at heq_succ
  exact add_left_cancel heq_succ

/-- Rational convexity of the set of Mazur-admissible Newton polygons above a fixed Hodge polygon
`μ`: for `0 ≤ t ≤ 1`, `t • ν₁ + (1 - t) • ν₂` remains Mazur-admissible. -/
theorem mazurAdmissible_convex_combo {n : ℕ} {μ ν₁ ν₂ : Fin n → ℚ} {t : ℚ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (h₁ : MazurAdmissible μ ν₁) (h₂ : MazurAdmissible μ ν₂) :
    MazurAdmissible μ (t • ν₁ + (1 - t) • ν₂) := by
  have ht₁' : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h₁.1 hij) ht₀)
      (mul_le_mul_of_nonneg_left (h₂.1 hij) ht₁')
  · intro k hk
    rw [prefixSlope_add, prefixSlope_smul, prefixSlope_smul]
    calc prefixSlope k μ
        = t * prefixSlope k μ + (1 - t) * prefixSlope k μ := by ring
      _ ≤ t * prefixSlope k ν₁ + (1 - t) * prefixSlope k ν₂ :=
          add_le_add (mul_le_mul_of_nonneg_left (h₁.2.1 k hk) ht₀)
            (mul_le_mul_of_nonneg_left (h₂.2.1 k hk) ht₁')
  · rw [prefixSlope_add, prefixSlope_smul, prefixSlope_smul, ← h₁.2.2, ← h₂.2.2]
    ring

/-- Poincaré / PEL polarization duality of a rational slope tuple `ν : Fin n → ℚ` of weight `w`:
opposite coordinates sum to `w`, i.e., `ν i + ν (Fin.rev i) = w`. -/
def PolarizedSlope {n : ℕ} (w : ℚ) (ν : Fin n → ℚ) : Prop := ∀ i : Fin n, ν i + ν (Fin.rev i) = w

/-- Unfolding characterization of `PolarizedSlope`. -/
theorem polarizedSlope_def {n : ℕ} (w : ℚ) (ν : Fin n → ℚ) :
    PolarizedSlope w ν ↔ ∀ i : Fin n, ν i + ν (Fin.rev i) = w := Iff.rfl

/-- Every weight-`w` polarized slope tuple `ν : Fin n → ℚ` has total slope sum
`prefixSlope n ν = n * (w / 2)`. -/
theorem polarizedSlope_prefixSlope_self {n : ℕ} {w : ℚ} {ν : Fin n → ℚ}
    (hPol : PolarizedSlope w ν) :
    prefixSlope n ν = (n : ℚ) * (w / 2) := by
  rw [prefixSlope_self]
  have hrev : (∑ i : Fin n, ν (Fin.rev i)) = ∑ i : Fin n, ν i :=
    Equiv.sum_comp Fin.revPerm ν
  have hsum2 : (∑ i : Fin n, ν i) + (∑ i : Fin n, ν (Fin.rev i)) = (n : ℚ) * w := by
    rw [← Finset.sum_add_distrib]
    have hconst : (∑ i : Fin n, (ν i + ν (Fin.rev i))) = ∑ _i : Fin n, w :=
      Finset.sum_congr rfl (fun i _ ↦ hPol i)
    rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hrev] at hsum2
  linarith

/-- Rational convex combinations preserve `PolarizedSlope w`. -/
theorem polarizedSlope_convex_combo {n : ℕ} {w t : ℚ} {ν₁ ν₂ : Fin n → ℚ}
    (h₁ : PolarizedSlope w ν₁) (h₂ : PolarizedSlope w ν₂) :
    PolarizedSlope w (t • ν₁ + (1 - t) • ν₂) := by
  intro i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc t * ν₁ i + (1 - t) * ν₂ i + (t * ν₁ (Fin.rev i) + (1 - t) * ν₂ (Fin.rev i))
      = t * (ν₁ i + ν₁ (Fin.rev i)) + (1 - t) * (ν₂ i + ν₂ (Fin.rev i)) := by ring
    _ = t * w + (1 - t) * w := by rw [h₁ i, h₂ i]
    _ = w := by ring

/-- The constant basic (supersingular / isoclinic) slope tuple of dimension `n` and weight `w`,
equal to `w / 2` in every coordinate. -/
def basicSlope (n : ℕ) (w : ℚ) : Fin n → ℚ := fun _ ↦ w / 2

/-- Unfolding characterization of `basicSlope`. -/
theorem basicSlope_def (n : ℕ) (w : ℚ) : basicSlope n w = fun _ ↦ w / 2 := rfl

@[simp]
theorem basicSlope_apply (n : ℕ) (w : ℚ) (i : Fin n) : basicSlope n w i = w / 2 := rfl

/-- `basicSlope n w` is monotone nondecreasing. -/
theorem monotone_basicSlope (n : ℕ) (w : ℚ) : Monotone (basicSlope n w) := monotone_const

/-- `basicSlope n w` satisfies weight-`w` polarization symmetry. -/
theorem polarizedSlope_basicSlope (n : ℕ) (w : ℚ) : PolarizedSlope w (basicSlope n w) := by
  intro _
  simp only [basicSlope_apply]
  ring

@[simp]
theorem prefixSlope_basicSlope {n k : ℕ} (hk : k ≤ n) (w : ℚ) :
    prefixSlope k (basicSlope n w) = (k : ℚ) * (w / 2) := prefixSlope_const hk (w / 2)

/-- Cross-multiplied prefix-average inequality for any monotone tuple `μ : Fin n → ℚ`: for `k ≤ n`,
`n * prefixSlope k μ ≤ k * prefixSlope n μ`. -/
theorem prefix_average_le_of_monotone {n k : ℕ} {μ : Fin n → ℚ}
    (hμ : Monotone μ) (hk : k ≤ n) :
    (n : ℚ) * prefixSlope k μ ≤ (k : ℚ) * prefixSlope n μ := by
  set S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k)
  set T : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ ¬ (j : ℕ) < k)
  have hcard_S : S.card = k := card_filter_lt_eq hk
  have hcard_ST : S.card + T.card = n := by
    have hones :=
      Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i : Fin n ↦ (i : ℕ) < k) (f := fun _ ↦ (1 : ℕ))
    simpa [S, T, Fintype.card_fin] using hones
  have hsum_ST : (∑ i ∈ S, μ i) + (∑ j ∈ T, μ j) = ∑ j : Fin n, μ j := by
    simpa [S, T] using
      (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i : Fin n ↦ (i : ℕ) < k) (f := μ))
  have hcross : (T.card : ℚ) * (∑ i ∈ S, μ i) ≤ (S.card : ℚ) * (∑ j ∈ T, μ j) := by
    have hpair : ∑ i ∈ S, ∑ j ∈ T, μ i ≤ ∑ i ∈ S, ∑ j ∈ T, μ j := by
      refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
      have hi_lt : (i : ℕ) < k := (Finset.mem_filter.mp hi).2
      have hj_ge : k ≤ (j : ℕ) := le_of_not_gt (Finset.mem_filter.mp hj).2
      exact hμ (Fin.mk_le_mk.mpr (le_of_lt (lt_of_lt_of_le hi_lt hj_ge)))
    have hlhs : (∑ i ∈ S, ∑ _j ∈ T, μ i) = (T.card : ℚ) * (∑ i ∈ S, μ i) := by
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have hrhs : (∑ _i ∈ S, ∑ j ∈ T, μ j) = (S.card : ℚ) * (∑ j ∈ T, μ j) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hcast_n : (n : ℚ) = (k : ℚ) + (T.card : ℚ) := by
    have hnat : k + T.card = n := by omega
    exact_mod_cast hnat.symm
  rw [hcard_S] at hcross
  rw [prefixSlope_def, prefixSlope_self]
  change (n : ℚ) * (∑ i ∈ S, μ i) ≤ (k : ℚ) * (∑ j : Fin n, μ j)
  rw [hcast_n, ← hsum_ST]
  linarith

/-- Every monotone weight-`w` polarized Hodge polygon `μ` admits the constant basic slope tuple
`basicSlope n w` as a Mazur-admissible Newton polygon. -/
theorem mazurAdmissible_basicSlope {n : ℕ} {w : ℚ} {μ : Fin n → ℚ}
    (hμ : Monotone μ) (hPol : PolarizedSlope w μ) :
    MazurAdmissible μ (basicSlope n w) := by
  have hend : prefixSlope n μ = (n : ℚ) * (w / 2) := polarizedSlope_prefixSlope_self hPol
  refine ⟨monotone_basicSlope n w, ?_, ?_⟩
  · intro k hk
    rw [prefixSlope_basicSlope hk]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0
      simp
    · have havg := prefix_average_le_of_monotone hμ hk
      rw [hend] at havg
      have hn_q : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn_pos
      have hmul : (n : ℚ) * prefixSlope k μ ≤ (n : ℚ) * ((k : ℚ) * (w / 2)) := by
        linarith
      exact le_of_mul_le_mul_left hmul hn_q
  · rw [prefixSlope_basicSlope le_rfl, hend]

/-- Maximality of `basicSlope n w`: if `μ` is weight-`w` polarized and `MazurAdmissible μ ν`, then
`ν` itself lies below `basicSlope n w` (`MazurAdmissible ν (basicSlope n w)`). -/
theorem mazurAdmissible_to_basicSlope {n : ℕ} {w : ℚ} {μ ν : Fin n → ℚ}
    (hPol : PolarizedSlope w μ) (hAdm : MazurAdmissible μ ν) :
    MazurAdmissible ν (basicSlope n w) := by
  have hend_ν : prefixSlope n ν = (n : ℚ) * (w / 2) :=
    hAdm.2.2.symm.trans (polarizedSlope_prefixSlope_self hPol)
  refine ⟨monotone_basicSlope n w, ?_, ?_⟩
  · intro k hk
    rw [prefixSlope_basicSlope hk]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0
      simp
    · have havg := prefix_average_le_of_monotone hAdm.1 hk
      rw [hend_ν] at havg
      have hn_q : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn_pos
      have hmul : (n : ℚ) * prefixSlope k ν ≤ (n : ℚ) * ((k : ℚ) * (w / 2)) := by
        linarith
      exact le_of_mul_le_mul_left hmul hn_q
  · rw [prefixSlope_basicSlope le_rfl, hend_ν]

/-- Uniqueness of the maximal basic stratum: `basicSlope n w` is the unique Newton polygon
Mazur-admissible above `basicSlope n w`. -/
theorem eq_basicSlope_of_mazurAdmissible_basicSlope {n : ℕ} {w : ℚ} {ν : Fin n → ℚ}
    (hAdm : MazurAdmissible (basicSlope n w) ν) :
    ν = basicSlope n w := by
  have htop : MazurAdmissible ν (basicSlope n w) :=
    mazurAdmissible_to_basicSlope (polarizedSlope_basicSlope n w) hAdm
  exact mazurAdmissible_antisymm htop hAdm

/-- Any constant Mazur-admissible Newton polygon above a weight-`w` polarized Hodge polygon in
dimension `n ≥ 1` must equal `basicSlope n w`. -/
theorem eq_basicSlope_of_const_admissible {n : ℕ} (hn : 0 < n) {w : ℚ} {μ ν : Fin n → ℚ}
    (hPol : PolarizedSlope w μ) (hAdm : MazurAdmissible μ ν)
    (hConst : ∀ i j : Fin n, ν i = ν j) :
    ν = basicSlope n w := by
  set c : ℚ := ν ⟨0, hn⟩
  have hν_eq : ν = fun _ ↦ c := funext fun i ↦ hConst i ⟨0, hn⟩
  have hend : prefixSlope n ν = (n : ℚ) * (w / 2) :=
    hAdm.2.2.symm.trans (polarizedSlope_prefixSlope_self hPol)
  rw [hν_eq, prefixSlope_const le_rfl] at hend
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  have hc : c = w / 2 := mul_left_cancel₀ hn_ne hend
  rw [hν_eq, hc]
  rfl

/-!
## 5. Extreme-Slope Squeeze and Hodge-Range Confinement
-/

/-- Lower extreme-slope bound: `MazurAdmissible μ ν` forces `μ 0 ≤ ν 0` when `0 < n`. -/
theorem mazurAdmissible_first_le {n : ℕ} (hn : 0 < n) {μ ν : Fin n → ℚ}
    (hAdm : MazurAdmissible μ ν) :
    μ ⟨0, hn⟩ ≤ ν ⟨0, hn⟩ := by
  have h1 := hAdm.2.1 1 hn
  rw [prefixSlope_succ hn μ, prefixSlope_succ hn ν, prefixSlope_zero, prefixSlope_zero,
    zero_add, zero_add] at h1
  exact h1

/-- Upper extreme-slope bound: `MazurAdmissible μ ν` forces `ν (n - 1) ≤ μ (n - 1)` when `0 < n`. -/
theorem mazurAdmissible_last_le {n : ℕ} (hn : 0 < n) {μ ν : Fin n → ℚ}
    (hAdm : MazurAdmissible μ ν) :
    ν ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ μ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  have hlt : n - 1 < n := Nat.sub_lt hn Nat.one_pos
  have hsub_le : prefixSlope (n - 1) μ ≤ prefixSlope (n - 1) ν :=
    hAdm.2.1 (n - 1) (Nat.sub_le n 1)
  have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  have htot_μ : prefixSlope n μ = prefixSlope (n - 1) μ + μ ⟨n - 1, hlt⟩ := by
    simpa [hn_eq] using prefixSlope_succ hlt μ
  have htot_ν : prefixSlope n ν = prefixSlope (n - 1) ν + ν ⟨n - 1, hlt⟩ := by
    simpa [hn_eq] using prefixSlope_succ hlt ν
  have hend := hAdm.2.2
  linarith

/-- Hodge-range confinement: for `0 < n` and `MazurAdmissible μ ν`, every $p$-adic Newton slope
`ν i` lies in the closed Hodge interval `[μ 0, μ (n - 1)]`. -/
theorem mazurAdmissible_slope_bounds {n : ℕ} (hn : 0 < n) {μ ν : Fin n → ℚ}
    (hAdm : MazurAdmissible μ ν) (i : Fin n) :
    μ ⟨0, hn⟩ ≤ ν i ∧ ν i ≤ μ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  have h0_le : (⟨0, hn⟩ : Fin n) ≤ i := Fin.mk_le_mk.mpr (Nat.zero_le (i : ℕ))
  have hi_le : i ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
    Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt)
  exact ⟨le_trans (mazurAdmissible_first_le hn hAdm) (hAdm.1 h0_le),
    le_trans (hAdm.1 hi_le) (mazurAdmissible_last_le hn hAdm)⟩

/-- Regular trivial-weight Hodge slope tuple `(0, 1, ..., n - 1) : Fin n → ℚ` of middle-degree
cohomology of dimension `n` and motivic weight `n - 1`. -/
def trivialHodgeSlope (n : ℕ) : Fin n → ℚ := fun i ↦ ((i : ℕ) : ℚ)

/-- Unfolding characterization of `trivialHodgeSlope`. -/
theorem trivialHodgeSlope_def (n : ℕ) :
    trivialHodgeSlope n = fun (i : Fin n) ↦ ((i : ℕ) : ℚ) := rfl

@[simp]
theorem trivialHodgeSlope_apply (n : ℕ) (i : Fin n) :
    trivialHodgeSlope n i = ((i : ℕ) : ℚ) := rfl

/-- `trivialHodgeSlope n` is monotone nondecreasing. -/
theorem monotone_trivialHodgeSlope (n : ℕ) : Monotone (trivialHodgeSlope n) :=
  fun _ _ hij ↦ Nat.cast_le.mpr hij

/-- For `0 < n`, `trivialHodgeSlope n` is polarized of motivic weight `(n : ℚ) - 1`. -/
theorem polarizedSlope_trivialHodgeSlope {n : ℕ} (hn : 0 < n) :
    PolarizedSlope ((n : ℚ) - 1) (trivialHodgeSlope n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  intro i
  simp only [trivialHodgeSlope_apply]
  have hadd : (i : ℕ) + (Fin.rev i : ℕ) = m := Fin.add_rev_cast i
  have hcast : ((i : ℕ) : ℚ) + ((Fin.rev i : ℕ) : ℚ) = (m : ℚ) := by
    exact_mod_cast hadd
  push_cast
  linarith

/-- Every Mazur-admissible Newton slope `ν i` above `trivialHodgeSlope n` satisfies
`0 ≤ ν i ≤ n - 1`. -/
theorem mazurAdmissible_trivialHodgeSlope_bounds {n : ℕ} {ν : Fin n → ℚ}
    (hAdm : MazurAdmissible (trivialHodgeSlope n) ν) (i : Fin n) :
    0 ≤ ν i ∧ ν i ≤ (n : ℚ) - 1 := by
  have hn : 0 < n := i.pos
  have hbounds := mazurAdmissible_slope_bounds hn hAdm i
  simp only [trivialHodgeSlope_apply] at hbounds
  have htop : (((n - 1 : ℕ) : ℚ)) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rw [Nat.cast_zero] at hbounds
  rw [htop] at hbounds
  exact hbounds

/-!
## 6. Concrete Producers and Indefinite-Polarization Sharpness Counterexamples
-/

private lemma matrix_fin2_ext {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

private lemma vec_fin2_ext {u v : Fin 2 → ℂ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Concrete Producer 1: $2 \times 2$ Gaussian Frobenius similitude at `q = 2, w = 1` on
`H = diag(2, 5)` with Frobenius `diag(1 + I, 1 - I)`. -/
noncomputable def gaussianFrobeniusSpace : PolarizedFrobeniusSpace 2 2 1 where
  polarization := Matrix.diagonal ![(2 : ℂ), 5]
  frobenius := Matrix.diagonal ![(1 : ℂ) + Complex.I, (1 : ℂ) - Complex.I]
  one_lt_base := by norm_num
  posDef_polarization := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i
    · norm_num
    · norm_num
  frobenius_similitude := by
    refine matrix_fin2_ext ?_ ?_ ?_ ?_
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]
      norm_num
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]
      norm_num

/-- Unfolding characterization of `gaussianFrobeniusSpace`. -/
theorem gaussianFrobeniusSpace_def :
    gaussianFrobeniusSpace.polarization = Matrix.diagonal ![(2 : ℂ), 5] ∧
      gaussianFrobeniusSpace.frobenius =
        Matrix.diagonal ![(1 : ℂ) + Complex.I, (1 : ℂ) - Complex.I] := ⟨rfl, rfl⟩

/-- Concrete Producer 2: non-diagonal $2 \times 2$ elliptic Frobenius similitude at `q = 11, w = 1`
on `H = diag(2, 5)` with off-diagonal Frobenius `[[1, -5], [2, 1]]` of characteristic polynomial
`X^2 - 2X + 11`. -/
noncomputable def ellipticRotationFrobeniusSpace : PolarizedFrobeniusSpace 2 11 1 where
  polarization := gaussianFrobeniusSpace.polarization
  frobenius := Matrix.of ![![(1 : ℂ), -5], ![2, 1]]
  one_lt_base := by norm_num
  posDef_polarization := gaussianFrobeniusSpace.posDef_polarization
  frobenius_similitude := by
    refine matrix_fin2_ext ?_ ?_ ?_ ?_
    · simp [gaussianFrobeniusSpace, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]
      norm_num
    · simp [gaussianFrobeniusSpace, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]
    · simp [gaussianFrobeniusSpace, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]
    · simp [gaussianFrobeniusSpace, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]
      norm_num

/-- Unfolding characterization of `ellipticRotationFrobeniusSpace`. -/
theorem ellipticRotationFrobeniusSpace_def :
    ellipticRotationFrobeniusSpace.polarization = Matrix.diagonal ![(2 : ℂ), 5] ∧
      ellipticRotationFrobeniusSpace.frobenius = Matrix.of ![![(1 : ℂ), -5], ![2, 1]] := ⟨rfl, rfl⟩

/-- Concrete Producer 3: $3 \times 3$ non-diagonal Pythagorean-unitary Frobenius similitude at
`q = 3, w = 2` on `H = diag(1, 1, 7)` with Frobenius
`[[9/5, -12/5, 0], [12/5, 9/5, 0], [0, 0, 3 * I]]`. -/
noncomputable def unitaryThreeFrobeniusSpace : PolarizedFrobeniusSpace 3 3 2 where
  polarization := Matrix.diagonal ![(1 : ℂ), 1, 7]
  frobenius := Matrix.of
    ![![(9 / 5 : ℂ), -(12 / 5 : ℂ), 0],
      ![(12 / 5 : ℂ), (9 / 5 : ℂ), 0],
      ![0, 0, 3 * Complex.I]]
  one_lt_base := by norm_num
  posDef_polarization := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i
    · norm_num
    · norm_num
    · norm_num
  frobenius_similitude := by
    have hrpow : ((3 : ℝ) ^ (2 : ℝ)) = 9 := by norm_num
    rw [hrpow]
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_three, map_ofNat, Complex.ext_iff]
        norm_num
      · simp [Matrix.mul_apply, Fin.sum_univ_three, map_ofNat, Complex.ext_iff]
        norm_num
      · simp [Matrix.mul_apply, Fin.sum_univ_three]
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_three, map_ofNat, Complex.ext_iff]
        norm_num
      · simp [Matrix.mul_apply, Fin.sum_univ_three, map_ofNat, Complex.ext_iff]
        norm_num
      · simp [Matrix.mul_apply, Fin.sum_univ_three]
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_three]
      · simp [Matrix.mul_apply, Fin.sum_univ_three]
      · simp [Matrix.mul_apply, Fin.sum_univ_three, Complex.ext_iff]
        norm_num

/-- Unfolding characterization of `unitaryThreeFrobeniusSpace`. -/
theorem unitaryThreeFrobeniusSpace_def :
    unitaryThreeFrobeniusSpace.polarization = Matrix.diagonal ![(1 : ℂ), 1, 7] ∧
      unitaryThreeFrobeniusSpace.frobenius = Matrix.of
        ![![(9 / 5 : ℂ), -(12 / 5 : ℂ), 0],
          ![(12 / 5 : ℂ), (9 / 5 : ℂ), 0],
          ![0, 0, 3 * Complex.I]] :=
  ⟨rfl, rfl⟩

/-- Concrete Slope Producer 1: signature `(1, m + 1)` unitary Shimura fundamental cocharacter
Hodge slope tuple `(0, ..., 0, 1) : Fin (m + 2) → ℚ`. -/
def sigOneHodgeSlope (m : ℕ) : Fin (m + 2) → ℚ := fun i ↦ if (i : ℕ) = m + 1 then 1 else 0

/-- Unfolding characterization of `sigOneHodgeSlope`. -/
theorem sigOneHodgeSlope_def (m : ℕ) :
    sigOneHodgeSlope m = fun (i : Fin (m + 2)) ↦ if (i : ℕ) = m + 1 then 1 else 0 := rfl

/-- Constant isoclinic Lubin--Tate Newton slope `1 / (m + 2)` in signature `(1, m + 1)`. -/
def sigOneBasicSlope (m : ℕ) : Fin (m + 2) → ℚ := fun _ ↦ 1 / ((m : ℚ) + 2)

/-- Unfolding characterization of `sigOneBasicSlope`. -/
theorem sigOneBasicSlope_def (m : ℕ) : sigOneBasicSlope m = fun _ ↦ 1 / ((m : ℚ) + 2) := rfl

/-- `sigOneHodgeSlope m` is monotone nondecreasing. -/
theorem monotone_sigOneHodgeSlope (m : ℕ) :
    Monotone (sigOneHodgeSlope m) := by
  intro i j hij
  simp only [sigOneHodgeSlope]
  split_ifs with hi hj
  · exact le_rfl
  · exfalso
    have hj_lt : (j : ℕ) < m + 2 := j.isLt
    have hij_nat : (i : ℕ) ≤ (j : ℕ) := hij
    omega
  · norm_num
  · exact le_rfl

/-- For `k ≤ m + 1`, the first `k` coordinates of `sigOneHodgeSlope m` vanish, while the full
sum at `m + 2` equals `1`. -/
theorem prefixSlope_sigOneHodgeSlope_of_le {m k : ℕ} (hk : k ≤ m + 1) :
    prefixSlope k (sigOneHodgeSlope m) = 0 := by
  rw [prefixSlope]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hlt : (i : ℕ) < k := (Finset.mem_filter.mp hi).2
  simp only [sigOneHodgeSlope, ite_eq_right_iff]
  omega

/-- Total slope sum of `sigOneHodgeSlope m` equals `1`. -/
theorem prefixSlope_self_sigOneHodgeSlope (m : ℕ) :
    prefixSlope (m + 2) (sigOneHodgeSlope m) = 1 := by
  have hlt : m + 1 < m + 2 := Nat.lt_succ_self (m + 1)
  rw [prefixSlope_succ hlt, prefixSlope_sigOneHodgeSlope_of_le le_rfl]
  simp [sigOneHodgeSlope]

/-- Both the ordinary polygon `sigOneHodgeSlope m` and the Lubin--Tate basic polygon
`sigOneBasicSlope m` are Mazur-admissible above `sigOneHodgeSlope m`. -/
theorem mazurAdmissible_sigOne_ordinary_and_basic (m : ℕ) :
    MazurAdmissible (sigOneHodgeSlope m) (sigOneHodgeSlope m) ∧
      MazurAdmissible (sigOneHodgeSlope m) (sigOneBasicSlope m) := by
  refine ⟨mazurAdmissible_refl (monotone_sigOneHodgeSlope m), ?_⟩
  refine ⟨monotone_const, ?_, ?_⟩
  · intro k hk
    rw [sigOneBasicSlope_def, prefixSlope_const hk]
    rcases eq_or_lt_of_le hk with rfl | hk_lt
    · rw [prefixSlope_self_sigOneHodgeSlope]
      have hpos : ((m : ℚ) + 2) ≠ 0 := by positivity
      push_cast
      rw [mul_one_div_cancel hpos]
    · rw [prefixSlope_sigOneHodgeSlope_of_le (Nat.le_of_lt_succ hk_lt)]
      positivity
  · rw [prefixSlope_self_sigOneHodgeSlope, sigOneBasicSlope_def, prefixSlope_const le_rfl]
    have hpos : ((m : ℚ) + 2) ≠ 0 := by positivity
    push_cast
    rw [mul_one_div_cancel hpos]

/-- Concrete Slope Producer 2: fourfold semi-ordinary weight-`3` polarized Newton slope tuple
`![0, 3 / 2, 3 / 2, 3]`, strictly intermediate between the ordinary Hodge polygon `![0, 1, 2, 3]`
and the basic supersingular polygon `![3 / 2, 3 / 2, 3 / 2, 3 / 2]`. -/
def fourfoldSemiOrdinarySlope : Fin 4 → ℚ := ![0, 3 / 2, 3 / 2, 3]

/-- Unfolding characterization of `fourfoldSemiOrdinarySlope`. -/
theorem fourfoldSemiOrdinarySlope_def :
    fourfoldSemiOrdinarySlope = ![0, 3 / 2, 3 / 2, 3] := rfl

/-- `fourfoldSemiOrdinarySlope` is weight-`3` polarized, Mazur-admissible above
`trivialHodgeSlope 4`, and strictly distinct from both the ordinary and basic strata. -/
theorem mazurAdmissible_fourfoldSemiOrdinarySlope :
    PolarizedSlope 3 fourfoldSemiOrdinarySlope ∧
      MazurAdmissible (trivialHodgeSlope 4) fourfoldSemiOrdinarySlope ∧
      fourfoldSemiOrdinarySlope ≠ trivialHodgeSlope 4 ∧
      fourfoldSemiOrdinarySlope ≠ basicSlope 4 3 := by
  have hpol : PolarizedSlope 3 fourfoldSemiOrdinarySlope := by
    intro i
    fin_cases i
    · norm_num [fourfoldSemiOrdinarySlope, Fin.rev]
    · norm_num [fourfoldSemiOrdinarySlope, Fin.rev]
    · norm_num [fourfoldSemiOrdinarySlope, Fin.rev]
    · norm_num [fourfoldSemiOrdinarySlope, Fin.rev]
  have hend : prefixSlope 4 (trivialHodgeSlope 4) = prefixSlope 4 fourfoldSemiOrdinarySlope := by
    rw [prefixSlope_self, prefixSlope_self, Fin.sum_univ_four, Fin.sum_univ_four]
    norm_num [fourfoldSemiOrdinarySlope, trivialHodgeSlope]
  have h0 : (0 : ℕ) < 4 := by decide
  have h1 : (1 : ℕ) < 4 := by decide
  have h2 : (2 : ℕ) < 4 := by decide
  refine ⟨hpol, ⟨Fin.monotone_iff_le_succ.mpr fun i ↦ ?_, ?_, hend⟩, ?_, ?_⟩
  · fin_cases i
    · norm_num [fourfoldSemiOrdinarySlope]
    · norm_num [fourfoldSemiOrdinarySlope]
    · norm_num [fourfoldSemiOrdinarySlope]
  · intro k hk
    interval_cases k
    · simp
    · rw [prefixSlope_succ h0, prefixSlope_succ h0]
      norm_num [fourfoldSemiOrdinarySlope, trivialHodgeSlope]
    · rw [prefixSlope_succ h1, prefixSlope_succ h0, prefixSlope_succ h1, prefixSlope_succ h0]
      norm_num [fourfoldSemiOrdinarySlope, trivialHodgeSlope]
    · rw [prefixSlope_succ h2, prefixSlope_succ h1, prefixSlope_succ h0,
        prefixSlope_succ h2, prefixSlope_succ h1, prefixSlope_succ h0]
      norm_num [fourfoldSemiOrdinarySlope, trivialHodgeSlope]
    · exact le_of_eq hend
  · intro heq
    have h := congrFun heq 1
    norm_num [fourfoldSemiOrdinarySlope, trivialHodgeSlope] at h
  · intro heq
    have h := congrFun heq 0
    norm_num [fourfoldSemiOrdinarySlope, basicSlope] at h

/-- Indefinite swap Hermitian form `J = [[0, 1], [1, 0]]` with eigenvalues `+1` and `-1`. -/
def indefSwapForm : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]

/-- Unfolding characterization of `indefSwapForm`. -/
theorem indefSwapForm_def : indefSwapForm = Matrix.of ![![0, 1], ![1, 0]] := rfl

/-- Diagonal hyperbolic similitude `Φ_q = [[q, 0], [0, 1]]` preserving `indefSwapForm` up to
factor `q`. -/
def indefBoostFrob (q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(q : ℂ), 0], ![0, 1]]

/-- Unfolding characterization of `indefBoostFrob`. -/
theorem indefBoostFrob_def (q : ℝ) :
    indefBoostFrob q = Matrix.of ![![(q : ℂ), 0], ![0, 1]] := rfl

/-- Sharpness Counterexample 1 (Necessity of Hodge--Riemann Positive-Definiteness for Weil Purity):
for every `q > 1`, `indefSwapForm` is Hermitian and indefinite (`¬ indefSwapForm.PosDef`),
`indefBoostFrob q` satisfies exact weight-`1` similitude
`(indefBoostFrob q)ᴴ * indefSwapForm * indefBoostFrob q = (q ^ 1) • indefSwapForm`,
yet its nonzero eigenvectors `![1, 0]` and `![0, 1]` have eigenvalues `q` and `1` whose norms
violate weight-`1` purity (`‖(q : ℂ)‖ ≠ q ^ (1 / 2)` and `‖(1 : ℂ)‖ ≠ q ^ (1 / 2)`). -/
theorem indefinite_similitude_purity_counterexample {q : ℝ} (hq : 1 < q) :
    indefSwapForm.IsHermitian ∧
      ¬ indefSwapForm.PosDef ∧
      (indefBoostFrob q)ᴴ * indefSwapForm * indefBoostFrob q =
        (q ^ (1 : ℝ) : ℝ) • indefSwapForm ∧
      (indefBoostFrob q *ᵥ ![(1 : ℂ), 0] = (q : ℂ) • ![(1 : ℂ), 0] ∧
        ‖(q : ℂ)‖ ≠ q ^ ((1 : ℝ) / 2)) ∧
      (indefBoostFrob q *ᵥ ![(0 : ℂ), 1] = (1 : ℂ) • ![(0 : ℂ), 1] ∧
        ‖(1 : ℂ)‖ ≠ q ^ ((1 : ℝ) / 2)) := by
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  refine ⟨matrix_fin2_ext (by simp [indefSwapForm]) (by simp [indefSwapForm])
      (by simp [indefSwapForm]) (by simp [indefSwapForm]), ?_, ?_, ?_, ?_⟩
  · intro hpos
    have hdiag := hpos.diag_pos (i := 0)
    simp [indefSwapForm] at hdiag
  · rw [Real.rpow_one]
    refine matrix_fin2_ext ?_ ?_ ?_ ?_
    · simp [indefBoostFrob, indefSwapForm, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [indefBoostFrob, indefSwapForm, Matrix.mul_apply, Fin.sum_univ_two,
        RCLike.star_def, Complex.conj_ofReal]
    · simp [indefBoostFrob, indefSwapForm, Matrix.mul_apply, Fin.sum_univ_two, RCLike.star_def]
    · simp [indefBoostFrob, indefSwapForm, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨vec_fin2_ext ?_ ?_, ?_⟩
    · simp [indefBoostFrob, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [indefBoostFrob, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [Complex.norm_of_nonneg hq_pos.le]
      have hlt : q ^ ((1 : ℝ) / 2) < q ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hq (by norm_num)
      rw [Real.rpow_one] at hlt
      exact ne_of_gt hlt
  · refine ⟨vec_fin2_ext ?_ ?_, ?_⟩
    · simp [indefBoostFrob, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [indefBoostFrob, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [norm_one]
      have hgt : q ^ (0 : ℝ) < q ^ ((1 : ℝ) / 2) :=
        Real.rpow_lt_rpow_of_exponent_lt hq (by norm_num)
      rw [Real.rpow_zero] at hgt
      exact ne_of_lt hgt

/-- Indefinite skew-imaginary Hermitian form `J_skew = [[0, I], [-I, 0]]`. -/
def indefSkewForm : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, Complex.I], ![-Complex.I, 0]]

/-- Unfolding characterization of `indefSkewForm`. -/
theorem indefSkewForm_def :
    indefSkewForm = Matrix.of ![![0, Complex.I], ![-Complex.I, 0]] := rfl

/-- Unipotent-scaled Jordan block `[[2, 2], [0, 2]]` of pure eigenvalue modulus `2 = 2 ^ 1`. -/
def indefJordanFrob : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 2], ![0, 2]]

/-- Unfolding characterization of `indefJordanFrob`. -/
theorem indefJordanFrob_def : indefJordanFrob = Matrix.of ![![2, 2], ![0, 2]] := rfl

/-- Sharpness Counterexample 2 (Necessity of Positive-Definiteness for Frobenius Semisimplicity):
`indefSkewForm` is Hermitian and indefinite, `indefJordanFrob` satisfies the `2 ^ 2`-similitude
`indefJordanFrobᴴ * indefSkewForm * indefJordanFrob = (2 ^ 2) • indefSkewForm` with pure eigenvalue
`2`, yet `(indefJordanFrob - 2 • 1) *ᵥ ![0, 1] = ![2, 0] ≠ 0` is a nontrivial Jordan chain. -/
theorem indefinite_similitude_jordan_counterexample :
    indefSkewForm.IsHermitian ∧
      ¬ indefSkewForm.PosDef ∧
      indefJordanFrobᴴ * indefSkewForm * indefJordanFrob =
        ((2 : ℝ) ^ (2 : ℝ) : ℝ) • indefSkewForm ∧
      (indefJordanFrob - (2 : ℂ) • 1) *ᵥ ![(0 : ℂ), 1] = ![(2 : ℂ), 0] ∧
      indefJordanFrob *ᵥ ![(2 : ℂ), 0] = (2 : ℂ) • ![(2 : ℂ), 0] ∧
      (![(2 : ℂ), 0] : Fin 2 → ℂ) ≠ 0 := by
  refine ⟨matrix_fin2_ext (by simp [indefSkewForm]) (by simp [indefSkewForm])
      (by simp [indefSkewForm]) (by simp [indefSkewForm]), ?_, ?_, ?_, ?_, ?_⟩
  · intro hpos
    have hdiag := hpos.diag_pos (i := 0)
    simp [indefSkewForm] at hdiag
  · have hrpow : ((2 : ℝ) ^ (2 : ℝ)) = 4 := by norm_num
    rw [hrpow]
    refine matrix_fin2_ext ?_ ?_ ?_ ?_
    · simp [indefJordanFrob, indefSkewForm, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [indefJordanFrob, indefSkewForm, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]
      norm_num
    · simp [indefJordanFrob, indefSkewForm, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]
      norm_num
    · simp [indefJordanFrob, indefSkewForm, Matrix.mul_apply, Fin.sum_univ_two]
  · refine vec_fin2_ext ?_ ?_
    · simp [indefJordanFrob, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [indefJordanFrob, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · refine vec_fin2_ext ?_ ?_
    · simp [indefJordanFrob, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [indefJordanFrob, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro hzero
    have h0 := congrFun hzero 0
    norm_num at h0

/-- Sharpness Counterexample 3 (Breakpoint Violation of Mazur Admissibility): the monotone
weight-`2` polarized slope tuple `superHodgeSlope = ![-1, 3]` matches the total endpoint of
`![0, 2]`, yet violates `MazurAdmissible ![0, 2] superHodgeSlope` at breakpoint `k = 1`. -/
def superHodgeSlope : Fin 2 → ℚ := ![-1, 3]

/-- Unfolding characterization of `superHodgeSlope`. -/
theorem superHodgeSlope_def : superHodgeSlope = ![-1, 3] := rfl

/-- `superHodgeSlope` is monotone, weight-`2` polarized, and shares total slope `2` with
`2 • trivialHodgeSlope 2`, yet is not Mazur-admissible above `2 • trivialHodgeSlope 2`. -/
theorem superHodgeSlope_not_mazurAdmissible :
    Monotone superHodgeSlope ∧
      PolarizedSlope 2 superHodgeSlope ∧
      prefixSlope 2 ((2 : ℚ) • trivialHodgeSlope 2) = prefixSlope 2 superHodgeSlope ∧
      ¬ MazurAdmissible ((2 : ℚ) • trivialHodgeSlope 2) superHodgeSlope := by
  refine ⟨Fin.monotone_iff_le_succ.mpr fun i ↦ ?_, ?_, ?_, ?_⟩
  · fin_cases i
    norm_num [superHodgeSlope]
  · intro i
    fin_cases i
    · norm_num [superHodgeSlope, Fin.rev]
    · norm_num [superHodgeSlope, Fin.rev]
  · rw [prefixSlope_self, prefixSlope_self, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [superHodgeSlope, trivialHodgeSlope]
  · intro hAdm
    have hfirst := mazurAdmissible_first_le (by decide) hAdm
    norm_num [superHodgeSlope, trivialHodgeSlope] at hfirst

end GaloisRepresentations.RamanujanWeightPurity.NewtonHodgePurity

end
