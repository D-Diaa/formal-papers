module

public import PaperLib.AlgebraicGeometry.EtaleCohomology.PoincareCupAlgebra
public import PaperLib.AlgebraicGeometry.Sites.Kummer
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Étale Poincaré Duality Pairing, Fundamental Trace Morphism, and Künneth Multiplicativity

For a connected smooth separated variety $X$ of pure dimension $d$ over a separably closed field $k$
with $\ell$ invertible in $k$ and $\Lambda_n := \mathbb{Z}/\ell^n\mathbb{Z}$ (Deligne, SGA 4½,
*Dualité*, Théorème 2.1, and Milne, *Étale Cohomology*, Ch. VI, Theorem 11.1), composition of the
graded cup product with the fundamental top-degree trace isomorphism
$\mathrm{tr}_X : H^{2d}_c(X, \Lambda_n(d)) \xrightarrow{\sim} \Lambda_n$ induces a perfect
Matlis–Pontryagin pairing between $H^i_c(X, \mathcal{F})$ and $H^{2d-i}(X, \mathcal{F}^\vee(d))$.
This module develops:

1. **Poincaré cup-trace pairings (`PoincareTracePairing`) and perfect Matlis–Pontryagin duality**:
   assuming only two-sided nondegeneracy on finite Matlis-reflexive graded cohomology modules, we
   prove complementary cardinality equality `Nat.card (Hc i) = Nat.card (H j)` (`i + j = 2 * d`),
   mutual bijectivity of both adjoint transposes (`leftDualityEquiv`, `rightDualityEquiv`,
   `complementaryDualityEquiv`), and the proper graded sign law `tr(x ⌣ y) = (-1)^i • tr(y ⌣ x)`
   (yielding skew-symmetry in odd middle degree and symmetry in even middle degree).
2. **Finite étale degree-`m` covers and Künneth external product trace (`FiniteEtaleCoverHom`,
   `kunnethExternalTrace`)**:
   proving `tr_Y ∘ π^* = m • tr_X`, constructing the unique Poincaré-adjoint transfer `dualTransfer`
   with `π_*(π^*(z)) = m • z`, deducing coprime-degree pullback injectivity, and proving Koszul-
   signed Künneth trace multiplicativity on tensor products.
3. **Three non-isomorphic ground realizations and three sharpness counterexamples**:
   projective space `ℙ^d` (`projectiveSpacePoincare`), smooth projective curves of genus `g` with
   symplectic Weil/cup pairing on `H^1` (`smoothCurvePoincare`), and zero-dimensional smooth finite
   étale schemes (`finiteEtaleSchemePoincare`), paired with sharpness proofs for `𝔸^1` without
   compact support, reducible nodal curves, and non-invertible characteristic `p = ℓ = 2`.

## Main declarations

- `AlgebraicGeometry.EtaleCohomology.PoincareTracePairing`,
  `AlgebraicGeometry.EtaleCohomology.PoincareTracePairing.eval`,
  `AlgebraicGeometry.EtaleCohomology.PoincareTracePairing.leftTranspose`,
  `AlgebraicGeometry.EtaleCohomology.PoincareTracePairing.rightTranspose`,
  `AlgebraicGeometry.EtaleCohomology.PoincareTracePairing.card_eq_of_complementary`,
  `AlgebraicGeometry.EtaleCohomology.PoincareTracePairing.bijective_leftTranspose`,
  `AlgebraicGeometry.EtaleCohomology.PoincareTracePairing.bijective_rightTranspose`,
  `AlgebraicGeometry.EtaleCohomology.PoincareTracePairing.leftDualityEquiv`,
  `AlgebraicGeometry.EtaleCohomology.PoincareTracePairing.rightDualityEquiv`,
  `AlgebraicGeometry.EtaleCohomology.PoincareTracePairing.complementaryDualityEquiv`,
  `AlgebraicGeometry.EtaleCohomology.PoincareTracePairing.eval_comm_proper`
- `AlgebraicGeometry.EtaleCohomology.FiniteEtaleCoverHom`,
  `AlgebraicGeometry.EtaleCohomology.FiniteEtaleCoverHom.trace_pullback_eq_degree_smul`,
  `AlgebraicGeometry.EtaleCohomology.FiniteEtaleCoverHom.dualTransfer`,
  `AlgebraicGeometry.EtaleCohomology.FiniteEtaleCoverHom.eval_dualTransfer`,
  `AlgebraicGeometry.EtaleCohomology.FiniteEtaleCoverHom.dualTransfer_unique`,
  `AlgebraicGeometry.EtaleCohomology.FiniteEtaleCoverHom.dualTransfer_pullbackOrd`,
  `AlgebraicGeometry.EtaleCohomology.FiniteEtaleCoverHom.injective_pullbackOrd_of_coprime`
- `AlgebraicGeometry.EtaleCohomology.kunnethExternalTrace`,
  `AlgebraicGeometry.EtaleCohomology.kunnethExternalTrace_tmul`,
  `AlgebraicGeometry.EtaleCohomology.kunnethCupPair`,
  `AlgebraicGeometry.EtaleCohomology.kunneth_cup_trace_multiplicative`
- `AlgebraicGeometry.EtaleCohomology.projectiveSpacePoincare`,
  `AlgebraicGeometry.EtaleCohomology.CurveCohomMod`,
  `AlgebraicGeometry.EtaleCohomology.smoothCurvePoincare`,
  `AlgebraicGeometry.EtaleCohomology.finiteEtaleSchemePoincare`,
  `AlgebraicGeometry.EtaleCohomology.idFiniteEtaleCoverHom`,
  `AlgebraicGeometry.EtaleCohomology.structureMapFiniteEtaleCoverHom`,
  `AlgebraicGeometry.EtaleCohomology.smoothCurveIdFiniteEtaleCoverHom`,
  `AlgebraicGeometry.EtaleCohomology.smoothCurvePoincare_symplectic_witness`,
  `AlgebraicGeometry.EtaleCohomology.affineLine_no_ordinary_poincare_duality`,
  `AlgebraicGeometry.EtaleCohomology.singularNodalCurve_no_poincare_duality`,
  `AlgebraicGeometry.EtaleCohomology.charP_kummer_failure_witness`
-/

@[expose] public noncomputable section

open TensorProduct

namespace AlgebraicGeometry.EtaleCohomology

open scoped TateTwistMod FiniteEtaleCohomMod ProjCohomMod

universe v w

/-! ### 1. Étale Poincaré Cup-Trace Pairing and Perfect Matlis–Pontryagin Duality -/

/-- A **Poincaré cup-trace pairing** of pure dimension `d` over `ZMod (ℓ ^ n)` equips a graded cup
algebra `alg` on `H` and compactly supported module `cmod` on `Hc` with Matlis reflexivity,
cohomological vanishing above `2 * d`, a top-degree fundamental trace equivalence
`Hc (2 * d) ≃ₗ ZMod (ℓ ^ n)`, and two-sided cup-trace nondegeneracy in all complementary degrees
`i + j = 2 * d`. -/
structure PoincareTracePairing (ℓ n d : ℕ)
    (H : ℕ → Type v) [∀ i, AddCommGroup (H i)] [∀ i, Module (ZMod (ℓ ^ n)) (H i)]
    (Hc : ℕ → Type w) [∀ i, AddCommGroup (Hc i)] [∀ i, Module (ZMod (ℓ ^ n)) (Hc i)] :
    Type (max v w) where
  /-- Ordinary graded étale cohomology cup algebra `H^•(X)`. -/
  alg : GradedCupAlgebra (ZMod (ℓ ^ n)) H
  /-- Compactly supported étale cohomology module `H^•_c(X)`. -/
  cmod : CompactCupModule (ZMod (ℓ ^ n)) alg Hc
  /-- Matlis reflexivity of `H i` as a finite `ZMod (ℓ ^ n)`-module. -/
  refl_ord : ∀ i : ℕ, IsMatlisReflexive (ℓ ^ n) (H i)
  /-- Matlis reflexivity of `Hc i` as a finite `ZMod (ℓ ^ n)`-module. -/
  refl_comp : ∀ i : ℕ, IsMatlisReflexive (ℓ ^ n) (Hc i)
  /-- Cohomological dimension bound `H i = 0` for `i > 2 * d`. -/
  vanish_ord : ∀ i : ℕ, 2 * d < i → Subsingleton (H i)
  /-- Compact cohomological dimension bound `Hc i = 0` for `i > 2 * d`. -/
  vanish_comp : ∀ i : ℕ, 2 * d < i → Subsingleton (Hc i)
  /-- Top-degree fundamental trace isomorphism `tr_X : Hc (2 * d) ≃ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n)`. -/
  traceForm : FundamentalTraceForm (ZMod (ℓ ^ n)) cmod d
  /-- Left cup-trace nondegeneracy: `tr_X(x ⌣_L y) = 0` for all `y ∈ H j` forces `x = 0`. -/
  nondeg_left :
    ∀ {i j : ℕ} (h : i + j = 2 * d) (x : Hc i),
      (∀ y : H j, traceForm.trace (cmod.cupLeft i j (2 * d) h x y) = 0) → x = 0
  /-- Right cup-trace nondegeneracy: `tr_X(x ⌣_L y) = 0` for all `x ∈ Hc i` forces `y = 0`. -/
  nondeg_right :
    ∀ {i j : ℕ} (h : i + j = 2 * d) (y : H j),
      (∀ x : Hc i, traceForm.trace (cmod.cupLeft i j (2 * d) h x y) = 0) → y = 0

namespace PoincareTracePairing

variable {ℓ n d : ℕ}
  {H : ℕ → Type v} [∀ i, AddCommGroup (H i)] [∀ i, Module (ZMod (ℓ ^ n)) (H i)]
  {Hc : ℕ → Type w} [∀ i, AddCommGroup (Hc i)] [∀ i, Module (ZMod (ℓ ^ n)) (Hc i)]
  (P : PoincareTracePairing ℓ n d H Hc)

/-- Bilinear Poincaré cup-trace pairing `⟨x, y⟩ := tr_X(x ⌣_L y) ∈ ZMod (ℓ ^ n)` for
`i + j = 2 * d`. -/
def eval {i j : ℕ} (h : i + j = 2 * d) :
    Hc i →ₗ[ZMod (ℓ ^ n)] H j →ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n) where
  toFun x := P.traceForm.trace.comp (P.cmod.cupLeft i j (2 * d) h x)
  map_add' x₁ x₂ := by
    ext y
    simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply]
  map_smul' a x := by
    ext y
    simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- Explicit formula for `P.eval h x y`. -/
@[scoped simp]
theorem eval_apply {i j : ℕ} (h : i + j = 2 * d) (x : Hc i) (y : H j) :
    P.eval h x y = P.traceForm.trace (P.cmod.cupLeft i j (2 * d) h x y) := rfl

/-- Left adjoint transpose `Φ^L_{i,j} : Hc i →ₗ Hom(H j, ZMod (ℓ ^ n))`. -/
def leftTranspose {i j : ℕ} (h : i + j = 2 * d) :
    Hc i →ₗ[ZMod (ℓ ^ n)] Module.Dual (ZMod (ℓ ^ n)) (H j) :=
  P.eval h

/-- Right adjoint transpose `Φ^R_{i,j} : H j →ₗ Hom(Hc i, ZMod (ℓ ^ n))`. -/
def rightTranspose {i j : ℕ} (h : i + j = 2 * d) :
    H j →ₗ[ZMod (ℓ ^ n)] Module.Dual (ZMod (ℓ ^ n)) (Hc i) :=
  (P.eval h).flip

/-- Mutual adjointness `leftTranspose h x y = rightTranspose h y x`. -/
@[scoped simp]
theorem leftTranspose_apply_eq_rightTranspose {i j : ℕ} (h : i + j = 2 * d)
    (x : Hc i) (y : H j) :
    P.leftTranspose h x y = P.rightTranspose h y x := rfl

/-- Top-degree Tate-twisted trace isomorphism `Hc (2 * d) ≃ₗ[ZMod (ℓ ^ n)] TateTwistMod ℓ n 0`. -/
def topTwistZeroEquiv :
    Hc (2 * d) ≃ₗ[ZMod (ℓ ^ n)] TateTwistMod ℓ n 0 :=
  P.traceForm.traceEquiv.trans (tateTwistZeroEquiv ℓ n).symm

/-- **Poincaré Cardinality Equality**: `Nat.card (Hc i) = Nat.card (H j)` for `i + j = 2 * d`. -/
theorem card_eq_of_complementary (P : PoincareTracePairing ℓ n d H Hc)
    {i j : ℕ} (h : i + j = 2 * d) :
    Nat.card (Hc i) = Nat.card (H j) :=
  @card_eq_of_nondegenerate_pairing (ℓ ^ n) (Hc i) (H j) _ _ _ _
    (P.eval h) (P.refl_comp i) (P.refl_ord j) (P.nondeg_left h) (P.nondeg_right h)

/-- Complementary-index specialization `Nat.card (Hc i) = Nat.card (H (2d - i))` for `i ≤ 2 * d`. -/
theorem card_eq_sub_two_mul_dim (P : PoincareTracePairing ℓ n d H Hc)
    {i : ℕ} (hi : i ≤ 2 * d) :
    Nat.card (Hc i) = Nat.card (H (2 * d - i)) :=
  P.card_eq_of_complementary (Nat.add_sub_of_le hi)

/-- **Left Poincaré Duality Bijectivity**: `Φ^L_{i,j}` is bijective for `i + j = 2 * d`. -/
theorem bijective_leftTranspose {i j : ℕ} (h : i + j = 2 * d) :
    Function.Bijective (P.leftTranspose h) :=
  @bijective_left_of_nondegenerate_pairing (ℓ ^ n) (Hc i) (H j) _ _ _ _
    (P.eval h) (P.refl_comp i) (P.refl_ord j) (P.nondeg_left h) (P.nondeg_right h)

/-- **Right Poincaré Duality Bijectivity**: `Φ^R_{i,j}` is bijective for `i + j = 2 * d`. -/
theorem bijective_rightTranspose {i j : ℕ} (h : i + j = 2 * d) :
    Function.Bijective (P.rightTranspose h) :=
  @bijective_right_of_nondegenerate_pairing (ℓ ^ n) (Hc i) (H j) _ _ _ _
    (P.eval h) (P.refl_comp i) (P.refl_ord j) (P.nondeg_left h) (P.nondeg_right h)

/-- **Left Poincaré Duality Linear Equivalence**:
`Hc i ≃ₗ[ZMod (ℓ ^ n)] Module.Dual (ZMod (ℓ ^ n)) (H j)` for `i + j = 2 * d`. -/
def leftDualityEquiv {i j : ℕ} (h : i + j = 2 * d) :
    Hc i ≃ₗ[ZMod (ℓ ^ n)] Module.Dual (ZMod (ℓ ^ n)) (H j) :=
  @perfectLeftEquivOfNondegenerate (ℓ ^ n) (Hc i) (H j) _ _ _ _
    (P.eval h) (P.refl_comp i) (P.refl_ord j) (P.nondeg_left h) (P.nondeg_right h)

/-- **Right Poincaré Duality Linear Equivalence**:
`H j ≃ₗ[ZMod (ℓ ^ n)] Module.Dual (ZMod (ℓ ^ n)) (Hc i)` for `i + j = 2 * d`. -/
def rightDualityEquiv {i j : ℕ} (h : i + j = 2 * d) :
    H j ≃ₗ[ZMod (ℓ ^ n)] Module.Dual (ZMod (ℓ ^ n)) (Hc i) :=
  @perfectRightEquivOfNondegenerate (ℓ ^ n) (Hc i) (H j) _ _ _ _
    (P.eval h) (P.refl_comp i) (P.refl_ord j) (P.nondeg_left h) (P.nondeg_right h)

/-- Evaluation of `leftDualityEquiv`. -/
@[scoped simp]
theorem leftDualityEquiv_apply {i j : ℕ} (h : i + j = 2 * d) (x : Hc i) (y : H j) :
    P.leftDualityEquiv h x y = P.eval h x y := rfl

/-- Evaluation of `rightDualityEquiv`. -/
@[scoped simp]
theorem rightDualityEquiv_apply {i j : ℕ} (h : i + j = 2 * d) (y : H j) (x : Hc i) :
    P.rightDualityEquiv h y x = P.eval h x y := rfl

/-- Standard `2 * d - i` Poincaré duality equivalence for `i ≤ 2 * d`:
`Hc i ≃ₗ[ZMod (ℓ ^ n)] Module.Dual (ZMod (ℓ ^ n)) (H (2 * d - i))`. -/
def complementaryDualityEquiv {i : ℕ} (hi : i ≤ 2 * d) :
    Hc i ≃ₗ[ZMod (ℓ ^ n)] Module.Dual (ZMod (ℓ ^ n)) (H (2 * d - i)) :=
  P.leftDualityEquiv (Nat.add_sub_of_le hi)

/-- **Proper Poincaré Sign Symmetry**: on a proper Poincaré space (`cmod = alg.toCompactCupModule`),
`tr_X(x ⌣ y) = (-1)^i • tr_X(y ⌣ x)` whenever `i + j = 2 * d`. -/
theorem eval_comm_proper (A : GradedCupAlgebra (ZMod (ℓ ^ n)) H)
    (T : FundamentalTraceForm (ZMod (ℓ ^ n)) A.toCompactCupModule d)
    {i j : ℕ} (h₁ : i + j = 2 * d) (h₂ : j + i = 2 * d) (x : H i) (y : H j) :
    T.trace (A.cup i j (2 * d) h₁ x y) = (-1 : ℤ) ^ i • T.trace (A.cup j i (2 * d) h₂ y x) := by
  rw [A.cup_comm h₁ h₂ x y, map_zsmul, koszulSign_eq_neg_one_pow_of_add_eq_two_mul h₁]

/-- Middle-degree skew-symmetry on an odd-dimensional proper variety (`Odd d`):
`tr_X(x ⌣ y) = - tr_X(y ⌣ x)` for `x, y ∈ H d`. -/
theorem eval_middle_skew_of_odd (A : GradedCupAlgebra (ZMod (ℓ ^ n)) H)
    (T : FundamentalTraceForm (ZMod (ℓ ^ n)) A.toCompactCupModule d)
    (hd : Odd d) (x y : H d) :
    T.trace (A.cup d d (2 * d) (two_mul d).symm x y) =
      - T.trace (A.cup d d (2 * d) (two_mul d).symm y x) := by
  rw [eval_comm_proper A T (two_mul d).symm (two_mul d).symm x y, Odd.neg_one_pow hd,
    neg_one_zsmul]

/-- Middle-degree symmetry on an even-dimensional proper variety (`Even d`):
`tr_X(x ⌣ y) = tr_X(y ⌣ x)` for `x, y ∈ H d`. -/
theorem eval_middle_symm_of_even (A : GradedCupAlgebra (ZMod (ℓ ^ n)) H)
    (T : FundamentalTraceForm (ZMod (ℓ ^ n)) A.toCompactCupModule d)
    (hd : Even d) (x y : H d) :
    T.trace (A.cup d d (2 * d) (two_mul d).symm x y) =
      T.trace (A.cup d d (2 * d) (two_mul d).symm y x) := by
  rw [eval_comm_proper A T (two_mul d).symm (two_mul d).symm x y, Even.neg_one_pow hd,
    one_zsmul]

end PoincareTracePairing

/-! ### 2. Finite Étale Covers of Degree `m` and Künneth External Product Trace -/

/-- A **finite étale cover homomorphism** `π : Y → X` of pure degree `m : ℕ` between `d`-dimensional
Poincaré spaces pulls back both ordinary and compactly supported cohomology compatibly with the cup
action and multiplies the top cotrace generator by `m`. -/
structure FiniteEtaleCoverHom {ℓ n d : ℕ}
    {HY HX : ℕ → Type v}
    [∀ i, AddCommGroup (HY i)] [∀ i, Module (ZMod (ℓ ^ n)) (HY i)]
    [∀ i, AddCommGroup (HX i)] [∀ i, Module (ZMod (ℓ ^ n)) (HX i)]
    {HYc HXc : ℕ → Type w}
    [∀ i, AddCommGroup (HYc i)] [∀ i, Module (ZMod (ℓ ^ n)) (HYc i)]
    [∀ i, AddCommGroup (HXc i)] [∀ i, Module (ZMod (ℓ ^ n)) (HXc i)]
    (PY : PoincareTracePairing ℓ n d HY HYc)
    (PX : PoincareTracePairing ℓ n d HX HXc) (m : ℕ) : Type (max v w) where
  /-- Contravariant pullback on ordinary cohomology `π^* : H^j(X) →ₗ H^j(Y)`. -/
  pullbackOrd : ∀ j : ℕ, HX j →ₗ[ZMod (ℓ ^ n)] HY j
  /-- Contravariant pullback on compactly supported cohomology `π^* : H^i_c(X) →ₗ H^i_c(Y)`. -/
  pullbackComp : ∀ i : ℕ, HXc i →ₗ[ZMod (ℓ ^ n)] HYc i
  /-- Compatibility of `π^*` with the cup action `π^*(x ⌣_L z) = π^*(x) ⌣_L π^*(z)`. -/
  pullback_cupLeft :
    ∀ {i j k : ℕ} (h : i + j = k) (x : HXc i) (z : HX j),
      pullbackComp k (PX.cmod.cupLeft i j k h x z) =
        PY.cmod.cupLeft i j k h (pullbackComp i x) (pullbackOrd j z)
  /-- Top-degree cotrace degree law `π^*(η_X) = m • η_Y`. -/
  pullback_cotrace :
    pullbackComp (2 * d) PX.traceForm.cotraceGen = (m : ZMod (ℓ ^ n)) • PY.traceForm.cotraceGen

namespace FiniteEtaleCoverHom

variable {ℓ n d m : ℕ}
  {HY HX : ℕ → Type v}
  [∀ i, AddCommGroup (HY i)] [∀ i, Module (ZMod (ℓ ^ n)) (HY i)]
  [∀ i, AddCommGroup (HX i)] [∀ i, Module (ZMod (ℓ ^ n)) (HX i)]
  {HYc HXc : ℕ → Type w}
  [∀ i, AddCommGroup (HYc i)] [∀ i, Module (ZMod (ℓ ^ n)) (HYc i)]
  [∀ i, AddCommGroup (HXc i)] [∀ i, Module (ZMod (ℓ ^ n)) (HXc i)]
  {PY : PoincareTracePairing ℓ n d HY HYc}
  {PX : PoincareTracePairing ℓ n d HX HXc}
  (f : FiniteEtaleCoverHom PY PX m)

/-- **Finite Étale Trace Degree Formula**: `tr_Y(π^*(u)) = m * tr_X(u)` for every top-degree class
`u ∈ H^(2d)_c(X)`. -/
theorem trace_pullback_eq_degree_smul (u : HXc (2 * d)) :
    PY.traceForm.trace (f.pullbackComp (2 * d) u) =
      (m : ZMod (ℓ ^ n)) * PX.traceForm.trace u := by
  conv_lhs => rw [PX.traceForm.eq_trace_smul_cotraceGen u]
  rw [map_smul, map_smul, f.pullback_cotrace, map_smul, PY.traceForm.trace_cotraceGen,
    smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

/-- Covariant **Poincaré-adjoint transfer homomorphism** `π_* : H^j(Y) →ₗ H^j(X)` (`i + j = 2 * d`)
defined via `(Φ^{R,X}_{i,j})⁻¹ ∘ (π^*)^∨ ∘ Φ^{R,Y}_{i,j}`. -/
def dualTransfer {i j : ℕ} (h : i + j = 2 * d) :
    HY j →ₗ[ZMod (ℓ ^ n)] HX j :=
  (PX.rightDualityEquiv h).symm.toLinearMap.comp
    ((f.pullbackComp i).dualMap.comp (PY.rightDualityEquiv h).toLinearMap)

/-- **Trace Adjointness of `dualTransfer`**:
`⟨x, π_*(y)⟩_X = ⟨π^*(x), y⟩_Y` for all `x ∈ H^i_c(X)` and `y ∈ H^j(Y)`. -/
@[scoped simp]
theorem eval_dualTransfer {i j : ℕ} (h : i + j = 2 * d) (x : HXc i) (y : HY j) :
    PX.eval h x (f.dualTransfer h y) = PY.eval h (f.pullbackComp i x) y := by
  change PX.rightDualityEquiv h (f.dualTransfer h y) x = PY.eval h (f.pullbackComp i x) y
  unfold dualTransfer
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    LinearMap.dualMap_apply, PoincareTracePairing.rightDualityEquiv_apply]

/-- **Uniqueness of `dualTransfer`**: any map `T : H^j(Y) →ₗ H^j(X)` satisfying
`⟨x, T y⟩_X = ⟨π^*(x), y⟩_Y` equals `f.dualTransfer h`. -/
theorem dualTransfer_unique {i j : ℕ} (h : i + j = 2 * d)
    (T : HY j →ₗ[ZMod (ℓ ^ n)] HX j)
    (hT : ∀ (x : HXc i) (y : HY j), PX.eval h x (T y) = PY.eval h (f.pullbackComp i x) y) :
    T = f.dualTransfer h := by
  ext y
  rw [← sub_eq_zero]
  apply PX.nondeg_right h (T y - f.dualTransfer h y)
  intro x
  change PX.eval h x (T y - f.dualTransfer h y) = 0
  rw [map_sub, hT x y, f.eval_dualTransfer h x y, sub_self]

/-- **Degree-`m` Transfer Identity**: `π_*(π^*(z)) = m • z` for every `z ∈ H^j(X)`
(`i + j = 2 * d`). -/
theorem dualTransfer_pullbackOrd {i j : ℕ} (h : i + j = 2 * d) (z : HX j) :
    f.dualTransfer h (f.pullbackOrd j z) = (m : ZMod (ℓ ^ n)) • z := by
  rw [← sub_eq_zero]
  apply PX.nondeg_right h (f.dualTransfer h (f.pullbackOrd j z) - (m : ZMod (ℓ ^ n)) • z)
  intro x
  change PX.eval h x (f.dualTransfer h (f.pullbackOrd j z) - (m : ZMod (ℓ ^ n)) • z) = 0
  rw [map_sub, f.eval_dualTransfer h x (f.pullbackOrd j z), map_smul, smul_eq_mul]
  change PY.traceForm.trace (PY.cmod.cupLeft i j (2 * d) h (f.pullbackComp i x) (f.pullbackOrd j z))
    - (m : ZMod (ℓ ^ n)) * PX.traceForm.trace (PX.cmod.cupLeft i j (2 * d) h x z) = 0
  rw [← f.pullback_cupLeft h x z, f.trace_pullback_eq_degree_smul, sub_self]

/-- **Coprime-Degree Injectivity**: if `Nat.Coprime m ℓ`, then `π^* : H^j(X) → H^j(Y)` is split
injective in every degree `j ≤ 2 * d`. -/
theorem injective_pullbackOrd_of_coprime (hcop : Nat.Coprime m ℓ) {j : ℕ} (hj : j ≤ 2 * d) :
    Function.Injective (f.pullbackOrd j) := by
  have hij : (2 * d - j) + j = 2 * d := Nat.sub_add_cancel hj
  have hcop_pow : Nat.Coprime m (ℓ ^ n) := hcop.pow_right n
  have hu : IsUnit (m : ZMod (ℓ ^ n)) := (ZMod.isUnit_iff_coprime m (ℓ ^ n)).mpr hcop_pow
  rcases hu with ⟨u, hu_eq⟩
  have hleft : Function.LeftInverse
      (fun y ↦ (↑u⁻¹ : ZMod (ℓ ^ n)) • f.dualTransfer hij y) (f.pullbackOrd j) := by
    intro z
    dsimp only
    rw [f.dualTransfer_pullbackOrd hij z, ← hu_eq, smul_smul, Units.inv_mul, one_smul]
  exact hleft.injective

end FiniteEtaleCoverHom

/-- **Künneth External Product Trace Equivalence**:
`(H₁c (2 * d₁) ⊗ H₂c (2 * d₂)) ≃ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n)` sending `u₁ ⊗ₜ u₂ ↦ tr_X(u₁) *
tr_Y(u₂)`. -/
def kunnethExternalTrace {ℓ n d₁ d₂ : ℕ}
    {H₁ H₂ : ℕ → Type v}
    [∀ i, AddCommGroup (H₁ i)] [∀ i, Module (ZMod (ℓ ^ n)) (H₁ i)]
    [∀ i, AddCommGroup (H₂ i)] [∀ i, Module (ZMod (ℓ ^ n)) (H₂ i)]
    {H₁c H₂c : ℕ → Type w}
    [∀ i, AddCommGroup (H₁c i)] [∀ i, Module (ZMod (ℓ ^ n)) (H₁c i)]
    [∀ i, AddCommGroup (H₂c i)] [∀ i, Module (ZMod (ℓ ^ n)) (H₂c i)]
    (P₁ : PoincareTracePairing ℓ n d₁ H₁ H₁c)
    (P₂ : PoincareTracePairing ℓ n d₂ H₂ H₂c) :
    (H₁c (2 * d₁) ⊗[ZMod (ℓ ^ n)] H₂c (2 * d₂)) ≃ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n) :=
  (TensorProduct.congr P₁.traceForm.traceEquiv P₂.traceForm.traceEquiv).trans
    (TensorProduct.lid (ZMod (ℓ ^ n)) (ZMod (ℓ ^ n)))

/-- Pure-tensor formula `kunnethExternalTrace P₁ P₂ (u₁ ⊗ₜ u₂) = tr_X(u₁) * tr_Y(u₂)`. -/
@[scoped simp]
theorem kunnethExternalTrace_tmul {ℓ n d₁ d₂ : ℕ}
    {H₁ H₂ : ℕ → Type v}
    [∀ i, AddCommGroup (H₁ i)] [∀ i, Module (ZMod (ℓ ^ n)) (H₁ i)]
    [∀ i, AddCommGroup (H₂ i)] [∀ i, Module (ZMod (ℓ ^ n)) (H₂ i)]
    {H₁c H₂c : ℕ → Type w}
    [∀ i, AddCommGroup (H₁c i)] [∀ i, Module (ZMod (ℓ ^ n)) (H₁c i)]
    [∀ i, AddCommGroup (H₂c i)] [∀ i, Module (ZMod (ℓ ^ n)) (H₂c i)]
    (P₁ : PoincareTracePairing ℓ n d₁ H₁ H₁c)
    (P₂ : PoincareTracePairing ℓ n d₂ H₂ H₂c)
    (u₁ : H₁c (2 * d₁)) (u₂ : H₂c (2 * d₂)) :
    kunnethExternalTrace P₁ P₂ (u₁ ⊗ₜ[ZMod (ℓ ^ n)] u₂) =
      P₁.traceForm.trace u₁ * P₂.traceForm.trace u₂ := by
  simp only [kunnethExternalTrace, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    TensorProduct.lid_tmul, smul_eq_mul]
  rfl

/-- Koszul-signed external Künneth cup pairing `(x₁ ⊠ x₂) ⌣ (y₁ ⊠ y₂) := (-1)^(i₂ * j₁) •
((x₁ ⌣ y₁) ⊗ₜ (x₂ ⌣ y₂))`. -/
def kunnethCupPair {ℓ n d₁ d₂ i₁ j₁ i₂ j₂ : ℕ}
    {H₁ H₂ : ℕ → Type v}
    [∀ i, AddCommGroup (H₁ i)] [∀ i, Module (ZMod (ℓ ^ n)) (H₁ i)]
    [∀ i, AddCommGroup (H₂ i)] [∀ i, Module (ZMod (ℓ ^ n)) (H₂ i)]
    {H₁c H₂c : ℕ → Type w}
    [∀ i, AddCommGroup (H₁c i)] [∀ i, Module (ZMod (ℓ ^ n)) (H₁c i)]
    [∀ i, AddCommGroup (H₂c i)] [∀ i, Module (ZMod (ℓ ^ n)) (H₂c i)]
    (P₁ : PoincareTracePairing ℓ n d₁ H₁ H₁c)
    (P₂ : PoincareTracePairing ℓ n d₂ H₂ H₂c)
    (h₁ : i₁ + j₁ = 2 * d₁) (h₂ : i₂ + j₂ = 2 * d₂)
    (x₁ : H₁c i₁) (x₂ : H₂c i₂) (y₁ : H₁ j₁) (y₂ : H₂ j₂) :
    H₁c (2 * d₁) ⊗[ZMod (ℓ ^ n)] H₂c (2 * d₂) :=
  koszulSign i₂ j₁ •
    (P₁.cmod.cupLeft i₁ j₁ (2 * d₁) h₁ x₁ y₁ ⊗ₜ[ZMod (ℓ ^ n)]
      P₂.cmod.cupLeft i₂ j₂ (2 * d₂) h₂ x₂ y₂)

/-- **Künneth Product Trace Multiplicativity**:
`tr_{X × Y}((x₁ ⊠ x₂) ⌣ (y₁ ⊠ y₂)) = (-1)^(i₂ * j₁) • (⟨x₁, y₁⟩_X * ⟨x₂, y₂⟩_Y)`. -/
theorem kunneth_cup_trace_multiplicative {ℓ n d₁ d₂ i₁ j₁ i₂ j₂ : ℕ}
    {H₁ H₂ : ℕ → Type v}
    [∀ i, AddCommGroup (H₁ i)] [∀ i, Module (ZMod (ℓ ^ n)) (H₁ i)]
    [∀ i, AddCommGroup (H₂ i)] [∀ i, Module (ZMod (ℓ ^ n)) (H₂ i)]
    {H₁c H₂c : ℕ → Type w}
    [∀ i, AddCommGroup (H₁c i)] [∀ i, Module (ZMod (ℓ ^ n)) (H₁c i)]
    [∀ i, AddCommGroup (H₂c i)] [∀ i, Module (ZMod (ℓ ^ n)) (H₂c i)]
    (P₁ : PoincareTracePairing ℓ n d₁ H₁ H₁c)
    (P₂ : PoincareTracePairing ℓ n d₂ H₂ H₂c)
    (h₁ : i₁ + j₁ = 2 * d₁) (h₂ : i₂ + j₂ = 2 * d₂)
    (x₁ : H₁c i₁) (x₂ : H₂c i₂) (y₁ : H₁ j₁) (y₂ : H₂ j₂) :
    kunnethExternalTrace P₁ P₂ (kunnethCupPair P₁ P₂ h₁ h₂ x₁ x₂ y₁ y₂) =
      koszulSign i₂ j₁ • (P₁.eval h₁ x₁ y₁ * P₂.eval h₂ x₂ y₂) := by
  unfold kunnethCupPair
  rw [map_zsmul, kunnethExternalTrace_tmul]
  rfl

/-! ### 3. Three Non-Isomorphic Ground Realizations -/

/-- Matlis reflexivity of `ProjCohomMod (ZMod (ℓ ^ n)) d i` for `[NeZero ℓ]`. -/
theorem isMatlisReflexive_projCohomMod (ℓ n : ℕ) [NeZero ℓ] (d i : ℕ) :
    IsMatlisReflexive (ℓ ^ n) (ProjCohomMod (ZMod (ℓ ^ n)) d i) := by
  by_cases hi : i % 2 = 0 ∧ i ≤ 2 * d
  · have hi_eq : 2 * (i / 2) = i := by omega
    rw [← hi_eq]
    have hrd : i / 2 ≤ d := by omega
    have hne : NeZero (ℓ ^ n) := inferInstance
    exact isMatlisReflexive_of_linearEquiv (ProjCohomMod.evenDegEquiv (ZMod (ℓ ^ n)) hrd).symm
  · have hsub : Subsingleton (ProjCohomMod (ZMod (ℓ ^ n)) d i) :=
      ProjCohomMod.subsingleton_of_not_even_le hi
    exact isMatlisReflexive_of_subsingleton (ℓ ^ n) _

/-- **Ground Realization 1 (`ℙ^d`)**: Poincaré cup-trace pairing of projective space `ℙ^d` in
arbitrary dimension `d ≥ 0` over `ZMod (ℓ ^ n)`. -/
def projectiveSpacePoincare (ℓ n : ℕ) [NeZero ℓ] (d : ℕ) :
    PoincareTracePairing ℓ n d
      (ProjCohomMod (ZMod (ℓ ^ n)) d) (ProjCohomMod (ZMod (ℓ ^ n)) d) where
  alg := projectiveCupAlgebra (ZMod (ℓ ^ n)) d
  cmod := projectiveCompactModule (ZMod (ℓ ^ n)) d
  refl_ord i := isMatlisReflexive_projCohomMod ℓ n d i
  refl_comp i := isMatlisReflexive_projCohomMod ℓ n d i
  vanish_ord i hi := ProjCohomMod.subsingleton_of_not_even_le fun h ↦ by omega
  vanish_comp i hi := ProjCohomMod.subsingleton_of_not_even_le fun h ↦ by omega
  traceForm := projectiveTraceForm (ZMod (ℓ ^ n)) d
  nondeg_left {i j} h x hx := by
    apply ProjCohomMod.ext
    by_cases hi : i % 2 = 0 ∧ i ≤ 2 * d
    · have hj : j % 2 = 0 ∧ j ≤ 2 * d := ⟨by omega, by omega⟩
      let y : ProjCohomMod (ZMod (ℓ ^ n)) d j := ⟨1, fun hnot ↦ False.elim (hnot hj)⟩
      have hxy := hx y
      have htop : (2 * d) % 2 = 0 ∧ 2 * d ≤ 2 * d := ⟨by omega, le_refl _⟩
      change (if (2 * d) % 2 = 0 ∧ 2 * d ≤ 2 * d then x.coeff * 1 else 0) = 0 at hxy
      simp only [htop, and_self, ite_true, mul_one] at hxy
      exact hxy
    · exact x.vanish hi
  nondeg_right {i j} h y hy := by
    apply ProjCohomMod.ext
    by_cases hj : j % 2 = 0 ∧ j ≤ 2 * d
    · have hi : i % 2 = 0 ∧ i ≤ 2 * d := ⟨by omega, by omega⟩
      let x : ProjCohomMod (ZMod (ℓ ^ n)) d i := ⟨1, fun hnot ↦ False.elim (hnot hi)⟩
      have hxy := hy x
      have htop : (2 * d) % 2 = 0 ∧ 2 * d ≤ 2 * d := ⟨by omega, le_refl _⟩
      change (if (2 * d) % 2 = 0 ∧ 2 * d ≤ 2 * d then 1 * y.coeff else 0) = 0 at hxy
      simp only [htop, and_self, ite_true, one_mul] at hxy
      exact hxy
    · exact y.vanish hj

/-- Degree-`i` cohomology carrier of a smooth projective curve `C` of genus `g`:
`H^0 = R`, `H^1 = (Fin g → R) × (Fin g → R)`, `H^2 = R`, and `H^i = 0` for `i ≥ 3`. -/
structure CurveCohomMod (R : Type*) [CommRing R] (g i : ℕ) : Type _ where
  /-- Degree-`0` component (zero when `i ≠ 0`). -/
  c0 : R
  /-- Symplectic `A`-cycle component in degree `1` (zero when `i ≠ 1`). -/
  a1 : Fin g → R
  /-- Symplectic `B`-cycle component in degree `1` (zero when `i ≠ 1`). -/
  b1 : Fin g → R
  /-- Degree-`2` top component (zero when `i ≠ 2`). -/
  c2 : R
  /-- Degree-`0` concentration guard. -/
  vanish0 : i ≠ 0 → c0 = 0
  /-- Degree-`1` `a1` concentration guard. -/
  vanish1a : i ≠ 1 → a1 = 0
  /-- Degree-`1` `b1` concentration guard. -/
  vanish1b : i ≠ 1 → b1 = 0
  /-- Degree-`2` concentration guard. -/
  vanish2 : i ≠ 2 → c2 = 0

namespace CurveCohomMod

/-- Extensionality for `CurveCohomMod`. -/
theorem ext {R : Type*} [CommRing R] {g i : ℕ} {x y : CurveCohomMod R g i}
    (h0 : x.c0 = y.c0) (h1a : x.a1 = y.a1) (h1b : x.b1 = y.b1) (h2 : x.c2 = y.c2) :
    x = y := by
  cases x
  cases y
  congr

/-- Scoped `AddCommGroup` on `CurveCohomMod R g i`. -/
scoped instance instAddCommGroup (R : Type*) [CommRing R] (g i : ℕ) :
    AddCommGroup (CurveCohomMod R g i) where
  zero := ⟨0, 0, 0, 0, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  add x y := ⟨x.c0 + y.c0, x.a1 + y.a1, x.b1 + y.b1, x.c2 + y.c2,
    fun h ↦ by rw [x.vanish0 h, y.vanish0 h, add_zero],
    fun h ↦ by rw [x.vanish1a h, y.vanish1a h, add_zero],
    fun h ↦ by rw [x.vanish1b h, y.vanish1b h, add_zero],
    fun h ↦ by rw [x.vanish2 h, y.vanish2 h, add_zero]⟩
  neg x := ⟨-x.c0, -x.a1, -x.b1, -x.c2,
    fun h ↦ by rw [x.vanish0 h, neg_zero],
    fun h ↦ by rw [x.vanish1a h, neg_zero],
    fun h ↦ by rw [x.vanish1b h, neg_zero],
    fun h ↦ by rw [x.vanish2 h, neg_zero]⟩
  sub x y := ⟨x.c0 - y.c0, x.a1 - y.a1, x.b1 - y.b1, x.c2 - y.c2,
    fun h ↦ by rw [x.vanish0 h, y.vanish0 h, sub_zero],
    fun h ↦ by rw [x.vanish1a h, y.vanish1a h, sub_zero],
    fun h ↦ by rw [x.vanish1b h, y.vanish1b h, sub_zero],
    fun h ↦ by rw [x.vanish2 h, y.vanish2 h, sub_zero]⟩
  nsmul k x := ⟨k • x.c0, k • x.a1, k • x.b1, k • x.c2,
    fun h ↦ by rw [x.vanish0 h, smul_zero],
    fun h ↦ by rw [x.vanish1a h, smul_zero],
    fun h ↦ by rw [x.vanish1b h, smul_zero],
    fun h ↦ by rw [x.vanish2 h, smul_zero]⟩
  zsmul k x := ⟨k • x.c0, k • x.a1, k • x.b1, k • x.c2,
    fun h ↦ by rw [x.vanish0 h, smul_zero],
    fun h ↦ by rw [x.vanish1a h, smul_zero],
    fun h ↦ by rw [x.vanish1b h, smul_zero],
    fun h ↦ by rw [x.vanish2 h, smul_zero]⟩
  add_assoc x y z := ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero x := ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  nsmul_zero x := ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ k x := ext (succ_nsmul _ k) (succ_nsmul _ k) (succ_nsmul _ k) (succ_nsmul _ k)
  zsmul_zero' x := ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' k x := ext (SubNegMonoid.zsmul_succ' k _) (SubNegMonoid.zsmul_succ' k _)
    (SubNegMonoid.zsmul_succ' k _) (SubNegMonoid.zsmul_succ' k _)
  zsmul_neg' k x := ext (SubNegMonoid.zsmul_neg' k _) (SubNegMonoid.zsmul_neg' k _)
    (SubNegMonoid.zsmul_neg' k _) (SubNegMonoid.zsmul_neg' k _)
  neg_add_cancel x := ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
    (neg_add_cancel _)
  add_comm x y := ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg x y := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    (sub_eq_add_neg _ _)

/-- Scoped `Module R` on `CurveCohomMod R g i`. -/
scoped instance instModule (R : Type*) [CommRing R] (g i : ℕ) :
    Module R (CurveCohomMod R g i) where
  smul a x := ⟨a * x.c0, a • x.a1, a • x.b1, a * x.c2,
    fun h ↦ by rw [x.vanish0 h, mul_zero],
    fun h ↦ by rw [x.vanish1a h, smul_zero],
    fun h ↦ by rw [x.vanish1b h, smul_zero],
    fun h ↦ by rw [x.vanish2 h, mul_zero]⟩
  one_smul x := ext (one_mul _) (one_smul R _) (one_smul R _) (one_mul _)
  mul_smul a b x := ext (mul_assoc _ _ _) (mul_smul _ _ _) (mul_smul _ _ _) (mul_assoc _ _ _)
  smul_zero a := ext (mul_zero a) (smul_zero a) (smul_zero a) (mul_zero a)
  smul_add a x y := ext (mul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _) (mul_add _ _ _)
  add_smul a b x := ext (right_distrib _ _ _) (add_smul _ _ _) (add_smul _ _ _)
    (right_distrib _ _ _)
  zero_smul x := ext (zero_mul _) (zero_smul R _) (zero_smul R _) (zero_mul _)

/-- Degree-`0` equivalence `CurveCohomMod R g 0 ≃ₗ[R] R`. -/
def deg0Equiv (R : Type*) [CommRing R] (g : ℕ) : CurveCohomMod R g 0 ≃ₗ[R] R where
  toFun x := x.c0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := ⟨a, 0, 0, 0, fun h ↦ False.elim (h rfl), fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  left_inv x := ext rfl (x.vanish1a (by decide)).symm (x.vanish1b (by decide)).symm
    (x.vanish2 (by decide)).symm
  right_inv _ := rfl

/-- Degree-`1` equivalence `CurveCohomMod R g 1 ≃ₗ[R] (Fin g → R) × (Fin g → R)`. -/
def deg1Equiv (R : Type*) [CommRing R] (g : ℕ) :
    CurveCohomMod R g 1 ≃ₗ[R] ((Fin g → R) × (Fin g → R)) where
  toFun x := (x.a1, x.b1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨0, p.1, p.2, 0, fun _ ↦ rfl, fun h ↦ False.elim (h rfl),
    fun h ↦ False.elim (h rfl), fun _ ↦ rfl⟩
  left_inv x := ext (x.vanish0 (by decide)).symm rfl rfl (x.vanish2 (by decide)).symm
  right_inv _ := rfl

/-- Degree-`2` equivalence `CurveCohomMod R g 2 ≃ₗ[R] R`. -/
def deg2Equiv (R : Type*) [CommRing R] (g : ℕ) : CurveCohomMod R g 2 ≃ₗ[R] R where
  toFun x := x.c2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := ⟨0, 0, 0, a, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun h ↦ False.elim (h rfl)⟩
  left_inv x := ext (x.vanish0 (by decide)).symm (x.vanish1a (by decide)).symm
    (x.vanish1b (by decide)).symm rfl
  right_inv _ := rfl

/-- Vanishing `Subsingleton (CurveCohomMod R g i)` for `2 < i`. -/
theorem subsingleton_of_gt_two (R : Type*) [CommRing R] {g i : ℕ} (hi : 2 < i) :
    Subsingleton (CurveCohomMod R g i) :=
  ⟨fun x y ↦ ext
    ((x.vanish0 (by omega)).trans (y.vanish0 (by omega)).symm)
    ((x.vanish1a (by omega)).trans (y.vanish1a (by omega)).symm)
    ((x.vanish1b (by omega)).trans (y.vanish1b (by omega)).symm)
    ((x.vanish2 (by omega)).trans (y.vanish2 (by omega)).symm)⟩

end CurveCohomMod

open scoped CurveCohomMod

/-- Graded cup algebra of a smooth projective curve `C` of genus `g`, with symplectic intersection
cup product `∑_s (a_s b'_s - b_s a'_s)` on `H^1 × H^1 → H^2`. -/
def smoothCurveCupAlgebra (R : Type v) [CommRing R] (g : ℕ) :
    GradedCupAlgebra R (CurveCohomMod R g) where
  one := (CurveCohomMod.deg0Equiv R g).symm 1
  cup i j k hk :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            ⟨if k = 0 then x.c0 * y.c0 else 0,
             if k = 1 then x.c0 • y.a1 + y.c0 • x.a1 else 0,
             if k = 1 then x.c0 • y.b1 + y.c0 • x.b1 else 0,
             if k = 2 then
               x.c0 * y.c2 + x.c2 * y.c0 + ∑ s : Fin g, (x.a1 s * y.b1 s - x.b1 s * y.a1 s)
             else 0,
             fun h0 ↦ by simp only [h0, ite_false],
             fun h1 ↦ by simp only [h1, ite_false],
             fun h1 ↦ by simp only [h1, ite_false],
             fun h2 ↦ by simp only [h2, ite_false]⟩
          map_add' := fun y₁ y₂ ↦ by
            apply CurveCohomMod.ext
            · change (if k = 0 then x.c0 * (y₁.c0 + y₂.c0) else 0) =
                (if k = 0 then x.c0 * y₁.c0 else 0) + (if k = 0 then x.c0 * y₂.c0 else 0)
              split_ifs
              · exact mul_add _ _ _
              · exact (add_zero 0).symm
            · change (if k = 1 then x.c0 • (y₁.a1 + y₂.a1) + (y₁.c0 + y₂.c0) • x.a1 else 0) =
                (if k = 1 then x.c0 • y₁.a1 + y₁.c0 • x.a1 else 0) +
                  (if k = 1 then x.c0 • y₂.a1 + y₂.c0 • x.a1 else 0)
              split_ifs
              · ext s
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                ring
              · exact (add_zero 0).symm
            · change (if k = 1 then x.c0 • (y₁.b1 + y₂.b1) + (y₁.c0 + y₂.c0) • x.b1 else 0) =
                (if k = 1 then x.c0 • y₁.b1 + y₁.c0 • x.b1 else 0) +
                  (if k = 1 then x.c0 • y₂.b1 + y₂.c0 • x.b1 else 0)
              split_ifs
              · ext s
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                ring
              · exact (add_zero 0).symm
            · change (if k = 2 then
                  x.c0 * (y₁.c2 + y₂.c2) + x.c2 * (y₁.c0 + y₂.c0) +
                    ∑ s : Fin g, (x.a1 s * (y₁.b1 s + y₂.b1 s) - x.b1 s * (y₁.a1 s + y₂.a1 s))
                else 0) =
                (if k = 2 then
                  x.c0 * y₁.c2 + x.c2 * y₁.c0 +
                    ∑ s : Fin g, (x.a1 s * y₁.b1 s - x.b1 s * y₁.a1 s)
                else 0) +
                  (if k = 2 then
                    x.c0 * y₂.c2 + x.c2 * y₂.c0 +
                      ∑ s : Fin g, (x.a1 s * y₂.b1 s - x.b1 s * y₂.a1 s)
                  else 0)
              split_ifs
              · have hsum :
                    (∑ s : Fin g, (x.a1 s * (y₁.b1 s + y₂.b1 s) - x.b1 s * (y₁.a1 s + y₂.a1 s))) =
                      (∑ s : Fin g, (x.a1 s * y₁.b1 s - x.b1 s * y₁.a1 s)) +
                        ∑ s : Fin g, (x.a1 s * y₂.b1 s - x.b1 s * y₂.a1 s) := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun s _ ↦ ?_
                  ring
                rw [hsum]
                ring
              · exact (add_zero 0).symm
          map_smul' := fun r y ↦ by
            apply CurveCohomMod.ext
            · change (if k = 0 then x.c0 * (r * y.c0) else 0) =
                r * (if k = 0 then x.c0 * y.c0 else 0)
              split_ifs
              · ring
              · exact (mul_zero r).symm
            · change (if k = 1 then x.c0 • (r • y.a1) + (r * y.c0) • x.a1 else 0) =
                r • (if k = 1 then x.c0 • y.a1 + y.c0 • x.a1 else 0)
              split_ifs
              · ext s
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                ring
              · exact (smul_zero r).symm
            · change (if k = 1 then x.c0 • (r • y.b1) + (r * y.c0) • x.b1 else 0) =
                r • (if k = 1 then x.c0 • y.b1 + y.c0 • x.b1 else 0)
              split_ifs
              · ext s
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                ring
              · exact (smul_zero r).symm
            · change (if k = 2 then
                  x.c0 * (r * y.c2) + x.c2 * (r * y.c0) +
                    ∑ s : Fin g, (x.a1 s * (r * y.b1 s) - x.b1 s * (r * y.a1 s))
                else 0) =
                r * (if k = 2 then
                  x.c0 * y.c2 + x.c2 * y.c0 +
                    ∑ s : Fin g, (x.a1 s * y.b1 s - x.b1 s * y.a1 s)
                else 0)
              split_ifs
              · have hsum :
                    (∑ s : Fin g, (x.a1 s * (r * y.b1 s) - x.b1 s * (r * y.a1 s))) =
                      r * ∑ s : Fin g, (x.a1 s * y.b1 s - x.b1 s * y.a1 s) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun s _ ↦ ?_
                  ring
                rw [hsum]
                ring
              · exact (mul_zero r).symm }
      map_add' := fun x₁ x₂ ↦ by
        ext y : 1
        apply CurveCohomMod.ext
        · change (if k = 0 then (x₁.c0 + x₂.c0) * y.c0 else 0) =
            (if k = 0 then x₁.c0 * y.c0 else 0) + (if k = 0 then x₂.c0 * y.c0 else 0)
          split_ifs
          · exact add_mul _ _ _
          · exact (add_zero 0).symm
        · change (if k = 1 then (x₁.c0 + x₂.c0) • y.a1 + y.c0 • (x₁.a1 + x₂.a1) else 0) =
            (if k = 1 then x₁.c0 • y.a1 + y.c0 • x₁.a1 else 0) +
              (if k = 1 then x₂.c0 • y.a1 + y.c0 • x₂.a1 else 0)
          split_ifs
          · ext s
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          · exact (add_zero 0).symm
        · change (if k = 1 then (x₁.c0 + x₂.c0) • y.b1 + y.c0 • (x₁.b1 + x₂.b1) else 0) =
            (if k = 1 then x₁.c0 • y.b1 + y.c0 • x₁.b1 else 0) +
              (if k = 1 then x₂.c0 • y.b1 + y.c0 • x₂.b1 else 0)
          split_ifs
          · ext s
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          · exact (add_zero 0).symm
        · change (if k = 2 then
              (x₁.c0 + x₂.c0) * y.c2 + (x₁.c2 + x₂.c2) * y.c0 +
                ∑ s : Fin g, ((x₁.a1 s + x₂.a1 s) * y.b1 s - (x₁.b1 s + x₂.b1 s) * y.a1 s)
            else 0) =
            (if k = 2 then
              x₁.c0 * y.c2 + x₁.c2 * y.c0 + ∑ s : Fin g, (x₁.a1 s * y.b1 s - x₁.b1 s * y.a1 s)
            else 0) +
              (if k = 2 then
                x₂.c0 * y.c2 + x₂.c2 * y.c0 + ∑ s : Fin g, (x₂.a1 s * y.b1 s - x₂.b1 s * y.a1 s)
              else 0)
          split_ifs
          · have hsum :
                (∑ s : Fin g, ((x₁.a1 s + x₂.a1 s) * y.b1 s - (x₁.b1 s + x₂.b1 s) * y.a1 s)) =
                  (∑ s : Fin g, (x₁.a1 s * y.b1 s - x₁.b1 s * y.a1 s)) +
                    ∑ s : Fin g, (x₂.a1 s * y.b1 s - x₂.b1 s * y.a1 s) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              ring
            rw [hsum]
            ring
          · exact (add_zero 0).symm
      map_smul' := fun r x ↦ by
        ext y : 1
        apply CurveCohomMod.ext
        · change (if k = 0 then (r * x.c0) * y.c0 else 0) =
            r * (if k = 0 then x.c0 * y.c0 else 0)
          split_ifs
          · ring
          · exact (mul_zero r).symm
        · change (if k = 1 then (r * x.c0) • y.a1 + y.c0 • (r • x.a1) else 0) =
            r • (if k = 1 then x.c0 • y.a1 + y.c0 • x.a1 else 0)
          split_ifs
          · ext s
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          · exact (smul_zero r).symm
        · change (if k = 1 then (r * x.c0) • y.b1 + y.c0 • (r • x.b1) else 0) =
            r • (if k = 1 then x.c0 • y.b1 + y.c0 • x.b1 else 0)
          split_ifs
          · ext s
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          · exact (smul_zero r).symm
        · change (if k = 2 then
              (r * x.c0) * y.c2 + (r * x.c2) * y.c0 +
                ∑ s : Fin g, ((r * x.a1 s) * y.b1 s - (r * x.b1 s) * y.a1 s)
            else 0) =
            r * (if k = 2 then
              x.c0 * y.c2 + x.c2 * y.c0 + ∑ s : Fin g, (x.a1 s * y.b1 s - x.b1 s * y.a1 s)
            else 0)
          split_ifs
          · have hsum :
                (∑ s : Fin g, ((r * x.a1 s) * y.b1 s - (r * x.b1 s) * y.a1 s)) =
                  r * ∑ s : Fin g, (x.a1 s * y.b1 s - x.b1 s * y.a1 s) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              ring
            rw [hsum]
            ring
          · exact (mul_zero r).symm }
  one_cup j x := by
    apply CurveCohomMod.ext
    · change (if j = 0 then 1 * x.c0 else 0) = x.c0
      by_cases hj : j = 0
      · simp only [hj, ite_true, one_mul]
      · simp only [hj, ite_false, x.vanish0 hj]
    · change (if j = 1 then (1 : R) • x.a1 + x.c0 • 0 else 0) = x.a1
      by_cases hj : j = 1
      · simp only [hj, ite_true, one_smul, smul_zero, add_zero]
      · simp only [hj, ite_false, x.vanish1a hj]
    · change (if j = 1 then (1 : R) • x.b1 + x.c0 • 0 else 0) = x.b1
      by_cases hj : j = 1
      · simp only [hj, ite_true, one_smul, smul_zero, add_zero]
      · simp only [hj, ite_false, x.vanish1b hj]
    · change (if j = 2 then 1 * x.c2 + 0 * x.c0 +
        ∑ s : Fin g, ((0 : R) * x.b1 s - (0 : R) * x.a1 s) else 0) = x.c2
      by_cases hj : j = 2
      · simp only [hj, ite_true, one_mul, zero_mul, add_zero, sub_self, Finset.sum_const_zero]
      · simp only [hj, ite_false, x.vanish2 hj]
  cup_one i x := by
    apply CurveCohomMod.ext
    · change (if i = 0 then x.c0 * 1 else 0) = x.c0
      by_cases hi : i = 0
      · simp only [hi, ite_true, mul_one]
      · simp only [hi, ite_false, x.vanish0 hi]
    · change (if i = 1 then x.c0 • 0 + (1 : R) • x.a1 else 0) = x.a1
      by_cases hi : i = 1
      · simp only [hi, ite_true, smul_zero, one_smul, zero_add]
      · simp only [hi, ite_false, x.vanish1a hi]
    · change (if i = 1 then x.c0 • 0 + (1 : R) • x.b1 else 0) = x.b1
      by_cases hi : i = 1
      · simp only [hi, ite_true, smul_zero, one_smul, zero_add]
      · simp only [hi, ite_false, x.vanish1b hi]
    · change (if i = 2 then x.c0 * 0 + x.c2 * 1 +
        ∑ s : Fin g, (x.a1 s * (0 : R) - x.b1 s * (0 : R)) else 0) = x.c2
      by_cases hi : i = 2
      · simp only [hi, ite_true, mul_zero, mul_one, zero_add, sub_self, Finset.sum_const_zero,
          add_zero]
      · simp only [hi, ite_false, x.vanish2 hi]
  cup_assoc {i j m ij jm n} h₁ h₂ h₃ h₄ x y z := by
    apply CurveCohomMod.ext
    · change (if n = 0 then (if ij = 0 then x.c0 * y.c0 else 0) * z.c0 else 0) =
        (if n = 0 then x.c0 * (if jm = 0 then y.c0 * z.c0 else 0) else 0)
      by_cases hn0 : n = 0
      · have hij0 : ij = 0 := by omega
        have hjm0 : jm = 0 := by omega
        simp only [hn0, hij0, hjm0, ite_true, mul_assoc]
      · simp only [hn0, ite_false]
    · change (if n = 1 then
          (if ij = 0 then x.c0 * y.c0 else 0) • z.a1 +
            z.c0 • (if ij = 1 then x.c0 • y.a1 + y.c0 • x.a1 else 0)
        else 0) =
        (if n = 1 then
          x.c0 • (if jm = 1 then y.c0 • z.a1 + z.c0 • y.a1 else 0) +
            (if jm = 0 then y.c0 * z.c0 else 0) • x.a1
        else 0)
      by_cases hn1 : n = 1
      · rcases (show (i = 1 ∧ j = 0 ∧ m = 0) ∨ (i = 0 ∧ j = 1 ∧ m = 0) ∨
            (i = 0 ∧ j = 0 ∧ m = 1) by omega) with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩
        · have hij1 : ij = 1 := by omega
          have hjm0 : jm = 0 := by omega
          subst hij1
          subst hjm0
          ext s
          simp only [hn1, ite_true, show (1 : ℕ) ≠ 0 by decide, show (0 : ℕ) ≠ 1 by decide,
            ite_false, x.vanish0 (by decide), y.vanish1a (by decide), z.vanish1a (by decide),
            Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
          ring
        · have hij1 : ij = 1 := by omega
          have hjm1 : jm = 1 := by omega
          subst hij1
          subst hjm1
          ext s
          simp only [hn1, ite_true, show (1 : ℕ) ≠ 0 by decide, ite_false, y.vanish0 (by decide),
            x.vanish1a (by decide), z.vanish1a (by decide), Pi.add_apply, Pi.zero_apply,
            Pi.smul_apply, smul_eq_mul]
          ring
        · have hij0 : ij = 0 := by omega
          have hjm1 : jm = 1 := by omega
          subst hij0
          subst hjm1
          ext s
          simp only [hn1, ite_true, show (1 : ℕ) ≠ 0 by decide, show (0 : ℕ) ≠ 1 by decide,
            ite_false, z.vanish0 (by decide), x.vanish1a (by decide), y.vanish1a (by decide),
            Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
          ring
      · simp only [hn1, ite_false]
    · change (if n = 1 then
          (if ij = 0 then x.c0 * y.c0 else 0) • z.b1 +
            z.c0 • (if ij = 1 then x.c0 • y.b1 + y.c0 • x.b1 else 0)
        else 0) =
        (if n = 1 then
          x.c0 • (if jm = 1 then y.c0 • z.b1 + z.c0 • y.b1 else 0) +
            (if jm = 0 then y.c0 * z.c0 else 0) • x.b1
        else 0)
      by_cases hn1 : n = 1
      · rcases (show (i = 1 ∧ j = 0 ∧ m = 0) ∨ (i = 0 ∧ j = 1 ∧ m = 0) ∨
            (i = 0 ∧ j = 0 ∧ m = 1) by omega) with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩
        · have hij1 : ij = 1 := by omega
          have hjm0 : jm = 0 := by omega
          subst hij1
          subst hjm0
          ext s
          simp only [hn1, ite_true, show (1 : ℕ) ≠ 0 by decide, show (0 : ℕ) ≠ 1 by decide,
            ite_false, x.vanish0 (by decide), y.vanish1b (by decide), z.vanish1b (by decide),
            Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
          ring
        · have hij1 : ij = 1 := by omega
          have hjm1 : jm = 1 := by omega
          subst hij1
          subst hjm1
          ext s
          simp only [hn1, ite_true, show (1 : ℕ) ≠ 0 by decide, ite_false, y.vanish0 (by decide),
            x.vanish1b (by decide), z.vanish1b (by decide), Pi.add_apply, Pi.zero_apply,
            Pi.smul_apply, smul_eq_mul]
          ring
        · have hij0 : ij = 0 := by omega
          have hjm1 : jm = 1 := by omega
          subst hij0
          subst hjm1
          ext s
          simp only [hn1, ite_true, show (1 : ℕ) ≠ 0 by decide, show (0 : ℕ) ≠ 1 by decide,
            ite_false, z.vanish0 (by decide), x.vanish1b (by decide), y.vanish1b (by decide),
            Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
          ring
      · simp only [hn1, ite_false]
    · change (if n = 2 then
          (if ij = 0 then x.c0 * y.c0 else 0) * z.c2 +
            (if ij = 2 then
              x.c0 * y.c2 + x.c2 * y.c0 + ∑ s : Fin g, (x.a1 s * y.b1 s - x.b1 s * y.a1 s)
            else 0) * z.c0 +
            ∑ s : Fin g,
              ((if ij = 1 then x.c0 • y.a1 + y.c0 • x.a1 else 0) s * z.b1 s -
                (if ij = 1 then x.c0 • y.b1 + y.c0 • x.b1 else 0) s * z.a1 s)
        else 0) =
        (if n = 2 then
          x.c0 * (if jm = 2 then
              y.c0 * z.c2 + y.c2 * z.c0 + ∑ s : Fin g, (y.a1 s * z.b1 s - y.b1 s * z.a1 s)
            else 0) +
            x.c2 * (if jm = 0 then y.c0 * z.c0 else 0) +
            ∑ s : Fin g,
              (x.a1 s * (if jm = 1 then y.c0 • z.b1 + z.c0 • y.b1 else 0) s -
                x.b1 s * (if jm = 1 then y.c0 • z.a1 + z.c0 • y.a1 else 0) s)
        else 0)
      by_cases hn2 : n = 2
      · rcases (show (i = 0 ∧ j = 0 ∧ m = 2) ∨ (i = 0 ∧ j = 2 ∧ m = 0) ∨
            (i = 2 ∧ j = 0 ∧ m = 0) ∨ (i = 0 ∧ j = 1 ∧ m = 1) ∨
            (i = 1 ∧ j = 0 ∧ m = 1) ∨ (i = 1 ∧ j = 1 ∧ m = 0) by omega) with
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · have hij0 : ij = 0 := by omega
          have hjm2 : jm = 2 := by omega
          subst hij0
          subst hjm2
          simp only [hn2, ite_true, show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide,
            show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false,
            x.vanish1a (by decide), x.vanish1b (by decide), x.vanish2 (by decide),
            y.vanish1a (by decide), y.vanish1b (by decide), y.vanish2 (by decide),
            z.vanish0 (by decide), z.vanish1a (by decide), z.vanish1b (by decide),
            Pi.zero_apply, zero_mul, mul_zero, sub_self, Finset.sum_const_zero]
          ring
        · have hij2 : ij = 2 := by omega
          have hjm2 : jm = 2 := by omega
          subst hij2
          subst hjm2
          simp only [hn2, ite_true, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            ite_false, x.vanish1a (by decide), x.vanish1b (by decide), x.vanish2 (by decide),
            y.vanish0 (by decide), y.vanish1a (by decide), y.vanish1b (by decide),
            z.vanish1a (by decide), z.vanish1b (by decide), z.vanish2 (by decide),
            Pi.zero_apply, zero_mul, mul_zero, sub_self, Finset.sum_const_zero]
          ring
        · have hij2 : ij = 2 := by omega
          have hjm0 : jm = 0 := by omega
          subst hij2
          subst hjm0
          simp only [hn2, ite_true, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide, ite_false,
            x.vanish0 (by decide), x.vanish1a (by decide), x.vanish1b (by decide),
            y.vanish1a (by decide), y.vanish1b (by decide), y.vanish2 (by decide),
            z.vanish1a (by decide), z.vanish1b (by decide), z.vanish2 (by decide),
            Pi.zero_apply, zero_mul, mul_zero, sub_self, Finset.sum_const_zero]
          ring
        · have hij1 : ij = 1 := by omega
          have hjm2 : jm = 2 := by omega
          subst hij1
          subst hjm2
          simp only [hn2, ite_true, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide,
            show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false,
            x.vanish1a (by decide), x.vanish1b (by decide), x.vanish2 (by decide),
            y.vanish0 (by decide), y.vanish2 (by decide), z.vanish0 (by decide),
            z.vanish2 (by decide), Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
            zero_mul, mul_zero, sub_self, Finset.sum_const_zero, add_zero, zero_add]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          ring
        · have hij1 : ij = 1 := by omega
          have hjm1 : jm = 1 := by omega
          subst hij1
          subst hjm1
          simp only [hn2, ite_true, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide,
            ite_false, x.vanish0 (by decide), x.vanish2 (by decide), y.vanish1a (by decide),
            y.vanish1b (by decide), y.vanish2 (by decide), z.vanish0 (by decide),
            z.vanish2 (by decide), Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
            zero_mul, mul_zero, add_zero, zero_add]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          ring
        · have hij2 : ij = 2 := by omega
          have hjm1 : jm = 1 := by omega
          subst hij2
          subst hjm1
          simp only [hn2, ite_true, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ite_false,
            x.vanish0 (by decide), x.vanish2 (by decide), y.vanish0 (by decide),
            y.vanish2 (by decide), z.vanish1a (by decide), z.vanish1b (by decide),
            z.vanish2 (by decide), Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
            zero_mul, mul_zero, sub_self, Finset.sum_const_zero, add_zero, zero_add]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          ring
      · simp only [hn2, ite_false]
  cup_comm {i j k} h₁ h₂ x y := by
    apply CurveCohomMod.ext
    · change (if k = 0 then x.c0 * y.c0 else 0) =
        koszulSign i j • (if k = 0 then y.c0 * x.c0 else 0)
      by_cases hk0 : k = 0
      · have hi0 : i = 0 := by omega
        subst hi0
        simp only [hk0, ite_true, koszulSign_zero_left, one_zsmul, mul_comm]
      · simp only [hk0, ite_false, smul_zero]
    · change (if k = 1 then x.c0 • y.a1 + y.c0 • x.a1 else 0) =
        koszulSign i j • (if k = 1 then y.c0 • x.a1 + x.c0 • y.a1 else 0)
      by_cases hk1 : k = 1
      · rcases (show i = 0 ∨ j = 0 by omega) with rfl | rfl
        · simp only [hk1, ite_true, koszulSign_zero_left, one_zsmul, add_comm]
        · simp only [hk1, ite_true, koszulSign_zero_right, one_zsmul, add_comm]
      · simp only [hk1, ite_false, smul_zero]
    · change (if k = 1 then x.c0 • y.b1 + y.c0 • x.b1 else 0) =
        koszulSign i j • (if k = 1 then y.c0 • x.b1 + x.c0 • y.b1 else 0)
      by_cases hk1 : k = 1
      · rcases (show i = 0 ∨ j = 0 by omega) with rfl | rfl
        · simp only [hk1, ite_true, koszulSign_zero_left, one_zsmul, add_comm]
        · simp only [hk1, ite_true, koszulSign_zero_right, one_zsmul, add_comm]
      · simp only [hk1, ite_false, smul_zero]
    · change (if k = 2 then
          x.c0 * y.c2 + x.c2 * y.c0 + ∑ s : Fin g, (x.a1 s * y.b1 s - x.b1 s * y.a1 s)
        else 0) =
        koszulSign i j • (if k = 2 then
          y.c0 * x.c2 + y.c2 * x.c0 + ∑ s : Fin g, (y.a1 s * x.b1 s - y.b1 s * x.a1 s)
        else 0)
      by_cases hk2 : k = 2
      · rcases (show (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 1) by omega) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [hk2, ite_true, koszulSign_zero_left, one_zsmul,
            x.vanish1a (by decide), x.vanish1b (by decide),
            y.vanish1a (by decide), y.vanish1b (by decide),
            Pi.zero_apply, zero_mul, sub_self, Finset.sum_const_zero, add_zero]
          ring
        · simp only [hk2, ite_true, koszulSign_zero_right, one_zsmul,
            x.vanish1a (by decide), x.vanish1b (by decide),
            y.vanish1a (by decide), y.vanish1b (by decide),
            Pi.zero_apply, zero_mul, sub_self, Finset.sum_const_zero, add_zero]
          ring
        · simp only [hk2, ite_true, koszulSign_one_one, neg_one_zsmul,
            x.vanish0 (by decide), x.vanish2 (by decide),
            y.vanish0 (by decide), y.vanish2 (by decide),
            mul_zero, add_zero, zero_add]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          ring
      · simp only [hk2, ite_false, smul_zero]

/-- Matlis reflexivity of `CurveCohomMod (ZMod (ℓ ^ n)) g i` for `[NeZero ℓ]`. -/
theorem isMatlisReflexive_curveCohomMod (ℓ n : ℕ) [NeZero ℓ] (g i : ℕ) :
    IsMatlisReflexive (ℓ ^ n) (CurveCohomMod (ZMod (ℓ ^ n)) g i) := by
  have hne : NeZero (ℓ ^ n) := inferInstance
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 2 < i by omega) with rfl | rfl | rfl | hi
  · exact isMatlisReflexive_of_linearEquiv (CurveCohomMod.deg0Equiv (ZMod (ℓ ^ n)) g).symm
  · exact isMatlisReflexive_of_linearEquiv (CurveCohomMod.deg1Equiv (ZMod (ℓ ^ n)) g).symm
  · exact isMatlisReflexive_of_linearEquiv (CurveCohomMod.deg2Equiv (ZMod (ℓ ^ n)) g).symm
  · have hsub := CurveCohomMod.subsingleton_of_gt_two (ZMod (ℓ ^ n)) (g := g) hi
    exact isMatlisReflexive_of_subsingleton (ℓ ^ n) _

/-- **Ground Realization 2 (`C` of genus `g`)**: Poincaré cup-trace pairing of a smooth projective
curve of arbitrary genus `g ≥ 0` (`d = 1`) over `ZMod (ℓ ^ n)`. -/
def smoothCurvePoincare (ℓ n : ℕ) [NeZero ℓ] (g : ℕ) :
    PoincareTracePairing ℓ n 1
      (CurveCohomMod (ZMod (ℓ ^ n)) g) (CurveCohomMod (ZMod (ℓ ^ n)) g) where
  alg := smoothCurveCupAlgebra (ZMod (ℓ ^ n)) g
  cmod := (smoothCurveCupAlgebra (ZMod (ℓ ^ n)) g).toCompactCupModule
  refl_ord i := isMatlisReflexive_curveCohomMod ℓ n g i
  refl_comp i := isMatlisReflexive_curveCohomMod ℓ n g i
  vanish_ord i hi := CurveCohomMod.subsingleton_of_gt_two (ZMod (ℓ ^ n)) hi
  vanish_comp i hi := CurveCohomMod.subsingleton_of_gt_two (ZMod (ℓ ^ n)) hi
  traceForm := { traceEquiv := CurveCohomMod.deg2Equiv (ZMod (ℓ ^ n)) g }
  nondeg_left {i j} h x hx := by
    rcases (show (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 1) by omega) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · apply (CurveCohomMod.deg0Equiv (ZMod (ℓ ^ n)) g).injective
      have hy := hx ((CurveCohomMod.deg2Equiv (ZMod (ℓ ^ n)) g).symm 1)
      change x.c0 * 1 + x.c2 * 0 +
        ∑ s : Fin g, (x.a1 s * 0 - x.b1 s * 0) = 0 at hy
      simp only [mul_one, mul_zero, add_zero, sub_self, Finset.sum_const_zero] at hy
      exact hy
    · apply (CurveCohomMod.deg2Equiv (ZMod (ℓ ^ n)) g).injective
      have hy := hx ((CurveCohomMod.deg0Equiv (ZMod (ℓ ^ n)) g).symm 1)
      change x.c0 * 0 + x.c2 * 1 +
        ∑ s : Fin g, (x.a1 s * 0 - x.b1 s * 0) = 0 at hy
      simp only [mul_one, mul_zero, zero_add, add_zero, sub_self, Finset.sum_const_zero] at hy
      exact hy
    · apply (CurveCohomMod.deg1Equiv (ZMod (ℓ ^ n)) g).injective
      ext s
      · classical
        let eB : Fin g → ZMod (ℓ ^ n) := Pi.single s 1
        let yB := (CurveCohomMod.deg1Equiv (ZMod (ℓ ^ n)) g).symm (0, eB)
        have hy := hx yB
        change x.c0 * 0 + x.c2 * 0 +
          ∑ t : Fin g, (x.a1 t * eB t - x.b1 t * 0) = 0 at hy
        dsimp only [eB] at hy
        simp only [mul_zero, add_zero, zero_add, sub_zero] at hy
        rw [Fintype.sum_eq_single s (fun t ht ↦ by rw [Pi.single_eq_of_ne ht, mul_zero])] at hy
        rw [Pi.single_eq_same, mul_one] at hy
        exact hy
      · classical
        let eA : Fin g → ZMod (ℓ ^ n) := Pi.single s 1
        let yA := (CurveCohomMod.deg1Equiv (ZMod (ℓ ^ n)) g).symm (eA, 0)
        have hy := hx yA
        change x.c0 * 0 + x.c2 * 0 +
          ∑ t : Fin g, (x.a1 t * 0 - x.b1 t * eA t) = 0 at hy
        dsimp only [eA] at hy
        simp only [mul_zero, add_zero, zero_add, zero_sub] at hy
        rw [Fintype.sum_eq_single s (fun t ht ↦ by rw [Pi.single_eq_of_ne ht, mul_zero, neg_zero])]
          at hy
        rw [Pi.single_eq_same, mul_one, neg_eq_zero] at hy
        exact hy
  nondeg_right {i j} h y hy := by
    rcases (show (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 1) by omega) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · apply (CurveCohomMod.deg2Equiv (ZMod (ℓ ^ n)) g).injective
      have hx := hy ((CurveCohomMod.deg0Equiv (ZMod (ℓ ^ n)) g).symm 1)
      change 1 * y.c2 + 0 * y.c0 +
        ∑ s : Fin g, (0 * y.b1 s - 0 * y.a1 s) = 0 at hx
      simp only [one_mul, zero_mul, add_zero, sub_self, Finset.sum_const_zero] at hx
      exact hx
    · apply (CurveCohomMod.deg0Equiv (ZMod (ℓ ^ n)) g).injective
      have hx := hy ((CurveCohomMod.deg2Equiv (ZMod (ℓ ^ n)) g).symm 1)
      change 0 * y.c2 + 1 * y.c0 +
        ∑ s : Fin g, (0 * y.b1 s - 0 * y.a1 s) = 0 at hx
      simp only [one_mul, zero_mul, zero_add, add_zero, sub_self, Finset.sum_const_zero] at hx
      exact hx
    · apply (CurveCohomMod.deg1Equiv (ZMod (ℓ ^ n)) g).injective
      ext s
      · classical
        let eB : Fin g → ZMod (ℓ ^ n) := Pi.single s 1
        let xB := (CurveCohomMod.deg1Equiv (ZMod (ℓ ^ n)) g).symm (0, eB)
        have hx := hy xB
        change 0 * y.c2 + 0 * y.c0 +
          ∑ t : Fin g, (0 * y.b1 t - eB t * y.a1 t) = 0 at hx
        dsimp only [eB] at hx
        simp only [zero_mul, add_zero, zero_add, zero_sub] at hx
        rw [Fintype.sum_eq_single s (fun t ht ↦ by rw [Pi.single_eq_of_ne ht, zero_mul, neg_zero])]
          at hx
        rw [Pi.single_eq_same, one_mul, neg_eq_zero] at hx
        exact hx
      · classical
        let eA : Fin g → ZMod (ℓ ^ n) := Pi.single s 1
        let xA := (CurveCohomMod.deg1Equiv (ZMod (ℓ ^ n)) g).symm (eA, 0)
        have hx := hy xA
        change 0 * y.c2 + 0 * y.c0 +
          ∑ t : Fin g, (eA t * y.b1 t - 0 * y.a1 t) = 0 at hx
        dsimp only [eA] at hx
        simp only [zero_mul, add_zero, zero_add, sub_zero] at hx
        rw [Fintype.sum_eq_single s (fun t ht ↦ by rw [Pi.single_eq_of_ne ht, zero_mul])] at hx
        rw [Pi.single_eq_same, one_mul] at hx
        exact hx

/-- **Ground Realization 3 (`Spec k`, `d = 0`)**: zero-dimensional smooth point Poincaré pairing
over `ZMod (ℓ ^ n)`. -/
def finiteEtaleSchemePoincare (ℓ n : ℕ) [NeZero ℓ] :
    PoincareTracePairing ℓ n 0
      (FiniteEtaleCohomMod (ZMod (ℓ ^ n)) 1) (FiniteEtaleCohomMod (ZMod (ℓ ^ n)) 1) where
  alg := finiteEtaleCupAlgebra (ZMod (ℓ ^ n)) 1
  cmod := finiteEtaleCompactModule (ZMod (ℓ ^ n)) 1
  refl_ord i := by
    have hne : NeZero (ℓ ^ n) := inferInstance
    by_cases hi : i = 0
    · subst hi
      exact isMatlisReflexive_of_linearEquiv
        (FiniteEtaleCohomMod.degZeroEquiv (ZMod (ℓ ^ n)) 1).symm
    · have hsub : Subsingleton (FiniteEtaleCohomMod (ZMod (ℓ ^ n)) 1 i) :=
        ⟨fun x y ↦ FiniteEtaleCohomMod.ext ((x.vanish hi).trans (y.vanish hi).symm)⟩
      exact isMatlisReflexive_of_subsingleton (ℓ ^ n) _
  refl_comp i := by
    have hne : NeZero (ℓ ^ n) := inferInstance
    by_cases hi : i = 0
    · subst hi
      exact isMatlisReflexive_of_linearEquiv
        (FiniteEtaleCohomMod.degZeroEquiv (ZMod (ℓ ^ n)) 1).symm
    · have hsub : Subsingleton (FiniteEtaleCohomMod (ZMod (ℓ ^ n)) 1 i) :=
        ⟨fun x y ↦ FiniteEtaleCohomMod.ext ((x.vanish hi).trans (y.vanish hi).symm)⟩
      exact isMatlisReflexive_of_subsingleton (ℓ ^ n) _
  vanish_ord i hi := ⟨fun x y ↦ FiniteEtaleCohomMod.ext
    ((x.vanish (by omega)).trans (y.vanish (by omega)).symm)⟩
  vanish_comp i hi := ⟨fun x y ↦ FiniteEtaleCohomMod.ext
    ((x.vanish (by omega)).trans (y.vanish (by omega)).symm)⟩
  traceForm := pointTraceForm (ZMod (ℓ ^ n))
  nondeg_left {i j} h x hx := by
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi
    subst hj
    apply FiniteEtaleCohomMod.ext
    ext ⟨s, hs⟩
    have hs0 : s = 0 := by omega
    subst hs0
    have hy := hx (finiteEtaleCupAlgebra (ZMod (ℓ ^ n)) 1).one
    change x.vec 0 * 1 = 0 at hy
    rw [mul_one] at hy
    exact hy
  nondeg_right {i j} h y hy := by
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi
    subst hj
    apply FiniteEtaleCohomMod.ext
    ext ⟨s, hs⟩
    have hs0 : s = 0 := by omega
    subst hs0
    have hx := hy (finiteEtaleCupAlgebra (ZMod (ℓ ^ n)) 1).one
    change 1 * y.vec 0 = 0 at hx
    rw [one_mul] at hx
    exact hx

/-- Ground realization 1 for `FiniteEtaleCoverHom`: identity degree-`1` étale cover `X → X`. -/
def idFiniteEtaleCoverHom {ℓ n d : ℕ}
    {H : ℕ → Type v} [∀ i, AddCommGroup (H i)] [∀ i, Module (ZMod (ℓ ^ n)) (H i)]
    {Hc : ℕ → Type w} [∀ i, AddCommGroup (Hc i)] [∀ i, Module (ZMod (ℓ ^ n)) (Hc i)]
    (P : PoincareTracePairing ℓ n d H Hc) :
    FiniteEtaleCoverHom P P 1 where
  pullbackOrd _ := LinearMap.id
  pullbackComp _ := LinearMap.id
  pullback_cupLeft _ _ _ := rfl
  pullback_cotrace := by
    rw [Nat.cast_one, one_smul]
    rfl

/-- Ground realization 2 for `FiniteEtaleCoverHom`: multiplication-by-`m` degree-`m` cover on
`ℙ^1` (`[X : Y] ↦ [X^m : Y^m]`). -/
def structureMapFiniteEtaleCoverHom (ℓ n : ℕ) [NeZero ℓ] (m : ℕ) :
    FiniteEtaleCoverHom (projectiveSpacePoincare ℓ n 1) (projectiveSpacePoincare ℓ n 1) m where
  pullbackOrd := (projectiveLinePowerProperHom (ZMod (ℓ ^ n)) m).pullback
  pullbackComp := (projectiveLinePowerProperHom (ZMod (ℓ ^ n)) m).pullback
  pullback_cupLeft h x z := (projectiveLinePowerProperHom (ZMod (ℓ ^ n)) m).pullback_cup h x z
  pullback_cotrace := by
    apply ProjCohomMod.ext
    change (if (2 : ℕ) = 0 then (1 : ZMod (ℓ ^ n)) else if (2 : ℕ) = 2 then (m : ZMod (ℓ ^ n)) * 1
      else 0) = (m : ZMod (ℓ ^ n)) * 1
    simp only [show (2 : ℕ) ≠ 0 by decide, ite_false, ite_true]

/-- Ground realization 3 for `FiniteEtaleCoverHom`: identity degree-`1` étale cover on a smooth
projective curve `C` of genus `g` (`smoothCurvePoincare ℓ n g`). -/
def smoothCurveIdFiniteEtaleCoverHom (ℓ n : ℕ) [NeZero ℓ] (g : ℕ) :
    FiniteEtaleCoverHom (smoothCurvePoincare ℓ n g) (smoothCurvePoincare ℓ n g) 1 :=
  idFiniteEtaleCoverHom (smoothCurvePoincare ℓ n g)

/-! ### 4. Symplectic Witness and Hypothesis-Sharpness Counterexamples -/

/-- Non-degeneracy and symplectic skew-symmetry witness on `smoothCurvePoincare 2 2 1` (elliptic
curve `g = 1` over `ℤ/4ℤ`): `Nat.card H^1 = 16` and there exist `α, β ∈ H^1` with
`⟨α, β⟩ = 1 ≠ 0` and `⟨β, α⟩ = -1 ≠ ⟨α, β⟩`. -/
theorem smoothCurvePoincare_symplectic_witness :
    Nat.card (CurveCohomMod (ZMod (2 ^ 2)) 1 1) = 16 ∧
      ∃ (α β : CurveCohomMod (ZMod (2 ^ 2)) 1 1),
        (smoothCurvePoincare 2 2 1).eval (rfl : 1 + 1 = 2 * 1) α β = 1 ∧
        (smoothCurvePoincare 2 2 1).eval (rfl : 1 + 1 = 2 * 1) β α = -1 ∧
        (smoothCurvePoincare 2 2 1).eval (rfl : 1 + 1 = 2 * 1) α β ≠
          (smoothCurvePoincare 2 2 1).eval (rfl : 1 + 1 = 2 * 1) β α := by
  refine ⟨?_, ?_⟩
  · rw [Nat.card_congr (CurveCohomMod.deg1Equiv (ZMod (2 ^ 2)) 1).toEquiv]
    rw [Nat.card_prod, Nat.card_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.card_zmod]
    decide
  · let α := (CurveCohomMod.deg1Equiv (ZMod (2 ^ 2)) 1).symm (fun _ ↦ 1, fun _ ↦ 0)
    let β := (CurveCohomMod.deg1Equiv (ZMod (2 ^ 2)) 1).symm (fun _ ↦ 0, fun _ ↦ 1)
    refine ⟨α, β, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide

/-- **Sharpness 1 (`𝔸^1` without compact support)**: for `1 < ℓ ^ n`, ordinary cohomology of the
affine line `𝔸^1` (`H^0 = ZMod (ℓ ^ n)`, `H^2 = PUnit`) admits NO two-sided nondegenerate
`ZMod (ℓ ^ n)`-bilinear pairing `H^0 × H^2 → ZMod (ℓ ^ n)`. -/
theorem affineLine_no_ordinary_poincare_duality {ℓ n : ℕ} [NeZero ℓ] (hcard : 1 < ℓ ^ n)
    (B : ZMod (ℓ ^ n) →ₗ[ZMod (ℓ ^ n)] PUnit →ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n))
    (hLeft : ∀ x : ZMod (ℓ ^ n), (∀ y : PUnit, B x y = 0) → x = 0)
    (hRight : ∀ y : PUnit, (∀ x : ZMod (ℓ ^ n), B x y = 0) → y = 0) :
    False := by
  have hne : NeZero (ℓ ^ n) := inferInstance
  have hceq := card_eq_of_nondegenerate_pairing B hLeft hRight
  rw [Nat.card_zmod, Nat.card_unique] at hceq
  omega

/-- **Sharpness 2 (Singular reducible nodal curve `L₁ ∪_P L₂`)**: for `1 < ℓ ^ n`, a connected
reducible curve with two irreducible components (`H^0 = ZMod (ℓ ^ n)`, `H^2 = ZMod (ℓ ^ n) ×
ZMod (ℓ ^ n)`) admits NO two-sided nondegenerate `ZMod (ℓ ^ n)`-bilinear pairing `H^0 × H^2 →
ZMod (ℓ ^ n)`. -/
theorem singularNodalCurve_no_poincare_duality {ℓ n : ℕ} [NeZero ℓ] (hcard : 1 < ℓ ^ n)
    (B : ZMod (ℓ ^ n) →ₗ[ZMod (ℓ ^ n)]
      (ZMod (ℓ ^ n) × ZMod (ℓ ^ n)) →ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n))
    (hLeft : ∀ x : ZMod (ℓ ^ n), (∀ y : ZMod (ℓ ^ n) × ZMod (ℓ ^ n), B x y = 0) → x = 0)
    (hRight : ∀ y : ZMod (ℓ ^ n) × ZMod (ℓ ^ n), (∀ x : ZMod (ℓ ^ n), B x y = 0) → y = 0) :
    False := by
  have hne : NeZero (ℓ ^ n) := inferInstance
  have hceq := card_eq_of_nondegenerate_pairing B hLeft hRight
  rw [Nat.card_zmod, Nat.card_prod, Nat.card_zmod] at hceq
  have hmul : ℓ ^ n * 1 < ℓ ^ n * ℓ ^ n :=
    Nat.mul_lt_mul_of_pos_left hcard (by omega)
  omega

/-- **Sharpness 3 (Non-invertible characteristic `p = ℓ = 2` on `Spec(𝔽₂(t))`)**: when `ℓ = 2` is
not invertible on the base scheme `Spec(𝔽₂(t))`, the Kummer power map `(-)^2 : 𝔾_m → 𝔾_m` is not
étale-locally surjective and the Kummer short complex fails to be short exact, obstructing the
étale Kummer identification of `Λ_1(1)` with `μ_p`. -/
theorem charP_kummer_failure_witness :
    ¬ CategoryTheory.Sheaf.IsLocallySurjective
        ((AlgebraicGeometry.Spec (.of (RatFunc (ZMod 2)))).smallEtalePowHom 2) ∧
      ¬ ((AlgebraicGeometry.Spec (.of (RatFunc (ZMod 2)))).smallEtaleKummerShortComplex
          2).ShortExact :=
  ⟨AlgebraicGeometry.Scheme.not_isLocallySurjective_smallEtalePowHom_two_ratFunc_zmod2,
   AlgebraicGeometry.Scheme.not_shortExact_smallEtaleKummerShortComplex_two_ratFunc_zmod2⟩

end AlgebraicGeometry.EtaleCohomology
