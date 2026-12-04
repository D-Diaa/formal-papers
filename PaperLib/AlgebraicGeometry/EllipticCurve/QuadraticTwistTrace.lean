module

public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.WorkedExamples
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Zeta
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic

import Mathlib.Algebra.Polynomial.SpecificDegree
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Fixed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Trace

/-!
# Quadratic Twists over Finite Fields: Trace Negation, Point Counts, and Zeta Identities

Let $K$ be a field and let $E$ be an elliptic Weierstrass curve over $K$. For any parameters
$(t, n) \in K \times K$ with nonzero discriminant $t^2 - 4n \ne 0$, `E.quadraticTwistOf t n` is the
explicit quadratic twist of $E$ by $(t, n)$, and for any separable quadratic field extension $L/K$,
`E.quadraticTwist L` is the quadratic twist $E^L$ of $E$ by $L/K$.

This module develops the arithmetic of quadratic twists uniformly across **all** prime
characteristics—including Artin–Schreier quadratic twists in characteristic $2$ and curves with
special modular invariants $j(E) \in \{0, 1728\}$:

1. **Invariance of supersingularity and ordinarity**: over any field $K$ and for every $p \in
   \mathbb{N}$, twisting an elliptic Weierstrass curve $E$ either by a separable quadratic field
   extension $L/K$ (`isSupersingular_quadraticTwist_iff`, `isOrdinary_quadraticTwist_iff`) or by
   explicit parameters $(t, n)$ with $t^2 - 4n \ne 0$ (`isSupersingular_quadraticTwistOf_iff`,
   `isOrdinary_quadraticTwistOf_iff`) preserves supersingularity and ordinarity at $p$.
2. **Frobenius trace negation and point-count complementarity**: over any finite field $F$ of
   cardinality $q = |F|$, twisting $E$ by a separable quadratic extension $L/F$ satisfies
   $\mathrm{pointCount}(E^L) = q + 1 + a_q(E)$,
   $\mathrm{pointCount}(E^L) + \mathrm{pointCount}(E) = 2(q + 1)$, and $a_q(E^L) = -a_q(E)$
   (`pointCount_quadraticTwist_eq_add_frobeniusTrace`, `pointCount_quadraticTwist_add_pointCount`,
   `frobeniusTrace_quadraticTwist`), established geometrically via anti-equivariance of the
   point-group isomorphism $E^L(\Omega) \xrightarrow{\sim} E(\Omega)$ over $\Omega = \overline{L}$
   and the separable Frobenius pencil $\pi_q + \mathrm{id}$ of degree $q + 1 + a_q(E)$. For an
   explicit parameter twist $E_{t,n}$ with $t^2 - 4n \ne 0$, the Frobenius trace is $a_q(E)$ when
   $X^2 - t X + n$ has a root in $F$ and $-a_q(E)$ when it has no root in $F$.
3. **Alternating Frobenius power traces and finite-extension parity dichotomy**: the Frobenius power
   traces alternate via $t_n(E^L) = (-1)^n t_n(E)$ (`frobeniusPowTrace_quadraticTwist`), so over any
   finite extension $M/F$ of degree $n = [M : F]$ the base-changed twist $E^L_M$ has equal Frobenius
   trace and point count when $n$ is even (in particular over $L$ itself, where both have trace
   $a_q(E)^2 - 2 q$) and opposite Frobenius trace with complementary point counts summing to
   $2(q^n + 1)$ when $n$ is odd.
4. **Rational and power-series zeta-function twist identities**: in $\mathbb{Q}(T)$, the rational
   zeta function of $E^L$ flips the linear trace sign (`zetaRatFunc_quadraticTwist`), and in
   $\mathbb{Q}[\![T]\!]$ the polynomial-cleared product of $Z(E/F, T)$ and $Z(E^L/F, T)$ factors as
   $1 - a_{q^2}(E_L) T^2 + q^2 T^4$ (`zetaFunction_mul_zetaFunction_quadraticTwist`), hence squares
   to $Z(E_L/L, T^2)$ after clearing $(1 - T^2)(1 - q^2 T^2)$.
5. **Finite-field witnesses across characteristics $2$, $3$, and $5$**: concrete ordinary and
   supersingular witnesses over $\mathbb{F}_2$ (`charTwoOrdinaryCurve` twisted by $\mathbb{F}_4$),
   $\mathbb{F}_5$ (`TauCeti.WorkedExamples.curveX3AddX` twisted by $\mathbb{F}_{25}$), and
   $\mathbb{F}_3$ (`TauCeti.CurveX3SubX.curve (ZMod 3)` twisted by $\mathbb{F}_9$).

## Main declarations

* `GaloisField.instIsQuadraticExtensionTwo`: `GaloisField p 2` is a quadratic extension of `ZMod p`
  for every prime `p`.
* `WeierstrassCurve.isSupersingular_quadraticTwist_iff`,
  `WeierstrassCurve.isOrdinary_quadraticTwist_iff`,
  `WeierstrassCurve.isSupersingular_quadraticTwistOf_iff`,
  `WeierstrassCurve.isOrdinary_quadraticTwistOf_iff`: invariance of supersingularity and ordinarity
  under extension and explicit-parameter quadratic twists over any field.
* `WeierstrassCurve.pointCount_quadraticTwist_eq_add_frobeniusTrace`,
  `WeierstrassCurve.pointCount_quadraticTwist_add_pointCount`,
  `WeierstrassCurve.frobeniusTrace_quadraticTwist`: projective point-count complementarity and
  Frobenius trace negation for `E.quadraticTwist L` over any finite field.
* `WeierstrassCurve.frobeniusTrace_quadraticTwistOf_of_exists_isRoot`,
  `WeierstrassCurve.pointCount_quadraticTwistOf_of_exists_isRoot`,
  `WeierstrassCurve.frobeniusTrace_quadraticTwistOf_of_not_exists_isRoot`,
  `WeierstrassCurve.pointCount_quadraticTwistOf_eq_add_frobeniusTrace_of_not_exists_isRoot`,
  `WeierstrassCurve.pointCount_quadraticTwistOf_add_pointCount_of_not_exists_isRoot`: split versus
  nonsplit dichotomy for `E.quadraticTwistOf t n` over a finite field.
* `WeierstrassCurve.frobeniusPowTrace_quadraticTwist`: alternating Frobenius power-trace formula
  `t_n(E^L) = (-1)^n t_n(E)`.
* `WeierstrassCurve.frobeniusTrace_baseChange_quadraticTwist`,
  `WeierstrassCurve.frobeniusTrace_baseChange_quadraticTwist_of_even`,
  `WeierstrassCurve.pointCount_baseChange_quadraticTwist_of_even`,
  `WeierstrassCurve.frobeniusTrace_baseChange_quadraticTwist_of_odd`,
  `WeierstrassCurve.pointCount_baseChange_quadraticTwist_add_of_odd`,
  `WeierstrassCurve.pointCount_baseChange_self_quadraticTwist`,
  `WeierstrassCurve.frobeniusTrace_baseChange_self_quadraticTwist`: finite-extension parity
  dichotomy and splitting-extension specialization.
* `WeierstrassCurve.zetaRatFunc_quadraticTwist`,
  `WeierstrassCurve.zetaFunction_quadraticTwist_mul_one_sub_X_mul_one_sub_C_mul_X`,
  `WeierstrassCurve.zetaFunction_quadraticTwist_eq_mul_inv`,
  `WeierstrassCurve.zetaFunction_mul_zetaFunction_quadraticTwist`: rational and formal power-series
  zeta identities for quadratic twists.
* `WeierstrassCurve.charTwoOrdinaryCurve`: the ordinary characteristic-$2$ elliptic curve
  $W_0 : y^2 + x y = x^3 + 1$ over $\mathbb{F}_2$, together with its Artin–Schreier twist by
  $\mathbb{F}_4$ and odd-characteristic ordinary and supersingular witnesses over $\mathbb{F}_5$ and
  $\mathbb{F}_3$.
-/

public section

open Polynomial TauCeti TauCeti.Isogeny WeierstrassCurve.Affine

namespace GaloisField

/-- For every prime `p`, the degree-two Galois field `GaloisField p 2` is a quadratic extension of
its prime field `ZMod p`. -/
instance instIsQuadraticExtensionTwo (p : ℕ) [Fact p.Prime] :
    Algebra.IsQuadraticExtension (ZMod p) (GaloisField p 2) where
  finrank_eq_two' := GaloisField.finrank p two_ne_zero

end GaloisField

namespace WeierstrassCurve

/-! ### Split versus nonsplit structural dichotomy for explicit-parameter quadratic twists -/

section ExplicitTwistDichotomy

universe u

variable {K : Type u} [Field K] (E : WeierstrassCurve K)

/-- If the monic quadratic polynomial $X^2 - t X + n \in K[X]$ has nonzero discriminant
$t^2 - 4n \ne 0$ and a root in $K$, then the explicit quadratic twist `E.quadraticTwistOf t n` is
isomorphic to `E` over `K` via an admissible change of variables. -/
private theorem exists_smul_eq_quadraticTwistOf_of_exists_isRoot {t n : K}
    (hD : t ^ 2 - 4 * n ≠ 0) (hroot : ∃ r : K, (X ^ 2 - C t * X + C n).IsRoot r) :
    ∃ C : VariableChange K, C • E = E.quadraticTwistOf t n := by
  obtain ⟨r, hr⟩ := hroot
  have hr_eq : r ^ 2 - t * r + n = 0 := by
    simpa only [IsRoot.def, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C] using hr
  have hmul : r * (t - r) = n := by linear_combination -hr_eq
  have hdiff : (t - r - r) ^ 2 = t ^ 2 - 4 * n := by linear_combination 4 * hr_eq
  have hrs : IsUnit (t - r - r) :=
    isUnit_iff_ne_zero.mpr fun h0 ↦ hD (by rw [← hdiff, h0, sq, mul_zero])
  obtain ⟨C, hC⟩ := E.exists_smul_eq_quadraticTwistOf_add_mul r (t - r) hrs
  rw [add_sub_cancel, hmul] at hC
  exact ⟨C, hC⟩

/-- If the monic quadratic polynomial $X^2 - t X + n \in K[X]$ has nonzero discriminant
$t^2 - 4n \ne 0$ and no root in $K$, then $L = K[X]/(X^2 - t X + n)$ is a separable quadratic field
extension of $K$ such that `E.quadraticTwist L` differs from `E.quadraticTwistOf t n` by an
admissible change of variables over `K`. -/
private theorem exists_quadraticTwist_smul_eq_quadraticTwistOf_of_not_exists_isRoot {t n : K}
    (hD : t ^ 2 - 4 * n ≠ 0) (hroot : ¬ ∃ r : K, (X ^ 2 - C t * X + C n).IsRoot r) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Algebra.IsQuadraticExtension K L)
      (_ : Algebra.IsSeparable K L) (C : VariableChange K),
      C • E.quadraticTwist L = E.quadraticTwistOf t n := by
  push Not at hroot
  set f : K[X] := X ^ 2 - C t * X + C n
  have hf_eq : f = X ^ 2 + C (-t) * X + C n := by simp [f, sub_eq_add_neg]
  have hf_monic : f.Monic := by rw [hf_eq]; monicity!
  have hf_deg : f.natDegree = 2 := by rw [hf_eq]; compute_degree!
  have hirr : Irreducible f :=
    irreducible_of_degree_le_three_of_not_isRoot (by rw [hf_deg]; decide) hroot
  have : Fact (Irreducible f) := ⟨hirr⟩
  let pb := AdjoinRoot.powerBasis hf_monic.ne_zero
  have hmin : minpoly K (AdjoinRoot.root f) = f :=
    AdjoinRoot.minpoly_powerBasis_gen_of_monic hf_monic
  have : Algebra.IsQuadraticExtension K (AdjoinRoot f) :=
    { finrank_eq_two' := by rw [pb.finrank, AdjoinRoot.powerBasis_dim, hf_deg] }
  have hθ : AdjoinRoot.root f ∉ Set.range (algebraMap K (AdjoinRoot f)) := by
    rintro ⟨c, hc⟩
    refine hroot c ((map_eq_zero_iff _ (algebraMap K (AdjoinRoot f)).injective).mp ?_)
    rw [← aeval_algebraMap_apply_eq_algebraMap_eval, hc, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hsep : IsSeparable K (AdjoinRoot.root f) := by
    have hdisc : IsUnit (discrim 1 (-t) n) :=
      isUnit_iff_ne_zero.mpr (by rw [discrim, neg_sq, mul_one]; exact hD)
    rw [IsSeparable, hmin, hf_eq]
    simpa using separable_quadratic_of_isUnit_discrim hdisc
  have : Algebra.IsSeparable K (AdjoinRoot f) := by
    have :=
      (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K (AdjoinRoot f)).mpr hsep
    rw [IntermediateField.adjoin_root_eq_top] at this
    exact .of_algHom K _ IntermediateField.topEquiv.symm.toAlgHom
  have hθeq : AdjoinRoot.root f ^ 2 + algebraMap K (AdjoinRoot f) (-t) * AdjoinRoot.root f +
      algebraMap K (AdjoinRoot f) n = 0 := by
    have h := AdjoinRoot.mk_self (f := f)
    rw [← AdjoinRoot.aeval_eq] at h
    simpa only [f, map_neg, sub_eq_add_neg, neg_mul, map_add, map_mul, map_pow, aeval_X,
      aeval_C] using h
  obtain ⟨C, hC⟩ := E.exists_smul_quadraticTwist_eq hθ
  rw [_root_.Algebra.IsQuadraticExtension.trace_eq_neg_of_sq_add_mul_add_eq_zero hθ hθeq,
    neg_neg,
    _root_.Algebra.IsQuadraticExtension.norm_eq_of_sq_add_mul_add_eq_zero hθ hθeq] at hC
  exact ⟨AdjoinRoot f, inferInstance, inferInstance, inferInstance, inferInstance, C, hC⟩

end ExplicitTwistDichotomy

/-! ### Invariance of supersingularity and ordinarity under quadratic twists -/

section Supersingularity

variable {K : Type*} [Field K] {p : ℕ} (E : WeierstrassCurve K) [E.IsElliptic]

section ExtensionTwist

variable (L : Type*) [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
  [Algebra.IsSeparable K L]

/-- Twisting an elliptic Weierstrass curve over any field `K` by a separable quadratic extension
`L/K` preserves supersingularity at `p`. -/
@[simp, grind =]
theorem isSupersingular_quadraticTwist_iff :
    (E.quadraticTwist L).IsSupersingular p ↔ E.IsSupersingular p := by
  obtain ⟨C, hC⟩ := E.exists_smul_quadraticTwist_baseChange_eq L
  rw [← isSupersingular_baseChange_iff L, ← isSupersingular_variableChange_iff C, hC,
    isSupersingular_baseChange_iff L]

/-- Twisting an elliptic Weierstrass curve over any field `K` by a separable quadratic extension
`L/K` preserves ordinarity at `p`. -/
@[simp, grind =]
theorem isOrdinary_quadraticTwist_iff :
    (E.quadraticTwist L).IsOrdinary p ↔ E.IsOrdinary p := by
  rw [← not_isSupersingular, ← not_isSupersingular, E.isSupersingular_quadraticTwist_iff L]

end ExtensionTwist

/-- For any parameters `t, n : K` with nonzero discriminant `t ^ 2 - 4 * n ≠ 0`, the explicit
quadratic twist `E.quadraticTwistOf t n` of an elliptic curve `E` is supersingular at `p` if and
only if `E` is supersingular at `p`. -/
theorem isSupersingular_quadraticTwistOf_iff {t n : K} (hD : t ^ 2 - 4 * n ≠ 0) :
    (E.quadraticTwistOf t n).IsSupersingular p ↔ E.IsSupersingular p := by
  by_cases hroot : ∃ r : K, (X ^ 2 - C t * X + C n).IsRoot r
  · obtain ⟨C, hC⟩ := E.exists_smul_eq_quadraticTwistOf_of_exists_isRoot hD hroot
    rw [← hC, isSupersingular_variableChange_iff]
  · obtain ⟨L, _, _, _, _, C, hC⟩ :=
      E.exists_quadraticTwist_smul_eq_quadraticTwistOf_of_not_exists_isRoot hD hroot
    rw [← hC, isSupersingular_variableChange_iff, E.isSupersingular_quadraticTwist_iff L]

/-- For any parameters `t, n : K` with nonzero discriminant `t ^ 2 - 4 * n ≠ 0`, the explicit
quadratic twist `E.quadraticTwistOf t n` of an elliptic curve `E` is ordinary at `p` if and only if
`E` is ordinary at `p`. -/
theorem isOrdinary_quadraticTwistOf_iff {t n : K} (hD : t ^ 2 - 4 * n ≠ 0) :
    (E.quadraticTwistOf t n).IsOrdinary p ↔ E.IsOrdinary p := by
  rw [← not_isSupersingular, ← not_isSupersingular, E.isSupersingular_quadraticTwistOf_iff hD]

end Supersingularity

/-! ### Split explicit-parameter twists over arbitrary and finite fields -/

section SplitExplicitTwist

variable {K : Type*} [Field K] (E : WeierstrassCurve K)

/-- If `X ^ 2 - C t * X + C n : K[X]` has nonzero discriminant `t ^ 2 - 4 * n ≠ 0` and has a root
in the field `K`, then the explicit twist `E.quadraticTwistOf t n` is `K`-isomorphic to `E` and
therefore has the same projective point count as `E`. -/
theorem pointCount_quadraticTwistOf_of_exists_isRoot {t n : K} (hD : t ^ 2 - 4 * n ≠ 0)
    (hroot : ∃ r : K, (X ^ 2 - C t * X + C n).IsRoot r) :
    (E.quadraticTwistOf t n).pointCount = E.pointCount := by
  obtain ⟨C, hC⟩ := E.exists_smul_eq_quadraticTwistOf_of_exists_isRoot hD hroot
  rw [← hC, variableChange_pointCount]

/-- If `X ^ 2 - C t * X + C n : K[X]` has nonzero discriminant `t ^ 2 - 4 * n ≠ 0` and has a root
in the finite field `K`, then `(E.quadraticTwistOf t n).frobeniusTrace = E.frobeniusTrace`. -/
theorem frobeniusTrace_quadraticTwistOf_of_exists_isRoot [Finite K] {t n : K}
    (hD : t ^ 2 - 4 * n ≠ 0) (hroot : ∃ r : K, (X ^ 2 - C t * X + C n).IsRoot r) :
    (E.quadraticTwistOf t n).frobeniusTrace = E.frobeniusTrace := by
  obtain ⟨C, hC⟩ := E.exists_smul_eq_quadraticTwistOf_of_exists_isRoot hD hroot
  rw [← hC, variableChange_frobeniusTrace]

end SplitExplicitTwist

/-! ### Frobenius trace negation and point-count complementarity over finite fields -/

section FiniteFieldTwist

variable {F : Type*} [Field F] [Finite F] (E : WeierstrassCurve F) [E.IsElliptic]

section Extension

variable (L : Type*) [Field L] [Algebra F L] [Algebra.IsQuadraticExtension F L]
  [Algebra.IsSeparable F L]

/-- Over a finite field `F` of cardinality `q = Nat.card F` in arbitrary prime characteristic
(including characteristic `2` and all values of `j(E)`), the projective point count of the quadratic
twist `E.quadraticTwist L` by a separable quadratic extension `L/F` equals `q + 1 + a_q(E)`. -/
theorem pointCount_quadraticTwist_eq_add_frobeniusTrace :
    ((E.quadraticTwist L).pointCount : ℤ) = (Nat.card F : ℤ) + 1 + E.frobeniusTrace := by
  classical
  have : Fintype F := Fintype.ofFinite F
  let Ω := AlgebraicClosure L
  let σ : Ω ≃ₐ[F] Ω := FiniteField.frobeniusAlgEquivOfAlgebraic F Ω
  have hσ_hom : σ.toAlgHom = FiniteField.frobeniusAlgHom F Ω := by
    ext x
    exact congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic F Ω) x
  have hσ_not_fixed : ¬ ∀ x : L, σ (algebraMap L Ω x) = algebraMap L Ω x := by
    intro hfix
    obtain ⟨θ, hθ⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F L
    have hθ_pow : θ ^ Fintype.card F = θ := by
      apply (algebraMap L Ω).injective
      rw [map_pow, ← congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic F Ω)]
      exact hfix θ
    exact hθ ((TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap θ).mp hθ_pow)
  let Φ := E.quadraticTwistPointEquiv L Ω
  have hfixed_card :
      {P : ((E.quadraticTwist L).baseChange Ω).toAffine.Point |
        Point.map (W' := E.quadraticTwist L) (FiniteField.frobeniusAlgHom F Ω) P = P}.ncard =
      (E.quadraticTwist L).pointCount := by
    rw [Point.ncard_setOf_map_frobeniusAlgHom_eq_self (E.quadraticTwist L),
      (E.quadraticTwist L).pointCount_eq_card_point]
  have hbij : Set.BijOn Φ
      {P : ((E.quadraticTwist L).baseChange Ω).toAffine.Point |
        Point.map (W' := E.quadraticTwist L) (FiniteField.frobeniusAlgHom F Ω) P = P}
      {Q : (E.baseChange Ω).toAffine.Point |
        Point.map (W' := E) (FiniteField.frobeniusAlgHom F Ω) Q = -Q} := by
    refine ⟨?_, Φ.injective.injOn, ?_⟩
    · intro P hP
      rw [Set.mem_ofPred_eq] at hP ⊢
      have hanti := E.quadraticTwistPointEquiv_map_eq_neg_map_of_not_fixed L Ω hσ_not_fixed P
      rw [hσ_hom, hP] at hanti
      exact neg_eq_iff_eq_neg.mp hanti.symm
    · intro Q hQ
      rw [Set.mem_ofPred_eq] at hQ
      refine ⟨Φ.symm Q, ?_, Φ.apply_symm_apply Q⟩
      rw [Set.mem_ofPred_eq]
      apply (E.quadraticTwistPointEquiv L Ω).injective
      have hanti :=
        E.quadraticTwistPointEquiv_map_eq_neg_map_of_not_fixed L Ω hσ_not_fixed (Φ.symm Q)
      rw [hσ_hom, Φ.apply_symm_apply, hQ, neg_neg] at hanti
      exact hanti.trans (Φ.apply_symm_apply Q).symm
  let W : WeierstrassCurve.Affine F := E.toAffine
  have hf := Hom.zsmul_ofIsogeny_baseChangeFrobenius_sub_zsmul_id_ne_zero
    (K := Ω) W 1 (-1) (by simp)
  have : Algebra.IsSeparable (Hom.toIsogeny hf).fieldPullback.fieldRange
      (W⁄Ω).toAffine.FunctionField :=
    (Hom.isSeparable_toIsogeny_zsmul_ofIsogeny_baseChangeFrobenius_sub_zsmul_id_iff
      W 1 (-1) hf).2 (by simp)
  have hker_card :
      {Q : (W⁄Ω).toAffine.Point |
        Point.map (W' := W) (FiniteField.frobeniusAlgHom F Ω) Q = -Q}.ncard =
      ((1 : ℤ) • Hom.ofIsogeny (baseChangeFrobenius Ω W) -
        (-1 : ℤ) • Hom.id (W⁄Ω).toAffine).degree := by
    rw [← Hom.ofIsogeny_toIsogeny hf, Hom.degree_ofIsogeny,
      ← ncard_fiber_toPointHom_eq_degree _ 0]
    refine congrArg Set.ncard (Set.ext fun Q ↦ ?_)
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← Hom.pointMap_ofIsogeny_eq_toPointHom,
      Hom.ofIsogeny_toIsogeny, Hom.sub_pointMap, one_zsmul, neg_one_zsmul, Hom.neg_pointMap,
      Hom.id_pointMap, sub_neg_eq_add, Hom.pointMap_ofIsogeny_baseChangeFrobenius,
      add_eq_zero_iff_eq_neg]
  have hcnt : (E.quadraticTwist L).pointCount =
      ((1 : ℤ) • Hom.ofIsogeny (baseChangeFrobenius Ω W) -
        (-1 : ℤ) • Hom.id (W⁄Ω).toAffine).degree := by
    rw [← hfixed_card, ← hker_card]
    exact hbij.ncard_eq
  have hdeg :=
    Hom.degree_zsmul_ofIsogeny_baseChangeFrobenius_sub_zsmul_id_eq_frobeniusTrace
      (K := Ω) W 1 (-1)
  rw [hcnt, hdeg]
  change (Nat.card F : ℤ) * 1 ^ 2 - E.frobeniusTrace * (1 * -1) + (-1) ^ 2 =
    (Nat.card F : ℤ) + 1 + E.frobeniusTrace
  ring

/-- **Point-count complementarity for quadratic twists**: over a finite field `F` of cardinality
`q = Nat.card F`, the projective point counts of an elliptic curve `E` and its quadratic twist
`E.quadraticTwist L` by a separable quadratic extension `L/F` sum to `2 * (q + 1)`. -/
theorem pointCount_quadraticTwist_add_pointCount :
    (E.quadraticTwist L).pointCount + E.pointCount = 2 * (Nat.card F + 1) := by
  have htwist := E.pointCount_quadraticTwist_eq_add_frobeniusTrace L
  have htrace := E.frobeniusTrace_def
  omega

/-- **Frobenius trace negation for quadratic twists**: over any finite field `F`, twisting an
elliptic curve `E` by a separable quadratic extension `L/F` negates its Frobenius trace. -/
@[simp 1100, grind =]
theorem frobeniusTrace_quadraticTwist :
    (E.quadraticTwist L).frobeniusTrace = -E.frobeniusTrace := by
  rw [(E.quadraticTwist L).frobeniusTrace_def,
    E.pointCount_quadraticTwist_eq_add_frobeniusTrace L]
  ring

end Extension

/-! ### Explicit-parameter Frobenius trace and point-count companions -/

/-- If `X ^ 2 - C t * X + C n : F[X]` has nonzero discriminant `t ^ 2 - 4 * n ≠ 0` and has no root
in the finite field `F`, then `(E.quadraticTwistOf t n).frobeniusTrace = -E.frobeniusTrace`. -/
theorem frobeniusTrace_quadraticTwistOf_of_not_exists_isRoot {t n : F} (hD : t ^ 2 - 4 * n ≠ 0)
    (hroot : ¬ ∃ r : F, (X ^ 2 - C t * X + C n).IsRoot r) :
    (E.quadraticTwistOf t n).frobeniusTrace = -E.frobeniusTrace := by
  obtain ⟨L, _, _, _, _, C, hC⟩ :=
    E.exists_quadraticTwist_smul_eq_quadraticTwistOf_of_not_exists_isRoot hD hroot
  rw [← hC, variableChange_frobeniusTrace, E.frobeniusTrace_quadraticTwist L]

/-- If `X ^ 2 - C t * X + C n : F[X]` has nonzero discriminant `t ^ 2 - 4 * n ≠ 0` and has no root
in the finite field `F`, then `((E.quadraticTwistOf t n).pointCount : ℤ) = |F| + 1 + a_q(E)`. -/
theorem pointCount_quadraticTwistOf_eq_add_frobeniusTrace_of_not_exists_isRoot {t n : F}
    (hD : t ^ 2 - 4 * n ≠ 0) (hroot : ¬ ∃ r : F, (X ^ 2 - C t * X + C n).IsRoot r) :
    ((E.quadraticTwistOf t n).pointCount : ℤ) = (Nat.card F : ℤ) + 1 + E.frobeniusTrace := by
  obtain ⟨L, _, _, _, _, C, hC⟩ :=
    E.exists_quadraticTwist_smul_eq_quadraticTwistOf_of_not_exists_isRoot hD hroot
  rw [← hC, variableChange_pointCount, E.pointCount_quadraticTwist_eq_add_frobeniusTrace L]

/-- If `X ^ 2 - C t * X + C n : F[X]` has nonzero discriminant `t ^ 2 - 4 * n ≠ 0` and has no root
in the finite field `F`, then `(E.quadraticTwistOf t n).pointCount + E.pointCount = 2 * (|F| + 1)`.
-/
theorem pointCount_quadraticTwistOf_add_pointCount_of_not_exists_isRoot {t n : F}
    (hD : t ^ 2 - 4 * n ≠ 0) (hroot : ¬ ∃ r : F, (X ^ 2 - C t * X + C n).IsRoot r) :
    (E.quadraticTwistOf t n).pointCount + E.pointCount = 2 * (Nat.card F + 1) := by
  obtain ⟨L, _, _, _, _, C, hC⟩ :=
    E.exists_quadraticTwist_smul_eq_quadraticTwistOf_of_not_exists_isRoot hD hroot
  rw [← hC, variableChange_pointCount, E.pointCount_quadraticTwist_add_pointCount L]

/-! ### Alternating Frobenius power traces and finite-extension parity dichotomy -/

/-- Over any quadratic field extension `M/F` of a finite field `F`, the Frobenius trace of
`E.baseChange M` is `E.frobeniusTrace ^ 2 - 2 * Nat.card F`. -/
theorem frobeniusTrace_baseChange_of_isQuadraticExtension
    (M : Type*) [Field M] [Algebra F M] [Algebra.IsQuadraticExtension F M] :
    have : Finite M := Module.finite_of_finite F
    (E.baseChange M).frobeniusTrace = E.frobeniusTrace ^ 2 - 2 * Nat.card F := by
  have : Finite M := Module.finite_of_finite F
  change (E.baseChange M).frobeniusTrace = E.frobeniusTrace ^ 2 - 2 * Nat.card F
  rw [← E.frobeniusPowTrace_finrank M, Algebra.IsQuadraticExtension.finrank_eq_two F M,
    E.frobeniusPowTrace_add_two 0, zero_add, E.frobeniusPowTrace_one, E.frobeniusPowTrace_zero]
  ring

section PowerTracesAndBaseChange

variable (L : Type*) [Field L] [Algebra F L] [Algebra.IsQuadraticExtension F L]
  [Algebra.IsSeparable F L]

/-- **Alternating Frobenius power traces for quadratic twists**: for every `n : ℕ`, the `n`-th
Frobenius power trace of `E.quadraticTwist L` equals `(-1) ^ n * E.frobeniusPowTrace n`. -/
@[simp, grind =]
theorem frobeniusPowTrace_quadraticTwist (n : ℕ) :
    (E.quadraticTwist L).frobeniusPowTrace n = (-1) ^ n * E.frobeniusPowTrace n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      rw [frobeniusPowTrace_zero, frobeniusPowTrace_zero, pow_zero, one_mul]
    | 1 =>
      rw [frobeniusPowTrace_one, frobeniusPowTrace_one, pow_one, neg_one_mul,
        E.frobeniusTrace_quadraticTwist L]
    | m + 2 =>
      rw [(E.quadraticTwist L).frobeniusPowTrace_add_two m, E.frobeniusPowTrace_add_two m,
        E.frobeniusTrace_quadraticTwist L, ih (m + 1) (by omega), ih m (by omega)]
      ring

/-- Over any finite extension `M/F` of degree `n = Module.finrank F M`, the Frobenius trace of the
base-changed quadratic twist `(E.quadraticTwist L).baseChange M` equals
`(-1) ^ Module.finrank F M * (E.baseChange M).frobeniusTrace`. -/
theorem frobeniusTrace_baseChange_quadraticTwist
    (M : Type*) [Field M] [Finite M] [Algebra F M] :
    ((E.quadraticTwist L).baseChange M).frobeniusTrace =
      (-1) ^ Module.finrank F M * (E.baseChange M).frobeniusTrace := by
  rw [← (E.quadraticTwist L).frobeniusPowTrace_finrank M, ← E.frobeniusPowTrace_finrank M,
    E.frobeniusPowTrace_quadraticTwist L]

/-- Over a finite extension `M/F` of **even** degree `Module.finrank F M`, the base-changed
quadratic twist `(E.quadraticTwist L).baseChange M` has the same Frobenius trace as
`E.baseChange M`. -/
theorem frobeniusTrace_baseChange_quadraticTwist_of_even
    (M : Type*) [Field M] [Finite M] [Algebra F M] (hM : Even (Module.finrank F M)) :
    ((E.quadraticTwist L).baseChange M).frobeniusTrace = (E.baseChange M).frobeniusTrace := by
  rw [E.frobeniusTrace_baseChange_quadraticTwist L M, hM.neg_one_pow, one_mul]

/-- Over a finite extension `M/F` of **even** degree `Module.finrank F M`, the base-changed
quadratic twist `(E.quadraticTwist L).baseChange M` has the same projective point count as
`E.baseChange M`. -/
theorem pointCount_baseChange_quadraticTwist_of_even
    (M : Type*) [Field M] [Finite M] [Algebra F M] (hM : Even (Module.finrank F M)) :
    ((E.quadraticTwist L).baseChange M).pointCount = (E.baseChange M).pointCount := by
  have htr := E.frobeniusTrace_baseChange_quadraticTwist_of_even L M hM
  rw [frobeniusTrace_def, frobeniusTrace_def] at htr
  omega

/-- Over a finite extension `M/F` of **odd** degree `Module.finrank F M`, the base-changed
quadratic twist `(E.quadraticTwist L).baseChange M` has opposite Frobenius trace to
`E.baseChange M`. -/
theorem frobeniusTrace_baseChange_quadraticTwist_of_odd
    (M : Type*) [Field M] [Finite M] [Algebra F M] (hM : Odd (Module.finrank F M)) :
    ((E.quadraticTwist L).baseChange M).frobeniusTrace = -(E.baseChange M).frobeniusTrace := by
  rw [E.frobeniusTrace_baseChange_quadraticTwist L M, hM.neg_one_pow, neg_one_mul]

/-- Over a finite extension `M/F` of **odd** degree `n = Module.finrank F M`, the projective point
counts of `(E.quadraticTwist L).baseChange M` and `E.baseChange M` sum to `2 * (q ^ n + 1)`. -/
theorem pointCount_baseChange_quadraticTwist_add_of_odd
    (M : Type*) [Field M] [Finite M] [Algebra F M] (hM : Odd (Module.finrank F M)) :
    ((E.quadraticTwist L).baseChange M).pointCount + (E.baseChange M).pointCount =
      2 * (Nat.card F ^ Module.finrank F M + 1) := by
  have htr := E.frobeniusTrace_baseChange_quadraticTwist_of_odd L M hM
  rw [frobeniusTrace_def, frobeniusTrace_def,
    Module.natCard_eq_pow_finrank (K := F) (V := M), Nat.cast_pow] at htr
  have hcard : (Nat.card F ^ Module.finrank F M : ℤ) = ↑(Nat.card F ^ Module.finrank F M) := by
    norm_cast
  omega

/-- Over the quadratic splitting extension `L` itself (`[L : F] = 2`), the base-changed quadratic
twist `(E.quadraticTwist L).baseChange L` and `E.baseChange L` have equal projective point counts.
-/
@[simp 1100, grind =]
theorem pointCount_baseChange_self_quadraticTwist :
    ((E.quadraticTwist L).baseChange L).pointCount = (E.baseChange L).pointCount := by
  have : Finite L := Module.finite_of_finite F
  apply E.pointCount_baseChange_quadraticTwist_of_even L L
  rw [Algebra.IsQuadraticExtension.finrank_eq_two F L]
  exact even_two

/-- Over the quadratic splitting extension `L` itself (`[L : F] = 2`), the Frobenius trace of
`(E.quadraticTwist L).baseChange L` equals `E.frobeniusTrace ^ 2 - 2 * Nat.card F`. -/
theorem frobeniusTrace_baseChange_self_quadraticTwist :
    have : Finite L := Module.finite_of_finite F
    ((E.quadraticTwist L).baseChange L).frobeniusTrace =
      E.frobeniusTrace ^ 2 - 2 * Nat.card F := by
  have : Finite L := Module.finite_of_finite F
  change ((E.quadraticTwist L).baseChange L).frobeniusTrace =
    E.frobeniusTrace ^ 2 - 2 * Nat.card F
  rw [E.frobeniusTrace_baseChange_quadraticTwist_of_even L L
    (by rw [Algebra.IsQuadraticExtension.finrank_eq_two F L]; exact even_two),
    E.frobeniusTrace_baseChange_of_isQuadraticExtension L]

/-! ### Rational and formal power-series zeta-function twist identities -/

/-- **Rational zeta twist identity**: in `RatFunc ℚ`, the rational zeta function of the quadratic
twist `E.quadraticTwist L` replaces `-a_q(E) X` by `+a_q(E) X` in the numerator:
`Z_rat(E^L/F, X) = (1 + a_q(E) X + q X^2) / ((1 - X)(1 - q X))`. -/
theorem zetaRatFunc_quadraticTwist :
    (E.quadraticTwist L).zetaRatFunc =
      (1 + RatFunc.C (E.frobeniusTrace : ℚ) * RatFunc.X +
          RatFunc.C (Nat.card F : ℚ) * RatFunc.X ^ 2) /
        ((1 - RatFunc.X) * (1 - RatFunc.C (Nat.card F : ℚ) * RatFunc.X)) := by
  rw [zetaRatFunc_def, E.frobeniusTrace_quadraticTwist L, Int.cast_neg, map_neg, neg_mul,
    sub_neg_eq_add]

/-- Polynomial-cleared rationality identity in `ℚ⟦X⟧` for the zeta function of the quadratic twist
`E.quadraticTwist L`: `Z(E^L/F, X) (1 - X) (1 - q X) = 1 + a_q(E) X + q X^2`. -/
theorem zetaFunction_quadraticTwist_mul_one_sub_X_mul_one_sub_C_mul_X :
    (E.quadraticTwist L).zetaFunction *
        ((1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℚ) * PowerSeries.X)) =
      1 + PowerSeries.C (E.frobeniusTrace : ℚ) * PowerSeries.X +
        PowerSeries.C (Nat.card F : ℚ) * PowerSeries.X ^ 2 := by
  rw [(E.quadraticTwist L).zetaFunction_mul_one_sub_X_mul_one_sub_C_mul_X,
    E.frobeniusTrace_quadraticTwist L, Int.cast_neg, map_neg, neg_mul, sub_neg_eq_add]

/-- Explicit inverse-series closed form in `ℚ⟦X⟧` for the zeta function of the quadratic twist
`E.quadraticTwist L`: `Z(E^L/F, X) = (1 + a_q(E) X + q X^2) * ((1 - X)(1 - q X))⁻¹`. -/
theorem zetaFunction_quadraticTwist_eq_mul_inv :
    (E.quadraticTwist L).zetaFunction =
      (1 + PowerSeries.C (E.frobeniusTrace : ℚ) * PowerSeries.X +
          PowerSeries.C (Nat.card F : ℚ) * PowerSeries.X ^ 2) *
        ((1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℚ) * PowerSeries.X))⁻¹ := by
  rw [(E.quadraticTwist L).zetaFunction_eq_mul_inv, E.frobeniusTrace_quadraticTwist L,
    Int.cast_neg, map_neg, neg_mul, sub_neg_eq_add]

/-- **Polynomial-cleared zeta product factorization** in `ℚ⟦X⟧`: multiplying the zeta functions of
`E` and its quadratic twist `E.quadraticTwist L` and clearing both `(1 - X)(1 - q X)` denominators
yields the quadratic-extension numerator `1 - a_{q^2}(E_L) X^2 + q^2 X^4`. -/
theorem zetaFunction_mul_zetaFunction_quadraticTwist :
    have : Finite L := Module.finite_of_finite F
    ((1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℚ) * PowerSeries.X)) *
        E.zetaFunction * (E.quadraticTwist L).zetaFunction *
        ((1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℚ) * PowerSeries.X)) =
      1 - PowerSeries.C (((E.baseChange L).frobeniusTrace : ℚ)) * PowerSeries.X ^ 2 +
        PowerSeries.C ((Nat.card F : ℚ) ^ 2) * PowerSeries.X ^ 4 := by
  have : Finite L := Module.finite_of_finite F
  change ((1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℚ) * PowerSeries.X)) *
        E.zetaFunction * (E.quadraticTwist L).zetaFunction *
        ((1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℚ) * PowerSeries.X)) =
      1 - PowerSeries.C (((E.baseChange L).frobeniusTrace : ℚ)) * PowerSeries.X ^ 2 +
        PowerSeries.C ((Nat.card F : ℚ) ^ 2) * PowerSeries.X ^ 4
  set P : PowerSeries ℚ :=
    (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℚ) * PowerSeries.X)
  have h1 : P * E.zetaFunction =
      1 - PowerSeries.C (E.frobeniusTrace : ℚ) * PowerSeries.X +
        PowerSeries.C (Nat.card F : ℚ) * PowerSeries.X ^ 2 := by
    rw [mul_comm, E.zetaFunction_mul_one_sub_X_mul_one_sub_C_mul_X]
  have h2 : (E.quadraticTwist L).zetaFunction * P =
      1 + PowerSeries.C (E.frobeniusTrace : ℚ) * PowerSeries.X +
        PowerSeries.C (Nat.card F : ℚ) * PowerSeries.X ^ 2 :=
    E.zetaFunction_quadraticTwist_mul_one_sub_X_mul_one_sub_C_mul_X L
  rw [mul_assoc (P * E.zetaFunction), h1, h2, E.frobeniusTrace_baseChange_of_isQuadraticExtension L]
  push_cast
  simp only [map_sub, map_mul, map_pow, map_ofNat]
  ring

end PowerTracesAndBaseChange

end FiniteFieldTwist

/-! ### Finite-field witnesses in characteristics `2`, `5`, and `3` -/

section Witnesses

/-- **Characteristic-`2` ordinary witness curve**: the elliptic Weierstrass curve
$W_0 : y^2 + x y = x^3 + 1$ over $\mathbb{F}_2 = \mathrm{ZMod}\,2$, with coefficients
$(a_1, a_2, a_3, a_4, a_6) = (1, 0, 0, 0, 1)$, discriminant $\Delta(W_0) = 1$, and $j(W_0) = 1$. -/
def charTwoOrdinaryCurve : WeierstrassCurve (ZMod 2) := ⟨1, 0, 0, 0, 1⟩

/-- Defining tuple presentation of `charTwoOrdinaryCurve`. -/
theorem charTwoOrdinaryCurve_def :
    charTwoOrdinaryCurve = (⟨1, 0, 0, 0, 1⟩ : WeierstrassCurve (ZMod 2)) :=
  (rfl)

/-- The coefficient `a₁` of `charTwoOrdinaryCurve` is `1`. -/
@[simp, grind =]
theorem charTwoOrdinaryCurve_a₁ : charTwoOrdinaryCurve.a₁ = 1 :=
  (rfl)

/-- The coefficient `a₂` of `charTwoOrdinaryCurve` is `0`. -/
@[simp, grind =]
theorem charTwoOrdinaryCurve_a₂ : charTwoOrdinaryCurve.a₂ = 0 :=
  (rfl)

/-- The coefficient `a₃` of `charTwoOrdinaryCurve` is `0`. -/
@[simp, grind =]
theorem charTwoOrdinaryCurve_a₃ : charTwoOrdinaryCurve.a₃ = 0 :=
  (rfl)

/-- The coefficient `a₄` of `charTwoOrdinaryCurve` is `0`. -/
@[simp, grind =]
theorem charTwoOrdinaryCurve_a₄ : charTwoOrdinaryCurve.a₄ = 0 :=
  (rfl)

/-- The coefficient `a₆` of `charTwoOrdinaryCurve` is `1`. -/
@[simp, grind =]
theorem charTwoOrdinaryCurve_a₆ : charTwoOrdinaryCurve.a₆ = 1 :=
  (rfl)

/-- The discriminant of $W_0 : y^2 + x y = x^3 + 1$ over $\mathbb{F}_2$ is $1$. -/
@[simp, grind =]
theorem Δ_charTwoOrdinaryCurve : charTwoOrdinaryCurve.Δ = 1 := by
  simp only [Δ, b₂, b₄, b₆, b₈, charTwoOrdinaryCurve_a₁, charTwoOrdinaryCurve_a₂,
    charTwoOrdinaryCurve_a₃, charTwoOrdinaryCurve_a₄, charTwoOrdinaryCurve_a₆]
  decide

/-- $W_0 : y^2 + x y = x^3 + 1$ is an elliptic curve over $\mathbb{F}_2$. -/
instance isElliptic_charTwoOrdinaryCurve : charTwoOrdinaryCurve.IsElliptic := by
  rw [isElliptic_iff, Δ_charTwoOrdinaryCurve]
  exact isUnit_one

/-- The $j$-invariant of $W_0 : y^2 + x y = x^3 + 1$ over $\mathbb{F}_2$ is $1$. -/
@[simp, grind =]
theorem j_charTwoOrdinaryCurve : charTwoOrdinaryCurve.j = 1 := by
  rw [j, Units.inv_mul_eq_iff_eq_mul, coe_Δ', Δ_charTwoOrdinaryCurve]
  simp only [c₄, b₂, b₄, charTwoOrdinaryCurve_a₁, charTwoOrdinaryCurve_a₂,
    charTwoOrdinaryCurve_a₃, charTwoOrdinaryCurve_a₄]
  decide

/-- $W_0 : y^2 + x y = x^3 + 1$ is ordinary at $2$ over $\mathbb{F}_2$. -/
theorem isOrdinary_charTwoOrdinaryCurve : charTwoOrdinaryCurve.IsOrdinary 2 := by
  rw [isOrdinary_iff_j_ne_zero_of_char_two, j_charTwoOrdinaryCurve]
  exact one_ne_zero

/-- The Artin–Schreier quadratic twist of $W_0$ by $\mathbb{F}_4 / \mathbb{F}_2$ remains ordinary
at $2$. -/
theorem isOrdinary_quadraticTwist_charTwoOrdinaryCurve :
    (charTwoOrdinaryCurve.quadraticTwist (GaloisField 2 2)).IsOrdinary 2 :=
  (charTwoOrdinaryCurve.isOrdinary_quadraticTwist_iff (GaloisField 2 2)).mpr
    isOrdinary_charTwoOrdinaryCurve

/-- Over $\mathbb{F}_2$, $W_0 : y^2 + x y = x^3 + 1$ has $4$ projective points: the point at
infinity together with $(0, 1)$, $(1, 0)$, and $(1, 1)$. -/
theorem pointCount_charTwoOrdinaryCurve : charTwoOrdinaryCurve.pointCount = 4 := by
  rw [pointCount_def, Nat.card_congr (Equiv.subtypeEquivRight
    (q := fun P : ZMod 2 × ZMod 2 ↦ P.2 ^ 2 + P.1 * P.2 = P.1 ^ 3 + 1) fun P ↦ by
      rw [Affine.equation_iff]
      simp only [charTwoOrdinaryCurve_a₁, charTwoOrdinaryCurve_a₂, charTwoOrdinaryCurve_a₃,
        charTwoOrdinaryCurve_a₄, charTwoOrdinaryCurve_a₆]
      constructor <;> intro h <;> linear_combination h), Nat.card_eq_fintype_card]
  decide

/-- Over $\mathbb{F}_2$, $W_0 : y^2 + x y = x^3 + 1$ has Frobenius trace $a_2(W_0) = -1$. -/
theorem frobeniusTrace_charTwoOrdinaryCurve : charTwoOrdinaryCurve.frobeniusTrace = -1 := by
  rw [frobeniusTrace_def, pointCount_charTwoOrdinaryCurve, Nat.card_zmod]
  norm_num

/-- Over $\mathbb{F}_2$, the Artin–Schreier quadratic twist of $W_0$ by $\mathbb{F}_4/\mathbb{F}_2$
has projective point count $2$. -/
theorem pointCount_quadraticTwist_charTwoOrdinaryCurve :
    (charTwoOrdinaryCurve.quadraticTwist (GaloisField 2 2)).pointCount = 2 := by
  have h := charTwoOrdinaryCurve.pointCount_quadraticTwist_eq_add_frobeniusTrace (GaloisField 2 2)
  rw [frobeniusTrace_charTwoOrdinaryCurve, Nat.card_zmod] at h
  omega

/-- Over $\mathbb{F}_2$, the Artin–Schreier quadratic twist of $W_0$ by $\mathbb{F}_4/\mathbb{F}_2$
has Frobenius trace $a_2(W_0^{\mathbb{F}_4}) = 1$. -/
theorem frobeniusTrace_quadraticTwist_charTwoOrdinaryCurve :
    (charTwoOrdinaryCurve.quadraticTwist (GaloisField 2 2)).frobeniusTrace = 1 := by
  rw [charTwoOrdinaryCurve.frobeniusTrace_quadraticTwist (GaloisField 2 2),
    frobeniusTrace_charTwoOrdinaryCurve]
  norm_num

/-- Non-degeneracy witness in characteristic $2$: twisting $W_0$ by $\mathbb{F}_4/\mathbb{F}_2$
strictly changes its Frobenius trace ($1 \ne -1$). -/
theorem frobeniusTrace_quadraticTwist_ne_charTwoOrdinaryCurve :
    (charTwoOrdinaryCurve.quadraticTwist (GaloisField 2 2)).frobeniusTrace ≠
      charTwoOrdinaryCurve.frobeniusTrace := by
  rw [frobeniusTrace_quadraticTwist_charTwoOrdinaryCurve, frobeniusTrace_charTwoOrdinaryCurve]
  decide

/-! #### Odd-characteristic ordinary witness: $y^2 = x^3 + x$ over $\mathbb{F}_5$ -/

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Over $\mathbb{F}_5$, the quadratic twist of the ordinary curve $y^2 = x^3 + x$
(`TauCeti.WorkedExamples.curveX3AddX`) by $\mathbb{F}_{25}/\mathbb{F}_5$ remains ordinary at $5$. -/
theorem isOrdinary_quadraticTwist_curveX3AddX :
    (TauCeti.WorkedExamples.curveX3AddX.quadraticTwist (GaloisField 5 2)).IsOrdinary 5 :=
  (TauCeti.WorkedExamples.curveX3AddX.isOrdinary_quadraticTwist_iff (GaloisField 5 2)).mpr
    TauCeti.WorkedExamples.isOrdinary_curveX3AddX

/-- Over $\mathbb{F}_5$, the quadratic twist of $y^2 = x^3 + x$ by $\mathbb{F}_{25}/\mathbb{F}_5$
has Frobenius trace $-2$ (negating `frobeniusTrace_curveX3AddX = 2`). -/
theorem frobeniusTrace_quadraticTwist_curveX3AddX :
    (TauCeti.WorkedExamples.curveX3AddX.quadraticTwist (GaloisField 5 2)).frobeniusTrace = -2 := by
  rw [TauCeti.WorkedExamples.curveX3AddX.frobeniusTrace_quadraticTwist (GaloisField 5 2),
    TauCeti.WorkedExamples.frobeniusTrace_curveX3AddX]

/-- Over $\mathbb{F}_5$, the quadratic twist of $y^2 = x^3 + x$ by $\mathbb{F}_{25}/\mathbb{F}_5$
has projective point count $8$ (complementing `pointCount_curveX3AddX = 4` to $2(5 + 1) = 12$). -/
theorem pointCount_quadraticTwist_curveX3AddX :
    (TauCeti.WorkedExamples.curveX3AddX.quadraticTwist (GaloisField 5 2)).pointCount = 8 := by
  have h := TauCeti.WorkedExamples.curveX3AddX.pointCount_quadraticTwist_eq_add_frobeniusTrace
    (GaloisField 5 2)
  rw [TauCeti.WorkedExamples.frobeniusTrace_curveX3AddX, Nat.card_zmod] at h
  omega

/-! #### Supersingular finite-field witness: $y^2 = x^3 - x$ over $\mathbb{F}_3$ -/

/-- Over $\mathbb{F}_3$, the quadratic twist of the supersingular curve $y^2 = x^3 - x$
(`TauCeti.CurveX3SubX.curve (ZMod 3)`) by $\mathbb{F}_9/\mathbb{F}_3$ remains supersingular at $3$.
-/
theorem isSupersingular_quadraticTwist_curveX3SubX :
    ((TauCeti.CurveX3SubX.curve (ZMod 3)).quadraticTwist (GaloisField 3 2)).IsSupersingular 3 :=
  ((TauCeti.CurveX3SubX.curve (ZMod 3)).isSupersingular_quadraticTwist_iff (GaloisField 3 2)).mpr
    TauCeti.WorkedExamples.isSupersingular_curveX3SubX

/-- Over $\mathbb{F}_3$, the quadratic twist of $y^2 = x^3 - x$ by $\mathbb{F}_9/\mathbb{F}_3$
preserves the vanishing Frobenius trace $a_3 = 0$. -/
theorem frobeniusTrace_quadraticTwist_curveX3SubX :
    ((TauCeti.CurveX3SubX.curve (ZMod 3)).quadraticTwist (GaloisField 3 2)).frobeniusTrace = 0 := by
  rw [(TauCeti.CurveX3SubX.curve (ZMod 3)).frobeniusTrace_quadraticTwist (GaloisField 3 2),
    TauCeti.WorkedExamples.frobeniusTrace_curveX3SubX, neg_zero]

/-- Over $\mathbb{F}_3$, the quadratic twist of $y^2 = x^3 - x$ by $\mathbb{F}_9/\mathbb{F}_3$
has projective point count $4$. -/
theorem pointCount_quadraticTwist_curveX3SubX :
    ((TauCeti.CurveX3SubX.curve (ZMod 3)).quadraticTwist (GaloisField 3 2)).pointCount = 4 := by
  have h := (TauCeti.CurveX3SubX.curve (ZMod 3)).pointCount_quadraticTwist_eq_add_frobeniusTrace
    (GaloisField 3 2)
  rw [TauCeti.WorkedExamples.frobeniusTrace_curveX3SubX, Nat.card_zmod] at h
  omega

end Witnesses

end WeierstrassCurve

end
