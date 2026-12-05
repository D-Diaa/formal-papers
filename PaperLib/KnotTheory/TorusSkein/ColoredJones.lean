module

public import PaperLib.KnotTheory.TorusSkein.LaurentModule

import TauCeti.Algebra.Polynomial.Laurent.Symmetric

/-!
# Kirby–Melvin Knot Skein Pairings, Framing Twists, and Morton Cabling

This module formalizes Kirby–Melvin boundary-balanced knot skein pairings on right $K_q(T^2)$
modules and their colored Jones invariants $J_n(K; q)$, the $0$-framed unknot pairing on the
Berest–Samuelson Laurent module and its quantum-integer identity, quadratic Casimir framing twist
operators $\tau_{q, w}$, and Morton's satellite cabling summation formula for topological cables.

## Main declarations

- `KnotTheory.IsKnotSkeinPairing`, `KnotTheory.KnotSkeinPairing`,
  `KnotTheory.KnotSkeinPairing.coloredJones`, `KnotTheory.KnotSkeinPairing.coloredJones_zero`,
  `KnotTheory.KnotSkeinPairing.coloredJones_one`, `KnotTheory.KnotSkeinPairing.coloredJones_neg`,
  `KnotTheory.KnotSkeinPairing.rescale`
- `KnotTheory.unknotPairMap`, `KnotTheory.unknotPairing`, `KnotTheory.coloredJones_unknotPairing`,
  `KnotTheory.coloredJones_unknotPairing_mul_sub`,
  `KnotTheory.exists_pair_one_not_isKnotSkeinPairing`
- `KnotTheory.laurentFramingScale`, `KnotTheory.framingTwist`,
  `KnotTheory.framingTwist_chebyshev_S`, `KnotTheory.framingTwist_comp`,
  `KnotTheory.curveEvalAlgHom`, `KnotTheory.algCablingOp`, `KnotTheory.topCablingOp`,
  `KnotTheory.cablingIndexSet`, `KnotTheory.topCablingOp_chebyshev_S`,
  `KnotTheory.cabledColoredJones`, `KnotTheory.cabledColoredJones_eq_sum`,
  `KnotTheory.cabledColoredJones_unknot_sign_necessary`
-/

@[expose] public section

open Polynomial
open scoped BigOperators

namespace KnotTheory

/-! ### Kirby–Melvin Knot Skein Pairings, Framing Twists, and Morton Cabling -/

section KnotSkeinPairing
variable (R : Type*) [CommRing R] (q : Rˣ)

/-- Boundary-balanced Kirby–Melvin predicate on a candidate empty-link class `e : M_K` and an
`R`-bilinear pairing `B : M_K →ₗ[R] Polynomial R →ₗ[R] R` on a right `TorusSkein R q`-module
`M_K`. -/
def IsKnotSkeinPairing {M_K : Type*} [AddCommGroup M_K] [Module R M_K]
    [Module (TorusSkein R q)ᵐᵒᵖ M_K]
    (e : M_K) (B : M_K →ₗ[R] Polynomial R →ₗ[R] R) : Prop :=
  B e 1 = 1 ∧ ∀ a : TorusSkein R q, B (MulOpposite.op a • e) 1 = B e (MulOpposite.op a • 1)

@[simp, grind =]
theorem isKnotSkeinPairing_iff {M_K : Type*} [AddCommGroup M_K] [Module R M_K]
    [Module (TorusSkein R q)ᵐᵒᵖ M_K]
    (e : M_K) (B : M_K →ₗ[R] Polynomial R →ₗ[R] R) :
    IsKnotSkeinPairing R q e B ↔
      B e 1 = 1 ∧
        ∀ a : TorusSkein R q, B (MulOpposite.op a • e) 1 = B e (MulOpposite.op a • 1) :=
  Iff.rfl

/- Defined as a `Subtype` rather than a `structure` because `linter.structurePropField` forbids
`Prop`-valued structure fields. -/
/-- A Kirby–Melvin knot skein pairing $(\varnothing_K, \langle -, - \rangle_K)$ on a right
`TorusSkein R q`-module `M_K` over `R`, consisting of a distinguished empty-link class
`emptyLink : M_K` and an `R`-bilinear pairing `pair : M_K →ₗ[R] Polynomial R →ₗ[R] R` satisfying
normalization `pair emptyLink 1 = 1` and boundary-pushing balance
`pair (op a • emptyLink) 1 = pair emptyLink (op a • 1)` for all `a : TorusSkein R q`. -/
def KnotSkeinPairing (M_K : Type*) [AddCommGroup M_K] [Module R M_K]
    [Module (TorusSkein R q)ᵐᵒᵖ M_K] : Type _ :=
  { x : M_K × (M_K →ₗ[R] Polynomial R →ₗ[R] R) // IsKnotSkeinPairing R q x.1 x.2 }

/-- Definitional subtype expansion of `KnotSkeinPairing R q M_K`. -/
theorem knotSkeinPairing_def (M_K : Type*) [AddCommGroup M_K] [Module R M_K]
    [Module (TorusSkein R q)ᵐᵒᵖ M_K] :
    KnotSkeinPairing R q M_K =
      { x : M_K × (M_K →ₗ[R] Polynomial R →ₗ[R] R) // IsKnotSkeinPairing R q x.1 x.2 } := rfl

end KnotSkeinPairing

namespace KnotSkeinPairing

section Basic
variable {R : Type*} [CommRing R] {q : Rˣ}
variable {M_K : Type*} [AddCommGroup M_K] [Module R M_K] [Module (TorusSkein R q)ᵐᵒᵖ M_K]

/-- Construct a `KnotSkeinPairing R q M_K` from `emptyLink`, `pair`, normalization `pair_one`,
and boundary-pushing balance `pair_balance`. -/
def mk (emptyLink : M_K) (pair : M_K →ₗ[R] Polynomial R →ₗ[R] R)
    (pair_one : pair emptyLink 1 = 1)
    (pair_balance : ∀ a : TorusSkein R q,
      pair (MulOpposite.op a • emptyLink) 1 = pair emptyLink (MulOpposite.op a • 1)) :
    KnotSkeinPairing R q M_K :=
  ⟨(emptyLink, pair), ⟨pair_one, pair_balance⟩⟩

/-- Distinguished empty-link class $\varnothing_K \in M_K$ of a knot skein pairing. -/
def emptyLink (K : KnotSkeinPairing R q M_K) : M_K := K.1.1

/-- Underlying `R`-bilinear pairing $\langle -, - \rangle_K : M_K \to R[y] \to R$. -/
def pair (K : KnotSkeinPairing R q M_K) : M_K →ₗ[R] Polynomial R →ₗ[R] R := K.1.2

@[simp, grind =] theorem mk_emptyLink (e : M_K) (B : M_K →ₗ[R] Polynomial R →ₗ[R] R)
    (h1 : B e 1 = 1)
    (hb : ∀ a : TorusSkein R q, B (MulOpposite.op a • e) 1 = B e (MulOpposite.op a • 1)) :
    (mk e B h1 hb).emptyLink = e := rfl

@[simp, grind =] theorem mk_pair (e : M_K) (B : M_K →ₗ[R] Polynomial R →ₗ[R] R)
    (h1 : B e 1 = 1)
    (hb : ∀ a : TorusSkein R q, B (MulOpposite.op a • e) 1 = B e (MulOpposite.op a • 1)) :
    (mk e B h1 hb).pair = B := rfl

/-- Extensionality for `KnotSkeinPairing`: two pairings are equal iff their `emptyLink` and
`pair` coincide. -/
@[ext]
theorem ext {K₁ K₂ : KnotSkeinPairing R q M_K}
    (he : K₁.emptyLink = K₂.emptyLink) (hp : K₁.pair = K₂.pair) : K₁ = K₂ :=
  Subtype.ext (Prod.ext he hp)

/-- Normalization $\langle \varnothing_K, 1 \rangle_K = 1$. -/
@[simp, grind =] theorem pair_one (K : KnotSkeinPairing R q M_K) : K.pair K.emptyLink 1 = 1 :=
  K.2.1

/-- Boundary-pushing balance $\langle \varnothing_K \cdot a, 1 \rangle_K =
\langle \varnothing_K, 1 \cdot a \rangle_K$ for all $a \in K_q(T^2)$. -/
theorem pair_balance (K : KnotSkeinPairing R q M_K) (a : TorusSkein R q) :
    K.pair (MulOpposite.op a • K.emptyLink) 1 = K.pair K.emptyLink (MulOpposite.op a • 1) :=
  K.2.2 a

/-- The $n$-th Kirby–Melvin colored Jones invariant $J_n(K; q) =
\langle \varnothing_K, S_{n-1}(y) \rangle_K \in R$ (`n : ℤ`). -/
noncomputable def coloredJones (K : KnotSkeinPairing R q M_K) (n : ℤ) : R :=
  K.pair K.emptyLink (Polynomial.Chebyshev.S R (n - 1))

/-- Definitional formula for the Kirby–Melvin colored Jones invariant `coloredJones`. -/
theorem coloredJones_def (K : KnotSkeinPairing R q M_K) (n : ℤ) :
    K.coloredJones n = K.pair K.emptyLink (Polynomial.Chebyshev.S R (n - 1)) := rfl

/-- Exterior boundary expression
$J_n(K; q) = \langle \varnothing_K \cdot S_{n-1}(y), 1 \rangle_K$. -/
theorem coloredJones_eq_pair_one (K : KnotSkeinPairing R q M_K) (n : ℤ) :
    K.coloredJones n =
      K.pair (MulOpposite.op
        (Polynomial.aeval (TorusSkein.longitude R q) (Polynomial.Chebyshev.S R (n - 1))) •
          K.emptyLink) 1 := by
  rw [K.pair_balance, op_smul_polynomial_def, solidTorusAct_one_aeval_longitude, coloredJones_def]

/-- Vanishing at color zero: $J_0(K; q) = 0$. -/
@[simp, grind =]
theorem coloredJones_zero (K : KnotSkeinPairing R q M_K) : K.coloredJones 0 = 0 := by
  rw [coloredJones_def, zero_sub, Polynomial.Chebyshev.S_neg_one, map_zero]

/-- Normalization at color one: $J_1(K; q) = 1$. -/
@[simp, grind =]
theorem coloredJones_one (K : KnotSkeinPairing R q M_K) : K.coloredJones 1 = 1 := by
  rw [coloredJones_def, sub_self, Polynomial.Chebyshev.S_zero, K.pair_one]

/-- Odd color symmetry: $J_{-n}(K; q) = -J_n(K; q)$ for all $n \in \mathbb{Z}$. -/
@[simp, grind =]
theorem coloredJones_neg (K : KnotSkeinPairing R q M_K) (n : ℤ) :
    K.coloredJones (-n) = -K.coloredJones n := by
  rw [coloredJones_def, coloredJones_def, Polynomial.Chebyshev.S_neg_sub_one, map_neg]

section Rescale
variable [SMulCommClass R (TorusSkein R q)ᵐᵒᵖ M_K]

/-- Rescale a knot skein pairing by a unit `u : Rˣ`, sending `emptyLink ↦ u • emptyLink` and
`pair ↦ u⁻¹ • pair`. -/
noncomputable def rescale (K : KnotSkeinPairing R q M_K) (u : Rˣ) : KnotSkeinPairing R q M_K :=
  mk (u • K.emptyLink) (u⁻¹ • K.pair)
    (by
      rw [Units.smul_def, Units.smul_def, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, K.pair_one, mul_one, Units.inv_mul])
    (fun a ↦ by
      rw [Units.smul_def, Units.smul_def, LinearMap.smul_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, ← smul_comm (u : R) (MulOpposite.op a),
        map_smul K.pair (u : R), map_smul K.pair (u : R), LinearMap.smul_apply,
        LinearMap.smul_apply, K.pair_balance a])

@[simp, grind =] theorem rescale_emptyLink (K : KnotSkeinPairing R q M_K) (u : Rˣ) :
    (K.rescale u).emptyLink = u • K.emptyLink := rfl

@[simp, grind =] theorem rescale_pair (K : KnotSkeinPairing R q M_K) (u : Rˣ) :
    (K.rescale u).pair = u⁻¹ • K.pair := rfl

/-- Invariance of `coloredJones` under unit rescaling of the pairing. -/
@[simp, grind =]
theorem coloredJones_rescale (K : KnotSkeinPairing R q M_K) (u : Rˣ) (n : ℤ) :
    (K.rescale u).coloredJones n = K.coloredJones n := by
  rw [coloredJones_def, rescale_emptyLink, rescale_pair, Units.smul_def, Units.smul_def,
    LinearMap.smul_apply, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, Units.inv_mul, one_mul, ← coloredJones_def]

end Rescale
end Basic

end KnotSkeinPairing

section UnknotAndCabling
variable (R : Type*) [CommRing R] (q : Rˣ)

/-- Underlying `R`-bilinear pairing on `LaurentSkeinModule R × Polynomial R` for the $0$-framed
unknot, evaluating $\pi_{\mathrm{L}}(m)$ and $p$ at $-(q^2 + q^{-2})$. -/
noncomputable def unknotPairMap : LaurentSkeinModule R →ₗ[R] Polynomial R →ₗ[R] R :=
  let ev := Polynomial.aeval (-(((q ^ 2 : Rˣ) : R) + ((q ^ (-2 : ℤ) : Rˣ) : R)))
  LinearMap.mk₂ R (fun m p ↦ ev (laurentRetract R m) * ev p)
    (fun m₁ m₂ p ↦ by rw [map_add, map_add, add_mul])
    (fun c m p ↦ by rw [map_smul, AlgHom.map_smul_of_tower, smul_eq_mul, smul_eq_mul, mul_assoc])
    (fun m p₁ p₂ ↦ by rw [map_add, mul_add])
    (fun c m p ↦ by rw [AlgHom.map_smul_of_tower, smul_eq_mul, smul_eq_mul, mul_left_comm])

@[simp, grind =] theorem unknotPairMap_apply (m : LaurentSkeinModule R) (p : Polynomial R) :
    unknotPairMap R q m p =
      Polynomial.aeval (-(((q ^ 2 : Rˣ) : R) + ((q ^ (-2 : ℤ) : Rˣ) : R))) (laurentRetract R m) *
        Polynomial.aeval (-(((q ^ 2 : Rˣ) : R) + ((q ^ (-2 : ℤ) : Rˣ) : R))) p := rfl

/-- The $0$-framed unknot skein pairing $U$ on `LaurentSkeinModule R`, with empty-link vector
`deltaY R` and evaluation at $y = -(q^2 + q^{-2})$. -/
noncomputable def unknotPairing : KnotSkeinPairing R q (LaurentSkeinModule R) :=
  KnotSkeinPairing.mk (deltaY R) (unknotPairMap R q)
    (by rw [unknotPairMap_apply, laurentRetract_deltaY, map_one, mul_one])
    (fun a ↦ by
      rw [unknotPairMap_apply, unknotPairMap_apply, laurentRetract_deltaY, map_one, one_mul,
        mul_one, op_smul_polynomial_def, solidTorusAct_def, laurentEmbed_one])

@[simp, grind =] theorem unknotPairing_emptyLink : (unknotPairing R q).emptyLink = deltaY R := rfl

@[simp, grind =] theorem unknotPairing_pair : (unknotPairing R q).pair = unknotPairMap R q := rfl

/-- Colored Jones invariant of the $0$-framed unknot:
$J_n(U; q) = S_{n-1}(-(q^2 + q^{-2}))$. -/
@[simp, grind =]
theorem coloredJones_unknotPairing (n : ℤ) :
    (unknotPairing R q).coloredJones n =
      (Polynomial.Chebyshev.S R (n - 1)).eval
        (-(((q ^ 2 : Rˣ) : R) + ((q ^ (-2 : ℤ) : Rˣ) : R))) := by
  rw [KnotSkeinPairing.coloredJones_def, unknotPairing_emptyLink, unknotPairing_pair,
    unknotPairMap_apply, laurentRetract_deltaY, map_one, one_mul, Polynomial.aeval_eq_sum_range,
    Polynomial.eval_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]

/-- Quantum-integer identity for the $0$-framed unknot colored Jones polynomial:
$(q^2 - q^{-2}) J_n(U; q) = (-1)^{n-1} (q^{2n} - q^{-2n})$ for all $n \in \mathbb{Z}$. -/
theorem coloredJones_unknotPairing_mul_sub (n : ℤ) :
    (((q ^ 2 : Rˣ) : R) - ((q ^ (-2 : ℤ) : Rˣ) : R)) * (unknotPairing R q).coloredJones n =
      (((-1 : Rˣ) ^ (n - 1) : Rˣ) : R) *
        (((q ^ (2 * n) : Rˣ) : R) - ((q ^ (-(2 * n)) : Rˣ) : R)) := by
  rw [coloredJones_unknotPairing]
  have hL := congrArg (LaurentPolynomial.eval₂ (RingHom.id R) (-(q ^ 2 : Rˣ)))
    (Polynomial.Chebyshev.T_sub_T_neg_mul_eval₂_S_add_T_neg (R := R) (n - 1))
  rw [map_mul, map_sub, map_sub, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T,
    LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T] at hL
  have hinv : (-(q ^ 2 : Rˣ))⁻¹ = -(q ^ (-2 : ℤ) : Rˣ) := by ext; simp [zpow_neg, zpow_ofNat]
  have hev :
      LaurentPolynomial.eval₂ (RingHom.id R) (-(q ^ 2 : Rˣ))
          (Polynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))
            (Polynomial.Chebyshev.S R (n - 1))) =
        (Polynomial.Chebyshev.S R (n - 1)).eval
          (-(((q ^ 2 : Rˣ) : R) + ((q ^ (-2 : ℤ) : Rˣ) : R))) := by
    rw [Polynomial.hom_eval₂, Polynomial.eval]
    congr 1
    · ext r; simp
    · simp only [map_add, LaurentPolynomial.eval₂_T, zpow_one, zpow_neg_one, hinv, Units.val_neg]
      ring
  rw [hev, zpow_one, zpow_neg_one, hinv, Units.val_neg, Units.val_neg] at hL
  have hmul : (-(q ^ 2 : Rˣ) : Rˣ) = (-1 : Rˣ) * (q ^ (2 : ℤ)) := by ext; simp [zpow_ofNat]
  have hneg1 : ((-1 : Rˣ)⁻¹ : Rˣ) = -1 := by ext; simp
  have hp1 : (((-(q ^ 2 : Rˣ)) ^ (n - 1 + 1) : Rˣ) : R) =
      (((-1 : Rˣ) ^ n : Rˣ) : R) * ((q ^ (2 * n) : Rˣ) : R) := by
    rw [sub_add_cancel, hmul, mul_zpow, ← zpow_mul, Units.val_mul]
  have hp2 : (((-(q ^ 2 : Rˣ)) ^ (-(n - 1 + 1)) : Rˣ) : R) =
      (((-1 : Rˣ) ^ n : Rˣ) : R) * ((q ^ (-(2 * n)) : Rˣ) : R) := by
    rw [sub_add_cancel, hmul, mul_zpow, zpow_neg (-1 : Rˣ), ← inv_zpow, hneg1, ← zpow_mul,
      mul_neg, Units.val_mul]
  have hsign : (((-1 : Rˣ) ^ (n - 1) : Rˣ) : R) = -(((-1 : Rˣ) ^ n : Rˣ) : R) := by
    rw [show n - 1 = n + (-1 : ℤ) by ring, zpow_add, zpow_neg_one, hneg1, Units.val_mul,
      Units.val_neg, Units.val_one]; ring
  rw [hp1, hp2] at hL; rw [hsign]; linear_combination -hL

/-- `KnotSkeinPairing ℚ 1 (LaurentSkeinModule ℚ)` is nontrivial, witnessed by rescaling
`unknotPairing ℚ 1` by the unit `2 : ℚˣ`. -/
noncomputable instance instNontrivialKnotSkeinPairingRat :
    Nontrivial (KnotSkeinPairing ℚ 1 (LaurentSkeinModule ℚ)) := by
  refine ⟨⟨unknotPairing ℚ 1, (unknotPairing ℚ 1).rescale (Units.mk0 2 two_ne_zero), fun h ↦ ?_⟩⟩
  have he : (unknotPairing ℚ 1).emptyLink 1 =
      ((unknotPairing ℚ 1).rescale (Units.mk0 2 two_ne_zero)).emptyLink 1 :=
    congrArg (fun K ↦ K.emptyLink 1) h
  rw [KnotSkeinPairing.rescale_emptyLink, unknotPairing_emptyLink, Units.smul_def,
    Units.val_mk0, Finsupp.smul_apply, deltaY_def, Finsupp.sub_apply, basisY_def, basisY_def] at he
  norm_num at he

/-- Non-tautology witness for `IsKnotSkeinPairing`: there exists an `R`-bilinear pairing on
`LaurentSkeinModule ℤ` satisfying normalization `B (deltaY ℤ) 1 = 1` that violates
boundary-pushing balance. -/
theorem exists_pair_one_not_isKnotSkeinPairing :
    ∃ B : LaurentSkeinModule ℤ →ₗ[ℤ] Polynomial ℤ →ₗ[ℤ] ℤ,
      B (deltaY ℤ) 1 = 1 ∧ ¬ IsKnotSkeinPairing ℤ 1 (deltaY ℤ) B := by
  let ev1 : Polynomial ℤ →ₐ[ℤ] ℤ := Polynomial.aeval 1
  let ev0 : Polynomial ℤ →ₐ[ℤ] ℤ := Polynomial.aeval 0
  let B : LaurentSkeinModule ℤ →ₗ[ℤ] Polynomial ℤ →ₗ[ℤ] ℤ :=
    LinearMap.mk₂ ℤ (fun m p ↦ ev1 (laurentRetract ℤ m) * ev0 p)
      (fun m₁ m₂ p ↦ by rw [map_add, map_add, add_mul])
      (fun c m p ↦ by rw [map_smul, AlgHom.map_smul_of_tower, smul_eq_mul, smul_eq_mul, mul_assoc])
      (fun m p₁ p₂ ↦ by rw [map_add, mul_add])
      (fun c m p ↦ by rw [AlgHom.map_smul_of_tower, smul_eq_mul, smul_eq_mul, mul_left_comm])
  refine ⟨B, by simp [B, ev1, ev0], fun ⟨_, hbal⟩ ↦ ?_⟩
  have h := hbal (TorusSkein.longitude ℤ 1)
  have hlhs : B (MulOpposite.op (TorusSkein.longitude ℤ 1) • deltaY ℤ) 1 = 1 := by
    have hact : MulOpposite.op (TorusSkein.longitude ℤ 1) • deltaY ℤ =
        basisY ℤ 2 - basisY ℤ (-2) := by
      have hS := laurentEmbed_chebyshev_S ℤ 1 1
      rw [Polynomial.Chebyshev.S_one, laurentEmbed_def, Polynomial.aeval_X] at hS
      simpa using hS
    rw [hact]; simp [B, ev1, ev0]
  have hrhs :
      B (deltaY ℤ) (MulOpposite.op (TorusSkein.longitude ℤ 1) • (1 : Polynomial ℤ)) = 0 := by
    have hx : TorusSkein.longitude ℤ 1 =
        Polynomial.aeval (TorusSkein.longitude ℤ 1) (X : Polynomial ℤ) :=
      (Polynomial.aeval_X (TorusSkein.longitude ℤ 1)).symm
    have hact : MulOpposite.op (TorusSkein.longitude ℤ 1) • (1 : Polynomial ℤ) = X := by
      rw [op_smul_polynomial_def, hx, solidTorusAct_one_aeval_longitude]
    rw [hact]; simp [B, ev1, ev0]
  rw [hlhs, hrhs] at h; exact one_ne_zero h

/-- Basis scaling operator $Y^k \mapsto (-q)^{w(k^2 - 1)} Y^k$ on `LaurentSkeinModule R` for an
integer framing offset `w : ℤ`. -/
noncomputable def laurentFramingScale (w : ℤ) :
    LaurentSkeinModule R →ₗ[R] LaurentSkeinModule R :=
  Finsupp.linearCombination R fun k : ℤ ↦ ((-q) ^ (w * (k ^ 2 - 1)) : Rˣ) • basisY R k

/-- Definitional formula for the diagonal framing scaling map `laurentFramingScale`. -/
theorem laurentFramingScale_def (w : ℤ) :
    laurentFramingScale R q w =
      Finsupp.linearCombination R fun k : ℤ ↦ ((-q) ^ (w * (k ^ 2 - 1)) : Rˣ) • basisY R k := rfl

@[simp, grind =] theorem laurentFramingScale_basisY (w k : ℤ) :
    laurentFramingScale R q w (basisY R k) = ((-q) ^ (w * (k ^ 2 - 1)) : Rˣ) • basisY R k := by
  rw [laurentFramingScale_def, basisY_def, Finsupp.linearCombination_single, one_smul, ← basisY_def]

/-- The framing twist operator $\tau_{q, w} : R[u] \to R[u]$ (`w : ℤ`), defined by conjugating
`laurentFramingScale R q w` via `laurentEmbed R q` and `laurentRetract R`. -/
noncomputable def framingTwist (w : ℤ) : Polynomial R →ₗ[R] Polynomial R :=
  laurentRetract R ∘ₗ laurentFramingScale R q w ∘ₗ laurentEmbed R q

/-- Definitional factorization of the framing twist operator `framingTwist`. -/
theorem framingTwist_def (w : ℤ) :
    framingTwist R q w = laurentRetract R ∘ₗ laurentFramingScale R q w ∘ₗ laurentEmbed R q := rfl

/-- Quadratic Casimir eigenvalue of `framingTwist` on Chebyshev polynomials:
$\tau_{q, w}(S_{n-1}(u)) = (-q)^{w(n^2 - 1)} S_{n-1}(u)$ for all $w, n \in \mathbb{Z}$. -/
@[simp, grind =]
theorem framingTwist_chebyshev_S (w n : ℤ) :
    framingTwist R q w (Polynomial.Chebyshev.S R (n - 1)) =
      ((-q) ^ (w * (n ^ 2 - 1)) : Rˣ) • Polynomial.Chebyshev.S R (n - 1) := by
  rw [framingTwist_def, LinearMap.comp_apply, LinearMap.comp_apply, laurentEmbed_chebyshev_S,
    sub_add_cancel, map_sub, laurentFramingScale_basisY, laurentFramingScale_basisY, neg_sq,
    Units.smul_def, Units.smul_def, ← smul_sub, map_smul, ← Units.smul_def,
    laurentRetract_sub_basisY]

/-- Composition law for framing twists:
$\tau_{q, w_1} \circ \tau_{q, w_2} = \tau_{q, w_1 + w_2}$. -/
@[simp, grind =]
theorem framingTwist_comp (w₁ w₂ : ℤ) :
    framingTwist R q w₁ ∘ₗ framingTwist R q w₂ = framingTwist R q (w₁ + w₂) := by
  refine LinearMap.ext fun p ↦ Submodule.span_induction ?_ (by simp)
    (fun f g _ _ hf hg ↦ by rw [map_add, map_add, hf, hg])
    (fun c f _ hf ↦ by rw [map_smul, map_smul, hf]) (mem_span_chebyshev_S_nat R p)
  rintro _ ⟨d, rfl⟩
  change framingTwist R q w₁ (framingTwist R q w₂ (Polynomial.Chebyshev.S R (d : ℤ))) =
    framingTwist R q (w₁ + w₂) (Polynomial.Chebyshev.S R (d : ℤ))
  have hd : (d : ℤ) = ((d : ℤ) + 1) - 1 := by ring
  rw [hd, framingTwist_chebyshev_S, Units.smul_def, map_smul, framingTwist_chebyshev_S,
    framingTwist_chebyshev_S, Units.smul_def, Units.smul_def, smul_smul, ← Units.val_mul,
    ← zpow_add]
  have hw : w₂ * (((d : ℤ) + 1) ^ 2 - 1) + w₁ * (((d : ℤ) + 1) ^ 2 - 1) =
      (w₁ + w₂) * (((d : ℤ) + 1) ^ 2 - 1) := by ring
  rw [hw]

/-- Curve evaluation `R`-algebra homomorphism $\mathrm{ev}_{(r,s)_T} : R[u] \to K_q(T^2)$ sending
$u \mapsto (r, s)_T$. -/
noncomputable def curveEvalAlgHom (r s : ℤ) : Polynomial R →ₐ[R] TorusSkein R q :=
  Polynomial.aeval (TorusSkein.curve R q r s)

/-- Definitional formula identifying `curveEvalAlgHom` with `Polynomial.aeval`. -/
theorem curveEvalAlgHom_def (r s : ℤ) :
    curveEvalAlgHom R q r s = Polynomial.aeval (TorusSkein.curve R q r s) := rfl

@[simp, grind =] theorem curveEvalAlgHom_X (r s : ℤ) :
    curveEvalAlgHom R q r s X = TorusSkein.curve R q r s := by simp [curveEvalAlgHom]

/-- Composite algebraic cabling operator $\Gamma^{\mathrm{alg}}_{r,s} : R[u] \to R[y]$ sending
$f \mapsto 1 \cdot \mathrm{ev}_{(r,s)_T}(f)$. -/
noncomputable def algCablingOp (r s : ℤ) : Polynomial R →ₗ[R] Polynomial R :=
  laurentRetract R ∘ₗ (laurentRightAct R q).flip (deltaY R) ∘ₗ (curveEvalAlgHom R q r s).toLinearMap

/-- Evaluation formula for the algebraic cabling operator `algCablingOp`. -/
theorem algCablingOp_def (r s : ℤ) (f : Polynomial R) :
    algCablingOp R q r s f = MulOpposite.op (curveEvalAlgHom R q r s f) • (1 : Polynomial R) := by
  rw [op_smul_polynomial_def, solidTorusAct_def, laurentEmbed_one]; rfl

/-- Composite topological cabling operator $\Gamma^{\mathrm{top}}_{r,s} : R[u] \to R[y]$ sending
$f \mapsto 1 \cdot \mathrm{ev}_{(r,s)_T}(\tau_{q, r s}(f))$. -/
noncomputable def topCablingOp (r s : ℤ) : Polynomial R →ₗ[R] Polynomial R :=
  algCablingOp R q r s ∘ₗ framingTwist R q (r * s)

/-- Evaluation formula for the topological cabling operator `topCablingOp`. -/
theorem topCablingOp_def (r s : ℤ) (f : Polynomial R) :
    topCablingOp R q r s f =
      MulOpposite.op (curveEvalAlgHom R q r s (framingTwist R q (r * s) f)) • (1 : Polynomial R) :=
  algCablingOp_def R q r s (framingTwist R q (r * s) f)

/-- Relation between `topCablingOp` and `algCablingOp` on Chebyshev polynomials:
$\Gamma^{\mathrm{top}}_{r,s}(S_{n-1}) =
(-q)^{r s(n^2 - 1)} \Gamma^{\mathrm{alg}}_{r,s}(S_{n-1})$. -/
@[simp, grind =]
theorem topCablingOp_chebyshev_S_eq_smul_algCablingOp (r s n : ℤ) :
    topCablingOp R q r s (Polynomial.Chebyshev.S R (n - 1)) =
      ((-q) ^ (r * s * (n ^ 2 - 1)) : Rˣ) •
        algCablingOp R q r s (Polynomial.Chebyshev.S R (n - 1)) := by
  rw [topCablingOp, LinearMap.comp_apply, framingTwist_chebyshev_S, Units.smul_def, map_smul,
    ← Units.smul_def]

private theorem laurentRightAct_aeval_chebyshev_S (r s : ℤ) (n : ℕ) :
    laurentRightAct R q
        (Polynomial.aeval (TorusSkein.curve R q r s)
          (Polynomial.Chebyshev.S R ((n : ℤ) - 1))) =
      ∑ i ∈ Finset.range n,
        quantumTorusOp R q ((2 * (i : ℤ) - ((n : ℤ) - 1)) * r)
          ((2 * (i : ℤ) - ((n : ℤ) - 1)) * s) := by
  have hC (d : ℤ) :
      laurentRightAct R q
          (Polynomial.aeval (TorusSkein.curve R q r s) (Polynomial.Chebyshev.C R d)) =
        quantumTorusOp R q (d * r) (d * s) + quantumTorusOp R q (-(d * r)) (-(d * s)) := by
    rw [TorusSkein.aeval_chebyshev_C_curve, laurentRightAct_curve, laurentCurveOp_def]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · simp
    · have hm := ih m (by omega)
      have hstep : Polynomial.Chebyshev.S R (((m + 2 : ℕ) : ℤ) - 1) =
          Polynomial.Chebyshev.S R ((m : ℤ) - 1) + Polynomial.Chebyshev.C R ((m : ℤ) + 1) := by
        have h2 := Polynomial.Chebyshev.S_add_two R ((m : ℤ) - 1)
        rw [show ((m : ℤ) - 1) + 2 = (m : ℤ) + 1 by ring, sub_add_cancel] at h2
        rw [show ((m + 2 : ℕ) : ℤ) - 1 = (m : ℤ) + 1 by push_cast; ring]
        linear_combination Polynomial.Chebyshev.S_eq_X_mul_S_add_C R m - h2
      rw [hstep, map_add, map_add, hm, hC ((m : ℤ) + 1), Finset.sum_range_succ,
        Finset.sum_range_succ']
      have hshift :
          ∑ k ∈ Finset.range m,
              quantumTorusOp R q ((2 * ((k + 1 : ℕ) : ℤ) - (((m + 2 : ℕ) : ℤ) - 1)) * r)
                ((2 * ((k + 1 : ℕ) : ℤ) - (((m + 2 : ℕ) : ℤ) - 1)) * s) =
            ∑ k ∈ Finset.range m,
              quantumTorusOp R q ((2 * (k : ℤ) - ((m : ℤ) - 1)) * r)
                ((2 * (k : ℤ) - ((m : ℤ) - 1)) * s) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1 <;> push_cast <;> ring
      have hb : quantumTorusOp R q ((2 * ((0 : ℕ) : ℤ) - (((m + 2 : ℕ) : ℤ) - 1)) * r)
          ((2 * ((0 : ℕ) : ℤ) - (((m + 2 : ℕ) : ℤ) - 1)) * s) =
          quantumTorusOp R q (-(((m : ℤ) + 1) * r)) (-(((m : ℤ) + 1) * s)) := by
        congr 1 <;> push_cast <;> ring
      have ht : quantumTorusOp R q ((2 * ((m + 1 : ℕ) : ℤ) - (((m + 2 : ℕ) : ℤ) - 1)) * r)
          ((2 * ((m + 1 : ℕ) : ℤ) - (((m + 2 : ℕ) : ℤ) - 1)) * s) =
          quantumTorusOp R q (((m : ℤ) + 1) * r) (((m : ℤ) + 1) * s) := by
        congr 1 <;> push_cast <;> ring
      rw [hshift, hb, ht]; abel

/-- Index set $I_n = \{2i - (n - 1) : 0 \le i < n\} \subset \mathbb{Z}$ of doubled half-integers
appearing in Morton's cabling formula (`n : ℕ`). -/
def cablingIndexSet (n : ℕ) : Finset ℤ :=
  (Finset.range n).image fun i : ℕ ↦ 2 * (i : ℤ) - ((n : ℤ) - 1)

/-- Definitional image formula for the Morton cabling index set `cablingIndexSet`. -/
theorem cablingIndexSet_def (n : ℕ) :
    cablingIndexSet n = (Finset.range n).image fun i : ℕ ↦ 2 * (i : ℤ) - ((n : ℤ) - 1) := rfl

@[simp, grind =]
theorem sum_cablingIndexSet {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℤ → M) :
    ∑ k ∈ cablingIndexSet n, f k = ∑ i ∈ Finset.range n, f (2 * (i : ℤ) - ((n : ℤ) - 1)) := by
  rw [cablingIndexSet_def, Finset.sum_image]
  intro i _ j _ hij
  change 2 * (i : ℤ) - ((n : ℤ) - 1) = 2 * (j : ℤ) - ((n : ℤ) - 1) at hij
  omega

/-- Explicit Chebyshev expansion of the topological cabling operator:
$\Gamma^{\mathrm{top}}_{r,s}(S_{n-1}(u)) = (-1)^{(n-1)r} (-q)^{r s(n^2 - 1)}
\sum_{k \in I_n} q^{-k r (s k + 2)} S_{s k}(y)$ for all $r, s \in \mathbb{Z}$
and $n \in \mathbb{N}$. -/
theorem topCablingOp_chebyshev_S (r s : ℤ) (n : ℕ) :
    topCablingOp R q r s (Polynomial.Chebyshev.S R ((n : ℤ) - 1)) =
      (((-1 : Rˣ) ^ (((n : ℤ) - 1) * r) * (-q) ^ (r * s * ((n : ℤ) ^ 2 - 1)) : Rˣ) •
        ∑ k ∈ cablingIndexSet n,
          (q ^ (-k * r * (s * k + 2)) : Rˣ) • Polynomial.Chebyshev.S R (s * k)) := by
  rw [topCablingOp_chebyshev_S_eq_smul_algCablingOp, algCablingOp_def, curveEvalAlgHom_def,
    op_smul_polynomial_def, solidTorusAct_def, laurentEmbed_one, op_smul_laurent_def,
    laurentRightAct_aeval_chebyshev_S, deltaY_def, map_sub, LinearMap.sum_apply,
    LinearMap.sum_apply]
  have hflip :
      ∑ i ∈ Finset.range n,
          quantumTorusOp R q ((2 * (i : ℤ) - ((n : ℤ) - 1)) * r)
            ((2 * (i : ℤ) - ((n : ℤ) - 1)) * s) (basisY R (-1)) =
        ∑ i ∈ Finset.range n,
          quantumTorusOp R q (-((2 * (i : ℤ) - ((n : ℤ) - 1)) * r))
            (-((2 * (i : ℤ) - ((n : ℤ) - 1)) * s)) (basisY R (-1)) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < n := Finset.mem_range.mp hi
    have hsub : ((n - 1 - i : ℕ) : ℤ) = (n : ℤ) - 1 - (i : ℤ) := by omega
    congr 2 <;> rw [hsub] <;> ring
  rw [hflip, ← Finset.sum_sub_distrib, map_sum, sum_cablingIndexSet, mul_comm ((-1 : Rˣ) ^ _),
    ← smul_smul]
  refine congrArg (fun p : Polynomial R ↦ ((-q) ^ (r * s * ((n : ℤ) ^ 2 - 1)) : Rˣ) • p) ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set k : ℤ := 2 * (i : ℤ) - ((n : ℤ) - 1)
  rw [quantumTorusOp_basisY, quantumTorusOp_basisY]
  have hsign1 : ((-1 : Rˣ) ^ (k * r) : Rˣ) = (-1 : Rˣ) ^ (((n : ℤ) - 1) * r) := by
    rw [show k * r = ((n : ℤ) - 1) * r + (2 : ℤ) * (((i : ℤ) - ((n : ℤ) - 1)) * r) by
          simp only [k]; ring,
      zpow_add, zpow_mul (-1 : Rˣ) 2, show ((-1 : Rˣ) ^ (2 : ℤ) : Rˣ) = 1 by ext; simp,
      one_zpow, mul_one]
  have hsign2 : ((-1 : Rˣ) ^ (-(k * r)) : Rˣ) = (-1 : Rˣ) ^ (((n : ℤ) - 1) * r) := by
    rw [zpow_neg, ← inv_zpow, show (-1 : Rˣ)⁻¹ = -1 by ext; simp, hsign1]
  rw [hsign1, hsign2, show -(k * r) * (k * s + 2 * 1) = -k * r * (s * k + 2) by ring,
    show -(-(k * r)) * (-(k * s) + 2 * -1) = -k * r * (s * k + 2) by ring,
    show 1 + k * s = s * k + 1 by ring, show -1 + -(k * s) = -(s * k + 1) by ring,
    Units.smul_def, Units.smul_def, ← smul_sub, map_smul, ← Units.smul_def,
    laurentRetract_sub_basisY, add_sub_cancel_right, smul_smul]

/-- The topological $(r, s)$-cabled colored Jones invariant
$J_n(K^{\mathrm{top}}_{r,s}; q) =
\langle \varnothing_K, \Gamma^{\mathrm{top}}_{r,s}(S_{n-1}) \rangle_K$. -/
noncomputable def cabledColoredJones {M_K : Type*} [AddCommGroup M_K] [Module R M_K]
    [Module (TorusSkein R q)ᵐᵒᵖ M_K] (K : KnotSkeinPairing R q M_K) (r s : ℤ) (n : ℕ) : R :=
  K.pair K.emptyLink (topCablingOp R q r s (Polynomial.Chebyshev.S R ((n : ℤ) - 1)))

/-- Definitional formula for the topological cabled colored Jones invariant. -/
theorem cabledColoredJones_def {M_K : Type*} [AddCommGroup M_K] [Module R M_K]
    [Module (TorusSkein R q)ᵐᵒᵖ M_K] (K : KnotSkeinPairing R q M_K) (r s : ℤ) (n : ℕ) :
    cabledColoredJones R q K r s n =
      K.pair K.emptyLink (topCablingOp R q r s (Polynomial.Chebyshev.S R ((n : ℤ) - 1))) := rfl

/-- Morton's satellite cabling summation formula for the colored Jones polynomial (`n : ℕ`):
$J_n(K^{\mathrm{top}}_{r,s}; q) = (-1)^{(n-1)r} (-q)^{r s(n^2 - 1)}
\sum_{k \in I_n} q^{-k r (s k + 2)} J_{s k + 1}(K; q)$. -/
theorem cabledColoredJones_eq_sum {M_K : Type*} [AddCommGroup M_K] [Module R M_K]
    [Module (TorusSkein R q)ᵐᵒᵖ M_K] (K : KnotSkeinPairing R q M_K) (r s : ℤ) (n : ℕ) :
    cabledColoredJones R q K r s n =
      (((-1 : Rˣ) ^ (((n : ℤ) - 1) * r) : Rˣ) : R) *
        ((((-q) ^ (r * s * ((n : ℤ) ^ 2 - 1)) : Rˣ) : R) *
          ∑ k ∈ cablingIndexSet n,
            (((q ^ (-k * r * (s * k + 2)) : Rˣ) : R) * K.coloredJones (s * k + 1))) := by
  rw [cabledColoredJones_def, topCablingOp_chebyshev_S, Units.smul_def, map_smul, smul_eq_mul,
    Units.val_mul, mul_assoc, map_sum]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Units.smul_def, map_smul, smul_eq_mul, KnotSkeinPairing.coloredJones_def,
    add_sub_cancel_right]

/-- Concrete parity-sign necessity witness on the $0$-framed unknot at $R = \mathbb{Z}$, $q = 1$,
$n = 2$, $r = 1$, $s = 0$: `cabledColoredJones ℤ 1 (unknotPairing ℤ 1) 1 0 2 = -2`, strictly
differing from the unsigned sum `+2`. -/
theorem cabledColoredJones_unknot_sign_necessary :
    cabledColoredJones ℤ 1 (unknotPairing ℤ 1) 1 0 2 = -2 ∧
      ((((-1 : ℤˣ) ^ ((1 : ℤ) * (0 : ℤ) * ((2 : ℤ) ^ 2 - 1)) : ℤˣ) : ℤ) *
          ∑ k ∈ cablingIndexSet 2, (unknotPairing ℤ 1).coloredJones (0 * k + 1)) = 2 ∧
      cabledColoredJones ℤ 1 (unknotPairing ℤ 1) 1 0 2 ≠
        ((((-1 : ℤˣ) ^ ((1 : ℤ) * (0 : ℤ) * ((2 : ℤ) ^ 2 - 1)) : ℤˣ) : ℤ) *
          ∑ k ∈ cablingIndexSet 2, (unknotPairing ℤ 1).coloredJones (0 * k + 1)) := by
  have hc : cabledColoredJones ℤ 1 (unknotPairing ℤ 1) 1 0 2 = -2 := by
    rw [cabledColoredJones_eq_sum, sum_cablingIndexSet]; simp
  have hu :
      ((((-1 : ℤˣ) ^ ((1 : ℤ) * (0 : ℤ) * ((2 : ℤ) ^ 2 - 1)) : ℤˣ) : ℤ) *
          ∑ k ∈ cablingIndexSet 2, (unknotPairing ℤ 1).coloredJones (0 * k + 1)) = 2 := by
    rw [sum_cablingIndexSet]; simp
  exact ⟨hc, hu, by rw [hc, hu]; decide⟩

end UnknotAndCabling

end KnotTheory
