/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Curves.Clifford

/-!
# Strict Clifford Bound on Algebraic Curves

This module develops the strict Clifford bound on algebraic curves over a field `k`: the
property `HasStrictCliffordBound k X` asserting that every Clifford-contributing invertible sheaf
`L` on `X` ($h^0_k(X, L) \ge 2$ and $h^1_k(X, L) \ge 2$) satisfies $\mathrm{cliff}_k(L) \ge 1$.
On a regular proper curve over `k` with `k` integrally closed in $k(X)$, this yields the strict
bound $2 h^0_k(X, L) \le \deg_k(L) + 1$ across the special degree window
$1 \le \deg_k(L) \le 2g - 3$. All results are proved unconditionally under standard Lean axioms.

## Main definitions

All public declarations live in `namespace PaperLib.AlgebraicGeometry.Curves.StrictClifford`:

* `HasStrictCliffordBound`: predicate asserting that every Clifford-contributing invertible sheaf
  `L` on `X` has Clifford index at least `1`.

## Main results

* `hasStrictCliffordBound_def`, `hasStrictCliffordBound_iff`,
  `hasStrictCliffordBound_iff_two_mul_h0_lt`: unfolding and degree-bound characterizations of
  `HasStrictCliffordBound`.
* `two_mul_h0_le_eulerDegree_add_one_of_isCliffordContributing`,
  `two_mul_h0_le_eulerDegree_add_one`, `h0_le_half_succ`: strict Clifford bounds on
  Clifford-contributing bundles and across $1 \le \deg_k(L) \le 2g - 3$.
* `hasStrictCliffordBound_projectiveLine`: positive witness showing $\mathbb{P}^1_k$ satisfies
  `HasStrictCliffordBound`.
* `not_hasStrictCliffordBound_hyperellipticSepticCurve_rat`: negative witness showing the
  genus-`3` hyperelliptic curve $y^2 = x^7 - 1$ over `ℚ` fails `HasStrictCliffordBound`.

## References

* E. Arbarello, M. Cornalba, P. A. Griffiths, and J. Harris, *Geometry of Algebraic Curves:
  Volume I*, Grundlehren der mathematischen Wissenschaften **267**, Springer-Verlag, New York,
  1985, doi:10.1007/978-1-4757-5323-3.
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer-Verlag,
  New York, 1977, doi:10.1007/978-1-4757-3849-0.

## Tags

algebraic curve, Clifford index, strict Clifford bound, non-hyperelliptic curve, Riemann–Roch
-/

universe u

namespace PaperLib.AlgebraicGeometry.Curves.StrictClifford

open CategoryTheory _root_.AlgebraicGeometry

section StrictClifford

/-- A scheme `X` over `k` satisfies the **strict Clifford bound** (characterizing
non-hyperelliptic curves when Clifford-contributing bundles exist) if every Clifford-contributing
invertible sheaf `L` on `X` satisfies $\mathrm{cliff}_k(L) \ge 1$. -/
public def HasStrictCliffordBound (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] : Prop :=
  ∀ L : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
    L.IsCliffordContributing k → 1 ≤ L.cliffordIndex k

/-- Definitional unfolding identity for `HasStrictCliffordBound`. -/
public theorem hasStrictCliffordBound_def (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] :
    HasStrictCliffordBound k X =
      ∀ L : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
        L.IsCliffordContributing k → 1 ≤ L.cliffordIndex k := by
  rfl

/-- A scheme `X` over `k` satisfies `HasStrictCliffordBound` iff every Clifford-contributing
invertible sheaf `L` has Clifford index at least `1`. -/
@[grind =]
public theorem hasStrictCliffordBound_iff (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] :
    HasStrictCliffordBound k X ↔
      ∀ L : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
        L.IsCliffordContributing k → 1 ≤ L.cliffordIndex k := by
  exact Iff.rfl

/-- Equivalent formulation: `HasStrictCliffordBound k X` holds iff every Clifford-contributing
invertible sheaf `L` satisfies $2 h^0_k(X, L) < \deg_k(L) + 2$. -/
public theorem hasStrictCliffordBound_iff_two_mul_h0_lt (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] :
    HasStrictCliffordBound k X ↔
      ∀ L : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
        L.IsCliffordContributing k → 2 * (L.h0 k : ℤ) < L.eulerDegree k + 2 :=
  forall_congr' fun L ↦ imp_congr_right fun _ ↦ by
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.cliffordIndex_def]
    omega

section StrictCliffordCurve

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- Under `HasStrictCliffordBound`, every Clifford-contributing invertible sheaf `L` satisfies
$2 h^0_k(X, L) \le \deg_k(L) + 1$. -/
public theorem two_mul_h0_le_eulerDegree_add_one_of_isCliffordContributing
    (hstrict : HasStrictCliffordBound k X) {L : TauCeti.AlgebraicGeometry.InvertibleSheaf X}
    (hL : L.IsCliffordContributing k) : 2 * (L.h0 k : ℤ) ≤ L.eulerDegree k + 1 := by
  have h := (hasStrictCliffordBound_iff_two_mul_h0_lt k X).mp hstrict L hL
  omega

/-- **Strict Clifford bound on curves**: if `X` is a regular proper curve over `k` with `k`
integrally closed in `k(X)` and satisfies `HasStrictCliffordBound k X`, then every invertible
sheaf `L` with $1 \le \deg_k(L) \le 2g - 3$ satisfies $2 h^0_k(X, L) \le \deg_k(L) + 1$. -/
public theorem two_mul_h0_le_eulerDegree_add_one [X.IsCurveOver k]
    [∀ y : TauCeti.AlgebraicGeometry.CodimensionOnePoint X,
      IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
    (hk : IsIntegrallyClosedIn k X.functionField)
    (hstrict : HasStrictCliffordBound k X) {L : TauCeti.AlgebraicGeometry.InvertibleSheaf X}
    (h1 : 1 ≤ L.eulerDegree k) (h2g : L.eulerDegree k ≤ 2 * (X.genus k : ℤ) - 3) :
    2 * (L.h0 k : ℤ) ≤ L.eulerDegree k + 1 := by
  by_cases h0 : 2 ≤ L.h0 k
  · by_cases h1_ge : 2 ≤ L.h1 k
    · exact two_mul_h0_le_eulerDegree_add_one_of_isCliffordContributing hstrict ⟨h0, h1_ge⟩
    · have hrr :=
        TauCeti.AlgebraicGeometry.InvertibleSheaf.h0_sub_h1_eq_eulerDegree_add_one_sub_genus hk L
      omega
  · omega

/-- Natural-number strict Clifford bound: on a regular proper curve satisfying
`HasStrictCliffordBound`, if $\deg_k(L) = d$ with $1 \le d \le 2g - 3$, then
$h^0_k(X, L) \le (d + 1) / 2$. -/
public theorem h0_le_half_succ [X.IsCurveOver k]
    [∀ y : TauCeti.AlgebraicGeometry.CodimensionOnePoint X,
      IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
    (hk : IsIntegrallyClosedIn k X.functionField)
    (hstrict : HasStrictCliffordBound k X) {L : TauCeti.AlgebraicGeometry.InvertibleSheaf X}
    {d : ℕ} (hd : L.eulerDegree k = d) (hd1 : 1 ≤ d)
    (h2g : (d : ℤ) ≤ 2 * (X.genus k : ℤ) - 3) :
    L.h0 k ≤ (d + 1) / 2 := by
  have h := two_mul_h0_le_eulerDegree_add_one hk hstrict (by rw [hd]; omega) (by rw [hd]; omega)
  rw [hd] at h
  omega

end StrictCliffordCurve

/-- Positive witness: $\mathbb{P}^1_k$ satisfies `HasStrictCliffordBound`. -/
public theorem hasStrictCliffordBound_projectiveLine (k : Type u) [Field k] :
    HasStrictCliffordBound k (TauCeti.AlgebraicGeometry.projectiveLine k) :=
  fun L hL ↦ absurd hL (TauCeti.AlgebraicGeometry.projectiveLine.not_isCliffordContributing k L)

/-- Negative witness: the genus-`3` hyperelliptic curve $y^2 = x^7 - 1$ over `ℚ` fails
`HasStrictCliffordBound`. -/
public theorem not_hasStrictCliffordBound_hyperellipticSepticCurve_rat :
    ¬ HasStrictCliffordBound ℚ (TauCeti.AlgebraicGeometry.hyperellipticSepticCurve ℚ) := by
  intro hstrict
  obtain ⟨_, _, _, _, hcliff, hcontrib⟩ :=
    TauCeti.AlgebraicGeometry.isCliffordContributing_hyperellipticSepticPencilSheaf_rat
  have hge :=
    hstrict (TauCeti.AlgebraicGeometry.hyperellipticSepticPencilSheaf ℚ) hcontrib
  omega

end StrictClifford

end PaperLib.AlgebraicGeometry.Curves.StrictClifford
