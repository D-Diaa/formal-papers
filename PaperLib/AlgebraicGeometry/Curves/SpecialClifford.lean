/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Curves.FiniteMorphism
public import PaperLib.AlgebraicGeometry.Curves.SyzygyConjectures
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic

import Mathlib.Tactic.IntervalCases
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.ResidueSequence.Basic

/-!
# Brill–Noether Special Clifford Index, Genus-14 Threshold, and Primitive Line Bundles

This module develops the Brill–Noether special Clifford index $\mathrm{Cliff}_\rho(C)$ and
primitivity of Clifford-computing line bundles on regular proper curves over a field. All results
are proved unconditionally under standard Lean axioms.

1. **Invertible sheaf Brill–Noether number, speciality, and primitivity**:
   `InvertibleSheaf.brillNoetherNumber`, compatibility with `AlgebraicGeometry.brillNoetherNumber`
   via curve Riemann–Roch, Serre duality invariance, automatic Clifford-contribution when
   $\rho_k(L) < 0$, the predicate `InvertibleSheaf.IsBrillNoetherSpecial`, and the primitivity
   predicate `InvertibleSheaf.IsPrimitive` ($L$ and $\omega \otimes L^\vee$ globally generated).
2. **Brill–Noether special Clifford index $\mathrm{Cliff}_\rho(C) \in \mathbb{N}^\infty$**:
   `RegularProperCurveCat.bnCliffordIndexSet`, `RegularProperCurveCat.bnCliffordIndex`
   (taking value `⊤` on Brill–Noether general curves),
   `RegularProperCurveCat.IsBrillNoetherSpecial`, `RegularProperCurveCat.ComputesCliffordIndex`,
   `RegularProperCurveCat.ComputesBNCliffordIndex`, the universal inequality
   $\mathrm{Cliff}(C) \le \mathrm{Cliff}_\rho(C)$, finiteness characterizations, and attainment
   by a Brill–Noether special line bundle.
3. **Maximal Clifford index and the genus-$14$ threshold**:
   pure arithmetic inequalities proving $\rho < 0$ whenever $\mathrm{cliff}(L) < \lfloor (g - 1)/2
   \rfloor$ and $\mathrm{cliff}(L) \le \lfloor (g - 1)/2 \rfloor$ whenever $g < 14$ and $\rho < 0$,
   boundary/sharpness witnesses at $g = 11$ ($r = 2, d = 9$) and $g = 14$ ($r = 3, d = 13$), and
   the curve theorems `bnCliffordIndex_eq_cliffordIndex_of_lt_genericCliffordIndex`,
   `cliffordIndex_eq_genericCliffordIndex_of_lt_bnCliffordIndex`, and
   `fourteen_le_genus_of_cliffordIndex_lt_bnCliffordIndex`.
4. **Basepoint removal and primitivity of Clifford-computing line bundles**:
   `RegularProperCurveCat.exists_basepoint_twist_down` via divisor-sheaf residue morphisms, and
   the resulting primitivity theorems `isPrimitive_of_computesCliffordIndex` and
   `isPrimitive_of_computesBNCliffordIndex`.
5. **Concrete curve witnesses**:
   Brill–Noether special witness $\mathrm{Cliff}_\rho(C) = 0$ on `hyperellipticSepticRegularCurve ℚ`
   attained by `hyperellipticSepticPencilSheaf ℚ`, and Brill–Noether general witness
   $\mathrm{Cliff}_\rho(\mathbb{P}^1_{\mathbb{Q}}) = \top$ on `projectiveLineCurve ℚ` separating
   $(0 : \mathbb{N}^\infty) < \top$ at $g = 0$.

## Main definitions

All definitions below live in `namespace TauCeti.AlgebraicGeometry`:

* `InvertibleSheaf.brillNoetherNumber`: the Brill–Noether number
  $\rho_k(L) = g(X) - h^0_k(X, L) h^1_k(X, L)$.
* `InvertibleSheaf.IsBrillNoetherSpecial`: Clifford-contributing invertible sheaves with
  $\rho_k(L) < 0$.
* `InvertibleSheaf.IsPrimitive`: global generation of both $L$ and $\omega \otimes L^\vee$.
* `RegularProperCurveCat.bnCliffordIndexSet`, `RegularProperCurveCat.bnCliffordIndex`,
  `RegularProperCurveCat.IsBrillNoetherSpecial`: the Brill–Noether special Clifford index
  $\mathrm{Cliff}_\rho(C) \in \mathbb{N}^\infty$ and curve speciality.
* `RegularProperCurveCat.ComputesCliffordIndex`,
  `RegularProperCurveCat.ComputesBNCliffordIndex`: predicates for invertible sheaves realizing
  $\mathrm{Cliff}_k(C)$ and $\mathrm{Cliff}_\rho(C)$.

## Main results

* `InvertibleSheaf.brillNoetherNumber_eq_algebraicGeometry`,
  `InvertibleSheaf.brillNoetherNumber_tensorProduct_dual`,
  `InvertibleSheaf.isCliffordContributing_of_brillNoetherNumber_neg`,
  `InvertibleSheaf.isBrillNoetherSpecial_iff_brillNoetherNumber_neg`,
  `InvertibleSheaf.isPrimitive_tensorProduct_dual_iff`.
* `RegularProperCurveCat.cliffordIndex_le_bnCliffordIndex`,
  `RegularProperCurveCat.bnCliffordIndex_lt_top_iff`,
  `RegularProperCurveCat.bnCliffordIndex_eq_top_iff`,
  `RegularProperCurveCat.exists_computesBNCliffordIndex_of_isBrillNoetherSpecial`.
* `brillNoetherNumber_neg_of_cliffordIndex_lt_generic`,
  `cliffordIndex_le_genericCliffordIndex_of_brillNoetherNumber_neg_of_lt_fourteen`,
  `RegularProperCurveCat.bnCliffordIndex_eq_cliffordIndex_of_lt_genericCliffordIndex`,
  `RegularProperCurveCat.cliffordIndex_eq_genericCliffordIndex_of_lt_bnCliffordIndex`,
  `RegularProperCurveCat.fourteen_le_genus_of_cliffordIndex_lt_bnCliffordIndex`.
* `RegularProperCurveCat.exists_basepoint_twist_down`,
  `RegularProperCurveCat.isPrimitive_of_computesCliffordIndex`,
  `RegularProperCurveCat.isPrimitive_of_computesBNCliffordIndex`.
* `RegularProperCurveCat.bnCliffordIndex_hyperellipticSepticRegularCurve_rat`,
  `RegularProperCurveCat.bnCliffordIndex_projectiveLineCurve_rat`,
  `RegularProperCurveCat.cliffordIndex_lt_bnCliffordIndex_projectiveLineCurve_rat`.

## References

* E. Arbarello, M. Cornalba, P. A. Griffiths, and J. Harris, *Geometry of Algebraic Curves:
  Volume I* (1985), Springer-Verlag, New York, doi:10.1007/978-1-4757-5323-3.
* D. Eisenbud, *The Geometry of Syzygies: A Second Course in Commutative Algebra and Algebraic
  Geometry* (2004), Springer-Verlag, New York, doi:10.1007/b137572.
* D. Eisenbud, H. Lange, G. Martens, and F.-O. Schreyer, *The Clifford dimension of a projective
  curve* (1989), Compositio Math.
* G. Farkas, *Koszul divisors on moduli spaces of curves* (2009), Amer. J. Math.,
  doi:10.1353/ajm.0.0053.
* M. Green and R. Lazarsfeld, *On the projective normality of complete linear series on an
  algebraic curve* (1986), Invent. Math., doi:10.1007/bf01388754.
* R. Lazarsfeld, *Brill–Noether–Petri without degenerations* (1986), J. Differential Geom.,
  doi:10.4310/jdg/1214440116.

## Tags

algebraic curve, Clifford index, Brill-Noether number, Brill-Noether special, primitive line bundle,
basepoint removal, Riemann-Roch, Serre duality
-/

public section

open CategoryTheory Order Polynomial TopologicalSpace _root_.AlgebraicGeometry
open scoped IntermediateField PaperLib.AlgebraicGeometry.Curves

universe u

namespace TauCeti.AlgebraicGeometry

/-! ### 1. Invertible sheaf Brill–Noether number, speciality, and primitivity -/

namespace InvertibleSheaf

section GeneralScheme

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [FiniteDimensional k (Scheme.Modules.Cohomology (trivial X).obj 1)]

/-- The **Brill–Noether number** $\rho_k(L) := g(X) - h^0_k(X, L) \cdot h^1_k(X, L) \in \mathbb{Z}$
of an invertible sheaf `L` on `X` over `k`. On a regular proper curve with exact constant field `k`,
this equals `AlgebraicGeometry.brillNoetherNumber (X.genus k) ((L.h0 k : ℤ) - 1) (L.eulerDegree k)`
(`brillNoetherNumber_eq_algebraicGeometry`). -/
@[expose] noncomputable def brillNoetherNumber (L : InvertibleSheaf X) : ℤ :=
  (X.genus k : ℤ) - (L.h0 k : ℤ) * (L.h1 k : ℤ)

/-- Unfolding identity for `InvertibleSheaf.brillNoetherNumber`. -/
theorem brillNoetherNumber_def (L : InvertibleSheaf X) :
    L.brillNoetherNumber k = (X.genus k : ℤ) - (L.h0 k : ℤ) * (L.h1 k : ℤ) := rfl

/-- An invertible sheaf `L` on `X` is **Brill–Noether special** over `k` if it is
Clifford-contributing ($h^0_k(X, L) \ge 2$ and $h^1_k(X, L) \ge 2$) and has negative Brill–Noether
number $\rho_k(L) < 0$. -/
@[expose] def IsBrillNoetherSpecial (L : InvertibleSheaf X) : Prop :=
  L.IsCliffordContributing k ∧ L.brillNoetherNumber k < 0

/-- Propositional unfolding identity for `InvertibleSheaf.IsBrillNoetherSpecial`. -/
theorem isBrillNoetherSpecial_def (L : InvertibleSheaf X) :
    L.IsBrillNoetherSpecial k = (L.IsCliffordContributing k ∧ L.brillNoetherNumber k < 0) := rfl

/-- Characterization of `InvertibleSheaf.IsBrillNoetherSpecial`. -/
@[simp, grind =]
theorem isBrillNoetherSpecial_iff {L : InvertibleSheaf X} :
    L.IsBrillNoetherSpecial k ↔ L.IsCliffordContributing k ∧ L.brillNoetherNumber k < 0 := Iff.rfl

variable {k}

/-- Every Brill–Noether special invertible sheaf is Clifford-contributing. -/
theorem IsBrillNoetherSpecial.isCliffordContributing {L : InvertibleSheaf X}
    (hL : L.IsBrillNoetherSpecial k) : L.IsCliffordContributing k := hL.1

/-- Every Brill–Noether special invertible sheaf has negative Brill–Noether number. -/
theorem IsBrillNoetherSpecial.brillNoetherNumber_neg {L : InvertibleSheaf X}
    (hL : L.IsBrillNoetherSpecial k) : L.brillNoetherNumber k < 0 := hL.2

/-- Isomorphism invariance of `brillNoetherNumber` across `L.obj ≅ M.obj`. -/
theorem brillNoetherNumber_congr {L M : InvertibleSheaf X} (e : L.obj ≅ M.obj) :
    L.brillNoetherNumber k = M.brillNoetherNumber k := by
  rw [brillNoetherNumber_def, brillNoetherNumber_def, h0_congr e, h1_congr e]

/-- Isomorphism invariance of `IsBrillNoetherSpecial` across `L.obj ≅ M.obj`. -/
theorem isBrillNoetherSpecial_congr {L M : InvertibleSheaf X} (e : L.obj ≅ M.obj) :
    L.IsBrillNoetherSpecial k ↔ M.IsBrillNoetherSpecial k := by
  rw [isBrillNoetherSpecial_iff, isBrillNoetherSpecial_iff, isCliffordContributing_congr e,
    brillNoetherNumber_congr e]

end GeneralScheme

section Primitivity

variable {X : Scheme.{u}}

/-- An invertible sheaf `L` on `X` is **primitive** with respect to a dualizing sheaf `ω` if both
`L` and its residual twist $\omega \otimes L^\vee$ are globally generated (basepoint-free). -/
@[expose] def IsPrimitive (ω L : InvertibleSheaf X) : Prop :=
  L.IsGloballyGenerated ∧ (tensorProduct ω L.dual).IsGloballyGenerated

/-- Propositional unfolding identity for `InvertibleSheaf.IsPrimitive`. -/
theorem isPrimitive_def (ω L : InvertibleSheaf X) :
    IsPrimitive ω L = (L.IsGloballyGenerated ∧ (tensorProduct ω L.dual).IsGloballyGenerated) := rfl

/-- Characterization of `InvertibleSheaf.IsPrimitive`. -/
@[simp, grind =]
theorem isPrimitive_iff {ω L : InvertibleSheaf X} :
    IsPrimitive ω L ↔ L.IsGloballyGenerated ∧ (tensorProduct ω L.dual).IsGloballyGenerated :=
  Iff.rfl

/-- Isomorphism invariance of `IsPrimitive` across `ω₁.obj ≅ ω₂.obj` and `L₁.obj ≅ L₂.obj`. -/
theorem isPrimitive_congr {ω₁ ω₂ L₁ L₂ : InvertibleSheaf X}
    (eω : ω₁.obj ≅ ω₂.obj) (eL : L₁.obj ≅ L₂.obj) :
    IsPrimitive ω₁ L₁ ↔ IsPrimitive ω₂ L₂ := by
  have hclass : LineBundleClass.mk (tensorProduct ω₁ L₁.dual) =
      LineBundleClass.mk (tensorProduct ω₂ L₂.dual) := by
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorProduct,
      ← LineBundleClass.inv_mk, ← LineBundleClass.inv_mk,
      LineBundleClass.mk_eq_mk_iff.mpr ⟨eω⟩, LineBundleClass.mk_eq_mk_iff.mpr ⟨eL⟩]
  obtain ⟨eres⟩ := LineBundleClass.mk_eq_mk_iff.mp hclass
  rw [isPrimitive_iff, isPrimitive_iff, isGloballyGenerated_iff_of_iso eL,
    isGloballyGenerated_iff_of_iso eres]

/-- **Serre-residual symmetry of primitivity**: $\omega \otimes L^\vee$ is primitive with respect
to $\omega$ if and only if $L$ is primitive with respect to $\omega$. -/
theorem isPrimitive_tensorProduct_dual_iff (ω L : InvertibleSheaf X) :
    IsPrimitive ω (tensorProduct ω L.dual) ↔ IsPrimitive ω L := by
  have hinv : LineBundleClass.mk (tensorProduct ω (tensorProduct ω L.dual).dual) =
      LineBundleClass.mk L := by
    rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk,
      LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk,
      mul_inv_rev, inv_inv, mul_comm (LineBundleClass.mk L), mul_inv_cancel_left]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hinv
  rw [isPrimitive_iff, isPrimitive_iff, isGloballyGenerated_iff_of_iso e, and_comm]

end Primitivity

section RegularProperCurve

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]

/-- **Riemann–Roch compatibility of `InvertibleSheaf.brillNoetherNumber`**: on a regular proper
curve over `k` with exact constant field `k`,
$\rho_k(L) = \rho(g(X), h^0_k(X, L) - 1, \deg_k(L))$. -/
theorem brillNoetherNumber_eq_algebraicGeometry (hk : IsIntegrallyClosedIn k X.functionField)
    (L : InvertibleSheaf X) :
    L.brillNoetherNumber k =
      _root_.AlgebraicGeometry.brillNoetherNumber (X.genus k) ((L.h0 k : ℤ) - 1)
        (L.eulerDegree k) := by
  have hrr := h0_sub_h1_eq_eulerDegree_add_one_sub_genus hk L
  rw [brillNoetherNumber_def, _root_.AlgebraicGeometry.brillNoetherNumber_def]
  have hh1 : (X.genus k : ℤ) - L.eulerDegree k + ((L.h0 k : ℤ) - 1) = (L.h1 k : ℤ) := by omega
  rw [hh1]
  ring

/-- **Serre duality invariance of `brillNoetherNumber`**: for any representative `ω` of the
canonical line-bundle class, $\rho_k(\omega \otimes L^\vee) = \rho_k(L)$. -/
theorem brillNoetherNumber_tensorProduct_dual (hk : IsIntegrallyClosedIn k X.functionField)
    (L ω : InvertibleSheaf X)
    (hω : LineBundleClass.mk ω = LineBundleClass.mk (curveCanonicalBundle hk)) :
    (tensorProduct ω (dual L)).brillNoetherNumber k = L.brillNoetherNumber k := by
  rw [brillNoetherNumber_def, brillNoetherNumber_def, h0_tensorProduct_dual hk L ω hω,
    h1_tensorProduct_dual hk L ω hω, mul_comm]

/-- **Automatic Clifford contribution from negative Brill–Noether number**: on a regular proper
curve with exact constant field `k`, $\rho_k(L) < 0$ forces $h^0_k(X, L) \ge 2$ and
$h^1_k(X, L) \ge 2$. -/
theorem isCliffordContributing_of_brillNoetherNumber_neg
    (hk : IsIntegrallyClosedIn k X.functionField) {L : InvertibleSheaf X}
    (hρ : L.brillNoetherNumber k < 0) : L.IsCliffordContributing k := by
  rw [brillNoetherNumber_def] at hρ
  have hrr := h0_sub_h1_eq_eulerDegree_add_one_sub_genus hk L
  have hh0_pos : 0 < L.h0 k := by
    by_contra h0
    have h0' : L.h0 k = 0 := by omega
    rw [h0'] at hρ
    omega
  have hh1_pos : 0 < L.h1 k := by
    by_contra h1
    have h1' : L.h1 k = 0 := by omega
    rw [h1'] at hρ
    omega
  have hdeg0 : 0 ≤ L.eulerDegree k :=
    ((isEffective_iff k).mpr hh0_pos).eulerDegree_nonneg
  have hdeg2g : L.eulerDegree k ≤ 2 * (X.genus k : ℤ) - 2 :=
    ((isSpecial_iff k).mpr hh1_pos).eulerDegree_le_two_mul_genus_sub_two hk
  rw [isCliffordContributing_iff]
  refine ⟨?_, ?_⟩
  · by_contra hh0_lt
    have hh0_eq : L.h0 k = 1 := by omega
    rw [hh0_eq] at hrr hρ
    omega
  · by_contra hh1_lt
    have hh1_eq : L.h1 k = 1 := by omega
    rw [hh1_eq] at hrr hρ
    omega

/-- On a regular proper curve with exact constant field `k`, `L` is Brill–Noether special if and
only if $\rho_k(L) < 0$. -/
theorem isBrillNoetherSpecial_iff_brillNoetherNumber_neg
    (hk : IsIntegrallyClosedIn k X.functionField) {L : InvertibleSheaf X} :
    L.IsBrillNoetherSpecial k ↔ L.brillNoetherNumber k < 0 :=
  ⟨And.right, fun hρ ↦ ⟨isCliffordContributing_of_brillNoetherNumber_neg hk hρ, hρ⟩⟩

/-- **Serre duality invariance of `IsBrillNoetherSpecial`**: for any canonical representative `ω`,
$\omega \otimes L^\vee$ is Brill–Noether special if and only if $L$ is Brill–Noether special. -/
theorem isBrillNoetherSpecial_tensorProduct_dual_iff (hk : IsIntegrallyClosedIn k X.functionField)
    (L ω : InvertibleSheaf X)
    (hω : LineBundleClass.mk ω = LineBundleClass.mk (curveCanonicalBundle hk)) :
    (tensorProduct ω (dual L)).IsBrillNoetherSpecial k ↔ L.IsBrillNoetherSpecial k := by
  rw [isBrillNoetherSpecial_iff, isBrillNoetherSpecial_iff,
    isCliffordContributing_tensorProduct_dual_iff hk L ω hω,
    brillNoetherNumber_tensorProduct_dual hk L ω hω]

end RegularProperCurve

end InvertibleSheaf

/-! ### 2. Brill–Noether special Clifford index $\mathrm{Cliff}_\rho(C)$ -/

namespace RegularProperCurveCat

section BNCliffordIndex

/-- The set of natural-number Clifford indices $\mathrm{cliff}_k(L) \in \mathbb{N}$ attained by
Brill–Noether special invertible sheaves $L$ on `C : RegularProperCurveCat k`. -/
@[expose] def bnCliffordIndexSet (k : Type u) [Field k] (C : RegularProperCurveCat k) : Set ℕ :=
  { c : ℕ | ∃ L : InvertibleSheaf C.toScheme,
    L.IsBrillNoetherSpecial k ∧ L.cliffordIndex k = (c : ℤ) }

/-- Unfolding identity for `bnCliffordIndexSet`. -/
theorem bnCliffordIndexSet_def (k : Type u) [Field k] (C : RegularProperCurveCat k) :
    C.bnCliffordIndexSet k =
      { c : ℕ | ∃ L : InvertibleSheaf C.toScheme,
        L.IsBrillNoetherSpecial k ∧ L.cliffordIndex k = (c : ℤ) } := rfl

/-- Membership characterization for `bnCliffordIndexSet`. -/
@[grind =]
theorem mem_bnCliffordIndexSet_iff {k : Type u} [Field k] {C : RegularProperCurveCat k} {c : ℕ} :
    c ∈ C.bnCliffordIndexSet k ↔
      ∃ L : InvertibleSheaf C.toScheme,
        L.IsBrillNoetherSpecial k ∧ L.cliffordIndex k = (c : ℤ) := Iff.rfl

/-- Every Brill–Noether special Clifford index lies in `C.cliffordIndexSet k`. -/
theorem bnCliffordIndexSet_subset_cliffordIndexSet (k : Type u) [Field k]
    (C : RegularProperCurveCat k) :
    C.bnCliffordIndexSet k ⊆ C.cliffordIndexSet k :=
  fun _ ⟨L, hL, hcliff⟩ ↦ ⟨L, hL.isCliffordContributing, hcliff⟩

/-- The **Brill–Noether special Clifford index** $\mathrm{Cliff}_\rho(C) \in \mathbb{N}^\infty$ of
a regular proper curve `C : RegularProperCurveCat k`, defined as the infimum in `ℕ∞` of the
Clifford indices of Brill–Noether special line bundles on `C`. It equals `⊤` precisely when `C`
admits no Brill–Noether special line bundle (i.e., `C` is Brill–Noether general). -/
@[expose] noncomputable def bnCliffordIndex (k : Type u) [Field k] (C : RegularProperCurveCat k) :
    ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' C.bnCliffordIndexSet k)

/-- Unfolding identity for `bnCliffordIndex`. -/
theorem bnCliffordIndex_def (k : Type u) [Field k] (C : RegularProperCurveCat k) :
    C.bnCliffordIndex k = sInf ((Nat.cast : ℕ → ℕ∞) '' C.bnCliffordIndexSet k) := rfl

/-- A regular proper curve `C` is **Brill–Noether special** over `k` if it carries at least one
Brill–Noether special invertible sheaf with nonnegative integer Clifford index. -/
@[expose] def IsBrillNoetherSpecial (k : Type u) [Field k] (C : RegularProperCurveCat k) : Prop :=
  (C.bnCliffordIndexSet k).Nonempty

/-- Unfolding identity for `RegularProperCurveCat.IsBrillNoetherSpecial`. -/
theorem isBrillNoetherSpecial_def (k : Type u) [Field k] (C : RegularProperCurveCat k) :
    C.IsBrillNoetherSpecial k = (C.bnCliffordIndexSet k).Nonempty := rfl

/-- Characterization of `RegularProperCurveCat.IsBrillNoetherSpecial`. -/
@[simp, grind =]
theorem isBrillNoetherSpecial_iff {k : Type u} [Field k] {C : RegularProperCurveCat k} :
    C.IsBrillNoetherSpecial k ↔ (C.bnCliffordIndexSet k).Nonempty := Iff.rfl

/-- When `k` is integrally closed in `k(C)`, `C` is Brill–Noether special iff there exists a
Brill–Noether special invertible sheaf on `C`. -/
theorem isBrillNoetherSpecial_iff_exists {k : Type u} [Field k] {C : RegularProperCurveCat k}
    (hk : IsIntegrallyClosedIn k C.toScheme.functionField) :
    C.IsBrillNoetherSpecial k ↔
      ∃ L : InvertibleSheaf C.toScheme, L.IsBrillNoetherSpecial k := by
  refine ⟨fun ⟨_, L, hL, _⟩ ↦ ⟨L, hL⟩, fun ⟨L, hL⟩ ↦ ?_⟩
  obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (hL.isCliffordContributing.cliffordIndex_nonneg hk)
  exact ⟨c, L, hL, hc⟩

/-- An invertible sheaf `L` on `C` **computes the Clifford index** of `C` if `L` is
Clifford-contributing and $\mathrm{cliff}_k(L) = \mathrm{Cliff}_k(C)$. -/
@[expose] def ComputesCliffordIndex (k : Type u) [Field k] (C : RegularProperCurveCat k)
    (L : InvertibleSheaf C.toScheme) : Prop :=
  L.IsCliffordContributing k ∧ L.cliffordIndex k = (C.cliffordIndex k : ℤ)

/-- Unfolding identity for `ComputesCliffordIndex`. -/
theorem computesCliffordIndex_def (k : Type u) [Field k] (C : RegularProperCurveCat k)
    (L : InvertibleSheaf C.toScheme) :
    C.ComputesCliffordIndex k L =
      (L.IsCliffordContributing k ∧ L.cliffordIndex k = (C.cliffordIndex k : ℤ)) := rfl

/-- Characterization of `ComputesCliffordIndex`. -/
@[simp, grind =]
theorem computesCliffordIndex_iff {k : Type u} [Field k] {C : RegularProperCurveCat k}
    {L : InvertibleSheaf C.toScheme} :
    C.ComputesCliffordIndex k L ↔
      L.IsCliffordContributing k ∧ L.cliffordIndex k = (C.cliffordIndex k : ℤ) := Iff.rfl

/-- An invertible sheaf `L` on `C` **computes the Brill–Noether special Clifford index** of `C` if
`L` is Brill–Noether special and $\mathrm{cliff}_k(L) = \mathrm{Cliff}_\rho(C)$ as an integer
realizing the finite value of `C.bnCliffordIndex k`. -/
@[expose] def ComputesBNCliffordIndex (k : Type u) [Field k] (C : RegularProperCurveCat k)
    (L : InvertibleSheaf C.toScheme) : Prop :=
  L.IsBrillNoetherSpecial k ∧
    ∃ c : ℕ, L.cliffordIndex k = (c : ℤ) ∧ C.bnCliffordIndex k = (c : ℕ∞)

/-- Unfolding identity for `ComputesBNCliffordIndex`. -/
theorem computesBNCliffordIndex_def (k : Type u) [Field k] (C : RegularProperCurveCat k)
    (L : InvertibleSheaf C.toScheme) :
    C.ComputesBNCliffordIndex k L =
      (L.IsBrillNoetherSpecial k ∧
        ∃ c : ℕ, L.cliffordIndex k = (c : ℤ) ∧ C.bnCliffordIndex k = (c : ℕ∞)) := rfl

/-- Characterization of `ComputesBNCliffordIndex`. -/
@[simp, grind =]
theorem computesBNCliffordIndex_iff {k : Type u} [Field k] {C : RegularProperCurveCat k}
    {L : InvertibleSheaf C.toScheme} :
    C.ComputesBNCliffordIndex k L ↔
      L.IsBrillNoetherSpecial k ∧
        ∃ c : ℕ, L.cliffordIndex k = (c : ℤ) ∧ C.bnCliffordIndex k = (c : ℕ∞) := Iff.rfl

/-- **Universal comparison**: the ordinary Clifford index never exceeds the Brill–Noether special
Clifford index, $\mathrm{Cliff}_k(C) \le \mathrm{Cliff}_\rho(C)$ in `ℕ∞`. -/
theorem cliffordIndex_le_bnCliffordIndex (k : Type u) [Field k] (C : RegularProperCurveCat k) :
    (C.cliffordIndex k : ℕ∞) ≤ C.bnCliffordIndex k := by
  rw [bnCliffordIndex_def]
  refine le_sInf ?_
  rintro _ ⟨c, hc, rfl⟩
  exact Nat.cast_le.mpr (Nat.sInf_le (bnCliffordIndexSet_subset_cliffordIndexSet k C hc))

/-- Every Brill–Noether special invertible sheaf `L` with Clifford index `c : ℕ` bounds
`C.bnCliffordIndex k` above by `(c : ℕ∞)`. -/
theorem bnCliffordIndex_le_of_isBrillNoetherSpecial {k : Type u} [Field k]
    {C : RegularProperCurveCat k} {L : InvertibleSheaf C.toScheme} {c : ℕ}
    (hL : L.IsBrillNoetherSpecial k) (hc : L.cliffordIndex k = (c : ℤ)) :
    C.bnCliffordIndex k ≤ (c : ℕ∞) :=
  sInf_le ⟨c, ⟨L, hL, hc⟩, rfl⟩

/-- `C.bnCliffordIndex k = ⊤` if and only if `C` is not Brill–Noether special. -/
theorem bnCliffordIndex_eq_top_iff {k : Type u} [Field k] {C : RegularProperCurveCat k} :
    C.bnCliffordIndex k = ⊤ ↔ ¬ C.IsBrillNoetherSpecial k := by
  constructor
  · intro htop ⟨c, hc⟩
    have hle : C.bnCliffordIndex k ≤ (c : ℕ∞) := sInf_le ⟨c, hc, rfl⟩
    rw [htop] at hle
    exact (ENat.natCast_lt_top c).not_ge hle
  · intro hnot
    have hempty : C.bnCliffordIndexSet k = ∅ := Set.not_nonempty_iff_eq_empty.mp hnot
    rw [bnCliffordIndex_def, hempty, Set.image_empty, sInf_empty]

/-- `C.bnCliffordIndex k < ⊤` if and only if `C` is Brill–Noether special. -/
theorem bnCliffordIndex_lt_top_iff {k : Type u} [Field k] {C : RegularProperCurveCat k} :
    C.bnCliffordIndex k < ⊤ ↔ C.IsBrillNoetherSpecial k := by
  rw [lt_top_iff_ne_top, ne_eq, bnCliffordIndex_eq_top_iff, not_not]

/-- When `C` is Brill–Noether special, `C.bnCliffordIndex k` equals the natural-number infimum
`sInf (C.bnCliffordIndexSet k)` coerced to `ℕ∞`. -/
theorem bnCliffordIndex_eq_natCast_sInf {k : Type u} [Field k] {C : RegularProperCurveCat k}
    (hC : C.IsBrillNoetherSpecial k) :
    C.bnCliffordIndex k = ((sInf (C.bnCliffordIndexSet k) : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · exact sInf_le ⟨(sInf (C.bnCliffordIndexSet k) : ℕ), Nat.sInf_mem hC, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨c, hc, rfl⟩
    exact Nat.cast_le.mpr (Nat.sInf_le hc)

/-- Lower-bound characterization of `C.bnCliffordIndex k` when `k` is integrally closed in `k(C)`.
-/
theorem le_bnCliffordIndex_iff {k : Type u} [Field k] {C : RegularProperCurveCat k}
    (hk : IsIntegrallyClosedIn k C.toScheme.functionField) (c : ℕ) :
    (c : ℕ∞) ≤ C.bnCliffordIndex k ↔
      ∀ L : InvertibleSheaf C.toScheme,
        L.IsBrillNoetherSpecial k → (c : ℤ) ≤ L.cliffordIndex k := by
  constructor
  · intro hc L hL
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (hL.isCliffordContributing.cliffordIndex_nonneg hk)
    have hle : (c : ℕ∞) ≤ (m : ℕ∞) :=
      hc.trans (bnCliffordIndex_le_of_isBrillNoetherSpecial hL hm)
    have hcm : c ≤ m := Nat.cast_le.mp hle
    omega
  · intro h
    rw [bnCliffordIndex_def]
    refine le_sInf ?_
    rintro _ ⟨m, ⟨L, hL, hm⟩, rfl⟩
    have hle := h L hL
    exact Nat.cast_le.mpr (by omega)

/-- When `C` is Brill–Noether special, there exists an invertible sheaf on `C` computing
`C.bnCliffordIndex k`. -/
theorem exists_computesBNCliffordIndex_of_isBrillNoetherSpecial {k : Type u} [Field k]
    {C : RegularProperCurveCat k} (hC : C.IsBrillNoetherSpecial k) :
    ∃ L : InvertibleSheaf C.toScheme, C.ComputesBNCliffordIndex k L := by
  obtain ⟨L, hL, hcliff⟩ := Nat.sInf_mem hC
  exact ⟨L, hL, sInf (C.bnCliffordIndexSet k), hcliff, bnCliffordIndex_eq_natCast_sInf hC⟩

end BNCliffordIndex

end RegularProperCurveCat

/-! ### 3. Maximal Clifford index, genus-14 threshold, and sharpness witnesses -/

section ArithmeticThreshold

/-- **Sub-generic Clifford index forces negative Brill–Noether number**: if $h^0 \ge 2$,
$h^1 \ge 2$, $h^0 + h^1 = g + 1 - c$, and $2c + 2 < g$ (equivalently $c < \lfloor (g - 1)/2
\rfloor$), then $\rho = g - h^0 h^1 < 0$. -/
theorem brillNoetherNumber_neg_of_cliffordIndex_lt_generic {h0 h1 g c : ℤ}
    (hh0 : 2 ≤ h0) (hh1 : 2 ≤ h1) (hsum : h0 + h1 = g + 1 - c) (hlt : 2 * c + 2 < g) :
    g - h0 * h1 < 0 := by
  nlinarith

/-- **Genus-$14$ arithmetic threshold**: for any genus $g < 14$ and any Clifford-contributing
numerical parameters ($r \ge 1$, $h^1 = g - d + r \ge 2$) with negative Brill–Noether number
$\rho(g, r, d) < 0$, the Clifford index satisfies
$d - 2r \le \lfloor (g - 1) / 2 \rfloor = \mathrm{cliff}_{\mathrm{gen}}(g)$. -/
theorem cliffordIndex_le_genericCliffordIndex_of_brillNoetherNumber_neg_of_lt_fourteen
    {g : ℕ} (hg : g < 14) {r d : ℤ} (hr : 1 ≤ r) (hh1 : 2 ≤ (g : ℤ) - d + r)
    (hρ : _root_.AlgebraicGeometry.brillNoetherNumber g r d < 0) :
    d - 2 * r ≤ (RegularProperCurveCat.genericCliffordIndex g : ℤ) := by
  rw [_root_.AlgebraicGeometry.brillNoetherNumber_def] at hρ
  set h0 : ℤ := r + 1
  set h1 : ℤ := (g : ℤ) - d + r
  have hsq : 4 * ((g : ℤ) + 1) ≤ (h0 + h1) ^ 2 := by
    nlinarith [sq_nonneg (h0 - h1)]
  have hsum_eq : h0 + h1 = (g : ℤ) + 1 - (d - 2 * r) := by
    dsimp only [h0, h1]
    ring
  rw [RegularProperCurveCat.genericCliffordIndex_def]
  interval_cases g <;> norm_num at hsq hsum_eq ⊢ <;> nlinarith

/-- **Sharpness witness at genus $g = 11$**: the linear-series parameters $(g, r, d) = (11, 2, 9)$
have $\rho(11, 2, 9) = -1 < 0$ and attain the generic Clifford index $9 - 2 \cdot 2 = 5 =
\mathrm{cliff}_{\mathrm{gen}}(11)$. -/
theorem brillNoetherNumber_genus_eleven_witness :
    _root_.AlgebraicGeometry.brillNoetherNumber 11 2 9 = -1 ∧
      _root_.AlgebraicGeometry.brillNoetherNumber 11 2 9 < 0 ∧
      (9 : ℤ) - 2 * 2 = (RegularProperCurveCat.genericCliffordIndex 11 : ℤ) := by
  rw [_root_.AlgebraicGeometry.brillNoetherNumber_def,
    RegularProperCurveCat.genericCliffordIndex_def]
  norm_num

/-- **Threshold-breaking witness at genus $g = 14$**: the linear-series parameters
$(g, r, d) = (14, 3, 13)$ satisfy $r \ge 1$, $h^1 = 14 - 13 + 3 = 4 \ge 2$,
$\rho(14, 3, 13) = -2 < 0$, and $13 - 2 \cdot 3 = 7 > 6 = \mathrm{cliff}_{\mathrm{gen}}(14)$,
showing that the bound $g < 14$ in
`cliffordIndex_le_genericCliffordIndex_of_brillNoetherNumber_neg_of_lt_fourteen` is sharp. -/
theorem brillNoetherNumber_genus_fourteen_witness :
    _root_.AlgebraicGeometry.brillNoetherNumber 14 3 13 = -2 ∧
      _root_.AlgebraicGeometry.brillNoetherNumber 14 3 13 < 0 ∧
      (RegularProperCurveCat.genericCliffordIndex 14 : ℤ) < (13 : ℤ) - 2 * 3 := by
  rw [_root_.AlgebraicGeometry.brillNoetherNumber_def,
    RegularProperCurveCat.genericCliffordIndex_def]
  norm_num

end ArithmeticThreshold

namespace RegularProperCurveCat

section GenusFourteenCurveTheorems

/-- **Equality for sub-generic Clifford index**: if `C.cliffordIndexSet k` is nonempty and
$\mathrm{Cliff}_k(C) < \mathrm{cliff}_{\mathrm{gen}}(g(C))$, then every Clifford-computing line
bundle is automatically Brill–Noether special, so $\mathrm{Cliff}_\rho(C) = \mathrm{Cliff}_k(C)$.
-/
theorem bnCliffordIndex_eq_cliffordIndex_of_lt_genericCliffordIndex {k : Type u} [Field k]
    {C : RegularProperCurveCat k} (hk : IsIntegrallyClosedIn k C.toScheme.functionField)
    (hne : (C.cliffordIndexSet k).Nonempty)
    (hlt : C.cliffordIndex k < genericCliffordIndex (C.toScheme.genus k)) :
    C.bnCliffordIndex k = (C.cliffordIndex k : ℕ∞) := by
  obtain ⟨L, hL, hLcliff⟩ := exists_isCliffordContributing_of_nonempty hne
  have hrr := InvertibleSheaf.h0_sub_h1_eq_eulerDegree_add_one_sub_genus hk L
  have hsum : (L.h0 k : ℤ) + (L.h1 k : ℤ) =
      (C.toScheme.genus k : ℤ) + 1 - (C.cliffordIndex k : ℤ) := by
    rw [InvertibleSheaf.cliffordIndex_def] at hLcliff
    omega
  have h2c : 2 * (C.cliffordIndex k : ℤ) + 2 < (C.toScheme.genus k : ℤ) := by
    rw [genericCliffordIndex_def] at hlt
    omega
  have hρ : L.brillNoetherNumber k < 0 := by
    rw [InvertibleSheaf.brillNoetherNumber_def]
    exact brillNoetherNumber_neg_of_cliffordIndex_lt_generic
      (by exact_mod_cast hL.1) (by exact_mod_cast hL.2) hsum h2c
  have hbn : L.IsBrillNoetherSpecial k := ⟨hL, hρ⟩
  exact le_antisymm (bnCliffordIndex_le_of_isBrillNoetherSpecial hbn hLcliff)
    (cliffordIndex_le_bnCliffordIndex k C)

/-- **Maximal Clifford index under strict separation**: if `C.cliffordIndexSet k` is nonempty,
$\mathrm{Cliff}_k(C) \le \mathrm{cliff}_{\mathrm{gen}}(g(C))$, and
$\mathrm{Cliff}_k(C) < \mathrm{Cliff}_\rho(C)$, then
$\mathrm{Cliff}_k(C) = \mathrm{cliff}_{\mathrm{gen}}(g(C))$. -/
theorem cliffordIndex_eq_genericCliffordIndex_of_lt_bnCliffordIndex {k : Type u} [Field k]
    {C : RegularProperCurveCat k} (hk : IsIntegrallyClosedIn k C.toScheme.functionField)
    (hne : (C.cliffordIndexSet k).Nonempty)
    (hle : C.cliffordIndex k ≤ genericCliffordIndex (C.toScheme.genus k))
    (hlt : (C.cliffordIndex k : ℕ∞) < C.bnCliffordIndex k) :
    C.cliffordIndex k = genericCliffordIndex (C.toScheme.genus k) := by
  by_contra hne_eq
  have hlt_gen : C.cliffordIndex k < genericCliffordIndex (C.toScheme.genus k) :=
    lt_of_le_of_ne hle hne_eq
  have heq := bnCliffordIndex_eq_cliffordIndex_of_lt_genericCliffordIndex hk hne hlt_gen
  rw [heq] at hlt
  exact lt_irrefl _ hlt

/-- **Genus-$14$ threshold for strict finite separation**: on a regular proper curve `C` with exact
constant field `k`, if $\mathrm{Cliff}_k(C) < \mathrm{Cliff}_\rho(C) < \top$, then $g(C) \ge 14$.
The finiteness hypothesis $\mathrm{Cliff}_\rho(C) < \top$ is sharp (witnessed by $\mathbb{P}^1$,
where $g = 0$ and $0 < \top$). -/
theorem fourteen_le_genus_of_cliffordIndex_lt_bnCliffordIndex {k : Type u} [Field k]
    {C : RegularProperCurveCat k} (hk : IsIntegrallyClosedIn k C.toScheme.functionField)
    (hlt : (C.cliffordIndex k : ℕ∞) < C.bnCliffordIndex k)
    (hfin : C.bnCliffordIndex k < ⊤) :
    14 ≤ C.toScheme.genus k := by
  have hspec : C.IsBrillNoetherSpecial k := bnCliffordIndex_lt_top_iff.mp hfin
  have hne : (C.cliffordIndexSet k).Nonempty :=
    hspec.mono (bnCliffordIndexSet_subset_cliffordIndexSet k C)
  have hge_gen : genericCliffordIndex (C.toScheme.genus k) ≤ C.cliffordIndex k := by
    by_contra hlt_gen
    have heq := bnCliffordIndex_eq_cliffordIndex_of_lt_genericCliffordIndex hk hne
      (not_le.mp hlt_gen)
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨L, hL, c, hLcliff, hbn⟩ :=
    exists_computesBNCliffordIndex_of_isBrillNoetherSpecial hspec
  rw [hbn] at hlt
  have hlt_nat : C.cliffordIndex k < c := Nat.cast_lt.mp hlt
  by_contra hlt14
  have hg14 : C.toScheme.genus k < 14 := not_le.mp hlt14
  have hrr := InvertibleSheaf.h0_sub_h1_eq_eulerDegree_add_one_sub_genus hk L
  have hr : 1 ≤ (L.h0 k : ℤ) - 1 := by
    have := hL.isCliffordContributing.1
    omega
  have hh1 : 2 ≤ (C.toScheme.genus k : ℤ) - L.eulerDegree k + ((L.h0 k : ℤ) - 1) := by
    have := hL.isCliffordContributing.2
    omega
  have hρ : _root_.AlgebraicGeometry.brillNoetherNumber (C.toScheme.genus k)
      ((L.h0 k : ℤ) - 1) (L.eulerDegree k) < 0 := by
    rw [← InvertibleSheaf.brillNoetherNumber_eq_algebraicGeometry hk L]
    exact hL.brillNoetherNumber_neg
  have hbound :=
    cliffordIndex_le_genericCliffordIndex_of_brillNoetherNumber_neg_of_lt_fourteen
      hg14 hr hh1 hρ
  rw [InvertibleSheaf.cliffordIndex_def] at hLcliff
  omega

end GenusFourteenCurveTheorems

/-! ### 4. Basepoint removal and primitivity of Clifford-computing line bundles -/

section PrimitivityTheorems

private theorem coheight_eq_one_of_isClosed_singleton {k : Type u} [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
    {x : X} (hx : IsClosed ({x} : Set X)) : Order.coheight x = 1 := by
  refine (Scheme.coheight_eq_one_iff_ne_genericPoint
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le).mpr fun hxeq ↦ ?_
  subst hxeq
  have hsub : Subsingleton X := ⟨fun a b ↦ by
    have ha : a = genericPoint X :=
      Set.mem_singleton_iff.mp ((genericPoint_specializes a).mem_closed hx rfl)
    have hb : b = genericPoint X :=
      Set.mem_singleton_iff.mp ((genericPoint_specializes b).mem_closed hx rfl)
    exact ha.trans hb.symm⟩
  have hle : ⨆ y : X, (Order.coheight y : WithBot ℕ∞) ≤ 0 :=
    iSup_le fun y ↦ by
      rw [Subsingleton.elim y (genericPoint X),
        Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint]
      rfl
  rw [← TauCeti.topologicalKrullDim_eq_iSup_coheight,
    Scheme.IsCurveOver.topologicalKrullDim_eq_one k] at hle
  exact absurd hle (by decide)

/-- **Basepoint removal on regular proper curves**: if an invertible sheaf `L` on `C` satisfies
$h^0_k(C, L) \ge 2$ and is not globally generated, then twisting down by a basepoint closed point
produces an invertible sheaf `B` with the same $h^0$, strictly smaller degree, strictly larger
$h^1$, strictly smaller Clifford index, and strictly smaller Brill–Noether number. -/
theorem exists_basepoint_twist_down {k : Type u} [Field k]
    {C : RegularProperCurveCat k} (hk : IsIntegrallyClosedIn k C.toScheme.functionField)
    {L : InvertibleSheaf C.toScheme} (hh0 : 2 ≤ L.h0 k) (hngg : ¬ L.IsGloballyGenerated) :
    ∃ B : InvertibleSheaf C.toScheme,
      B.h0 k = L.h0 k ∧
      B.eulerDegree k < L.eulerDegree k ∧
      L.h1 k < B.h1 k ∧
      B.cliffordIndex k < L.cliffordIndex k ∧
      B.brillNoetherNumber k < L.brillNoetherNumber k := by
  -- Step 1: Represent L by a Weil divisor D, find a closed basepoint x, and set E = D - [x].
  have : IsNoetherian C.toScheme := Scheme.IsCurveOver.isNoetherian k C.toScheme
  have : JacobsonSpace C.toScheme := LocallyOfFiniteType.jacobsonSpace (C.toScheme ↘ Spec (.of k))
  have : ∀ z : CodimensionOnePoint C.toScheme,
      IsDiscreteValuationRing (C.toScheme.presheaf.stalk (z : C.toScheme)) :=
    C.isDiscreteValuationRing_stalk
  have hdim := Scheme.IsCurveOver.coheight_le_one (k := k) (X := C.toScheme)
  obtain ⟨D, ⟨eD⟩⟩ := SchemeWeilDivisor.exists_nonempty_iso_sheaf hdim L
  let N := SchemeWeilDivisor.toInvertibleSheaf hdim D
  have eLN : L.obj ≅ N.obj :=
    eD ≪≫ (eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj hdim D)).symm
  have hNngg : ¬ N.IsGloballyGenerated :=
    fun h ↦ hngg ((InvertibleSheaf.isGloballyGenerated_iff_of_iso eLN).mpr h)
  rw [InvertibleSheaf.isGloballyGenerated_iff_forall_isClosed] at hNngg
  push Not at hNngg
  obtain ⟨x, hxclosed, hxbase⟩ := hNngg
  let y : CodimensionOnePoint C.toScheme :=
    ⟨x, coheight_eq_one_of_isClosed_singleton (k := k) hxclosed⟩
  let E : SchemeWeilDivisor C.toScheme := D - WeilDivisor.ofPoint y
  have hED : E + WeilDivisor.ofPoint y = D := sub_add_cancel D (WeilDivisor.ofPoint y)
  let B : InvertibleSheaf C.toScheme := SchemeWeilDivisor.toInvertibleSheaf hdim E
  have eBE : B.obj ≅ SchemeWeilDivisor.sheaf E :=
    eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj hdim E)
  -- Step 2: Show the residue map at y vanishes on H⁰(O(E + [y])), preserving h⁰.
  obtain ⟨g, hg⟩ := SchemeWeilDivisor.exists_orderAt_eq y (WeilDivisor.coeff E y + 1)
  rw [SchemeWeilDivisor.orderAt_apply] at hg
  let φ := SchemeWeilDivisor.toSkyscraperResidueField (Additive.toMul g) hg
  have eED : SchemeWeilDivisor.sheaf (E + WeilDivisor.ofPoint y) ≅ N.obj :=
    eqToIso (congrArg SchemeWeilDivisor.sheaf hED) ≪≫
      (eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj hdim D)).symm
  have : SheafOfModules.isInvertible C.toScheme
      (SchemeWeilDivisor.sheaf (E + WeilDivisor.ofPoint y)) := by
    have hinv := (SchemeWeilDivisor.toInvertibleSheaf hdim (E + WeilDivisor.ofPoint y)).property
    rwa [SchemeWeilDivisor.toInvertibleSheaf_obj] at hinv
  have hφ_zero : ∀ t : Γ(SchemeWeilDivisor.sheaf (E + WeilDivisor.ofPoint y), ⊤),
      φ.app ⊤ t = 0 := by
    intro t
    by_contra hne
    have hmem := mem_nonvanishingLocus_of_app_ne_zero (Opens.mem_top (y : C.toScheme)) φ t hne
    have hmemN : x ∈ N.obj.nonvanishingLocus (eED.hom.app ⊤ t) := by
      rwa [Scheme.Modules.nonvanishingLocus_hom_app]
    exact hxbase (eED.hom.app ⊤ t) hmemN
  have hsec_le : SchemeWeilDivisor.sections (E + WeilDivisor.ofPoint y) ⊤ ≤
      SchemeWeilDivisor.sections E ⊤ := by
    intro r hr
    let t := SchemeWeilDivisor.sectionMk r hr
    have hzt := (SchemeWeilDivisor.toSkyscraperResidueField_app_eq_zero_iff hg ⊤ t).mp (hφ_zero t)
    rwa [SchemeWeilDivisor.sheafι_app_sectionMk] at hzt
  have hbij_app : Function.Bijective (Scheme.Modules.Hom.app
      (SchemeWeilDivisor.sheafHomOfLE (WeilDivisor.le_add_ofPoint E y)) ⊤) :=
    SchemeWeilDivisor.sheafHomOfLE_app_bijective (WeilDivisor.le_add_ofPoint E y) ⊤ hsec_le
  let f := Scheme.Modules.cohomologyMapBaseLinear k C.toScheme
    (SchemeWeilDivisor.sheafHomOfLE (WeilDivisor.le_add_ofPoint E y)) 0
  let e0E := Scheme.Modules.cohomologyZeroBaseLinearEquiv k C.toScheme (SchemeWeilDivisor.sheaf E)
  let e0ED := Scheme.Modules.cohomologyZeroBaseLinearEquiv k C.toScheme
    (SchemeWeilDivisor.sheaf (E + WeilDivisor.ofPoint y))
  have hfbij : Function.Bijective f := by
    have hcomp : (e0ED : _ → _) ∘ (f : _ → _) =
        (Scheme.Modules.Hom.app
          (SchemeWeilDivisor.sheafHomOfLE (WeilDivisor.le_add_ofPoint E y)) ⊤) ∘ (e0E : _ → _) :=
      funext fun z ↦ Scheme.Modules.cohomologyZeroBaseLinearEquiv_naturality k C.toScheme _ z
    have hcomp_bij : Function.Bijective ((e0ED : _ → _) ∘ (f : _ → _)) := by
      rw [hcomp]
      exact hbij_app.comp e0E.bijective
    exact (Function.Bijective.of_comp_iff' e0ED.bijective f).mp hcomp_bij
  have hfin_eq :
      Module.finrank k (Scheme.Modules.Cohomology (SchemeWeilDivisor.sheaf E) 0) =
        Module.finrank k
          (Scheme.Modules.Cohomology (SchemeWeilDivisor.sheaf (E + WeilDivisor.ofPoint y)) 0) :=
    (LinearEquiv.ofBijective f hfbij).finrank_eq
  have hBh0 : B.h0 k = L.h0 k := by
    have eLED : L.obj ≅ SchemeWeilDivisor.sheaf (E + WeilDivisor.ofPoint y) :=
      eLN ≪≫ eED.symm
    rw [InvertibleSheaf.h0_def, InvertibleSheaf.h0_def,
      Scheme.Modules.finrank_cohomology_congr k eBE 0,
      Scheme.Modules.finrank_cohomology_congr k eLED 0, hfin_eq]
  -- Step 3: Deduce the strict drop in degree, Clifford index, and ρ, and rise in h¹.
  have hres_ne : (C.toScheme ↘ Spec (.of k)).residueDegree y ≠ 0 :=
    Scheme.Hom.residueDegree_ne_zero_of_isClosed (C.toScheme ↘ Spec (.of k)) hxclosed
  have hBdeg_eq :
      B.eulerDegree k = L.eulerDegree k - ((C.toScheme ↘ Spec (.of k)).residueDegree y : ℤ) := by
    rw [InvertibleSheaf.eulerDegree_eq_relativeDegree k hdim eBE,
      InvertibleSheaf.eulerDegree_eq_relativeDegree k hdim eD]
    simp only [E, map_sub, SchemeWeilDivisor.relativeDegree_ofPoint]
  have hBdeg_lt : B.eulerDegree k < L.eulerDegree k := by omega
  have hBh1_gt : L.h1 k < B.h1 k := by
    have hrrB := InvertibleSheaf.h0_sub_h1_eq_eulerDegree_add_one_sub_genus hk B
    have hrrL := InvertibleSheaf.h0_sub_h1_eq_eulerDegree_add_one_sub_genus hk L
    omega
  have hBcliff_lt : B.cliffordIndex k < L.cliffordIndex k := by
    rw [InvertibleSheaf.cliffordIndex_def, InvertibleSheaf.cliffordIndex_def, hBh0]
    omega
  have hBρ_lt : B.brillNoetherNumber k < L.brillNoetherNumber k := by
    rw [InvertibleSheaf.brillNoetherNumber_def, InvertibleSheaf.brillNoetherNumber_def, hBh0]
    have hpos : (0 : ℤ) < (L.h0 k : ℤ) := by omega
    have hlt1 : (L.h1 k : ℤ) < (B.h1 k : ℤ) := by exact_mod_cast hBh1_gt
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left hlt1 hpos) _
  exact ⟨B, hBh0, hBdeg_lt, hBh1_gt, hBcliff_lt, hBρ_lt⟩

/-- **Primitivity of Clifford-index computing line bundles**: on a regular proper curve `C` with
exact constant field `k`, every invertible sheaf `L` computing $\mathrm{Cliff}_k(C)$ is primitive
with respect to any canonical representative `ω`. -/
theorem isPrimitive_of_computesCliffordIndex {k : Type u} [Field k]
    {C : RegularProperCurveCat k} (hk : IsIntegrallyClosedIn k C.toScheme.functionField)
    {ω L : InvertibleSheaf C.toScheme}
    (hω : LineBundleClass.mk ω = LineBundleClass.mk (InvertibleSheaf.curveCanonicalBundle hk))
    (hL : C.ComputesCliffordIndex k L) :
    InvertibleSheaf.IsPrimitive ω L := by
  have hgg : ∀ M : InvertibleSheaf C.toScheme,
      C.ComputesCliffordIndex k M → M.IsGloballyGenerated := by
    intro M ⟨⟨hh0M, hh1M⟩, hMcliff⟩
    by_contra hngg
    obtain ⟨B, hBh0, _, hBh1, hBcliff, _⟩ :=
      exists_basepoint_twist_down hk hh0M hngg
    have hBcontrib : B.IsCliffordContributing k := ⟨by omega, by omega⟩
    have hle := cliffordIndex_le_of_isCliffordContributing hk hBcontrib
    omega
  refine ⟨hgg L hL, hgg (InvertibleSheaf.tensorProduct ω L.dual) ?_⟩
  exact ⟨(InvertibleSheaf.isCliffordContributing_tensorProduct_dual_iff hk L ω hω).mpr hL.1,
    (InvertibleSheaf.cliffordIndex_tensorProduct_dual hk L ω hω).trans hL.2⟩

/-- **Primitivity of Brill–Noether special Clifford-index computing line bundles**: on a regular
proper curve `C` with exact constant field `k`, every invertible sheaf `L` computing
$\mathrm{Cliff}_\rho(C)$ is primitive with respect to any canonical representative `ω`. -/
theorem isPrimitive_of_computesBNCliffordIndex {k : Type u} [Field k]
    {C : RegularProperCurveCat k} (hk : IsIntegrallyClosedIn k C.toScheme.functionField)
    {ω L : InvertibleSheaf C.toScheme}
    (hω : LineBundleClass.mk ω = LineBundleClass.mk (InvertibleSheaf.curveCanonicalBundle hk))
    (hL : C.ComputesBNCliffordIndex k L) :
    InvertibleSheaf.IsPrimitive ω L := by
  have hgg : ∀ M : InvertibleSheaf C.toScheme,
      C.ComputesBNCliffordIndex k M → M.IsGloballyGenerated := by
    intro M ⟨hMspec, c, hMcliff, hbn⟩
    by_contra hngg
    have hh0M : 2 ≤ M.h0 k := hMspec.isCliffordContributing.1
    have hh1M : 2 ≤ M.h1 k := hMspec.isCliffordContributing.2
    obtain ⟨B, hBh0, _, hBh1, hBcliff, hBρ⟩ :=
      exists_basepoint_twist_down hk hh0M hngg
    have hBcontrib : B.IsCliffordContributing k := ⟨by omega, by omega⟩
    have hBspec : B.IsBrillNoetherSpecial k := ⟨hBcontrib, hBρ.trans hMspec.brillNoetherNumber_neg⟩
    obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (hBcontrib.cliffordIndex_nonneg hk)
    have hle : (c : ℕ∞) ≤ (b : ℕ∞) :=
      hbn ▸ bnCliffordIndex_le_of_isBrillNoetherSpecial hBspec hb
    have hcb : c ≤ b := Nat.cast_le.mp hle
    omega
  refine ⟨hgg L hL, hgg (InvertibleSheaf.tensorProduct ω L.dual) ?_⟩
  obtain ⟨hLspec, c, hLcliff, hbn⟩ := hL
  exact ⟨(InvertibleSheaf.isBrillNoetherSpecial_tensorProduct_dual_iff hk L ω hω).mpr hLspec,
    c, (InvertibleSheaf.cliffordIndex_tensorProduct_dual hk L ω hω).trans hLcliff, hbn⟩

end PrimitivityTheorems

/-! ### 5. Concrete curve witnesses -/

section ConcreteWitnesses

private theorem genus_hyperellipticSepticRegularCurve {k : Type u} [Field k]
    (h2 : (2 : k) ≠ 0) (h7 : (7 : k) ≠ 0) :
    (hyperellipticSepticRegularCurve k).toScheme.genus k = 3 := by
  have hodd : Odd (X ^ 7 - C 1 : k[X]).natDegree := by
    rw [natDegree_X_pow_sub_C]; decide
  have hsqf : Squarefree (X ^ 7 - C 1 : k[X]) := by
    simpa only [map_one] using (X_pow_sub_one_separable_iff.mpr h7).squarefree
  have hroot : (AdjoinRoot.root (septicCurvePoly k)) ^ 2 =
      algebraMap (RatFunc k) (HyperellipticSeptic k)
        (algebraMap k[X] (RatFunc k) (X ^ 7 - C 1)) := by
    have h := root_X_pow_sub_C_pow 2 (algebraMap k[X] (RatFunc k) (X ^ 7 - C 1))
    rw [← septicCurvePoly_def] at h
    simpa only [AdjoinRoot.algebraMap_eq] using h
  have hadj : (RatFunc k)⟮AdjoinRoot.root (septicCurvePoly k)⟯ = ⊤ :=
    IntermediateField.adjoin_root_eq_top (septicCurvePoly k)
  have hkF : IsIntegrallyClosedIn k (HyperellipticSeptic k) :=
    isIntegrallyClosedIn_of_sq_eq_of_odd hodd hadj hroot
  have hgF : genus k (HyperellipticSeptic k) = 3 := by
    have h := genus_eq_of_sq_eq h2 hsqf hodd.pos hadj hroot
    simpa only [natDegree_X_pow_sub_C] using h
  exact (twoChartModel.genus_eq_genus (transcendental_hyperellipticSepticCoordX k) hkF).trans hgF

/-- Away from characteristics `2` and `7`, the pencil sheaf `hyperellipticSepticPencilSheaf k` on
the genus-$3$ hyperelliptic curve $y^2 = x^7 - 1$ is Brill–Noether special ($\rho = 3 - 4 = -1$).
-/
theorem isBrillNoetherSpecial_hyperellipticSepticPencilSheaf {k : Type u} [Field k]
    (h2 : (2 : k) ≠ 0) (h7 : (7 : k) ≠ 0) :
    InvertibleSheaf.IsBrillNoetherSpecial
      (X := (hyperellipticSepticRegularCurve k).toScheme) k
      (hyperellipticSepticPencilSheaf k) := by
  obtain ⟨_, _, hh0, hh1, _, hcontrib⟩ :=
    isCliffordContributing_hyperellipticSepticPencilSheaf k h2 h7
  have hg := genus_hyperellipticSepticRegularCurve h2 h7
  refine ⟨hcontrib, ?_⟩
  change ((hyperellipticSepticRegularCurve k).toScheme.genus k : ℤ) -
      ((hyperellipticSepticPencilSheaf k).h0 k : ℤ) *
        ((hyperellipticSepticPencilSheaf k).h1 k : ℤ) < 0
  rw [hg, hh0, hh1]
  norm_num

/-- Away from characteristics `2` and `7`, the hyperelliptic septic curve $y^2 = x^7 - 1$ has
Brill–Noether special Clifford index `0`. -/
theorem bnCliffordIndex_hyperellipticSepticRegularCurve {k : Type u} [Field k]
    (h2 : (2 : k) ≠ 0) (h7 : (7 : k) ≠ 0) :
    (hyperellipticSepticRegularCurve k).bnCliffordIndex k = 0 := by
  obtain ⟨_, _, _, _, hcliff, _⟩ :=
    isCliffordContributing_hyperellipticSepticPencilSheaf k h2 h7
  have hspec := isBrillNoetherSpecial_hyperellipticSepticPencilSheaf h2 h7
  have hle : (hyperellipticSepticRegularCurve k).bnCliffordIndex k ≤ (0 : ℕ∞) :=
    bnCliffordIndex_le_of_isBrillNoetherSpecial hspec (by exact_mod_cast hcliff)
  exact le_antisymm hle bot_le

/-- Away from characteristics `2` and `7`, the hyperelliptic septic curve $y^2 = x^7 - 1$ is
Brill–Noether special. -/
theorem isBrillNoetherSpecial_hyperellipticSepticRegularCurve {k : Type u} [Field k]
    (h2 : (2 : k) ≠ 0) (h7 : (7 : k) ≠ 0) :
    (hyperellipticSepticRegularCurve k).IsBrillNoetherSpecial k :=
  bnCliffordIndex_lt_top_iff.mp (by
    rw [bnCliffordIndex_hyperellipticSepticRegularCurve h2 h7]
    exact ENat.natCast_lt_top 0)

/-- Away from characteristics `2` and `7`, `hyperellipticSepticPencilSheaf k` computes the
Brill–Noether special Clifford index of `hyperellipticSepticRegularCurve k`. -/
theorem computesBNCliffordIndex_hyperellipticSepticPencilSheaf {k : Type u} [Field k]
    (h2 : (2 : k) ≠ 0) (h7 : (7 : k) ≠ 0) :
    (hyperellipticSepticRegularCurve k).ComputesBNCliffordIndex k
      (hyperellipticSepticPencilSheaf k) := by
  obtain ⟨_, _, _, _, hcliff, _⟩ :=
    isCliffordContributing_hyperellipticSepticPencilSheaf k h2 h7
  exact ⟨isBrillNoetherSpecial_hyperellipticSepticPencilSheaf h2 h7, 0,
    by exact_mod_cast hcliff, bnCliffordIndex_hyperellipticSepticRegularCurve h2 h7⟩

/-- Concrete rational witness: on `hyperellipticSepticRegularCurve ℚ`,
$\mathrm{Cliff}_\rho(C) = 0$. -/
theorem bnCliffordIndex_hyperellipticSepticRegularCurve_rat :
    (hyperellipticSepticRegularCurve ℚ).bnCliffordIndex ℚ = 0 :=
  bnCliffordIndex_hyperellipticSepticRegularCurve (by norm_num) (by norm_num)

/-- Concrete rational witness: `hyperellipticSepticRegularCurve ℚ` is Brill–Noether special. -/
theorem isBrillNoetherSpecial_hyperellipticSepticRegularCurve_rat :
    (hyperellipticSepticRegularCurve ℚ).IsBrillNoetherSpecial ℚ :=
  isBrillNoetherSpecial_hyperellipticSepticRegularCurve (by norm_num) (by norm_num)

/-- Concrete rational witness: `hyperellipticSepticPencilSheaf ℚ` computes the Brill–Noether
special Clifford index of `hyperellipticSepticRegularCurve ℚ`. -/
theorem computesBNCliffordIndex_hyperellipticSepticPencilSheaf_rat :
    (hyperellipticSepticRegularCurve ℚ).ComputesBNCliffordIndex ℚ
      (hyperellipticSepticPencilSheaf ℚ) :=
  computesBNCliffordIndex_hyperellipticSepticPencilSheaf (by norm_num) (by norm_num)

/-- Over any field `k`, the projective line $\mathbb{P}^1_k$ is not Brill–Noether special. -/
theorem not_isBrillNoetherSpecial_projectiveLineCurve (k : Type u) [Field k] :
    ¬ (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).IsBrillNoetherSpecial k := by
  rintro ⟨_, L, hL, _⟩
  exact projectiveLine.not_isCliffordContributing k L hL.isCliffordContributing

/-- Over any field `k`, the projective line $\mathbb{P}^1_k$ has Brill–Noether special Clifford
index $\mathrm{Cliff}_\rho(\mathbb{P}^1_k) = \top$. -/
theorem bnCliffordIndex_projectiveLineCurve (k : Type u) [Field k] :
    (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).bnCliffordIndex k = ⊤ :=
  bnCliffordIndex_eq_top_iff.mpr (not_isBrillNoetherSpecial_projectiveLineCurve k)

/-- Concrete rational witness: `projectiveLineCurve ℚ` is not Brill–Noether special. -/
theorem not_isBrillNoetherSpecial_projectiveLineCurve_rat :
    ¬ (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve ℚ).IsBrillNoetherSpecial ℚ :=
  not_isBrillNoetherSpecial_projectiveLineCurve ℚ

/-- Concrete rational witness: `(projectiveLineCurve ℚ).bnCliffordIndex ℚ = ⊤`. -/
theorem bnCliffordIndex_projectiveLineCurve_rat :
    (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve ℚ).bnCliffordIndex ℚ = ⊤ :=
  bnCliffordIndex_projectiveLineCurve ℚ

/-- **Genus-$0$ sharpness witness for `fourteen_le_genus_of_cliffordIndex_lt_bnCliffordIndex`**: on
`projectiveLineCurve ℚ` ($g = 0 < 14$), the ordinary Clifford index is `0` while the Brill–Noether
special Clifford index is `⊤`, witnessing $(0 : \mathbb{N}^\infty) < \top$ without $g \ge 14$ when
the finiteness hypothesis $\mathrm{Cliff}_\rho(C) < \top$ is dropped. -/
theorem cliffordIndex_lt_bnCliffordIndex_projectiveLineCurve_rat :
    (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve ℚ).toScheme.genus ℚ = 0 ∧
      (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve ℚ).cliffordIndex ℚ = 0 ∧
      (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve ℚ).bnCliffordIndex ℚ = ⊤ ∧
      ((PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve ℚ).cliffordIndex ℚ : ℕ∞) <
        (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve ℚ).bnCliffordIndex ℚ := by
  have hcliff :
      (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve ℚ).cliffordIndex ℚ = 0 := by
    have hempty :
        (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve ℚ).cliffordIndexSet ℚ = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨L, hL, _⟩ ↦
        projectiveLine.not_isCliffordContributing ℚ L hL
    rw [cliffordIndex_def, hempty, Nat.sInf_empty]
  have hbn :
      (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve ℚ).bnCliffordIndex ℚ = ⊤ :=
    bnCliffordIndex_projectiveLineCurve_rat
  refine ⟨PaperLib.AlgebraicGeometry.Curves.genus_projectiveLineCurve, hcliff, hbn, ?_⟩
  rw [hcliff, hbn]
  exact ENat.natCast_lt_top 0

end ConcreteWitnesses

end RegularProperCurveCat

end TauCeti.AlgebraicGeometry
