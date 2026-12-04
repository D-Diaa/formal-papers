/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Length

import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Perverse Interior Cohomology, Boundary Excision, and Weight-Purity Separation on Siegel Threefolds

This module develops the homological and linear-algebraic core governing the toroidal boundary
nerve spectral sequence, interior (`!*` / image) middle cohomology $H^3_!$, Poincaré–Verdier
symplectic self-duality, and Frobenius weight-purity separation on smooth toroidal
compactifications of Siegel modular threefolds, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Toroidal normal-crossings boundary nerve cochain complex**: `ToroidalDivisorComplex` models a
   three-term $R$-linear complex $0 \to C^0 \xrightarrow{d^0} C^1 \xrightarrow{d^1} C^2 \to 0$
   representing a row $E_1^{\bullet, q}$ of the Čech/weight spectral sequence of codimension-$1, 2,
   3$ boundary strata. Under `IsCochainComplex` ($d^1 \circ d^0 = 0$), we construct $H^0(K)$,
   $H^1(K)$, and $H^2(K)$ and prove Euler characteristic conservation for both `Module.length`
   (in $\mathbb{N}_\infty$ and $\mathbb{Z}$) and `Module.finrank` over any field $F$.
2. **Excision sequence, interior cohomology $H^3_!$, and non-Eisenstein Hecke localization**:
   `ThreefoldExcisionSequence` models $H^2(\partial) \xrightarrow{\delta} H^3_c
   \xrightarrow{j_{\mathrm{map}}} H^3 \xrightarrow{\mathrm{res}_{\mathrm{bdry}}} H^3(\partial)$
   over a commutative Hecke ring $\mathbb{T}$. Under `IsExactExcision`, interior cohomology
   $H^3_! = \mathrm{im}(j_{\mathrm{map}})$ fits into $0 \to H^3_! \to H^3 \to
   \mathrm{im}(\mathrm{res}_{\mathrm{bdry}}) \to 0$ with $H^3_c / \mathrm{im}\,\delta
   \simeq_{\mathbb{T}} H^3_!$, and any boundary-annihilating Hecke operator $t \in \mathbb{T}$
   induces canonical localized isomorphisms $H^3_c[1/t] \simeq_{\mathbb{T}} H^3_![1/t]
   \simeq_{\mathbb{T}} H^3[1/t]$ as well as direct eigencomponent isomorphisms.
3. **Poincaré–Verdier alternating pairing and symplectic even multiplicity**: on any
   finite-dimensional $F$-vector space $V$, every left-separating alternating bilinear form $B$
   admits an orthogonal hyperbolic plane splitting $V = \mathrm{span}\{e, f\} \oplus
   \mathrm{span}\{e, f\}^\perp$ when $V \neq 0$, forcing $\mathrm{finrank}_F V$ to be even by
   strong induction (whereas symmetric bilinear forms admit nondegenerate odd rank $1$ on $F^1$).
   For any $B$-self-adjoint Hecke operator $T \in \mathrm{End}_F(V)$, distinct generalized
   eigenspaces are mutually $B$-orthogonal and every stabilized generalized eigenspace
   `T.maxGenEigenspace μ` (and any split level-$n$ generalized eigenspace) has even dimension.
4. **Laumon–Weissauer weight-purity separation and Lefschetz–Arthur trace signs**:
   `ThreefoldCohomologyGrading` equips $H^0, \dots, H^6$ with Frobenius endomorphisms. Weight
   parity separation ($q^{2 i} \neq q^3$ for $q \ge 2$, and $\neg \mathrm{IsSquare}\,p$ for prime
   $p$) prevents any Frobenius eigenvalue on $H^0 \oplus H^2 \oplus H^4 \oplus H^6$ of weight
   $2(i + w_0)$ from equaling any interior weight-$(3 + 2 w_0)$ eigenvalue on $H^3_!$, while under
   $H^1 = H^5 = 0$ Saito–Kurokawa CAP subspaces in $H^2 \oplus H^4$ and tempered subspaces in
   $H^3_!$ contribute to the alternating Grothendieck–Lefschetz trace with signs $+1$ and $-1$.

## Main definitions

* `ToroidalDivisorComplex`, `ToroidalDivisorComplex.IsCochainComplex`,
  `ToroidalDivisorComplex.cohom0`, `ToroidalDivisorComplex.cohom1`,
  `ToroidalDivisorComplex.cohom2`: three-term toroidal boundary nerve complex and its cohomology.
* `ThreefoldExcisionSequence`, `ThreefoldExcisionSequence.IsExactExcision`,
  `ThreefoldExcisionSequence.interiorCohom`: Hecke-equivariant excision and interior $H^3_!$.
* `IsLeftSeparatingBilin`, `IsSelfAdjointFor`: left-separating radical triviality and
  bilinear self-adjointness for Hecke operators.
* `ThreefoldCohomologyGrading`, `ThreefoldCohomologyGrading.lefschetzTrace`: graded threefold
  cohomology with Frobenius action and alternating Grothendieck–Lefschetz trace.

## Main results

* `ToroidalDivisorComplex.length_cohom_euler_conservation`,
  `ToroidalDivisorComplex.cohomLengthEulerChar_eq_cochainLengthEulerChar`,
  `ToroidalDivisorComplex.finrank_cohom_euler_conservation`,
  `ToroidalDivisorComplex.cohomEulerChar_eq_cochainEulerChar`: length and dimension Euler
  characteristic conservation on three-step toroidal boundary complexes.
* `ThreefoldExcisionSequence.interior_short_exact`,
  `ThreefoldExcisionSequence.quotRangeDeltaEquivInteriorCohom`,
  `ThreefoldExcisionSequence.localizedH3cEquivInteriorCohom`,
  `ThreefoldExcisionSequence.localizedInteriorCohomEquivH3`,
  `ThreefoldExcisionSequence.localizedH3cEquivH3`: interior cohomology exact sequences and
  non-Eisenstein localization isomorphisms $H^3_c[1/t] \simeq_{\mathbb{T}} H^3_![1/t]
  \simeq_{\mathbb{T}} H^3[1/t]$.
* `exists_hyperbolic_plane_isCompl_of_isAlt`, `even_finrank_of_isAlt_isLeftSeparating`,
  `symmetric_admits_odd_finrank_one_but_not_alternating`,
  `bilin_eq_zero_of_mem_genEigenspace_of_ne`, `even_finrank_maxGenEigenspace`,
  `even_finrank_genEigenspace_of_sup_eq_top`: Darboux hyperbolic splitting, symplectic even
  dimension, rank-$1$ symmetric contrast, and even generalized Hecke multiplicity.
* `not_isSquare_prime`, `pow_two_mul_ne_pow_three`,
  `ThreefoldCohomologyGrading.evenDegree_eigenvalue_ne_interiorH3`,
  `ThreefoldCohomologyGrading.lefschetzTrace_saitoKurokawa_interior_isolation`: Frobenius
  weight-purity separation and opposite Lefschetz trace signs ($+1$ vs $-1$).

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties* (1990), Ergebnisse der Mathematik
  und ihrer Grenzgebiete (3) 22, Springer-Verlag, Berlin, ISBN 978-3-662-02632-8.
* G. Laumon, *Fonctions zêta des variétés de Siegel de dimension trois* (2005), Astérisque 302,
  1–66.
* R. Weissauer, *Four dimensional Galois representations* (2005), Astérisque 302, 67–150.
* R. Weissauer, *Endoscopy for GSp(4) and the Cohomology of Siegel Modular Threefolds* (2009),
  Lecture Notes in Mathematics 1968, Springer-Verlag, Berlin, doi:10.1007/978-3-540-89306-6.

## Tags

Siegel modular threefold, interior cohomology, toroidal compactification, Hecke localization,
alternating bilinear form, weight purity, Saito-Kurokawa, Grothendieck-Lefschetz trace
-/

public section

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.LaumonWeissauerPerverse

universe u v

/-! ### 1. Toroidal Normal-Crossings Boundary Nerve Cochain Complex -/

/-- Three-term $R$-linear cochain complex
$0 \to C^0 \xrightarrow{d^0} C^1 \xrightarrow{d^1} C^2 \to 0$ modeling a weight spectral sequence
row $E_1^{\bullet, q}$ of codimension-$1, 2, 3$ toroidal boundary intersections. -/
structure ToroidalDivisorComplex (R : Type u) [CommRing R] : Type (max u (v + 1)) where
  /-- Degree-$0$ cochain carrier (codimension-$1$ boundary divisor strata). -/
  C0 : Type v
  /-- Degree-$1$ cochain carrier (codimension-$2$ double-intersection strata). -/
  C1 : Type v
  /-- Degree-$2$ cochain carrier (codimension-$3$ triple-intersection strata). -/
  C2 : Type v
  [addCommGroupC0 : AddCommGroup C0]
  [moduleC0 : Module R C0]
  [addCommGroupC1 : AddCommGroup C1]
  [moduleC1 : Module R C1]
  [addCommGroupC2 : AddCommGroup C2]
  [moduleC2 : Module R C2]
  /-- First coboundary differential $d^0 : C^0 \to_R C^1$. -/
  d0 : C0 →ₗ[R] C1
  /-- Second coboundary differential $d^1 : C^1 \to_R C^2$. -/
  d1 : C1 →ₗ[R] C2

attribute [instance]
  ToroidalDivisorComplex.addCommGroupC0 ToroidalDivisorComplex.moduleC0
  ToroidalDivisorComplex.addCommGroupC1 ToroidalDivisorComplex.moduleC1
  ToroidalDivisorComplex.addCommGroupC2 ToroidalDivisorComplex.moduleC2

namespace ToroidalDivisorComplex

section CommRing

variable {R : Type u} [CommRing R]

/-- Cochain complex condition $d^1 \circ d^0 = 0$ on `ToroidalDivisorComplex`. -/
@[expose]
def IsCochainComplex (K : ToroidalDivisorComplex.{u, v} R) : Prop :=
  K.d1.comp K.d0 = 0

private lemma range_d0_le_ker_d1 {K : ToroidalDivisorComplex.{u, v} R} (hK : K.IsCochainComplex) :
    LinearMap.range K.d0 ≤ LinearMap.ker K.d1 := by
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker]
  change (K.d1.comp K.d0) x = 0
  rw [hK, LinearMap.zero_apply]

/-- Degree-$0$ cohomology module $H^0(K) = \ker(d^0)$. -/
abbrev cohom0 (K : ToroidalDivisorComplex.{u, v} R) : Type v :=
  LinearMap.ker K.d0

/-- Submodule of $1$-coboundaries inside $1$-cocycles, $\ker(d^1) \cap \mathrm{im}(d^0)$ pulled back
along $\ker(d^1) \hookrightarrow C^1$. -/
@[expose]
def coboundariesInKer1 (K : ToroidalDivisorComplex.{u, v} R) :
    Submodule R (LinearMap.ker K.d1) :=
  (LinearMap.range K.d0).comap (LinearMap.ker K.d1).subtype

/-- Degree-$1$ cohomology module $H^1(K) = \ker(d^1) / (\ker(d^1) \cap \mathrm{im}(d^0))$, which
equals $\ker(d^1) / \mathrm{im}(d^0)$ whenever $d^1 \circ d^0 = 0$. -/
abbrev cohom1 (K : ToroidalDivisorComplex.{u, v} R) : Type v :=
  (LinearMap.ker K.d1) ⧸ K.coboundariesInKer1

/-- Degree-$2$ cohomology module $H^2(K) = C^2 / \mathrm{im}(d^1)$. -/
abbrev cohom2 (K : ToroidalDivisorComplex.{u, v} R) : Type v :=
  K.C2 ⧸ LinearMap.range K.d1

private def coboundariesInKer1EquivRangeD0 {K : ToroidalDivisorComplex.{u, v} R}
    (hK : K.IsCochainComplex) :
    K.coboundariesInKer1 ≃ₗ[R] LinearMap.range K.d0 where
  toFun z := ⟨z.1.1, z.2⟩
  invFun y := ⟨⟨y.1, K.range_d0_le_ker_d1 hK y.2⟩, y.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private lemma length_eq_ker_add_range {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    Module.length R M =
      Module.length R (LinearMap.ker f) + Module.length R (LinearMap.range f) := by
  refine Module.length_eq_add_of_exact (LinearMap.ker f).subtype f.rangeRestrict
    (Submodule.subtype_injective _) (LinearMap.surjective_rangeRestrict f) ?_
  intro x
  change f.rangeRestrict x = 0 ↔ ∃ y : LinearMap.ker f, y.1 = x
  constructor
  · intro hx
    exact ⟨⟨x, LinearMap.mem_ker.mpr (congrArg Subtype.val hx)⟩, rfl⟩
  · rintro ⟨⟨y, hy⟩, rfl⟩
    exact Subtype.ext (LinearMap.mem_ker.mp hy)

private lemma length_eq_submodule_add_quotient {M : Type*} [AddCommGroup M] [Module R M]
    (S : Submodule R M) :
    Module.length R M = Module.length R S + Module.length R (M ⧸ S) :=
  Module.length_eq_add_of_exact S.subtype S.mkQ (Submodule.subtype_injective S)
    (Submodule.mkQ_surjective S) (LinearMap.exact_subtype_mkQ S)

/-- **Module-Length Euler Characteristic Conservation**: for any three-term cochain complex $K$
over a commutative ring $R$, the alternating `Module.length` identity
$\ell_R(H^0(K)) + \ell_R(C^1) + \ell_R(H^2(K)) = \ell_R(C^0) + \ell_R(H^1(K)) + \ell_R(C^2)$
holds unconditionally in $\mathbb{N}_\infty$. -/
theorem length_cohom_euler_conservation {K : ToroidalDivisorComplex.{u, v} R}
    (hK : K.IsCochainComplex) :
    Module.length R K.cohom0 + Module.length R K.C1 + Module.length R K.cohom2 =
      Module.length R K.C0 + Module.length R K.cohom1 + Module.length R K.C2 := by
  have hC0 : Module.length R K.C0 =
      Module.length R K.cohom0 + Module.length R (LinearMap.range K.d0) :=
    length_eq_ker_add_range K.d0
  have hC1 : Module.length R K.C1 =
      Module.length R (LinearMap.ker K.d1) + Module.length R (LinearMap.range K.d1) :=
    length_eq_ker_add_range K.d1
  have hKer1 : Module.length R (LinearMap.ker K.d1) =
      Module.length R (LinearMap.range K.d0) + Module.length R K.cohom1 := by
    rw [length_eq_submodule_add_quotient K.coboundariesInKer1,
      (K.coboundariesInKer1EquivRangeD0 hK).length_eq]
  have hC2 : Module.length R K.C2 =
      Module.length R (LinearMap.range K.d1) + Module.length R K.cohom2 :=
    length_eq_submodule_add_quotient (LinearMap.range K.d1)
  rw [hC0, hC1, hKer1, hC2]
  ac_rfl

/-- Signed integer module-length Euler characteristic
$\chi_\ell(C^\bullet(K)) = \ell_R(C^0) - \ell_R(C^1) + \ell_R(C^2) \in \mathbb{Z}$. -/
noncomputable def cochainLengthEulerChar (K : ToroidalDivisorComplex.{u, v} R) : ℤ :=
  ((Module.length R K.C0).toNat : ℤ) - ((Module.length R K.C1).toNat : ℤ) +
    ((Module.length R K.C2).toNat : ℤ)

/-- Signed integer cohomology-length Euler characteristic
$\chi_\ell(H^\bullet(K)) = \ell_R(H^0(K)) - \ell_R(H^1(K)) + \ell_R(H^2(K)) \in \mathbb{Z}$. -/
noncomputable def cohomLengthEulerChar (K : ToroidalDivisorComplex.{u, v} R) : ℤ :=
  ((Module.length R K.cohom0).toNat : ℤ) - ((Module.length R K.cohom1).toNat : ℤ) +
    ((Module.length R K.cohom2).toNat : ℤ)

/-- **Signed Finite-Length Euler Characteristic Conservation**: when $C^0, C^1, C^2$ have finite
$R$-module length, $\chi_\ell(H^\bullet(K)) = \chi_\ell(C^\bullet(K))$ in $\mathbb{Z}$. -/
theorem cohomLengthEulerChar_eq_cochainLengthEulerChar {K : ToroidalDivisorComplex.{u, v} R}
    (hK : K.IsCochainComplex) (h0 : IsFiniteLength R K.C0) (h1 : IsFiniteLength R K.C1)
    (h2 : IsFiniteLength R K.C2) :
    K.cohomLengthEulerChar = K.cochainLengthEulerChar := by
  have hC0Top : Module.length R K.C0 ≠ ⊤ := Module.length_ne_top_iff.mpr h0
  have hC1Top : Module.length R K.C1 ≠ ⊤ := Module.length_ne_top_iff.mpr h1
  have hC2Top : Module.length R K.C2 ≠ ⊤ := Module.length_ne_top_iff.mpr h2
  have hH0Top : Module.length R K.cohom0 ≠ ⊤ := ne_top_of_le_ne_top hC0Top
    (Module.length_le_of_injective (LinearMap.ker K.d0).subtype (Submodule.subtype_injective _))
  have hKer1Le : Module.length R (LinearMap.ker K.d1) ≤ Module.length R K.C1 :=
    Module.length_le_of_injective (LinearMap.ker K.d1).subtype (Submodule.subtype_injective _)
  have hH1Le : Module.length R K.cohom1 ≤ Module.length R (LinearMap.ker K.d1) :=
    Module.length_le_of_surjective K.coboundariesInKer1.mkQ (Submodule.mkQ_surjective _)
  have hH1Top : Module.length R K.cohom1 ≠ ⊤ := ne_top_of_le_ne_top hC1Top (hH1Le.trans hKer1Le)
  have hH2Top : Module.length R K.cohom2 ≠ ⊤ := ne_top_of_le_ne_top hC2Top
    (Module.length_le_of_surjective (LinearMap.range K.d1).mkQ (Submodule.mkQ_surjective _))
  have hCast : (((Module.length R K.cohom0).toNat + (Module.length R K.C1).toNat +
      (Module.length R K.cohom2).toNat : ℕ) : ℕ∞) =
      (((Module.length R K.C0).toNat + (Module.length R K.cohom1).toNat +
        (Module.length R K.C2).toNat : ℕ) : ℕ∞) := by
    push_cast
    rw [ENat.natCast_toNat hH0Top, ENat.natCast_toNat hC1Top, ENat.natCast_toNat hH2Top,
      ENat.natCast_toNat hC0Top, ENat.natCast_toNat hH1Top, ENat.natCast_toNat hC2Top]
    exact K.length_cohom_euler_conservation hK
  have hNat : (Module.length R K.cohom0).toNat + (Module.length R K.C1).toNat +
      (Module.length R K.cohom2).toNat =
        (Module.length R K.C0).toNat + (Module.length R K.cohom1).toNat +
          (Module.length R K.C2).toNat :=
    Nat.cast_injective hCast
  unfold cohomLengthEulerChar cochainLengthEulerChar
  lia

end CommRing

section Field

variable {F : Type u} [Field F]

/-- Cochain alternating dimension Euler characteristic
$\chi(C^\bullet(K)) = \dim_F C^0 - \dim_F C^1 + \dim_F C^2 \in \mathbb{Z}$. -/
noncomputable def cochainEulerChar (K : ToroidalDivisorComplex.{u, v} F) : ℤ :=
  (Module.finrank F K.C0 : ℤ) - (Module.finrank F K.C1 : ℤ) + (Module.finrank F K.C2 : ℤ)

/-- Cohomology alternating dimension Euler characteristic
$\chi(H^\bullet(K)) = \dim_F H^0(K) - \dim_F H^1(K) + \dim_F H^2(K) \in \mathbb{Z}$. -/
noncomputable def cohomEulerChar (K : ToroidalDivisorComplex.{u, v} F) : ℤ :=
  (Module.finrank F K.cohom0 : ℤ) - (Module.finrank F K.cohom1 : ℤ) +
    (Module.finrank F K.cohom2 : ℤ)

/-- **Exact Rank-Nullity Dimension Conservation**: for any finite-dimensional three-term cochain
complex $K$ over a field $F$,
$\dim_F H^0(K) + \dim_F C^1 + \dim_F H^2(K) = \dim_F C^0 + \dim_F H^1(K) + \dim_F C^2$. -/
theorem finrank_cohom_euler_conservation {K : ToroidalDivisorComplex.{u, v} F}
    [Module.Finite F K.C0] [Module.Finite F K.C1] [Module.Finite F K.C2]
    (hK : K.IsCochainComplex) :
    Module.finrank F K.cohom0 + Module.finrank F K.C1 + Module.finrank F K.cohom2 =
      Module.finrank F K.C0 + Module.finrank F K.cohom1 + Module.finrank F K.C2 := by
  have hRank0 := LinearMap.finrank_range_add_finrank_ker K.d0
  have hRank1 := LinearMap.finrank_range_add_finrank_ker K.d1
  have hQuot1 := Submodule.finrank_quotient_add_finrank K.coboundariesInKer1
  have hCobEquiv := LinearEquiv.finrank_eq (K.coboundariesInKer1EquivRangeD0 hK)
  have hQuot2 := Submodule.finrank_quotient_add_finrank (LinearMap.range K.d1)
  lia

/-- **Euler Characteristic Conservation in $\mathbb{Z}$**: for a finite-dimensional three-term
cochain complex $K$ over a field $F$, $\chi(H^\bullet(K)) = \chi(C^\bullet(K))$. -/
@[simp]
theorem cohomEulerChar_eq_cochainEulerChar {K : ToroidalDivisorComplex.{u, v} F}
    [Module.Finite F K.C0] [Module.Finite F K.C1] [Module.Finite F K.C2]
    (hK : K.IsCochainComplex) :
    K.cohomEulerChar = K.cochainEulerChar := by
  have hCons := K.finrank_cohom_euler_conservation hK
  unfold cohomEulerChar cochainEulerChar
  lia

end Field

end ToroidalDivisorComplex

/-! ### 2. Boundary Excision, Interior Cohomology $H^3_!$, and Non-Eisenstein Hecke Localization -/

/-- Hecke-equivariant middle-degree boundary excision sequence
$H^2(\partial) \xrightarrow{\delta} H^3_c \xrightarrow{j_{\mathrm{map}}} H^3
\xrightarrow{\mathrm{res}_{\mathrm{bdry}}} H^3(\partial)$ over a commutative Hecke ring
$\mathbb{T}$. -/
structure ThreefoldExcisionSequence (𝕋 : Type u) [CommRing 𝕋] : Type (max u (v + 1)) where
  /-- Degree-$2$ boundary cohomology module $H^2(\partial)$. -/
  H2Bdry : Type v
  /-- Compactly supported middle cohomology module $H^3_c$. -/
  H3c : Type v
  /-- Ordinary middle cohomology module $H^3$. -/
  H3 : Type v
  /-- Degree-$3$ boundary cohomology module $H^3(\partial)$. -/
  H3Bdry : Type v
  [addCommGroupH2Bdry : AddCommGroup H2Bdry]
  [moduleH2Bdry : Module 𝕋 H2Bdry]
  [addCommGroupH3c : AddCommGroup H3c]
  [moduleH3c : Module 𝕋 H3c]
  [addCommGroupH3 : AddCommGroup H3]
  [moduleH3 : Module 𝕋 H3]
  [addCommGroupH3Bdry : AddCommGroup H3Bdry]
  [moduleH3Bdry : Module 𝕋 H3Bdry]
  /-- Excision connecting homomorphism $\delta : H^2(\partial) \to_{\mathbb{T}} H^3_c$. -/
  delta : H2Bdry →ₗ[𝕋] H3c
  /-- Forget-supports canonical map $j_{\mathrm{map}} : H^3_c \to_{\mathbb{T}} H^3$. -/
  jMap : H3c →ₗ[𝕋] H3
  /-- Boundary restriction map
  $\mathrm{res}_{\mathrm{bdry}} : H^3 \to_{\mathbb{T}} H^3(\partial)$. -/
  resBdry : H3 →ₗ[𝕋] H3Bdry

attribute [instance]
  ThreefoldExcisionSequence.addCommGroupH2Bdry ThreefoldExcisionSequence.moduleH2Bdry
  ThreefoldExcisionSequence.addCommGroupH3c ThreefoldExcisionSequence.moduleH3c
  ThreefoldExcisionSequence.addCommGroupH3 ThreefoldExcisionSequence.moduleH3
  ThreefoldExcisionSequence.addCommGroupH3Bdry ThreefoldExcisionSequence.moduleH3Bdry

namespace ThreefoldExcisionSequence

variable {𝕋 : Type u} [CommRing 𝕋]

/-- Exactness predicate asserting $\mathrm{im}\,\delta = \ker j_{\mathrm{map}}$ and
$\mathrm{im}\,j_{\mathrm{map}} = \ker \mathrm{res}_{\mathrm{bdry}}$. -/
@[expose]
def IsExactExcision (E : ThreefoldExcisionSequence.{u, v} 𝕋) : Prop :=
  Function.Exact E.delta E.jMap ∧ Function.Exact E.jMap E.resBdry

/-- Submodule equality characterization of `IsExactExcision`:
$\mathrm{im}\,\delta = \ker j_{\mathrm{map}}$ and
$\mathrm{im}\,j_{\mathrm{map}} = \ker \mathrm{res}_{\mathrm{bdry}}$. -/
theorem isExactExcision_iff_range_eq_ker (E : ThreefoldExcisionSequence.{u, v} 𝕋) :
    E.IsExactExcision ↔
      LinearMap.range E.delta = LinearMap.ker E.jMap ∧
        LinearMap.range E.jMap = LinearMap.ker E.resBdry := by
  unfold IsExactExcision
  rw [LinearMap.exact_iff, LinearMap.exact_iff, eq_comm,
    @eq_comm _ (LinearMap.ker E.resBdry) (LinearMap.range E.jMap)]

/-- Interior middle cohomology $H^3_! := \mathrm{im}(j_{\mathrm{map}} : H^3_c \to H^3)$ as a
$\mathbb{T}$-submodule of $H^3$. -/
@[expose]
def interiorCohom (E : ThreefoldExcisionSequence.{u, v} 𝕋) : Submodule 𝕋 E.H3 :=
  LinearMap.range E.jMap

/-- Every compactly supported class maps into `interiorCohom`. -/
@[simp]
theorem jMap_mem_interiorCohom (E : ThreefoldExcisionSequence.{u, v} 𝕋) (c : E.H3c) :
    E.jMap c ∈ E.interiorCohom :=
  ⟨c, rfl⟩

/-- Image of the boundary restriction map
$\mathrm{im}(\mathrm{res}_{\mathrm{bdry}}) \subseteq H^3(\partial)$. -/
@[expose]
def boundaryImage (E : ThreefoldExcisionSequence.{u, v} 𝕋) : Submodule 𝕋 E.H3Bdry :=
  LinearMap.range E.resBdry

/-- **Fundamental Interior Short Exact Sequence**: under `IsExactExcision`, the sequence
$0 \to H^3_! \to H^3 \to \mathrm{im}(\mathrm{res}_{\mathrm{bdry}}) \to 0$ is a short exact sequence
of $\mathbb{T}$-modules. -/
theorem interior_short_exact {E : ThreefoldExcisionSequence.{u, v} 𝕋} (hE : E.IsExactExcision) :
    Function.Injective E.interiorCohom.subtype ∧
      Function.Surjective E.resBdry.rangeRestrict ∧
      Function.Exact E.interiorCohom.subtype E.resBdry.rangeRestrict := by
  have hRangeKer : E.interiorCohom = LinearMap.ker E.resBdry :=
    (E.isExactExcision_iff_range_eq_ker.mp hE).2
  refine ⟨Submodule.subtype_injective _, LinearMap.surjective_rangeRestrict E.resBdry, ?_⟩
  intro x
  change E.resBdry.rangeRestrict x = 0 ↔ ∃ y : E.interiorCohom, y.1 = x
  constructor
  · intro hx
    have hxKer : x ∈ LinearMap.ker E.resBdry := LinearMap.mem_ker.mpr (congrArg Subtype.val hx)
    rw [← hRangeKer] at hxKer
    exact ⟨⟨x, hxKer⟩, rfl⟩
  · rintro ⟨⟨y, hy⟩, rfl⟩
    rw [hRangeKer] at hy
    exact Subtype.ext (LinearMap.mem_ker.mp hy)

/-- **Coimage Isomorphism for Interior Cohomology**: under `IsExactExcision`, the forget-supports
map induces a canonical $\mathbb{T}$-linear isomorphism
$H^3_c / \mathrm{im}(\delta) \simeq_{\mathbb{T}} H^3_!$. -/
noncomputable def quotRangeDeltaEquivInteriorCohom {E : ThreefoldExcisionSequence.{u, v} 𝕋}
    (hE : E.IsExactExcision) :
    (E.H3c ⧸ LinearMap.range E.delta) ≃ₗ[𝕋] E.interiorCohom :=
  (Submodule.quotEquivOfEq _ _ (E.isExactExcision_iff_range_eq_ker.mp hE).1).trans
    E.jMap.quotKerEquivRange

/-- **Boundary Quotient Isomorphism**: under `IsExactExcision`, $\mathrm{res}_{\mathrm{bdry}}$
induces a canonical $\mathbb{T}$-linear isomorphism
$H^3 / H^3_! \simeq_{\mathbb{T}} \mathrm{im}(\mathrm{res}_{\mathrm{bdry}})$. -/
noncomputable def quotInteriorCohomEquivBoundaryImage {E : ThreefoldExcisionSequence.{u, v} 𝕋}
    (hE : E.IsExactExcision) :
    (E.H3 ⧸ E.interiorCohom) ≃ₗ[𝕋] E.boundaryImage :=
  (Submodule.quotEquivOfEq _ _ (E.isExactExcision_iff_range_eq_ker.mp hE).2).trans
    E.resBdry.quotKerEquivRange

/-- If $t \in \mathbb{T}$ annihilates $H^3(\partial)$ and acts surjectively on a
$\mathbb{T}$-submodule $W \le H^3$, then $\mathrm{res}_{\mathrm{bdry}}$ vanishes identically on $W$
and $W \le H^3_!$. -/
theorem le_interiorCohom_of_surjective_smul {E : ThreefoldExcisionSequence.{u, v} 𝕋}
    (hE : E.IsExactExcision) (t : 𝕋) (hAnn3 : ∀ b : E.H3Bdry, t • b = 0)
    (W : Submodule 𝕋 E.H3) (hSurj : ∀ w ∈ W, ∃ w' ∈ W, t • w' = w) :
    (∀ w ∈ W, E.resBdry w = 0) ∧ W ≤ E.interiorCohom := by
  have hVanish : ∀ w ∈ W, E.resBdry w = 0 := by
    intro w hw
    obtain ⟨w', -, rfl⟩ := hSurj w hw
    rw [LinearMap.map_smul, hAnn3]
  refine ⟨hVanish, fun w hw ↦ ?_⟩
  have hwKer : w ∈ LinearMap.ker E.resBdry := LinearMap.mem_ker.mpr (hVanish w hw)
  change w ∈ LinearMap.range E.jMap
  rwa [(E.isExactExcision_iff_range_eq_ker.mp hE).2]

/-- If $t \in \mathbb{T}$ annihilates both $H^2(\partial)$ and $H^3(\partial)$, then on any pair of
$\mathbb{T}$-submodules $W_c \le H^3_c$ and $W \le H^3$ with $j_{\mathrm{map}}(W_c) \le W$ such
that scalar multiplication by $t$ is injective on $W_c$, surjective on $W$, and lifts preimages
from $H^3_c$ into $W_c$, $j_{\mathrm{map}}$ restricts to a $\mathbb{T}$-linear isomorphism
$W_c \simeq_{\mathbb{T}} W$. -/
noncomputable def eigencomponentEquivOfBoundaryAnnihilator {E : ThreefoldExcisionSequence.{u, v} 𝕋}
    (hE : E.IsExactExcision) (t : 𝕋)
    (hAnn2 : ∀ a : E.H2Bdry, t • a = 0) (hAnn3 : ∀ b : E.H3Bdry, t • b = 0)
    (Wc : Submodule 𝕋 E.H3c) (W : Submodule 𝕋 E.H3)
    (hMaps : ∀ u ∈ Wc, E.jMap u ∈ W)
    (hInjT : ∀ u ∈ Wc, t • u = 0 → u = 0)
    (hSurjT : ∀ w ∈ W, ∃ w' ∈ W, t • w' = w)
    (hLift : ∀ c : E.H3c, E.jMap (t • c) ∈ W → t • c ∈ Wc) :
    Wc ≃ₗ[𝕋] W := by
  refine LinearEquiv.ofBijective (E.jMap.restrict (q := W) hMaps) ⟨?_, ?_⟩
  · rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ hEq
    apply Subtype.ext
    have hSubMem : u₁ - u₂ ∈ Wc := Wc.sub_mem hu₁ hu₂
    have hKer : u₁ - u₂ ∈ LinearMap.ker E.jMap := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact congrArg Subtype.val hEq
    rw [← (E.isExactExcision_iff_range_eq_ker.mp hE).1] at hKer
    obtain ⟨a, ha⟩ := hKer
    have hAnnDiff : t • (u₁ - u₂) = 0 := by
      rw [← ha, ← LinearMap.map_smul, hAnn2, map_zero]
    exact sub_eq_zero.mp (hInjT (u₁ - u₂) hSubMem hAnnDiff)
  · rintro ⟨w, hw⟩
    obtain ⟨w', hw', rfl⟩ := hSurjT w hw
    have hw'Int : w' ∈ E.interiorCohom :=
      (E.le_interiorCohom_of_surjective_smul hE t hAnn3 W hSurjT).2 hw'
    obtain ⟨c, hc⟩ := hw'Int
    have htcW : E.jMap (t • c) ∈ W := by
      rw [LinearMap.map_smul, hc]
      exact W.smul_mem t hw'
    refine ⟨⟨t • c, hLift c htcW⟩, Subtype.ext ?_⟩
    change E.jMap (t • c) = t • w'
    rw [LinearMap.map_smul, hc]

private lemma subsingleton_localizedModule_powers_of_annihilated {M : Type*} [AddCommGroup M]
    [Module 𝕋 M] (t : 𝕋) (hAnn : ∀ m : M, t • m = 0) :
    Subsingleton (LocalizedModule (Submonoid.powers t) M) where
  allEq x y := by
    have hZero : ∀ z : LocalizedModule (Submonoid.powers t) M, z = 0 := by
      refine LocalizedModule.induction_on fun m s ↦ ?_
      rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
      refine ⟨⟨t, 1, pow_one t⟩, ?_⟩
      rw [Submonoid.smul_def, Submonoid.smul_def, Submonoid.smul_def, Submonoid.smul_def,
        Submonoid.coe_one, one_smul, smul_zero, smul_zero]
      exact hAnn m
    rw [hZero x, hZero y]

/-- **Non-Eisenstein Localization Isomorphism $H^3_c[1/t] \simeq_{\mathbb{T}} H^3_![1/t]$**: if
$t \in \mathbb{T}$ annihilates $H^2(\partial)$, then localizing the coimage surjection
$H^3_c \twoheadrightarrow H^3_!$ away from $t$ yields a $\mathbb{T}$-linear isomorphism. -/
noncomputable def localizedH3cEquivInteriorCohom {E : ThreefoldExcisionSequence.{u, v} 𝕋}
    (hE : E.IsExactExcision) (t : 𝕋) (hAnn2 : ∀ a : E.H2Bdry, t • a = 0) :
    LocalizedModule (Submonoid.powers t) E.H3c ≃ₗ[𝕋]
      LocalizedModule (Submonoid.powers t) E.interiorCohom := by
  let S := Submonoid.powers t
  let jRest := E.jMap.rangeRestrict
  have hExDelta : Function.Exact E.delta jRest := by
    intro c
    rw [show jRest c = 0 ↔ c ∈ LinearMap.ker E.jMap from
      ⟨fun h ↦ LinearMap.mem_ker.mpr (congrArg Subtype.val h),
       fun h ↦ Subtype.ext (LinearMap.mem_ker.mp h)⟩]
    exact hE.1 c
  have hExSurj : Function.Exact jRest (0 : E.interiorCohom →ₗ[𝕋] Unit) := by
    intro y
    change (0 : Unit) = 0 ↔ y ∈ Set.range jRest
    exact ⟨fun _ ↦ LinearMap.surjective_rangeRestrict E.jMap y, fun _ ↦ rfl⟩
  have hLocEx1 := LocalizedModule.map_exact S E.delta jRest hExDelta
  have hLocEx2 := LocalizedModule.map_exact S jRest (0 : E.interiorCohom →ₗ[𝕋] Unit) hExSurj
  have hSub2 : Subsingleton (LocalizedModule S E.H2Bdry) :=
    subsingleton_localizedModule_powers_of_annihilated t hAnn2
  have hSubUnit : Subsingleton (LocalizedModule S Unit) :=
    subsingleton_localizedModule_powers_of_annihilated t fun _ ↦ Subsingleton.elim _ _
  let fLoc := IsLocalizedModule.map S (LocalizedModule.mkLinearMap S E.H3c)
    (LocalizedModule.mkLinearMap S E.interiorCohom) jRest
  refine LinearEquiv.ofBijective fLoc ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    obtain ⟨u, rfl⟩ := (hLocEx1 x).mp hx
    rw [Subsingleton.elim u 0, map_zero]
    exact Submodule.zero_mem ⊥
  · intro y
    exact (hLocEx2 y).mp (Subsingleton.elim _ _)

/-- **Non-Eisenstein Localization Isomorphism $H^3_![1/t] \simeq_{\mathbb{T}} H^3[1/t]$**: if
$t \in \mathbb{T}$ annihilates $H^3(\partial)$, then localizing the inclusion
$H^3_! \hookrightarrow H^3$ away from $t$ yields a $\mathbb{T}$-linear isomorphism. -/
noncomputable def localizedInteriorCohomEquivH3 {E : ThreefoldExcisionSequence.{u, v} 𝕋}
    (hE : E.IsExactExcision) (t : 𝕋) (hAnn3 : ∀ b : E.H3Bdry, t • b = 0) :
    LocalizedModule (Submonoid.powers t) E.interiorCohom ≃ₗ[𝕋]
      LocalizedModule (Submonoid.powers t) E.H3 := by
  let S := Submonoid.powers t
  have hExSub : Function.Exact E.interiorCohom.subtype E.resBdry := by
    intro x
    change E.resBdry x = 0 ↔ ∃ y : E.interiorCohom, y.1 = x
    rw [← LinearMap.mem_ker, ← (E.isExactExcision_iff_range_eq_ker.mp hE).2]
    exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩
  have hExZero : Function.Exact (0 : Unit →ₗ[𝕋] E.interiorCohom) E.interiorCohom.subtype := by
    intro u
    change u.1 = 0 ↔ u ∈ Set.range (0 : Unit →ₗ[𝕋] E.interiorCohom)
    constructor
    · intro hu
      exact ⟨(), (Subtype.ext hu).symm⟩
    · rintro ⟨_, rfl⟩
      rfl
  have hLocInj := LocalizedModule.map_exact S (0 : Unit →ₗ[𝕋] E.interiorCohom)
    E.interiorCohom.subtype hExZero
  have hLocSurj := LocalizedModule.map_exact S E.interiorCohom.subtype E.resBdry hExSub
  have hSub3 : Subsingleton (LocalizedModule S E.H3Bdry) :=
    subsingleton_localizedModule_powers_of_annihilated t hAnn3
  have hSubUnit : Subsingleton (LocalizedModule S Unit) :=
    subsingleton_localizedModule_powers_of_annihilated t fun _ ↦ Subsingleton.elim _ _
  let incLoc := IsLocalizedModule.map S (LocalizedModule.mkLinearMap S E.interiorCohom)
    (LocalizedModule.mkLinearMap S E.H3) E.interiorCohom.subtype
  refine LinearEquiv.ofBijective incLoc ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    obtain ⟨u, rfl⟩ := (hLocInj x).mp hx
    rw [Subsingleton.elim u 0, map_zero]
    exact Submodule.zero_mem ⊥
  · intro y
    exact (hLocSurj y).mp (Subsingleton.elim _ _)

/-- **Non-Eisenstein Full Localization Isomorphism $H^3_c[1/t] \simeq_{\mathbb{T}} H^3[1/t]$**:
when $t \in \mathbb{T}$ annihilates both boundary cohomology groups $H^2(\partial)$ and
$H^3(\partial)$, localizing away from $t$ collapses compactly supported, interior, and full middle
cohomology into canonically isomorphic $\mathbb{T}$-modules. -/
noncomputable def localizedH3cEquivH3 {E : ThreefoldExcisionSequence.{u, v} 𝕋}
    (hE : E.IsExactExcision) (t : 𝕋)
    (hAnn2 : ∀ a : E.H2Bdry, t • a = 0) (hAnn3 : ∀ b : E.H3Bdry, t • b = 0) :
    LocalizedModule (Submonoid.powers t) E.H3c ≃ₗ[𝕋]
      LocalizedModule (Submonoid.powers t) E.H3 :=
  (E.localizedH3cEquivInteriorCohom hE t hAnn2).trans
    (E.localizedInteriorCohomEquivH3 hE t hAnn3)

end ThreefoldExcisionSequence

/-! ### 3. Poincaré–Verdier Alternating Pairing and Even Symplectic Hecke Multiplicity -/

section SymplecticMultiplicity

variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]

/-- Left-separating radical triviality predicate
$\forall v,\, (\forall w,\, B(v, w) = 0) \Rightarrow v = 0$ on a bilinear form $B$. -/
@[expose]
def IsLeftSeparatingBilin (B : LinearMap.BilinForm F V) : Prop :=
  ∀ v : V, (∀ w : V, B v w = 0) → v = 0

private lemma skew_eq_of_isAlt {B : LinearMap.BilinForm F V} (hAlt : B.IsAlt) (u v : V) :
    B u v = -B v u := by
  rw [← hAlt.neg_eq u v, neg_neg]

private lemma nondegenerate_of_isAlt_isLeftSeparating {B : LinearMap.BilinForm F V}
    (hAlt : B.IsAlt) (hSep : IsLeftSeparatingBilin B) :
    B.Nondegenerate := by
  refine ⟨hSep, fun v hv ↦ hSep v fun w ↦ ?_⟩
  exact hAlt.isRefl w v (hv w)

private lemma isAlt_restrict {B : LinearMap.BilinForm F V} (hAlt : B.IsAlt) (W : Submodule F V) :
    (B.restrict W).IsAlt :=
  fun x ↦ hAlt.self_eq_zero x.1

/-- **Hyperbolic Plane Splitting Theorem**: on any nontrivial finite-dimensional $F$-vector space
$V$ admitting a left-separating alternating bilinear form $B$, there exist vectors $e, f \in V$
with $B(e, f) = 1$ whose $2$-dimensional hyperbolic plane $H = \mathrm{span}_F\{e, f\}$ splits $V$
as $V = H \oplus H^\perp$ with $B|_{H^\perp}$ alternating and left-separating. -/
theorem exists_hyperbolic_plane_isCompl_of_isAlt [FiniteDimensional F V] [Nontrivial V]
    {B : LinearMap.BilinForm F V} (hAlt : B.IsAlt) (hSep : IsLeftSeparatingBilin B) :
    ∃ e f : V, B e f = 1 ∧
      Module.finrank F (Submodule.span F ({e, f} : Set V)) = 2 ∧
      IsCompl (Submodule.span F ({e, f} : Set V))
        (B.orthogonal (Submodule.span F ({e, f} : Set V))) ∧
      IsLeftSeparatingBilin (B.restrict (B.orthogonal (Submodule.span F ({e, f} : Set V)))) := by
  obtain ⟨e, he0⟩ := exists_ne (0 : V)
  have hExPair : ∃ w : V, B e w ≠ 0 := by
    by_contra hAllZero
    push Not at hAllZero
    exact he0 (hSep e hAllZero)
  obtain ⟨w, hew⟩ := hExPair
  let f : V := (B e w)⁻¹ • w
  have hef : B e f = 1 := by
    change B e ((B e w)⁻¹ • w) = 1
    rw [B.smul_right, inv_mul_cancel₀ hew]
  have hfe : B f e = -1 := by
    rw [skew_eq_of_isAlt hAlt f e, hef]
  let H : Submodule F V := Submodule.span F ({e, f} : Set V)
  have heH : e ∈ H := Submodule.subset_span (Set.mem_insert e {f})
  have hfH : f ∈ H := Submodule.subset_span (Set.mem_insert_of_mem e rfl)
  -- Step 1: Prove `e` and `f` are linearly independent and `finrank F H = 2`.
  have hLinInd : LinearIndependent F ![e, f] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have hPairF : B (a • e + b • f) f = 0 := by rw [hab, B.zero_left]
    rw [B.add_left, B.smul_left, B.smul_left, hef, hAlt.self_eq_zero f, mul_one, mul_zero,
      add_zero] at hPairF
    have hPairE : B e (a • e + b • f) = 0 := by rw [hab, B.zero_right]
    rw [B.add_right, B.smul_right, B.smul_right, hAlt.self_eq_zero e, hef, mul_zero, zero_add,
      mul_one] at hPairE
    exact ⟨hPairF, hPairE⟩
  have hRangePair : Set.range ![e, f] = ({e, f} : Set V) := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, @eq_comm _ e x, @eq_comm _ f x]
  have hDimH : Module.finrank F H = 2 := by
    change Module.finrank F (Submodule.span F ({e, f} : Set V)) = 2
    rw [← hRangePair, finrank_span_eq_card hLinInd, Fintype.card_fin]
  -- Step 2: Prove `Disjoint H (B.orthogonal H)`, hence `IsCompl H (B.orthogonal H)`.
  have hDisj : Disjoint H (B.orthogonal H) := by
    rw [Submodule.disjoint_def]
    intro x hxH hxOrth
    rw [Submodule.mem_span_pair] at hxH
    obtain ⟨a, b, rfl⟩ := hxH
    have hxE : B e (a • e + b • f) = 0 := hxOrth e heH
    rw [B.add_right, B.smul_right, B.smul_right, hAlt.self_eq_zero e, hef, mul_zero, zero_add,
      mul_one] at hxE
    have hxF : B f (a • e + b • f) = 0 := hxOrth f hfH
    rw [B.add_right, B.smul_right, B.smul_right, hfe, hAlt.self_eq_zero f, mul_zero, add_zero,
      mul_neg, mul_one, neg_eq_zero] at hxF
    rw [hxF, hxE, zero_smul, zero_smul, add_zero]
  have hCompl : IsCompl H (B.orthogonal H) :=
    (B.isCompl_orthogonal_iff_disjoint hAlt.isRefl).mpr hDisj
  -- Step 3: Deduce left-separation on `B.orthogonal H` from `B.orthogonal (B.orthogonal H) = H`.
  have hNondeg : B.Nondegenerate := nondegenerate_of_isAlt_isLeftSeparating hAlt hSep
  have hOrthOrth : B.orthogonal (B.orthogonal H) = H :=
    B.orthogonal_orthogonal hNondeg hAlt.isRefl H
  have hComplPerp : IsCompl (B.orthogonal H) (B.orthogonal (B.orthogonal H)) := by
    rw [hOrthOrth]
    exact hCompl.symm
  have hNondegPerp : (B.restrict (B.orthogonal H)).Nondegenerate :=
    (B.restrict_nondegenerate_iff_isCompl_orthogonal hAlt.isRefl).mpr hComplPerp
  exact ⟨e, f, hef, hDimH, hCompl, hNondegPerp.1⟩

private lemma even_finrank_of_isAlt_aux :
    ∀ n : ℕ, ∀ (W : Type v) [AddCommGroup W] [Module F W] [FiniteDimensional F W],
      Module.finrank F W = n →
      ∀ (B : LinearMap.BilinForm F W), B.IsAlt → IsLeftSeparatingBilin B → Even n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ _ hn B hAlt hSep
    by_cases hn0 : n = 0
    · rw [hn0]
      exact Even.zero
    · have hPos : 0 < Module.finrank F W := by lia
      have hNontriv : Nontrivial W := Module.nontrivial_of_finrank_pos hPos
      obtain ⟨e, f, -, hDimH, -, hSepPerp⟩ :=
        exists_hyperbolic_plane_isCompl_of_isAlt hAlt hSep
      let H := Submodule.span F ({e, f} : Set W)
      have hNondeg : B.Nondegenerate := nondegenerate_of_isAlt_isLeftSeparating hAlt hSep
      have hDimPerp : Module.finrank F (B.orthogonal H) = n - 2 := by
        rw [B.finrank_orthogonal hNondeg H, hn, hDimH]
      have hGe2 : 2 ≤ n := by
        have hLe : Module.finrank F H ≤ Module.finrank F W := Submodule.finrank_le H
        change Module.finrank F (Submodule.span F ({e, f} : Set W)) ≤ Module.finrank F W at hLe
        rw [hDimH, hn] at hLe
        exact hLe
      have hLt : n - 2 < n := by lia
      have hEvenSub : Even (n - 2) :=
        ih (n - 2) hLt (B.orthogonal H) hDimPerp (B.restrict (B.orthogonal H))
          (isAlt_restrict hAlt (B.orthogonal H)) hSepPerp
      obtain ⟨k, hk⟩ := hEvenSub
      refine ⟨k + 1, ?_⟩
      lia

/-- **Symplectic Darboux Even-Dimension Theorem**: every finite-dimensional $F$-vector space $V$
admitting a left-separating alternating bilinear form $B$ has even dimension
`Even (Module.finrank F V)`. -/
theorem even_finrank_of_isAlt_isLeftSeparating [FiniteDimensional F V]
    {B : LinearMap.BilinForm F V} (hAlt : B.IsAlt) (hSep : IsLeftSeparatingBilin B) :
    Even (Module.finrank F V) :=
  even_finrank_of_isAlt_aux (Module.finrank F V) V rfl B hAlt hSep

private lemma not_exists_isAlt_isLeftSeparating_of_odd_finrank [FiniteDimensional F V]
    (hOdd : Odd (Module.finrank F V)) :
    ¬ ∃ B : LinearMap.BilinForm F V, B.IsAlt ∧ IsLeftSeparatingBilin B := by
  rintro ⟨B, hAlt, hSep⟩
  exact (Nat.not_even_iff_odd.mpr hOdd) (even_finrank_of_isAlt_isLeftSeparating hAlt hSep)

variable (F) in
/-- Standard rank-$1$ symmetric dot-product bilinear form $(u, v) \mapsto u_0 v_0$ on
`Fin 1 → F`. -/
@[expose]
def unitDotBilinForm : LinearMap.BilinForm F (Fin 1 → F) :=
  LinearMap.mk₂ F (fun u v ↦ u 0 * v 0)
    (fun u₁ u₂ v ↦ by simp only [Pi.add_apply]; ring)
    (fun c u v ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by simp only [Pi.add_apply]; ring)
    (fun c u v ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

variable (F) in
/-- **Symmetric vs. Alternating Parity Sharpness**: on the $1$-dimensional space `Fin 1 → F`
(`finrank = 1`, which is odd), `unitDotBilinForm F` is a symmetric left-separating bilinear form,
whereas no alternating left-separating bilinear form exists on `Fin 1 → F`. -/
theorem symmetric_admits_odd_finrank_one_but_not_alternating :
    Odd (Module.finrank F (Fin 1 → F)) ∧
      (unitDotBilinForm F).IsSymm ∧
      IsLeftSeparatingBilin (unitDotBilinForm F) ∧
      ¬ ∃ B : LinearMap.BilinForm F (Fin 1 → F), B.IsAlt ∧ IsLeftSeparatingBilin B := by
  have hDim1 : Module.finrank F (Fin 1 → F) = 1 := Module.finrank_fin_fun F
  have hOdd : Odd (Module.finrank F (Fin 1 → F)) := by
    rw [hDim1]
    exact odd_one
  refine ⟨hOdd, ⟨fun u v ↦ ?_⟩, ?_, not_exists_isAlt_isLeftSeparating_of_odd_finrank hOdd⟩
  · change u 0 * v 0 = v 0 * u 0
    ring
  · intro u hu
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hEval : u 0 * 1 = 0 := hu (fun _ ↦ 1)
    exact (mul_one (u 0)).symm.trans hEval

/-- Self-adjointness predicate $\forall u, v,\, B(T u, v) = B(u, T v)$ for an endomorphism
$T \in \mathrm{End}_F(V)$ with respect to a bilinear form $B$. -/
@[expose]
def IsSelfAdjointFor (B : LinearMap.BilinForm F V) (T : Module.End F V) : Prop :=
  ∀ u v : V, B (T u) v = B u (T v)

private lemma isSelfAdjointFor_sub_smul_pow {B : LinearMap.BilinForm F V} {T : Module.End F V}
    (hSA : IsSelfAdjointFor B T) (μ : F) (k : ℕ) :
    IsSelfAdjointFor B ((T - μ • (1 : Module.End F V)) ^ k) := by
  have hShift : IsSelfAdjointFor B (T - μ • (1 : Module.End F V)) := by
    intro u v
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, B.sub_left,
      B.smul_left, B.sub_right, B.smul_right, hSA u v]
  induction k with
  | zero =>
    intro u v
    simp only [pow_zero, one_apply_eq_self]
  | succ k ih =>
    intro u v
    calc B (((T - μ • (1 : Module.End F V)) ^ (k + 1)) u) v
        = B (((T - μ • (1 : Module.End F V)) ^ k) ((T - μ • (1 : Module.End F V)) u)) v := by
          rw [pow_succ]; rfl
      _ = B ((T - μ • (1 : Module.End F V)) u) (((T - μ • (1 : Module.End F V)) ^ k) v) := ih _ v
      _ = B u ((T - μ • (1 : Module.End F V)) (((T - μ • (1 : Module.End F V)) ^ k) v)) :=
          hShift u _
      _ = B u (((T - μ • (1 : Module.End F V)) ^ (k + 1)) v) := by
          rw [pow_succ']; rfl

private lemma bilin_eq_zero_of_ker_pow_aux {B : LinearMap.BilinForm F V} {T : Module.End F V}
    (hSA : IsSelfAdjointFor B T) {μ₁ μ₂ : F} (hNe : μ₁ ≠ μ₂) :
    ∀ s m n : ℕ, m + n = s →
      ∀ u ∈ LinearMap.ker ((T - μ₁ • (1 : Module.End F V)) ^ m),
      ∀ v ∈ LinearMap.ker ((T - μ₂ • (1 : Module.End F V)) ^ n), B u v = 0 := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro m n hs u hu v hv
    rcases m with _ | m
    · rw [pow_zero, LinearMap.mem_ker, one_apply_eq_self] at hu
      rw [hu, B.zero_left]
    · rcases n with _ | n
      · rw [pow_zero, LinearMap.mem_ker, one_apply_eq_self] at hv
        rw [hv, B.zero_right]
      · let S₁ := T - μ₁ • (1 : Module.End F V)
        let S₂ := T - μ₂ • (1 : Module.End F V)
        have hu' : S₁ u ∈ LinearMap.ker (S₁ ^ m) := by
          rw [LinearMap.mem_ker]
          change ((S₁ ^ m * S₁) u) = 0
          rw [← pow_succ]
          exact LinearMap.mem_ker.mp hu
        have hv' : S₂ v ∈ LinearMap.ker (S₂ ^ n) := by
          rw [LinearMap.mem_ker]
          change ((S₂ ^ n * S₂) v) = 0
          rw [← pow_succ]
          exact LinearMap.mem_ker.mp hv
        have hLeftZero : B (S₁ u) v = 0 :=
          ih (m + (n + 1)) (by lia) m (n + 1) rfl (S₁ u) hu' v hv
        have hRightZero : B u (S₂ v) = 0 :=
          ih ((m + 1) + n) (by lia) (m + 1) n rfl u hu (S₂ v) hv'
        have hDiff : B (S₁ u) v - B u (S₂ v) = (μ₂ - μ₁) * B u v := by
          simp only [S₁, S₂, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
            B.sub_left, B.smul_left, B.sub_right, B.smul_right, hSA u v]
          ring
        rw [hLeftZero, hRightZero, sub_zero] at hDiff
        have hSubNe : μ₂ - μ₁ ≠ 0 := sub_ne_zero.mpr hNe.symm
        exact (mul_eq_zero.mp hDiff.symm).resolve_left hSubNe

/-- **Mutual $B$-Orthogonality of Generalized Hecke Eigenspaces**: for a $B$-self-adjoint operator
$T \in \mathrm{End}_F(V)$ and distinct scalars $\mu_1 \neq \mu_2$, the generalized eigenspaces
`T.genEigenspace μ₁ k₁` and `T.genEigenspace μ₂ k₂` are mutually $B$-orthogonal for all
$k_1, k_2 \in \mathbb{N}_\infty$. -/
theorem bilin_eq_zero_of_mem_genEigenspace_of_ne {B : LinearMap.BilinForm F V} {T : Module.End F V}
    (hSA : IsSelfAdjointFor B T) {μ₁ μ₂ : F} (hNe : μ₁ ≠ μ₂) {k₁ k₂ : ℕ∞}
    {u v : V} (hu : u ∈ T.genEigenspace μ₁ k₁) (hv : v ∈ T.genEigenspace μ₂ k₂) :
    B u v = 0 := by
  obtain ⟨m, -, hum⟩ := Module.End.mem_genEigenspace.mp hu
  obtain ⟨n, -, hvn⟩ := Module.End.mem_genEigenspace.mp hv
  exact bilin_eq_zero_of_ker_pow_aux hSA hNe (m + n) m n rfl u hum v hvn

/-- **Nondegeneracy on Stabilized Generalized Eigenspaces**: for any $B$-self-adjoint operator
$T \in \mathrm{End}_F(V)$ on a finite-dimensional space $(V, B)$ with $B$ left-separating, the
restriction of $B$ to `T.maxGenEigenspace μ` is left-separating for every $\mu \in F$. -/
theorem isLeftSeparatingBilin_restrict_maxGenEigenspace [FiniteDimensional F V]
    {B : LinearMap.BilinForm F V} {T : Module.End F V}
    (hSep : IsLeftSeparatingBilin B) (hSA : IsSelfAdjointFor B T) (μ : F) :
    IsLeftSeparatingBilin (B.restrict (T.maxGenEigenspace μ)) := by
  let d := Module.finrank F V
  let S := T - μ • (1 : Module.End F V)
  have hMaxEq : T.maxGenEigenspace μ = LinearMap.ker (S ^ d) := by
    rw [T.maxGenEigenspace_eq_genEigenspace_finrank μ, Module.End.genEigenspace_nat]
  have hKer2d : LinearMap.ker (S ^ (d + d)) ≤ LinearMap.ker (S ^ d) := by
    rw [← Module.End.genEigenspace_nat (f := T) (μ := μ) (k := d + d), ← hMaxEq]
    exact T.genEigenspace_le_maximal μ (d + d)
  have hInfBot : LinearMap.ker (S ^ d) ⊓ LinearMap.range (S ^ d) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxKer, z, rfl⟩
    have hz2d : z ∈ LinearMap.ker (S ^ (d + d)) := by
      rw [LinearMap.mem_ker, pow_add]
      exact LinearMap.mem_ker.mp hxKer
    exact LinearMap.mem_ker.mp (hKer2d hz2d)
  have hSupTop : LinearMap.ker (S ^ d) ⊔ LinearMap.range (S ^ d) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hRN := LinearMap.finrank_range_add_finrank_ker (S ^ d)
    have hSupInf := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.ker (S ^ d)) (LinearMap.range (S ^ d))
    rw [hInfBot, finrank_bot, add_zero] at hSupInf
    lia
  have hPowSA : IsSelfAdjointFor B (S ^ d) := isSelfAdjointFor_sub_smul_pow hSA μ d
  rintro ⟨u, huMax⟩ huOrth
  apply Subtype.ext
  have huKer : u ∈ LinearMap.ker (S ^ d) := hMaxEq ▸ huMax
  refine hSep u fun w ↦ ?_
  have hwTop : w ∈ LinearMap.ker (S ^ d) ⊔ LinearMap.range (S ^ d) := by
    rw [hSupTop]
    exact Submodule.mem_top
  obtain ⟨y, hyKer, q, hqRange, rfl⟩ := Submodule.mem_sup.mp hwTop
  have hyMax : y ∈ T.maxGenEigenspace μ := hMaxEq.symm ▸ hyKer
  have hBuy : B u y = 0 := huOrth ⟨y, hyMax⟩
  obtain ⟨z, rfl⟩ := hqRange
  have hBuq : B u ((S ^ d) z) = 0 := by
    rw [← hPowSA u z, LinearMap.mem_ker.mp huKer, B.zero_left]
  rw [B.add_right, hBuy, hBuq, add_zero]

/-- **Even Generalized Hecke Multiplicity Theorem (Unconditional Fitting Form)**: for any
$B$-self-adjoint Hecke operator $T \in \mathrm{End}_F(V)$ on a finite-dimensional space $(V, B)$
with $B$ alternating and left-separating, every maximal generalized eigenspace
`T.maxGenEigenspace μ` ($= \ker(T - \mu I)^{\dim_F V}$) has even dimension (`2 ∣ finrank`). -/
theorem even_finrank_maxGenEigenspace [FiniteDimensional F V]
    {B : LinearMap.BilinForm F V} {T : Module.End F V}
    (hAlt : B.IsAlt) (hSep : IsLeftSeparatingBilin B) (hSA : IsSelfAdjointFor B T) (μ : F) :
    Even (Module.finrank F (T.maxGenEigenspace μ)) ∧
      2 ∣ Module.finrank F (T.maxGenEigenspace μ) := by
  have hEven : Even (Module.finrank F (T.maxGenEigenspace μ)) :=
    even_finrank_of_isAlt_isLeftSeparating
      (isAlt_restrict hAlt (T.maxGenEigenspace μ))
      (isLeftSeparatingBilin_restrict_maxGenEigenspace hSep hSA μ)
  exact ⟨hEven, even_iff_two_dvd.mp hEven⟩

/-- **Even Generalized Hecke Multiplicity Theorem (Split Exponent-$n$ Form)**: if $V$ is spanned by
level-$n$ generalized eigenspaces $\ker(T - \nu I)^n$ over a finite set $s \subset F$, then mutual
$B$-orthogonality implies that every $\ker(T - \mu I)^n$ ($\mu \in F$) inherits a left-separating
alternating restriction of $B$ and has even dimension (`2 ∣ finrank`). -/
theorem even_finrank_genEigenspace_of_sup_eq_top [FiniteDimensional F V]
    {B : LinearMap.BilinForm F V} {T : Module.End F V}
    (hAlt : B.IsAlt) (hSep : IsLeftSeparatingBilin B) (hSA : IsSelfAdjointFor B T)
    (s : Finset F) (n : ℕ) (hSpan : (s.sup fun ν ↦ T.genEigenspace ν n) = ⊤) (μ : F) :
    IsLeftSeparatingBilin (B.restrict (T.genEigenspace μ n)) ∧
      2 ∣ Module.finrank F (T.genEigenspace μ n) := by
  classical
  have hSepRest : IsLeftSeparatingBilin (B.restrict (T.genEigenspace μ n)) := by
    rintro ⟨u, hu⟩ huOrth
    apply Subtype.ext
    refine hSep u fun w ↦ ?_
    have hwMem : w ∈ s.sup fun ν ↦ T.genEigenspace ν n := by
      rw [hSpan]
      exact Submodule.mem_top
    have hOrthSup : ∀ t : Finset F, ∀ w' ∈ (t.sup fun ν ↦ T.genEigenspace ν n), B u w' = 0 := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro w' hw'
        rw [Finset.sup_empty, Submodule.mem_bot] at hw'
        rw [hw', B.zero_right]
      | insert ν t _ ih =>
        intro w' hw'
        rw [Finset.sup_insert, Submodule.mem_sup] at hw'
        obtain ⟨y, hy, z, hz, rfl⟩ := hw'
        have hBuy : B u y = 0 := by
          by_cases hEq : μ = ν
          · subst hEq
            exact huOrth ⟨y, hy⟩
          · exact bilin_eq_zero_of_mem_genEigenspace_of_ne hSA hEq hu hy
        rw [B.add_right, hBuy, ih z hz, add_zero]
    exact hOrthSup s w hwMem
  have hEven : Even (Module.finrank F (T.genEigenspace μ n)) :=
    even_finrank_of_isAlt_isLeftSeparating (isAlt_restrict hAlt (T.genEigenspace μ n)) hSepRest
  exact ⟨hSepRest, even_iff_two_dvd.mp hEven⟩

end SymplecticMultiplicity

/-! ### 4. Laumon–Weissauer Weight-Purity Separation and Lefschetz–Arthur Trace Isolation -/

section WeightPurityArithmetic

/-- No rational prime $p$ is a square in $\mathbb{N}$. -/
theorem not_isSquare_prime {p : ℕ} (hp : Nat.Prime p) : ¬ IsSquare p := by
  rintro ⟨r, hr⟩
  have hDvd : r ∣ p := ⟨r, hr⟩
  rcases hp.eq_one_or_self_of_dvd r hDvd with rfl | hpr
  · exact hp.ne_one hr
  · subst hpr
    have hPos : 0 < r := hp.pos
    have hr1 : r = 1 := by nlinarith
    exact hp.ne_one hr1

private lemma two_le_of_not_isSquare {q : ℕ} (hq : ¬ IsSquare q) : 2 ≤ q := by
  rcases q with _ | _ | q
  · exact False.elim (hq ⟨0, rfl⟩)
  · exact False.elim (hq ⟨1, rfl⟩)
  · lia

/-- **Even-vs.-Odd Weight Exponent Separation**: for every integer $q \ge 2$, every degree index
$i \in \mathbb{N}$, and every base half-weight shift $w_0 \in \mathbb{N}$,
$q^{2 i} \neq q^3$ and $q^{2 (i + w_0)} \neq q^{3 + 2 w_0}$. -/
theorem pow_two_mul_ne_pow_three {q : ℕ} (hq : 2 ≤ q) (i w₀ : ℕ) :
    q ^ (2 * i) ≠ q ^ 3 ∧ q ^ (2 * (i + w₀)) ≠ q ^ (3 + 2 * w₀) := by
  have hGt1 : 1 < q := by lia
  refine ⟨fun hEq ↦ ?_, fun hEqShift ↦ ?_⟩
  · have hExp : 2 * i = 3 := Nat.pow_right_injective hGt1 hEq
    lia
  · have hExpShift : 2 * (i + w₀) = 3 + 2 * w₀ := Nat.pow_right_injective hGt1 hEqShift
    lia

/-- **Prime Frobenius Weight Parity Separation**: for every prime $p$ and every $i \in \mathbb{N}$,
$\neg \mathrm{IsSquare}\,p$ and $p^{2 i} \neq p^3$. -/
theorem prime_not_isSquare_and_pow_two_mul_ne_pow_three {p : ℕ} (hp : Nat.Prime p) (i : ℕ) :
    ¬ IsSquare p ∧ p ^ (2 * i) ≠ p ^ 3 :=
  ⟨not_isSquare_prime hp, (pow_two_mul_ne_pow_three hp.two_le i 0).1⟩

/-- If $\neg \mathrm{IsSquare}\,q$, then $q^{2 i} \neq q^3$ for all $i \in \mathbb{N}$. -/
theorem pow_two_mul_ne_pow_three_of_not_isSquare {q : ℕ} (hq : ¬ IsSquare q) (i : ℕ) :
    q ^ (2 * i) ≠ q ^ 3 :=
  (pow_two_mul_ne_pow_three (two_le_of_not_isSquare hq) i 0).1

end WeightPurityArithmetic

/-- Cohomology grading $H^0, \dots, H^6$ of a threefold over a coefficient field $F$, equipped with
geometric/motivic Frobenius endomorphisms $F_p$ in each degree and base half-weight shift $w_0$. -/
structure ThreefoldCohomologyGrading (F : Type u) [Field F] : Type (max u (v + 1)) where
  /-- Degree-$0$ cohomology space $H^0$. -/
  H0 : Type v
  /-- Degree-$1$ cohomology space $H^1$. -/
  H1 : Type v
  /-- Degree-$2$ cohomology space $H^2$. -/
  H2 : Type v
  /-- Degree-$3$ cohomology space $H^3$. -/
  H3 : Type v
  /-- Degree-$4$ cohomology space $H^4$. -/
  H4 : Type v
  /-- Degree-$5$ cohomology space $H^5$. -/
  H5 : Type v
  /-- Degree-$6$ cohomology space $H^6$. -/
  H6 : Type v
  [addCommGroupH0 : AddCommGroup H0]
  [moduleH0 : Module F H0]
  [finiteDimensionalH0 : FiniteDimensional F H0]
  [addCommGroupH1 : AddCommGroup H1]
  [moduleH1 : Module F H1]
  [finiteDimensionalH1 : FiniteDimensional F H1]
  [addCommGroupH2 : AddCommGroup H2]
  [moduleH2 : Module F H2]
  [finiteDimensionalH2 : FiniteDimensional F H2]
  [addCommGroupH3 : AddCommGroup H3]
  [moduleH3 : Module F H3]
  [finiteDimensionalH3 : FiniteDimensional F H3]
  [addCommGroupH4 : AddCommGroup H4]
  [moduleH4 : Module F H4]
  [finiteDimensionalH4 : FiniteDimensional F H4]
  [addCommGroupH5 : AddCommGroup H5]
  [moduleH5 : Module F H5]
  [finiteDimensionalH5 : FiniteDimensional F H5]
  [addCommGroupH6 : AddCommGroup H6]
  [moduleH6 : Module F H6]
  [finiteDimensionalH6 : FiniteDimensional F H6]
  /-- Frobenius endomorphism on $H^0$. -/
  frob0 : Module.End F H0
  /-- Frobenius endomorphism on $H^1$. -/
  frob1 : Module.End F H1
  /-- Frobenius endomorphism on $H^2$. -/
  frob2 : Module.End F H2
  /-- Frobenius endomorphism on $H^3$. -/
  frob3 : Module.End F H3
  /-- Frobenius endomorphism on $H^4$. -/
  frob4 : Module.End F H4
  /-- Frobenius endomorphism on $H^5$. -/
  frob5 : Module.End F H5
  /-- Frobenius endomorphism on $H^6$. -/
  frob6 : Module.End F H6
  /-- Base motivic weight shift $w_0 \in \mathbb{N}$ of the coefficient system. -/
  baseWeight : ℕ

attribute [instance]
  ThreefoldCohomologyGrading.addCommGroupH0 ThreefoldCohomologyGrading.moduleH0
  ThreefoldCohomologyGrading.finiteDimensionalH0
  ThreefoldCohomologyGrading.addCommGroupH1 ThreefoldCohomologyGrading.moduleH1
  ThreefoldCohomologyGrading.finiteDimensionalH1
  ThreefoldCohomologyGrading.addCommGroupH2 ThreefoldCohomologyGrading.moduleH2
  ThreefoldCohomologyGrading.finiteDimensionalH2
  ThreefoldCohomologyGrading.addCommGroupH3 ThreefoldCohomologyGrading.moduleH3
  ThreefoldCohomologyGrading.finiteDimensionalH3
  ThreefoldCohomologyGrading.addCommGroupH4 ThreefoldCohomologyGrading.moduleH4
  ThreefoldCohomologyGrading.finiteDimensionalH4
  ThreefoldCohomologyGrading.addCommGroupH5 ThreefoldCohomologyGrading.moduleH5
  ThreefoldCohomologyGrading.finiteDimensionalH5
  ThreefoldCohomologyGrading.addCommGroupH6 ThreefoldCohomologyGrading.moduleH6
  ThreefoldCohomologyGrading.finiteDimensionalH6

namespace ThreefoldCohomologyGrading

variable {F : Type u} [Field F]

/-- Direct-sum Frobenius endomorphism on the total even-degree cohomology
$(H^0 \times H^2) \times (H^4 \times H^6)$. -/
@[expose]
def evenDegreeFrob (G : ThreefoldCohomologyGrading.{u, v} F) :
    Module.End F ((G.H0 × G.H2) × (G.H4 × G.H6)) :=
  (G.frob0.prodMap G.frob2).prodMap (G.frob4.prodMap G.frob6)

private lemma hasEigenvalue_prodMap_or {M N : Type*} [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] {f : Module.End F M} {g : Module.End F N} {μ : F}
    (h : Module.End.HasEigenvalue (f.prodMap g) μ) :
    Module.End.HasEigenvalue f μ ∨ Module.End.HasEigenvalue g μ := by
  obtain ⟨⟨x, y⟩, hEig, hNe⟩ := h.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hEig
  have hx : f x = μ • x := congrArg Prod.fst hEig
  have hy : g y = μ • y := congrArg Prod.snd hEig
  by_cases hx0 : x = 0
  · right
    have hy0 : y ≠ 0 := fun hy0 ↦ hNe (Prod.ext hx0 hy0)
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hy, hy0⟩
  · left
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hx, hx0⟩

/-- **Laumon–Weissauer Frobenius Weight-Purity Separation Theorem**: suppose an archimedean
modulus-squared assignment `normSq : F → ℕ` (with prime power $q \ge 2$) assigns $q^{2 (i + w_0)}$
to every eigenvalue of $F_p$ on $H^{2 i}$ ($i = 0, 1, 2, 3$) and $q^{3 + 2 w_0}$ to every
eigenvalue of $F_p$ on an $F_p$-invariant interior subspace $U \le H^3$. Then no eigenvalue of
$F_p$ on $H^0 \oplus H^2 \oplus H^4 \oplus H^6$ can equal any eigenvalue of $F_p|_U$. -/
theorem evenDegree_eigenvalue_ne_interiorH3 (G : ThreefoldCohomologyGrading.{u, v} F)
    {U : Submodule F G.H3} (hU : ∀ x ∈ U, G.frob3 x ∈ U)
    (normSq : F → ℕ) {q : ℕ} (hq : 2 ≤ q)
    (hW0 : ∀ α : F, G.frob0.HasEigenvalue α → normSq α = q ^ (2 * (0 + G.baseWeight)))
    (hW2 : ∀ α : F, G.frob2.HasEigenvalue α → normSq α = q ^ (2 * (1 + G.baseWeight)))
    (hW4 : ∀ α : F, G.frob4.HasEigenvalue α → normSq α = q ^ (2 * (2 + G.baseWeight)))
    (hW6 : ∀ α : F, G.frob6.HasEigenvalue α → normSq α = q ^ (2 * (3 + G.baseWeight)))
    (hW3 : ∀ β : F, Module.End.HasEigenvalue (G.frob3.restrict hU) β →
      normSq β = q ^ (3 + 2 * G.baseWeight))
    {α β : F} (hα : G.evenDegreeFrob.HasEigenvalue α)
    (hβ : Module.End.HasEigenvalue (G.frob3.restrict hU) β) :
    α ≠ β := by
  rintro rfl
  have hNormβ := hW3 α hβ
  rcases hasEigenvalue_prodMap_or hα with h02 | h46
  · rcases hasEigenvalue_prodMap_or h02 with h0 | h2
    · exact (pow_two_mul_ne_pow_three hq 0 G.baseWeight).2 ((hW0 α h0).symm.trans hNormβ)
    · exact (pow_two_mul_ne_pow_three hq 1 G.baseWeight).2 ((hW2 α h2).symm.trans hNormβ)
  · rcases hasEigenvalue_prodMap_or h46 with h4 | h6
    · exact (pow_two_mul_ne_pow_three hq 2 G.baseWeight).2 ((hW4 α h4).symm.trans hNormβ)
    · exact (pow_two_mul_ne_pow_three hq 3 G.baseWeight).2 ((hW6 α h6).symm.trans hNormβ)

/-- Degree-$d$ Frobenius power trace $\mathrm{tr}(F_p^m \mid H^d)$ for $d \in \mathrm{Fin}\,7$. -/
noncomputable def degreeTrace (G : ThreefoldCohomologyGrading.{u, v} F) (m : ℕ) : Fin 7 → F
  | ⟨0, _⟩ => LinearMap.trace F G.H0 (G.frob0 ^ m)
  | ⟨1, _⟩ => LinearMap.trace F G.H1 (G.frob1 ^ m)
  | ⟨2, _⟩ => LinearMap.trace F G.H2 (G.frob2 ^ m)
  | ⟨3, _⟩ => LinearMap.trace F G.H3 (G.frob3 ^ m)
  | ⟨4, _⟩ => LinearMap.trace F G.H4 (G.frob4 ^ m)
  | ⟨5, _⟩ => LinearMap.trace F G.H5 (G.frob5 ^ m)
  | ⟨6, _⟩ => LinearMap.trace F G.H6 (G.frob6 ^ m)

/-- Alternating Grothendieck–Lefschetz Frobenius trace
$\sum_{d=0}^6 (-1)^d \mathrm{tr}(F_p^m \mid H^d)$. -/
noncomputable def lefschetzTrace (G : ThreefoldCohomologyGrading.{u, v} F) (m : ℕ) : F :=
  ∑ d : Fin 7, (-1 : F) ^ (d : ℕ) * G.degreeTrace m d

/-- Matsushima–Oda–Weissauer vanishing of odd off-middle cohomology $H^1 = 0$ and $H^5 = 0$ on neat
Siegel modular threefolds. -/
@[expose]
def HasVanishingOddOffMiddle (G : ThreefoldCohomologyGrading.{u, v} F) : Prop :=
  Subsingleton G.H1 ∧ Subsingleton G.H5

private lemma trace_eq_zero_of_subsingleton {M : Type*} [AddCommGroup M] [Module F M]
    [Subsingleton M] (f : Module.End F M) : LinearMap.trace F M f = 0 := by
  rw [Subsingleton.elim f 0, map_zero]

private lemma prodMap_pow_eq {M N : Type*} [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] (f : Module.End F M) (g : Module.End F N) (m : ℕ) :
    (f.prodMap g : Module.End F (M × N)) ^ m = (f ^ m).prodMap (g ^ m) := by
  induction m with
  | zero =>
    ext x <;> rfl
  | succ m ih =>
    rw [pow_succ, ih, pow_succ, pow_succ]
    ext x <;> rfl

private lemma conj_pow_eq {M N : Type*} [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] (e : M ≃ₗ[F] N) (f : Module.End F M) (m : ℕ) :
    e.conj (f ^ m) = (e.conj f : Module.End F N) ^ m := by
  induction m with
  | zero =>
    ext y
    simp only [pow_zero, one_apply_eq_self, LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  | succ m ih =>
    ext y
    rw [pow_succ, pow_succ, ← ih]
    simp only [mul_apply_eq_comp, LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

private lemma trace_pow_eq_add_of_isCompl_invariant {M : Type*} [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] (f : Module.End F M) {U W : Submodule F M} (hUW : IsCompl U W)
    (hU : ∀ x ∈ U, f x ∈ U) (hW : ∀ x ∈ W, f x ∈ W) (m : ℕ) :
    LinearMap.trace F M (f ^ m) =
      LinearMap.trace F U ((f.restrict hU : Module.End F U) ^ m) +
        LinearMap.trace F W ((f.restrict hW : Module.End F W) ^ m) := by
  let e : (U × W) ≃ₗ[F] M := Submodule.prodEquivOfIsCompl U W hUW
  have hConj : e.conj ((f.restrict hU).prodMap (f.restrict hW)) = f := by
    ext x
    have hxTop : x ∈ U ⊔ W := by
      rw [hUW.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hxTop
    have h1 : e ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ = u + w := rfl
    have h2 : e ⟨⟨f u, hU u hu⟩, ⟨f w, hW w hw⟩⟩ = f u + f w := rfl
    have hSymm1 : e.symm (u + w) = ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ := e.symm_apply_eq.mpr h1.symm
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, hSymm1, LinearMap.prodMap_apply,
      LinearMap.restrict_apply, LinearMap.restrict_apply, h2, map_add]
  have hConjPow : e.conj (((f.restrict hU : Module.End F U) ^ m).prodMap
      ((f.restrict hW : Module.End F W) ^ m)) = f ^ m := by
    rw [← prodMap_pow_eq, conj_pow_eq, hConj]
  conv_lhs => rw [← hConjPow]
  rw [LinearMap.trace_conj', LinearMap.trace_prodMap']

/-- **Lefschetz–Arthur Alternating Trace Sign Isolation Theorem**: under odd off-middle cohomology
vanishing ($H^1 = H^5 = 0$), given $F_p$-invariant direct-sum decompositions
$H^2 = H^2_{\mathrm{SK}} \oplus H^2_{\mathrm{rem}}$,
$H^4 = H^4_{\mathrm{SK}} \oplus H^4_{\mathrm{rem}}$, and
$H^3 = H^3_{\mathrm{temp}} \oplus H^3_{\mathrm{rem}}$, the Saito–Kurokawa CAP contribution in
$H^2 \oplus H^4$ enters `lefschetzTrace` with sign $+1$, while the tempered general-type
contribution in $H^3_!$ enters with sign $-1$. -/
theorem lefschetzTrace_saitoKurokawa_interior_isolation (G : ThreefoldCohomologyGrading.{u, v} F)
    (hOdd : G.HasVanishingOddOffMiddle) (m : ℕ)
    {S2 R2 : Submodule F G.H2} (hC2 : IsCompl S2 R2)
    (hS2 : ∀ x ∈ S2, G.frob2 x ∈ S2) (hR2 : ∀ x ∈ R2, G.frob2 x ∈ R2)
    {S4 R4 : Submodule F G.H4} (hC4 : IsCompl S4 R4)
    (hS4 : ∀ x ∈ S4, G.frob4 x ∈ S4) (hR4 : ∀ x ∈ R4, G.frob4 x ∈ R4)
    {T3 R3 : Submodule F G.H3} (hC3 : IsCompl T3 R3)
    (hT3 : ∀ x ∈ T3, G.frob3 x ∈ T3) (hR3 : ∀ x ∈ R3, G.frob3 x ∈ R3) :
    G.lefschetzTrace m =
      (LinearMap.trace F S2 ((G.frob2.restrict hS2 : Module.End F S2) ^ m) +
        LinearMap.trace F S4 ((G.frob4.restrict hS4 : Module.End F S4) ^ m)) -
      LinearMap.trace F T3 ((G.frob3.restrict hT3 : Module.End F T3) ^ m) +
      (LinearMap.trace F G.H0 (G.frob0 ^ m) +
        LinearMap.trace F R2 ((G.frob2.restrict hR2 : Module.End F R2) ^ m) +
        LinearMap.trace F R4 ((G.frob4.restrict hR4 : Module.End F R4) ^ m) +
        LinearMap.trace F G.H6 (G.frob6 ^ m) -
        LinearMap.trace F R3 ((G.frob3.restrict hR3 : Module.End F R3) ^ m)) := by
  rcases hOdd with ⟨hSub1, hSub5⟩
  unfold lefschetzTrace
  rw [Fin.sum_univ_seven]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 7) : ℕ) = 3 from rfl,
    show ((4 : Fin 7) : ℕ) = 4 from rfl,
    show ((5 : Fin 7) : ℕ) = 5 from rfl,
    show ((6 : Fin 7) : ℕ) = 6 from rfl,
    degreeTrace]
  rw [trace_eq_zero_of_subsingleton (G.frob1 ^ m),
    trace_eq_zero_of_subsingleton (G.frob5 ^ m),
    trace_pow_eq_add_of_isCompl_invariant G.frob2 hC2 hS2 hR2 m,
    trace_pow_eq_add_of_isCompl_invariant G.frob3 hC3 hT3 hR3 m,
    trace_pow_eq_add_of_isCompl_invariant G.frob4 hC4 hS4 hR4 m]
  ring

end ThreefoldCohomologyGrading

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.LaumonWeissauerPerverse
