module

public import TauCeti.NumberTheory.ClassFieldTheory.FiniteCohomology.Basic
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TopologicallyFinitelyGenerated
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic

import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.CohomFp
import TauCeti.NumberTheory.ClassFieldTheory.Local.EulerCharacteristic.Theorem
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ClosedSubgroup
import TauCeti.Topology.Algebra.Group.Profinite.ProP.EulerCharacteristic.Finrank

/-!
# Local Galois Cohomology and Pro-$p$ Euler--Poincaré Bridges

This module defines the continuous three-term Euler--Poincaré characteristic and expected
degree-one dimension invariants on topological group representations `TopRep k G`, and bridges them
to `TauCeti`'s continuous Galois cohomology of $p$-adic local fields and topologically finitely
generated profinite pro-$p$ groups:

1. **Continuous Euler--Poincaré invariants**: `GaloisCohomology.contLocalEulerPoincareChar` and
   `GaloisCohomology.expectedContLocalH1Dim`, with evaluation lemmas, algebraic bridge
   `GaloisCohomology.expectedContLocalH1Dim_sub_natCast_finrank_one`, and isomorphism invariance
   along `e : A ≅ B` in `TopRep k G`.
2. **$p$-adic local field continuous Galois cohomology**: finiteness in degrees `i ≤ 2`, Tate's
   additive local Euler--Poincaré formula for finite smooth discrete $\mathbb{F}_p$-representations,
   the `H² = 0` specialization, and explicit `H¹` and Euler--Poincaré evaluations for trivial
   $\mathbb{F}_p$-coefficients across presence or absence of primitive $p$-th roots of unity.
3. **Profinite pro-$p$ open-subgroup scaling**: finite-dimensionality of `Hⁱ(G, 𝔽_p)` and
   `Hⁱ(U, 𝔽_p)`, two-term reductions when `cd_p G ≤ 1`, and index multiplicativity of
   `contLocalEulerPoincareChar` on open subgroups under `cd_p G ≤ 2` (with finite `H²(G, 𝔽_p)`) and
   unconditionally under `cd_p G ≤ 1`.

## Main declarations

* `GaloisCohomology.contLocalEulerPoincareChar`: continuous three-term alternating dimension sum in
  $\mathbb{Z}$.
* `GaloisCohomology.expectedContLocalH1Dim`: expected local degree-one cohomology dimension in
  $\mathbb{Z}$.
* `GaloisCohomology.expectedContLocalH1Dim_sub_natCast_finrank_one`: algebraic identity linking
  `expectedContLocalH1Dim`, $\dim_k H^1_{\mathrm{cont}}(G, A)$, and `contLocalEulerPoincareChar`.
* `GaloisCohomology.contLocalEulerPoincareChar_congr`,
  `GaloisCohomology.expectedContLocalH1Dim_congr`: invariance along `TopRep` isomorphisms.
* `GaloisCohomology.finiteDimensional_continuousCohomology_galRep_fp`: finite-dimensionality of
  `H^i(G_F, A)` for `i ≤ 2` over a nonarchimedean local field `F` in which `p ≠ 0`.
* `GaloisCohomology.natCast_finrank_continuousCohomology_one_galRep_fp`,
  `GaloisCohomology.contLocalEulerPoincareChar_galRep_fp`,
  `GaloisCohomology.finrank_continuousCohomology_one_galRep_fp_of_subsingleton_two`: Tate's local
  Euler--Poincaré dimension formulas over a finite compatible extension of `ℚ_[p]`.
* `GaloisCohomology.expectedContLocalH1Dim_trivialFp_localField`,
  `GaloisCohomology.expectedContLocalH1Dim_trivialFp_localField_of_not_mu`,
  `GaloisCohomology.expectedContLocalH1Dim_trivialFp_localField_of_isPrimitiveRoot`,
  `GaloisCohomology.natCast_finrank_cohomFp_one_eq_expectedContLocalH1Dim`,
  `GaloisCohomology.natCast_finrank_cohomFp_one_eq_expectedContLocalH1Dim_of_not_mu`,
  `GaloisCohomology.natCast_finrank_cohomFp_one_eq_of_isPrimitiveRoot`,
  `GaloisCohomology.contLocalEulerPoincareChar_trivialFp_localField`,
  `GaloisCohomology.contLocalEulerPoincareChar_trivialFp_padic`: trivial $\mathbb{F}_p$-coefficient
  `H¹` and Euler--Poincaré evaluations over $p$-adic local fields.
* `GaloisCohomology.finiteDimensional_cohomFp_of_le_one`,
  `GaloisCohomology.finiteDimensional_cohomFp_openSubgroup_of_le_one`,
  `GaloisCohomology.finiteDimensional_cohomFp_of_le_two`,
  `GaloisCohomology.finiteDimensional_cohomFp_openSubgroup_of_le_two`,
  `GaloisCohomology.subsingleton_cohomFp_two_openSubgroup_of_cd_le_one`,
  `GaloisCohomology.contLocalEulerPoincareChar_trivialFp_eq_twoTerm_of_cd_le_one`,
  `GaloisCohomology.contLocalEulerPoincareChar_openSubgroup_eq_twoTerm_of_cd_le_one`,
  `GaloisCohomology.contLocalEulerPoincareChar_trivialFp_openSubgroup`,
  `GaloisCohomology.contLocalEulerPoincareChar_trivialFp_openSubgroup_of_cd_le_one`:
  finite-dimensionality, two-term reductions, and open-subgroup multiplicativity of
  `contLocalEulerPoincareChar` for topologically finitely generated pro-$p$ groups.
-/

@[expose] public section

open CategoryTheory

namespace GaloisCohomology

/-! ### Continuous Euler--Poincaré invariants on `TopRep` -/

section ContinuousInvariants

universe u v w

variable {k : Type u} [Ring k] [TopologicalSpace k]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The continuous three-term Euler--Poincaré characteristic
$\dim_k H^0_{\mathrm{cont}}(G, A) - \dim_k H^1_{\mathrm{cont}}(G, A) +
\dim_k H^2_{\mathrm{cont}}(G, A) \in \mathbb{Z}$ of a topological representation $A$ of a
topological group $G$ over a topological ring $k$. -/
noncomputable def contLocalEulerPoincareChar (A : TopRep.{max v w} k G) : ℤ :=
  (Module.finrank k (continuousCohomology 0 A) : ℤ) -
    Module.finrank k (continuousCohomology 1 A) +
    Module.finrank k (continuousCohomology 2 A)

/-- Function-level defining equation for `contLocalEulerPoincareChar`. -/
theorem contLocalEulerPoincareChar_def :
    contLocalEulerPoincareChar.{u, v, w} (k := k) (G := G) = fun A ↦
      (Module.finrank k (continuousCohomology 0 A) : ℤ) -
        Module.finrank k (continuousCohomology 1 A) +
        Module.finrank k (continuousCohomology 2 A) :=
  rfl

/-- Pointwise evaluation of `GaloisCohomology.contLocalEulerPoincareChar`. -/
@[simp, grind =]
theorem contLocalEulerPoincareChar_apply (A : TopRep.{max v w} k G) :
    contLocalEulerPoincareChar A =
      (Module.finrank k (continuousCohomology 0 A) : ℤ) -
        Module.finrank k (continuousCohomology 1 A) +
        Module.finrank k (continuousCohomology 2 A) :=
  rfl

/-- The expected degree-one continuous cohomology dimension
$\dim_k H^0_{\mathrm{cont}}(G, A) + \dim_k H^2_{\mathrm{cont}}(G, A) + d \cdot \dim_k A \in
\mathbb{Z}$ of a topological representation $A$ at local degree parameter $d \in \mathbb{N}$. -/
noncomputable def expectedContLocalH1Dim (A : TopRep.{max v w} k G) (localDegree : ℕ) : ℤ :=
  (Module.finrank k (continuousCohomology 0 A) : ℤ) +
    Module.finrank k (continuousCohomology 2 A) +
    (localDegree : ℤ) * Module.finrank k A.V

/-- Function-level defining equation for `expectedContLocalH1Dim`. -/
theorem expectedContLocalH1Dim_def :
    expectedContLocalH1Dim.{u, v, w} (k := k) (G := G) =
      fun (A : TopRep.{max v w} k G) (localDegree : ℕ) ↦
        (Module.finrank k (continuousCohomology 0 A) : ℤ) +
          Module.finrank k (continuousCohomology 2 A) +
          (localDegree : ℤ) * Module.finrank k A.V :=
  rfl

/-- Pointwise evaluation of `GaloisCohomology.expectedContLocalH1Dim`. -/
@[simp, grind =]
theorem expectedContLocalH1Dim_apply (A : TopRep.{max v w} k G) (localDegree : ℕ) :
    expectedContLocalH1Dim A localDegree =
      (Module.finrank k (continuousCohomology 0 A) : ℤ) +
        Module.finrank k (continuousCohomology 2 A) +
        (localDegree : ℤ) * Module.finrank k A.V :=
  rfl

/-- Algebraic relation between `expectedContLocalH1Dim`, the degree-one continuous cohomology
dimension, and `contLocalEulerPoincareChar`. -/
theorem expectedContLocalH1Dim_sub_natCast_finrank_one
    (A : TopRep.{max v w} k G) (localDegree : ℕ) :
    expectedContLocalH1Dim A localDegree - Module.finrank k (continuousCohomology 1 A) =
      contLocalEulerPoincareChar A + (localDegree : ℤ) * Module.finrank k A.V := by
  simp only [expectedContLocalH1Dim_apply, contLocalEulerPoincareChar_apply]
  omega

private lemma finrank_continuousCohomology_congr {A B : TopRep.{max v w} k G}
    (e : A ≅ B) (n : ℕ) :
    Module.finrank k (continuousCohomology n A) =
      Module.finrank k (continuousCohomology n B) :=
  ((TauCeti.ContinuousCohomology.continuousCohomologyFunctor k G n).mapIso
    e).toContinuousLinearEquiv.toLinearEquiv.finrank_eq

/-- Isomorphic topological representations have equal continuous Euler--Poincaré
characteristics. -/
theorem contLocalEulerPoincareChar_congr {A B : TopRep.{max v w} k G} (e : A ≅ B) :
    contLocalEulerPoincareChar A = contLocalEulerPoincareChar B := by
  simp only [contLocalEulerPoincareChar_apply, finrank_continuousCohomology_congr e]

/-- Isomorphic topological representations have equal expected degree-one local cohomology
dimensions at every degree parameter. -/
theorem expectedContLocalH1Dim_congr {A B : TopRep.{max v w} k G} (e : A ≅ B)
    (localDegree : ℕ) :
    expectedContLocalH1Dim A localDegree = expectedContLocalH1Dim B localDegree := by
  have hV : Module.finrank k A.V = Module.finrank k B.V :=
    ((TopRep.toActionTopModFunc ⋙ Action.forget (TopModuleCat k) G).mapIso
      e).toContinuousLinearEquiv.toLinearEquiv.finrank_eq
  simp only [expectedContLocalH1Dim_apply, finrank_continuousCohomology_congr e, hV]

end ContinuousInvariants

/-! ### Concrete $p$-adic local field continuous Galois cohomology bridges -/

section FiniteCohomology

/-- Over a nonarchimedean local field `F` in which a prime `p` is nonzero, the continuous Galois
cohomology of any finite smooth discrete `𝔽_p`-representation is finite-dimensional over `𝔽_p` in
degrees `0`, `1`, and `2`. -/
theorem finiteDimensional_continuousCohomology_galRep_fp {p : ℕ} [Fact p.Prime] {F : Type}
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero (p : F)]
    (A : TauCeti.ClassFieldTheory.GalRep p F) [Finite A.V]
    [Fact (TauCeti.IsSmoothDiscrete (ZMod p) A)] {i : ℕ} (hi : i ≤ 2) :
    FiniteDimensional (ZMod p) (continuousCohomology i A) := by
  have : Finite (continuousCohomology i A) :=
    TauCeti.ClassFieldTheory.finite_H (NeZero.ne (p : F)) A Fact.out hi
  exact Module.Finite.of_finite

end FiniteCohomology

section PadicLocalFieldGalRep

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [TauCeti.FinitePadicExtension F p]

/-- Over a finite compatible extension `F` of `ℚ_[p]`, the `𝔽_p`-dimension of `H¹(G_F, A)` for any
finite smooth discrete `𝔽_p`-representation `A` equals `expectedContLocalH1Dim A [F : ℚ_[p]]`. -/
theorem natCast_finrank_continuousCohomology_one_galRep_fp
    (A : TauCeti.ClassFieldTheory.GalRep p F) [Finite A.V]
    [Fact (TauCeti.IsSmoothDiscrete (ZMod p) A)] :
    (Module.finrank (ZMod p) (continuousCohomology 1 A) : ℤ) =
      expectedContLocalH1Dim A (Module.finrank ℚ_[p] F) := by
  rw [expectedContLocalH1Dim_apply, TauCeti.ClassFieldTheory.eulerCharacteristic_finrank_fp p F A
    inferInstance]
  push_cast
  ring

/-- **Tate's local Euler--Poincaré formula** in additive form: over a finite compatible extension
`F` of `ℚ_[p]`, any finite smooth discrete `𝔽_p`-representation `A` satisfies
`contLocalEulerPoincareChar A = -[F : ℚ_[p]] * dim_{𝔽_p} A`. -/
theorem contLocalEulerPoincareChar_galRep_fp
    (A : TauCeti.ClassFieldTheory.GalRep p F) [Finite A.V]
    [Fact (TauCeti.IsSmoothDiscrete (ZMod p) A)] :
    contLocalEulerPoincareChar A =
      -(Module.finrank ℚ_[p] F : ℤ) * Module.finrank (ZMod p) A.V := by
  have h1 := natCast_finrank_continuousCohomology_one_galRep_fp A
  have hrel := expectedContLocalH1Dim_sub_natCast_finrank_one A (Module.finrank ℚ_[p] F)
  linarith

/-- When `H²(G_F, A)` vanishes for a finite smooth discrete `𝔽_p`-representation `A` over a finite
compatible extension `F` of `ℚ_[p]`, `dim_{𝔽_p} H¹(G_F, A) = dim_{𝔽_p} H⁰(G_F, A) +
[F : ℚ_[p]] * dim_{𝔽_p} A`. -/
theorem finrank_continuousCohomology_one_galRep_fp_of_subsingleton_two
    (A : TauCeti.ClassFieldTheory.GalRep p F) [Finite A.V]
    [Fact (TauCeti.IsSmoothDiscrete (ZMod p) A)] [Subsingleton (continuousCohomology 2 A)] :
    Module.finrank (ZMod p) (continuousCohomology 1 A) =
      Module.finrank (ZMod p) (continuousCohomology 0 A) +
        Module.finrank ℚ_[p] F * Module.finrank (ZMod p) A.V := by
  rw [TauCeti.ClassFieldTheory.eulerCharacteristic_finrank_fp p F A inferInstance,
    Module.finrank_zero_of_subsingleton (M := continuousCohomology 2 A), add_zero]

end PadicLocalFieldGalRep

section PadicLocalFieldTrivialFp

/-- For trivial `𝔽_p`-coefficients over a finite compatible extension `F` of `ℚ_[p]`,
`expectedContLocalH1Dim` evaluates to `1 + dim_{𝔽_p} H²(G_F, 𝔽_p) + [F : ℚ_[p]]`. -/
theorem expectedContLocalH1Dim_trivialFp_localField (p : ℕ) [Fact p.Prime] (F : Type)
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [TauCeti.FinitePadicExtension F p] :
    expectedContLocalH1Dim (TauCeti.trivialFp p (Field.absoluteGaloisGroup F))
        (Module.finrank ℚ_[p] F) =
      1 + (Module.finrank (ZMod p) (TauCeti.cohomFp p (Field.absoluteGaloisGroup F) 2) : ℤ) +
        Module.finrank ℚ_[p] F := by
  rw [expectedContLocalH1Dim_apply, TauCeti.finrank_cohomFp_zero,
    (TauCeti.trivialFpEquiv p (Field.absoluteGaloisGroup F)).finrank_eq,
    CommSemiring.finrank_self]
  push_cast
  ring

/-- If a finite compatible extension `F` of `ℚ_[p]` contains no primitive `p`th root of unity, then
`expectedContLocalH1Dim` for trivial `𝔽_p`-coefficients equals `[F : ℚ_[p]] + 1`. -/
theorem expectedContLocalH1Dim_trivialFp_localField_of_not_mu {p : ℕ} [Fact p.Prime] {F : Type}
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [TauCeti.FinitePadicExtension F p] (hmu : ¬ ∃ ζ : F, IsPrimitiveRoot ζ p) :
    expectedContLocalH1Dim (TauCeti.trivialFp p (Field.absoluteGaloisGroup F))
        (Module.finrank ℚ_[p] F) =
      (Module.finrank ℚ_[p] F : ℤ) + 1 := by
  rw [expectedContLocalH1Dim_trivialFp_localField p F,
    TauCeti.finrank_cohomFp_two_absoluteGaloisGroup_of_not_mu p F hmu]
  omega

/-- If a finite compatible extension `F` of `ℚ_[p]` contains a primitive `p`th root of unity, then
`expectedContLocalH1Dim` for trivial `𝔽_p`-coefficients equals `[F : ℚ_[p]] + 2`. -/
theorem expectedContLocalH1Dim_trivialFp_localField_of_isPrimitiveRoot {p : ℕ} [Fact p.Prime]
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [TauCeti.FinitePadicExtension F p] {ζ : F} (hζ : IsPrimitiveRoot ζ p) :
    expectedContLocalH1Dim (TauCeti.trivialFp p (Field.absoluteGaloisGroup F))
        (Module.finrank ℚ_[p] F) =
      (Module.finrank ℚ_[p] F : ℤ) + 2 := by
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  rw [expectedContLocalH1Dim_trivialFp_localField p F,
    TauCeti.ClassFieldTheory.finrank_cohomFp_two_absoluteGaloisGroup_of_isPrimitiveRoot hζ]
  omega

/-- For trivial `𝔽_p`-coefficients over a finite compatible extension `F` of `ℚ_[p]`, the
integer-cast `𝔽_p`-dimension of `H¹(G_F, 𝔽_p)` equals `expectedContLocalH1Dim` at
`[F : ℚ_[p]]`. -/
theorem natCast_finrank_cohomFp_one_eq_expectedContLocalH1Dim (p : ℕ) [Fact p.Prime] (F : Type)
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [TauCeti.FinitePadicExtension F p] :
    (Module.finrank (ZMod p) (TauCeti.cohomFp p (Field.absoluteGaloisGroup F) 1) : ℤ) =
      expectedContLocalH1Dim (TauCeti.trivialFp p (Field.absoluteGaloisGroup F))
        (Module.finrank ℚ_[p] F) := by
  have : Fact (TauCeti.IsSmoothDiscrete (ZMod p)
      (TauCeti.trivialFp p (Field.absoluteGaloisGroup F))) :=
    ⟨TauCeti.isSmoothDiscrete_trivialFp p (Field.absoluteGaloisGroup F)⟩
  exact natCast_finrank_continuousCohomology_one_galRep_fp
    (TauCeti.trivialFp p (Field.absoluteGaloisGroup F))

/-- If a finite compatible extension `F` of `ℚ_[p]` contains no primitive `p`th root of unity, then
the integer-cast `𝔽_p`-dimension of `H¹(G_F, 𝔽_p)` equals `expectedContLocalH1Dim` for trivial
`𝔽_p`-coefficients, which equals `[F : ℚ_[p]] + 1`. -/
theorem natCast_finrank_cohomFp_one_eq_expectedContLocalH1Dim_of_not_mu {p : ℕ} [Fact p.Prime]
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [TauCeti.FinitePadicExtension F p] (hmu : ¬ ∃ ζ : F, IsPrimitiveRoot ζ p) :
    (Module.finrank (ZMod p) (TauCeti.cohomFp p (Field.absoluteGaloisGroup F) 1) : ℤ) =
      expectedContLocalH1Dim (TauCeti.trivialFp p (Field.absoluteGaloisGroup F))
        (Module.finrank ℚ_[p] F) ∧
    expectedContLocalH1Dim (TauCeti.trivialFp p (Field.absoluteGaloisGroup F))
        (Module.finrank ℚ_[p] F) =
      (Module.finrank ℚ_[p] F : ℤ) + 1 :=
  ⟨natCast_finrank_cohomFp_one_eq_expectedContLocalH1Dim p F,
    expectedContLocalH1Dim_trivialFp_localField_of_not_mu hmu⟩

/-- If a finite compatible extension `F` of `ℚ_[p]` contains a primitive `p`th root of unity, then
the integer-cast `𝔽_p`-dimension of `H¹(G_F, 𝔽_p)` equals `expectedContLocalH1Dim` for trivial
`𝔽_p`-coefficients, which equals `[F : ℚ_[p]] + 2`. -/
theorem natCast_finrank_cohomFp_one_eq_of_isPrimitiveRoot {p : ℕ} [Fact p.Prime] {F : Type}
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [TauCeti.FinitePadicExtension F p] {ζ : F} (hζ : IsPrimitiveRoot ζ p) :
    (Module.finrank (ZMod p) (TauCeti.cohomFp p (Field.absoluteGaloisGroup F) 1) : ℤ) =
      expectedContLocalH1Dim (TauCeti.trivialFp p (Field.absoluteGaloisGroup F))
        (Module.finrank ℚ_[p] F) ∧
    expectedContLocalH1Dim (TauCeti.trivialFp p (Field.absoluteGaloisGroup F))
        (Module.finrank ℚ_[p] F) =
      (Module.finrank ℚ_[p] F : ℤ) + 2 :=
  ⟨natCast_finrank_cohomFp_one_eq_expectedContLocalH1Dim p F,
    expectedContLocalH1Dim_trivialFp_localField_of_isPrimitiveRoot hζ⟩

/-- For trivial `𝔽_p`-coefficients over a finite compatible extension `F` of `ℚ_[p]`,
`contLocalEulerPoincareChar` equals `-[F : ℚ_[p]]`. -/
theorem contLocalEulerPoincareChar_trivialFp_localField (p : ℕ) [Fact p.Prime] (F : Type)
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [TauCeti.FinitePadicExtension F p] :
    contLocalEulerPoincareChar (TauCeti.trivialFp p (Field.absoluteGaloisGroup F)) =
      -(Module.finrank ℚ_[p] F : ℤ) := by
  have : Fact (TauCeti.IsSmoothDiscrete (ZMod p)
      (TauCeti.trivialFp p (Field.absoluteGaloisGroup F))) :=
    ⟨TauCeti.isSmoothDiscrete_trivialFp p (Field.absoluteGaloisGroup F)⟩
  rw [contLocalEulerPoincareChar_galRep_fp (TauCeti.trivialFp p (Field.absoluteGaloisGroup F)),
    (TauCeti.trivialFpEquiv p (Field.absoluteGaloisGroup F)).finrank_eq,
    CommSemiring.finrank_self, Nat.cast_one, mul_one]

/-- Over `ℚ_[p]` itself, the continuous Euler--Poincaré characteristic of trivial
`𝔽_p`-coefficients is `-1`. -/
theorem contLocalEulerPoincareChar_trivialFp_padic (p : ℕ) [Fact p.Prime] :
    contLocalEulerPoincareChar (TauCeti.trivialFp p (Field.absoluteGaloisGroup ℚ_[p])) = -1 := by
  rw [contLocalEulerPoincareChar_trivialFp_localField p ℚ_[p], CommSemiring.finrank_self,
    Nat.cast_one]

end PadicLocalFieldTrivialFp

/-! ### Profinite pro-$p$ open-subgroup Euler--Poincaré scaling -/

section CohomDimOneTwoTerm

universe u

/-- When `cd_p G ≤ 1` and `ZMod p` is nontrivial, degree-two continuous cohomology `H²(G, ZMod p)`
with trivial coefficients vanishes, reducing `contLocalEulerPoincareChar` to the two-term
difference `dim H⁰(G, ZMod p) - dim H¹(G, ZMod p)` in `ℤ`. -/
theorem contLocalEulerPoincareChar_trivialFp_eq_twoTerm_of_cd_le_one
    {p : ℕ} [Nontrivial (ZMod p)] {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hcd : TauCeti.CohomologicalDimensionLE.{u} p G 1) :
    contLocalEulerPoincareChar (TauCeti.trivialFp p G) =
      (Module.finrank (ZMod p) (TauCeti.cohomFp p G 0) : ℤ) -
        Module.finrank (ZMod p) (TauCeti.cohomFp p G 1) := by
  have : Subsingleton (TauCeti.cohomFp p G 2) := hcd.subsingleton_cohomFp one_lt_two
  rw [contLocalEulerPoincareChar_apply,
    Module.finrank_zero_of_subsingleton (M := TauCeti.cohomFp p G 2), Nat.cast_zero, add_zero]

/-- For any open subgroup `U` of a profinite group `G` with `cd_p G ≤ 1`, degree-two continuous
cohomology `H²(U, ZMod p)` with trivial coefficients vanishes. -/
theorem subsingleton_cohomFp_two_openSubgroup_of_cd_le_one
    {p : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (hcd : TauCeti.CohomologicalDimensionLE.{u} p G 1) (U : OpenSubgroup G) :
    Subsingleton (TauCeti.cohomFp p U.toSubgroup 2) :=
  (hcd.of_isClosed U.isClosed).subsingleton_cohomFp one_lt_two

/-- For any open subgroup `U` of a profinite group `G` with `cd_p G ≤ 1` and nontrivial `ZMod p`,
`contLocalEulerPoincareChar` on `U` with trivial `ZMod p`-coefficients reduces to the two-term
difference `dim H⁰(U, ZMod p) - dim H¹(U, ZMod p)` in `ℤ`. -/
theorem contLocalEulerPoincareChar_openSubgroup_eq_twoTerm_of_cd_le_one
    {p : ℕ} [Nontrivial (ZMod p)] {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (hcd : TauCeti.CohomologicalDimensionLE.{u} p G 1) (U : OpenSubgroup G) :
    contLocalEulerPoincareChar (TauCeti.trivialFp p U.toSubgroup) =
      (Module.finrank (ZMod p) (TauCeti.cohomFp p U.toSubgroup 0) : ℤ) -
        Module.finrank (ZMod p) (TauCeti.cohomFp p U.toSubgroup 1) :=
  contLocalEulerPoincareChar_trivialFp_eq_twoTerm_of_cd_le_one (hcd.of_isClosed U.isClosed)

end CohomDimOneTwoTerm

section ProPOpenSubgroup

universe u

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- For a topologically finitely generated profinite pro-`p` group `G`, the continuous cohomology
`Hⁱ(G, 𝔽_p)` with trivial `𝔽_p`-coefficients is finite-dimensional over `𝔽_p` for `i ≤ 1`. -/
theorem finiteDimensional_cohomFp_of_le_one
    (hG : TauCeti.IsProP p G) (hfg : TauCeti.IsTopologicallyFinitelyGenerated G)
    {i : ℕ} (hi : i ≤ 1) :
    FiniteDimensional (ZMod p) (TauCeti.cohomFp p G i) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
  · infer_instance
  · exact hG.finite_cohomFp_one_iff.mpr hfg

/-- For any open subgroup `U` of a topologically finitely generated profinite pro-`p` group `G`,
`Hⁱ(U, 𝔽_p)` with trivial `𝔽_p`-coefficients is finite-dimensional over `𝔽_p` for `i ≤ 1`. -/
theorem finiteDimensional_cohomFp_openSubgroup_of_le_one
    (hG : TauCeti.IsProP p G) (hfg : TauCeti.IsTopologicallyFinitelyGenerated G)
    (U : OpenSubgroup G) {i : ℕ} (hi : i ≤ 1) :
    FiniteDimensional (ZMod p) (TauCeti.cohomFp p U.toSubgroup i) := by
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.mp U.isClosed.isCompact
  exact finiteDimensional_cohomFp_of_le_one (hG.subgroup U.toSubgroup) (hfg.of_openSubgroup U) hi

/-- For a topologically finitely generated profinite pro-`p` group `G` with `H²(G, 𝔽_p)` finite,
`Hⁱ(G, 𝔽_p)` is finite-dimensional over `𝔽_p` for `i ≤ 2`. -/
theorem finiteDimensional_cohomFp_of_le_two
    (hG : TauCeti.IsProP p G) (hfg : TauCeti.IsTopologicallyFinitelyGenerated G)
    [Finite (TauCeti.cohomFp p G 2)] {i : ℕ} (hi : i ≤ 2) :
    FiniteDimensional (ZMod p) (TauCeti.cohomFp p G i) := by
  by_cases hi1 : i ≤ 1
  · exact finiteDimensional_cohomFp_of_le_one hG hfg hi1
  · obtain rfl : i = 2 := by omega
    exact Module.Finite.of_finite

/-- For any open subgroup `U` of a topologically finitely generated profinite pro-`p` group `G`
with `H²(G, 𝔽_p)` finite, `Hⁱ(U, 𝔽_p)` is finite-dimensional over `𝔽_p` for `i ≤ 2`. -/
theorem finiteDimensional_cohomFp_openSubgroup_of_le_two
    (hG : TauCeti.IsProP p G) (hfg : TauCeti.IsTopologicallyFinitelyGenerated G)
    [Finite (TauCeti.cohomFp p G 2)] (U : OpenSubgroup G) {i : ℕ} (hi : i ≤ 2) :
    FiniteDimensional (ZMod p) (TauCeti.cohomFp p U.toSubgroup i) := by
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.mp U.isClosed.isCompact
  have : Finite (TauCeti.cohomFp p U.toSubgroup 2) := hG.finite_cohomFp_openSubgroup U
  exact finiteDimensional_cohomFp_of_le_two (hG.subgroup U.toSubgroup) (hfg.of_openSubgroup U) hi

/-- **Open-subgroup Euler--Poincaré scaling (`cd_p G ≤ 2`).** For a topologically finitely
generated profinite pro-`p` group `G` with `cd_p G ≤ 2` and `H²(G, 𝔽_p)` finite, and any open
subgroup `U`, `contLocalEulerPoincareChar` with trivial `𝔽_p`-coefficients scales by the subgroup
index `[G : U]`. -/
theorem contLocalEulerPoincareChar_trivialFp_openSubgroup
    (hG : TauCeti.IsProP p G) (hfg : TauCeti.IsTopologicallyFinitelyGenerated G)
    (hcd : TauCeti.CohomologicalDimensionLE.{u} p G 2) [Finite (TauCeti.cohomFp p G 2)]
    (U : OpenSubgroup G) :
    contLocalEulerPoincareChar (TauCeti.trivialFp p U.toSubgroup) =
      U.toSubgroup.index * contLocalEulerPoincareChar (TauCeti.trivialFp p G) := by
  simp only [contLocalEulerPoincareChar_apply]
  exact hcd.finrank_cohomFp_zero_sub_finrank_cohomFp_one_add_finrank_cohomFp_two_openSubgroup
    hG hfg U

/-- **Open-subgroup Euler--Poincaré scaling (`cd_p G ≤ 1`).** When `cd_p G ≤ 1`, degree-two
cohomology `H²(G, 𝔽_p)` vanishes automatically, so `contLocalEulerPoincareChar` with trivial
`𝔽_p`-coefficients scales by `[G : U]` without any separate finiteness assumption on `H²`. -/
theorem contLocalEulerPoincareChar_trivialFp_openSubgroup_of_cd_le_one
    (hG : TauCeti.IsProP p G) (hfg : TauCeti.IsTopologicallyFinitelyGenerated G)
    (hcd : TauCeti.CohomologicalDimensionLE.{u} p G 1) (U : OpenSubgroup G) :
    contLocalEulerPoincareChar (TauCeti.trivialFp p U.toSubgroup) =
      U.toSubgroup.index * contLocalEulerPoincareChar (TauCeti.trivialFp p G) := by
  have : Subsingleton (TauCeti.cohomFp p G 2) := hcd.subsingleton_cohomFp one_lt_two
  exact contLocalEulerPoincareChar_trivialFp_openSubgroup hG hfg (hcd.mono one_le_two) U

end ProPOpenSubgroup

end GaloisCohomology
