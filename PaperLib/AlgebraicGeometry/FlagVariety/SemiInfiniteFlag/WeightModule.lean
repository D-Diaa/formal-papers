/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.SemiInfiniteFlag.KNOS
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification

import PaperLib.AlgebraicGeometry.SemiInfiniteFlag.RationalTransport
import PaperLib.LinearAlgebra.RootSystem.MinusculeStem

/-!
# Semi-Infinite Flag Manifolds: Simply-Laced Equivariant $K$-Theory Weight Module

Construction under standard Lean axioms of the `WeightGroupAlgebra P`-module structure on
`SemiInfKGroup P` modeling the $(H \times \mathbb{C}^*)$-equivariant $K$-group
$\mathbf{K} \subset K_{H \times \mathbb{C}^*}(\mathbf{Q}_G^{\mathrm{rat}})$ of the
semi-infinite flag manifold for every simply-laced finite irreducible reduced crystallographic root
system `(P, b)` over a characteristic-zero field `R` (Kato–Naito–Sagaki 2020, Sec. 6 & Thm. 6.5;
Orr 2023, Thm. 5.1; Kouno–Naito–Orr–Sagaki 2021, Thm. 3.14). The action is constructed via
alcove-path walk sums (`AlcoveWeightModule`) and characteristic-zero rational-model transport
(`RationalTransport`), including on type `E₈`:

1. **Simply-laced equivariant $K$-theory weight module and KNOS formula**:
   `semiInfWeightModule`, `semiInfWeightModule_isScalarTower`, `semiInfWeightAction`,
   `semiInfWeightAction_zero`, `semiInfWeightAction_add`, `semiInfWeightAction_smul`,
   `semiInfWeightAction_add_right`, `semiInfWeightAction_sum`, `semiInfWeightAction_twistShift`,
   `semiInfWeightAction_schubertLineBundle`, `knos_inverseKChevalley_minuscule`,
   `semiInfWeightAction_ne_self_of_isSimplyLaced` (nontriviality on all simply-laced types,
   including `E₈`), and `kns_orr_knos_semiInfKGroup_weightModule`.
2. **Rank-one model and hypothesis-sharpness counterexamples**:
   - `exists_nontrivial_twistShift_equivariant_weightModule_typeA_one`: explicit construction of
     a nontrivial `twistShift`-equivariant `WeightGroupAlgebra`-module structure on type `A₁` via
     invertible operators `T₊, T₋`.
   - `exists_not_twistShift_equivariant`: explicit `LaurentPolynomial ℤ`-linear
     `WeightGroupAlgebra`-module failing `twistShift`-equivariance for every finite irreducible
     reduced crystallographic root system over an integral domain of characteristic zero.
   - `exists_trivial_module_satisfies_knos_typeE8`: on type `E₈`, the trivial augmentation
     module satisfies `IsScalarTower`, `twistShift`-equivariance, and (vacuously) the KNOS
     minuscule formula, showing `classifiedDynkinType b ≠ .E8` is sharp for KNOS-uniqueness.

## Main declarations

All declarations live in `namespace PaperLib.RootPairing.SemiInfiniteFlag`:

* `semiInfWeightModule`, `semiInfWeightModule_isScalarTower`, `semiInfWeightAction`,
  `semiInfWeightAction_twistShift`, `knos_inverseKChevalley_minuscule`,
  `semiInfWeightAction_ne_self_of_isSimplyLaced`, `kns_orr_knos_semiInfKGroup_weightModule`
* `exists_nontrivial_twistShift_equivariant_weightModule_typeA_one`
* `exists_not_twistShift_equivariant`
* `exists_trivial_module_satisfies_knos_typeE8`
-/

public section

open _root_.RootPairing.SemiInfiniteFlag

namespace PaperLib.RootPairing.SemiInfiniteFlag

/-! ### 1. Simply-laced equivariant $K$-theory weight module and KNOS formula -/

section WeightModule

variable {ι R M N : Type*} [Field R] [CharZero R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base) [Finite ι]
  [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

/-- The canonical `WeightGroupAlgebra P`-module structure on `SemiInfKGroup P` for any simply-laced
finite irreducible reduced crystallographic root system `(P, b)` (including `E₈`), constructed via
alcove-path walk sums and characteristic-zero rational-model transport. -/
@[instance_reducible]
noncomputable def semiInfWeightModule
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced) :
    Module (WeightGroupAlgebra P) (SemiInfKGroup P) :=
  simplyLacedWeightModule P b hsl

/-- `LaurentPolynomial ℤ`-scalar compatibility (`IsScalarTower`) of
`semiInfWeightModule P b hsl`. -/
theorem semiInfWeightModule_isScalarTower
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced) :
    let _ : Module (WeightGroupAlgebra P) (SemiInfKGroup P) := semiInfWeightModule P b hsl
    IsScalarTower (LaurentPolynomial ℤ) (WeightGroupAlgebra P) (SemiInfKGroup P) :=
  simplyLacedWeightModule_isScalarTower P b hsl

/-- Canonical action `e^λ • x` of a weight character `λ ∈ P` on `SemiInfKGroup P` in simply-laced
type. -/
noncomputable def semiInfWeightAction
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced)
    (lam : P.weightLattice) (x : SemiInfKGroup P) :
    SemiInfKGroup P :=
  @HSMul.hSMul _ _ _ (@instHSMul _ _ (semiInfWeightModule P b hsl).toSMul) (weightChar P lam) x

/-- Definitional unfolding of `semiInfWeightAction`. -/
lemma semiInfWeightAction_def
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced)
    (lam : P.weightLattice) (x : SemiInfKGroup P) :
    semiInfWeightAction P b hsl lam x =
      @HSMul.hSMul _ _ _ (@instHSMul _ _ (semiInfWeightModule P b hsl).toSMul)
        (weightChar P lam) x := (rfl)

theorem semiInfWeightAction_zero
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced)
    (x : SemiInfKGroup P) :
    semiInfWeightAction P b hsl 0 x = x := by
  let _ : Module (WeightGroupAlgebra P) (SemiInfKGroup P) := semiInfWeightModule P b hsl
  rw [semiInfWeightAction_def, weightChar_zero]
  exact one_smul _ _

theorem semiInfWeightAction_add
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced)
    (lam mu : P.weightLattice) (x : SemiInfKGroup P) :
    semiInfWeightAction P b hsl (lam + mu) x =
      semiInfWeightAction P b hsl lam (semiInfWeightAction P b hsl mu x) := by
  let _ : Module (WeightGroupAlgebra P) (SemiInfKGroup P) := semiInfWeightModule P b hsl
  rw [semiInfWeightAction_def, semiInfWeightAction_def, semiInfWeightAction_def,
    weightChar_add, mul_smul]

theorem semiInfWeightAction_smul
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced)
    (c : LaurentPolynomial ℤ) (lam : P.weightLattice) (x : SemiInfKGroup P) :
    semiInfWeightAction P b hsl lam (c • x) = c • semiInfWeightAction P b hsl lam x := by
  let _ : Module (WeightGroupAlgebra P) (SemiInfKGroup P) := semiInfWeightModule P b hsl
  have _ : IsScalarTower (LaurentPolynomial ℤ) (WeightGroupAlgebra P) (SemiInfKGroup P) :=
    semiInfWeightModule_isScalarTower P b hsl
  rw [semiInfWeightAction_def, semiInfWeightAction_def,
    ← algebraMap_smul (WeightGroupAlgebra P) c x, ← mul_smul, ← Algebra.commutes, mul_smul,
    algebraMap_smul]

theorem semiInfWeightAction_add_right
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced)
    (lam : P.weightLattice) (x y : SemiInfKGroup P) :
    semiInfWeightAction P b hsl lam (x + y) =
      semiInfWeightAction P b hsl lam x + semiInfWeightAction P b hsl lam y := by
  let _ : Module (WeightGroupAlgebra P) (SemiInfKGroup P) := semiInfWeightModule P b hsl
  exact smul_add (weightChar P lam) x y

theorem semiInfWeightAction_sum
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced)
    {α : Type*} (s : Finset α) (lam : P.weightLattice)
    (f : α → SemiInfKGroup P) :
    semiInfWeightAction P b hsl lam (∑ a ∈ s, f a) =
      ∑ a ∈ s, semiInfWeightAction P b hsl lam (f a) := by
  let _ : Module (WeightGroupAlgebra P) (SemiInfKGroup P) := semiInfWeightModule P b hsl
  exact Finset.smul_sum

/-- **Twist-shift equivariance** (Kato–Naito–Sagaki 2020, Sec. 6; Orr 2023, Thm. 5.1):
multiplication by `e^λ` commutes with every shift-and-twist operator `twistShift P b ξ ν`. -/
theorem semiInfWeightAction_twistShift
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced)
    (lam : P.weightLattice) (ξ : P.corootSpan ℤ)
    (ν : P.weightLattice) (x : SemiInfKGroup P) :
    semiInfWeightAction P b hsl lam (twistShift P b ξ ν x) =
      twistShift P b ξ ν (semiInfWeightAction P b hsl lam x) :=
  simplyLacedWeightModule_twistShift P b hsl lam ν ξ x

/-- Reduction of `semiInfWeightAction` on a twisted Schubert line bundle to the untwisted
Schubert class via `twistShift`. -/
theorem semiInfWeightAction_schubertLineBundle
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced)
    (lam : P.weightLattice) (w : P.weylGroup)
    (ξ : P.corootSpan ℤ) (ν : P.weightLattice) :
    semiInfWeightAction P b hsl lam (schubertLineBundle P w ξ ν) =
      twistShift P b ξ ν (semiInfWeightAction P b hsl lam (schubertClass P w)) := by
  rw [← twistShift_schubertClass P b ξ ν w, semiInfWeightAction_twistShift]

/-- **Kouno–Naito–Orr–Sagaki minuscule inverse $K$-Chevalley formula**
(Kouno–Naito–Orr–Sagaki 2021, Thm. 3.14): on any simply-laced irreducible root system `(P, b)`, for
every nonzero minuscule weight `λ = x • ϖ_k`, minimal left-coset representative `x`, complementary
element `y` (`y * x = b.intertwiningWeyl {i | i ≠ k}`), reduced expressions `ωx, ωy`, and `w ∈ W`,
`e^λ • [O_{Q_G(w)}] = knosWalkSum P b λ hλ ωx ωy w`. -/
theorem knos_inverseKChevalley_minuscule
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced)
    {lam : M} (hmin : P.IsMinusculeWeight lam) {k : b.support} {x y : P.weylGroup}
    (hx_smul : x • b.fundamentalWeightBasis k = lam)
    (hx_min : b.IsMinimalRightCosetRep {i : b.support | i ≠ k} x⁻¹)
    (hyx : y * x = b.intertwiningWeyl {i : b.support | i ≠ k})
    {ωx ωy : List b.support}
    (hωx_red : (TauCeti.weylCoxeterSystem P b).IsReduced ωx)
    (hωx_prod : (TauCeti.weylCoxeterSystem P b).wordProd ωx = x)
    (hωy_red : (TauCeti.weylCoxeterSystem P b).IsReduced ωy)
    (hωy_prod : (TauCeti.weylCoxeterSystem P b).wordProd ωy = y)
    (w : P.weylGroup) :
    semiInfWeightAction P b hsl ⟨lam, hmin.mem_weightLattice⟩ (schubertClass P w) =
      knosWalkSum P b lam hmin.mem_weightLattice ωx ωy w :=
  simplyLacedWeightModule_knos P b hsl hmin hx_smul hx_min hyx hωx_red hωx_prod
    hωy_red hωy_prod w

/-- **Non-triviality of `semiInfWeightAction` on every simply-laced type (including `E₈`)**:
every nonzero weight `lam ∈ P.weightLattice` acts nontrivially on `schubertClass P 1`. -/
theorem semiInfWeightAction_ne_self_of_isSimplyLaced
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced)
    (lam : P.weightLattice) (hlam : lam ≠ 0) :
    semiInfWeightAction P b hsl lam (schubertClass P 1) ≠ schubertClass P 1 :=
  simplyLacedWeightModule_nontrivial_of_ne_zero P b hsl lam hlam

/-- **Equivariant $K$-theory weight-module theorem for simply-laced semi-infinite flag manifolds**
(Kato–Naito–Sagaki, *Duke Math. J.* **169** (2020), no. 13, 2421–2500, Sec. 6 & Thm. 6.5; Orr,
*Selecta Math. (N.S.)* **29** (2023), no. 3, Paper No. 45, Thm. 5.1; Kouno–Naito–Orr–Sagaki,
*Forum Math. Sigma* **9** (2021), Paper No. e51, Thm. 3.14): for every simply-laced finite
nonempty irreducible reduced crystallographic root system `(P, b)` over a characteristic-zero
field `R`, the free `ℤ[q^{±1}]`-module `SemiInfKGroup P` representing
`\mathbf{K} ⊂ K_{H × ℂ^*}(Q_G^{rat})` carries a nontrivial `WeightGroupAlgebra P`-module
structure compatible with `LaurentPolynomial ℤ`-scalars (`IsScalarTower`), commuting with every
shift-and-twist operator `twistShift P b ξ ν`, satisfying the KNOS minuscule inverse
$K$-Chevalley formula for every nonzero minuscule weight `λ = x • ϖ_k`, and acting nontrivially
on `[O_{Q_G(1)}]` for every `λ ≠ 0`. -/
theorem kns_orr_knos_semiInfKGroup_weightModule
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced) :
    ∃ (m : Module (WeightGroupAlgebra P) (SemiInfKGroup P)),
      let _ : Module (WeightGroupAlgebra P) (SemiInfKGroup P) := m
      IsScalarTower (LaurentPolynomial ℤ) (WeightGroupAlgebra P) (SemiInfKGroup P) ∧
      (∀ (lam ν : P.weightLattice) (ξ : P.corootSpan ℤ) (x : SemiInfKGroup P),
        weightChar P lam • twistShift P b ξ ν x =
          twistShift P b ξ ν (weightChar P lam • x)) ∧
      (∀ {lam : M} (hmin : P.IsMinusculeWeight lam) {k : b.support} {x y : P.weylGroup},
        x • b.fundamentalWeightBasis k = lam →
        b.IsMinimalRightCosetRep {i : b.support | i ≠ k} x⁻¹ →
        y * x = b.intertwiningWeyl {i : b.support | i ≠ k} →
        ∀ {ωx ωy : List b.support},
          (TauCeti.weylCoxeterSystem P b).IsReduced ωx →
          (TauCeti.weylCoxeterSystem P b).wordProd ωx = x →
          (TauCeti.weylCoxeterSystem P b).IsReduced ωy →
          (TauCeti.weylCoxeterSystem P b).wordProd ωy = y →
          ∀ (w : P.weylGroup),
            weightChar P ⟨lam, hmin.mem_weightLattice⟩ • schubertClass P w =
              knosWalkSum P b lam hmin.mem_weightLattice ωx ωy w) ∧
      (∀ (lam : P.weightLattice), lam ≠ 0 →
        weightChar P lam • schubertClass P 1 ≠ schubertClass P 1) :=
  ⟨semiInfWeightModule P b hsl, semiInfWeightModule_isScalarTower P b hsl,
    fun lam ν ξ x ↦ semiInfWeightAction_twistShift P b hsl lam ξ ν x,
    fun {_} hmin {_ _ _} hx_smul hx_min hyx {_ _} hωx_red hωx_prod hωy_red hωy_prod w ↦
      knos_inverseKChevalley_minuscule P b hsl hmin hx_smul hx_min hyx hωx_red hωx_prod
        hωy_red hωy_prod w,
    fun lam hlam ↦ semiInfWeightAction_ne_self_of_isSimplyLaced P b hsl lam hlam⟩

end WeightModule

/-! ### 2. Rank-one model and hypothesis-sharpness counterexamples -/

section Witnesses

open scoped TauCeti.DynkinType

/-- **Rank-one base case (type `A₁`)**: on `(DynkinType.A 1).rationalRootSystem`, there exists an
explicit nontrivial `LaurentPolynomial ℤ`-linear `WeightGroupAlgebra`-module structure on
`SemiInfKGroup` commuting with every `twistShift` operator, given directly by the geometric inverse
$K$-Chevalley operator `T₊` (`[O(1)] ↦ [O(1,0,ϖ₁)] - [O(s₁,0,ϖ₁)]`,
`[O(s₁)] ↦ [O(s₁,0,-ϖ₁)] + q[O(1,α₁^∨,ϖ₁)] - q[O(s₁,α₁^∨,ϖ₁)]`) and its exact inverse `T₋`. -/
theorem exists_nontrivial_twistShift_equivariant_weightModule_typeA_one :
    let ht := TauCeti.DynkinType.valid_A.mpr (by decide : 1 ≤ 1)
    let P := (TauCeti.DynkinType.A 1).rationalRootSystem ht
    let b := (TauCeti.DynkinType.A 1).rationalBase ht
    let α₁ := (TauCeti.DynkinType.A 1).simpleIndex ht ⟨0, by decide⟩
    let hα₁ : α₁ ∈ b.support := (TauCeti.DynkinType.A 1).simpleIndex_mem_support ⟨0, by decide⟩
    let ϖ₁ : P.weightLattice :=
      ⟨b.fundamentalWeightBasis ⟨α₁, hα₁⟩, b.fundamentalWeightBasis_mem_weightLattice _⟩
    ∃ (m : Module (WeightGroupAlgebra P) (SemiInfKGroup P)),
      let _ : Module (WeightGroupAlgebra P) (SemiInfKGroup P) := m
      IsScalarTower (LaurentPolynomial ℤ) (WeightGroupAlgebra P) (SemiInfKGroup P) ∧
      (∀ (lam ν : P.weightLattice) (ξ : P.corootSpan ℤ) (x : SemiInfKGroup P),
        weightChar P lam • twistShift P b ξ ν x =
          twistShift P b ξ ν (weightChar P lam • x)) ∧
      weightChar P ϖ₁ • schubertClass P 1 ≠ schubertClass P 1 := by
  classical
  dsimp only
  have ht := TauCeti.DynkinType.valid_A.mpr (by decide : 1 ≤ 1)
  let P := (TauCeti.DynkinType.A 1).rationalRootSystem ht
  let b := (TauCeti.DynkinType.A 1).rationalBase ht
  let α₁ := (TauCeti.DynkinType.A 1).simpleIndex ht ⟨0, by decide⟩
  have hα₁ : α₁ ∈ b.support := (TauCeti.DynkinType.A 1).simpleIndex_mem_support ⟨0, by decide⟩
  let k₀ : b.support := ⟨α₁, hα₁⟩
  let ϖ₁ : P.weightLattice :=
    ⟨b.fundamentalWeightBasis k₀, b.fundamentalWeightBasis_mem_weightLattice k₀⟩
  let α₁Coroot : P.corootSpan ℤ := ⟨P.coroot α₁, Submodule.subset_span ⟨α₁, rfl⟩⟩
  let s₁ : P.weylGroup := _root_.RootPairing.weylGroup.ofIdx P α₁
  have hs₁_ne : s₁ ≠ 1 := _root_.RootPairing.weylGroup.ofIdx_ne_one P α₁
  have hsupp_eq : ∀ i : b.support, i = k₀ := fun ⟨i, hi⟩ ↦ by
    have hcard : Fintype.card b.support = 1 := by
      have he := (TauCeti.DynkinType.A 1).simpleSupportEquiv ht
      have h1 := (Fintype.card_congr he).symm
      rw [Fintype.card_fin] at h1
      exact h1
    have _ : Subsingleton b.support := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    exact Subsingleton.elim _ _
  have hw_dich : ∀ u : P.weylGroup, u = 1 ∨ u = s₁ := by
    intro u
    obtain ⟨ω, hω_red, hω_prod⟩ := (TauCeti.weylCoxeterSystem P b).exists_isReduced u
    match ω with
    | [] => left; rw [hω_prod, CoxeterSystem.wordProd_nil]
    | [i] =>
      right
      rw [hω_prod, hsupp_eq i, CoxeterSystem.wordProd_singleton, TauCeti.weylCoxeterSystem_simple]
    | i :: j :: rest =>
      exfalso
      have hij : i = j := (hsupp_eq i).trans (hsupp_eq j).symm
      subst hij
      have hprod : (TauCeti.weylCoxeterSystem P b).wordProd (i :: i :: rest) =
          (TauCeti.weylCoxeterSystem P b).wordProd rest := by
        rw [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons, ← mul_assoc,
          CoxeterSystem.simple_mul_simple_self, one_mul]
      have hle : (TauCeti.weylCoxeterSystem P b).length
          ((TauCeti.weylCoxeterSystem P b).wordProd rest) ≤ rest.length :=
        (TauCeti.weylCoxeterSystem P b).length_wordProd_le rest
      rw [← hprod, hω_red, List.length_cons, List.length_cons] at hle
      omega
  have hw₀ : TauCeti.longestElement P b = s₁ := by
    rcases hw_dich (TauCeti.longestElement P b) with h1 | hs
    · exfalso
      have hinv := TauCeti.inversions_longestElement P b
      rw [h1] at hinv
      have hpos : b.IsPos α₁ := b.isPos_of_mem_support hα₁
      have hmem : α₁ ∈ TauCeti.posRoots P b := (TauCeti.mem_posRoots P b α₁).mpr hpos
      rw [← hinv, TauCeti.inversions_one] at hmem
      exact Set.notMem_empty α₁ hmem
    · exact hs
  have hpair_ϖ₁ : intPairing P ϖ₁.1 α₁Coroot.1 = 1 := by
    apply intPairing_eq_of_eq
    change (1 : ℚ) = P.toLinearMap (b.fundamentalWeightBasis k₀) (P.coroot k₀)
    rw [b.toLinearMap_fundamentalWeightBasis_coroot, ite_eq_left rfl]
  have hs₁_ϖ₁ : s₁ • (ϖ₁ : Fin (TauCeti.DynkinType.A 1).rank → ℚ) = -ϖ₁.1 := by
    have hsm : s₁ • (ϖ₁ : Fin (TauCeti.DynkinType.A 1).rank → ℚ) =
        P.reflection α₁ (b.fundamentalWeightBasis k₀) := rfl
    rw [hsm, _root_.RootPairing.reflection_apply]
    have hc : P.coroot' α₁ (b.fundamentalWeightBasis k₀) = 1 := by
      change P.toLinearMap (b.fundamentalWeightBasis k₀) (P.coroot k₀) = 1
      rw [b.toLinearMap_fundamentalWeightBasis_coroot, ite_eq_left rfl]
    have hroot : P.root α₁ = (2 : ℚ) • b.fundamentalWeightBasis k₀ := by
      have hrepr := (b.fundamentalWeightBasis).sum_repr (P.root α₁)
      have huniv : (Finset.univ : Finset b.support) = {k₀} := by
        ext i; rw [hsupp_eq i, Finset.mem_singleton]
        exact iff_of_true (Finset.mem_univ k₀) rfl
      rw [huniv, Finset.sum_singleton] at hrepr
      have hcoeff : b.fundamentalWeightBasis.repr (P.root α₁) k₀ = 2 := by
        have h := congrArg (P.coroot' α₁) hrepr
        rw [map_smul, hc, smul_eq_mul, mul_one, P.root_coroot'_eq_pairing, P.pairing_same] at h
        exact h
      rw [hcoeff] at hrepr
      exact hrepr.symm
    rw [hc, one_smul, hroot]
    ext j
    simp only [ϖ₁, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have hnegw₀_ϖ₁ : -(TauCeti.longestElement P b • (ϖ₁ : Fin _ → ℚ)) = ϖ₁.1 := by
    rw [hw₀, hs₁_ϖ₁, neg_neg]
  have hnegw₀_negϖ₁ : -(TauCeti.longestElement P b • ((-ϖ₁ : P.weightLattice) : Fin _ → ℚ)) =
      -ϖ₁.1 := by
    rw [Submodule.coe_neg, smul_neg, neg_neg, hw₀, hs₁_ϖ₁]
  -- Define explicit twist-shift-equivariant operators `T₊` and `T₋` on `SemiInfKGroup P`
  let basePlus (u : P.weylGroup) : SemiInfKGroup P :=
    if u = 1 then schubertLineBundle P 1 0 ϖ₁ - schubertLineBundle P s₁ 0 ϖ₁
    else schubertLineBundle P s₁ 0 (-ϖ₁) +
      (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • schubertLineBundle P 1 α₁Coroot ϖ₁ -
      (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • schubertLineBundle P s₁ α₁Coroot ϖ₁
  let baseMinus (u : P.weylGroup) : SemiInfKGroup P :=
    if u = 1 then schubertLineBundle P 1 0 (-ϖ₁) + schubertLineBundle P s₁ 0 ϖ₁ -
      schubertLineBundle P 1 α₁Coroot ϖ₁
    else schubertLineBundle P s₁ 0 ϖ₁ - schubertLineBundle P 1 α₁Coroot ϖ₁
  let mkOp (g : P.weylGroup → SemiInfKGroup P) :
      SemiInfKGroup P →ₗ[LaurentPolynomial ℤ] SemiInfKGroup P :=
    Finsupp.lsum (LaurentPolynomial ℤ)
      fun p : P.weylGroup × P.corootSpan ℤ × P.weightLattice ↦
        LinearMap.toSpanSingleton (LaurentPolynomial ℤ) (SemiInfKGroup P)
          (twistShift P b p.2.1 p.2.2 (g p.1))
  have hmkOp_sb : ∀ g u ξ ν, mkOp g (schubertLineBundle P u ξ ν) = twistShift P b ξ ν (g u) := by
    intro g u ξ ν
    rw [schubertLineBundle_def, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]
  have hmkOp_comm : ∀ g ξ ν, (mkOp g).comp (twistShift P b ξ ν) =
      (twistShift P b ξ ν).comp (mkOp g) := by
    intro g ξ ν
    refine Finsupp.lhom_ext fun p c ↦ ?_
    have hs : Finsupp.single p c = c • schubertLineBundle P p.1 p.2.1 p.2.2 := by
      rw [schubertLineBundle_def, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs, LinearMap.comp_apply, LinearMap.comp_apply, map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [twistShift_schubertLineBundle, map_smul, hmkOp_sb, hmkOp_sb,
      ← LinearMap.comp_apply, twistShift_comp, LinearMap.smul_apply]
  let Tplus := mkOp basePlus
  let Tminus := mkOp baseMinus
  have hTplus_comm : ∀ ξ ν x, Tplus (twistShift P b ξ ν x) = twistShift P b ξ ν (Tplus x) :=
    fun ξ ν x ↦ LinearMap.congr_fun (hmkOp_comm basePlus ξ ν) x
  have hTminus_comm : ∀ ξ ν x, Tminus (twistShift P b ξ ν x) = twistShift P b ξ ν (Tminus x) :=
    fun ξ ν x ↦ LinearMap.congr_fun (hmkOp_comm baseMinus ξ ν) x
  have hTP_1 : Tplus (schubertClass P 1) =
      schubertLineBundle P 1 0 ϖ₁ - schubertLineBundle P s₁ 0 ϖ₁ := by
    rw [schubertClass_def, hmkOp_sb, twistShift_zero, LinearMap.id_apply]
    dsimp only [basePlus]; rw [ite_eq_left rfl]
  have hTP_s : Tplus (schubertClass P s₁) =
      schubertLineBundle P s₁ 0 (-ϖ₁) +
      (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • schubertLineBundle P 1 α₁Coroot ϖ₁ -
      (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • schubertLineBundle P s₁ α₁Coroot ϖ₁ := by
    rw [schubertClass_def, hmkOp_sb, twistShift_zero, LinearMap.id_apply]
    dsimp only [basePlus]; rw [ite_eq_right hs₁_ne]
  have hTM_1 : Tminus (schubertClass P 1) =
      schubertLineBundle P 1 0 (-ϖ₁) + schubertLineBundle P s₁ 0 ϖ₁ -
      schubertLineBundle P 1 α₁Coroot ϖ₁ := by
    rw [schubertClass_def, hmkOp_sb, twistShift_zero, LinearMap.id_apply]
    dsimp only [baseMinus]; rw [ite_eq_left rfl]
  have hTM_s : Tminus (schubertClass P s₁) =
      schubertLineBundle P s₁ 0 ϖ₁ - schubertLineBundle P 1 α₁Coroot ϖ₁ := by
    rw [schubertClass_def, hmkOp_sb, twistShift_zero, LinearMap.id_apply]
    dsimp only [baseMinus]; rw [ite_eq_right hs₁_ne]
  have hPM : Tplus.comp Tminus = LinearMap.id := by
    refine Finsupp.lhom_ext fun p c ↦ ?_
    have hs : Finsupp.single p c = c • schubertLineBundle P p.1 p.2.1 p.2.2 := by
      rw [schubertLineBundle_def, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs, LinearMap.comp_apply, map_smul, map_smul, LinearMap.id_apply]
    congr 1
    rw [← twistShift_schubertClass P b p.2.1 p.2.2 p.1, hTminus_comm, hTplus_comm]
    congr 1
    rcases hw_dich p.1 with hp1 | hps
    · rw [hp1, hTM_1, map_sub, map_add, hmkOp_sb, hmkOp_sb, hmkOp_sb]
      simp only [basePlus, ↓reduceIte, hs₁_ne, map_sub, map_add, map_smul,
        twistShift_schubertLineBundle, hnegw₀_ϖ₁, hnegw₀_negϖ₁, ZeroMemClass.coe_zero,
        intPairing_zero_right, hpair_ϖ₁, LaurentPolynomial.T_zero, one_smul, zero_add, add_zero,
        neg_add_cancel, add_neg_cancel]
      rw [schubertClass_def]; abel
    · rw [hps, hTM_s, map_sub, hmkOp_sb, hmkOp_sb]
      simp only [basePlus, ↓reduceIte, hs₁_ne, map_sub, map_add, map_smul,
        twistShift_schubertLineBundle, hnegw₀_ϖ₁, hnegw₀_negϖ₁, ZeroMemClass.coe_zero,
        intPairing_zero_right, hpair_ϖ₁, LaurentPolynomial.T_zero, one_smul, zero_add, add_zero,
        add_neg_cancel]
      rw [schubertClass_def]; abel
  have hMP : Tminus.comp Tplus = LinearMap.id := by
    refine Finsupp.lhom_ext fun p c ↦ ?_
    have hs : Finsupp.single p c = c • schubertLineBundle P p.1 p.2.1 p.2.2 := by
      rw [schubertLineBundle_def, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs, LinearMap.comp_apply, map_smul, map_smul, LinearMap.id_apply]
    congr 1
    rw [← twistShift_schubertClass P b p.2.1 p.2.2 p.1, hTplus_comm, hTminus_comm]
    congr 1
    rcases hw_dich p.1 with hp1 | hps
    · rw [hp1, hTP_1, map_sub, hmkOp_sb, hmkOp_sb]
      simp only [baseMinus, ↓reduceIte, hs₁_ne, map_sub, map_add,
        twistShift_schubertLineBundle, ZeroMemClass.coe_zero, intPairing_zero_right,
        LaurentPolynomial.T_zero, one_smul, zero_add, add_zero, add_neg_cancel]
      rw [schubertClass_def]; abel
    · rw [hps, hTP_s, map_sub, map_add, map_smul, map_smul, hmkOp_sb, hmkOp_sb, hmkOp_sb]
      simp only [baseMinus, ↓reduceIte, hs₁_ne, map_sub, map_add,
        twistShift_schubertLineBundle, hnegw₀_ϖ₁, hnegw₀_negϖ₁, ZeroMemClass.coe_zero,
        intPairing_zero_right, intPairing_neg_left P ϖ₁.2 α₁Coroot.2, hpair_ϖ₁,
        LaurentPolynomial.T_zero, one_smul, zero_add, add_zero, neg_add_cancel, add_neg_cancel,
        smul_add, smul_sub, smul_smul, ← LaurentPolynomial.T_add]
      rw [schubertClass_def]; abel
  let Tunit : (Module.End (LaurentPolynomial ℤ) (SemiInfKGroup P))ˣ :=
    ⟨Tplus, Tminus, hPM, hMP⟩
  let f : Multiplicative P.weightLattice →* Module.End (LaurentPolynomial ℤ) (SemiInfKGroup P) :=
    { toFun := fun g ↦ (Tunit ^ (intPairing P (Multiplicative.toAdd g).1 α₁Coroot.1) :
        (Module.End (LaurentPolynomial ℤ) (SemiInfKGroup P))ˣ).val
      map_one' := by
        rw [toAdd_one, ZeroMemClass.coe_zero, intPairing_zero_left, zpow_zero, Units.val_one]
      map_mul' := fun g₁ g₂ ↦ by
        simp only [toAdd_mul, Submodule.coe_add,
          intPairing_add_left P (Multiplicative.toAdd g₁).2 (Multiplicative.toAdd g₂).2 α₁Coroot.2,
          zpow_add, Units.val_mul] }
  let alg : WeightGroupAlgebra P →ₐ[LaurentPolynomial ℤ]
      Module.End (LaurentPolynomial ℤ) (SemiInfKGroup P) :=
    AddMonoidAlgebra.lift (LaurentPolynomial ℤ)
      (Module.End (LaurentPolynomial ℤ) (SemiInfKGroup P)) P.weightLattice f
  let m : Module (WeightGroupAlgebra P) (SemiInfKGroup P) :=
    Module.compHom (SemiInfKGroup P) alg.toRingHom
  let _ : Module (WeightGroupAlgebra P) (SemiInfKGroup P) := m
  have hst : IsScalarTower (LaurentPolynomial ℤ) (WeightGroupAlgebra P) (SemiInfKGroup P) :=
    ⟨fun c r x ↦ by
      change (alg (c • r)) x = c • (alg r) x
      rw [map_smul, LinearMap.smul_apply]⟩
  have hTunit_zpow_comm : ∀ (n : ℤ) (ξ : P.corootSpan ℤ) (ν : P.weightLattice)
      (x : SemiInfKGroup P),
      ((Tunit ^ n : (Module.End (LaurentPolynomial ℤ) (SemiInfKGroup P))ˣ).val)
        (twistShift P b ξ ν x) =
      twistShift P b ξ ν
        (((Tunit ^ n : (Module.End (LaurentPolynomial ℤ) (SemiInfKGroup P))ˣ).val) x) := by
    intro n ξ ν
    induction n using Int.induction_on with
    | zero => intro x; simp only [zpow_zero, Units.val_one]; rfl
    | succ k ih =>
      intro x
      rw [zpow_add, zpow_one, Units.val_mul, mul_apply_eq_comp, mul_apply_eq_comp,
        hTplus_comm, ih]
    | pred k ih =>
      intro x
      rw [zpow_sub, zpow_one, Units.val_mul, mul_apply_eq_comp, mul_apply_eq_comp]
      change (((Tunit ^ (-(k : ℤ))).val) (Tminus (twistShift P b ξ ν x))) =
        twistShift P b ξ ν (((Tunit ^ (-(k : ℤ))).val) (Tminus x))
      rw [hTminus_comm, ih]
  refine ⟨m, hst, fun lam ν ξ x ↦ ?_, ?_⟩
  · have hact : weightChar P lam • x = (f (Multiplicative.ofAdd lam)) x := by
      rw [weightChar_def]
      change (alg (AddMonoidAlgebra.single lam 1)) x = _
      rw [AddMonoidAlgebra.lift_single, one_smul]
    have hact' : weightChar P lam • twistShift P b ξ ν x =
        (f (Multiplicative.ofAdd lam)) (twistShift P b ξ ν x) := by
      rw [weightChar_def]
      change (alg (AddMonoidAlgebra.single lam 1)) (twistShift P b ξ ν x) = _
      rw [AddMonoidAlgebra.lift_single, one_smul]
    rw [hact, hact']
    exact hTunit_zpow_comm _ ξ ν x
  · intro heq
    have hact : weightChar P ϖ₁ • schubertClass P 1 = Tplus (schubertClass P 1) := by
      rw [weightChar_def]
      change (alg (AddMonoidAlgebra.single ϖ₁ 1)) (schubertClass P 1) = _
      rw [AddMonoidAlgebra.lift_single, one_smul]
      change ((Tunit ^ (intPairing P ϖ₁.1 α₁Coroot.1)).val) (schubertClass P 1) = _
      rw [hpair_ϖ₁, zpow_one]
    rw [hact, hTP_1] at heq
    have hne0 : ϖ₁ ≠ 0 := fun h0 ↦ by
      have := congrArg (fun v : P.weightLattice ↦ intPairing P v.1 α₁Coroot.1) h0
      rw [hpair_ϖ₁, ZeroMemClass.coe_zero, intPairing_zero_left] at this
      omega
    have h1 := congrArg (fun g : SemiInfKGroup P ↦ g (1, 0, 0)) heq
    rw [Finsupp.sub_apply, schubertLineBundle_def, schubertLineBundle_def, schubertClass_def,
      schubertLineBundle_def, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (fun h ↦ hne0 (congrArg (fun t : _ × _ × _ ↦ t.2.2) h).symm),
      Finsupp.single_eq_of_ne (fun h ↦ hs₁_ne (congrArg Prod.fst h).symm), sub_zero] at h1
    exact zero_ne_one h1

private lemma nonempty_index_of_isIrreducible {ι R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsRootSystem] [P.IsIrreducible] : Nonempty ι := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have htop : (⊤ : Submodule R M) = ⊥ := by
    rw [← _root_.RootPairing.IsRootSystem.span_root_eq_top (P := P), Set.range_eq_empty,
      Submodule.span_empty]
  have _ : Nontrivial M := _root_.RootPairing.IsIrreducible.nontrivial P
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  have hmem : x ∈ (⊥ : Submodule R M) := htop ▸ Submodule.mem_top
  exact hx (by simpa using hmem)

/-- **Sharpness counterexample (twist-shift equivariance)**: for every finite irreducible reduced
crystallographic root system `(P, b)` over an integral domain of characteristic zero, there exists a
`LaurentPolynomial ℤ`-linear `WeightGroupAlgebra`-module structure on `SemiInfKGroup P` (namely the
diagonal action `e^λ • [O(u t_η)(ζ)] = q^{⟨λ, η⟩} [O(u t_η)(ζ)]`) that fails to commute with
`twistShift`. -/
theorem exists_not_twistShift_equivariant
    {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) [Finite ι]
    [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] :
    ∃ (m : Module (WeightGroupAlgebra P) (SemiInfKGroup P)),
      let _ : Module (WeightGroupAlgebra P) (SemiInfKGroup P) := m
      IsScalarTower (LaurentPolynomial ℤ) (WeightGroupAlgebra P) (SemiInfKGroup P) ∧
      ¬ (∀ (lam ν : P.weightLattice) (ξ : P.corootSpan ℤ) (x : SemiInfKGroup P),
        weightChar P lam • twistShift P b ξ ν x =
          twistShift P b ξ ν (weightChar P lam • x)) := by
  let charHom (η : P.corootSpan ℤ) : WeightGroupAlgebra P →ₐ[LaurentPolynomial ℤ]
      LaurentPolynomial ℤ :=
    AddMonoidAlgebra.lift (LaurentPolynomial ℤ) (LaurentPolynomial ℤ) P.weightLattice
      { toFun := fun a ↦
          (LaurentPolynomial.T (intPairing P (Multiplicative.toAdd a).1 η.1) : LaurentPolynomial ℤ)
        map_one' := by
          rw [toAdd_one, ZeroMemClass.coe_zero, intPairing_zero_left, LaurentPolynomial.T_zero]
        map_mul' := fun a₁ a₂ ↦ by
          simp only [toAdd_mul, Submodule.coe_add,
            intPairing_add_left P (Multiplicative.toAdd a₁).2 (Multiplicative.toAdd a₂).2 η.2,
            LaurentPolynomial.T_add] }
  let diag (r : WeightGroupAlgebra P) : SemiInfKGroup P →ₗ[LaurentPolynomial ℤ] SemiInfKGroup P :=
    Finsupp.lsum (LaurentPolynomial ℤ)
      fun p : P.weylGroup × P.corootSpan ℤ × P.weightLattice ↦
        LinearMap.toSpanSingleton (LaurentPolynomial ℤ) (SemiInfKGroup P)
          (Finsupp.single p (charHom p.2.1 r))
  have hdiag_single : ∀ r p c,
      diag r (Finsupp.single p c) = Finsupp.single p (c * charHom p.2.1 r) := fun r p c ↦ by
    dsimp only [diag]
    rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, Finsupp.smul_single, smul_eq_mul]
  let alg : WeightGroupAlgebra P →ₐ[LaurentPolynomial ℤ]
      Module.End (LaurentPolynomial ℤ) (SemiInfKGroup P) :=
    { toFun := diag
      map_one' := Finsupp.lhom_ext fun p c ↦ by rw [hdiag_single, map_one, mul_one]; rfl
      map_mul' := fun r₁ r₂ ↦ Finsupp.lhom_ext fun p c ↦ by
        rw [mul_apply_eq_comp, hdiag_single, hdiag_single, hdiag_single, map_mul, mul_assoc,
          mul_comm (charHom p.2.1 r₂)]
      map_zero' := Finsupp.lhom_ext fun p c ↦ by
        rw [hdiag_single, map_zero, mul_zero, Finsupp.single_zero]; rfl
      map_add' := fun r₁ r₂ ↦ Finsupp.lhom_ext fun p c ↦ by
        rw [LinearMap.add_apply, hdiag_single, hdiag_single, hdiag_single, map_add, mul_add,
          Finsupp.single_add]
      commutes' := fun c ↦ Finsupp.lhom_ext fun p a ↦ by
        change diag (algebraMap (LaurentPolynomial ℤ) (WeightGroupAlgebra P) c)
            (Finsupp.single p a) =
          c • Finsupp.single p a
        rw [hdiag_single, AlgHom.commutes, Finsupp.smul_single, smul_eq_mul, mul_comm]
        rfl }
  let m : Module (WeightGroupAlgebra P) (SemiInfKGroup P) :=
    Module.compHom (SemiInfKGroup P) alg.toRingHom
  let _ : Module (WeightGroupAlgebra P) (SemiInfKGroup P) := m
  have hst : IsScalarTower (LaurentPolynomial ℤ) (WeightGroupAlgebra P) (SemiInfKGroup P) :=
    ⟨fun c r x ↦ by
      change (alg (c • r)) x = c • (alg r) x
      rw [map_smul, LinearMap.smul_apply]⟩
  refine ⟨m, hst, fun hEq ↦ ?_⟩
  obtain ⟨α₀⟩ := nonempty_index_of_isIrreducible P
  let lam : P.weightLattice := ⟨P.root α₀, P.root_mem_weightLattice α₀⟩
  let ξ : P.corootSpan ℤ := ⟨P.coroot α₀, Submodule.subset_span ⟨α₀, rfl⟩⟩
  have hcomm := hEq lam 0 ξ (schubertClass P 1)
  rw [twistShift_schubertClass] at hcomm
  have hchar : ∀ η, charHom η (weightChar P lam) =
      LaurentPolynomial.T (intPairing P lam.1 η.1) := fun η ↦ by
    rw [weightChar_def]
    change AddMonoidAlgebra.lift (LaurentPolynomial ℤ) (LaurentPolynomial ℤ) P.weightLattice _
      (AddMonoidAlgebra.single lam 1) = _
    rw [AddMonoidAlgebra.lift_single, one_smul]; rfl
  have hL : weightChar P lam • schubertLineBundle P 1 ξ 0 =
      Finsupp.single (1, ξ, 0) (LaurentPolynomial.T 2) := by
    rw [schubertLineBundle_def]
    change diag (weightChar P lam) (Finsupp.single (1, ξ, 0) 1) = _
    rw [hdiag_single, one_mul, hchar]
    dsimp only [lam, ξ]; rw [intPairing_root_coroot, P.pairingIn_same]
  have hR : twistShift P b ξ 0 (weightChar P lam • schubertClass P 1) =
      Finsupp.single (1, ξ, 0) 1 := by
    have hact0 : weightChar P lam • schubertClass P 1 = schubertClass P 1 := by
      rw [schubertClass_def, schubertLineBundle_def]
      change diag (weightChar P lam) (Finsupp.single (1, 0, 0) 1) = Finsupp.single (1, 0, 0) 1
      rw [hdiag_single, one_mul, hchar, ZeroMemClass.coe_zero, intPairing_zero_right,
        LaurentPolynomial.T_zero]
    rw [hact0, twistShift_schubertClass, schubertLineBundle_def]
  rw [hL, hR] at hcomm
  have hcoeff := congrArg (fun f : SemiInfKGroup P ↦ (f (1, ξ, 0)).coeff 2) hcomm
  rw [Finsupp.single_eq_same, Finsupp.single_eq_same, LaurentPolynomial.T_apply,
    ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply] at hcoeff
  norm_num at hcoeff

/-- **Sharpness counterexample (type `E₈`)**: on `(DynkinType.E8).rationalRootSystem`, the
trivial augmentation module `e^λ • x = x` satisfies `IsScalarTower`, `twistShift`-equivariance,
and (vacuously, since `E₈` has no nonzero minuscule weights) the KNOS minuscule inverse
$K$-Chevalley formula—demonstrating that excluding `E₈` is sharp for KNOS-determined uniqueness and
that nontriviality is essential in `kns_orr_knos_semiInfKGroup_weightModule`. -/
theorem exists_trivial_module_satisfies_knos_typeE8 :
    let P := TauCeti.DynkinType.E8.rationalRootSystem TauCeti.DynkinType.valid_E8
    let b := TauCeti.DynkinType.E8.rationalBase TauCeti.DynkinType.valid_E8
    ∃ (m : Module (WeightGroupAlgebra P) (SemiInfKGroup P)),
      let _ : Module (WeightGroupAlgebra P) (SemiInfKGroup P) := m
      IsScalarTower (LaurentPolynomial ℤ) (WeightGroupAlgebra P) (SemiInfKGroup P) ∧
      (∀ (lam ν : P.weightLattice) (ξ : P.corootSpan ℤ) (x : SemiInfKGroup P),
        weightChar P lam • twistShift P b ξ ν x =
          twistShift P b ξ ν (weightChar P lam • x)) ∧
      (∀ {lam : Fin TauCeti.DynkinType.E8.rank → ℚ} (hmin : P.IsMinusculeWeight lam)
        {k : b.support} {x y : P.weylGroup},
        x • b.fundamentalWeightBasis k = lam →
        b.IsMinimalRightCosetRep {i : b.support | i ≠ k} x⁻¹ →
        y * x = b.intertwiningWeyl {i : b.support | i ≠ k} →
        ∀ {ωx ωy : List b.support},
          (TauCeti.weylCoxeterSystem P b).IsReduced ωx →
          (TauCeti.weylCoxeterSystem P b).wordProd ωx = x →
          (TauCeti.weylCoxeterSystem P b).IsReduced ωy →
          (TauCeti.weylCoxeterSystem P b).wordProd ωy = y →
          ∀ w : P.weylGroup,
            weightChar P ⟨lam, hmin.mem_weightLattice⟩ • schubertClass P w =
              knosWalkSum P b lam hmin.mem_weightLattice ωx ωy w) ∧
      (∀ (lam : P.weightLattice) (x : SemiInfKGroup P), weightChar P lam • x = x) := by
  dsimp only
  let P := TauCeti.DynkinType.E8.rationalRootSystem TauCeti.DynkinType.valid_E8
  let b := TauCeti.DynkinType.E8.rationalBase TauCeti.DynkinType.valid_E8
  let aug : WeightGroupAlgebra P →ₐ[LaurentPolynomial ℤ] LaurentPolynomial ℤ :=
    AddMonoidAlgebra.lift (LaurentPolynomial ℤ) (LaurentPolynomial ℤ) P.weightLattice 1
  let m : Module (WeightGroupAlgebra P) (SemiInfKGroup P) :=
    Module.compHom (SemiInfKGroup P) aug.toRingHom
  let _ : Module (WeightGroupAlgebra P) (SemiInfKGroup P) := m
  have htriv : ∀ (lam : P.weightLattice) (x : SemiInfKGroup P), weightChar P lam • x = x := by
    intro lam x
    have haug : aug (weightChar P lam) = 1 := by
      rw [weightChar_def]
      change AddMonoidAlgebra.lift (LaurentPolynomial ℤ) (LaurentPolynomial ℤ) P.weightLattice 1
        (AddMonoidAlgebra.single lam 1) = 1
      rw [AddMonoidAlgebra.lift_single, one_smul, MonoidHom.one_apply]
    change aug (weightChar P lam) • x = x
    rw [haug, one_smul]
  have hst : IsScalarTower (LaurentPolynomial ℤ) (WeightGroupAlgebra P) (SemiInfKGroup P) :=
    ⟨fun c r x ↦ by
      change aug (c • r) • x = c • (aug r • x)
      rw [map_smul, smul_assoc]⟩
  refine ⟨m, hst, fun lam ν ξ x ↦ by rw [htriv, htriv],
    fun {lam} hmin {k} {x y} hx_smul _ _ _ _ _ _ _ ↦ ?_, htriv⟩
  exfalso
  have h0 : lam = 0 :=
    TauCeti.DynkinType.eq_zero_of_isMinusculeWeight_rationalRootSystem_E8 hmin
  rw [← hx_smul] at h0
  have hbk0 : b.fundamentalWeightBasis k = 0 := by
    have h := congrArg (fun v ↦ x⁻¹ • v) h0
    rw [inv_smul_smul, smul_zero] at h
    exact h
  have h1 := congrArg (fun v ↦ P.toLinearMap v (P.coroot k)) hbk0
  rw [map_zero, LinearMap.zero_apply] at h1
  have h2 := b.toLinearMap_fundamentalWeightBasis_coroot k k
  simp only [↓reduceIte] at h2
  exact one_ne_zero (h2.symm.trans h1)

end Witnesses

end PaperLib.RootPairing.SemiInfiniteFlag
