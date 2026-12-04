module

public import PaperLib.AlgebraicGeometry.AbelianVariety.RationalPoints
public import PaperLib.NumberTheory.DiophantineApproximation.KamiennyMerelTorsion
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero

/-!
# The Arithmetic Torsion Conjecture for Abelian Varieties and Ideal-Annihilator Torsion Bounds

This module formalizes the **Arithmetic Torsion Conjecture** for abelian varieties of fixed
dimension `n` over number fields of bounded degree `[K : ℚ] ≤ d` as a canonical (Lean with standard
axioms) `Prop`
(following the `Mathlib` `RiemannHypothesis` pattern in `PaperLib/CONJECTURES.md`), proves
(under standard Lean axioms) structural equivalences, unconditional zero-dimension and zero-degree
base cases,
(under standard Lean axioms) elliptic-curve bridges to
`PaperLib.WeierstrassCurve.IsUniformEllipticTorsionExp`, concrete
divisibility obstructions (`10 ∣ N` for all `n, d ≥ 1`), and the Dedekind-domain ideal-annihilator
torsion bound `Ideal.absNorm η • P = 0` used for abelian varieties with real multiplication by
`𝓞 F`.

## Main declarations

* `Ideal.absNorm_nsmul_eq_zero_of_smul_eq_zero`,
  `Ideal.isOfFinAddOrder_of_smul_eq_zero`,
  `Ideal.addOrderOf_dvd_absNorm_of_smul_eq_zero`,
  `Ideal.addOrderOf_le_absNorm_of_smul_eq_zero`,
  `Ideal.absNorm_nsmul_eq_zero_of_le_annihilator`,
  `Ideal.addOrderOf_le_absNorm_of_le_annihilator`: proved under standard Lean axioms, ideal-norm
  torsion bounds for elements annihilated by a nonzero ideal of a Dedekind
  domain (in particular `𝓞 F` for a number field `F`).
* `TauCeti.AlgebraicGeometry.AbelianVariety.IsUniformAbelianTorsionExp`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.isUniformAbelianTorsionExp_def`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.isUniformAbelianTorsionExp_iff`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.ArithmeticTorsionConjectureAt`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.arithmeticTorsionConjectureAt_def`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.arithmeticTorsionConjectureAt_iff`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.ArithmeticTorsionConjecture`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.arithmeticTorsionConjecture_def`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.arithmeticTorsionConjecture_iff`:
  canonical (under standard Lean axioms) open-conjecture predicates for uniform torsion exponents on
  `n`-dimensional
  abelian varieties over number fields of degree at most `d`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.IsUniformAbelianTorsionExp.mono`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.IsUniformAbelianTorsionExp.addOrderOf_dvd`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.IsUniformAbelianTorsionExp.addOrderOf_le`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.ArithmeticTorsionConjectureAt.mono`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.arithmeticTorsionConjectureAt_iff_exists_addOrderOf_lt`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.arithmeticTorsionConjectureAt_iff_forall_exact_degree`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.arithmeticTorsionConjecture_iff_exact_degree`: proved in
  standard Lean axioms, monotonicity, strict-order-bound equivalence, and exact-degree
  equivalence.
* `TauCeti.AlgebraicGeometry.AbelianVariety.isUniformAbelianTorsionExp_zero_dim`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.arithmeticTorsionConjectureAt_zero_dim`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.isUniformAbelianTorsionExp_zero_deg`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.arithmeticTorsionConjectureAt_zero_deg`:
  unconditional base cases under standard Lean axioms in dimension `0` and degree bound `0`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.IsUniformAbelianTorsionExp.toElliptic`,
  `ArithmeticTorsionConjectureAt.exists_isUniformEllipticTorsionExp`,
  `ArithmeticTorsionConjecture.exists_isUniformEllipticTorsionExp`,
  `nsmul_eq_zero_toAbelianVariety_of_isUniformEllipticTorsionExp`: proved in Lean with standard
  axioms, bridges between abelian uniform torsion and
  `PaperLib.WeierstrassCurve.IsUniformEllipticTorsionExp`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.not_isUniformAbelianTorsionExp_zero`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.two_dvd_of_isUniformAbelianTorsionExp`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.not_isUniformAbelianTorsionExp_of_odd`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.five_dvd_of_isUniformAbelianTorsionExp`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.ten_dvd_of_isUniformAbelianTorsionExp`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.not_isUniformAbelianTorsionExp_one_of_pos_dim`: proved
  under standard Lean axioms, divisibility obstructions and sharpness witnesses in every positive
  dimension `n ≥ 1`.
-/

public section

/-! ### standard Lean axioms Ideal-Annihilator Torsion Bounds over Dedekind Domains -/

namespace Ideal

section AnnihilatorTorsion

variable {S M : Type*} [CommRing S] [IsDedekindDomain S] [AddCommGroup M] [Module S M]

/-- If every element of an ideal `η` of a Dedekind domain `S` annihilates `P : M`, then the
natural-number scalar `Ideal.absNorm η` annihilates `P`. -/
theorem absNorm_nsmul_eq_zero_of_smul_eq_zero {η : Ideal S} {P : M}
    (hP : ∀ a ∈ η, a • P = 0) :
    Ideal.absNorm η • P = 0 := by
  have hmem : ((Ideal.absNorm η : ℕ) : S) ∈ η := Ideal.absNorm_mem η
  simpa only [Nat.cast_smul_eq_nsmul] using hP _ hmem

/-- If every element of an ideal `η` of a Dedekind domain `S` annihilates `P : M`, then
`addOrderOf P` divides `Ideal.absNorm η`. -/
theorem addOrderOf_dvd_absNorm_of_smul_eq_zero {η : Ideal S} {P : M}
    (hP : ∀ a ∈ η, a • P = 0) :
    addOrderOf P ∣ Ideal.absNorm η :=
  addOrderOf_dvd_of_nsmul_eq_zero (absNorm_nsmul_eq_zero_of_smul_eq_zero hP)

/-- If every element of a nonzero ideal `η` of a Dedekind domain `S` with finite quotients (such as
the ring of integers `𝓞 F` of a number field `F`) annihilates `P : M`, then `P` has finite
additive order. -/
theorem isOfFinAddOrder_of_smul_eq_zero [Ring.HasFiniteQuotients S] {η : Ideal S} (hη : η ≠ ⊥)
    {P : M} (hP : ∀ a ∈ η, a • P = 0) :
    IsOfFinAddOrder P := by
  have hpos : 0 < Ideal.absNorm η :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hη)
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨Ideal.absNorm η, hpos, absNorm_nsmul_eq_zero_of_smul_eq_zero hP⟩

/-- If every element of a nonzero ideal `η` of a Dedekind domain `S` with finite quotients
annihilates `P : M`, then `addOrderOf P ≤ Ideal.absNorm η`. -/
theorem addOrderOf_le_absNorm_of_smul_eq_zero [Ring.HasFiniteQuotients S] {η : Ideal S}
    (hη : η ≠ ⊥) {P : M} (hP : ∀ a ∈ η, a • P = 0) :
    addOrderOf P ≤ Ideal.absNorm η := by
  have hpos : 0 < Ideal.absNorm η :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hη)
  exact addOrderOf_le_of_nsmul_eq_zero hpos (absNorm_nsmul_eq_zero_of_smul_eq_zero hP)

/-- Annihilator-ideal form of `Ideal.absNorm_nsmul_eq_zero_of_smul_eq_zero`: if `η` is contained in
the `S`-annihilator of `S ∙ P`, then `Ideal.absNorm η • P = 0`. -/
theorem absNorm_nsmul_eq_zero_of_le_annihilator {η : Ideal S} {P : M}
    (hη : η ≤ (Submodule.span S ({P} : Set M)).annihilator) :
    Ideal.absNorm η • P = 0 :=
  absNorm_nsmul_eq_zero_of_smul_eq_zero fun _ ha ↦
    Submodule.mem_annihilator.mp (hη ha) P (Submodule.subset_span (Set.mem_singleton P))

/-- Annihilator-ideal form of `Ideal.addOrderOf_le_absNorm_of_smul_eq_zero`: if a nonzero ideal `η`
of a Dedekind domain `S` with finite quotients is contained in the `S`-annihilator of `S ∙ P`, then
`addOrderOf P ≤ Ideal.absNorm η`. -/
theorem addOrderOf_le_absNorm_of_le_annihilator [Ring.HasFiniteQuotients S] {η : Ideal S}
    (hη₀ : η ≠ ⊥) {P : M} (hη : η ≤ (Submodule.span S ({P} : Set M)).annihilator) :
    addOrderOf P ≤ Ideal.absNorm η :=
  addOrderOf_le_absNorm_of_smul_eq_zero hη₀ fun _ ha ↦
    Submodule.mem_annihilator.mp (hη ha) P (Submodule.subset_span (Set.mem_singleton P))

end AnnihilatorTorsion

end Ideal

/-! ### Canonical Open Conjecture: Arithmetic Torsion Conjecture for Abelian Varieties -/

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open PaperLib.AlgebraicGeometry.AbelianVariety

section ArithmeticTorsionConjecture

/-- `N` is a *uniform abelian torsion exponent in dimension `n` and degree at most `d`* if
`1 ≤ N` and for every number field `K` (`K : Type`) with `[K : ℚ] ≤ d`, every `n`-dimensional
abelian variety `A / K`, and every finite-order `K`-rational point `P ∈ A(K)`, one has
`N • P = 0`. -/
def IsUniformAbelianTorsionExp (n d N : ℕ) : Prop :=
  1 ≤ N ∧
    ∀ (K : Type) [Field K] [NumberField K],
      Module.finrank ℚ K ≤ d → ∀ (A : AbelianVariety K), A.dim = n →
        ∀ P : RationalPoints A, IsOfFinAddOrder P → N • P = 0

/-- Unfolded equality for `IsUniformAbelianTorsionExp`. -/
theorem isUniformAbelianTorsionExp_def (n d N : ℕ) :
    IsUniformAbelianTorsionExp n d N =
      (1 ≤ N ∧
        ∀ (K : Type) [Field K] [NumberField K],
          Module.finrank ℚ K ≤ d → ∀ (A : AbelianVariety K), A.dim = n →
            ∀ P : RationalPoints A, IsOfFinAddOrder P → N • P = 0) := by
  rw [IsUniformAbelianTorsionExp]

/-- Unfolding characterization of `IsUniformAbelianTorsionExp`. -/
@[grind =]
theorem isUniformAbelianTorsionExp_iff (n d N : ℕ) :
    IsUniformAbelianTorsionExp n d N ↔
      1 ≤ N ∧
        ∀ (K : Type) [Field K] [NumberField K],
          Module.finrank ℚ K ≤ d → ∀ (A : AbelianVariety K), A.dim = n →
            ∀ P : RationalPoints A, IsOfFinAddOrder P → N • P = 0 :=
  Iff.rfl

/-- **Arithmetic Torsion Conjecture at dimension `n` and degree bound `d`**: there exists a uniform
positive integer `N` annihilating the `K`-rational torsion of every `n`-dimensional abelian variety
over every number field `K` of degree `[K : ℚ] ≤ d`. -/
def ArithmeticTorsionConjectureAt (n d : ℕ) : Prop :=
  ∃ N : ℕ, IsUniformAbelianTorsionExp n d N

/-- Unfolded equality for `ArithmeticTorsionConjectureAt`. -/
theorem arithmeticTorsionConjectureAt_def (n d : ℕ) :
    ArithmeticTorsionConjectureAt n d = (∃ N : ℕ, IsUniformAbelianTorsionExp n d N) := by
  rw [ArithmeticTorsionConjectureAt]

/-- Unfolding characterization of `ArithmeticTorsionConjectureAt`. -/
@[grind =]
theorem arithmeticTorsionConjectureAt_iff (n d : ℕ) :
    ArithmeticTorsionConjectureAt n d ↔ ∃ N : ℕ, IsUniformAbelianTorsionExp n d N :=
  Iff.rfl

/-- **Arithmetic Torsion Conjecture** (open for `n ≥ 2`): for every dimension `n` and every degree
bound `d`, there exists a uniform positive integer `N = N(n, d)` annihilating `A(K)_tors` for
every `n`-dimensional abelian variety `A` over every number field `K` with `[K : ℚ] ≤ d`. -/
def ArithmeticTorsionConjecture : Prop :=
  ∀ n d : ℕ, ArithmeticTorsionConjectureAt n d

/-- Unfolded equality for `ArithmeticTorsionConjecture`. -/
theorem arithmeticTorsionConjecture_def :
    ArithmeticTorsionConjecture = (∀ n d : ℕ, ArithmeticTorsionConjectureAt n d) := by
  rw [ArithmeticTorsionConjecture]

/-- Unfolding characterization of `ArithmeticTorsionConjecture`. -/
@[grind =]
theorem arithmeticTorsionConjecture_iff :
    ArithmeticTorsionConjecture ↔ ∀ n d : ℕ, ArithmeticTorsionConjectureAt n d :=
  Iff.rfl

/-- Monotonicity of `IsUniformAbelianTorsionExp` under decreasing the degree bound and replacing
the exponent by a positive multiple. -/
theorem IsUniformAbelianTorsionExp.mono {n d₁ d₂ N₁ N₂ : ℕ}
    (hExp : IsUniformAbelianTorsionExp n d₂ N₁) (hd : d₁ ≤ d₂) (hN₂ : 1 ≤ N₂)
    (hdvd : N₁ ∣ N₂) :
    IsUniformAbelianTorsionExp n d₁ N₂ := by
  refine ⟨hN₂, fun K _ _ hfin A hdim P hP ↦ ?_⟩
  rcases hdvd with ⟨m, rfl⟩
  rw [mul_nsmul, hExp.2 K (hfin.trans hd) A hdim P hP, smul_zero]

/-- Any uniform abelian torsion exponent `N` is divisible by the additive order of every
`K`-rational torsion point of every `n`-dimensional abelian variety over `K` (`[K : ℚ] ≤ d`). -/
theorem IsUniformAbelianTorsionExp.addOrderOf_dvd {n d N : ℕ}
    (hExp : IsUniformAbelianTorsionExp n d N) {K : Type} [Field K] [NumberField K]
    (hdK : Module.finrank ℚ K ≤ d) {A : AbelianVariety K} (hdim : A.dim = n)
    {P : RationalPoints A} (hP : IsOfFinAddOrder P) :
    addOrderOf P ∣ N :=
  addOrderOf_dvd_of_nsmul_eq_zero (hExp.2 K hdK A hdim P hP)

/-- Any uniform abelian torsion exponent `N` bounds the additive order of every `K`-rational
torsion point of every `n`-dimensional abelian variety over `K` (`[K : ℚ] ≤ d`). -/
theorem IsUniformAbelianTorsionExp.addOrderOf_le {n d N : ℕ}
    (hExp : IsUniformAbelianTorsionExp n d N) {K : Type} [Field K] [NumberField K]
    (hdK : Module.finrank ℚ K ≤ d) {A : AbelianVariety K} (hdim : A.dim = n)
    {P : RationalPoints A} (hP : IsOfFinAddOrder P) :
    addOrderOf P ≤ N :=
  addOrderOf_le_of_nsmul_eq_zero hExp.1 (hExp.2 K hdK A hdim P hP)

/-- Monotonicity of `ArithmeticTorsionConjectureAt` under decreasing the degree bound. -/
theorem ArithmeticTorsionConjectureAt.mono {n d₁ d₂ : ℕ}
    (h : ArithmeticTorsionConjectureAt n d₂) (hd : d₁ ≤ d₂) :
    ArithmeticTorsionConjectureAt n d₁ := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, hN.mono hd hN.1 dvd_rfl⟩

/-- Equivalence between the Arithmetic Torsion Conjecture at `(n, d)` and existence of a uniform
strict bound `addOrderOf P < B` on rational torsion orders in dimension `n` and degree `≤ d`. -/
theorem arithmeticTorsionConjectureAt_iff_exists_addOrderOf_lt (n d : ℕ) :
    ArithmeticTorsionConjectureAt n d ↔
      ∃ B : ℕ,
        ∀ (K : Type) [Field K] [NumberField K],
          Module.finrank ℚ K ≤ d → ∀ (A : AbelianVariety K), A.dim = n →
            ∀ P : RationalPoints A, IsOfFinAddOrder P → addOrderOf P < B := by
  constructor
  · rintro ⟨N, hExp⟩
    exact ⟨N + 1, fun K _ _ hdK A hdim P hP ↦
      Nat.lt_succ_of_le (hExp.addOrderOf_le hdK hdim hP)⟩
  · rintro ⟨B, hB⟩
    exact ⟨(B - 1).factorial, Nat.factorial_pos (B - 1), fun K _ _ hdK A hdim P hP ↦
      PaperLib.AddCommGroup.factorial_nsmul_eq_zero_of_addOrderOf_le hP
        (Nat.le_sub_one_of_lt (hB K hdK A hdim P hP))⟩

/-- Equivalence between `ArithmeticTorsionConjectureAt n d` and existence of uniform torsion
exponents for every exact degree `1 ≤ d' ≤ d`. -/
theorem arithmeticTorsionConjectureAt_iff_forall_exact_degree (n d : ℕ) :
    ArithmeticTorsionConjectureAt n d ↔
      ∀ d' : ℕ, 1 ≤ d' → d' ≤ d → ∃ N : ℕ, 1 ≤ N ∧
        ∀ (K : Type) [Field K] [NumberField K],
          Module.finrank ℚ K = d' → ∀ (A : AbelianVariety K), A.dim = n →
            ∀ P : RationalPoints A, IsOfFinAddOrder P → N • P = 0 := by
  constructor
  · rintro ⟨N, hN, hExp⟩ d' _ hd'
    exact ⟨N, hN, fun K _ _ hdeg A hdim P hP ↦ hExp K (hdeg.le.trans hd') A hdim P hP⟩
  · intro hEq
    classical
    let Nfn : ℕ → ℕ := fun k ↦ if hk : 1 ≤ k ∧ k ≤ d then (hEq k hk.1 hk.2).choose else 1
    have hNfn_pos : ∀ k, 1 ≤ Nfn k := fun k ↦ by
      by_cases hk : 1 ≤ k ∧ k ≤ d
      · simp only [Nfn, hk]
        exact (hEq k hk.1 hk.2).choose_spec.1
      · simp [Nfn, hk]
    refine ⟨∏ k ∈ Finset.Icc 1 d, Nfn k, Finset.one_le_prod fun k _ ↦ hNfn_pos k, ?_⟩
    intro K _ _ hdK A hdim P hP
    have hk : 1 ≤ Module.finrank ℚ K ∧ Module.finrank ℚ K ≤ d := ⟨Module.finrank_pos, hdK⟩
    have hk_mem : Module.finrank ℚ K ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr hk
    have hann : Nfn (Module.finrank ℚ K) • P = 0 := by
      simp only [Nfn, hk]
      exact (hEq (Module.finrank ℚ K) hk.1 hk.2).choose_spec.2 K rfl A hdim P hP
    rcases Finset.dvd_prod_of_mem Nfn hk_mem with ⟨m, hm⟩
    rw [hm, mul_nsmul, hann, smul_zero]

/-- Equivalence between `ArithmeticTorsionConjecture` in bounded degree `[K : ℚ] ≤ d` and in exact
degree `[K : ℚ] = d`. -/
theorem arithmeticTorsionConjecture_iff_exact_degree :
    ArithmeticTorsionConjecture ↔
      ∀ n d : ℕ, 1 ≤ d → ∃ N : ℕ, 1 ≤ N ∧
        ∀ (K : Type) [Field K] [NumberField K],
          Module.finrank ℚ K = d → ∀ (A : AbelianVariety K), A.dim = n →
            ∀ P : RationalPoints A, IsOfFinAddOrder P → N • P = 0 := by
  constructor
  · intro h n d hd
    exact (arithmeticTorsionConjectureAt_iff_forall_exact_degree n d).mp (h n d) d hd le_rfl
  · intro h n d
    exact (arithmeticTorsionConjectureAt_iff_forall_exact_degree n d).mpr
      fun d' hd' _ ↦ h n d' hd'

end ArithmeticTorsionConjecture

/-! ### Unconditional Base Cases (under standard Lean axioms) (`n = 0` and `d = 0`) -/

section BaseCases

/-- Base case (under standard Lean axioms) (`n = 0`): `N = 1` is a uniform abelian torsion exponent
in dimension `0`
for every degree bound `d`, because `RationalPoints A` is subsingleton when `A.dim = 0`. -/
theorem isUniformAbelianTorsionExp_zero_dim (d : ℕ) :
    IsUniformAbelianTorsionExp 0 d 1 := by
  refine ⟨le_rfl, fun K _ _ _ A hdim P _ ↦ ?_⟩
  have : CategoryTheory.IsIso A.toOver.hom := (isIso_toOver_hom_iff A).mpr hdim
  have hsub : Subsingleton (RationalPoints A) := ⟨fun x y ↦ PointGroup.ext <| by
    ext1
    exact (CategoryTheory.cancel_mono A.toOver.hom).mp (x.toPoint.w.trans y.toPoint.w.symm)⟩
  exact hsub.elim _ _

/-- Base case (under standard Lean axioms) (`n = 0`): the Arithmetic Torsion Conjecture holds
unconditionally in
dimension `0` for every degree bound `d`. -/
theorem arithmeticTorsionConjectureAt_zero_dim (d : ℕ) :
    ArithmeticTorsionConjectureAt 0 d :=
  ⟨1, isUniformAbelianTorsionExp_zero_dim d⟩

/-- Base case (under standard Lean axioms) (`d = 0`): `N = 1` is a uniform abelian torsion exponent
at degree bound `0`
for every dimension `n`, because every number field satisfies `1 ≤ Module.finrank ℚ K`. -/
theorem isUniformAbelianTorsionExp_zero_deg (n : ℕ) :
    IsUniformAbelianTorsionExp n 0 1 := by
  refine ⟨le_rfl, fun K _ _ hdK _ _ _ _ ↦ ?_⟩
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  omega

/-- Base case (under standard Lean axioms) (`d = 0`): the Arithmetic Torsion Conjecture holds
unconditionally at degree
bound `0` for every dimension `n`. -/
theorem arithmeticTorsionConjectureAt_zero_deg (n : ℕ) :
    ArithmeticTorsionConjectureAt n 0 :=
  ⟨1, isUniformAbelianTorsionExp_zero_deg n⟩

end BaseCases

/-! ### Bridges to Elliptic Curve Uniform Torsion and Kamienny--Merel -/

section EllipticBridge

/-- Under standard Lean axioms, dimension-`1` restriction: a uniform abelian torsion exponent `N`
in dimension `1` and
degree at most `d` is a uniform elliptic torsion exponent
(`PaperLib.WeierstrassCurve.IsUniformEllipticTorsionExp`). -/
theorem IsUniformAbelianTorsionExp.toElliptic {d N : ℕ}
    (hExp : IsUniformAbelianTorsionExp 1 d N) :
    PaperLib.WeierstrassCurve.IsUniformEllipticTorsionExp d N := by
  rw [PaperLib.WeierstrassCurve.isUniformEllipticTorsionExp_iff]
  refine ⟨hExp.1, fun K _ _ _ hdK E _ P hP ↦ ?_⟩
  let e := toAbelianVarietyRationalPointsAddEquiv E
  have h0 : N • e.symm P = 0 :=
    hExp.2 K hdK E.toAbelianVariety E.dim_toAbelianVariety (e.symm P)
      (e.symm.toAddMonoidHom.isOfFinAddOrder hP)
  simpa [map_nsmul] using congrArg e h0

/-- Under standard Lean axioms, conditional consequence: `ArithmeticTorsionConjectureAt 1 d`
implies the existence of
a uniform elliptic torsion exponent in degree at most `d`. -/
theorem ArithmeticTorsionConjectureAt.exists_isUniformEllipticTorsionExp {d : ℕ}
    (h : ArithmeticTorsionConjectureAt 1 d) :
    ∃ N : ℕ, PaperLib.WeierstrassCurve.IsUniformEllipticTorsionExp d N := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, hN.toElliptic⟩

/-- Under standard Lean axioms, conditional consequence: `ArithmeticTorsionConjecture` implies the
existence of a
uniform elliptic torsion exponent in every degree `d`. -/
theorem ArithmeticTorsionConjecture.exists_isUniformEllipticTorsionExp
    (h : ArithmeticTorsionConjecture) (d : ℕ) :
    ∃ N : ℕ, PaperLib.WeierstrassCurve.IsUniformEllipticTorsionExp d N :=
  (h 1 d).exists_isUniformEllipticTorsionExp

/-- Under standard Lean axioms, transfer from
`PaperLib.WeierstrassCurve.IsUniformEllipticTorsionExp` to rational points of
elliptic-curve abelian varieties `W.toAbelianVariety` over number fields in any universe. -/
theorem nsmul_eq_zero_toAbelianVariety_of_isUniformEllipticTorsionExp.{u} {d N : ℕ}
    (hExp : PaperLib.WeierstrassCurve.IsUniformEllipticTorsionExp d N)
    (K : Type u) [Field K] [NumberField K] (hdK : Module.finrank ℚ K ≤ d)
    (W : WeierstrassCurve K) [W.IsElliptic] (P : RationalPoints W.toAbelianVariety)
    (hP : IsOfFinAddOrder P) :
    N • P = 0 := by
  classical
  let e := toAbelianVarietyRationalPointsAddEquiv W
  have h0 : N • e P = 0 :=
    hExp.nsmul_eq_zero_univ K hdK W (e P) (e.toAddMonoidHom.isOfFinAddOrder hP)
  exact e.injective (by rw [map_nsmul, h0, map_zero])

end EllipticBridge

/-! ### standard Lean axioms Divisibility Obstructions and Sharpness Witnesses in All
Dimensions `n ≥ 1` -/

section SharpnessWitnesses

/-- Zero is never a uniform abelian torsion exponent. -/
@[simp]
theorem not_isUniformAbelianTorsionExp_zero (n d : ℕ) :
    ¬ IsUniformAbelianTorsionExp n d 0 :=
  fun ⟨h1, _⟩ ↦ by omega

private noncomputable def powAbelianVariety {K : Type*} [Field K] (A : AbelianVariety K) :
    ℕ → AbelianVariety K
  | 0 => trivial K
  | k + 1 => A.prod (powAbelianVariety A k)

private lemma dim_powAbelianVariety_of_dim_one {K : Type*} [Field K] {A : AbelianVariety K}
    (hA : A.dim = 1) (k : ℕ) :
    (powAbelianVariety A k).dim = k := by
  induction k with
  | zero => simp [powAbelianVariety, dim_trivial]
  | succ k ih =>
    simp only [powAbelianVariety, dim_prod, ih, hA, Nat.cast_add, Nat.cast_one, add_comm]

private lemma exists_dim_eq_and_torsion_order {K : Type} [Field K] (A : AbelianVariety K)
    (hA : A.dim = 1) {n : ℕ} (hn : 1 ≤ n) (P : RationalPoints A) :
    ∃ (B : AbelianVariety K) (Q : RationalPoints B),
      B.dim = n ∧ addOrderOf Q = addOrderOf P ∧ (IsOfFinAddOrder P → IsOfFinAddOrder Q) := by
  cases n with
  | zero => omega
  | succ k =>
    let B : AbelianVariety K := A.prod (powAbelianVariety A k)
    let e := rationalPointsProdAddEquiv A (powAbelianVariety A k)
    let Q : RationalPoints B := e.symm (P, 0)
    have hdimB : B.dim = (k + 1 : ℕ) := by
      rw [show B = A.prod (powAbelianVariety A k) from rfl, dim_prod,
        dim_powAbelianVariety_of_dim_one hA, hA, Nat.cast_add, Nat.cast_one, add_comm]
    have hord : addOrderOf Q = addOrderOf P := by
      have h1 : addOrderOf Q = addOrderOf (P, (0 : RationalPoints (powAbelianVariety A k))) := by
        simp [Q]
      rw [h1, Prod.addOrderOf_mk, addOrderOf_zero, Nat.lcm_one_right]
    refine ⟨B, Q, hdimB, hord, fun hP ↦ ?_⟩
    exact addOrderOf_pos_iff.mp (hord ▸ hP.addOrderOf_pos)

/-- **Under standard Lean axioms, parity obstruction in every positive dimension**: for every `n ≥
1` and `d ≥ 1`,
any uniform abelian torsion exponent `N` in dimension `n` and degree at most `d` must be even,
witnessed by the `2`-torsion point `(0, 0)` on `(y² = x³ - x) ×_ℚ E^{n-1}`. -/
theorem two_dvd_of_isUniformAbelianTorsionExp {n d N : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hExp : IsUniformAbelianTorsionExp n d N) :
    2 ∣ N := by
  let W := TauCeti.CurveX3SubX.curve ℚ
  let e := toAbelianVarietyRationalPointsAddEquiv W
  let P : RationalPoints W.toAbelianVariety := e.symm (TauCeti.CurveX3SubX.pointZero ℚ)
  have hPfin : IsOfFinAddOrder P :=
    e.symm.toAddMonoidHom.isOfFinAddOrder
      (PaperLib.WeierstrassCurve.isOfFinAddOrder_curveX3SubX_pointZero ℚ)
  have hPord : addOrderOf P = 2 := by
    rw [show P = e.symm (TauCeti.CurveX3SubX.pointZero ℚ) from rfl, e.symm.addOrderOf_eq,
      PaperLib.WeierstrassCurve.addOrderOf_curveX3SubX_pointZero ℚ]
  obtain ⟨B, Q, hdimB, hQord, hQfin⟩ :=
    exists_dim_eq_and_torsion_order W.toAbelianVariety W.dim_toAbelianVariety hn P
  have hfinQ : Module.finrank ℚ ℚ ≤ d := by simpa [Module.finrank_self] using hd
  have hdvd : addOrderOf Q ∣ N := hExp.addOrderOf_dvd hfinQ hdimB (hQfin hPfin)
  rwa [hQord, hPord] at hdvd

/-- **Sharpness counterexample (parity obstruction, under standard Lean axioms)**: no odd integer
`N` is a uniform
abelian torsion exponent in dimension `n ≥ 1` and degree bound `d ≥ 1`. -/
theorem not_isUniformAbelianTorsionExp_of_odd {n d N : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hodd : Odd N) :
    ¬ IsUniformAbelianTorsionExp n d N := by
  intro hExp
  rcases two_dvd_of_isUniformAbelianTorsionExp hn hd hExp with ⟨m, rfl⟩
  rcases hodd with ⟨k, hk⟩
  omega

/-- **standard Lean axioms `5`-torsion obstruction in every positive dimension**: for every `n
≥ 1` and
`d ≥ 1`, any uniform abelian torsion exponent `N` in dimension `n` and degree at most `d` must be
divisible by `5`, witnessed by the `5`-torsion on Cremona curve `11a3` (`y² + y = x³ - x²`). -/
theorem five_dvd_of_isUniformAbelianTorsionExp {n d N : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hExp : IsUniformAbelianTorsionExp n d N) :
    5 ∣ N := by
  let W := TauCeti.WorkedExamples.curve11a3.baseChange ℚ
  let eT := TauCeti.WorkedExamples.curve11a3TorsionAddEquiv
  let ptT : AddCommGroup.torsion W.toAffine.Point := eT.symm (1 : ZMod 5)
  have hordT : addOrderOf ptT.1 = 5 := by
    rw [AddSubgroup.addOrderOf_coe, show ptT = eT.symm (1 : ZMod 5) from rfl, eT.symm.addOrderOf_eq]
    have hpos : 0 < addOrderOf (1 : ZMod 5) :=
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨5, by omega, by decide⟩).addOrderOf_pos
    have hle : addOrderOf (1 : ZMod 5) ≤ 5 :=
      addOrderOf_le_of_nsmul_eq_zero (by omega) (by decide)
    have h0 := addOrderOf_nsmul_eq_zero (1 : ZMod 5)
    interval_cases addOrderOf (1 : ZMod 5)
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
    · rfl
  let e := toAbelianVarietyRationalPointsAddEquiv W
  let P : RationalPoints W.toAbelianVariety := e.symm ptT.1
  have hPfin : IsOfFinAddOrder P := e.symm.toAddMonoidHom.isOfFinAddOrder ptT.2
  have hPord : addOrderOf P = 5 := by
    rw [show P = e.symm ptT.1 from rfl, e.symm.addOrderOf_eq, hordT]
  obtain ⟨B, Q, hdimB, hQord, hQfin⟩ :=
    exists_dim_eq_and_torsion_order W.toAbelianVariety W.dim_toAbelianVariety hn P
  have hfinQ : Module.finrank ℚ ℚ ≤ d := by simpa [Module.finrank_self] using hd
  have hdvd : addOrderOf Q ∣ N := hExp.addOrderOf_dvd hfinQ hdimB (hQfin hPfin)
  rwa [hQord, hPord] at hdvd

/-- **Combined divisibility obstruction**: for every `n ≥ 1` and `d ≥ 1`, any uniform abelian
torsion exponent `N` in dimension `n` and degree at most `d` is divisible by `10`. -/
theorem ten_dvd_of_isUniformAbelianTorsionExp {n d N : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hExp : IsUniformAbelianTorsionExp n d N) :
    10 ∣ N :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 5)
    (two_dvd_of_isUniformAbelianTorsionExp hn hd hExp)
    (five_dvd_of_isUniformAbelianTorsionExp hn hd hExp)

/-- Sharpness separation between `(n = 0 ∨ d = 0)` and `(n ≥ 1 ∧ d ≥ 1)`: exponent `N = 1` works
unconditionally whenever `n = 0` or `d = 0`, but fails whenever `1 ≤ n` and `1 ≤ d`. -/
theorem not_isUniformAbelianTorsionExp_one_of_pos_dim {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    ¬ IsUniformAbelianTorsionExp n d 1 :=
  not_isUniformAbelianTorsionExp_of_odd hn hd odd_one

end SharpnessWitnesses

end TauCeti.AlgebraicGeometry.AbelianVariety
