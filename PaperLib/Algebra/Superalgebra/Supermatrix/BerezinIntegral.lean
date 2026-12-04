module

public import PaperLib.Algebra.Superalgebra.CategoricalSupergeometry.Berezinian
public import PaperLib.Algebra.Superalgebra.Supermatrix.Conjugation
public import PaperLib.LinearAlgebra.ExteriorAlgebra.KunnethIntegration
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import PaperLib.LinearAlgebra.ExteriorAlgebra.EulerDerivation
import PaperLib.LinearAlgebra.ExteriorAlgebra.GradedFrobenius

/-!
# Berezin Integration, Grassmann Exponentials, and Smooth Berezin Taylor Calculus

General algebraic body-soul decomposition, exterior degree filtration, even soul nilpotency, and
Berezin integration by parts for `ExteriorAlgebra R M` over an arbitrary commutative ring `R`,
specialized to canonical Berezin integration (`∫ ∏ p, θ_p^* θ_p = 1`), nilpotent Grassmann
exponentials, Gaussian Berezin integrals, superdeterminant vanishing below top degree, and smooth
Berezin Taylor calculus on `ComplexGrassmannAlgebra K = Λ_ℂ(ℂ^K ⊕ ℂ^K)` under standard Lean axioms.

## Main declarations

- `PaperLib.Superalgebra.exteriorSoul`, `PaperLib.Superalgebra.exteriorDegLe`,
  `PaperLib.Superalgebra.pow_eq_zero_of_mem_evenOdd_zero_of_augmentation_eq_zero`,
  `PaperLib.Superalgebra.exteriorSoul_pow_eq_zero_of_mem_evenOdd_zero`,
  `PaperLib.Superalgebra.isNilpotent_exteriorSoul_of_mem_evenOdd_zero`:
  body-soul decomposition, degree filtration, and sharp even nilpotency on `ExteriorAlgebra R M`
  over an arbitrary commutative ring `R`.
- `PaperLib.Superalgebra.topIntegral_eq_zero_of_mem_exteriorDegLe`,
  `PaperLib.Superalgebra.topIntegral_contractLeft_eq_zero`,
  `PaperLib.Superalgebra.topIntegral_contractLeft_mul_add`,
  `PaperLib.Superalgebra.topIntegral_contractLeft_mul_of_even`,
  `PaperLib.Superalgebra.topIntegral_contractLeft_mul_of_odd`:
  sub-top vanishing and Berezin integration by parts for `Module.Basis.topIntegral` over an
  arbitrary commutative ring `R`.
- `PaperLib.Superalgebra.grassmannBody`, `PaperLib.Superalgebra.grassmannSoul`,
  `PaperLib.Superalgebra.grassmannDegLe`, `PaperLib.Superalgebra.isNilpotent_soul_of_mem_zero`:
  body-soul split, filtration, and `s^(K+1) = 0` on `ComplexGrassmannAlgebra K`.
- `PaperLib.Superalgebra.grassmannExp`, `PaperLib.Superalgebra.grassmannEvenExp`,
  `PaperLib.Superalgebra.grassmannExp_add`, `PaperLib.Superalgebra.grassmannEvenExp_add`:
  truncated and full even Grassmann exponentials.
- `PaperLib.Superalgebra.grassmannBasis`, `PaperLib.Superalgebra.berezinIntegral`,
  `PaperLib.Superalgebra.berezinIntegral_map`,
  `PaperLib.Superalgebra.berezinIntegral_contractLeft_eq_zero`,
  `PaperLib.Superalgebra.berezinIntegral_contractLeft_mul_add`: canonical Berezin integral
  (`∫ ∏ p, θ_p^* θ_p = 1`), determinant change of variables, and integration by parts.
- `PaperLib.Superalgebra.grassmann_oddPairs_pow_ne_zero`,
  `PaperLib.Superalgebra.berezinIntegral_exp_oddPairs`,
  `PaperLib.Superalgebra.berezinIntegral_exp_quadratic`,
  `PaperLib.Superalgebra.berezinIntegral_exp_quadratic_smul`,
  `PaperLib.Superalgebra.berezinIntegral_exp_quadratic_complex`: sharpness of even nilpotency and
  Gaussian Berezin integral formulas.
- `PaperLib.Superalgebra.berezinian_pow_mem_grassmannDegLe`,
  `PaperLib.Superalgebra.berezinIntegral_sdet_pow_eq_zero_of_lt`: Berezinian degree bound and
  vanishing.
- `PaperLib.Superalgebra.grassmannTaylorEval`, `PaperLib.Superalgebra.grassmannTaylorEval_exp`,
  `PaperLib.Superalgebra.grassmannTaylorEval_poly`,
  `PaperLib.Superalgebra.grassmannTaylorEval_mul`: Taylor evaluation and product rule.
-/

public section
open scoped ExteriorAlgebra Matrix
open Superalgebra

namespace PaperLib.Superalgebra

/-! ### 1. General body-soul decomposition, degree filtration, and Berezin integration by parts -/
section ExteriorAlgebraGeneral

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Nilpotent soul `x - algebraMap R _ (exteriorAugmentation R M x)` on `ExteriorAlgebra R M`. -/
def exteriorSoul (x : ExteriorAlgebra R M) : ExteriorAlgebra R M :=
  x - algebraMap R (ExteriorAlgebra R M) (exteriorAugmentation R M x)

/-- Definitional unfolding of `exteriorSoul x`. -/
theorem exteriorSoul_def (x : ExteriorAlgebra R M) :
    exteriorSoul x = x - algebraMap R (ExteriorAlgebra R M) (exteriorAugmentation R M x) := by rfl

/-- Body-soul decomposition on `ExteriorAlgebra R M`: `algebraMap (aug x) + soul x = x`. -/
@[simp, grind =] theorem exteriorAugmentation_add_exteriorSoul (x : ExteriorAlgebra R M) :
    algebraMap R (ExteriorAlgebra R M) (exteriorAugmentation R M x) + exteriorSoul x = x :=
  add_sub_cancel _ _

/-- The soul of an exterior element has zero augmentation. -/
@[simp, grind =] theorem exteriorAugmentation_exteriorSoul (x : ExteriorAlgebra R M) :
    exteriorAugmentation R M (exteriorSoul x) = 0 := by
  simp [exteriorSoul_def]

/-- Embedded scalars have zero soul. -/
@[simp, grind =] theorem exteriorSoul_algebraMap (r : R) :
    exteriorSoul (algebraMap R (ExteriorAlgebra R M) r) = 0 := by
  simp [exteriorSoul_def]

/-- The soul of `0` is `0`. -/
@[simp, grind =] theorem exteriorSoul_zero :
    exteriorSoul (0 : ExteriorAlgebra R M) = 0 := by
  simp [exteriorSoul_def]

/-- Additivity of `exteriorSoul`. -/
@[simp, grind =] theorem exteriorSoul_add (x y : ExteriorAlgebra R M) :
    exteriorSoul (x + y) = exteriorSoul x + exteriorSoul y := by
  simp only [exteriorSoul_def, map_add]; abel

/-- Scalar homogeneity of `exteriorSoul`. -/
@[simp, grind =] theorem exteriorSoul_smul (r : R) (x : ExteriorAlgebra R M) :
    exteriorSoul (r • x) = r • exteriorSoul x := by
  rw [exteriorSoul_def, exteriorSoul_def, map_smul, smul_eq_mul, map_mul,
    ← Algebra.smul_def, smul_sub]

/-- The soul of an even element of `ExteriorAlgebra R M` is even. -/
theorem exteriorSoul_mem_evenOdd_zero {x : ExteriorAlgebra R M}
    (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 0) :
    exteriorSoul x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 0 :=
  sub_mem hx (SetLike.algebraMap_mem_graded (CliffordAlgebra.evenOdd (0 : QuadraticForm R M))
    (exteriorAugmentation R M x))

variable (R M) in
/-- Submodule of elements of `ExteriorAlgebra R M` of exterior degree at most `m`. -/
def exteriorDegLe (m : ℕ) : Submodule R (ExteriorAlgebra R M) :=
  ⨆ (d : ℕ) (_ : d ≤ m), ⋀[R]^d M

/-- Definitional unfolding of `exteriorDegLe R M m`. -/
theorem exteriorDegLe_def (m : ℕ) :
    exteriorDegLe R M m = ⨆ (d : ℕ) (_ : d ≤ m), ⋀[R]^d M := by rfl

/-- Homogeneous elements of exterior degree `d ≤ m` lie in `exteriorDegLe R M m`. -/
theorem mem_exteriorDegLe_of_mem_exteriorPower {d m : ℕ} {x : ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^d M) (hdm : d ≤ m) : x ∈ exteriorDegLe R M m :=
  Submodule.mem_iSup_of_mem d (Submodule.mem_iSup_of_mem hdm hx)

/-- Monotonicity of `exteriorDegLe R M`. -/
theorem exteriorDegLe_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    exteriorDegLe R M m₁ ≤ exteriorDegLe R M m₂ := by
  rw [exteriorDegLe_def, exteriorDegLe_def]
  exact iSup₂_le fun d hd ↦ le_iSup₂_of_le d (hd.trans h) le_rfl

/-- Embedded scalars lie in `exteriorDegLe R M 0`. -/
theorem algebraMap_mem_exteriorDegLe_zero (r : R) :
    algebraMap R (ExteriorAlgebra R M) r ∈ exteriorDegLe R M 0 :=
  mem_exteriorDegLe_of_mem_exteriorPower
    (SetLike.algebraMap_mem_graded (fun d ↦ ⋀[R]^d M) r) (le_refl 0)

/-- Multiplication adds degree bounds in `exteriorDegLe`. -/
theorem mul_mem_exteriorDegLe {m₁ m₂ : ℕ} {x y : ExteriorAlgebra R M}
    (hx : x ∈ exteriorDegLe R M m₁) (hy : y ∈ exteriorDegLe R M m₂) :
    x * y ∈ exteriorDegLe R M (m₁ + m₂) := by
  have hle : exteriorDegLe R M m₁ * exteriorDegLe R M m₂ ≤ exteriorDegLe R M (m₁ + m₂) := by
    rw [exteriorDegLe_def, exteriorDegLe_def]; simp_rw [Submodule.iSup_mul, Submodule.mul_iSup]
    exact iSup₂_le fun d₁ hd₁ ↦ iSup₂_le fun d₂ hd₂ ↦ Submodule.mul_le.mpr fun a ha b hb ↦
      mem_exteriorDegLe_of_mem_exteriorPower (SetLike.mul_mem_graded ha hb) (by omega)
  exact hle (Submodule.mul_mem_mul hx hy)

/-- Powers scale degree bounds in `exteriorDegLe`. -/
theorem pow_mem_exteriorDegLe {m : ℕ} {x : ExteriorAlgebra R M}
    (hx : x ∈ exteriorDegLe R M m) (n : ℕ) : x ^ n ∈ exteriorDegLe R M (n * m) := by
  induction n with
  | zero => simpa using algebraMap_mem_exteriorDegLe_zero (R := R) (M := M) 1
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact mul_mem_exteriorDegLe ih hx

variable (R M) in
private def exteriorPowerGe (m : ℕ) : Submodule R (ExteriorAlgebra R M) :=
  ⨆ (d : ℕ) (_ : m ≤ d), ⋀[R]^d M

private lemma ι_mem_exteriorPower_one_local (v : M) :
    ExteriorAlgebra.ι R v ∈ ⋀[R]^1 M := by
  change ExteriorAlgebra.ι R v ∈ (LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] _)) ^ 1
  rw [pow_one]; exact LinearMap.mem_range_self _ v

private lemma mul_mem_exteriorPowerGe {m₁ m₂ : ℕ} {x y : ExteriorAlgebra R M}
    (hx : x ∈ exteriorPowerGe R M m₁) (hy : y ∈ exteriorPowerGe R M m₂) :
    x * y ∈ exteriorPowerGe R M (m₁ + m₂) := by
  have hle : exteriorPowerGe R M m₁ * exteriorPowerGe R M m₂ ≤
      exteriorPowerGe R M (m₁ + m₂) := by
    rw [exteriorPowerGe, exteriorPowerGe]; simp_rw [Submodule.iSup_mul, Submodule.mul_iSup]
    exact iSup₂_le fun d₁ hd₁ ↦ iSup₂_le fun d₂ hd₂ ↦ Submodule.mul_le.mpr fun a ha b hb ↦
      Submodule.mem_iSup_of_mem (d₁ + d₂)
        (Submodule.mem_iSup_of_mem (by omega) (SetLike.mul_mem_graded ha hb))
  exact hle (Submodule.mul_mem_mul hx hy)

private lemma pow_mem_exteriorPowerGe {m : ℕ} {x : ExteriorAlgebra R M}
    (hx : x ∈ exteriorPowerGe R M m) (n : ℕ) : x ^ n ∈ exteriorPowerGe R M (n * m) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.zero_mul, exteriorPowerGe]; exact Submodule.mem_iSup_of_mem 0
      (Submodule.mem_iSup_of_mem le_rfl (SetLike.one_mem_graded (fun d ↦ ⋀[R]^d M)))
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact mul_mem_exteriorPowerGe ih hx

private lemma exteriorAugmentation_eq_zero_of_mem_exteriorPower_pos {n : ℕ} (hn : 0 < n)
    {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^n M) : exteriorAugmentation R M x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  change x ∈ (LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] _)) ^ (m + 1) at hx
  rw [pow_succ] at hx
  have hle : ((LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] _)) ^ m) *
      LinearMap.range (ExteriorAlgebra.ι R) ≤
      LinearMap.ker (exteriorAugmentation R M).toLinearMap := by
    rw [Submodule.mul_le]; rintro a _ _ ⟨v, rfl⟩
    change exteriorAugmentation R M (a * ExteriorAlgebra.ι R v) = 0
    rw [map_mul, exteriorAugmentation_ι, mul_zero]
  exact hle hx

private lemma eq_algebraMap_augmentation_of_mem_exteriorPower_zero
    {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^0 M) :
    x = algebraMap R (ExteriorAlgebra R M) (exteriorAugmentation R M x) := by
  change x ∈ (LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] _)) ^ 0 at hx
  rw [pow_zero, Submodule.one_eq_range] at hx; obtain ⟨r, rfl⟩ := hx; simp

private lemma evenOdd_zero_le_sup_exteriorPowerGe_two :
    CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 0 ≤
      ⋀[R]^0 M ⊔ exteriorPowerGe R M 2 := by
  intro s hs
  have h2 : ∀ (m₁ m₂ : M) (y : ExteriorAlgebra R M),
      y ∈ ⋀[R]^0 M ⊔ exteriorPowerGe R M 2 →
      ExteriorAlgebra.ι R m₁ * ExteriorAlgebra.ι R m₂ * y ∈ ⋀[R]^0 M ⊔ exteriorPowerGe R M 2 := by
    intro m₁ m₂ y hy
    have hm12 : ExteriorAlgebra.ι R m₁ * ExteriorAlgebra.ι R m₂ ∈ exteriorPowerGe R M 2 :=
      Submodule.mem_iSup_of_mem 2 (Submodule.mem_iSup_of_mem le_rfl
        (SetLike.mul_mem_graded (ι_mem_exteriorPower_one_local m₁)
          (ι_mem_exteriorPower_one_local m₂)))
    rcases Submodule.mem_sup.mp hy with ⟨y₀, hy₀, y₂, hy₂, rfl⟩
    rw [mul_add]
    refine Submodule.mem_sup_right (add_mem ?_ ?_)
    · have hy₀' : y₀ ∈ exteriorPowerGe R M 0 :=
        Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem le_rfl hy₀)
      simpa only [add_zero] using mul_mem_exteriorPowerGe hm12 hy₀'
    · have hmul := mul_mem_exteriorPowerGe hm12 hy₂
      exact (iSup₂_le fun d hd ↦ le_iSup₂_of_le d (by omega) le_rfl :
        exteriorPowerGe R M (2 + 2) ≤ exteriorPowerGe R M 2) hmul
  induction s, hs using CliffordAlgebra.evenOdd_induction with
  | range_ι_pow v hv =>
    change v ∈ (LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] _)) ^ 0 at hv
    exact Submodule.mem_sup_left hv
  | add x y _ _ ihx ihy => exact add_mem ihx ihy
  | ι_mul_ι_mul m₁ m₂ x _ ih => exact h2 m₁ m₂ x ih

private lemma mem_exteriorPowerGe_two_of_mem_evenOdd_zero_of_augmentation_eq_zero
    {s : ExteriorAlgebra R M} (hs : s ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 0)
    (hb : exteriorAugmentation R M s = 0) : s ∈ exteriorPowerGe R M 2 := by
  rcases Submodule.mem_sup.mp (evenOdd_zero_le_sup_exteriorPowerGe_two hs) with
    ⟨s₀, hs₀, s₂, hs₂, rfl⟩
  have hs₂_aug : exteriorAugmentation R M s₂ = 0 := by
    have hle : exteriorPowerGe R M 2 ≤ LinearMap.ker (exteriorAugmentation R M).toLinearMap :=
      iSup₂_le fun d hd _ hx ↦ exteriorAugmentation_eq_zero_of_mem_exteriorPower_pos (by omega) hx
    exact hle hs₂
  have hs₀_aug : exteriorAugmentation R M s₀ = 0 := by
    rw [map_add, hs₂_aug, add_zero] at hb; exact hb
  have hs₀_zero : s₀ = 0 := by
    rw [eq_algebraMap_augmentation_of_mem_exteriorPower_zero hs₀, hs₀_aug, map_zero]
  rwa [hs₀_zero, zero_add]

private lemma pow_mul_pow_eq_zero_of_card_lt {κ : Type*} [Fintype κ] (b : Module.Basis κ R M)
    {i j : ℕ} {x y : ExteriorAlgebra R M}
    (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 0)
    (hbx : exteriorAugmentation R M x = 0)
    (hy : y ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 0)
    (hby : exteriorAugmentation R M y = 0)
    (hij : Fintype.card κ < 2 * (i + j)) : x ^ i * y ^ j = 0 := by
  have hmem := mul_mem_exteriorPowerGe
    (pow_mem_exteriorPowerGe
      (mem_exteriorPowerGe_two_of_mem_evenOdd_zero_of_augmentation_eq_zero hx hbx) i)
    (pow_mem_exteriorPowerGe
      (mem_exteriorPowerGe_two_of_mem_evenOdd_zero_of_augmentation_eq_zero hy hby) j)
  have hbot : exteriorPowerGe R M (i * 2 + j * 2) = ⊥ := by
    rw [exteriorPowerGe, eq_bot_iff]
    exact iSup₂_le fun d _ ↦ (ExteriorAlgebra.exteriorPower_eq_bot_of_card_lt b (by omega)).le
  rwa [hbot, Submodule.mem_bot] at hmem

/-- **Even nilpotency over an arbitrary commutative ring**: if `M` has a finite basis
`b : Module.Basis κ R M` and `s ∈ CliffordAlgebra.evenOdd 0 0` has zero augmentation, then
`s ^ n = 0` whenever `Fintype.card κ < 2 * n`. -/
theorem pow_eq_zero_of_mem_evenOdd_zero_of_augmentation_eq_zero {κ : Type*} [Fintype κ]
    (b : Module.Basis κ R M) {n : ℕ} {s : ExteriorAlgebra R M}
    (hs : s ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 0)
    (hb : exteriorAugmentation R M s = 0) (hn : Fintype.card κ < 2 * n) : s ^ n = 0 := by
  simpa using pow_mul_pow_eq_zero_of_card_lt b (i := n) (j := 0) hs hb hs hb (by omega)

/-- The soul of an even element `x ∈ CliffordAlgebra.evenOdd 0 0` satisfies
`(exteriorSoul x) ^ n = 0` whenever `Fintype.card κ < 2 * n`. -/
theorem exteriorSoul_pow_eq_zero_of_mem_evenOdd_zero {κ : Type*} [Fintype κ]
    (b : Module.Basis κ R M) {n : ℕ} {x : ExteriorAlgebra R M}
    (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 0)
    (hn : Fintype.card κ < 2 * n) : (exteriorSoul x) ^ n = 0 :=
  pow_eq_zero_of_mem_evenOdd_zero_of_augmentation_eq_zero b
    (exteriorSoul_mem_evenOdd_zero hx) (exteriorAugmentation_exteriorSoul x) hn

/-- Over any commutative ring `R` and finite free `R`-module `M`, every even element of
`ExteriorAlgebra R M` has nilpotent soul. -/
theorem isNilpotent_exteriorSoul_of_mem_evenOdd_zero [Module.Free R M] [Module.Finite R M]
    {x : ExteriorAlgebra R M} (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 0) :
    IsNilpotent (exteriorSoul x) := by
  let b := Module.Free.chooseBasis R M
  exact ⟨Fintype.card (Module.Free.ChooseBasisIndex R M) / 2 + 1,
    exteriorSoul_pow_eq_zero_of_mem_evenOdd_zero b hx (by omega)⟩

section TopIntegralIBP

variable {κ : Type*} [Fintype κ] [LinearOrder κ] (b : Module.Basis κ R M)

/-- Filtered sub-top vanishing of `b.topIntegral`: `b.topIntegral ω = 0` whenever
`ω ∈ exteriorDegLe R M m` with `m < Fintype.card κ`. -/
theorem topIntegral_eq_zero_of_mem_exteriorDegLe {m : ℕ} {ω : ExteriorAlgebra R M}
    (hω : ω ∈ exteriorDegLe R M m) (hm : m < Fintype.card κ) : b.topIntegral ω = 0 :=
  (by rw [exteriorDegLe_def]; exact iSup₂_le fun d hd _ hx ↦
    b.topIntegral_eq_zero_of_mem_exteriorPower_lt hx (lt_of_le_of_lt hd hm) :
    exteriorDegLe R M m ≤ LinearMap.ker b.topIntegral) hω

private lemma contractLeft_mul_local (φ : Module.Dual R M) (x y : ExteriorAlgebra R M) :
    CliffordAlgebra.contractLeft (Q := 0) φ (x * y) =
      CliffordAlgebra.contractLeft (Q := 0) φ x * y +
        CliffordAlgebra.involute (Q := 0) x * CliffordAlgebra.contractLeft (Q := 0) φ y := by
  induction x using ExteriorAlgebra.induction generalizing y with
  | algebraMap r =>
    have h0 : CliffordAlgebra.contractLeft (Q := 0) φ (algebraMap R (ExteriorAlgebra R M) r) = 0 :=
      (isSuperderivation_contractLeft φ).map_algebraMap r
    rw [h0, zero_mul, zero_add, AlgHom.commutes, ← Algebra.smul_def, map_smul, Algebra.smul_def]
  | ι m =>
    have hleib := (isSuperderivation_contractLeft φ).leibniz
      (CliffordAlgebra.ι_mem_evenOdd_one (0 : QuadraticForm R M) m) y
    simpa [CliffordAlgebra.involute_ι, neg_mul, sub_eq_add_neg] using hleib
  | mul u v ihu ihv =>
    rw [mul_assoc, ihu (v * y), ihv y, mul_add, ← mul_assoc, ← add_assoc, ihu v, add_mul,
      mul_assoc, map_mul, mul_assoc, mul_assoc]
  | add u v ihu ihv =>
    rw [add_mul, map_add, ihu y, ihv y, map_add, add_mul, map_add, add_mul]; abel

private lemma involute_eq_of_mem_evenOdd_zero_local {x : ExteriorAlgebra R M}
    (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 0) :
    CliffordAlgebra.involute (Q := 0) x = x := by
  induction x, hx using CliffordAlgebra.evenOdd_induction with
  | range_ι_pow v hv =>
    simp only [ZMod.val_zero, pow_zero, Submodule.one_eq_range] at hv
    obtain ⟨r, rfl⟩ := hv
    exact AlgHom.commutes _ r
  | add a b _ _ iha ihb => rw [map_add, iha, ihb]
  | ι_mul_ι_mul m₁ m₂ a _ iha =>
    rw [map_mul, map_mul, CliffordAlgebra.involute_ι, CliffordAlgebra.involute_ι,
      neg_mul_neg, iha]

private lemma involute_eq_of_mem_evenOdd_one_local {x : ExteriorAlgebra R M}
    (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 1) :
    CliffordAlgebra.involute (Q := 0) x = -x := by
  induction x, hx using CliffordAlgebra.evenOdd_induction with
  | range_ι_pow v hv =>
    simp only [ZMod.val_one, pow_one] at hv
    obtain ⟨m, rfl⟩ := hv
    exact CliffordAlgebra.involute_ι m
  | add a b _ _ iha ihb => rw [map_add, iha, ihb, neg_add]
  | ι_mul_ι_mul m₁ m₂ a _ iha =>
    rw [map_mul, map_mul, CliffordAlgebra.involute_ι, CliffordAlgebra.involute_ι,
      neg_mul_neg, iha, mul_neg]

/-- **Vanishing of total Berezin derivatives** over an arbitrary commutative ring `R`:
`b.topIntegral (contractLeft φ ω) = 0` for all `φ : Module.Dual R M` and `ω : ExteriorAlgebra R M`.
-/
@[simp, grind =] theorem topIntegral_contractLeft_eq_zero (φ : Module.Dual R M)
    (ω : ExteriorAlgebra R M) :
    b.topIntegral (CliffordAlgebra.contractLeft (Q := 0) φ ω) = 0 := by
  classical
  let d := DirectSum.decompose (fun n : ℕ ↦ ⋀[R]^n M) ω
  rw [show ω = ∑ n ∈ d.support, (d n : ExteriorAlgebra R M) by
      simpa [d] using (DirectSum.sum_support_decompose _ ω).symm, map_sum, map_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have hφ : ExteriorAlgebra.ι R φ ∈ ⋀[R]^1 (Module.Dual R M) := ι_mem_exteriorPower_one_local φ
  cases n with
  | zero =>
    rw [← ExteriorAlgebra.contractLeftAlgHom_ι_apply φ (d 0 : ExteriorAlgebra R M),
      ExteriorAlgebra.contractLeftAlgHom_eq_zero_of_lt hφ (d 0).2 Nat.zero_lt_one, map_zero]
  | succ m =>
    by_cases hm : m < Fintype.card κ
    · have hmem : CliffordAlgebra.contractLeft (Q := 0) φ (d (m + 1) : ExteriorAlgebra R M) ∈
          ⋀[R]^m M := by
        rw [← ExteriorAlgebra.contractLeftAlgHom_ι_apply φ]
        exact ExteriorAlgebra.contractLeftAlgHom_mem_exteriorPower hφ
          (by rw [Nat.add_comm]; exact (d (m + 1)).2)
      exact b.topIntegral_eq_zero_of_mem_exteriorPower_lt hmem hm
    · rw [show (d (m + 1) : ExteriorAlgebra R M) = 0 from (Submodule.mem_bot R).mp
          (ExteriorAlgebra.exteriorPower_eq_bot_of_card_lt b (d := m + 1) (by omega) ▸
            (d (m + 1)).2), map_zero, map_zero]

/-- **General Berezin integration by parts** over an arbitrary commutative ring `R`:
`b.topIntegral ((∂_φ x) * y) + b.topIntegral (involute(x) * (∂_φ y)) = 0`. -/
theorem topIntegral_contractLeft_mul_add (φ : Module.Dual R M)
    (x y : ExteriorAlgebra R M) :
    b.topIntegral (CliffordAlgebra.contractLeft (Q := 0) φ x * y) +
      b.topIntegral (CliffordAlgebra.involute (Q := 0) x *
        CliffordAlgebra.contractLeft (Q := 0) φ y) = 0 := by
  rw [← map_add, ← contractLeft_mul_local, topIntegral_contractLeft_eq_zero]

/-- Berezin integration by parts for an even first factor `x ∈ CliffordAlgebra.evenOdd 0 0`. -/
theorem topIntegral_contractLeft_mul_of_even (φ : Module.Dual R M) {x : ExteriorAlgebra R M}
    (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 0) (y : ExteriorAlgebra R M) :
    b.topIntegral (CliffordAlgebra.contractLeft (Q := 0) φ x * y) =
      -b.topIntegral (x * CliffordAlgebra.contractLeft (Q := 0) φ y) := by
  have h := topIntegral_contractLeft_mul_add b φ x y
  rw [involute_eq_of_mem_evenOdd_zero_local hx] at h; exact eq_neg_of_add_eq_zero_left h

/-- Berezin integration by parts for an odd first factor `x ∈ CliffordAlgebra.evenOdd 0 1`. -/
theorem topIntegral_contractLeft_mul_of_odd (φ : Module.Dual R M) {x : ExteriorAlgebra R M}
    (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 1) (y : ExteriorAlgebra R M) :
    b.topIntegral (CliffordAlgebra.contractLeft (Q := 0) φ x * y) =
      b.topIntegral (x * CliffordAlgebra.contractLeft (Q := 0) φ y) := by
  have h := topIntegral_contractLeft_mul_add b φ x y
  rw [involute_eq_of_mem_evenOdd_one_local hx, neg_mul, map_neg] at h
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h)

end TopIntegralIBP

end ExteriorAlgebraGeneral

/-! ### 2. Body-soul decomposition, degree filtration, and sharp even nilpotency on `Λ_{2K}` -/
section BodySoul

/-- Scalar body projection `ComplexGrassmannAlgebra K →ₐ[ℂ] ℂ`. -/
noncomputable def grassmannBody (K : ℕ) : ComplexGrassmannAlgebra K →ₐ[ℂ] ℂ :=
  exteriorAugmentation ℂ (Fin K ⊕ Fin K → ℂ)

/-- Definitional unfolding of `grassmannBody K`. -/
theorem grassmannBody_def (K : ℕ) :
    grassmannBody K = exteriorAugmentation ℂ (Fin K ⊕ Fin K → ℂ) := by rfl

/-- Every odd generator `θ_p` has zero scalar body. -/
@[simp, grind =] theorem grassmannBody_gen (K : ℕ) (p : Fin K) :
    grassmannBody K (grassmannGen K p) = 0 := by simp [grassmannBody_def, grassmannGen_def]

/-- Every conjugate odd generator `θ_p^*` has zero scalar body. -/
@[simp, grind =] theorem grassmannBody_conjGen (K : ℕ) (p : Fin K) :
    grassmannBody K (grassmannConjGen K p) = 0 := by
  simp [grassmannBody_def, grassmannConjGen_def]

/-- Nilpotent soul `x - algebraMap ℂ _ (grassmannBody K x)`. -/
noncomputable def grassmannSoul (K : ℕ) (x : ComplexGrassmannAlgebra K) :
    ComplexGrassmannAlgebra K := exteriorSoul x

/-- Definitional unfolding of `grassmannSoul K x`. -/
theorem grassmannSoul_def (K : ℕ) (x : ComplexGrassmannAlgebra K) :
    grassmannSoul K x = x - algebraMap ℂ (ComplexGrassmannAlgebra K) (grassmannBody K x) := by
  rfl

/-- Body-soul decomposition: `algebraMap (body x) + soul x = x`. -/
@[simp, grind =] theorem grassmannBody_add_soul (K : ℕ) (x : ComplexGrassmannAlgebra K) :
    algebraMap ℂ (ComplexGrassmannAlgebra K) (grassmannBody K x) + grassmannSoul K x = x :=
  exteriorAugmentation_add_exteriorSoul x

/-- The soul has zero scalar body. -/
@[simp, grind =] theorem grassmannBody_soul (K : ℕ) (x : ComplexGrassmannAlgebra K) :
    grassmannBody K (grassmannSoul K x) = 0 := exteriorAugmentation_exteriorSoul x

/-- Embedded scalars have zero soul. -/
@[simp, grind =] theorem grassmannSoul_algebraMap (K : ℕ) (z : ℂ) :
    grassmannSoul K (algebraMap ℂ (ComplexGrassmannAlgebra K) z) = 0 :=
  exteriorSoul_algebraMap z

/-- The soul of `0` is `0`. -/
@[simp, grind =] theorem grassmannSoul_zero (K : ℕ) :
    grassmannSoul K 0 = 0 := exteriorSoul_zero

/-- Additivity of `grassmannSoul`. -/
@[simp, grind =] theorem grassmannSoul_add (K : ℕ) (x y : ComplexGrassmannAlgebra K) :
    grassmannSoul K (x + y) = grassmannSoul K x + grassmannSoul K y := exteriorSoul_add x y

/-- Scalar homogeneity of `grassmannSoul`. -/
@[simp, grind =] theorem grassmannSoul_smul (K : ℕ) (z : ℂ) (x : ComplexGrassmannAlgebra K) :
    grassmannSoul K (z • x) = z • grassmannSoul K x := exteriorSoul_smul z x

/-- The soul of an even Grassmann element is even. -/
theorem grassmannSoul_mem_zero {K : ℕ} {x : ComplexGrassmannAlgebra K}
    (hx : x ∈ grassmannGrading K 0) : grassmannSoul K x ∈ grassmannGrading K 0 :=
  exteriorSoul_mem_evenOdd_zero hx

/-- Subspace of Grassmann elements of exterior degree at most `m`. -/
noncomputable def grassmannDegLe (K m : ℕ) : Submodule ℂ (ComplexGrassmannAlgebra K) :=
  exteriorDegLe ℂ (Fin K ⊕ Fin K → ℂ) m

/-- Definitional unfolding of `grassmannDegLe K m`. -/
theorem grassmannDegLe_def (K m : ℕ) :
    grassmannDegLe K m = ⨆ (d : ℕ) (_ : d ≤ m), ⋀[ℂ]^d (Fin K ⊕ Fin K → ℂ) := by rfl

/-- Homogeneous elements of degree `d ≤ m` lie in `grassmannDegLe K m`. -/
theorem mem_grassmannDegLe_of_mem_exteriorPower {K d m : ℕ} {x : ComplexGrassmannAlgebra K}
    (hx : x ∈ ⋀[ℂ]^d (Fin K ⊕ Fin K → ℂ)) (hdm : d ≤ m) : x ∈ grassmannDegLe K m :=
  mem_exteriorDegLe_of_mem_exteriorPower hx hdm

/-- Monotonicity of `grassmannDegLe K`. -/
theorem grassmannDegLe_mono {K m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    grassmannDegLe K m₁ ≤ grassmannDegLe K m₂ := exteriorDegLe_mono h

/-- Embedded scalars lie in `grassmannDegLe K 0`. -/
theorem algebraMap_mem_grassmannDegLe_zero (K : ℕ) (z : ℂ) : algebraMap ℂ
    (ComplexGrassmannAlgebra K) z ∈ grassmannDegLe K 0 :=
  algebraMap_mem_exteriorDegLe_zero z

/-- Multiplication adds degree bounds in `grassmannDegLe`. -/
theorem mul_mem_grassmannDegLe {K m₁ m₂ : ℕ} {x y : ComplexGrassmannAlgebra K}
    (hx : x ∈ grassmannDegLe K m₁) (hy : y ∈ grassmannDegLe K m₂) :
    x * y ∈ grassmannDegLe K (m₁ + m₂) := mul_mem_exteriorDegLe hx hy

/-- Powers scale degree bounds in `grassmannDegLe`. -/
theorem pow_mem_grassmannDegLe {K m : ℕ} {x : ComplexGrassmannAlgebra K}
    (hx : x ∈ grassmannDegLe K m) (n : ℕ) : x ^ n ∈ grassmannDegLe K (n * m) :=
  pow_mem_exteriorDegLe hx n

private lemma pow_mul_pow_eq_zero_of_add_gt {K i j : ℕ} {x y : ComplexGrassmannAlgebra K}
    (hx : x ∈ grassmannGrading K 0) (hbx : grassmannBody K x = 0)
    (hy : y ∈ grassmannGrading K 0) (hby : grassmannBody K y = 0)
    (hij : K < i + j) : x ^ i * y ^ j = 0 :=
  pow_mul_pow_eq_zero_of_card_lt (Pi.basisFun ℂ (Fin K ⊕ Fin K)) hx hbx hy hby
    (by simp [two_mul]; omega)

/-- **Sharp even soul nilpotency**: every even element `s ∈ grassmannGrading K 0` with zero
scalar body satisfies `s ^ (K + 1) = 0`. -/
theorem pow_succ_eq_zero_of_mem_zero_of_body_eq_zero {K : ℕ}
    {s : ComplexGrassmannAlgebra K} (hs : s ∈ grassmannGrading K 0)
    (hb : grassmannBody K s = 0) : s ^ (K + 1) = 0 :=
  pow_eq_zero_of_mem_evenOdd_zero_of_augmentation_eq_zero (Pi.basisFun ℂ (Fin K ⊕ Fin K))
    hs hb (by simp [two_mul]; omega)

/-- The soul of `x ∈ grassmannGrading K 0` satisfies `(grassmannSoul K x) ^ (K + 1) = 0`. -/
theorem grassmannSoul_pow_succ_eq_zero {K : ℕ} {x : ComplexGrassmannAlgebra K}
    (hx : x ∈ grassmannGrading K 0) : (grassmannSoul K x) ^ (K + 1) = 0 :=
  pow_succ_eq_zero_of_mem_zero_of_body_eq_zero
    (grassmannSoul_mem_zero hx) (grassmannBody_soul K x)

/-- Every even element `x ∈ grassmannGrading K 0` has nilpotent soul. -/
theorem isNilpotent_soul_of_mem_zero {K : ℕ} {x : ComplexGrassmannAlgebra K}
    (hx : x ∈ grassmannGrading K 0) : IsNilpotent (grassmannSoul K x) :=
  ⟨K + 1, grassmannSoul_pow_succ_eq_zero hx⟩

end BodySoul

/-! ### 3. Grassmann truncated and full even exponentials -/
section GrassmannExp

/-- Finite truncated exponential `∑_{k=0}^K (k!)⁻¹ • x^k` on `ComplexGrassmannAlgebra K`. -/
noncomputable def grassmannExp (K : ℕ) (x : ComplexGrassmannAlgebra K) :
    ComplexGrassmannAlgebra K := ∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹) • x ^ k

/-- Definitional unfolding of `grassmannExp K x`. -/
theorem grassmannExp_def (K : ℕ) (x : ComplexGrassmannAlgebra K) :
    grassmannExp K x = ∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹) • x ^ k := by rfl

/-- `grassmannExp K 0 = 1`. -/
@[simp, grind =] theorem grassmannExp_zero (K : ℕ) : grassmannExp K 0 = 1 := by
  rw [grassmannExp_def, Finset.sum_eq_single 0] <;> simp +contextual [zero_pow]

/-- `grassmannExp K x` is even whenever `x` is even. -/
theorem grassmannExp_mem_zero {K : ℕ} {x : ComplexGrassmannAlgebra K}
    (hx : x ∈ grassmannGrading K 0) : grassmannExp K x ∈ grassmannGrading K 0 := by
  rw [grassmannExp_def]; refine Submodule.sum_mem _ fun k hk ↦ ?_; clear hk
  refine Submodule.smul_mem _ _ ?_; induction k with
  | zero => simpa using SetLike.one_mem_graded (grassmannGrading K)
  | succ k ih => rw [pow_succ]; simpa using SetLike.mul_mem_graded ih hx

/-- Full even exponential `Complex.exp (body x) • grassmannExp K (soul x)`. -/
noncomputable def grassmannEvenExp (K : ℕ) (x : ComplexGrassmannAlgebra K) :
    ComplexGrassmannAlgebra K :=
  Complex.exp (grassmannBody K x) • grassmannExp K (grassmannSoul K x)

/-- Definitional unfolding of `grassmannEvenExp K x`. -/
theorem grassmannEvenExp_def (K : ℕ) (x : ComplexGrassmannAlgebra K) : grassmannEvenExp K x =
    Complex.exp (grassmannBody K x) • grassmannExp K (grassmannSoul K x) := by rfl

/-- `grassmannEvenExp K 0 = 1`. -/
@[simp, grind =] theorem grassmannEvenExp_zero (K : ℕ) :
    grassmannEvenExp K 0 = 1 := by simp [grassmannEvenExp_def]

/-- On embedded scalars, `grassmannEvenExp` agrees with `Complex.exp`. -/
@[simp, grind =] theorem grassmannEvenExp_algebraMap (K : ℕ) (z : ℂ) :
    grassmannEvenExp K (algebraMap ℂ (ComplexGrassmannAlgebra K) z) =
      algebraMap ℂ (ComplexGrassmannAlgebra K) (Complex.exp z) := by
  rw [grassmannEvenExp_def, grassmannSoul_algebraMap, grassmannExp_zero,
    show grassmannBody K (algebraMap ℂ (ComplexGrassmannAlgebra K) z) = z from
      AlgHom.commutes (grassmannBody K) z, Algebra.algebraMap_eq_smul_one]

/-- `grassmannEvenExp K x` is even whenever `x` is even. -/
theorem grassmannEvenExp_mem_zero {K : ℕ} {x : ComplexGrassmannAlgebra K}
    (hx : x ∈ grassmannGrading K 0) : grassmannEvenExp K x ∈ grassmannGrading K 0 :=
  Submodule.smul_mem _ _ (grassmannExp_mem_zero (grassmannSoul_mem_zero hx))

private lemma cauchy_trunc_mul {R : Type*} [Ring R] (K : ℕ) (f g : ℕ → R)
    (hvan : ∀ i j, K < i + j → f i * g j = 0) :
    (∑ i ∈ Finset.range (K + 1), f i) * (∑ j ∈ Finset.range (K + 1), g j) =
      ∑ n ∈ Finset.range (K + 1), ∑ i ∈ Finset.range (n + 1), f i * g (n - i) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product',
    show ∑ p ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1), f p.1 * g p.2 =
      ∑ p ∈ (Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter (fun p ↦ p.1 + p.2 ≤ K),
        f p.1 * g p.2 from (Finset.sum_filter_of_ne fun p _ hne ↦ by
      by_contra hlt; exact hne (hvan p.1 p.2 (Nat.lt_of_not_ge hlt))).symm, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ (⟨p.1 + p.2, p.1⟩ : Σ _ : ℕ, ℕ)) (fun q ↦ (q.2, q.1 - q.2))
    (fun _ hp ↦ by simp at hp ⊢; omega) (fun _ hq ↦ by simp at hq ⊢; omega)
    (fun _ _ ↦ by simp) (fun _ hq ↦ by
      simp at hq; exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)) (fun _ _ ↦ by simp)

private lemma inv_factorial_mul_choose (n i : ℕ) (hi : i ≤ n) :
    ((n.factorial : ℂ)⁻¹) * (n.choose i : ℂ) =
      ((i.factorial : ℂ)⁻¹) * (((n - i).factorial : ℂ)⁻¹) := by
  have hcast : (n.choose i : ℂ) * ((i.factorial : ℂ) * ((n - i).factorial : ℂ)) =
      (n.factorial : ℂ) := by exact_mod_cast (by
    rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hi :
    n.choose i * (i.factorial * (n - i).factorial) = n.factorial)
  field_simp [show (n.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero n,
    show (i.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero i,
    show ((n - i).factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero (n - i)]
  linear_combination hcast

/-- Addition law for the truncated Grassmann exponential on even nilpotent elements. -/
theorem grassmannExp_add {K : ℕ} {x y : ComplexGrassmannAlgebra K}
    (hx : x ∈ grassmannGrading K 0) (hbx : grassmannBody K x = 0)
    (hy : y ∈ grassmannGrading K 0) (hby : grassmannBody K y = 0) :
    grassmannExp K (x + y) = grassmannExp K x * grassmannExp K y := by
  rw [grassmannExp_def, grassmannExp_def, grassmannExp_def, cauchy_trunc_mul K]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [(commute_of_mem_zero hx y).add_pow,
      Finset.smul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show x ^ i * y ^ (n - i) * (n.choose i : ComplexGrassmannAlgebra K) =
        (n.choose i : ℂ) • (x ^ i * y ^ (n - i)) by
      rw [← map_natCast (algebraMap ℂ (ComplexGrassmannAlgebra K)), ← Algebra.commutes,
        ← Algebra.smul_def], smul_smul, inv_factorial_mul_choose n i hin, smul_mul_smul_comm]
  · intro i j hij
    rw [smul_mul_smul_comm, pow_mul_pow_eq_zero_of_add_gt hx hbx hy hby hij, smul_zero]

/-- Addition law for the full even Grassmann exponential on `grassmannGrading K 0`. -/
theorem grassmannEvenExp_add {K : ℕ} {x y : ComplexGrassmannAlgebra K}
    (hx : x ∈ grassmannGrading K 0) (hy : y ∈ grassmannGrading K 0) :
    grassmannEvenExp K (x + y) = grassmannEvenExp K x * grassmannEvenExp K y := by
  rw [grassmannEvenExp_def, grassmannEvenExp_def, grassmannEvenExp_def, map_add, Complex.exp_add,
    grassmannSoul_add, grassmannExp_add (grassmannSoul_mem_zero hx) (grassmannBody_soul K x)
      (grassmannSoul_mem_zero hy) (grassmannBody_soul K y), smul_mul_smul_comm]

end GrassmannExp

/-! ### 4. Canonical Berezin integral, integration by parts, and Gaussian Berezin integral -/
section BerezinIntegral

/-- Canonical interleaving equivalence `Fin (2 * K) ≃ Fin K ⊕ Fin K` sending `2p ↦ inr p`
(`θ_p^*`) and `2p + 1 ↦ inl p` (`θ_p`). -/
def grassmannBasisEquiv (K : ℕ) : Fin (2 * K) ≃ Fin K ⊕ Fin K where
  toFun i := if i.val % 2 = 0 then Sum.inr ⟨i.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    else Sum.inl ⟨i.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
  invFun | Sum.inr p => ⟨2 * p.val, by omega⟩ | Sum.inl p => ⟨2 * p.val + 1, by omega⟩
  left_inv i := by ext; dsimp; split_ifs <;> dsimp <;> omega
  right_inv
  | Sum.inl p => by
    simp only [show (2 * p.val + 1) % 2 ≠ 0 by omega, ↓reduceIte]; congr 1; ext; dsimp; omega
  | Sum.inr p => by
    simp only [show (2 * p.val) % 2 = 0 by omega, ↓reduceIte]; congr 1; ext; dsimp; omega

/-- Canonical ordered basis `(e_{inr 0}, e_{inl 0}, …, e_{inr (K-1)}, e_{inl (K-1)})` of
`Fin K ⊕ Fin K → ℂ` corresponding to `(θ_0^*, θ_0, …, θ_{K-1}^*, θ_{K-1})`. -/
noncomputable def grassmannBasis (K : ℕ) : Module.Basis (Fin (2 * K)) ℂ (Fin K ⊕ Fin K → ℂ) :=
  (Pi.basisFun ℂ (Fin K ⊕ Fin K)).reindex (grassmannBasisEquiv K).symm

/-- Definitional unfolding of `grassmannBasis K`. -/
theorem grassmannBasis_def (K : ℕ) : grassmannBasis K =
    (Pi.basisFun ℂ (Fin K ⊕ Fin K)).reindex (grassmannBasisEquiv K).symm := by rfl

/-- Even basis index `2p` maps under `ExteriorAlgebra.ι ℂ` to `grassmannConjGen K p`. -/
@[simp, grind =] theorem ι_grassmannBasis_even (K : ℕ) (p : Fin K) :
    ExteriorAlgebra.ι ℂ (grassmannBasis K ⟨2 * p.val, by omega⟩) = grassmannConjGen K p := by
  rw [grassmannBasis_def, Module.Basis.reindex_apply, Equiv.symm_symm, grassmannConjGen_def,
    show grassmannBasisEquiv K ⟨2 * p.val, by omega⟩ = Sum.inr p by
      simp only [grassmannBasisEquiv, Equiv.coe_fn_mk, show (2 * p.val) % 2 = 0 by omega,
        ↓reduceIte]; congr 1; ext; dsimp; omega, Pi.basisFun_apply]

/-- Odd basis index `2p + 1` maps under `ExteriorAlgebra.ι ℂ` to `grassmannGen K p`. -/
@[simp, grind =] theorem ι_grassmannBasis_odd (K : ℕ) (p : Fin K) :
    ExteriorAlgebra.ι ℂ (grassmannBasis K ⟨2 * p.val + 1, by omega⟩) = grassmannGen K p := by
  rw [grassmannBasis_def, Module.Basis.reindex_apply, Equiv.symm_symm, grassmannGen_def,
    show grassmannBasisEquiv K ⟨2 * p.val + 1, by omega⟩ = Sum.inl p by
      simp only [grassmannBasisEquiv, Equiv.coe_fn_mk,
        show (2 * p.val + 1) % 2 ≠ 0 by omega, ↓reduceIte]; congr 1; ext; dsimp; omega,
    Pi.basisFun_apply]

/-- Canonical `ℂ`-linear Berezin integral `ComplexGrassmannAlgebra K →ₗ[ℂ] ℂ`, defined as
`(grassmannBasis K).topIntegral` and normalized so
`berezinIntegral K (List.ofFn fun p ↦ θ_p^* * θ_p).prod = 1`. -/
noncomputable def berezinIntegral (K : ℕ) : ComplexGrassmannAlgebra K →ₗ[ℂ] ℂ :=
  (grassmannBasis K).topIntegral

/-- Definitional unfolding of `berezinIntegral K`. -/
theorem berezinIntegral_def (K : ℕ) :
    berezinIntegral K = (grassmannBasis K).topIntegral := by rfl

/-- Pointwise evaluation of `berezinIntegral K`. -/
theorem berezinIntegral_apply (K : ℕ) (ω : ComplexGrassmannAlgebra K) :
    berezinIntegral K ω = (grassmannBasis K).topIntegral ω := by rfl

private lemma list_ofFn_two_mul_prod {M : Type*} [Monoid M] :
    ∀ (n : ℕ) (f : Fin (2 * n) → M), (List.ofFn f).prod =
      (List.ofFn fun p : Fin n ↦ f ⟨2 * p.val, by omega⟩ * f ⟨2 * p.val + 1, by omega⟩).prod
  | 0, _ => by simp
  | n + 1, f => by
    have ha : (List.ofFn f).prod =
        (List.ofFn fun i : Fin (2 * n + 1) ↦ f i.castSucc).prod * f (Fin.last _) := by
      rw [List.ofFn_succ', List.prod_concat]; rfl
    rw [ha, show (List.ofFn fun i : Fin (2 * n + 1) ↦ f i.castSucc).prod =
        (List.ofFn fun i : Fin (2 * n) ↦ f i.castSucc.castSucc).prod *
          f (Fin.last (2 * n)).castSucc by rw [List.ofFn_succ', List.prod_concat],
      mul_assoc, list_ofFn_two_mul_prod n _, List.ofFn_succ', List.prod_concat]; rfl

private lemma fin_orderEmb_univ_eq {n : ℕ} (e : Fin n ↪o Fin n) (i : Fin n) : e i = i := by
  have hle : ∀ j : Fin n, j.val ≤ (e j).val := fun j ↦ e.strictMono.id_le j
  have hge : ∀ k : ℕ, ∀ j : Fin n, n - 1 - j.val = k → (e j).val ≤ j.val := by
    intro k; induction k with
    | zero => intro j hj; omega
    | succ k ih =>
      intro j hj
      have hj1 : j.val + 1 < n := by omega
      have hlt : (e j).val < (e ⟨j.val + 1, hj1⟩).val :=
        e.strictMono (show j < ⟨j.val + 1, hj1⟩ from Nat.lt_succ_self j.val)
      have hnext : (e ⟨j.val + 1, hj1⟩).val ≤ j.val + 1 := ih ⟨j.val + 1, hj1⟩ (by dsimp; omega)
      omega
  exact Fin.ext (le_antisymm (hge (n - 1 - i.val) i rfl) (hle i))

private lemma grassmannBasis_top_eq_prod (K : ℕ) :
    (grassmannBasis K).ExteriorAlgebra Finset.univ =
      (List.ofFn fun p : Fin K ↦ grassmannConjGen K p * grassmannGen K p).prod := by
  rw [ExteriorAlgebra.basis_apply]
  dsimp only [ExteriorAlgebra.ιMulti_family]
  rw [ExteriorAlgebra.ιMulti_apply]
  rw [← show (List.ofFn fun i : Fin (2 * K) ↦ ExteriorAlgebra.ι ℂ (grassmannBasis K i)).prod =
      (List.ofFn fun p : Fin K ↦ grassmannConjGen K p * grassmannGen K p).prod by
    rw [list_ofFn_two_mul_prod K]
    congr 1; refine List.ofFn_inj.mpr (funext fun p ↦ ?_)
    rw [ι_grassmannBasis_even, ι_grassmannBasis_odd]]
  have hcard : (Finset.univ : Finset (Fin (2 * K))).card = 2 * K := by simp
  let emb := Set.powersetCard.ofFinEmbEquiv.symm
    (Set.powersetCard.prodEquiv.symm (Finset.univ : Finset (Fin (2 * K)))).snd
  let e : Fin (2 * K) ↪o Fin (2 * K) := (Fin.castOrderIso hcard.symm).toOrderEmbedding.trans emb
  congr 1; apply List.ext_getElem (by simp [hcard])
  intro n h1 h2
  simp only [List.getElem_ofFn, Function.comp_apply]
  congr 2
  exact fin_orderEmb_univ_eq e ⟨n, by simpa using h2⟩

/-- Evaluation of `berezinIntegral K` on the ordered product `∏ p, θ_p^* * θ_p`. -/
@[simp, grind =] theorem berezinIntegral_prod_conjGen_mul_gen (K : ℕ) :
    berezinIntegral K (List.ofFn fun p : Fin K ↦ grassmannConjGen K p * grassmannGen K p).prod =
      1 := by
  rw [← grassmannBasis_top_eq_prod K, berezinIntegral_apply, Module.Basis.topIntegral_basis_univ]

/-- `berezinIntegral K` vanishes on homogeneous exterior powers `⋀[ℂ]^d` with `d ≠ 2 * K`. -/
theorem berezinIntegral_eq_zero_of_mem_exteriorPower_ne {K d : ℕ} {ω : ComplexGrassmannAlgebra K}
    (hω : ω ∈ ⋀[ℂ]^d (Fin K ⊕ Fin K → ℂ)) (hd : d ≠ 2 * K) : berezinIntegral K ω = 0 :=
  (grassmannBasis K).topIntegral_eq_zero_of_mem_exteriorPower_ne hω (by simpa using hd)

/-- Sub-top vanishing: `berezinIntegral K ω = 0` whenever `ω ∈ ⋀[ℂ]^d` with `d < 2 * K`. -/
theorem berezinIntegral_eq_zero_of_mem_exteriorPower_lt {K d : ℕ} {ω : ComplexGrassmannAlgebra K}
    (hω : ω ∈ ⋀[ℂ]^d (Fin K ⊕ Fin K → ℂ)) (hd : d < 2 * K) : berezinIntegral K ω = 0 :=
  berezinIntegral_eq_zero_of_mem_exteriorPower_ne hω (ne_of_lt hd)

/-- Filtered sub-top vanishing: `berezinIntegral K ω = 0` for `ω ∈ grassmannDegLe K m` with
`m < 2 * K`. -/
theorem berezinIntegral_eq_zero_of_mem_grassmannDegLe {K m : ℕ}
    {ω : ComplexGrassmannAlgebra K} (hω : ω ∈ grassmannDegLe K m) (hm : m < 2 * K) :
    berezinIntegral K ω = 0 :=
  topIntegral_eq_zero_of_mem_exteriorDegLe (grassmannBasis K) hω (by simpa using hm)

/-- **Determinant change of variables for Berezin integration**:
`berezinIntegral K (ExteriorAlgebra.map f ω) = det f * berezinIntegral K ω`. -/
@[simp, grind =] theorem berezinIntegral_map (K : ℕ)
    (f : Module.End ℂ (Fin K ⊕ Fin K → ℂ)) (ω : ComplexGrassmannAlgebra K) :
    berezinIntegral K (ExteriorAlgebra.map f ω) = LinearMap.det f * berezinIntegral K ω :=
  (grassmannBasis K).topIntegral_map f ω

/-- **Vanishing of total Berezin derivatives**: `∫ ∂_φ ω = 0` for all `φ, ω`. -/
@[simp, grind =] theorem berezinIntegral_contractLeft_eq_zero (K : ℕ)
    (φ : Module.Dual ℂ (Fin K ⊕ Fin K → ℂ)) (ω : ComplexGrassmannAlgebra K) :
    berezinIntegral K (CliffordAlgebra.contractLeft (Q := 0) φ ω) = 0 :=
  topIntegral_contractLeft_eq_zero (grassmannBasis K) φ ω

/-- **Berezin integration by parts**: `∫ (∂_φ x) y + ∫ involute(x) (∂_φ y) = 0`. -/
theorem berezinIntegral_contractLeft_mul_add (K : ℕ)
    (φ : Module.Dual ℂ (Fin K ⊕ Fin K → ℂ)) (x y : ComplexGrassmannAlgebra K) :
    berezinIntegral K (CliffordAlgebra.contractLeft (Q := 0) φ x * y) +
      berezinIntegral K (CliffordAlgebra.involute (Q := 0) x *
        CliffordAlgebra.contractLeft (Q := 0) φ y) = 0 :=
  topIntegral_contractLeft_mul_add (grassmannBasis K) φ x y

/-- Berezin integration by parts for an even first factor `x ∈ grassmannGrading K 0`. -/
theorem berezinIntegral_contractLeft_mul_of_even {K : ℕ}
    (φ : Module.Dual ℂ (Fin K ⊕ Fin K → ℂ)) {x : ComplexGrassmannAlgebra K}
    (hx : x ∈ grassmannGrading K 0) (y : ComplexGrassmannAlgebra K) :
    berezinIntegral K (CliffordAlgebra.contractLeft (Q := 0) φ x * y) =
      -berezinIntegral K (x * CliffordAlgebra.contractLeft (Q := 0) φ y) :=
  topIntegral_contractLeft_mul_of_even (grassmannBasis K) φ hx y

/-- Berezin integration by parts for an odd first factor `x ∈ grassmannGrading K 1`. -/
theorem berezinIntegral_contractLeft_mul_of_odd {K : ℕ}
    (φ : Module.Dual ℂ (Fin K ⊕ Fin K → ℂ)) {x : ComplexGrassmannAlgebra K}
    (hx : x ∈ grassmannGrading K 1) (y : ComplexGrassmannAlgebra K) :
    berezinIntegral K (CliffordAlgebra.contractLeft (Q := 0) φ x * y) =
      berezinIntegral K (x * CliffordAlgebra.contractLeft (Q := 0) φ y) :=
  topIntegral_contractLeft_mul_of_odd (grassmannBasis K) φ hx y

private lemma oddPair_mem_zero (K : ℕ) (p : Fin K) :
    grassmannConjGen K p * grassmannGen K p ∈ grassmannGrading K 0 := by
  simpa using odd_mul_odd_mem_zero (grassmannConjGen_mem_one K p) (grassmannGen_mem_one K p)

private lemma oddPair_sq (K : ℕ) (p : Fin K) :
    (grassmannConjGen K p * grassmannGen K p) ^ 2 = 0 := by
  rw [sq, mul_assoc, ← mul_assoc (grassmannGen K p), grassmannGen_mul_grassmannConjGen K p p,
    neg_mul, mul_neg, mul_assoc, ← sq, grassmannGen_sq, mul_zero, mul_zero, neg_zero]

private lemma sum_sq_zero_comm_pow_succ_eq_zero {R : Type*} [Ring R] {ι : Type*}
    (u : ι → R) (hcomm : ∀ i j, Commute (u i) (u j)) (hsq : ∀ i, u i ^ 2 = 0) :
    ∀ s : Finset ι, (∑ i ∈ s, u i) ^ (s.card + 1) = 0 := by
  classical intro s; induction s using Finset.induction with | empty => simp | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      (Commute.sum_right _ _ _ fun i _ ↦ hcomm a i).add_pow]
    refine Finset.sum_eq_zero fun k _ ↦ ?_; rcases k with _ | _ | k
    · simp [pow_succ, ih]
    · simp [ih]
    · rw [show k + 1 + 1 = 2 + k by omega, pow_add, hsq a, zero_mul, zero_mul, zero_mul]

private lemma sum_sq_zero_comm_pow_list {R : Type*} [Ring R] :
    ∀ (n : ℕ) (u : Fin n → R), (∀ i j, Commute (u i) (u j)) → (∀ i, u i ^ 2 = 0) →
      (∑ p : Fin n, u p) ^ n = (n.factorial : ℕ) • (List.ofFn u).prod
  | 0, _, _, _ => by simp
  | n + 1, u, hcomm, hsq => by
    rw [Fin.sum_univ_castSucc, List.ofFn_succ', List.prod_concat]
    have ih := sum_sq_zero_comm_pow_list n (fun p ↦ u p.castSucc) (fun _ _ ↦ hcomm _ _)
      (fun _ ↦ hsq _)
    rw [(Commute.sum_left _ _ _ fun _ _ ↦ hcomm _ _).add_pow, Finset.sum_eq_single n]
    · simp only [Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right, ih,
        Nat.factorial_succ, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      simpa [mul_assoc] using (Nat.cast_commute (n + 1) ((n.factorial : R) *
        (List.ofFn fun p : Fin n ↦ u p.castSucc).prod * u (Fin.last n))).eq.symm
    · intro k hk _; by_cases hkn1 : k = n + 1
      · subst hkn1; have h0 := sum_sq_zero_comm_pow_succ_eq_zero (fun p : Fin n ↦ u p.castSucc)
          (fun _ _ ↦ hcomm _ _) (fun _ ↦ hsq _) Finset.univ
        simp only [Finset.card_univ, Fintype.card_fin] at h0; rw [h0, zero_mul, zero_mul]
      · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (by
          have := Finset.mem_range.mp hk; omega : 2 ≤ n + 1 - k)
        rw [hr, pow_add, hsq (Fin.last n), mul_zero, mul_zero, zero_mul]
    · simp

/-- Sharp power formula `(∑ p, θ_p^* * θ_p) ^ K = K! • ∏ p, θ_p^* * θ_p`. -/
theorem sum_conjGen_mul_gen_pow (K : ℕ) :
    (∑ p : Fin K, grassmannConjGen K p * grassmannGen K p) ^ K = (K.factorial : ℂ) •
      (List.ofFn fun p : Fin K ↦ grassmannConjGen K p * grassmannGen K p).prod := by
  simpa [← Nat.cast_smul_eq_nsmul ℂ] using sum_sq_zero_comm_pow_list K
    (fun p ↦ grassmannConjGen K p * grassmannGen K p)
    (fun i _ ↦ commute_of_mem_zero (oddPair_mem_zero K i) _) (oddPair_sq K)

/-- **Sharpness of even nilpotency**: `(∑ p, θ_p^* * θ_p) ^ K ≠ 0` for every `K : ℕ`. -/
theorem grassmann_oddPairs_pow_ne_zero (K : ℕ) :
    (∑ p : Fin K, grassmannConjGen K p * grassmannGen K p) ^ K ≠ 0 := by
  intro h0; have hbi := congrArg (berezinIntegral K) h0
  rw [sum_conjGen_mul_gen_pow K, map_smul, berezinIntegral_prod_conjGen_mul_gen,
    map_zero, smul_eq_mul, mul_one] at hbi
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K) hbi

/-- Berezin integral of the exponential of the standard odd-pair sum:
`∫ exp(∑ p, θ_p^* * θ_p) = 1`. -/
theorem berezinIntegral_exp_oddPairs (K : ℕ) :
    berezinIntegral K (grassmannExp K (∑ p : Fin K, grassmannConjGen K p * grassmannGen K p)) =
      1 := by
  rw [grassmannExp_def, map_sum, Finset.sum_eq_single K]
  · rw [map_smul, sum_conjGen_mul_gen_pow K, map_smul, berezinIntegral_prod_conjGen_mul_gen,
      smul_eq_mul, smul_eq_mul, mul_one,
      inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero K)]
  · intro k hk _; have := Finset.mem_range.mp hk
    have hmem : (∑ p : Fin K, grassmannConjGen K p * grassmannGen K p) ^ k ∈
        grassmannDegLe K (k * 2) := pow_mem_grassmannDegLe (Submodule.sum_mem _ fun p _ ↦
      mem_grassmannDegLe_of_mem_exteriorPower (by
        rw [grassmannConjGen_def, grassmannGen_def]
        simpa using SetLike.mul_mem_graded (ι_mem_exteriorPower_one_local _)
          (ι_mem_exteriorPower_one_local _)) (le_refl 2)) k
    rw [map_smul, berezinIntegral_eq_zero_of_mem_grassmannDegLe hmem (by omega), smul_zero]
  · simp

private noncomputable def grassmannQuadMap (K : ℕ) (A : Matrix (Fin K) (Fin K) ℂ) :
    Module.End ℂ (Fin K ⊕ Fin K → ℂ) :=
  (LinearMap.toMatrix (Pi.basisFun ℂ (Fin K ⊕ Fin K)) (Pi.basisFun ℂ (Fin K ⊕ Fin K))).symm
    (Matrix.fromBlocks Aᵀ 0 0 1)

/-- **Gaussian Berezin integral**: for any `K × K` complex matrix `A`,
`berezinIntegral K (grassmannExp K (∑ p, ∑ q, A p q • (θ_p^* * θ_q))) = det A`. -/
theorem berezinIntegral_exp_quadratic (K : ℕ) (A : Matrix (Fin K) (Fin K) ℂ) :
    berezinIntegral K (grassmannExp K
        (∑ p : Fin K, ∑ q : Fin K, A p q • (grassmannConjGen K p * grassmannGen K q))) =
      A.det := by
  have hinl (p : Fin K) : grassmannQuadMap K A (Pi.single (Sum.inl p) (1 : ℂ)) =
      ∑ q : Fin K, A p q • Pi.single (Sum.inl q) (1 : ℂ) := by
    rw [← Pi.basisFun_apply ℂ _ (Sum.inl p), grassmannQuadMap, LinearMap.toMatrix_symm,
      Matrix.toLin_self]; simp [Fintype.sum_sum_type, Pi.basisFun_apply]
  have hinr (p : Fin K) : grassmannQuadMap K A (Pi.single (Sum.inr p) (1 : ℂ)) =
      Pi.single (Sum.inr p) (1 : ℂ) := by
    rw [← Pi.basisFun_apply ℂ _ (Sum.inr p), grassmannQuadMap, LinearMap.toMatrix_symm,
      Matrix.toLin_self]; simp [Fintype.sum_sum_type, Pi.basisFun_apply, Matrix.one_apply]
  have hdet : LinearMap.det (grassmannQuadMap K A) = A.det := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℂ _), grassmannQuadMap,
      LinearEquiv.apply_symm_apply, Matrix.det_fromBlocks_zero₁₂, Matrix.det_transpose,
      Matrix.det_one, mul_one]
  have hmap : ExteriorAlgebra.map (grassmannQuadMap K A)
      (∑ p : Fin K, grassmannConjGen K p * grassmannGen K p) =
      ∑ p : Fin K, ∑ q : Fin K, A p q • (grassmannConjGen K p * grassmannGen K q) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_mul, grassmannConjGen_def, grassmannGen_def, ExteriorAlgebra.map_apply_ι,
      ExteriorAlgebra.map_apply_ι, hinr, hinl, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [map_smul, mul_smul_comm]; rfl
  have hexp : ExteriorAlgebra.map (grassmannQuadMap K A)
      (grassmannExp K (∑ p : Fin K, grassmannConjGen K p * grassmannGen K p)) = grassmannExp K
        (∑ p : Fin K, ∑ q : Fin K, A p q • (grassmannConjGen K p * grassmannGen K q)) := by
    rw [grassmannExp_def, grassmannExp_def, map_sum, ← hmap]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, map_pow]
  rw [← hexp, berezinIntegral_map, hdet, berezinIntegral_exp_oddPairs, mul_one]

/-- **Scaled Gaussian Berezin integral**: for any scalar `z : ℂ` and `K × K` complex matrix `A`,
`berezinIntegral K (grassmannExp K (z • ∑ p, ∑ q, A p q • (θ_p^* * θ_q))) = z ^ K * det A`. -/
theorem berezinIntegral_exp_quadratic_smul (K : ℕ) (z : ℂ) (A : Matrix (Fin K) (Fin K) ℂ) :
    berezinIntegral K (grassmannExp K (z • ∑ p : Fin K, ∑ q : Fin K,
        A p q • (grassmannConjGen K p * grassmannGen K q))) =
      z ^ K * A.det := by
  rw [show z • (∑ p : Fin K, ∑ q : Fin K, A p q • (grassmannConjGen K p * grassmannGen K q)) =
      ∑ p : Fin K, ∑ q : Fin K, (z • A) p q • (grassmannConjGen K p * grassmannGen K q) by
    simp only [Finset.smul_sum, smul_smul, Matrix.smul_apply, smul_eq_mul],
    berezinIntegral_exp_quadratic K _, Matrix.det_smul, Fintype.card_fin]

/-- **Complex Gaussian Berezin integral**: for any `K × K` complex matrix `A`,
`berezinIntegral K (grassmannExp K (I • ∑ p, ∑ q, A p q • (θ_p^* * θ_q))) = I ^ K * det A`. -/
theorem berezinIntegral_exp_quadratic_complex (K : ℕ) (A : Matrix (Fin K) (Fin K) ℂ) :
    berezinIntegral K (grassmannExp K (Complex.I • ∑ p : Fin K, ∑ q : Fin K,
      A p q • (grassmannConjGen K p * grassmannGen K q))) =
      Complex.I ^ K * A.det :=
  berezinIntegral_exp_quadratic_smul K Complex.I A

end BerezinIntegral

/-! ### 5. Superdeterminant exterior-degree bound and vanishing below top degree -/
section SuperdeterminantVanishing

private noncomputable def scalarToEven (K : ℕ) : ℂ →+* ↥(grassmannGrading K 0) where
  toFun z := ⟨algebraMap ℂ (ComplexGrassmannAlgebra K) z,
    SetLike.algebraMap_mem_graded (grassmannGrading K) z⟩
  map_one' := Subtype.ext (map_one _); map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _); map_add' _ _ := Subtype.ext (map_add _ _ _)

private lemma coe_scalarToEven (K : ℕ) (z : ℂ) :
    ((scalarToEven K z : ↥(grassmannGrading K 0)) : ComplexGrassmannAlgebra K) =
      algebraMap ℂ (ComplexGrassmannAlgebra K) z := rfl

private lemma scalarToEven_ringInverse (K : ℕ) (z : ℂ) :
    Ring.inverse (scalarToEven K z) = scalarToEven K (Ring.inverse z) := by
  by_cases hz : z = 0
  · subst hz; simp
  · rcases isUnit_iff_ne_zero.mpr hz with ⟨u, rfl⟩
    rw [show scalarToEven K (u : ℂ) = ((Units.map (scalarToEven K).toMonoidHom u : _) :
      ↥(grassmannGrading K 0)) from rfl, Ring.inverse_unit, Ring.inverse_unit]; rfl

private lemma det_mem_grassmannDegLe {K c m : ℕ}
    (M : Matrix (Fin c) (Fin c) ↥(grassmannGrading K 0))
    (hM : ∀ i j, (M i j : ComplexGrassmannAlgebra K) ∈ grassmannDegLe K m) :
    (M.det : ComplexGrassmannAlgebra K) ∈ grassmannDegLe K (c * m) := by
  classical rw [Matrix.det_apply, Submodule.coe_sum]; refine Submodule.sum_mem _ fun σ _ ↦ ?_
  rw [Units.smul_def, AddSubgroupClass.coe_zsmul]; refine Submodule.smul_mem _ _ ?_
  have hprod : ∀ s : Finset (Fin c),
      ((∏ i ∈ s, M (σ i) i : ↥(grassmannGrading K 0)) : ComplexGrassmannAlgebra K) ∈
        grassmannDegLe K (s.card * m) := by
    intro s; induction s using Finset.induction with
    | empty => simpa using algebraMap_mem_grassmannDegLe_zero K 1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
      exact mul_mem_grassmannDegLe (hM (σ a) a) ih
  simpa using hprod Finset.univ

/-- **Exterior-degree bound for powers of the Berezinian**: if an even `(c | d)` supermatrix `ρ`
over `ComplexGrassmannAlgebra K` has scalar diagonal blocks (`∈ ⋀[ℂ]^0`) and degree-`1`
off-diagonal blocks (`∈ ⋀[ℂ]^1`), then `ρ.berezinian ^ κ` has exterior degree `≤ 2 * c * κ`. -/
theorem berezinian_pow_mem_grassmannDegLe {K c d : ℕ}
    (ρ : EvenSupermatrix (grassmannGrading K) (Fin c) (Fin d))
    (hP : ∀ i j, (ρ.P i j : ComplexGrassmannAlgebra K) ∈ ⋀[ℂ]^0 _)
    (hS : ∀ i j, (ρ.S i j : ComplexGrassmannAlgebra K) ∈ ⋀[ℂ]^0 _)
    (hQ : ∀ i j, (ρ.Q i j : ComplexGrassmannAlgebra K) ∈ ⋀[ℂ]^1 _)
    (hR : ∀ i j, (ρ.R i j : ComplexGrassmannAlgebra K) ∈ ⋀[ℂ]^1 _) (κ : ℕ) :
    ((ρ.berezinian ^ κ : ↥(grassmannGrading K 0)) : ComplexGrassmannAlgebra K) ∈
      grassmannDegLe K (2 * c * κ) := by
  let S₀ : Matrix (Fin d) (Fin d) ℂ := ρ.S.map fun a ↦ grassmannBody K (a : _)
  have hS_eq : ρ.S = S₀.map (scalarToEven K) := by
    ext i j; exact eq_algebraMap_augmentation_of_mem_exteriorPower_zero (hS i j)
  have hdet : (S₀.map (scalarToEven K)).det = scalarToEven K S₀.det :=
    (RingHom.map_det (scalarToEven K) S₀).symm
  have hadj : (S₀.map (scalarToEven K)).adjugate = S₀.adjugate.map (scalarToEven K) :=
    (RingHom.map_adjugate (scalarToEven K) S₀).symm
  have hSinv : ρ.S⁻¹ = S₀⁻¹.map (scalarToEven K) := by
    rw [hS_eq, Matrix.inv_def, Matrix.inv_def]; ext i j : 1
    change Ring.inverse (S₀.map (scalarToEven K)).det * (S₀.map (scalarToEven K)).adjugate i j =
      scalarToEven K (Ring.inverse S₀.det * S₀.adjugate i j)
    rw [hdet, hadj, scalarToEven_ringInverse, Matrix.map_apply, map_mul]
  have hSdet : Ring.inverse ρ.S.det = scalarToEven K (Ring.inverse S₀.det) := by
    rw [hS_eq, hdet, scalarToEven_ringInverse]
  have hQS : ∀ i j, (evenOddMulRight ρ.Q (S₀⁻¹.map (scalarToEven K)) i j :
      ComplexGrassmannAlgebra K) ∈ grassmannDegLe K 1 := fun i j ↦ by
    rw [coe_evenOddMulRight_apply]; refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [Matrix.map_apply, coe_scalarToEven]; simpa only [add_zero] using
      mul_mem_grassmannDegLe (mem_grassmannDegLe_of_mem_exteriorPower (hQ i k) (le_refl 1))
        (algebraMap_mem_grassmannDegLe_zero K (S₀⁻¹ k j))
  have hschur : ∀ i j, ((ρ.P - oddMulOdd (evenOddMulRight ρ.Q (S₀⁻¹.map (scalarToEven K)))
      ρ.R) i j : ComplexGrassmannAlgebra K) ∈ grassmannDegLe K 2 := fun i j ↦ by
    rw [Matrix.sub_apply, Submodule.coe_sub]
    refine sub_mem (mem_grassmannDegLe_of_mem_exteriorPower (hP i j) (Nat.zero_le 2)) ?_
    rw [coe_oddMulOdd_apply]; refine Submodule.sum_mem _ fun k _ ↦ ?_
    have hmul := mul_mem_grassmannDegLe (hQS i k)
      (mem_grassmannDegLe_of_mem_exteriorPower (hR k j) (le_refl 1))
    rwa [show (1 + 1 : ℕ) = 2 by decide] at hmul
  have hber : (ρ.berezinian : ComplexGrassmannAlgebra K) ∈ grassmannDegLe K (c * 2) := by
    rw [EvenSupermatrix.berezinian_def, hSinv, hSdet, SetLike.GradeZero.coe_mul, coe_scalarToEven]
    simpa only [add_zero] using mul_mem_grassmannDegLe (det_mem_grassmannDegLe _ hschur)
      (algebraMap_mem_grassmannDegLe_zero K (Ring.inverse S₀.det))
  have hpow : ((ρ.berezinian ^ κ : ↥(grassmannGrading K 0)) : ComplexGrassmannAlgebra K) =
      (ρ.berezinian : ComplexGrassmannAlgebra K) ^ κ := by
    induction κ with
    | zero => rfl
    | succ κ ih => rw [pow_succ, pow_succ, SetLike.GradeZero.coe_mul, ih]
  rw [hpow, show 2 * c * κ = κ * (c * 2) by ring]; exact pow_mem_grassmannDegLe hber κ

/-- **Superdeterminant vanishing below top degree**: for `0 < c`, `κ < d`, and an even `(c | d)`
supermatrix `ρ` over `ComplexGrassmannAlgebra (c * d)` whose diagonal blocks are scalars
(`∈ ⋀[ℂ]^0`) and whose off-diagonal blocks have degree-`1` entries (`∈ ⋀[ℂ]^1`), the Berezin
integral of `ρ.berezinian ^ κ` vanishes. -/
theorem berezinIntegral_sdet_pow_eq_zero_of_lt {c d κ : ℕ} (hc : 0 < c) (hκ : κ < d)
    (ρ : EvenSupermatrix (grassmannGrading (c * d)) (Fin c) (Fin d))
    (hP : ∀ i j, (ρ.P i j : ComplexGrassmannAlgebra (c * d)) ∈ ⋀[ℂ]^0 _)
    (hS : ∀ i j, (ρ.S i j : ComplexGrassmannAlgebra (c * d)) ∈ ⋀[ℂ]^0 _)
    (hQ : ∀ i j, (ρ.Q i j : ComplexGrassmannAlgebra (c * d)) ∈ ⋀[ℂ]^1 _)
    (hR : ∀ i j, (ρ.R i j : ComplexGrassmannAlgebra (c * d)) ∈ ⋀[ℂ]^1 _) :
    berezinIntegral (c * d) ((ρ.berezinian ^ κ : ↥(grassmannGrading (c * d) 0)) :
      ComplexGrassmannAlgebra (c * d)) = 0 := by
  refine berezinIntegral_eq_zero_of_mem_grassmannDegLe
    (berezinian_pow_mem_grassmannDegLe ρ hP hS hQ hR κ) ?_; rw [mul_assoc 2 c κ]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hκ hc) (by omega)

end SuperdeterminantVanishing

/-! ### 6. Smooth Berezin Taylor evaluation and product rule -/
section GrassmannTaylor

/-- Smooth Berezin Taylor evaluation
`f(x) := ∑_{n=0}^K (f^(n)(body x) / n!) • (soul x)^n` on `ComplexGrassmannAlgebra K`. -/
noncomputable def grassmannTaylorEval (K : ℕ) (f : ℂ → ℂ) (x : ComplexGrassmannAlgebra K) :
    ComplexGrassmannAlgebra K := ∑ n ∈ Finset.range (K + 1),
  (((n.factorial : ℂ)⁻¹ * iteratedDeriv n f (grassmannBody K x)) • (grassmannSoul K x) ^ n)

/-- Definitional unfolding of `grassmannTaylorEval K f x`. -/
theorem grassmannTaylorEval_def (K : ℕ) (f : ℂ → ℂ) (x : ComplexGrassmannAlgebra K) :
    grassmannTaylorEval K f x = ∑ n ∈ Finset.range (K + 1),
      (((n.factorial : ℂ)⁻¹ * iteratedDeriv n f (grassmannBody K x)) •
        (grassmannSoul K x) ^ n) := by rfl

private lemma iteratedDeriv_complex_exp (n : ℕ) (z : ℂ) :
    iteratedDeriv n Complex.exp z = Complex.exp z := by
  induction n generalizing z with | zero => simp | succ n ih =>
    rw [iteratedDeriv_succ, (funext ih : iteratedDeriv n Complex.exp = Complex.exp),
      Complex.deriv_exp]

/-- Smooth Berezin Taylor evaluation of `Complex.exp` agrees with `grassmannEvenExp`. -/
theorem grassmannTaylorEval_exp (K : ℕ) (x : ComplexGrassmannAlgebra K) :
    grassmannTaylorEval K Complex.exp x = grassmannEvenExp K x := by
  rw [grassmannTaylorEval_def, grassmannEvenExp_def, grassmannExp_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [iteratedDeriv_complex_exp, mul_comm, smul_smul]

private lemma grassmannTaylorEval_monomial {K : ℕ} (d : ℕ) {x : ComplexGrassmannAlgebra K}
    (hx : x ∈ grassmannGrading K 0) : grassmannTaylorEval K (fun z : ℂ ↦ z ^ d) x = x ^ d := by
  have hcomm : Commute (algebraMap ℂ (ComplexGrassmannAlgebra K) (grassmannBody K x))
      (grassmannSoul K x) := Algebra.commutes (grassmannBody K x) (grassmannSoul K x)
  have hpow : x ^ d = ∑ n ∈ Finset.range (d + 1),
      ((d.choose n : ℂ) * (grassmannBody K x) ^ (d - n)) • (grassmannSoul K x) ^ n := by
    conv_lhs => rw [← grassmannBody_add_soul K x]
    rw [hcomm.add_pow, ← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnd : n ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [show d + 1 - 1 - n = d - n by omega, Nat.sub_sub_self hnd, Nat.choose_symm hnd,
      ← map_pow, ← Algebra.smul_def, ← map_natCast (algebraMap ℂ (ComplexGrassmannAlgebra K)),
      ← Algebra.commutes, ← Algebra.smul_def, smul_smul]
  let term : ℕ → ComplexGrassmannAlgebra K := fun n ↦
    ((d.choose n : ℂ) * (grassmannBody K x) ^ (d - n)) • (grassmannSoul K x) ^ n
  have hlhs : grassmannTaylorEval K (fun z : ℂ ↦ z ^ d) x =
      ∑ n ∈ Finset.range (min K d + 1), term n := by
    rw [grassmannTaylorEval_def, ← Finset.sum_subset
      (Finset.range_mono (Nat.succ_le_succ (min_le_left K d)))]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [iteratedDeriv_pow, Nat.descFactorial_eq_factorial_mul_choose d n, Nat.cast_mul,
        ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n),
        one_mul]
    · intro n hn hnm; simp only [Finset.mem_range] at hn hnm
      simp [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : d < n)]
  have hrhs : x ^ d = ∑ n ∈ Finset.range (min K d + 1), term n := by
    rw [hpow, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right K d)))]
    intro n hn hnm; simp only [Finset.mem_range] at hn hnm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (by omega : K + 1 ≤ n)
    rw [pow_add, grassmannSoul_pow_succ_eq_zero hx, zero_mul, smul_zero]
  rw [hlhs, hrhs]

private lemma contDiff_polynomial_eval (p : Polynomial ℂ) :
    ContDiff ℂ (⊤ : ℕ∞) (fun z : ℂ ↦ p.eval z) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simpa [Polynomial.eval_add] using ihp.add ihq
  | monomial n a => simpa [Polynomial.eval_monomial] using contDiff_const.mul (contDiff_id.pow n)

/-- Smooth Berezin Taylor evaluation of a complex polynomial `p` on an even Grassmann element `x`
agrees with `Polynomial.aeval x p`. -/
theorem grassmannTaylorEval_poly (K : ℕ) (p : Polynomial ℂ)
    {x : ComplexGrassmannAlgebra K} (hx : x ∈ grassmannGrading K 0) :
    grassmannTaylorEval K (fun z : ℂ ↦ p.eval z) x = Polynomial.aeval x p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, ← ihp, ← ihq, grassmannTaylorEval_def, grassmannTaylorEval_def,
      grassmannTaylorEval_def, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show (fun z : ℂ ↦ (p + q).eval z) = (fun z ↦ p.eval z) + (fun z ↦ q.eval z) by
      funext z; simp, iteratedDeriv_add ((contDiff_polynomial_eval p).contDiffAt.of_le (by simp))
      ((contDiff_polynomial_eval q).contDiffAt.of_le (by simp)), mul_add, add_smul]
  | monomial d a =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, ← grassmannTaylorEval_monomial d hx,
      grassmannTaylorEval_def, grassmannTaylorEval_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hsm : iteratedDeriv n (fun z : ℂ ↦ a • z ^ d) (grassmannBody K x) =
        a • iteratedDeriv n (fun z : ℂ ↦ z ^ d) (grassmannBody K x) :=
      iteratedDeriv_const_smul_field a (fun z : ℂ ↦ z ^ d)
    rw [show (fun z : ℂ ↦ (Polynomial.monomial d a).eval z) = fun z : ℂ ↦ a • (z ^ d) by
      funext z; simp [Polynomial.eval_monomial], hsm, smul_eq_mul, smul_smul]; congr 1; ring

/-- **Product rule for smooth Berezin Taylor evaluation**: if `f, g : ℂ → ℂ` are `C^K` at
`grassmannBody K x` and `x ∈ grassmannGrading K 0`, then
`grassmannTaylorEval K (f * g) x = grassmannTaylorEval K f x * grassmannTaylorEval K g x`. -/
theorem grassmannTaylorEval_mul (K : ℕ) {f g : ℂ → ℂ} {x : ComplexGrassmannAlgebra K}
    (hx : x ∈ grassmannGrading K 0) (hf : ContDiffAt ℂ K f (grassmannBody K x))
    (hg : ContDiffAt ℂ K g (grassmannBody K x)) :
    grassmannTaylorEval K (f * g) x = grassmannTaylorEval K f x * grassmannTaylorEval K g x := by
  rw [grassmannTaylorEval_def, grassmannTaylorEval_def, grassmannTaylorEval_def,
    cauchy_trunc_mul K]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_; have hnK : (n : WithTop ℕ∞) ≤ (K : WithTop ℕ∞) :=
      Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
    rw [iteratedDeriv_mul (hf.of_le hnK) (hg.of_le hnK), Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [smul_mul_smul_comm, ← pow_add, Nat.add_sub_of_le hin]; congr 1
    rw [← mul_assoc, ← mul_assoc, inv_factorial_mul_choose n i hin]; ring
  · intro i j hij; obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
    rw [smul_mul_smul_comm, ← pow_add, hr, pow_add, grassmannSoul_pow_succ_eq_zero hx,
      zero_mul, smul_zero]

end GrassmannTaylor

end PaperLib.Superalgebra
