/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.MoyPrasadFacet
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.FixedPointIdeal
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction
public import TauCeti.RingTheory.WeilRestriction.Smooth

/-!
# Ramified Weil Restriction and Twisted `μ_N`-Fixed Subscheme

For a field `k`, a Chevalley datum `D`, and a rational point `x : Fin t.rank → ℚ` of denominator
`N = facetDenom x`, this module constructs the smooth `PowerSeries k`-Hopf algebra
`weilFixedAlg k D x` representing the twisted `μ_N`-fixed subgroup scheme of the Weil restriction
`Res_{k[[ϖ]]/k[[t]]} G_{D, k[[ϖ]]}`:

1. `RamifiedPowerSeries k N`: `k[[ϖ]]` equipped with its finite free `PowerSeries k`-algebra
   structure via `t ↦ ϖ^N` and explicit basis `ramifiedBasis k N`.
2. `ramifyTwist`: the natural action of `μ_N = Spec k[[t]][ZMod N]` on `k[[ϖ]] ⊗_{k[[t]]} T`
   sending `ϖ ↦ ζ · ϖ`, with fixed-point characterization `ramifyTwist_fixed_iff`.
3. `weilAlg k D x` and `twistComoduleAlgebra k D x`: the Weil restriction of `G_D` along
   `k[[t]] → k[[ϖ]]` equipped with the twisted conjugation `μ_N`-coaction
   `g ↦ δ_ζ⁻¹ * σ_ζ(g) * δ_ζ`.
4. `weilFixedHopfIdeal k D x` and `weilFixedAlg k D x`: the fixed-point quotient Hopf algebra,
   proved to be smooth over `PowerSeries k` in arbitrary characteristic via
   `TauCeti.ComoduleAlgebra.formallySmooth_quotient_fixedPointIdeal`.
-/

public section

open CategoryTheory Multiplicative TensorProduct WithConv TauCeti TauCeti.DynkinType

namespace AlgebraicGeometry.Parahoric

universe u

variable {t : DynkinType} {ht : t.Valid}

/-! ### 1. Ramified Power Series `k[[ϖ]]` over `k[[t]]` -/

section RamifiedPowerSeries

/-- `PowerSeries k` viewed as a finite free `PowerSeries k`-algebra via the `N`-fold ramification
embedding `t ↦ ϖ^N`. Wrapped as a structure to prevent `Algebra` instance diamonds with the
identity algebra structure on `PowerSeries k`. -/
structure RamifiedPowerSeries (k : Type u) (_N : ℕ+) where
  /-- Construct a ramified power series from its underlying power series in `ϖ`. -/
  ofPowerSeries ::
  /-- The underlying power series in the ramified uniformizer `ϖ`. -/
  val : PowerSeries k

/-- Underlying type equivalence `RamifiedPowerSeries k N ≃ PowerSeries k`. -/
def toPowerSeriesEquiv (k : Type u) (N : ℕ+) : RamifiedPowerSeries k N ≃ PowerSeries k where
  toFun := RamifiedPowerSeries.val
  invFun := RamifiedPowerSeries.ofPowerSeries
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

/-- Commutative ring structure on `RamifiedPowerSeries k N` transferred from `PowerSeries k`. -/
noncomputable instance instCommRingRamifiedPowerSeries (k : Type u) [CommRing k] (N : ℕ+) :
    CommRing (RamifiedPowerSeries k N) :=
  (toPowerSeriesEquiv k N).commRing

/-- The canonical ring isomorphism `RamifiedPowerSeries k N ≃+* PowerSeries k`. -/
noncomputable def ramifiedValRingEquiv (k : Type u) [CommRing k] (N : ℕ+) :
    RamifiedPowerSeries k N ≃+* PowerSeries k :=
  (toPowerSeriesEquiv k N).ringEquiv

/-- `ramifiedValRingEquiv` sends a ramified power series to its underlying power series. -/
@[simp] theorem ramifiedValRingEquiv_apply (k : Type u) [CommRing k] (N : ℕ+)
    (x : RamifiedPowerSeries k N) : ramifiedValRingEquiv k N x = x.val := by rfl

/-- The inverse of `ramifiedValRingEquiv` wraps a power series via `ofPowerSeries`. -/
@[simp] theorem ramifiedValRingEquiv_symm_apply (k : Type u) [CommRing k] (N : ℕ+)
    (f : PowerSeries k) : (ramifiedValRingEquiv k N).symm f = ⟨f⟩ := by rfl

/-- Extensionality for `RamifiedPowerSeries k N` via underlying power series values. -/
theorem ramifiedVal_ext {k : Type u} [CommRing k] {N : ℕ+}
    {x y : RamifiedPowerSeries k N} (h : x.val = y.val) : x = y :=
  (ramifiedValRingEquiv k N).injective h

/-- The underlying power series of `0 : RamifiedPowerSeries k N` is `0`. -/
@[simp] theorem ramifiedVal_zero (k : Type u) [CommRing k] (N : ℕ+) :
    (0 : RamifiedPowerSeries k N).val = 0 := (ramifiedValRingEquiv k N).map_zero

/-- The underlying power series of `1 : RamifiedPowerSeries k N` is `1`. -/
@[simp] theorem ramifiedVal_one (k : Type u) [CommRing k] (N : ℕ+) :
    (1 : RamifiedPowerSeries k N).val = 1 := (ramifiedValRingEquiv k N).map_one

/-- Addition in `RamifiedPowerSeries k N` commutes with taking underlying power series. -/
@[simp] theorem ramifiedVal_add (k : Type u) [CommRing k] (N : ℕ+)
    (x y : RamifiedPowerSeries k N) : (x + y).val = x.val + y.val :=
  (ramifiedValRingEquiv k N).map_add x y

/-- Multiplication in `RamifiedPowerSeries k N` commutes with taking underlying power series. -/
@[simp] theorem ramifiedVal_mul (k : Type u) [CommRing k] (N : ℕ+)
    (x y : RamifiedPowerSeries k N) : (x * y).val = x.val * y.val :=
  (ramifiedValRingEquiv k N).map_mul x y

/-- Powers in `RamifiedPowerSeries k N` commute with taking underlying power series. -/
@[simp] theorem ramifiedVal_pow (k : Type u) [CommRing k] (N : ℕ+)
    (x : RamifiedPowerSeries k N) (n : ℕ) : (x ^ n).val = x.val ^ n :=
  (ramifiedValRingEquiv k N).map_pow x n

/-- `PowerSeries k`-algebra structure on `RamifiedPowerSeries k N` via `powerSeriesRamify`. -/
noncomputable instance instAlgebraRamifiedPowerSeries (k : Type u) [CommRing k] (N : ℕ+) :
    Algebra (PowerSeries k) (RamifiedPowerSeries k N) :=
  ((ramifiedValRingEquiv k N).symm.toRingHom.comp (powerSeriesRamify k N)).toAlgebra

/-- The underlying power series of `algebraMap f` is `powerSeriesRamify k N f`. -/
@[simp] theorem ramifiedVal_algebraMap (k : Type u) [CommRing k] (N : ℕ+) (f : PowerSeries k) :
    (algebraMap (PowerSeries k) (RamifiedPowerSeries k N) f).val = powerSeriesRamify k N f := by rfl

/-- Scalar multiplication by `f : PowerSeries k` multiplies underlying values by `t ↦ ϖ^N`. -/
@[simp] theorem ramifiedVal_smul (k : Type u) [CommRing k] (N : ℕ+)
    (f : PowerSeries k) (x : RamifiedPowerSeries k N) :
    (f • x).val = powerSeriesRamify k N f * x.val := by
  rw [Algebra.smul_def, ramifiedVal_mul, ramifiedVal_algebraMap]

/-- The `(N * n)`-th coefficient of `powerSeriesRamify k N f` is the `n`-th coefficient of `f`. -/
theorem coeff_powerSeriesRamify_mul (k : Type u) [CommRing k] (N : ℕ+)
    (f : PowerSeries k) (n : ℕ) :
    PowerSeries.coeff ((N : ℕ) * n) (powerSeriesRamify k N f) = PowerSeries.coeff n f := by
  have h := congrArg (fun s : LaurentSeries k => s.coeff (((N : ℕ) * n : ℕ) : ℤ))
    (ofPowerSeries_powerSeriesRamify k N f)
  rw [HahnSeries.ofPowerSeries_apply_coeff, Nat.cast_mul, laurentRamify_coeff_mul,
    HahnSeries.ofPowerSeries_apply_coeff] at h
  exact h

/-- Coefficients of `powerSeriesRamify k N f` in degrees not divisible by `N` vanish. -/
theorem coeff_powerSeriesRamify_of_not_dvd (k : Type u) [CommRing k] (N : ℕ+)
    (f : PowerSeries k) {m : ℕ} (hm : ¬ ((N : ℕ) ∣ m)) :
    PowerSeries.coeff m (powerSeriesRamify k N f) = 0 := by
  have h := congrArg (fun s : LaurentSeries k => s.coeff (m : ℤ))
    (ofPowerSeries_powerSeriesRamify k N f)
  rw [HahnSeries.ofPowerSeries_apply_coeff] at h
  rw [h]
  exact laurentRamify_coeff_of_not_dvd k N _ fun hd => hm (Int.ofNat_dvd.mp hd)

/-- `powerSeriesRamify k N` sends the uniformizer `X` to `X ^ N`. -/
theorem powerSeriesRamify_X (k : Type u) [CommRing k] (N : ℕ+) :
    powerSeriesRamify k N PowerSeries.X = (PowerSeries.X : PowerSeries k) ^ (N : ℕ) := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := k)
  rw [ofPowerSeries_powerSeriesRamify, map_pow, HahnSeries.ofPowerSeries_X,
    laurentRamify_single, mul_one, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]

/-- `powerSeriesRamify k N` preserves the constant coefficient. -/
theorem constantCoeff_powerSeriesRamify (k : Type u) [CommRing k] (N : ℕ+) (f : PowerSeries k) :
    PowerSeries.constantCoeff (powerSeriesRamify k N f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simpa using coeff_powerSeriesRamify_mul k N f 0

/-- The `j`-th coordinate of `x ∈ k[[ϖ]]` in the `k[[t]]`-basis `1, ϖ, ..., ϖ^(N-1)`. -/
noncomputable def ramifiedCoord (k : Type u) [CommRing k] (N : ℕ+) (j : Fin N)
    (x : RamifiedPowerSeries k N) : PowerSeries k :=
  PowerSeries.mk fun n => PowerSeries.coeff ((N : ℕ) * n + j.1) x.val

/-- The `n`-th coefficient of `ramifiedCoord k N j x` is coefficient `N * n + j` of `x.val`. -/
theorem coeff_ramifiedCoord (k : Type u) [CommRing k] (N : ℕ+) (j : Fin N)
    (x : RamifiedPowerSeries k N) (n : ℕ) :
    PowerSeries.coeff n (ramifiedCoord k N j x) = PowerSeries.coeff ((N : ℕ) * n + j.1) x.val :=
  PowerSeries.coeff_mk n _

private theorem ramifiedCoord_smul (k : Type u) [CommRing k] (N : ℕ+) (j : Fin N)
    (a : PowerSeries k) (x : RamifiedPowerSeries k N) :
    ramifiedCoord k N j (a • x) = a * ramifiedCoord k N j x := by
  ext n
  rw [coeff_ramifiedCoord, ramifiedVal_smul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  let f : ℕ × ℕ → ℕ × ℕ := fun p => ((N : ℕ) * p.1, (N : ℕ) * p.2 + j.1)
  have hsum :
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal ((N : ℕ) * n + j.1),
          PowerSeries.coeff p.1 (powerSeriesRamify k N a) * PowerSeries.coeff p.2 x.val =
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
          PowerSeries.coeff (f q).1 (powerSeriesRamify k N a) *
            PowerSeries.coeff (f q).2 x.val := by
    symm
    refine Finset.sum_of_injOn f ?_ ?_ ?_ (fun q _ => rfl)
    · intro q₁ _ q₂ _ hq
      simp only [f, Prod.mk.injEq] at hq
      have hpos : 0 < (N : ℕ) := N.pos
      exact Prod.ext (by nlinarith) (by nlinarith)
    · intro q hq
      rw [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at hq ⊢
      dsimp only [f]
      rw [← add_assoc, ← mul_add, hq]
    · intro p hp hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hndvd : ¬ ((N : ℕ) ∣ p.1) := by
        intro hd
        obtain ⟨q₁, hq₁⟩ := hd
        have hj : j.1 < (N : ℕ) := j.2
        have hle : q₁ ≤ n := by nlinarith
        have hq₂ : p.2 = (N : ℕ) * (n - q₁) + j.1 := by
          have hmul : (N : ℕ) * (n - q₁) + (N : ℕ) * q₁ = (N : ℕ) * n := by
            rw [← mul_add, Nat.sub_add_cancel hle]
          omega
        apply hnot
        refine ⟨(q₁, n - q₁), ?_, Prod.ext hq₁.symm hq₂.symm⟩
        rw [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal]; omega
      rw [coeff_powerSeriesRamify_of_not_dvd k N a hndvd, zero_mul]
  rw [hsum]
  refine Finset.sum_congr rfl fun q _ => ?_
  dsimp only [f]
  rw [coeff_powerSeriesRamify_mul, coeff_ramifiedCoord]

/-- Explicit `PowerSeries k`-linear equivalence
`RamifiedPowerSeries k N ≃ₗ (Fin N → PowerSeries k)` on the basis `1, ϖ, ..., ϖ^(N-1)`. -/
noncomputable def ramifiedLinearEquiv (k : Type u) [CommRing k] (N : ℕ+) :
    RamifiedPowerSeries k N ≃ₗ[PowerSeries k] (Fin N → PowerSeries k) where
  toFun x j := ramifiedCoord k N j x
  map_add' x y := funext fun j => PowerSeries.ext fun n => by simp [coeff_ramifiedCoord]
  map_smul' a x := funext fun j => ramifiedCoord_smul k N j a x
  invFun c := ∑ j : Fin N, c j • ⟨(PowerSeries.X : PowerSeries k) ^ j.1⟩
  left_inv x := by
    apply ramifiedVal_ext; ext m; dsimp only
    rw [← ramifiedValRingEquiv_apply, map_sum]
    simp only [ramifiedValRingEquiv_apply, ramifiedVal_smul, map_sum]
    let j₀ : Fin N := ⟨m % N, Nat.mod_lt m N.pos⟩
    rw [Finset.sum_eq_single j₀]
    · have hdiv : (N : ℕ) * (m / N) + j₀.1 = m := Nat.div_add_mod m N
      have hle : j₀.1 ≤ m := by omega
      rw [PowerSeries.coeff_mul_X_pow']; simp only [hle, ↓reduceIte]
      have hsub : m - j₀.1 = (N : ℕ) * (m / N) := by omega
      rw [hsub, coeff_powerSeriesRamify_mul, coeff_ramifiedCoord, hdiv]
    · intro j _ hj
      by_cases hle : j.1 ≤ m
      · rw [PowerSeries.coeff_mul_X_pow']; simp only [hle, ↓reduceIte]
        apply coeff_powerSeriesRamify_of_not_dvd
        rintro ⟨q, hq⟩
        apply hj; apply Fin.ext
        have hm : m = (N : ℕ) * q + j.1 := by omega
        exact (by rw [hm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2] : m % (N : ℕ) = j.1).symm
      · rw [PowerSeries.coeff_mul_X_pow']; simp only [hle, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  right_inv c := by
    funext j; ext n; dsimp only
    rw [coeff_ramifiedCoord, ← ramifiedValRingEquiv_apply, map_sum]
    simp only [ramifiedValRingEquiv_apply, ramifiedVal_smul, map_sum]
    rw [Finset.sum_eq_single j]
    · have hle : j.1 ≤ (N : ℕ) * n + j.1 := Nat.le_add_left _ _
      rw [PowerSeries.coeff_mul_X_pow']; simp only [hle, ↓reduceIte]
      rw [Nat.add_sub_cancel, coeff_powerSeriesRamify_mul]
    · intro l _ hlj
      by_cases hle : l.1 ≤ (N : ℕ) * n + j.1
      · rw [PowerSeries.coeff_mul_X_pow']; simp only [hle, ↓reduceIte]
        apply coeff_powerSeriesRamify_of_not_dvd
        rintro ⟨q, hq⟩
        apply hlj; apply Fin.ext
        have heq : (N : ℕ) * n + j.1 = (N : ℕ) * q + l.1 := by omega
        have hmod := congrArg (· % (N : ℕ)) heq
        rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2,
          Nat.mod_eq_of_lt l.2] at hmod
        exact hmod.symm
      · rw [PowerSeries.coeff_mul_X_pow']; simp only [hle, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ j) h

/-- The standard `PowerSeries k`-basis `j ↦ ϖ^j` of `RamifiedPowerSeries k N`. -/
noncomputable def ramifiedBasis (k : Type u) [CommRing k] (N : ℕ+) :
    Module.Basis (Fin N) (PowerSeries k) (RamifiedPowerSeries k N) :=
  Module.Basis.ofEquivFun (ramifiedLinearEquiv k N)

/-- The `j`-th basis element of `ramifiedBasis k N` is `⟨X ^ j⟩`. -/
theorem ramifiedBasis_apply (k : Type u) [CommRing k] (N : ℕ+) (j : Fin N) :
    ramifiedBasis k N j = ⟨(PowerSeries.X : PowerSeries k) ^ j.1⟩ := by
  apply (ramifiedLinearEquiv k N).injective
  have h1 : (ramifiedLinearEquiv k N) (ramifiedBasis k N j) = Pi.single j 1 := by
    funext l
    change ((ramifiedBasis k N).repr (ramifiedBasis k N j)) l = _
    rw [Module.Basis.repr_self]
    by_cases hlj : l = j
    · subst hlj; simp
    · rw [Finsupp.single_eq_of_ne hlj, Pi.single_eq_of_ne hlj]
  have h2 : (ramifiedLinearEquiv k N).symm (Pi.single j 1) =
      RamifiedPowerSeries.ofPowerSeries ((PowerSeries.X : PowerSeries k) ^ j.1) := by
    change ∑ l : Fin N, (Pi.single j (1 : PowerSeries k) : Fin N → PowerSeries k) l •
        RamifiedPowerSeries.ofPowerSeries ((PowerSeries.X : PowerSeries k) ^ l.1) = _
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj; simp [Pi.single_eq_of_ne hlj]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [h1, ← h2, LinearEquiv.apply_symm_apply]

/-- The `0`-th basis element of `ramifiedBasis k N` is `1`. -/
theorem ramifiedBasis_zero (k : Type u) [CommRing k] (N : ℕ+) :
    ramifiedBasis k N ⟨0, N.pos⟩ = 1 := by
  apply ramifiedVal_ext; rw [ramifiedBasis_apply, ramifiedVal_one]; simp

/-- The `j`-th coordinate of `x` in `ramifiedBasis k N` is `ramifiedCoord k N j x`. -/
theorem ramifiedBasis_repr_apply (k : Type u) [CommRing k] (N : ℕ+)
    (x : RamifiedPowerSeries k N) (j : Fin N) :
    (ramifiedBasis k N).repr x j = ramifiedCoord k N j x := by rfl

/-- `RamifiedPowerSeries k N` is a free `PowerSeries k`-module. -/
instance instModuleFreeRamifiedPowerSeries (k : Type u) [CommRing k] (N : ℕ+) :
    Module.Free (PowerSeries k) (RamifiedPowerSeries k N) :=
  Module.Free.of_basis (ramifiedBasis k N)

/-- `RamifiedPowerSeries k N` is a finite `PowerSeries k`-module. -/
instance instModuleFiniteRamifiedPowerSeries (k : Type u) [CommRing k] (N : ℕ+) :
    Module.Finite (PowerSeries k) (RamifiedPowerSeries k N) :=
  Module.Finite.of_basis (ramifiedBasis k N)

/-- `RamifiedPowerSeries k N` is a projective `PowerSeries k`-module. -/
instance instModuleProjectiveRamifiedPowerSeries (k : Type u) [CommRing k] (N : ℕ+) :
    Module.Projective (PowerSeries k) (RamifiedPowerSeries k N) :=
  inferInstance

/-- `RamifiedPowerSeries k N` is nontrivial whenever `k` is nontrivial. -/
instance instNontrivialRamifiedPowerSeries (k : Type u) [Nontrivial k] (N : ℕ+) :
    Nontrivial (RamifiedPowerSeries k N) :=
  (toPowerSeriesEquiv k N).symm.injective.nontrivial

/-- The inclusion `T → O_N ⊗[O] T` is injective because `1 = b 0` is a basis element. -/
theorem includeRight_ramified_injective (k : Type u) [CommRing k] (N : ℕ+)
    (T : Type u) [CommRing T] [Algebra (PowerSeries k) T] :
    Function.Injective
      (Algebra.TensorProduct.includeRight (R := PowerSeries k)
        (A := RamifiedPowerSeries k N) (B := T)) := by
  let proj0 : (RamifiedPowerSeries k N ⊗[PowerSeries k] T) →ₗ[PowerSeries k] T :=
    TensorProduct.lift (LinearMap.lsmul (PowerSeries k) T ∘ₗ
      ((ramifiedBasis k N).coord ⟨0, N.pos⟩))
  have hleft : ∀ t : T, proj0 ((1 : RamifiedPowerSeries k N) ⊗ₜ[PowerSeries k] t) = t := fun t => by
    rw [← ramifiedBasis_zero k N]; simp [proj0, Module.Basis.coord_apply]
  intro t₁ t₂ h; simpa [hleft] using congrArg proj0 h

end RamifiedPowerSeries

/-! ### 2. The `μ_N`-Action `ramifyTwist` on `k[[ϖ]] ⊗_{k[[t]]} T` -/

section RamifyTwist

/-- Character group `Multiplicative (ZMod N)` of the finite diagonalizable group scheme `μ_N`. -/
abbrev MuNChar (N : ℕ+) : Type := Multiplicative (ZMod N)

/-- Coordinate Hopf algebra `R[Multiplicative (ZMod N)]` of `μ_N` over `R`. -/
abbrev MuNAlg (R : Type u) [CommRing R] (N : ℕ+) : Type u := MonoidAlgebra R (MuNChar N)

/-- The canonical `N`-th root of unity in `Tˣ` attached to a point `ψ : O[μ_N] →ₐ[O] T`. -/
noncomputable def muNUnit (k : Type u) [CommRing k] (N : ℕ+)
    {T : Type u} [CommRing T] [Algebra (PowerSeries k) T]
    (ψ : MuNAlg (PowerSeries k) N →ₐ[PowerSeries k] T) : Tˣ where
  val := ψ (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod N)) 1)
  inv := ψ (MonoidAlgebra.single (Multiplicative.ofAdd (-1 : ZMod N)) 1)
  val_inv := by
    rw [← map_mul, MonoidAlgebra.single_mul_single, ← ofAdd_add, add_neg_cancel, mul_one,
      ofAdd_zero, ← MonoidAlgebra.one_def, map_one]
  inv_val := by
    rw [← map_mul, MonoidAlgebra.single_mul_single, ← ofAdd_add, neg_add_cancel, mul_one,
      ofAdd_zero, ← MonoidAlgebra.one_def, map_one]

/-- The underlying value of `muNUnit k N ψ` is `ψ` evaluated at the generator of `ZMod N`. -/
@[simp] theorem muNUnit_val (k : Type u) [CommRing k] (N : ℕ+)
    {T : Type u} [CommRing T] [Algebra (PowerSeries k) T]
    (ψ : MuNAlg (PowerSeries k) N →ₐ[PowerSeries k] T) :
    ((muNUnit k N ψ : Tˣ) : T) =
      ψ (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod N)) 1) := by rfl

/-- The `m`-th power of `muNUnit k N ψ` equals `ψ` evaluated at `single (ofAdd m) 1`. -/
theorem muNUnit_pow_nat (k : Type u) [CommRing k] (N : ℕ+)
    {T : Type u} [CommRing T] [Algebra (PowerSeries k) T]
    (ψ : MuNAlg (PowerSeries k) N →ₐ[PowerSeries k] T) (m : ℕ) :
    ((muNUnit k N ψ : Tˣ) : T) ^ m =
      ψ (MonoidAlgebra.single (Multiplicative.ofAdd (m : ZMod N)) 1) := by
  induction m with
  | zero => rw [pow_zero, Nat.cast_zero, ofAdd_zero, ← MonoidAlgebra.one_def, map_one]
  | succ m ih =>
    rw [pow_succ, ih, muNUnit_val, ← map_mul, MonoidAlgebra.single_mul_single, ← ofAdd_add,
      mul_one, Nat.cast_succ]

/-- The `N`-th power of `muNUnit k N ψ` is `1`. -/
theorem muNUnit_pow_N (k : Type u) [CommRing k] (N : ℕ+)
    {T : Type u} [CommRing T] [Algebra (PowerSeries k) T]
    (ψ : MuNAlg (PowerSeries k) N →ₐ[PowerSeries k] T) :
    ((muNUnit k N ψ : Tˣ) : T) ^ (N : ℕ) = 1 := by
  rw [muNUnit_pow_nat, ZMod.natCast_self, ofAdd_zero, ← MonoidAlgebra.one_def, map_one]

/-- The counit point `1` of `μ_N` maps to the unit `1` under `muNUnit`. -/
theorem muNUnit_one (k : Type u) [CommRing k] (N : ℕ+)
    {T : Type u} [CommRing T] [Algebra (PowerSeries k) T] :
    muNUnit k N (1 : WithConv (MuNAlg (PowerSeries k) N →ₐ[PowerSeries k] T)).ofConv = 1 := by
  ext
  change ((1 : WithConv (MuNAlg (PowerSeries k) N →ₐ[PowerSeries k] T)).ofConv)
      (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod N)) 1) = 1
  rw [AlgHom.convOne_apply]; simp

/-- `muNUnit` is multiplicative with respect to convolution multiplication on `μ_N`-points. -/
theorem muNUnit_mul (k : Type u) [CommRing k] (N : ℕ+)
    {T : Type u} [CommRing T] [Algebra (PowerSeries k) T]
    (ψ₁ ψ₂ : WithConv (MuNAlg (PowerSeries k) N →ₐ[PowerSeries k] T)) :
    muNUnit k N (ψ₁ * ψ₂).ofConv = muNUnit k N ψ₁.ofConv * muNUnit k N ψ₂.ofConv := by
  ext
  change (ψ₁ * ψ₂).ofConv (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod N)) 1) = _
  rw [AlgHom.convMul_apply]
  have hgl := (MonoidAlgebra.isGroupLikeElem_single_one (R := PowerSeries k) (A := PowerSeries k)
    (Multiplicative.ofAdd (1 : ZMod N))).comul_eq_tmul_self
  rw [hgl, Algebra.TensorProduct.lift_tmul]; rfl

/-- `muNUnit` is natural with respect to `PowerSeries k`-algebra homomorphisms. -/
theorem muNUnit_comp (k : Type u) [CommRing k] (N : ℕ+)
    {T T' : Type u} [CommRing T] [Algebra (PowerSeries k) T]
    [CommRing T'] [Algebra (PowerSeries k) T']
    (φ : T →ₐ[PowerSeries k] T') (ψ : MuNAlg (PowerSeries k) N →ₐ[PowerSeries k] T) :
    muNUnit k N (φ.comp ψ) = Units.map φ.toRingHom (muNUnit k N ψ) := by ext; rfl

private theorem ramified_lTensor_tmul (k : Type u) [CommRing k] (N : ℕ+)
    {T T' : Type u} [CommRing T] [Algebra (PowerSeries k) T]
    [CommRing T'] [Algebra (PowerSeries k) T']
    (φ : T →ₐ[PowerSeries k] T') (a : RamifiedPowerSeries k N) (t : T) :
    Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k N)
        (RamifiedPowerSeries k N) φ (a ⊗ₜ[PowerSeries k] t) =
      a ⊗ₜ[PowerSeries k] φ t := by simp

/-- The `PowerSeries k`-algebra hom `k[[ϖ]] → k[[ϖ]] ⊗ T` sending `ϖ^j ↦ ϖ^j ⊗ ζ^j`. -/
noncomputable def ramifyTwistHom (k : Type u) [CommRing k] (N : ℕ+)
    (T : Type u) [CommRing T] [Algebra (PowerSeries k) T]
    (ψ : MuNAlg (PowerSeries k) N →ₐ[PowerSeries k] T) :
    RamifiedPowerSeries k N →ₐ[PowerSeries k] (RamifiedPowerSeries k N ⊗[PowerSeries k] T) :=
  let lin : RamifiedPowerSeries k N →ₗ[PowerSeries k]
      (RamifiedPowerSeries k N ⊗[PowerSeries k] T) :=
    (ramifiedBasis k N).constr (PowerSeries k)
      fun j => ramifiedBasis k N j ⊗ₜ[PowerSeries k] (((muNUnit k N ψ : Tˣ) : T) ^ j.1)
  AlgHom.ofLinearMap lin
    (by
      rw [← ramifiedBasis_zero k N]
      simp only [lin, Module.Basis.constr_basis, pow_zero]
      rw [ramifiedBasis_zero, Algebra.TensorProduct.one_def])
    (by
      have hbasis : ∀ (j l : Fin N),
          lin (ramifiedBasis k N j * ramifiedBasis k N l) =
            lin (ramifiedBasis k N j) * lin (ramifiedBasis k N l) := by
        intro j l
        by_cases hlt : j.1 + l.1 < (N : ℕ)
        · let jl : Fin N := ⟨j.1 + l.1, hlt⟩
          have hmul : ramifiedBasis k N j * ramifiedBasis k N l = ramifiedBasis k N jl := by
            apply ramifiedVal_ext; simp [ramifiedBasis_apply, jl, pow_add]
          rw [hmul]; simp only [lin, Module.Basis.constr_basis]
          have hstep :
              ramifiedBasis k N jl ⊗ₜ[PowerSeries k] (((muNUnit k N ψ : Tˣ) : T) ^ jl.1) =
                (ramifiedBasis k N j * ramifiedBasis k N l) ⊗ₜ[PowerSeries k]
                  ((((muNUnit k N ψ : Tˣ) : T) ^ j.1) *
                    (((muNUnit k N ψ : Tˣ) : T) ^ l.1)) := by
            rw [← hmul]
            change (ramifiedBasis k N j * ramifiedBasis k N l) ⊗ₜ[PowerSeries k]
                (((muNUnit k N ψ : Tˣ) : T) ^ (j.1 + l.1)) = _
            rw [pow_add]
          exact hstep.trans (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm
        · have hge : (N : ℕ) ≤ j.1 + l.1 := not_lt.mp hlt
          have hlt' : j.1 + l.1 - (N : ℕ) < (N : ℕ) := by omega
          let jl : Fin N := ⟨j.1 + l.1 - (N : ℕ), hlt'⟩
          have hmul : ramifiedBasis k N j * ramifiedBasis k N l =
              (PowerSeries.X : PowerSeries k) • ramifiedBasis k N jl := by
            apply ramifiedVal_ext
            simp only [ramifiedVal_mul, ramifiedVal_smul, ramifiedBasis_apply,
              powerSeriesRamify_X, ← pow_add, jl]
            congr 1; omega
          have hpow : ((muNUnit k N ψ : Tˣ) : T) ^ (j.1 + l.1) =
              ((muNUnit k N ψ : Tˣ) : T) ^ jl.1 := by
            have hadd : j.1 + l.1 = (N : ℕ) + jl.1 := by dsimp [jl]; omega
            rw [hadd, pow_add, muNUnit_pow_N, one_mul]
          rw [hmul, map_smul]; simp only [lin, Module.Basis.constr_basis]
          have hstep : (PowerSeries.X : PowerSeries k) •
              (ramifiedBasis k N jl ⊗ₜ[PowerSeries k] (((muNUnit k N ψ : Tˣ) : T) ^ jl.1)) =
              (ramifiedBasis k N j * ramifiedBasis k N l) ⊗ₜ[PowerSeries k]
                ((((muNUnit k N ψ : Tˣ) : T) ^ j.1) * (((muNUnit k N ψ : Tˣ) : T) ^ l.1)) := by
            rw [TensorProduct.smul_tmul', ← hmul, ← pow_add, hpow]
          exact hstep.trans (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm
      intro x y
      have hx : x = ∑ j : Fin N, (ramifiedBasis k N).repr x j • ramifiedBasis k N j :=
        ((ramifiedBasis k N).sum_repr x).symm
      have hy : y = ∑ l : Fin N, (ramifiedBasis k N).repr y l • ramifiedBasis k N l :=
        ((ramifiedBasis k N).sum_repr y).symm
      conv_lhs => rw [hx, hy]
      conv_rhs => rw [hx, hy]
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum,
        map_smul, hbasis])

/-- `ramifyTwistHom` scales the `j`-th basis element `ϖ^j` by `(muNUnit k N ψ) ^ j`. -/
@[simp] theorem ramifyTwistHom_basis (k : Type u) [CommRing k] (N : ℕ+)
    (T : Type u) [CommRing T] [Algebra (PowerSeries k) T]
    (ψ : MuNAlg (PowerSeries k) N →ₐ[PowerSeries k] T) (j : Fin N) :
    ramifyTwistHom k N T ψ (ramifiedBasis k N j) =
      ramifiedBasis k N j ⊗ₜ[PowerSeries k] (((muNUnit k N ψ : Tˣ) : T) ^ j.1) := by
  simp [ramifyTwistHom]

/-- The `μ_N`-action `σ_ψ` on `k[[ϖ]] ⊗_{k[[t]]} T` fixing `1 ⊗ t` and sending
`ϖ^j ⊗ 1 ↦ ϖ^j ⊗ ζ(ψ)^j`. -/
noncomputable def ramifyTwist (k : Type u) [CommRing k] (N : ℕ+)
    (T : Type u) [CommRing T] [Algebra (PowerSeries k) T]
    (ψ : MuNAlg (PowerSeries k) N →ₐ[PowerSeries k] T) :
    (RamifiedPowerSeries k N ⊗[PowerSeries k] T) →ₐ[PowerSeries k]
      (RamifiedPowerSeries k N ⊗[PowerSeries k] T) :=
  Algebra.TensorProduct.lift (ramifyTwistHom k N T ψ)
    Algebra.TensorProduct.includeRight (fun _ _ => Commute.all _ _)

/-- `ramifyTwist` acts on `ramifiedBasis k N j ⊗ₜ t` by multiplying `t` by `(muNUnit k N ψ)^j`. -/
@[simp] theorem ramifyTwist_tmul_basis (k : Type u) [CommRing k] (N : ℕ+)
    (T : Type u) [CommRing T] [Algebra (PowerSeries k) T]
    (ψ : MuNAlg (PowerSeries k) N →ₐ[PowerSeries k] T) (j : Fin N) (t : T) :
    ramifyTwist k N T ψ (ramifiedBasis k N j ⊗ₜ[PowerSeries k] t) =
      ramifiedBasis k N j ⊗ₜ[PowerSeries k] (((muNUnit k N ψ : Tˣ) : T) ^ j.1 * t) := by
  rw [ramifyTwist, Algebra.TensorProduct.lift_tmul, ramifyTwistHom_basis,
    Algebra.TensorProduct.includeRight_apply]
  have h := Algebra.TensorProduct.tmul_mul_tmul (R := PowerSeries k)
    (ramifiedBasis k N j) (1 : RamifiedPowerSeries k N)
    (((muNUnit k N ψ : Tˣ) : T) ^ j.1) t
  rw [mul_one] at h; exact h

/-- `ramifyTwist` fixes pure tensors `1 ⊗ₜ t` from `T`. -/
@[simp] theorem ramifyTwist_includeRight (k : Type u) [CommRing k] (N : ℕ+)
    (T : Type u) [CommRing T] [Algebra (PowerSeries k) T]
    (ψ : MuNAlg (PowerSeries k) N →ₐ[PowerSeries k] T) (t : T) :
    ramifyTwist k N T ψ ((1 : RamifiedPowerSeries k N) ⊗ₜ[PowerSeries k] t) =
      (1 : RamifiedPowerSeries k N) ⊗ₜ[PowerSeries k] t := by simp [ramifyTwist]

/-- The identity point `1` of `μ_N` acts trivially via `ramifyTwist`. -/
theorem ramifyTwist_one (k : Type u) [CommRing k] (N : ℕ+)
    (T : Type u) [CommRing T] [Algebra (PowerSeries k) T] :
    ramifyTwist k N T
        (1 : WithConv (MuNAlg (PowerSeries k) N →ₐ[PowerSeries k] T)).ofConv =
      AlgHom.id (PowerSeries k) _ := by
  apply Algebra.TensorProduct.ext
  · exact AlgHom.toLinearMap_injective ((ramifiedBasis k N).ext fun j => by simp [muNUnit_one])
  · ext t; simp

/-- `ramifyTwist` is compatible with convolution multiplication on `μ_N`-points. -/
theorem ramifyTwist_mul (k : Type u) [CommRing k] (N : ℕ+)
    (T : Type u) [CommRing T] [Algebra (PowerSeries k) T]
    (ψ₁ ψ₂ : WithConv (MuNAlg (PowerSeries k) N →ₐ[PowerSeries k] T)) :
    (ramifyTwist k N T ψ₁.ofConv).comp (ramifyTwist k N T ψ₂.ofConv) =
      ramifyTwist k N T (ψ₁ * ψ₂).ofConv := by
  apply Algebra.TensorProduct.ext
  · exact AlgHom.toLinearMap_injective
      ((ramifiedBasis k N).ext fun j => by simp [muNUnit_mul, mul_pow])
  · ext t; simp

/-- `ramifyTwist` commutes with base change `lTensor` along `φ : T →ₐ[PowerSeries k] T'`. -/
theorem ramifyTwist_comp_lTensor (k : Type u) [CommRing k] (N : ℕ+)
    {T T' : Type u} [CommRing T] [Algebra (PowerSeries k) T]
    [CommRing T'] [Algebra (PowerSeries k) T']
    (φ : T →ₐ[PowerSeries k] T') (ψ : MuNAlg (PowerSeries k) N →ₐ[PowerSeries k] T) :
    ((Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k N)
        (RamifiedPowerSeries k N) φ).restrictScalars (PowerSeries k)).comp
        (ramifyTwist k N T ψ) =
      (ramifyTwist k N T' (φ.comp ψ)).comp
        ((Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k N)
          (RamifiedPowerSeries k N) φ).restrictScalars (PowerSeries k)) := by
  apply Algebra.TensorProduct.ext
  · exact AlgHom.toLinearMap_injective ((ramifiedBasis k N).ext fun j => by simp [muNUnit_comp])
  · ext t; simp

/-- **Fixed-point characterization of `ramifyTwist`**: an element `z ∈ k[[ϖ]] ⊗_{k[[t]]} T` is
fixed by the universal `μ_N`-action over `T ⊗ O[μ_N]` if and only if `z = 1 ⊗ t` for some
`t ∈ T`. -/
theorem ramifyTwist_fixed_iff (k : Type u) [CommRing k] (N : ℕ+)
    (T : Type u) [CommRing T] [Algebra (PowerSeries k) T]
    (z : RamifiedPowerSeries k N ⊗[PowerSeries k] T) :
    ramifyTwist k N (T ⊗[PowerSeries k] MuNAlg (PowerSeries k) N)
        Algebra.TensorProduct.includeRight
        (Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k N)
          (RamifiedPowerSeries k N)
          (Algebra.TensorProduct.includeLeft (R := PowerSeries k) (S := PowerSeries k)
            (A := T) (B := MuNAlg (PowerSeries k) N)) z) =
      Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k N)
        (RamifiedPowerSeries k N)
        (Algebra.TensorProduct.includeLeft (R := PowerSeries k) (S := PowerSeries k)
          (A := T) (B := MuNAlg (PowerSeries k) N)) z ↔
      ∃ t : T, z = (1 : RamifiedPowerSeries k N) ⊗ₜ[PowerSeries k] t := by
  constructor
  · intro hfix
    let coordT (j : Fin N) :
        (RamifiedPowerSeries k N ⊗[PowerSeries k] T) →ₗ[PowerSeries k] T :=
      TensorProduct.lift (LinearMap.lsmul (PowerSeries k) T ∘ₗ ((ramifiedBasis k N).coord j))
    let coordTR (j : Fin N) :
        (RamifiedPowerSeries k N ⊗[PowerSeries k]
          (T ⊗[PowerSeries k] MuNAlg (PowerSeries k) N)) →ₗ[PowerSeries k]
          (T ⊗[PowerSeries k] MuNAlg (PowerSeries k) N) :=
      TensorProduct.lift (LinearMap.lsmul (PowerSeries k) _ ∘ₗ ((ramifiedBasis k N).coord j))
    have hdecomp_all : ∀ w : RamifiedPowerSeries k N ⊗[PowerSeries k] T,
        w = ∑ j : Fin N, ramifiedBasis k N j ⊗ₜ[PowerSeries k] coordT j w := by
      intro w
      induction w using TensorProduct.inductionOn with
      | add u v hu hv =>
        simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]; rw [← hu, ← hv]
      | tmul r t =>
        have hr := ((ramifiedBasis k N).sum_repr r).symm
        conv_lhs => rw [hr]
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [TensorProduct.smul_tmul]; rfl
    have hdecomp := hdecomp_all z
    have hzero : ∀ j : Fin N, j ≠ ⟨0, N.pos⟩ → coordT j z = 0 := by
      intro j hj
      have hstep := congrArg (coordTR j) hfix
      have hL : coordTR j (ramifyTwist k N (T ⊗[PowerSeries k] MuNAlg (PowerSeries k) N)
          Algebra.TensorProduct.includeRight
          (Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k N)
            (RamifiedPowerSeries k N)
            (Algebra.TensorProduct.includeLeft (R := PowerSeries k) (S := PowerSeries k)
              (A := T) (B := MuNAlg (PowerSeries k) N)) z)) =
          coordT j z ⊗ₜ[PowerSeries k]
            MonoidAlgebra.single (Multiplicative.ofAdd (j.1 : ZMod N)) (1 : PowerSeries k) := by
        conv_lhs => rw [hdecomp]
        rw [map_sum, map_sum, map_sum, Finset.sum_eq_single j]
        · simp only [ramified_lTensor_tmul, Algebra.TensorProduct.includeLeft_apply,
            ramifyTwist_tmul_basis, muNUnit_pow_nat, Algebra.TensorProduct.includeRight_apply,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
          simp [coordTR, Module.Basis.coord_apply]
        · intro l _ hlj
          simp only [ramified_lTensor_tmul, Algebra.TensorProduct.includeLeft_apply,
            ramifyTwist_tmul_basis]
          simp [coordTR, Module.Basis.coord_apply, Finsupp.single_eq_of_ne hlj.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hR : coordTR j (Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k N)
          (RamifiedPowerSeries k N)
          (Algebra.TensorProduct.includeLeft (R := PowerSeries k) (S := PowerSeries k)
            (A := T) (B := MuNAlg (PowerSeries k) N)) z) =
          coordT j z ⊗ₜ[PowerSeries k] (1 : MuNAlg (PowerSeries k) N) := by
        conv_lhs => rw [hdecomp]
        rw [map_sum, map_sum, Finset.sum_eq_single j]
        · simp [coordTR, Module.Basis.coord_apply]
        · intro l _ hlj
          simp only [ramified_lTensor_tmul]
          simp [coordTR, Module.Basis.coord_apply, Finsupp.single_eq_of_ne hlj.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hL, hR] at hstep
      have hcoeff := congrArg
        (LinearMap.tensorComponent (Comodule.monoidCoeff (PowerSeries k) (MuNChar N)
          (Multiplicative.ofAdd (j.1 : ZMod N)))) hstep
      simp only [LinearMap.tensorComponent_tmul, Comodule.monoidCoeff_apply,
        MonoidAlgebra.one_def, MonoidAlgebra.coeff_single] at hcoeff
      have hne : Multiplicative.ofAdd (j.1 : ZMod N) ≠ (1 : MuNChar N) := by
        intro heq; apply hj; apply Fin.ext
        have h0 : (j.1 : ZMod N) = 0 := Multiplicative.ofAdd.injective heq
        rw [ZMod.natCast_eq_zero_iff] at h0
        exact Nat.eq_zero_of_dvd_of_lt h0 j.2
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, one_smul, zero_smul] at hcoeff
      exact hcoeff
    refine ⟨coordT ⟨0, N.pos⟩ z, ?_⟩
    conv_lhs => rw [hdecomp]
    rw [Finset.sum_eq_single ⟨0, N.pos⟩]
    · rw [ramifiedBasis_zero]
    · intro j _ hj; rw [hzero j hj, TensorProduct.tmul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rintro ⟨t, rfl⟩; simp

end RamifyTwist

/-! ### 3. Weil Restriction and Twisted Conjugation Coaction -/

section WeilRestriction

/-- Smoothness of `chevalleyHopfAlg D` over `ℤ`, registered as a scoped instance. -/
scoped instance instSmoothChevalleyHopfAlg (D : t.ChevalleyDatum ht) :
    Algebra.Smooth ℤ (chevalleyHopfAlg D) :=
  smooth_chevalleyHopfAlg D

private theorem smooth_baseChange_commHopfAlgCat {R : Type} [CommRing R]
    (H : _root_.CommHopfAlgCat.{0} R) (S : Type u) [CommRing S] [Algebra R S]
    [Algebra.Smooth R H] :
    Algebra.Smooth S (TauCeti.CommHopfAlgCat.baseChange (K := S) H) := by
  have hbase : Algebra.Smooth S (S ⊗[R] H) := Algebra.Smooth.baseChange R H S
  exact Algebra.Smooth.of_equiv (_root_.CommHopfAlgCat.baseChangeAlgEquiv (K := S) H).symm

/-- Base change of `chevalleyHopfAlg D` to `RamifiedPowerSeries k (facetDenom x)`. -/
noncomputable abbrev weilTarget (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) : Type u :=
  TauCeti.CommHopfAlgCat.baseChange (K := RamifiedPowerSeries k (facetDenom x))
    (chevalleyHopfAlg D)

/-- Smoothness of `weilTarget k D x` over `RamifiedPowerSeries k (facetDenom x)`. -/
scoped instance instSmoothWeilTarget (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) :
    Algebra.Smooth (RamifiedPowerSeries k (facetDenom x)) (weilTarget k D x) :=
  smooth_baseChange_commHopfAlgCat (chevalleyHopfAlg D) (RamifiedPowerSeries k (facetDenom x))

/-- The Weil restriction `Res_{k[[ϖ]]/k[[t]]} G_{D, k[[ϖ]]}` coordinate Hopf algebra over
`PowerSeries k`. -/
noncomputable abbrev weilAlg (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) : Type u :=
  TauCeti.Algebra.WeilRestriction (PowerSeries k) (RamifiedPowerSeries k (facetDenom x))
    (weilTarget k D x)

/-- Pushforward of `D`-points along any ring homomorphism `φ : A →+* B`. -/
noncomputable def chevalleyPointsMap (D : t.ChevalleyDatum ht) {A B : Type u}
    [CommRing A] [CommRing B] (φ : A →+* B) : D.points A →* D.points B :=
  (D.pointsPresentation A).map (D.pointsPresentation B) φ

/-- Coercion of `chevalleyPointsMap D φ g` to `GL` equals `Matrix.GeneralLinearGroup.map φ g`. -/
@[simp] theorem coe_chevalleyPointsMap (D : t.ChevalleyDatum ht) {A B : Type u}
    [CommRing A] [CommRing B] (φ : A →+* B) (g : D.points A) :
    (chevalleyPointsMap D φ g : Matrix.GeneralLinearGroup (Fin D.dim) B) =
      Matrix.GeneralLinearGroup.map φ (g : Matrix.GeneralLinearGroup (Fin D.dim) A) :=
  GeneralLinear.IntegralPointsPresentation.coe_map
    (D.pointsPresentation A) (D.pointsPresentation B) φ g

/-- `chevalleyPointsMap D` sends the identity ring homomorphism to the identity monoid hom. -/
theorem chevalleyPointsMap_id (D : t.ChevalleyDatum ht) {A : Type u} [CommRing A] :
    chevalleyPointsMap D (RingHom.id A) = MonoidHom.id (D.points A) :=
  GeneralLinear.IntegralPointsPresentation.map_id _

/-- `chevalleyPointsMap D` is functorial under composition of ring homomorphisms. -/
theorem chevalleyPointsMap_comp (D : t.ChevalleyDatum ht) {A B C : Type u}
    [CommRing A] [CommRing B] [CommRing C] (ψ : B →+* C) (φ : A →+* B) :
    chevalleyPointsMap D (ψ.comp φ) =
      (chevalleyPointsMap D ψ).comp (chevalleyPointsMap D φ) := by ext g i j; simp

/-- `chevalleyPointsMap D φ` maps diagonal torus points coordinatewise by `Units.map φ`. -/
theorem chevalleyPointsMap_torusPoints (D : t.ChevalleyDatum ht) {A B : Type u}
    [CommRing A] [CommRing B] (φ : A →+* B) (c : Fin t.rank → Aˣ) :
    chevalleyPointsMap D φ (D.torusPoints A c) =
      D.torusPoints B (fun r => Units.map φ.toMonoidHom (c r)) :=
  Subtype.ext (by rw [coe_chevalleyPointsMap]; exact map_torusPoints_eq D φ c)

/-- `chevalleyPointsMap D φ` is injective whenever `φ` is injective. -/
theorem chevalleyPointsMap_injective (D : t.ChevalleyDatum ht) {A B : Type u}
    [CommRing A] [CommRing B] {φ : A →+* B} (hφ : Function.Injective φ) :
    Function.Injective (chevalleyPointsMap D φ) := fun _ _ h =>
  Subtype.ext <| Matrix.GeneralLinearGroup.map_injective hφ <| by
    rw [← coe_chevalleyPointsMap, ← coe_chevalleyPointsMap, h]

/-- Naturality of `(D.pointsPresentation _).mulEquiv.symm` along `chevalleyPointsMap D φ`. -/
theorem pointsPresentation_mulEquiv_symm_map (D : t.ChevalleyDatum ht) {A B : CommAlgCat.{u} ℤ}
    (φ : A →+* B) (g : D.points A) (h : chevalleyHopfAlg D) :
    ((D.pointsPresentation B).mulEquiv.symm
        (chevalleyPointsMap D φ g)).ofConv h =
      φ (((D.pointsPresentation A).mulEquiv.symm g).ofConv h) := by
  obtain ⟨F, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective
    (GeneralLinear.coordinateHopfAlgebra ℤ D.dim) (chevalleyDefiningIdeal D) h
  have hA := congrArg (fun p => p.ofConv F)
    ((D.pointsPresentation A).quotientPointsHom_mulEquiv_symm g)
  have hB := congrArg (fun p => p.ofConv F)
    ((D.pointsPresentation B).quotientPointsHom_mulEquiv_symm
      (chevalleyPointsMap D φ g))
  rw [CommHopfAlgCat.quotientPointsHom_apply_apply] at hA hB
  rw [coe_chevalleyPointsMap] at hB
  let φAlg : A →ₐ[ℤ] B := { φ with commutes' := fun n => by simp }
  have hnat := congrArg (fun p => p.ofConv F)
    (GeneralLinear.mapValue_pointsMulEquiv_symm_apply (R := ℤ) (n := D.dim) φAlg
      (g : Matrix.GeneralLinearGroup (Fin D.dim) A))
  rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply] at hnat
  exact hB.trans (hnat.symm.trans (congrArg φ hA.symm))

/-- Identification of `T`-points of `weilAlg k D x` with `D.points (O_N ⊗[O] T)`. -/
noncomputable def weilPointsEquiv (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (T : Type u) [CommRing T] [Algebra (PowerSeries k) T] :
    WithConv (weilAlg k D x →ₐ[PowerSeries k] T) ≃*
      D.points (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T) :=
  (TauCeti.Algebra.WeilRestriction.pointsMulEquiv (PowerSeries k)
      (RamifiedPowerSeries k (facetDenom x)) (weilTarget k D x) T).trans <|
    (TauCeti.CommHopfAlgCat.baseChangePointsMulEquiv (k := ℤ)
        (K := RamifiedPowerSeries k (facetDenom x))
        (A := CommAlgCat.of (RamifiedPowerSeries k (facetDenom x))
          (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T))
        (chevalleyHopfAlg D)).trans
      (D.pointsPresentation
        (CommAlgCat.restrictScalarsObj (algebraMap ℤ (RamifiedPowerSeries k (facetDenom x)))
          (CommAlgCat.of (RamifiedPowerSeries k (facetDenom x))
            (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T)))).mulEquiv

/-- Naturality of `weilPointsEquiv` under `PowerSeries k`-algebra homomorphisms. -/
theorem weilPointsEquiv_naturality (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) {T T' : Type u} [CommRing T] [Algebra (PowerSeries k) T]
    [CommRing T'] [Algebra (PowerSeries k) T']
    (φ : T →ₐ[PowerSeries k] T') (f : WithConv (weilAlg k D x →ₐ[PowerSeries k] T)) :
    weilPointsEquiv k D x T' (toConv (φ.comp f.ofConv)) =
      chevalleyPointsMap D
        (Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k (facetDenom x))
          (RamifiedPowerSeries k (facetDenom x)) φ).toRingHom
        (weilPointsEquiv k D x T f) := by
  let O_N := RamifiedPowerSeries k (facetDenom x)
  let A : CommAlgCat.{u} ℤ := CommAlgCat.restrictScalarsObj (algebraMap ℤ O_N)
    (CommAlgCat.of O_N (O_N ⊗[PowerSeries k] T))
  let B : CommAlgCat.{u} ℤ := CommAlgCat.restrictScalarsObj (algebraMap ℤ O_N)
    (CommAlgCat.of O_N (O_N ⊗[PowerSeries k] T'))
  apply (D.pointsPresentation B).mulEquiv.symm.injective
  apply WithConv.ofConv_injective; apply DFunLike.ext; intro h
  rw [pointsPresentation_mulEquiv_symm_map D (A := A) (B := B)]
  have hnat := TauCeti.Algebra.WeilRestriction.pointsMulEquiv_naturality (A := PowerSeries k)
    (B := O_N) (H := weilTarget k D x) φ f
  dsimp only [A, B, O_N] at hnat ⊢
  simp only [weilPointsEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, hnat]
  rw [TauCeti.CommHopfAlgCat.baseChangePointsMulEquiv_apply_apply,
    TauCeti.CommHopfAlgCat.baseChangePointsMulEquiv_apply_apply]; rfl

/-- Diagonal torus element `δ_ζ ∈ D.points (O_N ⊗[O] T)` attached to `ψ : O[μ_N] → T`. -/
noncomputable def facetTorusAt (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (T : Type u) [CommRing T] [Algebra (PowerSeries k) T]
    (ψ : MuNAlg (PowerSeries k) (facetDenom x) →ₐ[PowerSeries k] T) :
    D.points (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T) :=
  let incR : T →ₐ[PowerSeries k]
      (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T) :=
    Algebra.TensorProduct.includeRight
  D.torusPoints (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T) fun r =>
    (Units.map incR.toRingHom.toMonoidHom (muNUnit k (facetDenom x) ψ)) ^ facetCocharVec D x r

/-- Definitional unfolding of `facetTorusAt` in terms of `D.torusPoints` and `muNUnit`. -/
theorem facetTorusAt_def (k : Type u) [Field k] (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ)
    (T : Type u) [CommRing T] [Algebra (PowerSeries k) T]
    (ψ : MuNAlg (PowerSeries k) (facetDenom x) →ₐ[PowerSeries k] T) :
    facetTorusAt k D x T ψ =
      D.torusPoints (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T) fun r =>
        (Units.map (Algebra.TensorProduct.includeRight (R := PowerSeries k)
          (A := RamifiedPowerSeries k (facetDenom x)) (B := T)).toRingHom.toMonoidHom
            (muNUnit k (facetDenom x) ψ)) ^ facetCocharVec D x r := by rfl

/-- `facetTorusAt` evaluates to `1` at the counit point `1` of `μ_N`. -/
theorem facetTorusAt_one (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (T : Type u) [CommRing T] [Algebra (PowerSeries k) T] :
    facetTorusAt k D x T
        (1 : WithConv (MuNAlg (PowerSeries k) (facetDenom x) →ₐ[PowerSeries k] T)).ofConv =
      1 := by
  rw [facetTorusAt]; simp only [muNUnit_one, map_one, one_zpow]; exact map_one (D.torusPoints _)

/-- `facetTorusAt` is multiplicative in the convolution product on `μ_N`-points. -/
theorem facetTorusAt_mul (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (T : Type u) [CommRing T] [Algebra (PowerSeries k) T]
    (ψ₁ ψ₂ : WithConv (MuNAlg (PowerSeries k) (facetDenom x) →ₐ[PowerSeries k] T)) :
    facetTorusAt k D x T (ψ₁ * ψ₂).ofConv =
      facetTorusAt k D x T ψ₁.ofConv * facetTorusAt k D x T ψ₂.ofConv := by
  rw [facetTorusAt, facetTorusAt, facetTorusAt, ← map_mul]
  congr 1; ext r; simp [muNUnit_mul, mul_zpow]

/-- `facetTorusAt` is natural with respect to `PowerSeries k`-algebra homomorphisms. -/
theorem facetTorusAt_natural (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) {T T' : Type u} [CommRing T] [Algebra (PowerSeries k) T]
    [CommRing T'] [Algebra (PowerSeries k) T']
    (φ : T →ₐ[PowerSeries k] T')
    (ψ : MuNAlg (PowerSeries k) (facetDenom x) →ₐ[PowerSeries k] T) :
    chevalleyPointsMap D
        (Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k (facetDenom x))
          (RamifiedPowerSeries k (facetDenom x)) φ).toRingHom
        (facetTorusAt k D x T ψ) =
      facetTorusAt k D x T' (φ.comp ψ) := by
  rw [facetTorusAt, chevalleyPointsMap_torusPoints, facetTorusAt]
  refine congrArg (D.torusPoints _) (funext fun r => ?_); rw [map_zpow]; congr 1

/-- The `ramifyTwist` action fixes every diagonal torus element `facetTorusAt k D x T ψ₂`. -/
theorem chevalleyPointsMap_ramifyTwist_facetTorusAt (k : Type u) [Field k]
    (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ)
    (T : Type u) [CommRing T] [Algebra (PowerSeries k) T]
    (ψ₁ ψ₂ : MuNAlg (PowerSeries k) (facetDenom x) →ₐ[PowerSeries k] T) :
    chevalleyPointsMap D (ramifyTwist k (facetDenom x) T ψ₁).toRingHom
        (facetTorusAt k D x T ψ₂) =
      facetTorusAt k D x T ψ₂ := by
  rw [facetTorusAt, chevalleyPointsMap_torusPoints]
  refine congrArg (D.torusPoints _) (funext fun r => ?_)
  rw [map_zpow]; congr 1; exact Units.ext (ramifyTwist_includeRight k (facetDenom x) T ψ₁ _)

/-- The twisted `μ_N`-action `g ↦ δ_ψ⁻¹ * σ_ψ(g) * δ_ψ` as a group endomorphism of
`D.points (O_N ⊗[O] T)`. -/
noncomputable def twistAct (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (T : Type u) [CommRing T] [Algebra (PowerSeries k) T]
    (ψ : MuNAlg (PowerSeries k) (facetDenom x) →ₐ[PowerSeries k] T) :
    D.points (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T) →*
      D.points (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T) :=
  (MulAut.conj (facetTorusAt k D x T ψ)⁻¹).toMonoidHom.comp
    (chevalleyPointsMap D (ramifyTwist k (facetDenom x) T ψ).toRingHom)

/-- Evaluation formula `twistAct k D x T ψ g = δ_ψ⁻¹ * σ_ψ(g) * δ_ψ`. -/
@[simp] theorem twistAct_apply (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (T : Type u) [CommRing T] [Algebra (PowerSeries k) T]
    (ψ : MuNAlg (PowerSeries k) (facetDenom x) →ₐ[PowerSeries k] T)
    (g : D.points (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T)) :
    twistAct k D x T ψ g =
      (facetTorusAt k D x T ψ)⁻¹ *
        chevalleyPointsMap D (ramifyTwist k (facetDenom x) T ψ).toRingHom g *
        facetTorusAt k D x T ψ := by simp [twistAct]

/-- The identity point `1` of `μ_N` acts trivially via `twistAct`. -/
theorem twistAct_one (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (T : Type u) [CommRing T] [Algebra (PowerSeries k) T]
    (g : D.points (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T)) :
    twistAct k D x T
        (1 : WithConv (MuNAlg (PowerSeries k) (facetDenom x) →ₐ[PowerSeries k] T)).ofConv g =
      g := by
  rw [twistAct_apply, facetTorusAt_one, inv_one, one_mul, mul_one, ramifyTwist_one]
  exact congrFun (congrArg DFunLike.coe (chevalleyPointsMap_id D)) g

/-- `twistAct` defines a right action for convolution multiplication on `μ_N`-points. -/
theorem twistAct_mul (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (T : Type u) [CommRing T] [Algebra (PowerSeries k) T]
    (ψ₁ ψ₂ : WithConv (MuNAlg (PowerSeries k) (facetDenom x) →ₐ[PowerSeries k] T))
    (g : D.points (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T)) :
    twistAct k D x T ψ₂.ofConv (twistAct k D x T ψ₁.ofConv g) =
      twistAct k D x T (ψ₁ * ψ₂).ofConv g := by
  have hrc : (ramifyTwist k (facetDenom x) T ψ₂.ofConv).toRingHom.comp
      (ramifyTwist k (facetDenom x) T ψ₁.ofConv).toRingHom =
      (ramifyTwist k (facetDenom x) T (ψ₁ * ψ₂).ofConv).toRingHom := by
    have hcomm : ψ₂ * ψ₁ = ψ₁ * ψ₂ := (Commute.all ψ₂ ψ₁).eq
    rw [← hcomm, ← ramifyTwist_mul]; rfl
  rw [twistAct_apply, twistAct_apply, twistAct_apply, map_mul, map_mul, map_inv,
    chevalleyPointsMap_ramifyTwist_facetTorusAt, ← MonoidHom.comp_apply,
    ← chevalleyPointsMap_comp, hrc, facetTorusAt_mul]
  group

/-- `twistAct` is natural with respect to base change along `φ : T →ₐ[PowerSeries k] T'`. -/
theorem twistAct_natural (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) {T T' : Type u} [CommRing T] [Algebra (PowerSeries k) T]
    [CommRing T'] [Algebra (PowerSeries k) T']
    (φ : T →ₐ[PowerSeries k] T')
    (ψ : MuNAlg (PowerSeries k) (facetDenom x) →ₐ[PowerSeries k] T)
    (g : D.points (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T)) :
    chevalleyPointsMap D
        (Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k (facetDenom x))
          (RamifiedPowerSeries k (facetDenom x)) φ).toRingHom
        (twistAct k D x T ψ g) =
      twistAct k D x T' (φ.comp ψ)
        (chevalleyPointsMap D
          (Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k (facetDenom x))
            (RamifiedPowerSeries k (facetDenom x)) φ).toRingHom g) := by
  have hrc : (Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k (facetDenom x))
        (RamifiedPowerSeries k (facetDenom x)) φ).toRingHom.comp
        (ramifyTwist k (facetDenom x) T ψ).toRingHom =
      (ramifyTwist k (facetDenom x) T' (φ.comp ψ)).toRingHom.comp
        (Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k (facetDenom x))
          (RamifiedPowerSeries k (facetDenom x)) φ).toRingHom :=
    congrArg AlgHom.toRingHom (ramifyTwist_comp_lTensor k (facetDenom x) φ ψ)
  rw [twistAct_apply, twistAct_apply, map_mul, map_mul, map_inv, facetTorusAt_natural,
    ← MonoidHom.comp_apply, ← chevalleyPointsMap_comp, hrc, chevalleyPointsMap_comp,
    MonoidHom.comp_apply]

/-! #### Abstract Yoneda helpers (keep `W` opaque to avoid `WeilRestriction` unfolding) -/

private noncomputable def yonedaCoactAlgHom {O W R : Type u} [CommRing O] [CommRing W]
    [Algebra O W] [CommRing R] [Bialgebra O R]
    {G : (T : Type u) → [CommRing T] → [Algebra O T] → Type u}
    (pts : ∀ (T : Type u) [CommRing T] [Algebra O T], WithConv (W →ₐ[O] T) ≃ G T)
    (act : ∀ (T : Type u) [CommRing T] [Algebra O T], (R →ₐ[O] T) → G T → G T) :
    W →ₐ[O] (W ⊗[O] R) :=
  ((pts (W ⊗[O] R)).symm
    (act (W ⊗[O] R) Algebra.TensorProduct.includeRight
      (pts (W ⊗[O] R) (toConv Algebra.TensorProduct.includeLeft)))).ofConv

private theorem comp_yonedaCoactAlgHom {O W R : Type u} [CommRing O] [CommRing W]
    [Algebra O W] [CommRing R] [Bialgebra O R]
    {G : (T : Type u) → [CommRing T] → [Algebra O T] → Type u}
    (mapG : ∀ {T T' : Type u} [CommRing T] [Algebra O T] [CommRing T'] [Algebra O T'],
      (T →ₐ[O] T') → G T → G T')
    (pts : ∀ (T : Type u) [CommRing T] [Algebra O T], WithConv (W →ₐ[O] T) ≃ G T)
    (pts_nat : ∀ {T T' : Type u} [CommRing T] [Algebra O T] [CommRing T'] [Algebra O T']
      (φ : T →ₐ[O] T') (f : WithConv (W →ₐ[O] T)),
      pts T' (toConv (φ.comp f.ofConv)) = mapG φ (pts T f))
    (act : ∀ (T : Type u) [CommRing T] [Algebra O T], (R →ₐ[O] T) → G T → G T)
    (act_nat : ∀ {T T' : Type u} [CommRing T] [Algebra O T] [CommRing T'] [Algebra O T']
      (φ : T →ₐ[O] T') (ψ : R →ₐ[O] T) (g : G T),
      mapG φ (act T ψ g) = act T' (φ.comp ψ) (mapG φ g))
    {T : Type u} [CommRing T] [Algebra O T] (φ : (W ⊗[O] R) →ₐ[O] T) :
    pts T (toConv (φ.comp (yonedaCoactAlgHom pts act))) =
      act T (φ.comp Algebra.TensorProduct.includeRight)
        (pts T (toConv (φ.comp Algebra.TensorProduct.includeLeft))) := by
  have h1 := pts_nat φ (toConv (yonedaCoactAlgHom pts act))
  rw [ofConv_toConv] at h1
  rw [h1]
  have h2 : pts (W ⊗[O] R) (toConv (yonedaCoactAlgHom pts act)) =
      act (W ⊗[O] R) Algebra.TensorProduct.includeRight
        (pts (W ⊗[O] R) (toConv Algebra.TensorProduct.includeLeft)) := by
    rw [yonedaCoactAlgHom, toConv_ofConv, Equiv.apply_symm_apply]
  rw [h2, act_nat, ← pts_nat]

@[implicit_reducible]
private noncomputable def yonedaComoduleAlgebra {O W R : Type u} [CommRing O] [CommRing W]
    [Algebra O W] [CommRing R] [Bialgebra O R]
    {G : (T : Type u) → [CommRing T] → [Algebra O T] → Type u}
    (mapG : ∀ {T T' : Type u} [CommRing T] [Algebra O T] [CommRing T'] [Algebra O T'],
      (T →ₐ[O] T') → G T → G T')
    (pts : ∀ (T : Type u) [CommRing T] [Algebra O T], WithConv (W →ₐ[O] T) ≃ G T)
    (pts_nat : ∀ {T T' : Type u} [CommRing T] [Algebra O T] [CommRing T'] [Algebra O T']
      (φ : T →ₐ[O] T') (f : WithConv (W →ₐ[O] T)),
      pts T' (toConv (φ.comp f.ofConv)) = mapG φ (pts T f))
    (act : ∀ (T : Type u) [CommRing T] [Algebra O T], (R →ₐ[O] T) → G T → G T)
    (act_one : ∀ (T : Type u) [CommRing T] [Algebra O T] (g : G T),
      act T (1 : WithConv (R →ₐ[O] T)).ofConv g = g)
    (act_mul : ∀ (T : Type u) [CommRing T] [Algebra O T]
      (ψ₁ ψ₂ : WithConv (R →ₐ[O] T)) (g : G T),
      act T ψ₂.ofConv (act T ψ₁.ofConv g) = act T (ψ₁ * ψ₂).ofConv g)
    (act_nat : ∀ {T T' : Type u} [CommRing T] [Algebra O T] [CommRing T'] [Algebra O T']
      (φ : T →ₐ[O] T') (ψ : R →ₐ[O] T) (g : G T),
      mapG φ (act T ψ g) = act T' (φ.comp ψ) (mapG φ g)) :
    TauCeti.ComoduleAlgebra O R W where
  coact := (yonedaCoactAlgHom pts act).toLinearMap
  coassoc := by
    let T := W ⊗[O] (R ⊗[O] R)
    let ρ := yonedaCoactAlgHom pts act
    have halg : (Algebra.TensorProduct.assoc O O O W R R).toAlgHom.comp
        ((Algebra.TensorProduct.map ρ (AlgHom.id O R)).comp ρ) =
        (Algebra.TensorProduct.map (AlgHom.id O W) (Bialgebra.comulAlgHom O R)).comp ρ := by
      apply WithConv.toConv_injective
      apply (pts T).injective
      let ψ' : (W ⊗[O] R) ⊗[O] R →ₐ[O] T :=
        (Algebra.TensorProduct.assoc O O O W R R).toAlgHom
      let g := pts T (toConv (Algebra.TensorProduct.includeLeft : W →ₐ[O] T))
      let u₁ : WithConv (R →ₐ[O] T) :=
        toConv ((Algebra.TensorProduct.includeRight : R ⊗[O] R →ₐ[O] T).comp
          Algebra.TensorProduct.includeLeft)
      let u₂ : WithConv (R →ₐ[O] T) :=
        toConv ((Algebra.TensorProduct.includeRight : R ⊗[O] R →ₐ[O] T).comp
          Algebra.TensorProduct.includeRight)
      have hL : pts T (toConv (ψ'.comp ((Algebra.TensorProduct.map ρ (AlgHom.id O R)).comp ρ))) =
          act T u₂.ofConv (act T u₁.ofConv g) := by
        rw [← AlgHom.comp_assoc, comp_yonedaCoactAlgHom mapG pts pts_nat act act_nat]
        have hR2 : (ψ'.comp (Algebra.TensorProduct.map ρ (AlgHom.id O R))).comp
            Algebra.TensorProduct.includeRight = u₂.ofConv := by
          ext p; simp [ψ', u₂, Algebra.TensorProduct.one_def]
        have hL2 : (ψ'.comp (Algebra.TensorProduct.map ρ (AlgHom.id O R))).comp
            Algebra.TensorProduct.includeLeft =
            (ψ'.comp Algebra.TensorProduct.includeLeft).comp ρ := by
          rw [AlgHom.comp_assoc, Algebra.TensorProduct.map_comp_includeLeft, AlgHom.comp_assoc]
        rw [hR2, hL2, comp_yonedaCoactAlgHom mapG pts pts_nat act act_nat]
        have hR1 : (ψ'.comp Algebra.TensorProduct.includeLeft).comp
            Algebra.TensorProduct.includeRight = u₁.ofConv := by
          ext p; simp [ψ', u₁]
        have hL1 : (ψ'.comp Algebra.TensorProduct.includeLeft).comp
            Algebra.TensorProduct.includeLeft = Algebra.TensorProduct.includeLeft := by
          ext w
          simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, ψ']
          rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.one_def]
          rfl
        rw [hR1, hL1]
      have hR : pts T
          (toConv ((Algebra.TensorProduct.map (AlgHom.id O W) (Bialgebra.comulAlgHom O R)).comp
            ρ)) = act T (u₁ * u₂).ofConv g := by
        rw [comp_yonedaCoactAlgHom mapG pts pts_nat act act_nat]
        have hcomul : (Algebra.TensorProduct.map (AlgHom.id O W)
            (Bialgebra.comulAlgHom O R)).comp Algebra.TensorProduct.includeRight =
            (u₁ * u₂).ofConv := by
          apply WithConv.toConv_injective
          rw [toConv_ofConv, Algebra.TensorProduct.map_comp_includeRight]
          exact Bialgebra.toConv_comp_comulAlgHom
            (Algebra.TensorProduct.includeRight : R ⊗[O] R →ₐ[O] T)
        have hleft : (Algebra.TensorProduct.map (AlgHom.id O W)
            (Bialgebra.comulAlgHom O R)).comp Algebra.TensorProduct.includeLeft =
            Algebra.TensorProduct.includeLeft := by
          rw [Algebra.TensorProduct.map_comp_includeLeft, AlgHom.comp_id]
        rw [hcomul, hleft]
      rw [hL, hR, act_mul]
    have hmap_r : ∀ z : W ⊗[O] R,
        Algebra.TensorProduct.map ρ (AlgHom.id O R) z = LinearMap.rTensor R ρ.toLinearMap z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul w r => rfl
      | add u v hu hv => simp [hu, hv]
    have hmap_l : ∀ z : W ⊗[O] R,
        Algebra.TensorProduct.map (AlgHom.id O W) (Bialgebra.comulAlgHom O R) z =
          LinearMap.lTensor W CoalgebraStruct.comul z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul w r => rfl
      | add u v hu hv => simp [hu, hv]
    have hassoc : ∀ z : (W ⊗[O] R) ⊗[O] R,
        (Algebra.TensorProduct.assoc O O O W R R).toAlgHom z = TensorProduct.assoc O W R R z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul wr r₂ =>
        induction wr using TensorProduct.inductionOn with
        | tmul w r₁ => rfl
        | add u v hu hv => rw [TensorProduct.add_tmul, map_add, map_add, hu, hv]
      | add u v hu hv => rw [map_add, map_add, hu, hv]
    refine LinearMap.ext fun a => ?_
    have ha := AlgHom.congr_fun halg a
    simp only [AlgHom.comp_apply] at ha
    rw [hassoc, hmap_r, hmap_l] at ha
    exact ha
  lTensor_counit_comp_coact := by
    let ρ := yonedaCoactAlgHom pts act
    have halg : (Algebra.TensorProduct.map (AlgHom.id O W) (Bialgebra.counitAlgHom O R)).comp ρ =
        Algebra.TensorProduct.includeLeft := by
      apply WithConv.toConv_injective
      apply (pts (W ⊗[O] O)).injective
      rw [comp_yonedaCoactAlgHom mapG pts pts_nat act act_nat]
      have hone : (Algebra.TensorProduct.map (AlgHom.id O W) (Bialgebra.counitAlgHom O R)).comp
          Algebra.TensorProduct.includeRight = (1 : WithConv (R →ₐ[O] W ⊗[O] O)).ofConv := by
        ext p
        rw [AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Bialgebra.counitAlgHom_apply,
          AlgHom.convOne_apply, Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
          TensorProduct.smul_tmul', TensorProduct.smul_tmul, smul_eq_mul, mul_one]
      have hleft : (Algebra.TensorProduct.map (AlgHom.id O W) (Bialgebra.counitAlgHom O R)).comp
          Algebra.TensorProduct.includeLeft = Algebra.TensorProduct.includeLeft := by
        rw [Algebra.TensorProduct.map_comp_includeLeft, AlgHom.comp_id]
      rw [hone, hleft, act_one]
    have hmap_c : ∀ z : W ⊗[O] R,
        Algebra.TensorProduct.map (AlgHom.id O W) (Bialgebra.counitAlgHom O R) z =
          LinearMap.lTensor W CoalgebraStruct.counit z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul w r => rfl
      | add u v hu hv => simp [hu, hv]
    refine LinearMap.ext fun a => ?_
    have ha := AlgHom.congr_fun halg a
    rw [AlgHom.comp_apply, hmap_c] at ha
    exact ha
  coact_one := map_one (yonedaCoactAlgHom pts act)
  coact_mul := map_mul (yonedaCoactAlgHom pts act)

private theorem yonedaFixedIdeal_le_ker_iff {O W : Type u} {M : Type} [CommRing O] [CommRing W]
    [Algebra O W] [CommMonoid M]
    {G : (T : Type u) → [CommRing T] → [Algebra O T] → Type u}
    (mapG : ∀ {T T' : Type u} [CommRing T] [Algebra O T] [CommRing T'] [Algebra O T'],
      (T →ₐ[O] T') → G T → G T')
    (pts : ∀ (T : Type u) [CommRing T] [Algebra O T], WithConv (W →ₐ[O] T) ≃ G T)
    (pts_nat : ∀ {T T' : Type u} [CommRing T] [Algebra O T] [CommRing T'] [Algebra O T']
      (φ : T →ₐ[O] T') (f : WithConv (W →ₐ[O] T)),
      pts T' (toConv (φ.comp f.ofConv)) = mapG φ (pts T f))
    (act : ∀ (T : Type u) [CommRing T] [Algebra O T],
      (MonoidAlgebra O M →ₐ[O] T) → G T → G T)
    (act_one : ∀ (T : Type u) [CommRing T] [Algebra O T] (g : G T),
      act T (1 : WithConv (MonoidAlgebra O M →ₐ[O] T)).ofConv g = g)
    (act_mul : ∀ (T : Type u) [CommRing T] [Algebra O T]
      (ψ₁ ψ₂ : WithConv (MonoidAlgebra O M →ₐ[O] T)) (g : G T),
      act T ψ₂.ofConv (act T ψ₁.ofConv g) = act T (ψ₁ * ψ₂).ofConv g)
    (act_nat : ∀ {T T' : Type u} [CommRing T] [Algebra O T] [CommRing T'] [Algebra O T']
      (φ : T →ₐ[O] T') (ψ : MonoidAlgebra O M →ₐ[O] T) (g : G T),
      mapG φ (act T ψ g) = act T' (φ.comp ψ) (mapG φ g))
    {T : Type u} [CommRing T] [Algebra O T] (f : W →ₐ[O] T) :
    let _ := yonedaComoduleAlgebra mapG pts pts_nat act act_one act_mul act_nat
    TauCeti.Comodule.fixedPointIdeal O M W ≤ RingHom.ker f ↔
      act (T ⊗[O] MonoidAlgebra O M) Algebra.TensorProduct.includeRight
          (mapG (Algebra.TensorProduct.includeLeft (R := O) (S := O) (A := T)
            (B := MonoidAlgebra O M)) (pts T (toConv f))) =
        mapG (Algebra.TensorProduct.includeLeft (R := O) (S := O) (A := T)
          (B := MonoidAlgebra O M)) (pts T (toConv f)) := by
  let _ := yonedaComoduleAlgebra mapG pts pts_nat act act_one act_mul act_nat
  let R := MonoidAlgebra O M
  let ρ := yonedaCoactAlgHom pts act
  change TauCeti.Comodule.fixedPointIdeal O M W ≤ RingHom.ker f ↔ _
  rw [TauCeti.Comodule.fixedPointIdeal_le_ker_iff]
  have hrew : (∀ a : W, Algebra.TensorProduct.map f (AlgHom.id O R) (ρ a) = f a ⊗ₜ[O] 1) ↔
      (Algebra.TensorProduct.map f (AlgHom.id O R)).comp ρ =
        (Algebra.TensorProduct.includeLeft (R := O) (S := O) (A := T) (B := R)).comp f := by
    constructor
    · intro h; ext a; exact h a
    · intro h a; exact AlgHom.congr_fun h a
  change (∀ a : W, Algebra.TensorProduct.map f (AlgHom.id O R) (ρ a) = f a ⊗ₜ[O] 1) ↔ _
  rw [hrew]
  have heq : ((Algebra.TensorProduct.map f (AlgHom.id O R)).comp ρ =
      (Algebra.TensorProduct.includeLeft (R := O) (S := O) (A := T) (B := R)).comp f) ↔
      pts (T ⊗[O] R) (toConv ((Algebra.TensorProduct.map f (AlgHom.id O R)).comp ρ)) =
        pts (T ⊗[O] R)
          (toConv ((Algebra.TensorProduct.includeLeft (R := O) (S := O) (A := T) (B := R)).comp
            f)) :=
    ⟨fun h => congrArg (fun g => pts (T ⊗[O] R) (toConv g)) h,
      fun h => WithConv.toConv_injective ((pts (T ⊗[O] R)).injective h)⟩
  rw [heq, comp_yonedaCoactAlgHom mapG pts pts_nat act act_nat]
  have hright : (Algebra.TensorProduct.map f (AlgHom.id O R)).comp
      Algebra.TensorProduct.includeRight = Algebra.TensorProduct.includeRight := by
    rw [Algebra.TensorProduct.map_comp_includeRight, AlgHom.comp_id]
  have hleft : (Algebra.TensorProduct.map f (AlgHom.id O R)).comp
      Algebra.TensorProduct.includeLeft =
      (Algebra.TensorProduct.includeLeft (R := O) (S := O) (A := T) (B := R)).comp f :=
    Algebra.TensorProduct.map_comp_includeLeft f (AlgHom.id O R)
  rw [hright, hleft, pts_nat]

private noncomputable def hopfIdealOfPointSubgroup {O W : Type u} [CommRing O] [CommRing W]
    [HopfAlgebra O W]
    {G : (T : Type u) → [CommRing T] → [Algebra O T] → Type u}
    [∀ (T : Type u) [CommRing T] [Algebra O T], Group (G T)]
    (pts : ∀ (T : Type u) [CommRing T] [Algebra O T], WithConv (W →ₐ[O] T) ≃* G T)
    (S : ∀ (T : Type u) [CommRing T] [Algebra O T], Subgroup (G T))
    (I : Ideal W)
    (hI : ∀ (T : Type u) [CommRing T] [Algebra O T] (f : W →ₐ[O] T),
      I ≤ RingHom.ker f ↔ pts T (toConv f) ∈ S T) :
    TauCeti.HopfIdeal O W :=
  let q : W →ₐ[O] (W ⧸ I) := Ideal.Quotient.mkₐ O I
  have hkq : RingHom.ker q = I := Ideal.Quotient.mkₐ_ker O I
  have hq_fix : pts (W ⧸ I) (toConv q) ∈ S (W ⧸ I) := (hI (W ⧸ I) q).mp (by rw [hkq])
  TauCeti.HopfIdeal.ofIdeal I
    (fun y hy => by
      let q2 : (W ⊗[O] W) →ₐ[O] ((W ⧸ I) ⊗[O] (W ⧸ I)) := Algebra.TensorProduct.map q q
      have hker : RingHom.ker q2 =
          Ideal.leftTensorIdeal O W I ⊔ Ideal.rightTensorIdeal O W I := by
        have h := AlgHom.ker_tensorProduct_map_eq_leftTensorIdeal_sup_rightTensorIdeal q q
          (Ideal.Quotient.mkₐ_surjective O I) (Ideal.Quotient.mkₐ_surjective O I)
        rw [hkq] at h
        exact h
      rw [← hker, RingHom.mem_ker]
      have hcomp : I ≤ RingHom.ker (q2.comp (Bialgebra.comulAlgHom O W)) := by
        rw [hI]
        have hmul : toConv (q2.comp (Bialgebra.comulAlgHom O W)) =
            toConv (Algebra.TensorProduct.includeLeft.comp q) *
              toConv (Algebra.TensorProduct.includeRight.comp q) := by
          apply WithConv.ofConv_injective
          rw [AlgHom.convMul_def, ofConv_toConv, ofConv_toConv, ofConv_toConv,
            ← AlgHom.comp_assoc, Algebra.TensorProduct.lmul'_comp_map]
          congr 1
          ext a <;> simp [q2]
        rw [hmul, map_mul]
        have hL : pts ((W ⧸ I) ⊗[O] (W ⧸ I))
            (toConv (Algebra.TensorProduct.includeLeft.comp q)) ∈ S _ :=
          (hI _ _).mp fun a ha => by
            rw [RingHom.mem_ker, AlgHom.comp_apply,
              show q a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
        have hR : pts ((W ⧸ I) ⊗[O] (W ⧸ I))
            (toConv (Algebra.TensorProduct.includeRight.comp q)) ∈ S _ :=
          (hI _ _).mp fun a ha => by
            rw [RingHom.mem_ker, AlgHom.comp_apply,
              show q a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
        exact Subgroup.mul_mem _ hL hR
      exact hcomp hy)
    (fun y hy => by
      have hε : I ≤ RingHom.ker (Bialgebra.counitAlgHom O W) := by
        rw [hI]
        have h1 : toConv (Bialgebra.counitAlgHom O W) = (1 : WithConv (W →ₐ[O] O)) := by
          apply WithConv.ofConv_injective
          ext a
          simp [AlgHom.convOne_apply]
        rw [h1, map_one]
        exact Subgroup.one_mem _
      exact hε hy)
    (fun y hy => by
      have hS : I ≤ RingHom.ker (q.comp (HopfAlgebra.antipodeAlgHom O W)) := by
        rw [hI]
        have hinv : toConv (q.comp (HopfAlgebra.antipodeAlgHom O W)) = (toConv q)⁻¹ := by
          apply WithConv.ofConv_injective
          rw [WithConv.algHom_inv_def]
          ext a
          simp [AlgHom.antipodeComp_apply]
        rw [hinv, map_inv]
        exact Subgroup.inv_mem _ hq_fix
      have h0 : q (HopfAlgebra.antipode O y) = 0 := hS hy
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0)

private noncomputable def quotientPointsEquiv {O W : Type u} [CommRing O] [CommRing W]
    [HopfAlgebra O W]
    {G : (T : Type u) → [CommRing T] → [Algebra O T] → Type u}
    [∀ (T : Type u) [CommRing T] [Algebra O T], Group (G T)]
    (pts : ∀ (T : Type u) [CommRing T] [Algebra O T], WithConv (W →ₐ[O] T) ≃* G T)
    (S : ∀ (T : Type u) [CommRing T] [Algebra O T], Subgroup (G T))
    (H_I : TauCeti.HopfIdeal O W)
    (hI : ∀ (T : Type u) [CommRing T] [Algebra O T] (f : W →ₐ[O] T),
      H_I.toIdeal ≤ RingHom.ker f ↔ pts T (toConv f) ∈ S T)
    (T : Type u) [CommRing T] [Algebra O T] :
    WithConv ((W ⧸ H_I.toIdeal) →ₐ[O] T) ≃* S T where
  toFun f :=
    ⟨pts T (toConv (f.ofConv.comp (Ideal.Quotient.mkₐ O H_I.toIdeal))),
      (hI T _).mp fun y hy => by
        rw [RingHom.mem_ker, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.eq_zero_iff_mem.mpr hy, map_zero]⟩
  invFun g :=
    let fW : W →ₐ[O] T := ((pts T).symm g.1).ofConv
    have hker : H_I.toIdeal ≤ RingHom.ker fW := by
      rw [hI]
      have hEq : pts T (toConv fW) = g.1 := by
        dsimp only [fW]
        rw [toConv_ofConv, MulEquiv.apply_symm_apply]
      rw [hEq]
      exact g.2
    toConv (Ideal.Quotient.liftₐ H_I.toIdeal fW fun y hy => RingHom.mem_ker.mp (hker hy))
  left_inv f := by
    apply WithConv.ofConv_injective
    apply Ideal.Quotient.algHom_ext O
    rw [ofConv_toConv, Ideal.Quotient.liftₐ_comp]
    have := (pts T).symm_apply_apply
      (toConv (f.ofConv.comp (Ideal.Quotient.mkₐ O H_I.toIdeal)))
    exact congrArg WithConv.ofConv this
  right_inv g := by
    apply Subtype.ext
    dsimp only
    rw [Ideal.Quotient.liftₐ_comp, toConv_ofConv, MulEquiv.apply_symm_apply]
  map_mul' f₁ f₂ := by
    apply Subtype.ext
    dsimp only
    rw [Subgroup.coe_mul]
    dsimp only
    let qB : W →ₐc[O] (W ⧸ H_I.toIdeal) := Bialgebra.Quotient.mkBialgHom (R := O) H_I.toIdeal
    have hq : ∀ f : WithConv ((W ⧸ H_I.toIdeal) →ₐ[O] T),
        toConv (f.ofConv.comp (Ideal.Quotient.mkₐ O H_I.toIdeal)) = BialgHom.mapDomain qB f := by
      intro f
      apply WithConv.ofConv_injective
      ext a
      exact (BialgHom.mapDomain_apply_apply qB f a).symm
    rw [hq (f₁ * f₂), hq f₁, hq f₂, map_mul, map_mul]

/-- Coordinate map `W →ₐ[O] W ⊗[O] O[μ_N]` of the twisted `μ_N`-action on `weilAlg`. -/
noncomputable def twistCoactAlgHom (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) :
    weilAlg k D x →ₐ[PowerSeries k]
      (weilAlg k D x ⊗[PowerSeries k] MuNAlg (PowerSeries k) (facetDenom x)) :=
  yonedaCoactAlgHom
    (fun T _ _ => (weilPointsEquiv k D x T).toEquiv)
    (fun T _ _ ψ g => twistAct k D x T ψ g)

/-- Evaluation of `twistCoactAlgHom` against any algebra map `φ : W ⊗[O] O[μ_N] →ₐ[O] T`. -/
theorem comp_twistCoactAlgHom (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) {T : Type u} [CommRing T] [Algebra (PowerSeries k) T]
    (φ : (weilAlg k D x ⊗[PowerSeries k]
        MuNAlg (PowerSeries k) (facetDenom x)) →ₐ[PowerSeries k] T) :
    weilPointsEquiv k D x T (toConv (φ.comp (twistCoactAlgHom k D x))) =
      twistAct k D x T (φ.comp Algebra.TensorProduct.includeRight)
        (weilPointsEquiv k D x T (toConv (φ.comp Algebra.TensorProduct.includeLeft))) :=
  comp_yonedaCoactAlgHom (O := PowerSeries k) (W := weilAlg k D x)
    (fun φ g => chevalleyPointsMap D
      (Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k (facetDenom x))
        (RamifiedPowerSeries k (facetDenom x)) φ).toRingHom g)
    (fun S _ _ => (weilPointsEquiv k D x S).toEquiv)
    (fun φ f => weilPointsEquiv_naturality k D x φ f)
    (fun S _ _ ψ g => twistAct k D x S ψ g)
    (fun φ ψ g => twistAct_natural k D x φ ψ g)
    φ

/-- The twisted `μ_N`-action as a `ComoduleAlgebra` structure on `weilAlg k D x` over `O[μ_N]`. -/
@[implicit_reducible]
noncomputable def twistComoduleAlgebra (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) :
    TauCeti.ComoduleAlgebra (PowerSeries k) (MuNAlg (PowerSeries k) (facetDenom x))
      (weilAlg k D x) :=
  yonedaComoduleAlgebra
    (fun φ g => chevalleyPointsMap D
      (Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k (facetDenom x))
        (RamifiedPowerSeries k (facetDenom x)) φ).toRingHom g)
    (fun S _ _ => (weilPointsEquiv k D x S).toEquiv)
    (fun φ f => weilPointsEquiv_naturality k D x φ f)
    (fun S _ _ ψ g => twistAct k D x S ψ g)
    (fun S _ _ g => twistAct_one k D x S g)
    (fun S _ _ ψ₁ ψ₂ g => twistAct_mul k D x S ψ₁ ψ₂ g)
    (fun φ ψ g => twistAct_natural k D x φ ψ g)

end WeilRestriction

/-! ### 4. Fixed-Point Hopf Algebra `weilFixedAlg k D x` -/

section WeilFixedAlg

/-- The fixed-point ideal of the twisted `μ_N`-action on `weilAlg k D x`. -/
noncomputable def weilFixedIdeal (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) : Ideal (weilAlg k D x) :=
  let _ := twistComoduleAlgebra k D x
  TauCeti.Comodule.fixedPointIdeal (PowerSeries k) (MuNChar (facetDenom x)) (weilAlg k D x)

/-- Subgroup of `D.points (O_N ⊗[O] T)` fixed by the universal twisted `μ_N`-action over
`T ⊗[O] O[μ_N]`. -/
noncomputable def twistFixedSubgroup (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (T : Type u) [CommRing T] [Algebra (PowerSeries k) T] :
    Subgroup (D.points (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T)) :=
  let O := PowerSeries k
  let O_N := RamifiedPowerSeries k (facetDenom x)
  let R := MuNAlg O (facetDenom x)
  let inc : (O_N ⊗[O] T) →+* (O_N ⊗[O] (T ⊗[O] R)) :=
    (Algebra.TensorProduct.lTensor (S := O_N) O_N
      (Algebra.TensorProduct.includeLeft (R := O) (S := O) (A := T) (B := R))).toRingHom
  MonoidHom.eqLocus
    ((twistAct k D x (T ⊗[O] R) Algebra.TensorProduct.includeRight).comp
      (chevalleyPointsMap D inc))
    (chevalleyPointsMap D inc)

/-- Membership criterion for `twistFixedSubgroup k D x T` via the universal `twistAct`. -/
theorem mem_twistFixedSubgroup_iff (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (T : Type u) [CommRing T] [Algebra (PowerSeries k) T]
    (g : D.points (RamifiedPowerSeries k (facetDenom x) ⊗[PowerSeries k] T)) :
    g ∈ twistFixedSubgroup k D x T ↔
      twistAct k D x (T ⊗[PowerSeries k] MuNAlg (PowerSeries k) (facetDenom x))
          Algebra.TensorProduct.includeRight
          (chevalleyPointsMap D
            (Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k (facetDenom x))
              (RamifiedPowerSeries k (facetDenom x))
              (Algebra.TensorProduct.includeLeft (R := PowerSeries k) (S := PowerSeries k)
                (A := T) (B := MuNAlg (PowerSeries k) (facetDenom x)))).toRingHom g) =
        chevalleyPointsMap D
          (Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k (facetDenom x))
            (RamifiedPowerSeries k (facetDenom x))
            (Algebra.TensorProduct.includeLeft (R := PowerSeries k) (S := PowerSeries k)
              (A := T) (B := MuNAlg (PowerSeries k) (facetDenom x)))).toRingHom g := by rfl

/-- **Pointwise criterion for `weilFixedIdeal`**: a `T`-point `f : W →ₐ[O] T` kills
`weilFixedIdeal k D x` if and only if its corresponding point in `D.points (O_N ⊗[O] T)` lies in
`twistFixedSubgroup k D x T`. -/
theorem weilFixedIdeal_le_ker_iff (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) {T : Type u} [CommRing T] [Algebra (PowerSeries k) T]
    (f : weilAlg k D x →ₐ[PowerSeries k] T) :
    weilFixedIdeal k D x ≤ RingHom.ker f ↔
      weilPointsEquiv k D x T (toConv f) ∈ twistFixedSubgroup k D x T :=
  yonedaFixedIdeal_le_ker_iff (O := PowerSeries k) (W := weilAlg k D x)
    (fun φ g => chevalleyPointsMap D
      (Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k (facetDenom x))
        (RamifiedPowerSeries k (facetDenom x)) φ).toRingHom g)
    (fun S _ _ => (weilPointsEquiv k D x S).toEquiv)
    (fun φ f => weilPointsEquiv_naturality k D x φ f)
    (fun S _ _ ψ g => twistAct k D x S ψ g)
    (fun S _ _ g => twistAct_one k D x S g)
    (fun S _ _ ψ₁ ψ₂ g => twistAct_mul k D x S ψ₁ ψ₂ g)
    (fun φ ψ g => twistAct_natural k D x φ ψ g)
    f

/-- `weilFixedIdeal k D x` is a Hopf ideal of `weilAlg k D x`. -/
noncomputable def weilFixedHopfIdeal (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) : TauCeti.HopfIdeal (PowerSeries k) (weilAlg k D x) :=
  hopfIdealOfPointSubgroup
    (fun T _ _ => weilPointsEquiv k D x T)
    (fun T _ _ => twistFixedSubgroup k D x T)
    (weilFixedIdeal k D x)
    (fun _ _ _ f => weilFixedIdeal_le_ker_iff k D x f)

/-- The underlying ideal of `weilFixedHopfIdeal k D x` is `weilFixedIdeal k D x`. -/
@[simp] theorem weilFixedHopfIdeal_toIdeal (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) :
    (weilFixedHopfIdeal k D x).toIdeal = weilFixedIdeal k D x :=
  Ideal.ext fun _ => TauCeti.HopfIdeal.mem_ofIdeal

/-- Smooth `PowerSeries k`-Hopf algebra of the twisted `μ_N`-fixed subgroup scheme of
`Res_{k[[ϖ]]/k[[t]]} G_{D, k[[ϖ]]}` (an `abbrev` to avoid quotient instance diamonds). -/
noncomputable abbrev weilFixedAlg (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) : Type u :=
  weilAlg k D x ⧸ (weilFixedHopfIdeal k D x).toIdeal

/-- **Smoothness of `weilFixedAlg k D x` over `PowerSeries k` in arbitrary characteristic.** -/
scoped instance instSmoothWeilFixedAlg (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) :
    Algebra.Smooth (PowerSeries k) (weilFixedAlg k D x) := by
  let _ := twistComoduleAlgebra k D x
  have hfs : Algebra.FormallySmooth (PowerSeries k) (weilFixedAlg k D x) := by
    dsimp only [weilFixedAlg]
    rw [weilFixedHopfIdeal_toIdeal]
    change Algebra.FormallySmooth (PowerSeries k)
      (weilAlg k D x ⧸
        TauCeti.Comodule.fixedPointIdeal (PowerSeries k) (MuNChar (facetDenom x)) (weilAlg k D x))
    infer_instance
  have hnoeth : IsNoetherianRing (weilAlg k D x) :=
    Algebra.FiniteType.isNoetherianRing (PowerSeries k) (weilAlg k D x)
  have hfg : (weilFixedHopfIdeal k D x).toIdeal.FG := IsNoetherian.noetherian _
  have hfp : Algebra.FinitePresentation (PowerSeries k) (weilFixedAlg k D x) :=
    Algebra.FinitePresentation.quotient hfg
  exact ⟨hfs, hfp⟩

/-- Group isomorphism identifying `T`-points of `weilFixedAlg k D x` with `twistAct`-fixed points
in `D.points (O_N ⊗[O] T)`. -/
noncomputable def weilFixedPointsEquiv (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (T : Type u) [CommRing T] [Algebra (PowerSeries k) T] :
    WithConv (weilFixedAlg k D x →ₐ[PowerSeries k] T) ≃* twistFixedSubgroup k D x T :=
  quotientPointsEquiv
    (fun S _ _ => weilPointsEquiv k D x S)
    (fun S _ _ => twistFixedSubgroup k D x S)
    (weilFixedHopfIdeal k D x)
    (fun _ _ _ f => by rw [weilFixedHopfIdeal_toIdeal]; exact weilFixedIdeal_le_ker_iff k D x f)
    T

/-- Naturality of `weilFixedPointsEquiv` under `PowerSeries k`-algebra homomorphisms. -/
theorem weilFixedPointsEquiv_naturality (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) {T T' : Type u} [CommRing T] [Algebra (PowerSeries k) T]
    [CommRing T'] [Algebra (PowerSeries k) T'] (φ : T →ₐ[PowerSeries k] T')
    (f : WithConv (weilFixedAlg k D x →ₐ[PowerSeries k] T)) :
    (weilFixedPointsEquiv k D x T' (toConv (φ.comp f.ofConv))).1 =
      chevalleyPointsMap D
        (Algebra.TensorProduct.lTensor (S := RamifiedPowerSeries k (facetDenom x))
          (RamifiedPowerSeries k (facetDenom x)) φ).toRingHom
        (weilFixedPointsEquiv k D x T f).1 := by
  simpa [weilFixedPointsEquiv, quotientPointsEquiv, AlgHom.comp_assoc] using
    weilPointsEquiv_naturality k D x φ
      (toConv (f.ofConv.comp (Ideal.Quotient.mkₐ (PowerSeries k)
        (weilFixedHopfIdeal k D x).toIdeal)))

end WeilFixedAlg

end AlgebraicGeometry.Parahoric
