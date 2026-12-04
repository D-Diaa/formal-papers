module

public import PaperLib.NumberTheory.LocalField.LubinTateColemanSeries.ColemanIsomorphism
public import PaperLib.NumberTheory.LocalField.LubinTateColemanSeries.CyclotomicColemanNorm
public import PaperLib.NumberTheory.LocalField.LubinTateColemanSeries.CyclotomicTower
public import Mathlib.NumberTheory.Bernoulli
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex

import TauCeti.RingTheory.PowerSeries.CharacteristicSeries
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Log

/-!
# Coates--Wiles Homomorphisms and Explicit Cyclotomic Bernoulli Values

Over a finite unramified extension `K / K₀` of nonarchimedean local fields, a uniformizer
`π : 𝒪[K₀]` (`CharP 𝓀[K₀] p`, `Nat.card 𝓀[K₀] = p ^ r`), a Frobenius series `f ∈ 𝒪[K₀]⟦T⟧`,
and a Lubin--Tate division tower `T : LubinTateTower f Ω`, this module constructs the
Coates--Wiles homomorphisms and verifies their explicit values on cyclotomic norm-compatible
towers:

1. **Formal logarithmic invariant derivation `coatesWilesLogDeriv`**:
   `g ↦ g⁻¹ * D_F(g)` on `(PowerSeries A)ˣ`, satisfying additive homomorphism rules and vanishing
   on constant units.
2. **Coates--Wiles homomorphisms `coatesWilesHom`**:
   `δ_k : NormCompatibleTower f K T →* Multiplicative 𝒪[K]` sending `u` to
   `(D_F^{k-1}(D_F(Col_u) / Col_u))(0)` for `k ≥ 1` (`0` for `k = 0`), together with the
   formal logarithm formula `coatesWilesHom_eq_iterate_invariantDerivation_logOf`, the exponential
   Taylor coefficient formula `coatesWilesHom_eq_factorial_mul_coeff_subst_exp`, and the Galois
   equivariance identity `coatesWilesHom_galoisAction`.
3. **Cyclotomic witnesses, Bernoulli values, and unconditional non-vacuity**:
   Explicit identification of `FormalGroupLubinTate.cyclotomic` as `X + Y + X * Y` with
   `f(T) = (1 + T)^p - 1`, the integral tower `1 - ζ_{p^{n+1}} = -v_{n+1}` with Coleman series
   `-T`, constant root-of-unity towers `constRootOfUnityTower` (including `-1` for odd `p`) with
   constant Coleman series and identical vanishing `δ_k = 0` for all `k ≥ 1`, the root-of-unity
   tower `1 + v_{n+1}`, the cyclotomic unit towers `((1 + v_{n+1})^a - 1) / v_{n+1}` for
   `1 ≤ a`, `¬ p ∣ a` evaluating to `(a - 1) / 2` at `k = 1` and `(a^k - 1) * bernoulli k / k` for
   `k ≥ 2`, and unconditional instantiated non-vacuity witnesses in `AlgebraicClosure ℚ_[p]`
   (both general odd `p` and concrete `(p, a) = (3, 2)`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.LubinTate.coatesWilesLogDeriv`: the logarithmic invariant derivation
  `g ↦ g⁻¹ * D_F(g)` on `(PowerSeries A)ˣ`.
* `PaperLib.LubinTate.coatesWilesHom`: the `k`-th Coates--Wiles homomorphism
  `δ_k : NormCompatibleTower f K T →* Multiplicative 𝒪[K]`.
* `PaperLib.LubinTate.cyclotomicNegGenIntTower`, `PaperLib.LubinTate.constRootOfUnityTower`,
  `PaperLib.LubinTate.cyclotomicNegOneTower`, `PaperLib.LubinTate.cyclotomicRootsOfUnityTower`,
  and `PaperLib.LubinTate.cyclotomicUnitTower`: explicit norm-compatible towers in cyclotomic
  Lubin--Tate division towers over `ℚ_[p]`.

## Main results

* `PaperLib.LubinTate.coatesWilesLogDeriv_mul` and `PaperLib.LubinTate.coatesWilesLogDeriv_C_mul`:
  logarithmic homomorphism and constant-unit invariance properties of `coatesWilesLogDeriv`.
* `PaperLib.LubinTate.coatesWilesHom_eq_iterate_invariantDerivation_logOf` and
  `PaperLib.LubinTate.coatesWilesHom_eq_factorial_mul_coeff_subst_exp`: formal logarithm and
  exponential Taylor coefficient expressions for `coatesWilesHom`.
* `PaperLib.LubinTate.coatesWilesHom_galoisAction`: Galois equivariance
  `δ_k(σ • u) = χ_{LT}(σ)^k * δ_k(u)`.
* `PaperLib.LubinTate.colemanNorm_cyclotomic_one_add_X_of_odd`,
  `PaperLib.LubinTate.coatesWilesHom_cyclotomicRootsOfUnityTower_one`,
  `PaperLib.LubinTate.coatesWilesHom_cyclotomicRootsOfUnityTower_ge_two`,
  `PaperLib.LubinTate.coatesWilesHom_cyclotomicUnitTower_one`, and
  `PaperLib.LubinTate.coatesWilesHom_cyclotomicUnitTower_ge_two`: explicit Coleman norm,
  root-of-unity, and cyclotomic Bernoulli value evaluations.

## References

* J. Coates and A. Wiles, *On the conjecture of Birch and Swinnerton-Dyer*, Invent. Math. 39
  (1977), 223--251.
* R. F. Coleman, *Division values of local fields*, Invent. Math. 53 (1979), 91--116.
* S. Lang, *Cyclotomic Fields I and II*, GTM 121, Springer-Verlag, 1990, Ch. 13.
* K. Rubin, *Euler Systems*, Ann. of Math. Stud. 147, Princeton Univ. Press, 2000, Appendix B.
-/

public section

open Filter Polynomial ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open scoped BigOperators IntermediateField PowerSeries.WithPiTopology Topology

namespace PaperLib.LubinTate

/-! ### 1. Formal logarithmic invariant derivation `coatesWilesLogDeriv` -/

section LogDeriv

/-- Formal logarithmic invariant derivation `g⁻¹ * D_F(g)` of a unit power series
`g : (PowerSeries A)ˣ` with respect to a formal group `F : FormalGroup A`. -/
@[expose] noncomputable def coatesWilesLogDeriv {A : Type*} [CommRing A] (F : FormalGroup A)
    (g : (PowerSeries A)ˣ) : PowerSeries A :=
  ((g⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) * F.invariantDerivation (g : PowerSeries A)

/-- The logarithmic invariant derivation of `1` vanishes. -/
@[simp]
theorem coatesWilesLogDeriv_one {A : Type*} [CommRing A] (F : FormalGroup A) :
    coatesWilesLogDeriv F 1 = 0 := by
  simp [coatesWilesLogDeriv]

/-- The logarithmic invariant derivation turns products of units into sums. -/
@[simp]
theorem coatesWilesLogDeriv_mul {A : Type*} [CommRing A] (F : FormalGroup A)
    (g h : (PowerSeries A)ˣ) :
    coatesWilesLogDeriv F (g * h) = coatesWilesLogDeriv F g + coatesWilesLogDeriv F h := by
  rw [coatesWilesLogDeriv, coatesWilesLogDeriv, coatesWilesLogDeriv,
    mul_inv_rev, Units.val_mul, Units.val_mul, Derivation.leibniz,
    smul_eq_mul, smul_eq_mul, mul_add]
  have h1 : ((h⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) *
      ((g⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) *
      ((g : PowerSeries A) * F.invariantDerivation (h : PowerSeries A)) =
      ((h⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) * F.invariantDerivation (h : PowerSeries A) := by
    calc _ = ((h⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) *
          ((((g⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) * (g : PowerSeries A)) *
            F.invariantDerivation (h : PowerSeries A)) := by ring
      _ = _ := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have h2 : ((h⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) *
      ((g⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) *
      ((h : PowerSeries A) * F.invariantDerivation (g : PowerSeries A)) =
      ((g⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) * F.invariantDerivation (g : PowerSeries A) := by
    calc _ = ((g⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) *
          ((((h⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) * (h : PowerSeries A)) *
            F.invariantDerivation (g : PowerSeries A)) := by ring
      _ = _ := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  rw [h1, h2, add_comm]

/-- The logarithmic invariant derivation negates under multiplicative inversion. -/
@[simp]
theorem coatesWilesLogDeriv_inv {A : Type*} [CommRing A] (F : FormalGroup A)
    (g : (PowerSeries A)ˣ) :
    coatesWilesLogDeriv F g⁻¹ = -coatesWilesLogDeriv F g := by
  apply eq_neg_of_add_eq_zero_left
  rw [← coatesWilesLogDeriv_mul, inv_mul_cancel, coatesWilesLogDeriv_one]

/-- Scaling a unit power series by a constant unit `c : Aˣ` leaves its logarithmic invariant
derivation unchanged. -/
theorem coatesWilesLogDeriv_C_mul {A : Type*} [CommRing A] (F : FormalGroup A)
    (c : Aˣ) (g : (PowerSeries A)ˣ) :
    coatesWilesLogDeriv F (Units.map PowerSeries.C.toMonoidHom c * g) =
      coatesWilesLogDeriv F g := by
  rw [coatesWilesLogDeriv_mul, coatesWilesLogDeriv]
  have hD : F.invariantDerivation (PowerSeries.C (c : A)) = 0 := by
    rw [PowerSeries.C_eq_algebraMap, Derivation.map_algebraMap]
  change _ * F.invariantDerivation (PowerSeries.C (c : A)) + _ = _
  rw [hD, mul_zero, zero_add]

/-- The logarithmic invariant derivation vanishes on constant unit power series. -/
@[simp]
theorem coatesWilesLogDeriv_C {A : Type*} [CommRing A] (F : FormalGroup A) (c : Aˣ) :
    coatesWilesLogDeriv F (Units.map (PowerSeries.C : A →+* PowerSeries A) c) = 0 := by
  simpa using coatesWilesLogDeriv_C_mul F c 1

end LogDeriv

/-! ### 2. Coates--Wiles homomorphisms, logarithm/exponential formulas, and Galois equivariance -/

section CoatesWilesMain

variable {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀] {p r : ℕ} [Fact p.Prime] {π : 𝒪[K₀]}

private lemma iterate_invariantDerivation_zero {A : Type*} [CommRing A] (F : FormalGroup A) :
    ∀ n : ℕ, F.invariantDerivation^[n] (0 : PowerSeries A) = 0
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', iterate_invariantDerivation_zero F n, map_zero]

private lemma iterate_invariantDerivation_add {A : Type*} [CommRing A] (F : FormalGroup A)
    (n : ℕ) (a b : PowerSeries A) :
    F.invariantDerivation^[n] (a + b) =
      F.invariantDerivation^[n] a + F.invariantDerivation^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' F.invariantDerivation n (a + b), ih, map_add,
      ← Function.iterate_succ_apply' F.invariantDerivation n a,
      ← Function.iterate_succ_apply' F.invariantDerivation n b]

private lemma map_iterate_invariantDerivation {A B : Type*} [CommRing A] [CommRing B]
    (F : FormalGroup A) (φ : A →+* B) (n : ℕ) (g : PowerSeries A) :
    PowerSeries.map φ (F.invariantDerivation^[n] g) =
      (F.map φ).invariantDerivation^[n] (PowerSeries.map φ g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' F.invariantDerivation n g,
      Function.iterate_succ_apply' (F.map φ).invariantDerivation n (PowerSeries.map φ g),
      FormalGroup.map_invariantDerivation, ih]

private lemma constantCoeff_subst_eq_self {A : Type*} [CommRing A]
    {h : PowerSeries A} (hh : h.constantCoeff = 0) (s : PowerSeries A) :
    (s.subst h).constantCoeff = s.constantCoeff :=
  PowerSeries.constantCoeff_subst_of_constantCoeff_zero hh s

/-- The `k`-th Coates--Wiles homomorphism `δ_k : NormCompatibleTower f K T →* Multiplicative 𝒪[K]`
sending `u` to `(D_F^{k-1}(D_F(Col_u) / Col_u))(0)` for `k ≥ 1` and `0` for `k = 0`. -/
@[expose] noncomputable def coatesWilesHom (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω] (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω) (k : ℕ) :
    NormCompatibleTower f K T →* Multiplicative 𝒪[K] where
  toFun u :=
    match k with
    | 0 => 1
    | m + 1 =>
      let _ : IsLubinTateUniformizer p r π := isLubinTateUniformizer_of_irreducible hπ hchar hcard
      let F := f.formalGroup.map (algebraMap 𝒪[K₀] 𝒪[K])
      Multiplicative.ofAdd (PowerSeries.constantCoeff
        (F.invariantDerivation^[m]
          (coatesWilesLogDeriv F (colemanSeries hπ hchar hcard f K T u))))
  map_one' := by
    cases k with
    | zero => rfl
    | succ m =>
      have _ : IsLubinTateUniformizer p r π := isLubinTateUniformizer_of_irreducible hπ hchar hcard
      let F := f.formalGroup.map (algebraMap 𝒪[K₀] 𝒪[K])
      change Multiplicative.ofAdd (PowerSeries.constantCoeff (F.invariantDerivation^[m]
          (coatesWilesLogDeriv F (colemanSeries hπ hchar hcard f K T 1)))) =
        (1 : Multiplicative 𝒪[K])
      rw [map_one, coatesWilesLogDeriv_one, iterate_invariantDerivation_zero,
        PowerSeries.constantCoeff_zero]
      rfl
  map_mul' u v := by
    cases k with
    | zero => exact (mul_one (1 : Multiplicative 𝒪[K])).symm
    | succ m =>
      have _ : IsLubinTateUniformizer p r π := isLubinTateUniformizer_of_irreducible hπ hchar hcard
      let F := f.formalGroup.map (algebraMap 𝒪[K₀] 𝒪[K])
      change Multiplicative.ofAdd (PowerSeries.constantCoeff (F.invariantDerivation^[m]
          (coatesWilesLogDeriv F (colemanSeries hπ hchar hcard f K T (u * v))))) =
        Multiplicative.ofAdd (PowerSeries.constantCoeff (F.invariantDerivation^[m]
          (coatesWilesLogDeriv F (colemanSeries hπ hchar hcard f K T u)))) *
        Multiplicative.ofAdd (PowerSeries.constantCoeff (F.invariantDerivation^[m]
          (coatesWilesLogDeriv F (colemanSeries hπ hchar hcard f K T v))))
      rw [map_mul, coatesWilesLogDeriv_mul, iterate_invariantDerivation_add, map_add]
      rfl

/-- The `0`-th Coates--Wiles homomorphism is identically `1` in `Multiplicative 𝒪[K]`. -/
@[simp]
theorem coatesWilesHom_zero (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω] (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω)
    (u : NormCompatibleTower f K T) :
    coatesWilesHom hπ hchar hcard f K T 0 u = 1 :=
  rfl

/-- The `0`-th Coates--Wiles homomorphism vanishes additively. -/
@[simp]
theorem coatesWilesHom_zero_toAdd (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω] (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω)
    (u : NormCompatibleTower f K T) :
    (coatesWilesHom hπ hchar hcard f K T 0 u).toAdd = 0 :=
  rfl

/-- Explicit formula for the `(k + 1)`-th Coates--Wiles homomorphism in terms of
`D_F^k Dlog_F(Col_u)`. -/
theorem coatesWilesHom_succ (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) [IsLubinTateUniformizer p r π]
    (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω] (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω)
    (k : ℕ) (u : NormCompatibleTower f K T) :
    (coatesWilesHom hπ hchar hcard f K T (k + 1) u).toAdd =
      PowerSeries.constantCoeff
        ((f.formalGroup.map (algebraMap 𝒪[K₀] 𝒪[K])).invariantDerivation^[k]
          (coatesWilesLogDeriv (f.formalGroup.map (algebraMap 𝒪[K₀] 𝒪[K]))
            (colemanSeries hπ hchar hcard f K T u))) :=
  rfl

/-- Additive vanishing of `δ_k` on the trivial tower `1`. -/
theorem coatesWilesHom_one_toAdd (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω] (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω) (k : ℕ) :
    (coatesWilesHom hπ hchar hcard f K T k 1).toAdd = 0 := by
  rw [map_one, toAdd_one]

/-- Additive homomorphism law for `δ_k` on products of norm-compatible towers. -/
theorem coatesWilesHom_mul_toAdd (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω] (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω) (k : ℕ)
    (u v : NormCompatibleTower f K T) :
    (coatesWilesHom hπ hchar hcard f K T k (u * v)).toAdd =
      (coatesWilesHom hπ hchar hcard f K T k u).toAdd +
        (coatesWilesHom hπ hchar hcard f K T k v).toAdd := by
  rw [map_mul, toAdd_mul]

/-- Additive negation law for `δ_k` under inversion of norm-compatible towers. -/
theorem coatesWilesHom_inv_toAdd (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω] (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K]
    [Algebra K Ω] [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω) (k : ℕ)
    (u : NormCompatibleTower f K T) :
    (coatesWilesHom hπ hchar hcard f K T k u⁻¹).toAdd =
      -(coatesWilesHom hπ hchar hcard f K T k u).toAdd := by
  rw [map_inv, toAdd_inv]

omit [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] in
private lemma isScalarTower_intK0_intK_K (K : Type*) [Field K] [ValuativeRel K]
    [Algebra K₀ K] [ValuativeExtension K₀ K] :
    IsScalarTower 𝒪[K₀] 𝒪[K] K :=
  IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ K]
    change algebraMap K₀ K (x : K₀) = ((algebraMap 𝒪[K₀] 𝒪[K] x : 𝒪[K]) : K)
    exact IsScalarTower.algebraMap_apply 𝒪[K₀] K₀ K x

omit [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] in
private lemma algebraMap_comp_intK0_intK_K (K : Type*) [Field K] [ValuativeRel K]
    [Algebra K₀ K] [ValuativeExtension K₀ K] :
    (algebraMap 𝒪[K] K).comp (algebraMap 𝒪[K₀] 𝒪[K]) = algebraMap 𝒪[K₀] K := by
  have _ : IsScalarTower 𝒪[K₀] 𝒪[K] K := isScalarTower_intK0_intK_K (K₀ := K₀) K
  ext x
  exact (IsScalarTower.algebraMap_apply 𝒪[K₀] 𝒪[K] K x).symm

/-- Expresses `δ_k(u)` as `(D_F^k log(Col_u(T) / Col_u(0)))(0)` over characteristic `0`. -/
theorem coatesWilesHom_eq_iterate_invariantDerivation_logOf
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    [IsLubinTateUniformizer p r π]
    (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω] [ValuativeRel Ω]
    [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω]
    [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω] (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K] [Algebra K Ω]
    [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] [Algebra ℚ K]
    (T : LubinTateTower f Ω) (k : ℕ) (u : NormCompatibleTower f K T) :
    ((coatesWilesHom hπ hchar hcard f K T k u).toAdd : K) =
      PowerSeries.constantCoeff
        ((f.formalGroup.map (algebraMap 𝒪[K₀] K)).invariantDerivation^[k]
          (PowerSeries.logOf
            (PowerSeries.C
              ((algebraMap 𝒪[K] K
                (colemanSeries hπ hchar hcard f K T u : PowerSeries 𝒪[K]).constantCoeff)⁻¹) *
              (colemanSeries hπ hchar hcard f K T u : PowerSeries 𝒪[K]).map
                (algebraMap 𝒪[K] K)))) := by
  let gU := colemanSeries hπ hchar hcard f K T u
  let c₀ : 𝒪[K]ˣ := Units.map PowerSeries.constantCoeff.toMonoidHom gU
  let g₀ : (PowerSeries 𝒪[K])ˣ := (Units.map PowerSeries.C.toMonoidHom c₀)⁻¹ * gU
  let gK : PowerSeries K := (g₀ : PowerSeries 𝒪[K]).map (algebraMap 𝒪[K] K)
  have hc₀_val : (c₀ : 𝒪[K]) = (gU : PowerSeries 𝒪[K]).constantCoeff := rfl
  have hg₀_eq : (g₀ : PowerSeries 𝒪[K]) =
      PowerSeries.C (c₀⁻¹ : 𝒪[K]ˣ).val * (gU : PowerSeries 𝒪[K]) := by
    simp [g₀]
  have hgK_eq : gK =
      PowerSeries.C ((algebraMap 𝒪[K] K (gU : PowerSeries 𝒪[K]).constantCoeff)⁻¹) *
        (gU : PowerSeries 𝒪[K]).map (algebraMap 𝒪[K] K) := by
    dsimp [gK]
    rw [hg₀_eq, map_mul, PowerSeries.map_C]
    congr 2
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, ← hc₀_val, Units.inv_mul, map_one]
  have hgK1 : gK.constantCoeff = 1 := by
    have hc_map : ((gU : PowerSeries 𝒪[K]).map (algebraMap 𝒪[K] K)).constantCoeff =
        algebraMap 𝒪[K] K (gU : PowerSeries 𝒪[K]).constantCoeff := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff]
    rw [hgK_eq, map_mul, PowerSeries.constantCoeff_C, hc_map]
    have hnz : algebraMap 𝒪[K] K (gU : PowerSeries 𝒪[K]).constantCoeff ≠ 0 := by
      rw [← hc₀_val]
      intro h0
      have hu : (c₀ : 𝒪[K]) = 0 := Subtype.ext h0
      exact c₀.ne_zero hu
    exact inv_mul_cancel₀ hnz
  rw [← hgK_eq]
  cases k with
  | zero =>
    rw [coatesWilesHom_zero_toAdd, ZeroMemClass.coe_zero,
      Function.iterate_zero, id_eq, PowerSeries.constantCoeff_logOf hgK1]
  | succ m =>
    rw [coatesWilesHom_succ]
    let F := f.formalGroup.map (algebraMap 𝒪[K₀] 𝒪[K])
    let FK := f.formalGroup.map (algebraMap 𝒪[K₀] K)
    have hFK_eq : F.map (algebraMap 𝒪[K] K) = FK := by
      rw [FormalGroup.map_comp, algebraMap_comp_intK0_intK_K]
    let g₀K : (PowerSeries K)ˣ := g₀.map (PowerSeries.map (algebraMap 𝒪[K] K)).toMonoidHom
    have hg₀K_val : (g₀K : PowerSeries K) = gK := rfl
    have hg₀K_inv : ((g₀K⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) = gK⁻¹ :=
      (PowerSeries.isUnit_iff_constantCoeff.mpr (hgK1 ▸ isUnit_one)).mul_right_cancel <| by
        rw [gK.inv_mul_cancel (by simp [hgK1])]
        conv_lhs => rw [← hg₀K_val]
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hlog_step : FK.invariantDerivation (PowerSeries.logOf gK) =
        coatesWilesLogDeriv FK g₀K := by
      have hunit : IsUnit FK.invariantDifferential := by
        rw [PowerSeries.isUnit_iff_constantCoeff, FK.constantCoeff_invariantDifferential]
        exact isUnit_one
      refine hunit.mul_left_cancel ?_
      rw [FK.invariantDifferential_mul_invariantDerivation, ← PowerSeries.logDeriv_def,
        PowerSeries.logDeriv_eq_derivative_mul_inv gK hgK1,
        ← FK.invariantDifferential_mul_invariantDerivation gK,
        coatesWilesLogDeriv, hg₀K_val, hg₀K_inv]
      ring
    have hcw_eq : coatesWilesLogDeriv F gU = coatesWilesLogDeriv F g₀ := by
      dsimp [g₀]
      rw [← map_inv]
      exact (coatesWilesLogDeriv_C_mul F c₀⁻¹ gU).symm
    have hmap_cw : PowerSeries.map (algebraMap 𝒪[K] K) (coatesWilesLogDeriv F g₀) =
        coatesWilesLogDeriv FK g₀K := by
      rw [coatesWilesLogDeriv, coatesWilesLogDeriv, map_mul,
        FormalGroup.map_invariantDerivation, hFK_eq]
      congr 1
    have hmap_iter : PowerSeries.map (algebraMap 𝒪[K] K)
        (F.invariantDerivation^[m] (coatesWilesLogDeriv F gU)) =
        FK.invariantDerivation^[m + 1] (PowerSeries.logOf gK) := by
      rw [hcw_eq, map_iterate_invariantDerivation F (algebraMap 𝒪[K] K) m, hFK_eq, hmap_cw,
        ← hlog_step, Function.iterate_succ_apply]
    have hc := congrArg PowerSeries.constantCoeff hmap_iter
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map] at hc
    simp only [PowerSeries.coeff_zero_eq_constantCoeff] at hc
    exact hc

/-- Expresses `δ_k(u)` via the `k`-th coefficient of `log(Col_u(exp_F(Z)) / Col_u(0))`:
`δ_k(u) = k! · coeff_k (log(Col_u(0)⁻¹ · Col_u(exp_F(Z))))`. -/
theorem coatesWilesHom_eq_factorial_mul_coeff_subst_exp
    (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r)
    [IsLubinTateUniformizer p r π]
    (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω] [ValuativeRel Ω]
    [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω]
    [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω] (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K] [Algebra K Ω]
    [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] [Algebra ℚ K]
    (T : LubinTateTower f Ω) (k : ℕ) (u : NormCompatibleTower f K T) :
    ((coatesWilesHom hπ hchar hcard f K T k u).toAdd : K) =
      (k.factorial : K) * PowerSeries.coeff k
        (PowerSeries.subst (f.formalGroup.map (algebraMap 𝒪[K₀] K)).exp
          (PowerSeries.logOf
            (PowerSeries.C
              ((algebraMap 𝒪[K] K
                (colemanSeries hπ hchar hcard f K T u : PowerSeries 𝒪[K]).constantCoeff)⁻¹) *
              (colemanSeries hπ hchar hcard f K T u : PowerSeries 𝒪[K]).map
                (algebraMap 𝒪[K] K)))) := by
  let L := FormalGroupLubinTate.ofFrobeniusSeries f
  let s : PowerSeries K := PowerSeries.logOf
    (PowerSeries.C
      ((algebraMap 𝒪[K] K
        (colemanSeries hπ hchar hcard f K T u : PowerSeries 𝒪[K]).constantCoeff)⁻¹) *
      (colemanSeries hπ hchar hcard f K T u : PowerSeries 𝒪[K]).map
        (algebraMap 𝒪[K] K))
  rw [coatesWilesHom_eq_iterate_invariantDerivation_logOf]
  have hconst := L.constantCoeff_iterate_invariantDerivation K s k
  rw [nsmul_eq_mul] at hconst
  exact hconst

private lemma coatesWilesLogDeriv_subst {A : Type*} [CommRing A] {F G : FormalGroup A}
    (φ : TauCeti.FormalGroupHom F G) (g : (PowerSeries A)ˣ)
    (g' : (PowerSeries A)ˣ) (hg' : (g' : PowerSeries A) =
      (g : PowerSeries A).subst φ.toPowerSeries) :
    coatesWilesLogDeriv F g' =
      PowerSeries.coeff 1 φ.toPowerSeries •
        (coatesWilesLogDeriv G g).subst φ.toPowerSeries := by
  have hinv_subst : ((g'⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) =
      ((g⁻¹ : (PowerSeries A)ˣ) : PowerSeries A).subst φ.toPowerSeries := by
    have hmul : (g' : PowerSeries A) *
        (((g⁻¹ : (PowerSeries A)ˣ) : PowerSeries A).subst φ.toPowerSeries) = 1 := by
      rw [hg', ← PowerSeries.subst_mul φ.hasSubst, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, PowerSeries.subst_one]
    exact (g' : (PowerSeries A)ˣ).isUnit.mul_left_cancel
      (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, hmul])
  rw [coatesWilesLogDeriv, coatesWilesLogDeriv, hg', hinv_subst,
    invariantDerivation_subst φ, PowerSeries.subst_mul φ.hasSubst, Algebra.mul_smul_comm]

private lemma iterate_invariantDerivation_subst_action {A : Type*} [CommRing A]
    (F : FormalGroup A) (φ : TauCeti.FormalGroupHom F F) (n : ℕ) (h : PowerSeries A) :
    F.invariantDerivation^[n]
        (PowerSeries.coeff 1 φ.toPowerSeries • h.subst φ.toPowerSeries) =
      (PowerSeries.coeff 1 φ.toPowerSeries) ^ (n + 1) •
        (F.invariantDerivation^[n] h).subst φ.toPowerSeries := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply' F.invariantDerivation n, ih,
      Function.iterate_succ_apply' F.invariantDerivation n h, Derivation.map_smul,
      invariantDerivation_subst φ, smul_smul]
    congr 1
    ring

/-- Galois equivariance of the Coates--Wiles homomorphisms:
`δ_k(σ • u) = χ_{LT}(σ)^k · δ_k(u)` in `𝒪[K]` for every `σ : Ω ≃ₐ[K] Ω` and `k : ℕ`. -/
theorem coatesWilesHom_galoisAction (hπ : Irreducible π) (hchar : CharP 𝓀[K₀] p)
    (hcard : Nat.card 𝓀[K₀] = p ^ r) [IsLubinTateUniformizer p r π]
    (f : FrobeniusSeries p r π) {Ω : Type*} [Field Ω] [ValuativeRel Ω]
    [TopologicalSpace Ω] [Algebra K₀ Ω] [ValuativeExtension K₀ Ω] [IsValuativeTopology Ω]
    [T2Space Ω] [Algebra.IsAlgebraic K₀ Ω] (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra K₀ K] [Algebra K Ω]
    [IsScalarTower K₀ K Ω] [ValuativeExtension K₀ K] [ValuativeExtension K Ω]
    [FiniteDimensional K₀ K] [TauCeti.IsUnramified K₀ K] (T : LubinTateTower f Ω)
    (k : ℕ) (σ : Ω ≃ₐ[K] Ω) (u : NormCompatibleTower f K T) :
    (coatesWilesHom hπ hchar hcard f K T k
        (NormCompatibleTower.galoisAction hπ hchar hcard σ u)).toAdd =
      (algebraMap 𝒪[K₀] 𝒪[K] (lubinTateTowerChar K T hπ hchar hcard σ : 𝒪[K₀])) ^ k *
        (coatesWilesHom hπ hchar hcard f K T k u).toAdd := by
  cases k with
  | zero =>
    rw [coatesWilesHom_zero_toAdd, coatesWilesHom_zero_toAdd, mul_zero]
  | succ m =>
    rw [coatesWilesHom_succ, coatesWilesHom_succ]
    let a : 𝒪[K₀]ˣ := lubinTateTowerChar K T hπ hchar hcard σ
    let φ₀ := (FormalGroupLubinTate.ofFrobeniusSeries f).action (a : 𝒪[K₀])
    let φK : TauCeti.FormalGroupHom
        (f.formalGroup.map (algebraMap 𝒪[K₀] 𝒪[K]))
        (f.formalGroup.map (algebraMap 𝒪[K₀] 𝒪[K])) :=
      φ₀.map (algebraMap 𝒪[K₀] 𝒪[K])
    have hcoeff1 : PowerSeries.coeff 1 φK.toPowerSeries = algebraMap 𝒪[K₀] 𝒪[K] (a : 𝒪[K₀]) := by
      rw [TauCeti.FormalGroupHom.map_toPowerSeries, PowerSeries.coeff_map]
      exact congrArg (algebraMap 𝒪[K₀] 𝒪[K])
        ((FormalGroupLubinTate.ofFrobeniusSeries f).coeff_one_action (a : 𝒪[K₀]))
    have hsubst_g : (colemanSeries hπ hchar hcard f K T
        (NormCompatibleTower.galoisAction hπ hchar hcard σ u) : PowerSeries 𝒪[K]) =
        (colemanSeries hπ hchar hcard f K T u : PowerSeries 𝒪[K]).subst φK.toPowerSeries := by
      dsimp [φK, φ₀]
      rw [TauCeti.FormalGroupHom.map_toPowerSeries]
      exact colemanSeries_galoisAction hπ hchar hcard f K T σ u
    have hlog := coatesWilesLogDeriv_subst φK
      (colemanSeries hπ hchar hcard f K T u)
      (colemanSeries hπ hchar hcard f K T
        (NormCompatibleTower.galoisAction hπ hchar hcard σ u))
      hsubst_g
    rw [hlog, iterate_invariantDerivation_subst_action _ φK m, hcoeff1,
      ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_smul,
      PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_eq,
      constantCoeff_subst_eq_self φK.zero_constantCoeff, smul_eq_mul]

end CoatesWilesMain

/-! ### 3. Cyclotomic norm-compatible tower witnesses, Bernoulli values, and non-vacuity -/

section CyclotomicWitnesses

/-- Local `TauCeti.FinitePadicExtension` instance for `ℚ_[p]` over itself inside
`section CyclotomicWitnesses`. -/
noncomputable local instance instCoatesWilesFinitePadicExtensionPadic (p : ℕ) [Fact p.Prime] :
    TauCeti.FinitePadicExtension ℚ_[p] p where
  algebra := Algebra.id ℚ_[p]
  toModuleFinite := @Module.Finite.self ℚ_[p] _
  toValuativeExtension := TauCeti.valuativeExtension_self ℚ_[p]

/-- The residue field of `ℚ_[p]` has cardinality `p ^ 1`. -/
theorem padic_natCard_residueField_pow_one (p : ℕ) [Fact p.Prime] :
    Nat.card 𝓀[ℚ_[p]] = p ^ 1 := by
  rw [pow_one]
  exact Padic.natCard_residueField p

/-- `ℚ_[p]` is unramified over itself. -/
theorem padic_isUnramified_self (p : ℕ) [Fact p.Prime] :
    TauCeti.IsUnramified ℚ_[p] ℚ_[p] :=
  TauCeti.isUnramified_of_finrank_eq_one (Module.finrank_self (R := ℚ_[p]))

attribute [-instance] TauCeti.FinitePadicExtension.toAlgebra
  TauCeti.FinitePadicExtension.ofInstances in
/-- `(p : 𝒪[ℚ_[p]])` is a Lubin--Tate uniformizer of parameters `(p, 1)`. -/
theorem padic_isLubinTateUniformizer (p : ℕ) [Fact p.Prime] :
    IsLubinTateUniformizer p 1 (p : 𝒪[ℚ_[p]]) :=
  isLubinTateUniformizer_of_irreducible (TauCeti.Padic.irreducible_natCast_self p)
    (TauCeti.charP_residueField ℚ_[p] p) (padic_natCard_residueField_pow_one p)

private lemma frobeniusPowerSeries_self_eq_refl (p : ℕ) [Fact p.Prime] :
    have _ : TauCeti.IsUnramified ℚ_[p] ℚ_[p] := padic_isUnramified_self p
    frobeniusPowerSeries ℚ_[p] ℚ_[p] = AlgEquiv.refl := by
  intro _
  ext1 g
  apply PowerSeries.ext
  intro k
  simp [frobeniusPowerSeries_apply, unramifiedFrobenius_self]

private lemma frobeniusPowerSeries_self_symm_iterate (p : ℕ) [Fact p.Prime] (m : ℕ)
    (g : PowerSeries 𝒪[ℚ_[p]]) :
    have _ : TauCeti.IsUnramified ℚ_[p] ℚ_[p] := padic_isUnramified_self p
    (frobeniusPowerSeries ℚ_[p] ℚ_[p]).symm^[m] g = g := by
  intro _
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, frobeniusPowerSeries_self_eq_refl]
    rfl

/-- The cyclotomic Lubin--Tate formal group `FormalGroupLubinTate.cyclotomic A p` has underlying
formal group law `X + Y + X * Y`. -/
theorem formalGroupLubinTate_cyclotomic_toPowerSeries (A : Type*) [CommRing A] (p : ℕ)
    [Fact p.Prime] [IsLubinTateUniformizer p 1 (p : A)] :
    (FormalGroupLubinTate.cyclotomic A p).toFormalGroup.toPowerSeries =
      MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
  rw [FormalGroupLubinTate.toFormalGroup_cyclotomic, FormalGroup.𝔾ₘ_toPowerSeries]

attribute [-instance] TauCeti.FinitePadicExtension.toAlgebra
  TauCeti.FinitePadicExtension.ofInstances in
/-- Norm-compatible integral tower `(-v_{n+1})_{n ≥ 0} = (1 - ζ_{p^{n+1}})_{n ≥ 0}` in any
cyclotomic Lubin--Tate tower over `ℚ_[p]` (for every prime `p`, including `p = 2`). -/
noncomputable def cyclotomicNegGenIntTower {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra ℚ_[p] Ω] [ValuativeExtension ℚ_[p] Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic ℚ_[p] Ω]
    (T : LubinTateTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) Ω) :
    NormCompatibleIntTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p] T where
  val n := evalDivisionFieldInt ℚ_[p] T n (-PowerSeries.X)
  mem_integerRing n := evalDivisionFieldInt_mem_integerRing ℚ_[p] T n (-PowerSeries.X)
  norm_succ n := by
    intro _
    have _ : TauCeti.IsUnramified ℚ_[p] ℚ_[p] := padic_isUnramified_self p
    have hnorm := evalDivisionFieldInt_norm_succ (TauCeti.Padic.irreducible_natCast_self p)
      (TauCeti.charP_residueField ℚ_[p] p) (padic_natCard_residueField_pow_one p)
      (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p] T n (-PowerSeries.X)
    rwa [colemanNorm_cyclotomic_neg_X] at hnorm

attribute [-instance] TauCeti.FinitePadicExtension.toAlgebra
  TauCeti.FinitePadicExtension.ofInstances in
/-- The `(n + 1)`-st entry of `cyclotomicNegGenIntTower T` is `1 - ζ_{p^{n+1}}`, where
`ζ_{p^{n+1}} = 1 + v_{n+1}` is a primitive `p^(n+1)`-th root of unity. -/
theorem cyclotomicNegGenIntTower_val_eq_one_sub_zeta {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra ℚ_[p] Ω] [ValuativeExtension ℚ_[p] Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic ℚ_[p] Ω]
    (T : LubinTateTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) Ω) (n : ℕ) :
    ((cyclotomicNegGenIntTower T).val n : Ω) = 1 - (1 + (T.gen (n + 1) : Ω)) ∧
      IsPrimitiveRoot (1 + (T.gen (n + 1) : Ω)) (p ^ (n + 1)) := by
  refine ⟨?_, isPrimitiveRoot_one_add_gen T (n + 1)⟩
  refine withDivisionFieldInstances ℚ_[p] T (n + 1) fun [ValuativeRel _] [TopologicalSpace _]
      [IsNonarchimedeanLocalField _] [ValuativeExtension ℚ_[p] _] [ValuativeExtension ℚ_[p] _]
      _ ↦ ?_
  change ((evalDivisionFieldInt ℚ_[p] T n (-PowerSeries.X) : divisionField ℚ_[p] T (n + 1)) :
      Ω) = _
  rw [evalDivisionFieldInt_eq, map_neg, evalAtHom_X, NegMemClass.coe_neg,
    IntermediateField.coe_neg, coe_coe_divisionFieldGen]
  ring

attribute [-instance] TauCeti.FinitePadicExtension.toAlgebra
  TauCeti.FinitePadicExtension.ofInstances in
/-- The Coleman series of `(1 - ζ_{p^{n+1}})_{n ≥ 0} = (-v_{n+1})_{n ≥ 0}` is `-T`. -/
theorem colemanSeriesInt_cyclotomicNegGenIntTower {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra ℚ_[p] Ω] [ValuativeExtension ℚ_[p] Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic ℚ_[p] Ω]
    (T : LubinTateTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) Ω) :
    have _ : TauCeti.IsUnramified ℚ_[p] ℚ_[p] := padic_isUnramified_self p
    colemanSeriesInt (TauCeti.Padic.irreducible_natCast_self p) (TauCeti.charP_residueField ℚ_[p] p)
      (padic_natCard_residueField_pow_one p) (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p] T
      (cyclotomicNegGenIntTower T) = -PowerSeries.X := by
  intro _
  symm
  refine eq_colemanSeriesInt_of_colemanNorm_eq (TauCeti.Padic.irreducible_natCast_self p)
    (TauCeti.charP_residueField ℚ_[p] p) (padic_natCard_residueField_pow_one p)
    (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p] T ?_ fun n ↦ ?_
  · rw [colemanNorm_cyclotomic_neg_X, frobeniusPowerSeries_self_eq_refl]
    rfl
  · intro _ _ _ _ _
    rw [frobeniusPowerSeries_self_symm_iterate, ← evalDivisionFieldInt_eq]
    rfl

attribute [-instance] TauCeti.FinitePadicExtension.toAlgebra
  TauCeti.FinitePadicExtension.ofInstances in
/-- Constant norm-compatible root-of-unity tower `(ω)_{n ≥ 0}` for any `ω : 𝒪[ℚ_[p]]ˣ` satisfying
`ω ^ p = ω` (e.g. `ω = -1` for odd `p`, or any `(p - 1)`-th root of unity in `ℤ_[p]ˣ`). -/
noncomputable def constRootOfUnityTower {p : ℕ} [Fact p.Prime] (ω : 𝒪[ℚ_[p]]ˣ) (hω : ω ^ p = ω)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra ℚ_[p] Ω]
    [ValuativeExtension ℚ_[p] Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic ℚ_[p] Ω]
    (T : LubinTateTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) Ω) :
    NormCompatibleTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p] T where
  val _ := Units.map (algebraMap 𝒪[ℚ_[p]] (divisionField ℚ_[p] T _)).toMonoidHom ω
  valuation_eq_one n := by
    have hcoe : ((((Units.map (algebraMap 𝒪[ℚ_[p]] (divisionField ℚ_[p] T (n + 1))).toMonoidHom
        ω : (divisionField ℚ_[p] T (n + 1))ˣ) : divisionField ℚ_[p] T (n + 1)) : Ω)) =
        algebraMap ℚ_[p] Ω ((ω : 𝒪[ℚ_[p]]) : ℚ_[p]) := by
      change algebraMap (divisionField ℚ_[p] T (n + 1)) Ω
          (algebraMap 𝒪[ℚ_[p]] (divisionField ℚ_[p] T (n + 1)) (ω : 𝒪[ℚ_[p]])) = _
      rw [IsScalarTower.algebraMap_apply 𝒪[ℚ_[p]] ℚ_[p] (divisionField ℚ_[p] T (n + 1)),
        ← IsScalarTower.algebraMap_apply ℚ_[p] (divisionField ℚ_[p] T (n + 1)) Ω]
      rfl
    rw [hcoe]
    have hq : valuation ℚ_[p] ((ω : 𝒪[ℚ_[p]]) : ℚ_[p]) = 1 :=
      (Valuation.integer.integers (valuation ℚ_[p])).valuation_unit ω
    have hv1 : algebraMap ℚ_[p] Ω ((ω : 𝒪[ℚ_[p]]) : ℚ_[p]) ≤ᵥ (1 : Ω) := by
      rw [← map_one (algebraMap ℚ_[p] Ω), ValuativeExtension.vle_iff_vle]
      exact (Valuation.vle_iff_le (v := valuation ℚ_[p])).2 hq.le
    have hv2 : (1 : Ω) ≤ᵥ algebraMap ℚ_[p] Ω ((ω : 𝒪[ℚ_[p]]) : ℚ_[p]) := by
      rw [← map_one (algebraMap ℚ_[p] Ω), ValuativeExtension.vle_iff_vle]
      exact (Valuation.vle_iff_le (v := valuation ℚ_[p])).2 hq.ge
    exact le_antisymm
      ((Valuation.vle_iff_le (v := valuation Ω)).1 (by simpa only [map_one] using hv1))
      ((Valuation.vle_iff_le (v := valuation Ω)).1 (by simpa only [map_one] using hv2))
  norm_succ n := by
    intro _
    have _ : TauCeti.IsUnramified ℚ_[p] ℚ_[p] := padic_isUnramified_self p
    have hπ := TauCeti.Padic.irreducible_natCast_self p
    have hchar := TauCeti.charP_residueField ℚ_[p] p
    have hcard := padic_natCard_residueField_pow_one p
    have hcn : colemanNorm hπ hchar hcard (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p]
        (PowerSeries.C (ω : 𝒪[ℚ_[p]])) = PowerSeries.C (ω : 𝒪[ℚ_[p]]) := by
      rw [colemanNorm_C, pow_one, ← Units.val_pow_eq_pow_val, hω]
    have hev : ∀ m : ℕ,
        evalDivisionFieldInt ℚ_[p] T m (PowerSeries.C (ω : 𝒪[ℚ_[p]])) =
          algebraMap 𝒪[ℚ_[p]] (divisionField ℚ_[p] T (m + 1)) (ω : 𝒪[ℚ_[p]]) :=
      fun m ↦ withDivisionFieldInstances ℚ_[p] T (m + 1) fun [ValuativeRel _]
          [TopologicalSpace _] [IsNonarchimedeanLocalField _] [ValuativeExtension ℚ_[p] _]
          [ValuativeExtension ℚ_[p] _] _ ↦ by
        rw [evalDivisionFieldInt_eq, PowerSeries.C_eq_algebraMap, AlgHom.commutes]
        rfl
    have hnorm := evalDivisionFieldInt_norm_succ hπ hchar hcard
      (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p] T n (PowerSeries.C (ω : 𝒪[ℚ_[p]]))
    rw [hcn, hev n, hev (n + 1)] at hnorm
    exact hnorm

attribute [-instance] TauCeti.FinitePadicExtension.toAlgebra
  TauCeti.FinitePadicExtension.ofInstances in
/-- A constant root-of-unity tower `(ω)_{n ≥ 0}` (`ω ^ p = ω`) has constant Coleman series
`PowerSeries.C (ω : 𝒪[ℚ_[p]])`. -/
theorem colemanSeries_constRootOfUnityTower {p : ℕ} [Fact p.Prime] (ω : 𝒪[ℚ_[p]]ˣ)
    (hω : ω ^ p = ω) {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra ℚ_[p] Ω]
    [ValuativeExtension ℚ_[p] Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic ℚ_[p] Ω]
    (T : LubinTateTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) Ω) :
    have _ : TauCeti.IsUnramified ℚ_[p] ℚ_[p] := padic_isUnramified_self p
    (colemanSeries (TauCeti.Padic.irreducible_natCast_self p) (TauCeti.charP_residueField ℚ_[p] p)
      (padic_natCard_residueField_pow_one p) (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p] T
      (constRootOfUnityTower ω hω T) : PowerSeries 𝒪[ℚ_[p]]) =
      PowerSeries.C (ω : 𝒪[ℚ_[p]]) := by
  intro _
  symm
  refine eq_colemanSeries_coe_of_colemanNorm_eq (TauCeti.Padic.irreducible_natCast_self p)
    (TauCeti.charP_residueField ℚ_[p] p) (padic_natCard_residueField_pow_one p)
    (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p] T ?_ fun n ↦ ?_
  · rw [colemanNorm_C, pow_one, ← Units.val_pow_eq_pow_val, hω, frobeniusPowerSeries_self_eq_refl]
    rfl
  · intro _ _ _ _ _
    rw [frobeniusPowerSeries_self_symm_iterate, PowerSeries.C_eq_algebraMap, AlgHom.commutes]
    rfl

attribute [-instance] TauCeti.FinitePadicExtension.toAlgebra
  TauCeti.FinitePadicExtension.ofInstances in
/-- Every Coates--Wiles homomorphism `δ_k` (`k ≥ 0`, in particular `k ≥ 1`) vanishes identically on
a constant root-of-unity tower `(ω)_{n ≥ 0}`. -/
theorem coatesWilesHom_constRootOfUnityTower {p : ℕ} [Fact p.Prime] (ω : 𝒪[ℚ_[p]]ˣ)
    (hω : ω ^ p = ω) {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra ℚ_[p] Ω]
    [ValuativeExtension ℚ_[p] Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic ℚ_[p] Ω]
    (T : LubinTateTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) Ω) (k : ℕ) :
    have _ : TauCeti.IsUnramified ℚ_[p] ℚ_[p] := padic_isUnramified_self p
    (coatesWilesHom (TauCeti.Padic.irreducible_natCast_self p) (TauCeti.charP_residueField ℚ_[p] p)
      (padic_natCard_residueField_pow_one p) (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p] T k
      (constRootOfUnityTower ω hω T)).toAdd = 0 := by
  intro _
  cases k with
  | zero => exact coatesWilesHom_zero_toAdd _ _ _ _ _ _ _
  | succ m =>
    have _ : IsLubinTateUniformizer p 1 (p : 𝒪[ℚ_[p]]) := padic_isLubinTateUniformizer p
    rw [coatesWilesHom_succ]
    have hconst : colemanSeries (TauCeti.Padic.irreducible_natCast_self p)
        (TauCeti.charP_residueField ℚ_[p] p) (padic_natCard_residueField_pow_one p)
        (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p] T (constRootOfUnityTower ω hω T) =
        Units.map (PowerSeries.C : 𝒪[ℚ_[p]] →+* PowerSeries 𝒪[ℚ_[p]]) ω := by
      apply Units.ext
      exact colemanSeries_constRootOfUnityTower ω hω T
    rw [hconst, coatesWilesLogDeriv_C (A := 𝒪[ℚ_[p]]), iterate_invariantDerivation_zero,
      PowerSeries.constantCoeff_zero]

/-- Norm-compatible unit tower `(-1)_{n ≥ 0}` in any cyclotomic Lubin--Tate tower over `ℚ_[p]`
for an odd prime `p`. -/
noncomputable def cyclotomicNegOneTower {p : ℕ} [Fact p.Prime] (hp : Odd p) {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra ℚ_[p] Ω] [ValuativeExtension ℚ_[p] Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic ℚ_[p] Ω]
    (T : LubinTateTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) Ω) :
    NormCompatibleTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p] T :=
  constRootOfUnityTower (-1 : 𝒪[ℚ_[p]]ˣ) (by rw [hp.neg_one_pow]) T

attribute [-instance] TauCeti.FinitePadicExtension.toAlgebra
  TauCeti.FinitePadicExtension.ofInstances in
/-- The constant root-of-unity tower `(-1)_{n ≥ 0}` has constant Coleman series `-1`. -/
theorem colemanSeries_cyclotomicNegOneTower {p : ℕ} [Fact p.Prime] (hp : Odd p) {Ω : Type*}
    [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra ℚ_[p] Ω] [ValuativeExtension ℚ_[p] Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic ℚ_[p] Ω]
    (T : LubinTateTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) Ω) :
    have _ : TauCeti.IsUnramified ℚ_[p] ℚ_[p] := padic_isUnramified_self p
    (colemanSeries (TauCeti.Padic.irreducible_natCast_self p) (TauCeti.charP_residueField ℚ_[p] p)
      (padic_natCard_residueField_pow_one p) (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p] T
      (cyclotomicNegOneTower hp T) : PowerSeries 𝒪[ℚ_[p]]) =
      PowerSeries.C (-1 : 𝒪[ℚ_[p]]) :=
  colemanSeries_constRootOfUnityTower (-1 : 𝒪[ℚ_[p]]ˣ) (by rw [hp.neg_one_pow]) T

attribute [-instance] TauCeti.FinitePadicExtension.toAlgebra
  TauCeti.FinitePadicExtension.ofInstances in
/-- All Coates--Wiles homomorphisms `δ_k` (`k ≥ 0`, hence all `k ≥ 1`) vanish identically on
`cyclotomicNegOneTower`. -/
theorem coatesWilesHom_cyclotomicNegOneTower {p : ℕ} [Fact p.Prime] (hp : Odd p) {Ω : Type*}
    [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra ℚ_[p] Ω]
    [ValuativeExtension ℚ_[p] Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic ℚ_[p] Ω]
    (T : LubinTateTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) Ω) (k : ℕ) :
    have _ : TauCeti.IsUnramified ℚ_[p] ℚ_[p] := padic_isUnramified_self p
    (coatesWilesHom (TauCeti.Padic.irreducible_natCast_self p) (TauCeti.charP_residueField ℚ_[p] p)
      (padic_natCard_residueField_pow_one p) (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p] T k
      (cyclotomicNegOneTower hp T)).toAdd = 0 :=
  coatesWilesHom_constRootOfUnityTower (-1 : 𝒪[ℚ_[p]]ˣ) (by rw [hp.neg_one_pow]) T k

private lemma norm_one_add_X_cyclotomic {A : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [IsAdicComplete (maximalIdeal A) A] {p : ℕ} [NeZero p]
    (hp : p.Prime)
    (hhmod : PowerSeries.map (residue A) ((1 + PowerSeries.X : PowerSeries A) ^ p - 1) =
      PowerSeries.X ^ p) :
    (Algebra.norm (substSubalgebra ((1 + PowerSeries.X : PowerSeries A) ^ p - 1)
      (by simp : ((1 + PowerSeries.X : PowerSeries A) ^ p - 1).constantCoeff = 0))
      (1 + PowerSeries.X : PowerSeries A) : PowerSeries A) =
      (-1 : A) ^ (p + 1) • (1 + ((1 + PowerSeries.X : PowerSeries A) ^ p - 1)) := by
  let R := PowerSeries A
  let h : R := (1 + PowerSeries.X : R) ^ p - 1
  have hh0 : h.constantCoeff = 0 := by simp [h]
  let S := substSubalgebra h hh0
  let Y : R := 1 + PowerSeries.X
  obtain ⟨b', hb'⟩ := basis_one_add_X hp hh0 hhmod
  let M := Algebra.leftMulMatrix b' Y
  let jLast : Fin p := ⟨p - 1, Nat.sub_lt hp.pos one_pos⟩
  have hη_mem : 1 + h ∈ S := S.add_mem S.one_mem ⟨PowerSeries.X, by
    simpa [PowerSeries.coe_substAlgHom] using
      PowerSeries.subst_X (R := A) (.of_constantCoeff_zero' hh0)⟩
  let η : S := ⟨1 + h, hη_mem⟩
  have hYp : Y ^ p = (η : R) := by
    change (1 + PowerSeries.X : R) ^ p = 1 + ((1 + PowerSeries.X : R) ^ p - 1)
    ring
  have hrot_last : finRotate p jLast = 0 := by
    apply Fin.ext
    rw [finRotate_apply, Fin.val_add, Fin.val_one' p, Nat.mod_eq_of_lt hp.one_lt,
      show (jLast : ℕ) = p - 1 from rfl, Nat.sub_add_cancel hp.pos, Nat.mod_self, Fin.val_zero]
  have hM_entry : ∀ i j : Fin p,
      M i j = if i = finRotate p j then (if j = jLast then η else 1) else 0 := by
    intro i j
    have hmul : Y * b' j = (if j = jLast then η else 1) • b' (finRotate p j) := by
      by_cases hj : j = jLast
      · subst hj
        rw [ite_eq_left rfl, hrot_last, hb', hb', Fin.val_zero, pow_zero,
          show (jLast : ℕ) = p - 1 from rfl, ← pow_succ', Nat.sub_add_cancel hp.pos, hYp,
          Algebra.smul_def, mul_one]
        rfl
      · have hj_lt : (j : ℕ) + 1 < p := by
          have hval : (j : ℕ) ≠ p - 1 := fun hval ↦ hj (Fin.ext hval)
          omega
        have hrot : finRotate p j = ⟨(j : ℕ) + 1, hj_lt⟩ := by
          apply Fin.ext
          rw [finRotate_apply, Fin.val_add, Fin.val_one' p, Nat.mod_eq_of_lt hp.one_lt,
            Nat.mod_eq_of_lt hj_lt]
        rw [ite_eq_right hj, one_smul, hb', hb', hrot, ← pow_succ']
    have hcoeff : M i j = b'.repr (Y * b' j) i := by
      dsimp only [M]
      rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
      rfl
    simp only [hcoeff, hmul, map_smul, b'.repr_self, Finsupp.coe_smul, Pi.smul_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, eq_comm]
  have hdet_eq : M.det = Equiv.Perm.sign (finRotate p) • ∏ j : Fin p, M (finRotate p j) j := by
    rw [Matrix.det_apply]
    refine Finset.sum_eq_single (finRotate p) ?_ (fun hm ↦ False.elim (hm (Finset.mem_univ _)))
    intro σ _ hne
    have hex : ∃ j : Fin p, σ j ≠ finRotate p j := by
      by_contra hall
      push Not at hall
      exact hne (Equiv.ext hall)
    obtain ⟨j, hj_ne⟩ := hex
    have hzero : M (σ j) j = 0 := by
      rw [hM_entry (σ j) j, ite_eq_right hj_ne]
    have hprod0 : (∏ i : Fin p, M (σ i) i) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hzero
    rw [hprod0, smul_zero]
  have hprod : ∏ j : Fin p, M (finRotate p j) j = η := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ M (finRotate p j) j) (Finset.mem_univ jLast)]
    have h1 : M (finRotate p jLast) jLast = η := by rw [hM_entry]; simp
    have h2 : ∏ j ∈ Finset.univ.erase jLast, M (finRotate p j) j = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hj_ne : j ≠ jLast := (Finset.mem_erase.1 hj).1
      rw [hM_entry, ite_eq_left rfl, ite_eq_right hj_ne]
    rw [h1, h2, mul_one]
  rw [Algebra.norm_eq_matrix_det b' Y, hdet_eq, hprod, sign_finRotate]
  change ((((-1 : ℤˣ) ^ (p - 1)) • (η : S) : S) : R) = _
  have hzsm : ((((-1 : ℤˣ) ^ (p - 1)) • (η : S) : S) : R) =
      ((-1 : ℤ) ^ (p - 1)) • (η : R) := by
    change S.val ((((-1 : ℤˣ) ^ (p - 1) : ℤˣ) : ℤ) • η) = _
    rw [map_zsmul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    rfl
  rw [hzsm, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have hp1 : p + 1 = (p - 1) + 2 := by have := hp.pos; omega
  rw [hp1, pow_add, neg_one_sq, mul_one, Algebra.smul_def, map_pow, map_neg, map_one]

/-- For every odd prime `p` and every compatible nonarchimedean local field `K / ℚ_[p]`,
`colemanNorm` for the cyclotomic Frobenius series fixes `1 + T`. -/
theorem colemanNorm_cyclotomic_one_add_X_of_odd {p : ℕ} [Fact p.Prime]
    (hπ : Irreducible (p : 𝒪[ℚ_[p]])) (hchar : CharP 𝓀[ℚ_[p]] p)
    (hcard : Nat.card 𝓀[ℚ_[p]] = p ^ 1)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
    (hp : Odd p) :
    colemanNorm hπ hchar hcard (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) K
        (1 + PowerSeries.X) = 1 + PowerSeries.X := by
  have hpr : p.Prime := Fact.out
  have _ : NeZero p := ⟨hpr.ne_zero⟩
  have _ : IsAdicComplete 𝓂[K] 𝒪[K] := isAdicComplete_maximalIdeal_integerRing
  let f := FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p
  let h : PowerSeries 𝒪[K] := f.toPowerSeries.map (algebraMap 𝒪[ℚ_[p]] 𝒪[K])
  have hh_eq : h = (1 + PowerSeries.X : PowerSeries 𝒪[K]) ^ p - 1 := by
    dsimp [h, f]
    rw [FrobeniusSeries.cyclotomic_toPowerSeries, map_sub, map_pow, map_add, map_one,
      PowerSeries.map_X]
  have hh0 : h.constantCoeff = 0 := map_algebraMap_f_constantCoeff f
  have hhmod : PowerSeries.map (residue 𝒪[K]) h = PowerSeries.X ^ p := by
    simpa only [pow_one] using map_residue_map_algebraMap_f (L := K) hπ f
  have hh_ne : h ≠ 0 := by
    intro h0
    have hres := congrArg (PowerSeries.map (residue 𝒪[K])) h0
    rw [hhmod, map_zero] at hres
    have hc := congrArg (PowerSeries.coeff p) hres
    simp [PowerSeries.coeff_X_pow] at hc
  have hsub : PowerSeries.HasSubst h := .of_constantCoeff_zero' hh0
  apply PowerSeries.substAlgHom_injective hsub hh_ne
  have hnorm := norm_one_add_X_cyclotomic (A := 𝒪[K]) hpr (by simpa only [← hh_eq] using hhmod)
  have hh_c0 : ((1 + PowerSeries.X : PowerSeries 𝒪[K]) ^ p - 1).constantCoeff = 0 := by simp
  have hnorm_eq : (Algebra.norm (substSubalgebra h hh0) (1 + PowerSeries.X : PowerSeries 𝒪[K]) :
      PowerSeries 𝒪[K]) = (-1 : 𝒪[K]) ^ (p + 1) • (1 + h) := by
    have haux : ∀ {h₁ h₂ : PowerSeries 𝒪[K]} (hh : h₁ = h₂) (hh₁ : h₁.constantCoeff = 0)
        (hh₂ : h₂.constantCoeff = 0) (g : PowerSeries 𝒪[K]),
        ((Algebra.norm (substSubalgebra h₁ hh₁) g : substSubalgebra h₁ hh₁) : PowerSeries 𝒪[K]) =
          ((Algebra.norm (substSubalgebra h₂ hh₂) g : substSubalgebra h₂ hh₂) :
            PowerSeries 𝒪[K]) := by
      intro h₁ h₂ hh hh₁ hh₂ g; subst hh; rfl
    rw [haux hh_eq hh0 hh_c0 _, hnorm, ← hh_eq]
  rw [PowerSeries.coe_substAlgHom hsub, colemanNorm_subst, hnorm_eq, hp.add_one.neg_one_pow,
    one_smul, ← PowerSeries.coe_substAlgHom hsub, map_add, map_one, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X hsub]

attribute [-instance] TauCeti.FinitePadicExtension.toAlgebra
  TauCeti.FinitePadicExtension.ofInstances in
/-- Norm-compatible tower of `p^n`-th roots of unity `(1 + v_{n+1})_{n ≥ 0}` in any cyclotomic
Lubin--Tate tower over `ℚ_[p]` for an odd prime `p`. -/
noncomputable def cyclotomicRootsOfUnityTower {p : ℕ} [Fact p.Prime] (hp : Odd p) {Ω : Type*}
    [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra ℚ_[p] Ω]
    [ValuativeExtension ℚ_[p] Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic ℚ_[p] Ω]
    (T : LubinTateTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) Ω) :
    NormCompatibleTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p] T where
  val n :=
    have hv_lt : valuation Ω (T.gen (n + 1) : Ω) < 1 := T.valuation_gen_lt_one (n + 1)
    have hval1 : valuation Ω (1 + (T.gen (n + 1) : Ω)) = 1 := by
      rw [← map_one (valuation Ω)] at hv_lt
      simpa [add_comm] using (valuation Ω).map_add_eq_of_lt_left hv_lt
    let z : divisionField ℚ_[p] T (n + 1) :=
      1 + ⟨(T.gen (n + 1) : Ω), IntermediateField.mem_adjoin_simple_self ℚ_[p] _⟩
    Units.mk0 z fun h0 ↦ by
      have h0Ω : 1 + (T.gen (n + 1) : Ω) = 0 := by
        simpa [z] using congrArg (fun w : divisionField ℚ_[p] T (n + 1) ↦ (w : Ω)) h0
      rw [h0Ω, map_zero] at hval1
      exact zero_ne_one hval1
  valuation_eq_one n := by
    have hv_lt : valuation Ω (T.gen (n + 1) : Ω) < 1 := T.valuation_gen_lt_one (n + 1)
    rw [← map_one (valuation Ω)] at hv_lt
    simpa [add_comm] using (valuation Ω).map_add_eq_of_lt_left hv_lt
  norm_succ n := by
    intro _
    have _ : TauCeti.IsUnramified ℚ_[p] ℚ_[p] := padic_isUnramified_self p
    have hπ := TauCeti.Padic.irreducible_natCast_self p
    have hchar := TauCeti.charP_residueField ℚ_[p] p
    have hcard := padic_natCard_residueField_pow_one p
    have hev : ∀ m : ℕ, evalDivisionFieldInt ℚ_[p] T m (1 + PowerSeries.X) =
        1 + ⟨(T.gen (m + 1) : Ω), IntermediateField.mem_adjoin_simple_self ℚ_[p] _⟩ :=
      fun m ↦ withDivisionFieldInstances ℚ_[p] T (m + 1) fun [ValuativeRel _]
          [TopologicalSpace _] [IsNonarchimedeanLocalField _] [ValuativeExtension ℚ_[p] _]
          [ValuativeExtension ℚ_[p] _] _ ↦ by
        rw [evalDivisionFieldInt_eq, map_add, map_one, evalAtHom_X, AddMemClass.coe_add,
          OneMemClass.coe_one]
        apply Subtype.ext
        exact congrArg (1 + ·) (coe_coe_divisionFieldGen ℚ_[p] T (m + 1))
    have hnorm := evalDivisionFieldInt_norm_succ hπ hchar hcard
      (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p] T n (1 + PowerSeries.X)
    rw [colemanNorm_cyclotomic_one_add_X_of_odd hπ hchar hcard ℚ_[p] hp, hev n, hev (n + 1)]
      at hnorm
    exact hnorm

attribute [-instance] TauCeti.FinitePadicExtension.toAlgebra
  TauCeti.FinitePadicExtension.ofInstances in
/-- The Coleman series of `(1 + v_{n+1})_{n ≥ 0}` is `1 + T`. -/
theorem colemanSeries_cyclotomicRootsOfUnityTower {p : ℕ} [Fact p.Prime] (hp : Odd p)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra ℚ_[p] Ω]
    [ValuativeExtension ℚ_[p] Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic ℚ_[p] Ω]
    (T : LubinTateTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) Ω) :
    have _ : TauCeti.IsUnramified ℚ_[p] ℚ_[p] := padic_isUnramified_self p
    (colemanSeries (TauCeti.Padic.irreducible_natCast_self p) (TauCeti.charP_residueField ℚ_[p] p)
      (padic_natCard_residueField_pow_one p) (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p] T
      (cyclotomicRootsOfUnityTower hp T) : PowerSeries 𝒪[ℚ_[p]]) = 1 + PowerSeries.X := by
  intro _
  symm
  refine eq_colemanSeries_coe_of_colemanNorm_eq (TauCeti.Padic.irreducible_natCast_self p)
    (TauCeti.charP_residueField ℚ_[p] p) (padic_natCard_residueField_pow_one p)
    (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p] T ?_ fun n ↦ ?_
  · rw [colemanNorm_cyclotomic_one_add_X_of_odd _ _ _ ℚ_[p] hp, frobeniusPowerSeries_self_eq_refl]
    rfl
  · intro _ _ _ _ _
    rw [frobeniusPowerSeries_self_symm_iterate, map_add, map_one, evalAtHom_X,
      AddMemClass.coe_add, OneMemClass.coe_one]
    apply Subtype.ext
    exact congrArg (1 + ·) (coe_coe_divisionFieldGen ℚ_[p] T (n + 1))

attribute [-instance] TauCeti.FinitePadicExtension.toAlgebra
  TauCeti.FinitePadicExtension.ofInstances in
private lemma coatesWilesLogDeriv_cyclotomicRootsOfUnityTower {p : ℕ} [Fact p.Prime]
    (hp : Odd p) [IsLubinTateUniformizer p 1 (p : 𝒪[ℚ_[p]])]
    [TauCeti.IsUnramified ℚ_[p] ℚ_[p]] {Ω : Type*} [Field Ω]
    [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra ℚ_[p] Ω]
    [ValuativeExtension ℚ_[p] Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic ℚ_[p] Ω]
    (T : LubinTateTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) Ω) :
    coatesWilesLogDeriv
      ((FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p).formalGroup.map (algebraMap 𝒪[ℚ_[p]] 𝒪[ℚ_[p]]))
      (colemanSeries (TauCeti.Padic.irreducible_natCast_self p) (TauCeti.charP_residueField ℚ_[p] p)
        (padic_natCard_residueField_pow_one p) (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p] T
        (cyclotomicRootsOfUnityTower hp T)) = 1 := by
  have hπ := TauCeti.Padic.irreducible_natCast_self p
  have hchar := TauCeti.charP_residueField ℚ_[p] p
  have hcard := padic_natCard_residueField_pow_one p
  let f := FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p
  have hF : f.formalGroup.map (algebraMap 𝒪[ℚ_[p]] 𝒪[ℚ_[p]]) = FormalGroup.𝔾ₘ := by
    rw [FrobeniusSeries.formalGroup_cyclotomic, Algebra.algebraMap_self, FormalGroup.map_id]
  let gU := colemanSeries hπ hchar hcard f ℚ_[p] T (cyclotomicRootsOfUnityTower hp T)
  have hgU : (gU : PowerSeries 𝒪[ℚ_[p]]) = 1 + PowerSeries.X :=
    colemanSeries_cyclotomicRootsOfUnityTower hp T
  have hω : (1 + PowerSeries.X : PowerSeries 𝒪[ℚ_[p]]) *
      (FormalGroup.𝔾ₘ (R := 𝒪[ℚ_[p]])).invariantDifferential = 1 := by
    rw [FormalGroup.invariantDifferential_𝔾ₘ]
    ext (_ | n)
    · simp
    · rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n),
        pow_succ, mul_neg_one, neg_add_cancel]
  have hunit_ω : IsUnit (FormalGroup.𝔾ₘ (R := 𝒪[ℚ_[p]])).invariantDifferential := by
    rw [PowerSeries.isUnit_iff_constantCoeff, FormalGroup.constantCoeff_invariantDifferential]
    exact isUnit_one
  have hD : (FormalGroup.𝔾ₘ (R := 𝒪[ℚ_[p]])).invariantDerivation (1 + PowerSeries.X) =
      1 + PowerSeries.X := by
    refine hunit_ω.mul_left_cancel ?_
    rw [FormalGroup.invariantDifferential_mul_invariantDerivation, map_add,
      PowerSeries.derivative_one, zero_add, PowerSeries.derivative_X, mul_comm, hω]
  have hDgU : (FormalGroup.𝔾ₘ (R := 𝒪[ℚ_[p]])).invariantDerivation
      (gU : PowerSeries 𝒪[ℚ_[p]]) = (gU : PowerSeries 𝒪[ℚ_[p]]) := by
    rw [hgU, hD]
  rw [hF, coatesWilesLogDeriv]
  change ((gU⁻¹ : (PowerSeries 𝒪[ℚ_[p]])ˣ) : PowerSeries 𝒪[ℚ_[p]]) *
    (FormalGroup.𝔾ₘ (R := 𝒪[ℚ_[p]])).invariantDerivation (gU : PowerSeries 𝒪[ℚ_[p]]) = 1
  rw [hDgU, ← Units.val_mul, inv_mul_cancel, Units.val_one]

attribute [-instance] TauCeti.FinitePadicExtension.toAlgebra
  TauCeti.FinitePadicExtension.ofInstances in
/-- Evaluates the first Coates--Wiles homomorphism `δ₁` on `cyclotomicRootsOfUnityTower hp T`
as `1`. -/
theorem coatesWilesHom_cyclotomicRootsOfUnityTower_one {p : ℕ} [Fact p.Prime] (hp : Odd p)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra ℚ_[p] Ω]
    [ValuativeExtension ℚ_[p] Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic ℚ_[p] Ω]
    (T : LubinTateTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) Ω) :
    have _ : TauCeti.IsUnramified ℚ_[p] ℚ_[p] := padic_isUnramified_self p
    (coatesWilesHom (TauCeti.Padic.irreducible_natCast_self p) (TauCeti.charP_residueField ℚ_[p] p)
      (padic_natCard_residueField_pow_one p) (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p] T 1
      (cyclotomicRootsOfUnityTower hp T)).toAdd = 1 := by
  intro _
  let _ : IsLubinTateUniformizer p 1 (p : 𝒪[ℚ_[p]]) := padic_isLubinTateUniformizer p
  rw [coatesWilesHom_succ, Function.iterate_zero, id_eq]
  exact (congrArg _ (coatesWilesLogDeriv_cyclotomicRootsOfUnityTower hp T)).trans
    PowerSeries.constantCoeff_one

attribute [-instance] TauCeti.FinitePadicExtension.toAlgebra
  TauCeti.FinitePadicExtension.ofInstances in
/-- Vanishing of the `k`-th Coates--Wiles homomorphism `δ_k` (`2 ≤ k`) on
`cyclotomicRootsOfUnityTower hp T`. -/
theorem coatesWilesHom_cyclotomicRootsOfUnityTower_ge_two {p : ℕ} [Fact p.Prime] (hp : Odd p)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra ℚ_[p] Ω]
    [ValuativeExtension ℚ_[p] Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic ℚ_[p] Ω]
    (T : LubinTateTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) Ω) {k : ℕ} (hk : 2 ≤ k) :
    have _ : TauCeti.IsUnramified ℚ_[p] ℚ_[p] := padic_isUnramified_self p
    (coatesWilesHom (TauCeti.Padic.irreducible_natCast_self p) (TauCeti.charP_residueField ℚ_[p] p)
      (padic_natCard_residueField_pow_one p) (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p] T k
      (cyclotomicRootsOfUnityTower hp T)).toAdd = 0 := by
  intro _
  let _ : IsLubinTateUniformizer p 1 (p : 𝒪[ℚ_[p]]) := padic_isLubinTateUniformizer p
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2 + m = (m + 1) + 1 by omega, coatesWilesHom_succ]
  refine (congrArg PowerSeries.constantCoeff (congrArg _
    (coatesWilesLogDeriv_cyclotomicRootsOfUnityTower hp T))).trans ?_
  rw [Function.iterate_succ_apply, Derivation.map_one_eq_zero,
    iterate_invariantDerivation_zero, PowerSeries.constantCoeff_zero]

attribute [-instance] TauCeti.FinitePadicExtension.toAlgebra
  TauCeti.FinitePadicExtension.ofInstances in
/-- Norm-compatible cyclotomic unit tower `u^{(a)} = (((1 + v_{n+1})^a - 1) / v_{n+1})_{n ≥ 0}`
for every `a ≥ 1` with `¬ p ∣ a`. -/
noncomputable def cyclotomicUnitTower {p : ℕ} [Fact p.Prime] (a : ℕ) (ha : 1 ≤ a) (hpa : ¬ p ∣ a)
    {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra ℚ_[p] Ω]
    [ValuativeExtension ℚ_[p] Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic ℚ_[p] Ω]
    (T : LubinTateTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) Ω) :
    NormCompatibleTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p] T :=
  have _ : TauCeti.IsUnramified ℚ_[p] ℚ_[p] := padic_isUnramified_self p
  let hπ := TauCeti.Padic.irreducible_natCast_self p
  let hchar := TauCeti.charP_residueField ℚ_[p] p
  let hcard := padic_natCard_residueField_pow_one p
  let f := FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p
  let g : PowerSeries 𝒪[ℚ_[p]] := ∑ j ∈ Finset.range a, (1 + PowerSeries.X) ^ j
  have hunit_a : IsUnit (a : 𝒪[ℚ_[p]]) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
    let _ : CharP 𝓀[ℚ_[p]] p := hchar
    rw [map_natCast, CharP.cast_eq_zero_iff 𝓀[ℚ_[p]] p a]
    exact hpa
  have hunit_g : IsUnit g := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simpa [g] using hunit_a
  have hcol : hunit_g.unit ∈ colemanUnitSubgroup hπ hchar hcard f ℚ_[p] := by
    rw [mem_colemanUnitSubgroup]
    change colemanNorm hπ hchar hcard f ℚ_[p] g = frobeniusPowerSeries ℚ_[p] ℚ_[p] g
    rw [colemanNorm_cyclotomic_unitRatio hπ hchar hcard ℚ_[p] a ha hpa,
      frobeniusPowerSeries_self_eq_refl]
    rfl
  colemanEvalHom hπ hchar hcard f ℚ_[p] T ⟨hunit_g.unit, hcol⟩

attribute [-instance] TauCeti.FinitePadicExtension.toAlgebra
  TauCeti.FinitePadicExtension.ofInstances in
/-- The Coleman series of `cyclotomicUnitTower a ha hpa T` is
`∑ j ∈ Finset.range a, (1 + T)^j`. -/
theorem colemanSeries_cyclotomicUnitTower {p : ℕ} [Fact p.Prime] (a : ℕ) (ha : 1 ≤ a)
    (hpa : ¬ p ∣ a) {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra ℚ_[p] Ω]
    [ValuativeExtension ℚ_[p] Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic ℚ_[p] Ω]
    (T : LubinTateTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) Ω) :
    have _ : TauCeti.IsUnramified ℚ_[p] ℚ_[p] := padic_isUnramified_self p
    (colemanSeries (TauCeti.Padic.irreducible_natCast_self p) (TauCeti.charP_residueField ℚ_[p] p)
      (padic_natCard_residueField_pow_one p) (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p] T
      (cyclotomicUnitTower a ha hpa T) : PowerSeries 𝒪[ℚ_[p]]) =
      ∑ j ∈ Finset.range a, (1 + PowerSeries.X) ^ j := by
  intro _
  symm
  refine eq_colemanSeries_coe_of_colemanNorm_eq (TauCeti.Padic.irreducible_natCast_self p)
    (TauCeti.charP_residueField ℚ_[p] p) (padic_natCard_residueField_pow_one p)
    (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p] T ?_ fun n ↦ ?_
  · rw [colemanNorm_cyclotomic_unitRatio _ _ _ ℚ_[p] a ha hpa, frobeniusPowerSeries_self_eq_refl]
    rfl
  · intro _ _ _ _ _
    dsimp only [cyclotomicUnitTower]
    rw [colemanEvalHom_val_coe, frobeniusPowerSeries_self_symm_iterate,
      frobeniusPowerSeries_self_symm_iterate]
    congr 2

private lemma X_mul_derivative_logOf_cyclotomicUnit {p : ℕ} [Fact p.Prime] (a : ℕ) (ha : 1 ≤ a) :
    let g : PowerSeries ℚ_[p] := ∑ j ∈ Finset.range a, (1 + PowerSeries.X) ^ j
    let gNorm : PowerSeries ℚ_[p] := PowerSeries.C ((a : ℚ_[p])⁻¹) * g
    let E : PowerSeries ℚ_[p] := PowerSeries.exp ℚ_[p]
    PowerSeries.X * PowerSeries.derivative ((PowerSeries.logOf gNorm).subst (E - 1)) =
      PowerSeries.rescale (a : ℚ_[p]) (bernoulli'PowerSeries ℚ_[p]) -
        bernoulli'PowerSeries ℚ_[p] := by
  intro g gNorm E
  have ha0 : (a : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hg_const : g.constantCoeff = (a : ℚ_[p]) := by simp [g]
  have hgNorm1 : gNorm.constantCoeff = 1 := by
    simp [gNorm, hg_const, inv_mul_cancel₀ ha0]
  have hE_sub : (E - 1).constantCoeff = 0 := by simp [E]
  have hS_hasSubst : PowerSeries.HasSubst (E - 1) := .of_constantCoeff_zero hE_sub
  let S := (PowerSeries.logOf gNorm).subst (E - 1)
  have hderiv_E1 : PowerSeries.derivative (E - 1) = E := by
    rw [map_sub, PowerSeries.derivative_one, sub_zero, PowerSeries.derivative_exp]
  have hderiv_S : PowerSeries.derivative S * gNorm.subst (E - 1) =
      (PowerSeries.derivative gNorm).subst (E - 1) * E := by
    dsimp [S]
    rw [PowerSeries.derivative_subst hS_hasSubst, hderiv_E1, mul_right_comm,
      ← PowerSeries.subst_mul hS_hasSubst, ← PowerSeries.logDeriv_def,
      PowerSeries.logDeriv_mul gNorm hgNorm1]
  have hg_geom : PowerSeries.X * g = (1 + PowerSeries.X : PowerSeries ℚ_[p]) ^ a - 1 := by
    have hgm := geom_sum_mul (1 + PowerSeries.X : PowerSeries ℚ_[p]) a
    rw [add_sub_cancel_left] at hgm
    rw [mul_comm, hgm]
  let Ea : PowerSeries ℚ_[p] := PowerSeries.rescale (a : ℚ_[p]) E
  have hEa_eq : E ^ a = Ea := PowerSeries.exp_pow_eq_rescale_exp (A := ℚ_[p]) a
  have hg_sub_eq : (E - 1) * g.subst (E - 1) = Ea - 1 := by
    have hst := congrArg (PowerSeries.subst (E - 1)) hg_geom
    rw [PowerSeries.subst_mul hS_hasSubst, PowerSeries.subst_X hS_hasSubst,
      PowerSeries.subst_sub hS_hasSubst, PowerSeries.subst_pow hS_hasSubst,
      PowerSeries.subst_add hS_hasSubst, PowerSeries.subst_one, PowerSeries.subst_X hS_hasSubst,
      add_sub_cancel, hEa_eq] at hst
    exact hst
  have hgNorm_sub_eq : PowerSeries.C (a : ℚ_[p]) * (E - 1) * gNorm.subst (E - 1) = Ea - 1 := by
    dsimp [gNorm]
    rw [PowerSeries.subst_mul hS_hasSubst, PowerSeries.subst_C]
    change PowerSeries.C (a : ℚ_[p]) * (E - 1) *
        (PowerSeries.C ((a : ℚ_[p])⁻¹) * g.subst (E - 1)) = Ea - 1
    calc _ = (PowerSeries.C ((a : ℚ_[p]) * (a : ℚ_[p])⁻¹)) * ((E - 1) * g.subst (E - 1)) := by
          rw [map_mul]; ring
      _ = Ea - 1 := by rw [mul_inv_cancel₀ ha0, map_one, one_mul, hg_sub_eq]
  have hderiv_geom : E * g.subst (E - 1) +
      (E - 1) * (PowerSeries.derivative g).subst (E - 1) * E = PowerSeries.C (a : ℚ_[p]) * Ea := by
    have h1 := congrArg PowerSeries.derivative hg_sub_eq
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hderiv_E1,
      PowerSeries.derivative_subst hS_hasSubst, hderiv_E1, map_sub, PowerSeries.derivative_one,
      sub_zero] at h1
    have h2 : PowerSeries.derivative Ea = PowerSeries.C (a : ℚ_[p]) * Ea := by
      dsimp [Ea, E]
      rw [PowerSeries.derivative_rescale, PowerSeries.derivative_exp]
    rw [h2] at h1
    linear_combination h1
  have hderiv_S_a : PowerSeries.derivative S * (Ea - 1) =
      PowerSeries.C (a : ℚ_[p]) * Ea - E * g.subst (E - 1) := by
    have hmul_a : (PowerSeries.derivative gNorm).subst (E - 1) * PowerSeries.C (a : ℚ_[p]) =
        (PowerSeries.derivative g).subst (E - 1) := by
      dsimp [gNorm]
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_C, mul_zero,
        add_zero, PowerSeries.subst_mul hS_hasSubst, PowerSeries.subst_C]
      change PowerSeries.C ((a : ℚ_[p])⁻¹) * (PowerSeries.derivative g).subst (E - 1) *
          PowerSeries.C (a : ℚ_[p]) = _
      rw [mul_right_comm, ← map_mul, inv_mul_cancel₀ ha0, map_one, one_mul]
    calc PowerSeries.derivative S * (Ea - 1)
        = PowerSeries.derivative S *
            (PowerSeries.C (a : ℚ_[p]) * (E - 1) * gNorm.subst (E - 1)) := by rw [hgNorm_sub_eq]
      _ = (PowerSeries.derivative S * gNorm.subst (E - 1)) * PowerSeries.C (a : ℚ_[p]) *
            (E - 1) := by ring
      _ = ((PowerSeries.derivative gNorm).subst (E - 1) * PowerSeries.C (a : ℚ_[p])) *
            (E - 1) * E := by rw [hderiv_S]; ring
      _ = (E - 1) * (PowerSeries.derivative g).subst (E - 1) * E := by rw [hmul_a]; ring
      _ = PowerSeries.C (a : ℚ_[p]) * Ea - E * g.subst (E - 1) := by
          linear_combination hderiv_geom
  have hbern : bernoulli'PowerSeries ℚ_[p] * (E - 1) = PowerSeries.X * E :=
    bernoulli'PowerSeries_mul_exp_sub_one ℚ_[p]
  have hbern_a : PowerSeries.rescale (a : ℚ_[p]) (bernoulli'PowerSeries ℚ_[p]) * (Ea - 1) =
      PowerSeries.X * (PowerSeries.C (a : ℚ_[p]) * Ea) := by
    have hr := congrArg (PowerSeries.rescale (a : ℚ_[p])) hbern
    rw [map_mul, map_sub, map_one, map_mul, PowerSeries.rescale_X] at hr
    dsimp [Ea]; rw [hr]; ring
  have hprod_eq : (PowerSeries.X * PowerSeries.derivative S) * (Ea - 1) =
      (PowerSeries.rescale (a : ℚ_[p]) (bernoulli'PowerSeries ℚ_[p]) -
        bernoulli'PowerSeries ℚ_[p]) * (Ea - 1) := by
    calc (PowerSeries.X * PowerSeries.derivative S) * (Ea - 1)
        = PowerSeries.X * (PowerSeries.derivative S * (Ea - 1)) := by ring
      _ = PowerSeries.X * (PowerSeries.C (a : ℚ_[p]) * Ea - E * g.subst (E - 1)) := by
          rw [hderiv_S_a]
      _ = PowerSeries.X * (PowerSeries.C (a : ℚ_[p]) * Ea) -
          (PowerSeries.X * E) * g.subst (E - 1) := by ring
      _ = PowerSeries.rescale (a : ℚ_[p]) (bernoulli'PowerSeries ℚ_[p]) * (Ea - 1) -
          (bernoulli'PowerSeries ℚ_[p] * (E - 1)) * g.subst (E - 1) := by rw [hbern_a, hbern]
      _ = PowerSeries.rescale (a : ℚ_[p]) (bernoulli'PowerSeries ℚ_[p]) * (Ea - 1) -
          bernoulli'PowerSeries ℚ_[p] * ((E - 1) * g.subst (E - 1)) := by ring
      _ = (PowerSeries.rescale (a : ℚ_[p]) (bernoulli'PowerSeries ℚ_[p]) -
          bernoulli'PowerSeries ℚ_[p]) * (Ea - 1) := by rw [hg_sub_eq]; ring
  have hEa_ne : Ea - 1 ≠ 0 := by
    intro h0
    have hc1 := congrArg (PowerSeries.coeff 1) h0
    rw [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_one, ite_eq_right one_ne_zero,
      sub_zero, PowerSeries.coeff_exp] at hc1
    simp [ha0] at hc1
  exact mul_right_cancel₀ hEa_ne hprod_eq

attribute [-instance] TauCeti.FinitePadicExtension.toAlgebra
  TauCeti.FinitePadicExtension.ofInstances in
private lemma coatesWilesHom_cyclotomicUnitTower_bernoulli' {p : ℕ} [Fact p.Prime]
    (a : ℕ) (ha : 1 ≤ a) (hpa : ¬ p ∣ a) {Ω : Type*} [Field Ω] [ValuativeRel Ω]
    [TopologicalSpace Ω] [Algebra ℚ_[p] Ω] [ValuativeExtension ℚ_[p] Ω]
    [IsValuativeTopology Ω] [T2Space Ω] [Algebra.IsAlgebraic ℚ_[p] Ω]
    (T : LubinTateTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) Ω)
    {k : ℕ} (hk : 1 ≤ k) :
    have _ : TauCeti.IsUnramified ℚ_[p] ℚ_[p] := padic_isUnramified_self p
    ((coatesWilesHom (TauCeti.Padic.irreducible_natCast_self p) (TauCeti.charP_residueField ℚ_[p] p)
      (padic_natCard_residueField_pow_one p) (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p] T k
      (cyclotomicUnitTower a ha hpa T)).toAdd : ℚ_[p]) =
      algebraMap ℚ ℚ_[p] (((a : ℚ) ^ k - 1) * bernoulli' k / k) := by
  intro _
  have _ : IsLubinTateUniformizer p 1 (p : 𝒪[ℚ_[p]]) := padic_isLubinTateUniformizer p
  have hπ := TauCeti.Padic.irreducible_natCast_self p
  have hchar := TauCeti.charP_residueField ℚ_[p] p
  have hcard := padic_natCard_residueField_pow_one p
  let f := FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p
  let gU := colemanSeries hπ hchar hcard f ℚ_[p] T (cyclotomicUnitTower a ha hpa T)
  have hgU : (gU : PowerSeries 𝒪[ℚ_[p]]) = ∑ j ∈ Finset.range a, (1 + PowerSeries.X) ^ j :=
    colemanSeries_cyclotomicUnitTower a ha hpa T
  have hg_map : (gU : PowerSeries 𝒪[ℚ_[p]]).map (algebraMap 𝒪[ℚ_[p]] ℚ_[p]) =
      ∑ j ∈ Finset.range a, (1 + PowerSeries.X : PowerSeries ℚ_[p]) ^ j := by
    rw [hgU, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_pow, map_add, map_one, PowerSeries.map_X]
  have hconst_g : algebraMap 𝒪[ℚ_[p]] ℚ_[p] (gU : PowerSeries 𝒪[ℚ_[p]]).constantCoeff =
      (a : ℚ_[p]) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_map, hg_map,
      PowerSeries.coeff_zero_eq_constantCoeff]
    simp
  have hexp_eq : (f.formalGroup.map (algebraMap 𝒪[ℚ_[p]] ℚ_[p])).exp =
      PowerSeries.exp ℚ_[p] - 1 := by
    rw [FrobeniusSeries.formalGroup_cyclotomic, FormalGroup.map_𝔾ₘ, FormalGroup.exp_𝔾ₘ]
  rw [coatesWilesHom_eq_factorial_mul_coeff_subst_exp, hg_map, hconst_g, hexp_eq]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm 1 m]
  have hid := congrArg (PowerSeries.coeff (m + 1))
    (X_mul_derivative_logOf_cyclotomicUnit (p := p) a ha)
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, map_sub,
    PowerSeries.coeff_rescale, TauCeti.coeff_bernoulli'PowerSeries] at hid
  have hm1_fact : ((m + 1).factorial : ℚ_[p]) = (m.factorial : ℚ_[p]) * (m + 1 : ℚ_[p]) := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]; push_cast; rfl
  have hm1_ne : (m + 1 : ℚ) ≠ 0 := Nat.cast_add_one_ne_zero m
  have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  rw [hm1_fact, mul_assoc, mul_comm (m + 1 : ℚ_[p]), hid]
  simp only [← map_natCast (algebraMap ℚ ℚ_[p]), ← map_pow, ← map_sub, ← map_mul]
  congr 1
  field_simp [hm1_ne, hm_ne]
  rw [Nat.factorial_succ, Nat.cast_mul]
  ring

attribute [-instance] TauCeti.FinitePadicExtension.toAlgebra
  TauCeti.FinitePadicExtension.ofInstances in
/-- Evaluates the first Coates--Wiles homomorphism `δ₁` on `cyclotomicUnitTower a ha hpa T` as
`(a - 1) / 2` inside `ℚ_[p]`. -/
theorem coatesWilesHom_cyclotomicUnitTower_one {p : ℕ} [Fact p.Prime] (a : ℕ) (ha : 1 ≤ a)
    (hpa : ¬ p ∣ a) {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra ℚ_[p] Ω]
    [ValuativeExtension ℚ_[p] Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic ℚ_[p] Ω]
    (T : LubinTateTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) Ω) :
    have _ : TauCeti.IsUnramified ℚ_[p] ℚ_[p] := padic_isUnramified_self p
    ((coatesWilesHom (TauCeti.Padic.irreducible_natCast_self p) (TauCeti.charP_residueField ℚ_[p] p)
      (padic_natCard_residueField_pow_one p) (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p] T 1
      (cyclotomicUnitTower a ha hpa T)).toAdd : ℚ_[p]) =
      algebraMap ℚ ℚ_[p] (((a : ℚ) - 1) / 2) := by
  intro _
  rw [coatesWilesHom_cyclotomicUnitTower_bernoulli' a ha hpa T le_rfl, pow_one, bernoulli'_one]
  congr 1
  ring

attribute [-instance] TauCeti.FinitePadicExtension.toAlgebra
  TauCeti.FinitePadicExtension.ofInstances in
/-- Evaluates the `k`-th Coates--Wiles homomorphism `δ_k` (`2 ≤ k`) on
`cyclotomicUnitTower a ha hpa T` as `((a : ℚ)^k - 1) * bernoulli k / k` inside `ℚ_[p]`. -/
theorem coatesWilesHom_cyclotomicUnitTower_ge_two {p : ℕ} [Fact p.Prime] (a : ℕ) (ha : 1 ≤ a)
    (hpa : ¬ p ∣ a) {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [Algebra ℚ_[p] Ω]
    [ValuativeExtension ℚ_[p] Ω] [IsValuativeTopology Ω] [T2Space Ω]
    [Algebra.IsAlgebraic ℚ_[p] Ω]
    (T : LubinTateTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) Ω) {k : ℕ} (hk : 2 ≤ k) :
    have _ : TauCeti.IsUnramified ℚ_[p] ℚ_[p] := padic_isUnramified_self p
    ((coatesWilesHom (TauCeti.Padic.irreducible_natCast_self p) (TauCeti.charP_residueField ℚ_[p] p)
      (padic_natCard_residueField_pow_one p) (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p] T k
      (cyclotomicUnitTower a ha hpa T)).toAdd : ℚ_[p]) =
      algebraMap ℚ ℚ_[p] (((a : ℚ) ^ k - 1) * bernoulli k / k) := by
  intro _
  rw [coatesWilesHom_cyclotomicUnitTower_bernoulli' a ha hpa T (by omega),
    bernoulli_eq_bernoulli'_of_ne_one (by omega)]

attribute [-instance] TauCeti.FinitePadicExtension.toAlgebra
  TauCeti.FinitePadicExtension.ofInstances in
/-- Unconditional instantiated non-vacuity witness over `ℚ_[p]` (`p` odd, `1 ≤ a`, `¬ p ∣ a`)
constructing an explicit cyclotomic Lubin--Tate division tower in `AlgebraicClosure ℚ_[p]` and
simultaneously verifying:
1. `FormalGroupLubinTate.cyclotomic 𝒪[ℚ_[p]] p` has group law `X + Y + X * Y` and Frobenius
   series `(1 + T)^p - 1`, with `N_f(T) = T`;
2. the integral norm-compatible tower `(1 - ζ_{p^{n+1}})_{n ≥ 0}` has Coleman series `-T`;
3. the constant root-of-unity tower `(-1)_{n ≥ 0}` has constant Coleman series `-1` and vanishing
   Coates--Wiles homomorphisms `δ_k = 0` for all `k ≥ 1`;
4. the cyclotomic unit tower `u^{(a)}` evaluates to `(a - 1) / 2` at `k = 1` and
   `(a^k - 1) * bernoulli k / k` at every `k ≥ 2`. -/
private theorem cyclotomic_coatesWiles_nonvacuity_witness (p : ℕ) [Fact p.Prime] (hp : Odd p)
    (a : ℕ) (ha : 1 ≤ a) (hpa : ¬ p ∣ a) :
    let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] (AlgebraicClosure ℚ_[p])
    let _ := TauCeti.algebraicExtensionValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p])
    let _ := TauCeti.algebraicExtension_valuativeExtension ℚ_[p] (AlgebraicClosure ℚ_[p])
    let _ := TauCeti.algebraicExtension_isValuativeTopology ℚ_[p] (AlgebraicClosure ℚ_[p])
    let _ : TauCeti.IsUnramified ℚ_[p] ℚ_[p] := padic_isUnramified_self p
    let _ : IsLubinTateUniformizer p 1 (p : 𝒪[ℚ_[p]]) := padic_isLubinTateUniformizer p
    (FormalGroupLubinTate.cyclotomic 𝒪[ℚ_[p]] p).toFormalGroup.toPowerSeries =
        MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1 ∧
      (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p).toPowerSeries = (1 + PowerSeries.X) ^ p - 1 ∧
      colemanNorm (TauCeti.Padic.irreducible_natCast_self p) (TauCeti.charP_residueField ℚ_[p] p)
        (padic_natCard_residueField_pow_one p) (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p]
        PowerSeries.X = PowerSeries.X ∧
      ∃ T : LubinTateTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) (AlgebraicClosure ℚ_[p]),
        colemanSeriesInt (TauCeti.Padic.irreducible_natCast_self p)
          (TauCeti.charP_residueField ℚ_[p] p)
          (padic_natCard_residueField_pow_one p) (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p] T
          (cyclotomicNegGenIntTower T) = -PowerSeries.X ∧
        (colemanSeries (TauCeti.Padic.irreducible_natCast_self p)
          (TauCeti.charP_residueField ℚ_[p] p)
          (padic_natCard_residueField_pow_one p) (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p] T
          (cyclotomicNegOneTower hp T) : PowerSeries 𝒪[ℚ_[p]]) = PowerSeries.C (-1) ∧
        (∀ k : ℕ, 1 ≤ k →
          (coatesWilesHom (TauCeti.Padic.irreducible_natCast_self p)
            (TauCeti.charP_residueField ℚ_[p] p)
            (padic_natCard_residueField_pow_one p) (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p]
            T k (cyclotomicNegOneTower hp T)).toAdd = 0) ∧
        ((coatesWilesHom (TauCeti.Padic.irreducible_natCast_self p)
          (TauCeti.charP_residueField ℚ_[p] p)
          (padic_natCard_residueField_pow_one p) (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p] T 1
          (cyclotomicUnitTower a ha hpa T)).toAdd : ℚ_[p]) =
          algebraMap ℚ ℚ_[p] (((a : ℚ) - 1) / 2) ∧
        ∀ k : ℕ, 2 ≤ k →
          ((coatesWilesHom (TauCeti.Padic.irreducible_natCast_self p)
            (TauCeti.charP_residueField ℚ_[p] p)
            (padic_natCard_residueField_pow_one p) (FrobeniusSeries.cyclotomic 𝒪[ℚ_[p]] p) ℚ_[p]
            T k (cyclotomicUnitTower a ha hpa T)).toAdd : ℚ_[p]) =
            algebraMap ℚ ℚ_[p] (((a : ℚ) ^ k - 1) * bernoulli k / k) := by
  intro _ _ _ _ _ _
  obtain ⟨T, _⟩ := exists_cyclotomic_lubinTateTower p
  exact
    ⟨formalGroupLubinTate_cyclotomic_toPowerSeries 𝒪[ℚ_[p]] p,
     FrobeniusSeries.cyclotomic_toPowerSeries 𝒪[ℚ_[p]] p,
     colemanNorm_cyclotomic_X_of_odd (TauCeti.Padic.irreducible_natCast_self p)
       (TauCeti.charP_residueField ℚ_[p] p) (padic_natCard_residueField_pow_one p) ℚ_[p] hp,
     T,
     colemanSeriesInt_cyclotomicNegGenIntTower T,
     colemanSeries_cyclotomicNegOneTower hp T,
     fun k _ ↦ coatesWilesHom_cyclotomicNegOneTower hp T k,
     coatesWilesHom_cyclotomicUnitTower_one a ha hpa T,
     fun k hk ↦ coatesWilesHom_cyclotomicUnitTower_ge_two a ha hpa T hk⟩

attribute [-instance] TauCeti.FinitePadicExtension.toAlgebra
  TauCeti.FinitePadicExtension.ofInstances in
/-- Concrete parameter-free instantiated non-vacuity witness at `p = 3` and `a = 2`, giving
`δ₁(u^{(2)}) = 1 / 2` and `δ₂(u^{(2)}) = 1 / 4`. -/
private theorem cyclotomic_coatesWiles_three_two_witness :
    let _ := TauCeti.algebraicExtensionNormedField ℚ_[3] (AlgebraicClosure ℚ_[3])
    let _ := TauCeti.algebraicExtensionValuativeRel ℚ_[3] (AlgebraicClosure ℚ_[3])
    let _ := TauCeti.algebraicExtension_valuativeExtension ℚ_[3] (AlgebraicClosure ℚ_[3])
    let _ := TauCeti.algebraicExtension_isValuativeTopology ℚ_[3] (AlgebraicClosure ℚ_[3])
    let _ : TauCeti.IsUnramified ℚ_[3] ℚ_[3] := padic_isUnramified_self 3
    ∃ T : LubinTateTower (FrobeniusSeries.cyclotomic 𝒪[ℚ_[3]] 3) (AlgebraicClosure ℚ_[3]),
      colemanSeriesInt (TauCeti.Padic.irreducible_natCast_self 3)
        (TauCeti.charP_residueField ℚ_[3] 3) (padic_natCard_residueField_pow_one 3)
        (FrobeniusSeries.cyclotomic 𝒪[ℚ_[3]] 3) ℚ_[3] T
        (cyclotomicNegGenIntTower T) = -PowerSeries.X ∧
      (∀ k : ℕ, 1 ≤ k →
        (coatesWilesHom (TauCeti.Padic.irreducible_natCast_self 3)
          (TauCeti.charP_residueField ℚ_[3] 3) (padic_natCard_residueField_pow_one 3)
          (FrobeniusSeries.cyclotomic 𝒪[ℚ_[3]] 3) ℚ_[3] T
          k (cyclotomicNegOneTower (by decide) T)).toAdd = 0) ∧
      ((coatesWilesHom (TauCeti.Padic.irreducible_natCast_self 3)
        (TauCeti.charP_residueField ℚ_[3] 3) (padic_natCard_residueField_pow_one 3)
        (FrobeniusSeries.cyclotomic 𝒪[ℚ_[3]] 3) ℚ_[3] T 1
        (cyclotomicUnitTower 2 (by omega) (by decide) T)).toAdd : ℚ_[3]) =
        algebraMap ℚ ℚ_[3] (1 / 2) ∧
      ((coatesWilesHom (TauCeti.Padic.irreducible_natCast_self 3)
        (TauCeti.charP_residueField ℚ_[3] 3) (padic_natCard_residueField_pow_one 3)
        (FrobeniusSeries.cyclotomic 𝒪[ℚ_[3]] 3) ℚ_[3] T 2
        (cyclotomicUnitTower 2 (by omega) (by decide) T)).toAdd : ℚ_[3]) =
        algebraMap ℚ ℚ_[3] (1 / 4) := by
  intro _ _ _ _ _
  have h := cyclotomic_coatesWiles_nonvacuity_witness 3 (by decide) 2 (by omega) (by decide)
  obtain ⟨_, _, _, T, hNeg, _, hVan, h1, h2⟩ := h
  refine ⟨T, hNeg, hVan, ?_, ?_⟩
  · simpa [show ((2 : ℚ) - 1) / 2 = 1 / 2 by norm_num] using h1
  · have h2' := h2 2 le_rfl
    simp only [Nat.cast_ofNat] at h2'
    rwa [show (((2 : ℚ) ^ 2 - 1) * bernoulli 2 / 2 : ℚ) = 1 / 4 by
      rw [bernoulli_two]; norm_num] at h2'

end CyclotomicWitnesses

end PaperLib.LubinTate
