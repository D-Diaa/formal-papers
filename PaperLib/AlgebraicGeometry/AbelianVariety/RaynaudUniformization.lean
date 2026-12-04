/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVariety.NeronModelComponent
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raynaud Semi-Abelian Uniformization and Period Pairings

This module formalizes Raynaud's rigid/formal uniformization of semi-abelian degenerations of
abelian varieties over a discrete valuation field `K`, proving exact compatibility between the
valuation of the Raynaud–Mukai period pairing `v ∘ b : Y × X → ℤ` and Grothendieck's
monodromy pairing `u : X × Y → ℤ` from `NeronModelComponent`, and recovering both the Néron
model component group `Φ_v` and the multiplicative Tate curve (`g = 1`) as exact special cases.

## Main Definitions and Results

1. **Split Torus Valuation** (`SplitTorusPoints`, `integralTorusSubgroup`, `torusValuationMap`,
   `torusValuationEquiv`): for `T(K) = Hom(X, Kˣ)` and a normalized discrete valuation
   `v : Additive Kˣ →+ ℤ`, `torusValuationMap` induces an exact isomorphism
   `T(K) / T(R) ≃+ X∨`. Also provides the `p`-adic valuation `padicUnitsVal` on `ℚˣ`.
2. **Raynaud Semi-Abelian Extension** (`RaynaudExtension`, `IsRaynaudExtension`,
   `raynaudValuationMap`, `raynaudValuationEquiv`, `splitRaynaudExtension`): for an exact
   sequence `0 → T(K) → G̃(K) → B(K) → 0` with integral model `G̃(R) ≤ G̃(K)`, good reduction
   `G̃(R) ↠ B(K)`, and `G̃(R) ∩ T(K) = T(R)`, there is a unique valuation homomorphism
   `v_G : G̃(K) →+ X∨` extending `torusValuationMap` with kernel `G̃(R)`, yielding
   `G̃(K) / G̃(R) ≃+ X∨`.
3. **Raynaud Uniformization, Period Pairing & Monodromy Compatibility**
   (`RaynaudUniformization`, `valPeriodPairing`, `HasIntegralPeriodLift`,
   `raynaudValuationMap_periodEmbed`, `IsPolarizedPeriodPairing`, `periodEmbed_injective`,
   `disjoint_periodEmbed_integralGtilde`, `monodromyPairing_eq_valPeriodPairing`,
   `integralGtildeEquivIdentitySubgroup`, `raynaudComponentGroupEquiv`,
   `natCard_raynaudComponentGroup_eq_det_natAbs`, `valPeriodPairing_baseChangeVal`): from the
   geometric integral-lift condition `ι(y) - i(b(y)) ∈ G̃(R)`, proves exact compatibility
   `v_G(ι(y))(x) = v(b(y, x))` with Grothendieck's monodromy pairing `u`, discreteness and
   injectivity of `ι : Y ↪ G̃(K)`, an exact sequence `0 → G̃(R) → G̃(K)/ι(Y) → Φ_v → 0`, an
   isomorphism `Φ_v ≃+ coker(v ∘ b : Y → X∨)`, finiteness, exact order `|Φ_v| = |det(v ∘ b)|`,
   invariance under the abelian part `B`, and exact ramified base-change scaling.
4. **Exact Recovery of the Tate Curve (`g = 1`)** (`tateCurveUniformization`,
   `tateCurveUniformization_isPolarized_iff`, `tateCurve_valPeriodPairing_eq`,
   `tateCurveRigidQuotientEquiv`, `tateCurveComponentGroupEquivZMod`,
   `tateCurve_componentGroup_card`): proves polarization holds iff `v(q) > 0`, recovers
   `E_q(K) ≃+ Kˣ / q^ℤ`, `valPeriodPairing = tateCurvePairing (v q).toNat`, and
   `Φ_v(E_q) ≃+ ℤ / v(q)ℤ`.
5. **Ground Realizations & Sharpness** (`tateCurveFiveCubed_raynaud_invariants`,
   `abelianSurfaceSeven_raynaud_invariants`, `tateCurveUnitPeriod_sharpness`,
   `nonsymmetricPeriodMatrix_sharpness`): closed `0`-binder realizations for a `5`-adic Tate
   curve (`q = 125`, `Φ₅ ≃+ ℤ/3ℤ`) and a `7`-adic rank-2 semi-abelian surface degeneration
   with nontrivial abelian part `B = ℤ/3ℤ` (`|Φ₇| = 12`), plus unit-period and non-symmetric
   sharpness counterexamples.

## References

* S. Bosch, W. Lütkebohmert & M. Raynaud, *Néron Models*, Springer (1990), Ch. 7–9.
* G. Faltings & C.-L. Chai, *Degeneration of Abelian Varieties*, Springer (1990), Ch. II.
* M. Raynaud, *Géométrie analytique rigide d'après Tate, Kiehl*, Mém. SMF 39–40 (1974).
* A. Grothendieck, *SGA 7 I*, Exposé IX, Springer LNM 288 (1972).
-/

public noncomputable section

namespace PaperLib.AlgebraicGeometry.AbelianVariety

/-! ### 1. Concrete `p`-adic Valuation on `ℚˣ` and Split Torus Valuation `T(K)/T(R) ≃+ X∨` -/

section PadicAndTorusValuation

/-- The normalized `p`-adic valuation `v_p : Additive ℚˣ →+ ℤ` on rational units. -/
@[expose] def padicUnitsVal (p : ℕ) (hp : p.Prime) : Additive ℚˣ →+ ℤ where
  toFun x := padicValRat p (Additive.toMul x : ℚˣ).val
  map_zero' := by simp
  map_add' x y := @padicValRat.mul p ⟨hp⟩ _ _
    (Additive.toMul x : ℚˣ).ne_zero (Additive.toMul y : ℚˣ).ne_zero

@[simp] theorem padicUnitsVal_apply (p : ℕ) (hp : p.Prime) (x : Additive ℚˣ) :
    padicUnitsVal p hp x = padicValRat p (Additive.toMul x : ℚˣ).val := rfl

theorem padicUnitsVal_prime (p : ℕ) (hp : p.Prime) :
    padicUnitsVal p hp (Additive.ofMul (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero))) =
      1 := by
  simpa [padicUnitsVal] using padicValRat.self hp.one_lt

theorem padicUnitsVal_prime_pow (p : ℕ) (hp : p.Prime) (k : ℕ) :
    padicUnitsVal p hp
      (Additive.ofMul
        (Units.mk0 ((p : ℚ) ^ k) (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)))) =
      (k : ℤ) := by
  change padicValRat p ((p : ℚ) ^ k) = (k : ℤ)
  rw [@padicValRat.pow p ⟨hp⟩ (p : ℚ) k, padicValRat.self hp.one_lt, mul_one]

/-- `padicUnitsVal p hp` is a normalized discrete valuation (surjective and ultrametric). -/
theorem isNormalizedDiscreteVal_padicUnitsVal (p : ℕ) (hp : p.Prime) :
    IsNormalizedDiscreteVal (padicUnitsVal p hp) := by
  refine ⟨fun n ↦ ?_, fun a b h ↦ @padicValRat.min_le_padicValRat_add p ⟨hp⟩ (a : ℚ) (b : ℚ) h⟩
  refine ⟨n • Additive.ofMul (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero)), ?_⟩
  rw [map_zsmul, padicUnitsVal_prime p hp, smul_eq_mul, mul_one]

/-- Rational points `T(K) = Hom(X, Kˣ)` of the split algebraic torus with character lattice `X`,
written additively via `Additive Kˣ`. -/
abbrev SplitTorusPoints (X K : Type*) [AddCommGroup X] [Field K] : Type _ :=
  X →+ Additive Kˣ

variable {X K : Type*} [AddCommGroup X] [Field K]

/-- Integral points `T(R) = Hom(X, Rˣ) ≤ T(K)` cut out by `v(t(x)) = 0` for all `x ∈ X`. -/
@[expose] def integralTorusSubgroup (v : Additive Kˣ →+ ℤ) :
    AddSubgroup (SplitTorusPoints X K) where
  carrier := {t | ∀ x : X, v (t x) = 0}
  zero_mem' x := by simp
  add_mem' ha hb x := by simp [ha x, hb x]
  neg_mem' ha x := by simp [ha x]

@[simp] theorem mem_integralTorusSubgroup (v : Additive Kˣ →+ ℤ) (t : SplitTorusPoints X K) :
    t ∈ integralTorusSubgroup v ↔ ∀ x : X, v (t x) = 0 := Iff.rfl

/-- Canonical valuation homomorphism `v_T : T(K) →+ X∨` sending `t ↦ (x ↦ v (t x))`. -/
@[expose] def torusValuationMap (v : Additive Kˣ →+ ℤ) :
    SplitTorusPoints X K →+ Module.Dual ℤ X where
  toFun t := (v.comp t).toIntLinearMap
  map_zero' := by ext x; simp
  map_add' t₁ t₂ := by ext x; simp

@[simp] theorem torusValuationMap_apply (v : Additive Kˣ →+ ℤ) (t : SplitTorusPoints X K)
    (x : X) : torusValuationMap v t x = v (t x) := rfl

/-- The kernel of `v_T : T(K) →+ X∨` is exactly the integral torus `T(R)`. -/
theorem torusValuationMap_ker (v : Additive Kˣ →+ ℤ) :
    (torusValuationMap (X := X) v).ker = integralTorusSubgroup v := by
  ext t
  simp [AddMonoidHom.mem_ker, LinearMap.ext_iff]

/-- For a normalized discrete valuation `v` and free character lattice `X`,
`v_T : T(K) →+ X∨` is surjective. -/
theorem torusValuationMap_surjective {v : Additive Kˣ →+ ℤ} (hv : IsNormalizedDiscreteVal v)
    [Module.Free ℤ X] :
    Function.Surjective (torusValuationMap (X := X) v) := by
  obtain ⟨ϖ, hϖ⟩ := hv.1 1
  let bX := Module.Free.chooseBasis ℤ X
  intro φ
  let tLin : X →ₗ[ℤ] Additive Kˣ := bX.constr ℤ (fun i ↦ φ (bX i) • ϖ)
  refine ⟨tLin.toAddMonoidHom, bX.ext fun i ↦ ?_⟩
  change v (tLin (bX i)) = φ (bX i)
  rw [Module.Basis.constr_basis, map_zsmul, hϖ, smul_eq_mul, mul_one]

/-- Exact isomorphism `T(K) / T(R) ≃+ X∨` induced by the torus valuation map `v_T`. -/
@[expose] def torusValuationEquiv {v : Additive Kˣ →+ ℤ} (hv : IsNormalizedDiscreteVal v)
    [Module.Free ℤ X] :
    (SplitTorusPoints X K ⧸ integralTorusSubgroup v) ≃+ Module.Dual ℤ X := by
  let f : (SplitTorusPoints X K ⧸ integralTorusSubgroup v) →+ Module.Dual ℤ X :=
    QuotientAddGroup.lift (integralTorusSubgroup v) (torusValuationMap v) (fun t ht ↦ by
      rw [← torusValuationMap_ker (X := X) v] at ht; exact ht)
  refine AddEquiv.ofBijective f ⟨?_, fun φ ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]; intro q hq
    refine QuotientAddGroup.induction_on q (fun t ht ↦ ?_) hq
    change torusValuationMap v t = 0 at ht
    rw [QuotientAddGroup.eq_zero_iff, ← torusValuationMap_ker (X := X) v]
    exact ht
  · obtain ⟨t, rfl⟩ := torusValuationMap_surjective (X := X) hv φ
    exact ⟨QuotientAddGroup.mk t, rfl⟩

@[simp] theorem torusValuationEquiv_mk {v : Additive Kˣ →+ ℤ} (hv : IsNormalizedDiscreteVal v)
    [Module.Free ℤ X] (t : SplitTorusPoints X K) :
    torusValuationEquiv hv (QuotientAddGroup.mk t) = torusValuationMap v t := rfl

end PadicAndTorusValuation

/-! ### 2. Raynaud Semi-Abelian Extension `0 → T → G̃ → B → 0` and Canonical Valuation -/

section RaynaudSemiAbelianExtension

/-- Algebraic data of a Raynaud semi-abelian extension `0 → T(K) → G̃(K) → B(K) → 0` and its
integral subgroup `G̃(R) ≤ G̃(K)` (BLR §7.4; Faltings–Chai Ch. II, §1). -/
structure RaynaudExtension (X : Type*) [AddCommGroup X] (K : Type*) [Field K]
    (Gtilde B : Type*) [AddCommGroup Gtilde] [AddCommGroup B] where
  /-- Inclusion `T(K) ↪ G̃(K)` of the toric part. -/
  torusIncl : SplitTorusPoints X K →+ Gtilde
  /-- Projection `G̃(K) ↠ B(K)` onto the abelian part. -/
  abelianProj : Gtilde →+ B
  /-- Integral model points `G̃(R) ≤ G̃(K)`. -/
  integralGtilde : AddSubgroup Gtilde

section ExtensionTheorems

variable {X K Gtilde B : Type*} [AddCommGroup X] [Field K]
  [AddCommGroup Gtilde] [AddCommGroup B]

/-- Validity predicate for a Raynaud semi-abelian extension with good-reduction abelian part `B`:
1. `0 → T(K) → G̃(K) → B(K) → 0` is short exact;
2. `G̃(R) ↠ B(K)` is surjective (good reduction of `B`, `B(R) = B(K)`);
3. `G̃(R) ∩ T(K) = T(R)`. -/
@[expose] def IsRaynaudExtension (v : Additive Kˣ →+ ℤ)
    (E : RaynaudExtension X K Gtilde B) : Prop :=
  Function.Injective E.torusIncl ∧
    Function.Surjective E.abelianProj ∧
    E.abelianProj.ker = E.torusIncl.range ∧
    (∀ b : B, ∃ g ∈ E.integralGtilde, E.abelianProj g = b) ∧
    (∀ t : SplitTorusPoints X K,
      E.torusIncl t ∈ E.integralGtilde ↔ t ∈ integralTorusSubgroup v)

/-- Every point of `G̃(K)` decomposes as `torusIncl t + g₀` with `g₀ ∈ G̃(R)`. -/
theorem IsRaynaudExtension.exists_torus_decomp {v : Additive Kˣ →+ ℤ}
    {E : RaynaudExtension X K Gtilde B} (hE : IsRaynaudExtension v E) (g : Gtilde) :
    ∃ t : SplitTorusPoints X K, g - E.torusIncl t ∈ E.integralGtilde := by
  obtain ⟨g₀, hg₀, hbg₀⟩ := hE.2.2.2.1 (E.abelianProj g)
  have hker : g - g₀ ∈ E.abelianProj.ker := by
    rw [AddMonoidHom.mem_ker, map_sub, hbg₀, sub_self]
  rw [hE.2.2.1] at hker
  obtain ⟨t, ht⟩ := hker
  refine ⟨t, ?_⟩
  have hsub : g - E.torusIncl t = g₀ := by rw [ht]; abel
  rwa [hsub]

/-- Lattice decomposition `T(K) + G̃(R) = G̃(K)` for a Raynaud semi-abelian extension. -/
theorem IsRaynaudExtension.sup_torusRange_integralGtilde {v : Additive Kˣ →+ ℤ}
    {E : RaynaudExtension X K Gtilde B} (hE : IsRaynaudExtension v E) :
    E.torusIncl.range ⊔ E.integralGtilde = ⊤ := by
  rw [eq_top_iff]; intro g _
  obtain ⟨t, ht⟩ := hE.exists_torus_decomp g
  have hmem : E.torusIncl t + (g - E.torusIncl t) ∈ E.torusIncl.range ⊔ E.integralGtilde :=
    AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left ⟨t, rfl⟩) (AddSubgroup.mem_sup_right ht)
  simpa [add_sub_cancel] using hmem

/-- Exactness of the integral sequence `0 → T(R) → G̃(R) → B(K) → 0`. -/
theorem IsRaynaudExtension.integralShortExact {v : Additive Kˣ →+ ℤ}
    {E : RaynaudExtension X K Gtilde B} (hE : IsRaynaudExtension v E) :
    (∀ t ∈ integralTorusSubgroup v, E.torusIncl t ∈ E.integralGtilde) ∧
      (∀ b : B, ∃ g ∈ E.integralGtilde, E.abelianProj g = b) ∧
      (∀ g ∈ E.integralGtilde, E.abelianProj g = 0 ↔
        ∃ t ∈ integralTorusSubgroup v, E.torusIncl t = g) := by
  refine ⟨fun t ht ↦ (hE.2.2.2.2 t).mpr ht, hE.2.2.2.1, fun g hg ↦ ⟨fun h0 ↦ ?_, ?_⟩⟩
  · have hmem : g ∈ E.torusIncl.range := by rw [← hE.2.2.1]; exact h0
    obtain ⟨t, rfl⟩ := hmem
    exact ⟨t, (hE.2.2.2.2 t).mp hg, rfl⟩
  · rintro ⟨t, _, rfl⟩
    have : E.torusIncl t ∈ E.abelianProj.ker := by rw [hE.2.2.1]; exact ⟨t, rfl⟩
    exact this

/-- Two torus decompositions of the same point `g ∈ G̃(K)` have identical torus valuations. -/
theorem IsRaynaudExtension.torusValuation_eq_of_sub_mem {v : Additive Kˣ →+ ℤ}
    {E : RaynaudExtension X K Gtilde B} (hE : IsRaynaudExtension v E)
    {g : Gtilde} {t₁ t₂ : SplitTorusPoints X K}
    (h₁ : g - E.torusIncl t₁ ∈ E.integralGtilde)
    (h₂ : g - E.torusIncl t₂ ∈ E.integralGtilde) :
    torusValuationMap v t₁ = torusValuationMap v t₂ := by
  have hdiff : E.torusIncl (t₁ - t₂) ∈ E.integralGtilde := by
    have heq : E.torusIncl (t₁ - t₂) = (g - E.torusIncl t₂) - (g - E.torusIncl t₁) := by
      rw [map_sub]; abel
    rw [heq]; exact E.integralGtilde.sub_mem h₂ h₁
  have hker : t₁ - t₂ ∈ (torusValuationMap v).ker := by
    rw [torusValuationMap_ker]; exact (hE.2.2.2.2 _).mp hdiff
  rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at hker
  exact hker

/-- Canonical Raynaud valuation `v_G : G̃(K) →+ X∨` extending `v_T : T(K) →+ X∨` with kernel
`G̃(R)` (BLR §7.4, Prop. 3; Faltings–Chai Ch. II, §1). -/
def raynaudValuationMap (v : Additive Kˣ →+ ℤ) (E : RaynaudExtension X K Gtilde B)
    (hE : IsRaynaudExtension v E) : Gtilde →+ Module.Dual ℤ X where
  toFun g := torusValuationMap v (Classical.choose (hE.exists_torus_decomp g))
  map_zero' := by
    have h0 : (0 : Gtilde) - E.torusIncl 0 ∈ E.integralGtilde := by
      simp [E.integralGtilde.zero_mem]
    rw [hE.torusValuation_eq_of_sub_mem (Classical.choose_spec (hE.exists_torus_decomp 0)) h0,
      map_zero]
  map_add' g₁ g₂ := by
    let t₁ := Classical.choose (hE.exists_torus_decomp g₁)
    let t₂ := Classical.choose (hE.exists_torus_decomp g₂)
    have h₁ : g₁ - E.torusIncl t₁ ∈ E.integralGtilde :=
      Classical.choose_spec (hE.exists_torus_decomp g₁)
    have h₂ : g₂ - E.torusIncl t₂ ∈ E.integralGtilde :=
      Classical.choose_spec (hE.exists_torus_decomp g₂)
    have hsum : (g₁ + g₂) - E.torusIncl (t₁ + t₂) ∈ E.integralGtilde := by
      have heq : (g₁ + g₂) - E.torusIncl (t₁ + t₂) =
          (g₁ - E.torusIncl t₁) + (g₂ - E.torusIncl t₂) := by
        rw [map_add]; abel
      rw [heq]; exact E.integralGtilde.add_mem h₁ h₂
    rw [hE.torusValuation_eq_of_sub_mem
      (Classical.choose_spec (hE.exists_torus_decomp (g₁ + g₂))) hsum, map_add]

theorem raynaudValuationMap_eq_of_decomp (v : Additive Kˣ →+ ℤ)
    (E : RaynaudExtension X K Gtilde B) (hE : IsRaynaudExtension v E)
    {g : Gtilde} {t : SplitTorusPoints X K} (ht : g - E.torusIncl t ∈ E.integralGtilde) :
    raynaudValuationMap v E hE g = torusValuationMap v t :=
  hE.torusValuation_eq_of_sub_mem (Classical.choose_spec (hE.exists_torus_decomp g)) ht

@[simp] theorem raynaudValuationMap_torusIncl (v : Additive Kˣ →+ ℤ)
    (E : RaynaudExtension X K Gtilde B) (hE : IsRaynaudExtension v E) (t : SplitTorusPoints X K) :
    raynaudValuationMap v E hE (E.torusIncl t) = torusValuationMap v t :=
  raynaudValuationMap_eq_of_decomp v E hE (by rw [sub_self]; exact E.integralGtilde.zero_mem)

theorem raynaudValuationMap_of_mem_integralGtilde (v : Additive Kˣ →+ ℤ)
    (E : RaynaudExtension X K Gtilde B) (hE : IsRaynaudExtension v E)
    {g : Gtilde} (hg : g ∈ E.integralGtilde) :
    raynaudValuationMap v E hE g = 0 := by
  have h0 : g - E.torusIncl 0 ∈ E.integralGtilde := by simpa using hg
  rw [raynaudValuationMap_eq_of_decomp v E hE h0, map_zero]

/-- The kernel of the canonical Raynaud valuation `v_G : G̃(K) →+ X∨` is exactly `G̃(R)`. -/
theorem raynaudValuationMap_ker (v : Additive Kˣ →+ ℤ) (E : RaynaudExtension X K Gtilde B)
    (hE : IsRaynaudExtension v E) :
    (raynaudValuationMap v E hE).ker = E.integralGtilde := by
  ext g
  refine ⟨fun hg ↦ ?_, fun hg ↦ raynaudValuationMap_of_mem_integralGtilde v E hE hg⟩
  obtain ⟨t, ht⟩ := hE.exists_torus_decomp g
  have hvt : torusValuationMap v t = 0 := by
    rw [← raynaudValuationMap_eq_of_decomp v E hE ht]; exact hg
  have htR : t ∈ integralTorusSubgroup v := by rw [← torusValuationMap_ker]; exact hvt
  have hinc : E.torusIncl t ∈ E.integralGtilde := (hE.2.2.2.2 t).mpr htR
  have heq : g = (g - E.torusIncl t) + E.torusIncl t := by abel
  rw [heq]; exact E.integralGtilde.add_mem ht hinc

/-- Uniqueness of the Raynaud valuation homomorphism extending `v_T` and vanishing on `G̃(R)`. -/
theorem raynaudValuationMap_unique (v : Additive Kˣ →+ ℤ) (E : RaynaudExtension X K Gtilde B)
    (hE : IsRaynaudExtension v E) (val : Gtilde →+ Module.Dual ℤ X)
    (hT : ∀ t, val (E.torusIncl t) = torusValuationMap v t)
    (h0 : ∀ g ∈ E.integralGtilde, val g = 0) :
    val = raynaudValuationMap v E hE := by
  ext g x
  obtain ⟨t, ht⟩ := hE.exists_torus_decomp g
  have hsub : val (g - E.torusIncl t) = 0 := h0 _ ht
  rw [map_sub, sub_eq_zero] at hsub
  rw [raynaudValuationMap_eq_of_decomp v E hE ht, hsub, hT t]

/-- Surjectivity of `v_G : G̃(K) →+ X∨` when `v` is normalized and `X` is free. -/
theorem raynaudValuationMap_surjective {v : Additive Kˣ →+ ℤ} (hv : IsNormalizedDiscreteVal v)
    [Module.Free ℤ X] (E : RaynaudExtension X K Gtilde B)
    (hE : IsRaynaudExtension v E) :
    Function.Surjective (raynaudValuationMap v E hE) := by
  intro φ
  obtain ⟨t, rfl⟩ := torusValuationMap_surjective (X := X) hv φ
  exact ⟨E.torusIncl t, raynaudValuationMap_torusIncl v E hE t⟩

/-- Canonical isomorphism `G̃(K) / G̃(R) ≃+ X∨` for a Raynaud semi-abelian extension. -/
@[expose] def raynaudValuationEquiv {v : Additive Kˣ →+ ℤ} (hv : IsNormalizedDiscreteVal v)
    [Module.Free ℤ X] (E : RaynaudExtension X K Gtilde B)
    (hE : IsRaynaudExtension v E) :
    (Gtilde ⧸ E.integralGtilde) ≃+ Module.Dual ℤ X :=
  (QuotientAddGroup.quotientAddEquivOfEq (raynaudValuationMap_ker v E hE).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (raynaudValuationMap v E hE)
      (raynaudValuationMap_surjective hv E hE))

@[simp] theorem raynaudValuationEquiv_mk {v : Additive Kˣ →+ ℤ} (hv : IsNormalizedDiscreteVal v)
    [Module.Free ℤ X] (E : RaynaudExtension X K Gtilde B)
    (hE : IsRaynaudExtension v E) (g : Gtilde) :
    raynaudValuationEquiv hv E hE (QuotientAddGroup.mk g) =
      raynaudValuationMap v E hE g := rfl

end ExtensionTheorems

/-- Split Raynaud semi-abelian extension `0 → T(K) → T(K) × B → B → 0` with integral model
`T(R) × B`. -/
@[expose] def splitRaynaudExtension (X K B : Type*) [AddCommGroup X] [Field K] [AddCommGroup B]
    (v : Additive Kˣ →+ ℤ) : RaynaudExtension X K (SplitTorusPoints X K × B) B where
  torusIncl := AddMonoidHom.inl (SplitTorusPoints X K) B
  abelianProj := AddMonoidHom.snd (SplitTorusPoints X K) B
  integralGtilde := (integralTorusSubgroup v).prod ⊤

theorem isRaynaudExtension_splitRaynaudExtension (X K B : Type*) [AddCommGroup X] [Field K]
    [AddCommGroup B] (v : Additive Kˣ →+ ℤ) :
    IsRaynaudExtension v (splitRaynaudExtension X K B v) := by
  refine ⟨fun t₁ t₂ h ↦ congrArg Prod.fst h, fun b ↦ ⟨(0, b), rfl⟩, ?_,
    fun b ↦ ⟨(0, b), ⟨(integralTorusSubgroup v).zero_mem, trivial⟩, rfl⟩, ?_⟩
  · ext ⟨t, b⟩
    simp only [splitRaynaudExtension, AddMonoidHom.mem_ker, AddMonoidHom.coe_snd,
      AddMonoidHom.mem_range, AddMonoidHom.inl_apply]
    exact ⟨fun hb ↦ ⟨t, Prod.ext rfl hb.symm⟩,
      fun ⟨_, h⟩ ↦ (congrArg Prod.snd h).symm⟩
  · intro t
    simp [splitRaynaudExtension, AddSubgroup.mem_prod]

@[simp] theorem raynaudValuationMap_splitRaynaudExtension (X K B : Type*) [AddCommGroup X]
    [Field K] [AddCommGroup B] (v : Additive Kˣ →+ ℤ) (t : SplitTorusPoints X K) (b : B) :
    raynaudValuationMap v (splitRaynaudExtension X K B v)
      (isRaynaudExtension_splitRaynaudExtension X K B v) (t, b) = torusValuationMap v t := by
  refine raynaudValuationMap_eq_of_decomp v _ _ ?_
  change ((t, b) - (t, 0)) ∈ (integralTorusSubgroup v).prod ⊤
  rw [Prod.mk_sub_mk, sub_self, sub_zero]
  exact ⟨(integralTorusSubgroup v).zero_mem, trivial⟩

end RaynaudSemiAbelianExtension

/-! ### 3. Raynaud Uniformization, Period Pairing, Monodromy Compatibility, and `Φ_v` -/

section RaynaudUniformizationCore

/-- Algebraic data of a Raynaud uniformization of a degenerating polarized abelian variety:
a semi-abelian extension `0 → T → G̃ → B → 0`, period homomorphism `ι : Y →+ G̃(K)`,
polarization `λ : Y →ₗ[ℤ] X`, and bilinear period pairing `b : Y × X → Kˣ`
(Faltings–Chai Ch. II, §§1–6; BLR §7.4). -/
structure RaynaudUniformization (X Y : Type*) [AddCommGroup X] [AddCommGroup Y]
    (K : Type*) [Field K] (Gtilde B : Type*) [AddCommGroup Gtilde] [AddCommGroup B] where
  /-- Underlying Raynaud semi-abelian extension `0 → T → G̃ → B → 0`. -/
  ext : RaynaudExtension X K Gtilde B
  /-- Period lattice homomorphism `ι : Y →+ G̃(K)`. -/
  periodEmbed : Y →+ Gtilde
  /-- Polarization `λ : Y →ₗ[ℤ] X` between character lattices. -/
  polarization : Y →ₗ[ℤ] X
  /-- Bilinear Raynaud–Mukai period pairing `b : Y × X → Kˣ` in `Additive Kˣ`. -/
  periodPairing : Y →+ (X →+ Additive Kˣ)

variable {X Y K Gtilde B : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]
  [AddCommGroup Gtilde] [AddCommGroup B]

/-- The valuation pairing `v ∘ b : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ` mapping `(x, y) ↦ v(b(y, x))`. -/
@[expose] def valPeriodPairing (v : Additive Kˣ →+ ℤ)
    (U : RaynaudUniformization X Y K Gtilde B) : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ :=
  LinearMap.flip
    { toFun := fun y ↦ (v.comp (U.periodPairing y)).toIntLinearMap
      map_add' := fun y₁ y₂ ↦ by ext x; simp
      map_smul' := fun n y ↦ by ext x; simp }

@[simp] theorem valPeriodPairing_apply (v : Additive Kˣ →+ ℤ)
    (U : RaynaudUniformization X Y K Gtilde B) (x : X) (y : Y) :
    valPeriodPairing v U x y = v (U.periodPairing y x) := rfl

/-- Geometric integral period-lift condition for a Raynaud uniformization: each period
`ι(y) ∈ G̃(K)` differs from the toric period `i(b(y)) ∈ T(K)` by an integral point in `G̃(R)`
(Faltings–Chai Ch. II, §§1–6; BLR §7.4). -/
@[expose] def HasIntegralPeriodLift (U : RaynaudUniformization X Y K Gtilde B) : Prop :=
  ∀ y : Y, U.periodEmbed y - U.ext.torusIncl (U.periodPairing y) ∈ U.ext.integralGtilde

/-- **Period–Valuation Compatibility Theorem** (Faltings–Chai Ch. II, §6.2; BLR §7.4):
for any valid Raynaud extension with integral period lifts, the canonical Raynaud valuation on
the period lattice coincides identically with the valuation of the period pairing `v ∘ b`. -/
theorem raynaudValuationMap_periodEmbed {v : Additive Kˣ →+ ℤ}
    {U : RaynaudUniformization X Y K Gtilde B} (hExt : IsRaynaudExtension v U.ext)
    (hLift : HasIntegralPeriodLift U) (y : Y) (x : X) :
    raynaudValuationMap v U.ext hExt (U.periodEmbed y) x = v (U.periodPairing y x) := by
  rw [raynaudValuationMap_eq_of_decomp v U.ext hExt (hLift y)]; rfl

/-- Equivalence between the geometric integral-lift condition `ι(y) - i(b(y)) ∈ G̃(R)` and
valuation compatibility `v_G(ι(y))(x) = v(b(y, x))` on any valid Raynaud extension. -/
theorem hasIntegralPeriodLift_iff_raynaudValuationMap {v : Additive Kˣ →+ ℤ}
    {U : RaynaudUniformization X Y K Gtilde B} (hExt : IsRaynaudExtension v U.ext) :
    HasIntegralPeriodLift U ↔
      ∀ y x, raynaudValuationMap v U.ext hExt (U.periodEmbed y) x = v (U.periodPairing y x) := by
  refine ⟨fun hLift y x ↦ raynaudValuationMap_periodEmbed hExt hLift y x, fun hval y ↦ ?_⟩
  rw [← raynaudValuationMap_ker v U.ext hExt, AddMonoidHom.mem_ker, map_sub,
    raynaudValuationMap_torusIncl, sub_eq_zero]
  ext x
  exact hval y x

/-- Polarization condition on a Raynaud period pairing (Faltings–Chai Ch. II, §6.2):
`λ : Y → X` is injective, `b(y₁, λ y₂) = b(y₂, λ y₁)`, and `v(b(y, λ y)) > 0` for `y ≠ 0`. -/
@[expose] def IsPolarizedPeriodPairing (v : Additive Kˣ →+ ℤ)
    (U : RaynaudUniformization X Y K Gtilde B) : Prop :=
  Function.Injective U.polarization ∧
    (∀ y₁ y₂ : Y, U.periodPairing y₁ (U.polarization y₂) =
      U.periodPairing y₂ (U.polarization y₁)) ∧
    (∀ y : Y, y ≠ 0 → 0 < v (U.periodPairing y (U.polarization y)))

/-- **Polarized Monodromy Compatibility**: a polarized Raynaud period pairing induces a symmetric
positive-definite monodromy pairing `v ∘ b` with respect to `λ`. -/
theorem valPeriodPairing_isSymmetricPolarizedMonodromy {v : Additive Kˣ →+ ℤ}
    {U : RaynaudUniformization X Y K Gtilde B} (hPol : IsPolarizedPeriodPairing v U) :
    IsSymmetricPolarizedMonodromy (valPeriodPairing v U) U.polarization :=
  ⟨hPol.1, fun y₁ y₂ ↦ by simp only [valPeriodPairing_apply, hPol.2.1 y₂ y₁],
    fun y hy ↦ by simpa [valPeriodPairing_apply] using hPol.2.2 y hy⟩

/-- Nondegeneracy of `v ∘ b` when `U` is polarized on equal-rank finitely generated lattices. -/
theorem valPeriodPairing_isNondegenerate [Module.Finite ℤ X] [Module.Finite ℤ Y]
    {v : Additive Kˣ →+ ℤ} {U : RaynaudUniformization X Y K Gtilde B}
    (hPol : IsPolarizedPeriodPairing v U) (hrank : Module.finrank ℤ Y = Module.finrank ℤ X) :
    IsNondegenerateMonodromy (valPeriodPairing v U) :=
  (valPeriodPairing_isSymmetricPolarizedMonodromy hPol).isNondegenerateMonodromy hrank

/-- **Period Lattice Injectivity**: positivity of the polarized period pairing forces the period
homomorphism `ι : Y →+ G̃(K)` to be injective (`Y ↪ G̃(K)`). -/
theorem periodEmbed_injective {v : Additive Kˣ →+ ℤ} {U : RaynaudUniformization X Y K Gtilde B}
    (hExt : IsRaynaudExtension v U.ext) (hLift : HasIntegralPeriodLift U)
    (hPol : IsPolarizedPeriodPairing v U) :
    Function.Injective U.periodEmbed := by
  rw [injective_iff_map_eq_zero]; intro y hy; by_contra hy0
  have hpos : 0 < v (U.periodPairing y (U.polarization y)) := hPol.2.2 y hy0
  have hzero : v (U.periodPairing y (U.polarization y)) = 0 := by
    rw [← raynaudValuationMap_periodEmbed hExt hLift y (U.polarization y), hy, map_zero,
      LinearMap.zero_apply]
  omega

/-- **Discreteness of the Period Lattice**: `ι(Y) ∩ G̃(R) = {0}` (periods meet the identity
component trivially). -/
theorem disjoint_periodEmbed_integralGtilde {v : Additive Kˣ →+ ℤ}
    {U : RaynaudUniformization X Y K Gtilde B} (hExt : IsRaynaudExtension v U.ext)
    (hLift : HasIntegralPeriodLift U) (hPol : IsPolarizedPeriodPairing v U) :
    Disjoint U.periodEmbed.range U.ext.integralGtilde := by
  rw [AddSubgroup.disjoint_def]
  rintro g ⟨y, rfl⟩ hgR
  by_contra hne
  have hy0 : y ≠ 0 := fun hy ↦ hne (by rw [hy, map_zero])
  have hpos : 0 < v (U.periodPairing y (U.polarization y)) := hPol.2.2 y hy0
  have hzero : v (U.periodPairing y (U.polarization y)) = 0 := by
    rw [← raynaudValuationMap_periodEmbed hExt hLift y (U.polarization y),
      raynaudValuationMap_of_mem_integralGtilde v U.ext hExt hgR, LinearMap.zero_apply]
  omega

/-- **Exact Compatibility with Grothendieck's Monodromy Pairing** (BLR §7.4; SGA 7 I, Exposé IX,
§10–11): any monodromy pairing `u : X × Y → ℤ` realizing `v_G(ι y)(x) = u(x, y)` coincides
identically with the valuation of the Raynaud period pairing `v ∘ b`. -/
theorem monodromyPairing_eq_valPeriodPairing {v : Additive Kˣ →+ ℤ}
    {U : RaynaudUniformization X Y K Gtilde B} (hExt : IsRaynaudExtension v U.ext)
    (hLift : HasIntegralPeriodLift U) (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ)
    (hu : ∀ y x, raynaudValuationMap v U.ext hExt (U.periodEmbed y) x = u x y) :
    u = valPeriodPairing v U := by
  ext x y
  rw [← hu y x, raynaudValuationMap_periodEmbed hExt hLift y x, valPeriodPairing_apply]

/-- Rigid/formal uniformization quotient `G̃(K) / ι(Y)`, modeling `A(K)` (BLR §7.4). -/
abbrev raynaudRigidQuotient (U : RaynaudUniformization X Y K Gtilde B) : Type _ :=
  Gtilde ⧸ U.periodEmbed.range

/-- Image of `G̃(R)` inside `G̃(K)/ι(Y)`, modeling the Néron identity component `𝒜⁰(R)`. -/
@[expose] def raynaudIdentitySubgroup (U : RaynaudUniformization X Y K Gtilde B) :
    AddSubgroup (raynaudRigidQuotient U) :=
  U.ext.integralGtilde.map (QuotientAddGroup.mk' U.periodEmbed.range)

/-- Component group `Φ_v(U) = (G̃(K)/ι(Y)) / (G̃(R) mod ι(Y))` of a Raynaud uniformization. -/
abbrev raynaudComponentGroup (U : RaynaudUniformization X Y K Gtilde B) : Type _ :=
  raynaudRigidQuotient U ⧸ raynaudIdentitySubgroup U

/-- **Identity Component Embedding**: because `ι(Y) ∩ G̃(R) = {0}`, the integral Raynaud
extension `G̃(R)` embeds isomorphically onto `raynaudIdentitySubgroup U ≤ G̃(K) / ι(Y)`,
yielding the exact sequence `0 → G̃(R) → G̃(K)/ι(Y) → Φ_v(U) → 0`. -/
@[expose] def integralGtildeEquivIdentitySubgroup {v : Additive Kˣ →+ ℤ}
    (U : RaynaudUniformization X Y K Gtilde B) (hExt : IsRaynaudExtension v U.ext)
    (hLift : HasIntegralPeriodLift U) (hPol : IsPolarizedPeriodPairing v U) :
    U.ext.integralGtilde ≃+ raynaudIdentitySubgroup U := by
  let f : U.ext.integralGtilde →+ raynaudIdentitySubgroup U :=
    { toFun := fun g ↦ ⟨QuotientAddGroup.mk g.1, ⟨g.1, g.2, rfl⟩⟩
      map_zero' := by ext; rfl
      map_add' := fun _ _ ↦ by ext; rfl }
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; rintro ⟨g, hg⟩ h0
    have hq : QuotientAddGroup.mk (s := U.periodEmbed.range) g = 0 := congrArg Subtype.val h0
    rw [QuotientAddGroup.eq_zero_iff] at hq
    ext
    exact AddSubgroup.disjoint_def.mp
      (disjoint_periodEmbed_integralGtilde hExt hLift hPol) hq hg
  · rintro ⟨_, ⟨g, hg, rfl⟩⟩
    exact ⟨⟨g, hg⟩, rfl⟩

/-- **Exact Recovery of the Néron Component Group `Φ_v`** (BLR §7.4, Thm. 1 & §9.6; FC Ch. II):
`Φ_v(U) ≃+ coker(v ∘ b : Y → X∨)`. -/
@[expose] def raynaudComponentGroupEquiv {v : Additive Kˣ →+ ℤ}
    (hv : IsNormalizedDiscreteVal v) [Module.Free ℤ X]
    (U : RaynaudUniformization X Y K Gtilde B) (hExt : IsRaynaudExtension v U.ext)
    (hLift : HasIntegralPeriodLift U) :
    raynaudComponentGroup U ≃+ monodromyCokernel (valPeriodPairing v U) :=
  quotientMonodromyPresentationEquiv (valPeriodPairing v U) U.ext.integralGtilde
    (raynaudValuationMap v U.ext hExt) (raynaudValuationMap_surjective hv U.ext hExt)
    (raynaudValuationMap_ker v U.ext hExt) U.periodEmbed
    (raynaudValuationMap_periodEmbed hExt hLift)

@[simp] theorem raynaudComponentGroupEquiv_mk {v : Additive Kˣ →+ ℤ}
    (hv : IsNormalizedDiscreteVal v) [Module.Free ℤ X]
    (U : RaynaudUniformization X Y K Gtilde B) (hExt : IsRaynaudExtension v U.ext)
    (hLift : HasIntegralPeriodLift U) (g : Gtilde) :
    raynaudComponentGroupEquiv hv U hExt hLift (QuotientAddGroup.mk (QuotientAddGroup.mk g)) =
      monodromyCokernelMk (valPeriodPairing v U) (raynaudValuationMap v U.ext hExt g) := rfl

/-- Exact isomorphism `Φ_v(U) ≃+ coker(u : Y → X∨)` for any compatible monodromy pairing. -/
@[expose] def raynaudComponentGroupEquivOfMonodromy {v : Additive Kˣ →+ ℤ}
    (hv : IsNormalizedDiscreteVal v) [Module.Free ℤ X]
    (U : RaynaudUniformization X Y K Gtilde B) (hExt : IsRaynaudExtension v U.ext)
    (u : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ)
    (hu : ∀ y x, raynaudValuationMap v U.ext hExt (U.periodEmbed y) x = u x y) :
    raynaudComponentGroup U ≃+ monodromyCokernel u :=
  quotientMonodromyPresentationEquiv u U.ext.integralGtilde
    (raynaudValuationMap v U.ext hExt) (raynaudValuationMap_surjective hv U.ext hExt)
    (raynaudValuationMap_ker v U.ext hExt) U.periodEmbed hu

/-- **Finiteness of `Φ_v(U)`** for any polarized equal-rank Raynaud uniformization. -/
theorem finite_raynaudComponentGroup {v : Additive Kˣ →+ ℤ} (hv : IsNormalizedDiscreteVal v)
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Finite ℤ Y]
    (U : RaynaudUniformization X Y K Gtilde B) (hExt : IsRaynaudExtension v U.ext)
    (hLift : HasIntegralPeriodLift U) (hPol : IsPolarizedPeriodPairing v U)
    (hrank : Module.finrank ℤ Y = Module.finrank ℤ X) :
    Finite (raynaudComponentGroup U) := by
  have _ : Finite (monodromyCokernel (valPeriodPairing v U)) :=
    finite_monodromyCokernel_of_isNondegenerate (valPeriodPairing_isNondegenerate hPol hrank)
  exact Finite.of_equiv _ (raynaudComponentGroupEquiv hv U hExt hLift).symm.toEquiv

/-- **Exact Order Formula `|Φ_v(U)| = |det(v ∘ b)|`** for a Raynaud uniformization. -/
theorem natCard_raynaudComponentGroup_eq_det_natAbs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Additive Kˣ →+ ℤ} (hv : IsNormalizedDiscreteVal v)
    (bX : Module.Basis ι ℤ X) (bY : Module.Basis ι ℤ Y)
    (U : RaynaudUniformization X Y K Gtilde B) (hExt : IsRaynaudExtension v U.ext)
    (hLift : HasIntegralPeriodLift U) :
    Nat.card (raynaudComponentGroup U) =
      (monodromyMatrix bX bY (valPeriodPairing v U)).det.natAbs := by
  have _ : Module.Free ℤ X := Module.Free.of_basis bX
  rw [Nat.card_congr (raynaudComponentGroupEquiv hv U hExt hLift).toEquiv,
    natCard_monodromyCokernel_eq_det_natAbs bX bY (valPeriodPairing v U)]

/-- Strict positivity `0 < |Φ_v(U)|` for any polarized equal-rank Raynaud uniformization. -/
theorem natCard_raynaudComponentGroup_pos {v : Additive Kˣ →+ ℤ}
    (hv : IsNormalizedDiscreteVal v) [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Finite ℤ Y]
    (U : RaynaudUniformization X Y K Gtilde B)
    (hExt : IsRaynaudExtension v U.ext) (hLift : HasIntegralPeriodLift U)
    (hPol : IsPolarizedPeriodPairing v U) (hrank : Module.finrank ℤ Y = Module.finrank ℤ X) :
    0 < Nat.card (raynaudComponentGroup U) := by
  rw [Nat.card_congr (raynaudComponentGroupEquiv hv U hExt hLift).toEquiv]
  exact natCard_monodromyCokernel_pos (valPeriodPairing_isNondegenerate hPol hrank)

/-- Scaled valuation `e · v : Additive Kˣ →+ ℤ` modeling restriction of a ramified DVR
valuation `v_{K'}` of ramification index `e` to `Kˣ`. -/
@[expose] def baseChangeVal (e : ℕ) (v : Additive Kˣ →+ ℤ) : Additive Kˣ →+ ℤ :=
  (e : ℤ) • v

@[simp] theorem baseChangeVal_apply (e : ℕ) (v : Additive Kˣ →+ ℤ) (x : Additive Kˣ) :
    baseChangeVal e v x = (e : ℤ) * v x := rfl

/-- Ramified base change scales the valuation period pairing identically to
`baseChangeMonodromy`. -/
theorem valPeriodPairing_baseChangeVal (e : ℕ) (v : Additive Kˣ →+ ℤ)
    (U : RaynaudUniformization X Y K Gtilde B) :
    valPeriodPairing (baseChangeVal e v) U = baseChangeMonodromy e (valPeriodPairing v U) := by
  ext x y; rfl

/-- **Exact Ramified Base-Change Order Scaling for Raynaud Uniformizations**: if `U'` over `K'`
satisfies `v'(b'(y, x)) = e · v(b(y, x))`, then `|Φ_{v'}(U')| = e^{rank X} · |Φ_v(U)|`. -/
theorem natCard_baseChange_raynaudComponentGroup {K' Gtilde' B' : Type*} [Field K']
    [AddCommGroup Gtilde'] [AddCommGroup B'] [Module.Free ℤ X] [Module.Finite ℤ X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] {v : Additive Kˣ →+ ℤ}
    (hv : IsNormalizedDiscreteVal v) {v' : Additive K'ˣ →+ ℤ}
    (hv' : IsNormalizedDiscreteVal v') (U : RaynaudUniformization X Y K Gtilde B)
    (hExt : IsRaynaudExtension v U.ext) (hLift : HasIntegralPeriodLift U)
    (U' : RaynaudUniformization X Y K' Gtilde' B') (hExt' : IsRaynaudExtension v' U'.ext)
    (hLift' : HasIntegralPeriodLift U') (e : ℕ)
    (hScale : ∀ y x, v' (U'.periodPairing y x) = (e : ℤ) * v (U.periodPairing y x))
    (hrank : Module.finrank ℤ Y = Module.finrank ℤ X) :
    Nat.card (raynaudComponentGroup U') =
      e ^ Module.finrank ℤ X * Nat.card (raynaudComponentGroup U) := by
  have hpair : valPeriodPairing v' U' = baseChangeMonodromy e (valPeriodPairing v U) := by
    ext x y; exact hScale y x
  rw [Nat.card_congr (raynaudComponentGroupEquiv hv' U' hExt' hLift').toEquiv,
    Nat.card_congr (raynaudComponentGroupEquiv hv U hExt hLift).toEquiv,
    hpair, natCard_baseChangeMonodromyCokernel e (valPeriodPairing v U) hrank]

end RaynaudUniformizationCore

/-! ### 4. Exact Recovery of the Tate Curve (`g = 1`) -/

section TateCurveRecovery

/-- Canonical identification `Hom(ℤ, Kˣ) ≃+ Kˣ` for the rank-1 split torus `𝔾_m(K)`. -/
@[expose] def rankOneTorusEquiv (K : Type*) [Field K] :
    SplitTorusPoints (Fin 1 → ℤ) K ≃+ Additive Kˣ where
  toFun t := t (fun _ ↦ 1)
  invFun a :=
    { toFun := fun x ↦ x 0 • a
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [add_zsmul] }
  left_inv t := AddMonoidHom.ext fun x ↦ by
    have hx : x = x 0 • (fun _ : Fin 1 ↦ (1 : ℤ)) := by
      ext i; fin_cases i; simp
    change x 0 • t (fun _ ↦ 1) = t x
    conv_rhs => rw [hx]
    rw [map_zsmul]
  right_inv a := by simp
  map_add' _ _ := rfl

variable {K : Type*} [Field K]

@[simp] theorem rankOneTorusEquiv_apply (t : SplitTorusPoints (Fin 1 → ℤ) K) :
    rankOneTorusEquiv K t = t (fun _ ↦ 1) := rfl

@[simp] theorem rankOneTorusEquiv_symm_apply (a : Additive Kˣ) (x : Fin 1 → ℤ) :
    (rankOneTorusEquiv K).symm a x = x 0 • a := rfl

/-- Rank-1 multiplicative period pairing `b_q(y, x) = q^{x₀ · y₀}` of the Tate curve `E_q`. -/
@[expose] def tatePeriodPairing (q : Kˣ) :
    (Fin 1 → ℤ) →+ ((Fin 1 → ℤ) →+ Additive Kˣ) where
  toFun y :=
    { toFun := fun x ↦ (y 0 * x 0) • Additive.ofMul q
      map_zero' := by simp
      map_add' := fun x₁ x₂ ↦ by simp [mul_add, add_zsmul] }
  map_zero' := AddMonoidHom.ext fun x ↦ by simp
  map_add' y₁ y₂ := AddMonoidHom.ext fun x ↦ by simp [add_mul, add_zsmul]

@[simp] theorem tatePeriodPairing_apply (q : Kˣ) (y x : Fin 1 → ℤ) :
    tatePeriodPairing q y x = (y 0 * x 0) • Additive.ofMul q := rfl

/-- Raynaud uniformization of the Tate curve `E_q = 𝔾_m / q^ℤ` (`g = 1`, trivial abelian part
`B = Unit`, polarization `λ = id`, period `q ∈ Kˣ`). -/
@[expose] def tateCurveUniformization (v : Additive Kˣ →+ ℤ) (q : Kˣ) :
    RaynaudUniformization (Fin 1 → ℤ) (Fin 1 → ℤ) K
      (SplitTorusPoints (Fin 1 → ℤ) K × Unit) Unit where
  ext := splitRaynaudExtension (Fin 1 → ℤ) K Unit v
  periodEmbed := (AddMonoidHom.inl (SplitTorusPoints (Fin 1 → ℤ) K) Unit).comp
    (tatePeriodPairing q)
  polarization := LinearMap.id
  periodPairing := tatePeriodPairing q

theorem tateCurveUniformization_isRaynaudExtension (v : Additive Kˣ →+ ℤ) (q : Kˣ) :
    IsRaynaudExtension v (tateCurveUniformization v q).ext :=
  isRaynaudExtension_splitRaynaudExtension (Fin 1 → ℤ) K Unit v

theorem tateCurveUniformization_hasIntegralPeriodLift (v : Additive Kˣ →+ ℤ) (q : Kˣ) :
    HasIntegralPeriodLift (tateCurveUniformization v q) := fun y ↦ by
  change (tatePeriodPairing q y, ()) - (tatePeriodPairing q y, ()) ∈
    (integralTorusSubgroup v).prod ⊤
  rw [sub_self]; exact AddSubgroup.zero_mem _

/-- **Tate Convergence Criterion**: `tateCurveUniformization v q` is polarized iff `v(q) > 0`
(equivalently `|q|_v < 1`). -/
theorem tateCurveUniformization_isPolarized_iff (v : Additive Kˣ →+ ℤ) (q : Kˣ) :
    IsPolarizedPeriodPairing v (tateCurveUniformization v q) ↔ 0 < v (Additive.ofMul q) := by
  constructor
  · intro hPol
    have h1 : (fun _ : Fin 1 ↦ (1 : ℤ)) ≠ 0 := fun h ↦ by
      have := congrFun h 0; norm_num at this
    simpa [tateCurveUniformization] using hPol.2.2 (fun _ ↦ 1) h1
  · intro hq
    refine ⟨Function.injective_id, fun y₁ y₂ ↦ ?_, fun y hy ↦ ?_⟩
    · change (y₁ 0 * y₂ 0) • Additive.ofMul q = (y₂ 0 * y₁ 0) • Additive.ofMul q
      rw [mul_comm]
    · have hy0 : y 0 ≠ 0 := fun h0 ↦ hy (by ext i; fin_cases i; exact h0)
      change 0 < v ((y 0 * y 0) • Additive.ofMul q)
      rw [map_zsmul, smul_eq_mul]
      exact mul_pos (mul_self_pos.mpr hy0) hq

/-- **Monodromy Recovery for the Tate Curve**: for `v(q) ≥ 0`, `valPeriodPairing` coincides
identically with `tateCurvePairing (v q).toNat` from `NeronModelComponent`. -/
theorem tateCurve_valPeriodPairing_eq (v : Additive Kˣ →+ ℤ) (q : Kˣ)
    (hq : 0 ≤ v (Additive.ofMul q)) :
    valPeriodPairing v (tateCurveUniformization v q) =
      tateCurvePairing (v (Additive.ofMul q)).toNat :=
  LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
    change v (tatePeriodPairing q y x) =
      pairingOfMatrix !![((v (Additive.ofMul q)).toNat : ℤ)] x y
    simp only [tatePeriodPairing_apply, map_zsmul, smul_eq_mul, pairingOfMatrix_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Int.toNat_of_nonneg hq]
    ring

/-- **Exact Tate Curve Rigid Uniformization Quotient**:
`raynaudRigidQuotient (tateCurveUniformization v q) ≃+ Kˣ / q^ℤ`. -/
@[expose] def tateCurveRigidQuotientEquiv (v : Additive Kˣ →+ ℤ) (q : Kˣ) :
    raynaudRigidQuotient (tateCurveUniformization v q) ≃+
      (Additive Kˣ ⧸ AddSubgroup.zmultiples (Additive.ofMul q)) := by
  let eG : (SplitTorusPoints (Fin 1 → ℤ) K × Unit) ≃+ Additive Kˣ :=
    (AddEquiv.prodUnique (M := SplitTorusPoints (Fin 1 → ℤ) K) (N := Unit)).trans
      (rankOneTorusEquiv K)
  let f : raynaudRigidQuotient (tateCurveUniformization v q) →+
      (Additive Kˣ ⧸ AddSubgroup.zmultiples (Additive.ofMul q)) :=
    QuotientAddGroup.lift (tateCurveUniformization v q).periodEmbed.range
      ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (Additive.ofMul q))).comp eG.toAddMonoidHom)
      (by
        rintro _ ⟨y, rfl⟩
        change QuotientAddGroup.mk ((y 0 * 1) • Additive.ofMul q) = 0
        rw [QuotientAddGroup.eq_zero_iff, mul_one]
        exact ⟨y 0, rfl⟩)
  refine AddEquiv.ofBijective f ⟨?_, fun z ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]; intro w hw
    refine QuotientAddGroup.induction_on w (fun g hg ↦ ?_) hw
    change QuotientAddGroup.mk (eG g) = 0 at hg
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hg
    obtain ⟨n, hn⟩ := hg
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨fun _ ↦ n, eG.injective ?_⟩
    change (n * 1) • Additive.ofMul q = eG g
    rw [mul_one, hn]
  · refine QuotientAddGroup.induction_on z fun a ↦ ?_
    refine ⟨QuotientAddGroup.mk (eG.symm a), ?_⟩
    change QuotientAddGroup.mk (eG (eG.symm a)) = QuotientAddGroup.mk a
    rw [eG.apply_symm_apply]

/-- **Exact Tate Curve Component Group**: for any normalized discrete valuation `v` and `q ∈ Kˣ`
with `v(q) ≥ 0`, `Φ_v(E_q) ≃+ ℤ / v(q)ℤ` (BLR §9.6; Tate's uniformization). -/
@[expose] def tateCurveComponentGroupEquivZMod {v : Additive Kˣ →+ ℤ}
    (hv : IsNormalizedDiscreteVal v) (q : Kˣ) (hq : 0 ≤ v (Additive.ofMul q)) :
    raynaudComponentGroup (tateCurveUniformization v q) ≃+ ZMod (v (Additive.ofMul q)).toNat := by
  let e1 := raynaudComponentGroupEquiv hv (tateCurveUniformization v q)
    (tateCurveUniformization_isRaynaudExtension v q)
    (tateCurveUniformization_hasIntegralPeriodLift v q)
  have hpair := tateCurve_valPeriodPairing_eq v q hq
  let e2 : monodromyCokernel (valPeriodPairing v (tateCurveUniformization v q)) ≃+
      monodromyCokernel (tateCurvePairing (v (Additive.ofMul q)).toNat) :=
    QuotientAddGroup.quotientAddEquivOfEq (by rw [hpair])
  exact (e1.trans e2).trans (tateCurvePairingEquivZMod (v (Additive.ofMul q)).toNat)

/-- **Exact Order of the Tate Curve Component Group**: `|Φ_v(E_q)| = v(q)` for `v(q) ≥ 0`. -/
theorem tateCurve_componentGroup_card {v : Additive Kˣ →+ ℤ} (hv : IsNormalizedDiscreteVal v)
    (q : Kˣ) (hq : 0 ≤ v (Additive.ofMul q)) :
    Nat.card (raynaudComponentGroup (tateCurveUniformization v q)) =
      (v (Additive.ofMul q)).toNat := by
  rw [Nat.card_congr (tateCurveComponentGroupEquivZMod hv q hq).toEquiv, Nat.card_zmod]

end TateCurveRecovery

/-! ### 5. General Matrix-Period Semi-Abelian Uniformization and Abelian-Part Invariance -/

section SplitMatrixUniformization

variable {K : Type*} [Field K]

/-- Bilinear period pairing `b_Q : ℤⁿ × ℤⁿ → Kˣ` defined by a matrix of periods
`Q : Matrix (Fin n) (Fin n) Kˣ` via `b_Q(y, x) = ∏_{i,j} Q_{i,j}^{x_i y_j}`. -/
@[expose] def matrixPeriodPairing {n : ℕ} (Q : Matrix (Fin n) (Fin n) Kˣ) :
    (Fin n → ℤ) →+ ((Fin n → ℤ) →+ Additive Kˣ) where
  toFun y :=
    { toFun := fun x ↦ ∑ i : Fin n, ∑ j : Fin n, (x i * y j) • Additive.ofMul (Q i j)
      map_zero' := by simp
      map_add' := fun x₁ x₂ ↦ by
        simp only [Pi.add_apply, add_mul, add_zsmul, Finset.sum_add_distrib] }
  map_zero' := AddMonoidHom.ext fun x ↦ by simp
  map_add' y₁ y₂ := AddMonoidHom.ext fun x ↦ by
    simp only [Pi.add_apply, mul_add, add_zsmul, Finset.sum_add_distrib]
    rfl

@[simp] theorem matrixPeriodPairing_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) Kˣ)
    (y x : Fin n → ℤ) :
    matrixPeriodPairing Q y x =
      ∑ i : Fin n, ∑ j : Fin n, (x i * y j) • Additive.ofMul (Q i j) := rfl

/-- Split semi-abelian Raynaud uniformization with toric rank `n`, good-reduction abelian part `B`,
period matrix `Q : Matrix (Fin n) (Fin n) Kˣ`, polarization `pol`, and abelian period component
`ι_B : ℤⁿ →+ B`. -/
@[expose] def splitMatrixUniformization {n : ℕ} (v : Additive Kˣ →+ ℤ) (B : Type*)
    [AddCommGroup B] (Q : Matrix (Fin n) (Fin n) Kˣ)
    (pol : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)) (ιB : (Fin n → ℤ) →+ B) :
    RaynaudUniformization (Fin n → ℤ) (Fin n → ℤ) K
      (SplitTorusPoints (Fin n → ℤ) K × B) B where
  ext := splitRaynaudExtension (Fin n → ℤ) K B v
  periodEmbed := (matrixPeriodPairing Q).prod ιB
  polarization := pol
  periodPairing := matrixPeriodPairing Q

variable {B : Type*} [AddCommGroup B]

theorem splitMatrixUniformization_isRaynaudExtension {n : ℕ} (v : Additive Kˣ →+ ℤ)
    (Q : Matrix (Fin n) (Fin n) Kˣ) (pol : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ))
    (ιB : (Fin n → ℤ) →+ B) :
    IsRaynaudExtension v (splitMatrixUniformization v B Q pol ιB).ext :=
  isRaynaudExtension_splitRaynaudExtension (Fin n → ℤ) K B v

theorem splitMatrixUniformization_hasIntegralPeriodLift {n : ℕ} (v : Additive Kˣ →+ ℤ)
    (Q : Matrix (Fin n) (Fin n) Kˣ) (pol : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ))
    (ιB : (Fin n → ℤ) →+ B) :
    HasIntegralPeriodLift (splitMatrixUniformization v B Q pol ιB) := fun y ↦ by
  change (matrixPeriodPairing Q y, ιB y) - (matrixPeriodPairing Q y, 0) ∈
    (integralTorusSubgroup v).prod ⊤
  rw [Prod.mk_sub_mk, sub_self, sub_zero]
  exact ⟨(integralTorusSubgroup v).zero_mem, trivial⟩

/-- The valuation of `matrixPeriodPairing Q` equals `pairingOfMatrix (Q.map (v ∘ ofMul))`. -/
theorem valPeriodPairing_splitMatrixUniformization {n : ℕ} (v : Additive Kˣ →+ ℤ)
    (Q : Matrix (Fin n) (Fin n) Kˣ) (pol : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ))
    (ιB : (Fin n → ℤ) →+ B) :
    valPeriodPairing v (splitMatrixUniformization v B Q pol ιB) =
      pairingOfMatrix (Q.map fun q ↦ v (Additive.ofMul q)) :=
  LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
    simp only [valPeriodPairing_apply, splitMatrixUniformization, matrixPeriodPairing_apply,
      map_sum, map_zsmul, smul_eq_mul, pairingOfMatrix_apply, dotProduct, Matrix.mulVec,
      Matrix.map_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- **Abelian-Part Invariance Theorem**: the component group `Φ_v` of a split semi-abelian
degeneration with period matrix `Q` is canonically independent of the good-reduction abelian part
`B` and the abelian period component `ι_B : Y →+ B`. -/
@[expose] def splitMatrixAbelianInvarianceEquiv {n : ℕ}
    {B₁ B₂ : Type*} [AddCommGroup B₁] [AddCommGroup B₂] {v : Additive Kˣ →+ ℤ}
    (hv : IsNormalizedDiscreteVal v) (Q : Matrix (Fin n) (Fin n) Kˣ)
    (pol : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ))
    (ιB₁ : (Fin n → ℤ) →+ B₁) (ιB₂ : (Fin n → ℤ) →+ B₂) :
    raynaudComponentGroup (splitMatrixUniformization v B₁ Q pol ιB₁) ≃+
      raynaudComponentGroup (splitMatrixUniformization v B₂ Q pol ιB₂) :=
  (raynaudComponentGroupEquiv hv (splitMatrixUniformization v B₁ Q pol ιB₁)
      (splitMatrixUniformization_isRaynaudExtension v Q pol ιB₁)
      (splitMatrixUniformization_hasIntegralPeriodLift v Q pol ιB₁)).trans
    ((QuotientAddGroup.quotientAddEquivOfEq (by
        rw [valPeriodPairing_splitMatrixUniformization,
          valPeriodPairing_splitMatrixUniformization])).trans
      (raynaudComponentGroupEquiv hv (splitMatrixUniformization v B₂ Q pol ιB₂)
        (splitMatrixUniformization_isRaynaudExtension v Q pol ιB₂)
        (splitMatrixUniformization_hasIntegralPeriodLift v Q pol ιB₂)).symm)

end SplitMatrixUniformization

/-! ### 6. Concrete Ground Realizations and Sharpness Counterexamples -/

section GroundRealizationsAndSharpness

/-- The `5`-adic Tate curve uniformization over `ℚ` with period `q = 125 = 5³`. -/
@[expose] def tateCurveFiveCubed :
    RaynaudUniformization (Fin 1 → ℤ) (Fin 1 → ℤ) ℚ
      (SplitTorusPoints (Fin 1 → ℤ) ℚ × Unit) Unit :=
  tateCurveUniformization (padicUnitsVal 5 (by decide))
    (Units.mk0 (125 : ℚ) (by norm_num))

/-- **Concrete Ground Realization 1 (`5`-adic Tate Curve `E_{125}`)**:
for `v = v₅` on `ℚˣ` and `q = 5³ = 125`, `E_{125}` is a polarized Raynaud uniformization with
`v₅ ∘ b = tateCurvePairing 3`, injective discrete period lattice, rigid quotient `ℚˣ / 125^ℤ`,
component group `Φ₅ ≃+ ℤ/3ℤ` of order `3`, and ramified base change `e = 4` giving `12`. -/
theorem tateCurveFiveCubed_raynaud_invariants :
    let v₅ := padicUnitsVal 5 (by decide)
    let q := Units.mk0 (125 : ℚ) (by norm_num)
    IsNormalizedDiscreteVal v₅ ∧
      IsRaynaudExtension v₅ tateCurveFiveCubed.ext ∧
      IsPolarizedPeriodPairing v₅ tateCurveFiveCubed ∧
      valPeriodPairing v₅ tateCurveFiveCubed = tateCurvePairing 3 ∧
      Function.Injective tateCurveFiveCubed.periodEmbed ∧
      Disjoint tateCurveFiveCubed.periodEmbed.range tateCurveFiveCubed.ext.integralGtilde ∧
      Nonempty (raynaudRigidQuotient tateCurveFiveCubed ≃+
        (Additive ℚˣ ⧸ AddSubgroup.zmultiples (Additive.ofMul q))) ∧
      Nonempty (raynaudComponentGroup tateCurveFiveCubed ≃+ ZMod 3) ∧
      Nat.card (raynaudComponentGroup tateCurveFiveCubed) = 3 ∧
      Nat.card (monodromyCokernel (valPeriodPairing (baseChangeVal 4 v₅) tateCurveFiveCubed)) =
        12 := by
  have hp5 : Nat.Prime 5 := by decide
  let v₅ := padicUnitsVal 5 hp5
  let q := Units.mk0 (125 : ℚ) (by norm_num)
  have hv5 : IsNormalizedDiscreteVal v₅ := isNormalizedDiscreteVal_padicUnitsVal 5 hp5
  have hvalq : v₅ (Additive.ofMul q) = 3 := by
    have h125 : q = Units.mk0 ((5 : ℚ) ^ 3) (by norm_num) :=
      Units.ext (by change (125 : ℚ) = (5 : ℚ) ^ 3; norm_num)
    rw [h125]; exact padicUnitsVal_prime_pow 5 hp5 3
  have hExt : IsRaynaudExtension v₅ tateCurveFiveCubed.ext :=
    tateCurveUniformization_isRaynaudExtension v₅ q
  have hLift : HasIntegralPeriodLift tateCurveFiveCubed :=
    tateCurveUniformization_hasIntegralPeriodLift v₅ q
  have hPol : IsPolarizedPeriodPairing v₅ tateCurveFiveCubed :=
    (tateCurveUniformization_isPolarized_iff v₅ q).mpr (by omega)
  have hpair : valPeriodPairing v₅ tateCurveFiveCubed = tateCurvePairing 3 := by
    have h := tateCurve_valPeriodPairing_eq v₅ q (by omega)
    rw [hvalq] at h; exact h
  have hcard3 : Nat.card (raynaudComponentGroup tateCurveFiveCubed) = 3 := by
    have h := tateCurve_componentGroup_card hv5 q (by omega)
    rw [hvalq] at h; exact h
  have hequiv3 : Nonempty (raynaudComponentGroup tateCurveFiveCubed ≃+ ZMod 3) := by
    have e := tateCurveComponentGroupEquivZMod hv5 q (by omega)
    rw [hvalq] at e; exact ⟨e⟩
  have hcard12 :
      Nat.card (monodromyCokernel (valPeriodPairing (baseChangeVal 4 v₅) tateCurveFiveCubed)) =
        12 := by
    rw [valPeriodPairing_baseChangeVal, natCard_baseChangeMonodromyCokernel 4 _ rfl,
      ← Nat.card_congr (raynaudComponentGroupEquiv hv5 tateCurveFiveCubed hExt hLift).toEquiv,
      hcard3, Module.finrank_fin_fun]
    norm_num
  exact ⟨hv5, hExt, hPol, hpair, periodEmbed_injective hExt hLift hPol,
    disjoint_periodEmbed_integralGtilde hExt hLift hPol,
    ⟨tateCurveRigidQuotientEquiv v₅ q⟩, hequiv3, hcard3, hcard12⟩

/-- Period matrix `Q = [[7⁴, 7²], [7², 7⁴]]` in `ℚˣ` for a rank-2 `7`-adic abelian surface
degeneration. -/
@[expose] def abelianSurfaceSevenPeriodMatrix : Matrix (Fin 2) (Fin 2) ℚˣ :=
  !![Units.mk0 ((7 : ℚ) ^ 4) (by norm_num), Units.mk0 ((7 : ℚ) ^ 2) (by norm_num);
     Units.mk0 ((7 : ℚ) ^ 2) (by norm_num), Units.mk0 ((7 : ℚ) ^ 4) (by norm_num)]

/-- Nontrivial abelian period homomorphism `ι_B : ℤ² →+ ℤ/3ℤ` sending `y ↦ y 0 (mod 3)`. -/
@[expose] def abelianSurfaceSevenAbelianPeriod : (Fin 2 → ℤ) →+ ZMod 3 where
  toFun y := (y 0 : ZMod 3)
  map_zero' := by simp
  map_add' y₁ y₂ := by simp

/-- Rank-2 mixed semi-abelian `7`-adic Raynaud uniformization with good-reduction abelian part
`B = ℤ/3ℤ` and period matrix `[[7⁴, 7²], [7², 7⁴]]`. -/
@[expose] def abelianSurfaceSevenUniformization :
    RaynaudUniformization (Fin 2 → ℤ) (Fin 2 → ℤ) ℚ
      (SplitTorusPoints (Fin 2 → ℤ) ℚ × ZMod 3) (ZMod 3) :=
  splitMatrixUniformization (padicUnitsVal 7 (by decide)) (ZMod 3)
    abelianSurfaceSevenPeriodMatrix LinearMap.id abelianSurfaceSevenAbelianPeriod

/-- **Concrete Ground Realization 2 (`7`-adic Mixed Semi-Abelian Surface Degeneration)**:
with good-reduction abelian part `B = ℤ/3ℤ`, nontrivial `ι_B`, and `Q = [[7⁴, 7²], [7², 7⁴]]`,
`v₇ ∘ b` recovers `abelianSurfacePairing` (`[[4, 2], [2, 4]]`), the period lattice is
injective and discrete, and `Φ₇` is finite of exact order `12` (unaffected by `B = ℤ/3ℤ`). -/
theorem abelianSurfaceSeven_raynaud_invariants :
    let v₇ := padicUnitsVal 7 (by decide)
    IsRaynaudExtension v₇ abelianSurfaceSevenUniformization.ext ∧
      IsPolarizedPeriodPairing v₇ abelianSurfaceSevenUniformization ∧
      valPeriodPairing v₇ abelianSurfaceSevenUniformization = abelianSurfacePairing ∧
      Function.Injective abelianSurfaceSevenUniformization.periodEmbed ∧
      Disjoint abelianSurfaceSevenUniformization.periodEmbed.range
        abelianSurfaceSevenUniformization.ext.integralGtilde ∧
      Finite (raynaudComponentGroup abelianSurfaceSevenUniformization) ∧
      Nat.card (raynaudComponentGroup abelianSurfaceSevenUniformization) = 12 := by
  have hp7 : Nat.Prime 7 := by decide
  let v₇ := padicUnitsVal 7 hp7
  have hv7 : IsNormalizedDiscreteVal v₇ := isNormalizedDiscreteVal_padicUnitsVal 7 hp7
  have hExt : IsRaynaudExtension v₇ abelianSurfaceSevenUniformization.ext :=
    splitMatrixUniformization_isRaynaudExtension v₇ _ _ _
  have hLift : HasIntegralPeriodLift abelianSurfaceSevenUniformization :=
    splitMatrixUniformization_hasIntegralPeriodLift v₇ _ _ _
  have hmat : abelianSurfaceSevenPeriodMatrix.map (fun q ↦ v₇ (Additive.ofMul q)) =
      !![(4 : ℤ), 2; 2, 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.map_apply, abelianSurfaceSevenPeriodMatrix, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one]
    · exact padicUnitsVal_prime_pow 7 hp7 4
    · exact padicUnitsVal_prime_pow 7 hp7 2
    · exact padicUnitsVal_prime_pow 7 hp7 2
    · exact padicUnitsVal_prime_pow 7 hp7 4
  have hpair : valPeriodPairing v₇ abelianSurfaceSevenUniformization = abelianSurfacePairing := by
    rw [abelianSurfaceSevenUniformization, valPeriodPairing_splitMatrixUniformization, hmat]
    rfl
  have hPol : IsPolarizedPeriodPairing v₇ abelianSurfaceSevenUniformization := by
    refine ⟨Function.injective_id, fun y₁ y₂ ↦ ?_, fun y hy ↦ ?_⟩
    · simp only [abelianSurfaceSevenUniformization, splitMatrixUniformization, LinearMap.id_apply,
        matrixPeriodPairing_apply, Fin.sum_univ_two, abelianSurfaceSevenPeriodMatrix,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
      have h00 : y₂ 0 * y₁ 0 = y₁ 0 * y₂ 0 := mul_comm _ _
      have h01 : y₂ 0 * y₁ 1 = y₁ 1 * y₂ 0 := mul_comm _ _
      have h10 : y₂ 1 * y₁ 0 = y₁ 0 * y₂ 1 := mul_comm _ _
      have h11 : y₂ 1 * y₁ 1 = y₁ 1 * y₂ 1 := mul_comm _ _
      rw [h00, h01, h10, h11]; ac_rfl
    · change 0 < valPeriodPairing v₇ abelianSurfaceSevenUniformization y y
      rw [hpair]
      exact abelianSurfaceRankTwo_componentGroup_invariants.1.2.2 y hy
  have hfin : Finite (raynaudComponentGroup abelianSurfaceSevenUniformization) :=
    finite_raynaudComponentGroup hv7 abelianSurfaceSevenUniformization hExt hLift hPol rfl
  have hcard : Nat.card (raynaudComponentGroup abelianSurfaceSevenUniformization) = 12 := by
    rw [Nat.card_congr (raynaudComponentGroupEquiv hv7 abelianSurfaceSevenUniformization
        hExt hLift).toEquiv, hpair]
    exact abelianSurfaceRankTwo_componentGroup_invariants.2.2.1
  exact ⟨hExt, hPol, hpair, periodEmbed_injective hExt hLift hPol,
    disjoint_periodEmbed_integralGtilde hExt hLift hPol, hfin, hcard⟩

/-- **Sharpness Counterexample 1 (Unit Period `q = 2` at `p = 5`)**: when `v₅(q) = 0`, the
extension and valuation compatibility axioms still hold, but `IsPolarizedPeriodPairing` fails,
the period lattice meets `G̃(R)` nontrivially (`¬ Disjoint`), and `Φ₅` is infinite
(`Nat.card = 0`). -/
theorem tateCurveUnitPeriod_sharpness :
    let v₅ := padicUnitsVal 5 (by decide)
    let U := tateCurveUniformization v₅ (Units.mk0 (2 : ℚ) (by norm_num))
    IsRaynaudExtension v₅ U.ext ∧
      HasIntegralPeriodLift U ∧
      ¬ IsPolarizedPeriodPairing v₅ U ∧
      ¬ Disjoint U.periodEmbed.range U.ext.integralGtilde ∧
      ¬ Finite (raynaudComponentGroup U) ∧
      Nat.card (raynaudComponentGroup U) = 0 := by
  have hp5 : Nat.Prime 5 := by decide
  let v₅ := padicUnitsVal 5 hp5
  let q := Units.mk0 (2 : ℚ) (by norm_num)
  let U := tateCurveUniformization v₅ q
  have hv5 : IsNormalizedDiscreteVal v₅ := isNormalizedDiscreteVal_padicUnitsVal 5 hp5
  have hval2 : v₅ (Additive.ofMul q) = 0 := by
    change padicValRat 5 (2 : ℚ) = 0
    have hndvd : ¬ (5 : ℕ) ∣ 2 := by omega
    rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd hndvd]
    rfl
  have hExt : IsRaynaudExtension v₅ U.ext := tateCurveUniformization_isRaynaudExtension v₅ q
  have hLift : HasIntegralPeriodLift U := tateCurveUniformization_hasIntegralPeriodLift v₅ q
  have hNotPol : ¬ IsPolarizedPeriodPairing v₅ U := by
    rw [tateCurveUniformization_isPolarized_iff, hval2]; omega
  have hNotDisj : ¬ Disjoint U.periodEmbed.range U.ext.integralGtilde := by
    intro hdisj
    let y₁ : Fin 1 → ℤ := fun _ ↦ 1
    have hmemR : U.periodEmbed y₁ ∈ U.ext.integralGtilde := by
      refine ⟨fun x ↦ ?_, trivial⟩
      change v₅ ((1 * x 0) • Additive.ofMul q) = 0
      rw [map_zsmul, hval2, smul_zero]
    have hzero : U.periodEmbed y₁ = 0 :=
      AddSubgroup.disjoint_def.mp hdisj ⟨y₁, rfl⟩ hmemR
    have h2eq1 : (2 : ℚ) = 1 := by
      have hfst := congrArg (fun p ↦ p.1 y₁) hzero
      have hq1 : Additive.ofMul q = (0 : Additive ℚˣ) := by
        simpa [U, tateCurveUniformization, y₁] using hfst
      have hq' : q = 1 := Additive.ofMul.injective hq1
      exact congrArg Units.val hq'
    norm_num at h2eq1
  have hcard0 : Nat.card (raynaudComponentGroup U) = 0 := by
    have h := tateCurve_componentGroup_card hv5 q (by omega)
    rw [hval2] at h; exact h
  have hNotFin : ¬ Finite (raynaudComponentGroup U) := by
    intro hfin
    have hpos : 0 < Nat.card (raynaudComponentGroup U) := Nat.card_pos
    omega
  exact ⟨hExt, hLift, hNotPol, hNotDisj, hNotFin, hcard0⟩

/-- Non-symmetric period matrix `Q = [[7², 7¹], [7³, 7²]]` in `ℚˣ`
(`det(v₇ ∘ Q) = 4 - 3 = 1`). -/
@[expose] def nonsymmetricSevenPeriodMatrix : Matrix (Fin 2) (Fin 2) ℚˣ :=
  !![Units.mk0 ((7 : ℚ) ^ 2) (by norm_num), Units.mk0 ((7 : ℚ) ^ 1) (by norm_num);
     Units.mk0 ((7 : ℚ) ^ 3) (by norm_num), Units.mk0 ((7 : ℚ) ^ 2) (by norm_num)]

/-- **Sharpness Counterexample 2 (Non-Symmetric Period Matrix)**: `Q = [[7², 7¹], [7³, 7²]]`
yields a valid Raynaud extension with nondegenerate monodromy (`det = 1`, `|Φ₇| = 1`), yet
fails `IsPolarizedPeriodPairing` with respect to the identity polarization `LinearMap.id`
because `b(e₀, e₁) ≠ b(e₁, e₀)`. -/
theorem nonsymmetricPeriodMatrix_sharpness :
    let v₇ := padicUnitsVal 7 (by decide)
    let U := splitMatrixUniformization v₇ Unit nonsymmetricSevenPeriodMatrix LinearMap.id 0
    IsRaynaudExtension v₇ U.ext ∧
      HasIntegralPeriodLift U ∧
      IsNondegenerateMonodromy (valPeriodPairing v₇ U) ∧
      Nat.card (raynaudComponentGroup U) = 1 ∧
      ¬ IsPolarizedPeriodPairing v₇ U := by
  have hp7 : Nat.Prime 7 := by decide
  let v₇ := padicUnitsVal 7 hp7
  let U := splitMatrixUniformization v₇ Unit nonsymmetricSevenPeriodMatrix LinearMap.id 0
  have hv7 : IsNormalizedDiscreteVal v₇ := isNormalizedDiscreteVal_padicUnitsVal 7 hp7
  have hExt : IsRaynaudExtension v₇ U.ext :=
    splitMatrixUniformization_isRaynaudExtension v₇ _ _ _
  have hLift : HasIntegralPeriodLift U :=
    splitMatrixUniformization_hasIntegralPeriodLift v₇ _ _ _
  have hmat : nonsymmetricSevenPeriodMatrix.map (fun q ↦ v₇ (Additive.ofMul q)) =
      !![(2 : ℤ), 1; 3, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.map_apply, nonsymmetricSevenPeriodMatrix, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one]
    · exact padicUnitsVal_prime_pow 7 hp7 2
    · exact padicUnitsVal_prime_pow 7 hp7 1
    · exact padicUnitsVal_prime_pow 7 hp7 3
    · exact padicUnitsVal_prime_pow 7 hp7 2
  have hpair : valPeriodPairing v₇ U = pairingOfMatrix !![(2 : ℤ), 1; 3, 2] := by
    rw [valPeriodPairing_splitMatrixUniformization, hmat]
  let b := Pi.basisFun ℤ (Fin 2)
  have hdet : (monodromyMatrix b b (valPeriodPairing v₇ U)).det = 1 := by
    rw [hpair, monodromyMatrix_pairingOfMatrix, Matrix.det_fin_two]; norm_num
  have hNondeg : IsNondegenerateMonodromy (valPeriodPairing v₇ U) :=
    (isNondegenerateMonodromy_iff_det_ne_zero b b _).mpr (by rw [hdet]; norm_num)
  have hcard1 : Nat.card (raynaudComponentGroup U) = 1 := by
    rw [natCard_raynaudComponentGroup_eq_det_natAbs hv7 b b U hExt hLift, hdet]; decide
  have hNotPol : ¬ IsPolarizedPeriodPairing v₇ U := by
    intro hPol
    have hsym : v₇ (U.periodPairing (b 0) (b 1)) = v₇ (U.periodPairing (b 1) (b 0)) :=
      congrArg v₇ (hPol.2.1 (b 0) (b 1))
    have hval01 : v₇ (U.periodPairing (b 0) (b 1)) = 3 := by
      change valPeriodPairing v₇ U (b 1) (b 0) = 3
      rw [hpair, pairingOfMatrix_apply]
      simp [b, Matrix.mulVec, dotProduct]
    have hval10 : v₇ (U.periodPairing (b 1) (b 0)) = 1 := by
      change valPeriodPairing v₇ U (b 0) (b 1) = 1
      rw [hpair, pairingOfMatrix_apply]
      simp [b, Matrix.mulVec, dotProduct]
    rw [hval01, hval10] at hsym
    omega
  exact ⟨hExt, hLift, hNondeg, hcard1, hNotPol⟩

/-- **Sharpness Counterexample 3 (Negated `p`-adic Map Fails Ultrametricity)**: although
`-padicUnitsVal 5` is a surjective homomorphism `Additive ℚˣ →+ ℤ`, it violates the ultrametric
inequality on `1/5 + 24/5 = 5` (`1 = min(1, 1) ≰ -1`), hence fails `IsNormalizedDiscreteVal`. -/
theorem neg_padicUnitsVal_five_not_normalizedDiscreteVal :
    ¬ IsNormalizedDiscreteVal (-padicUnitsVal 5 (by decide)) := by
  intro hv
  have hp5 : Nat.Prime 5 := by decide
  let a : ℚˣ := Units.mk0 ((1 : ℚ) / 5) (by norm_num)
  let b : ℚˣ := Units.mk0 ((24 : ℚ) / 5) (by norm_num)
  have hsum : (a : ℚ) + (b : ℚ) ≠ 0 := by change (1 : ℚ) / 5 + 24 / 5 ≠ 0; norm_num
  have hle := hv.2 a b hsum
  have h5 : padicValRat 5 (5 : ℚ) = 1 := by simpa using padicValRat.self hp5.one_lt
  have hva : padicValRat 5 (1 / 5 : ℚ) = -1 := by
    rw [one_div, @padicValRat.inv 5 ⟨hp5⟩ 5, h5]
  have hvb : padicValRat 5 (24 / 5 : ℚ) = -1 := by
    rw [div_eq_mul_inv, @padicValRat.mul 5 ⟨hp5⟩ 24 (5 : ℚ)⁻¹ (by norm_num) (by norm_num),
      @padicValRat.inv 5 ⟨hp5⟩ 5, h5,
      show (24 : ℚ) = ((24 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by omega : ¬ (5 : ℕ) ∣ 24)]
    simp
  have hvab : padicValRat 5 ((a : ℚ) + (b : ℚ)) = 1 := by
    have heq : (a : ℚ) + (b : ℚ) = (5 : ℚ) := by change (1 : ℚ) / 5 + 24 / 5 = 5; norm_num
    rw [heq]; exact h5
  change min (-padicValRat 5 (1 / 5 : ℚ)) (-padicValRat 5 (24 / 5 : ℚ)) ≤
    -padicValRat 5 ((a : ℚ) + (b : ℚ)) at hle
  rw [hva, hvb, hvab] at hle
  omega

end GroundRealizationsAndSharpness

end PaperLib.AlgebraicGeometry.AbelianVariety
