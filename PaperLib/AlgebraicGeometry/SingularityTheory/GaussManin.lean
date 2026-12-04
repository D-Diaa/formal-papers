/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Enumerative.GromovWitten.PotentialRing
public import PaperLib.AlgebraicGeometry.SingularityTheory.BrieskornLattice
public import TauCeti.RingTheory.Derivation.Localization

/-!
# Algebraic Gauss–Manin Connection and Brieskorn–Steenbrink Spectrum

On top of the algebraic de Rham complex and Brieskorn modules `H'(f) ⊆ H''(f)` from
`BrieskornLattice`, we construct the `k`-linear algebraic Gauss–Manin differential operator
`∇_{∂_t} : H'(f) → H''(f)` (`[df ∧ η] ↦ [dη]`), prove its uniqueness and connection Leibniz rules
over `Polynomial k` and `PowerSeries k`, establish the meromorphic localization isomorphism
`H'(f)[t⁻¹] ≃ H''(f)[t⁻¹]` and unique Laurent connection $\widetilde{\nabla}_{\partial_t}$ when
`f^N ∈ J_δ(f)`, and prove the regular-singularity inclusion `t H''(f) ⊆ H'(f)`, logarithmic
Gauss–Manin operator, and Brieskorn–Steenbrink spectral eigenvalue formula in the quasi-homogeneous
case.

## Main declarations

- `Brieskorn.laurentDeriv`
- `Brieskorn.gaussManin`, `Brieskorn.gaussManin_unique`, `Brieskorn.existsUnique_gaussManin`
- `Brieskorn.gaussManin_smul_polynomial`, `Brieskorn.gaussManin_smul_powerSeries`,
  `Brieskorn.gaussManin_smul_powerSeries_of_constantCoeff_eq_zero`
- `Brieskorn.pow_X_smul_mem_range_brieskornIncl`, `Brieskorn.brieskornInclLoc`,
  `Brieskorn.meromorphicGaussManin`, `Brieskorn.meromorphicGaussManin_smul`,
  `Brieskorn.existsUnique_meromorphicGaussManin`
- `Brieskorn.eulerContractPow`, `Brieskorn.smul_eq_dfWedge_eulerContractPow`,
  `Brieskorn.X_smul_mem_range_brieskornIncl`, `Brieskorn.logGaussManin`,
  `Brieskorn.mkLinearMap_logGaussManin`
- `Brieskorn.monomialTopForm`, `Brieskorn.spectralWeight`,
  `Brieskorn.logGaussManin_monomialTopForm`,
  `Brieskorn.logGaussManin_mvPolynomial_monomialTopForm`,
  `Brieskorn.logGaussManin_mvPowerSeries_monomialTopForm`
-/

@[expose] public section

open scoped BigOperators Brieskorn Polynomial
open CliffordAlgebra

namespace Brieskorn

/-! ### 1. Laurent Polynomial Derivation `d/dt` -/

section LaurentDeriv

variable {k : Type*} [CommRing k]

/-- The standard `k`-derivation `d/dt` on `Localization.Away (Polynomial.X : k[X])`. -/
noncomputable def laurentDeriv : Derivation k (Localization.Away (Polynomial.X : k[X]))
      (Localization.Away (Polynomial.X : k[X])) :=
  Derivation.extendOfIsLocalization (Submonoid.powers (Polynomial.X : k[X]))
    ((Algebra.linearMap k[X] (Localization.Away (Polynomial.X : k[X]))).compDer
      Polynomial.derivative')

/-- Definitional formula for `laurentDeriv`. -/
theorem laurentDeriv_def : (laurentDeriv (k := k)) =
      Derivation.extendOfIsLocalization (Submonoid.powers (Polynomial.X : k[X]))
        ((Algebra.linearMap k[X] (Localization.Away (Polynomial.X : k[X]))).compDer
          Polynomial.derivative') := rfl

/-- On polynomials `P : k[X]`, `laurentDeriv` agrees with `Polynomial.derivative P`. -/
@[simp, grind =] theorem laurentDeriv_algebraMap (P : k[X]) :
    laurentDeriv (algebraMap k[X] (Localization.Away (Polynomial.X : k[X])) P) =
      algebraMap k[X] (Localization.Away (Polynomial.X : k[X])) (Polynomial.derivative P) := by
  simp [laurentDeriv_def]

/-- Quotient rule for `laurentDeriv` on fractions `Localization.mk P s`. -/
theorem laurentDeriv_mk (P : k[X]) (s : Submonoid.powers (Polynomial.X : k[X])) :
    laurentDeriv (Localization.mk P s) =
      Localization.mk ((s : k[X]) * Polynomial.derivative P - P * Polynomial.derivative (s : k[X]))
        (s * s) := by
  let T := Localization.Away (Polynomial.X : k[X])
  have hmul : algebraMap k[X] T (s : k[X]) * Localization.mk P s = algebraMap k[X] T P := by
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul,
      ← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp⟩
  have hd := congrArg laurentDeriv hmul
  rw [Derivation.leibniz, laurentDeriv_algebraMap, laurentDeriv_algebraMap, smul_eq_mul,
    smul_eq_mul] at hd
  apply (IsLocalization.map_units T (s * s)).mul_left_cancel
  have hs1 : algebraMap k[X] T ((s * s : Submonoid.powers (Polynomial.X : k[X])) : k[X]) *
      laurentDeriv (Localization.mk P s) = algebraMap k[X] T (s : k[X]) *
        (algebraMap k[X] T (s : k[X]) * laurentDeriv (Localization.mk P s)) := by
    rw [Submonoid.coe_mul, map_mul, mul_assoc]
  have hs2 : algebraMap k[X] T ((s * s : Submonoid.powers (Polynomial.X : k[X])) : k[X]) *
      Localization.mk ((s : k[X]) * Polynomial.derivative P - P * Polynomial.derivative (s : k[X]))
        (s * s) = algebraMap k[X] T
        ((s : k[X]) * Polynomial.derivative P - P * Polynomial.derivative (s : k[X])) := by
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul,
      ← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp⟩
  rw [hs1, hs2, eq_sub_of_add_eq hd, mul_sub, ← mul_assoc, hmul, map_sub, map_mul, map_mul]

end LaurentDeriv

/-! ### 2. Algebraic Gauss–Manin Operator and Connection Leibniz Rules -/

section GaussManin

variable {k O : Type*} [CommRing k] [CommRing O] [Algebra k O] {n : ℕ}

private theorem deRhamDiffPow_mem_brieskornB_of_dfWedge_mem
    {δ : Fin (n + 1) → Derivation k O O} (hcomm : ∀ i j g, δ i (δ j g) = δ j (δ i g)) {f : O}
    (hreg : RingTheory.Sequence.IsWeaklyRegular O (List.ofFn fun i ↦ δ i f))
    {η : ⋀[O]^n (Fin (n + 1) → O)} (hη : dfWedge δ f n η ∈ brieskornB δ f) :
    deRhamDiffPow δ n η ∈ brieskornB δ f := by
  cases n with
  | zero =>
    rw [brieskornB_zero, Submodule.mem_bot] at hη ⊢
    have h0 : η = 0 := eq_zero_of_df_mul_eq_zero hreg (by simpa using congrArg Subtype.val hη)
    rw [h0, map_zero]
  | succ m =>
    rw [mem_brieskornB_succ_iff] at hη ⊢; obtain ⟨β, hβ⟩ := hη
    have hdiv : df δ f * (η - deRhamDiffPow δ m β).1 = 0 := by
      rw [Submodule.coe_sub, mul_sub, coe_deRhamDiffPow_apply, hβ, coe_dfWedge_apply, sub_self]
    obtain ⟨α, hα⟩ := exists_df_mul_eq_of_df_mul_eq_zero hreg (by omega) le_rfl hdiv
    refine ⟨-α, ?_⟩
    have hη_eq : η.1 = deRhamDiff δ β.1 + df δ f * α.1 := by
      have := congrArg (· + deRhamDiff δ β.1) hα
      simpa [Submodule.coe_sub, sub_add_cancel, add_comm] using this
    rw [Submodule.coe_neg, map_neg, mul_neg, coe_deRhamDiffPow_apply, hη_eq, map_add,
      deRhamDiff_deRhamDiff hcomm, zero_add,
      deRhamDiff_mul_of_mem_exteriorPower δ (df_mem_exteriorPower_one δ f), df_def,
      deRhamDiff_deRhamDiff hcomm, zero_mul, zero_add, pow_one, neg_one_smul]

/-- The `k`-linear map `(Ωⁿ ⧸ K_{n - 1}(f)) →ₗ[k] H''(f)` descending `d : Ωⁿ → Ω^{n + 1}`. -/
noncomputable def gaussManinOnQuot {δ : Fin (n + 1) → Derivation k O O}
    (hcomm : ∀ i j g, δ i (δ j g) = δ j (δ i g)) {f : O}
    (hreg : RingTheory.Sequence.IsWeaklyRegular O (List.ofFn fun i ↦ δ i f)) :
    (⋀[O]^n (Fin (n + 1) → O) ⧸ brieskornKernel δ f) →ₗ[k] BrieskornHDoublePrime δ f :=
  Submodule.liftQ (brieskornKernel δ f) ((mkHDoublePrime δ f).comp (deRhamDiffPow δ n))
    fun η hη ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, mkHDoublePrime_eq_zero_iff]
      have hB : dfWedge δ f n η ∈ brieskornB δ f := by
        rw [← mkHPrime_eq_zero_iff, ← brieskornHPrimeEquivQuotKernel_mk hreg,
          (Submodule.Quotient.mk_eq_zero _).mpr hη, map_zero]
      exact deRhamDiffPow_mem_brieskornB_of_dfWedge_mem hcomm hreg hB

/-- The `k`-linear algebraic Gauss–Manin operator `∇_{∂_t} : H'(f) →ₗ[k] H''(f)` sending
`[df ∧ η]` to `[dη]`. -/
noncomputable def gaussManin {δ : Fin (n + 1) → Derivation k O O}
    (hcomm : ∀ i j g, δ i (δ j g) = δ j (δ i g)) {f : O}
    (hreg : RingTheory.Sequence.IsWeaklyRegular O (List.ofFn fun i ↦ δ i f)) :
    BrieskornHPrime δ f →ₗ[k] BrieskornHDoublePrime δ f :=
  (gaussManinOnQuot hcomm hreg).comp
    ((brieskornHPrimeEquivQuotKernel hreg).symm.toLinearMap.restrictScalars k)

/-- Action of `gaussManin` on `mkHPrime δ f η`: `∇_{∂_t}([df ∧ η]) = [dη]`. -/
@[simp, grind =] theorem gaussManin_mkHPrime {δ : Fin (n + 1) → Derivation k O O}
    (hcomm : ∀ i j g, δ i (δ j g) = δ j (δ i g)) {f : O}
    (hreg : RingTheory.Sequence.IsWeaklyRegular O (List.ofFn fun i ↦ δ i f))
    (η : ⋀[O]^n (Fin (n + 1) → O)) :
    gaussManin hcomm hreg (mkHPrime δ f η) = mkHDoublePrime δ f (deRhamDiffPow δ n η) := by
  have heq : (brieskornHPrimeEquivQuotKernel hreg).symm (mkHPrime δ f η) =
      Submodule.Quotient.mk η := (brieskornHPrimeEquivQuotKernel hreg).symm_apply_eq.mpr
      (brieskornHPrimeEquivQuotKernel_mk hreg η).symm
  change gaussManinOnQuot hcomm hreg ((brieskornHPrimeEquivQuotKernel hreg).symm (mkHPrime δ f η)) =
    mkHDoublePrime δ f (deRhamDiffPow δ n η)
  rw [heq]; rfl

/-- Uniqueness of the `k`-linear Gauss–Manin operator `H'(f) →ₗ[k] H''(f)`. -/
theorem gaussManin_unique {δ : Fin (n + 1) → Derivation k O O}
    (hcomm : ∀ i j g, δ i (δ j g) = δ j (δ i g)) {f : O}
    (hreg : RingTheory.Sequence.IsWeaklyRegular O (List.ofFn fun i ↦ δ i f))
    (D : BrieskornHPrime δ f →ₗ[k] BrieskornHDoublePrime δ f)
    (hD : ∀ η : ⋀[O]^n (Fin (n + 1) → O), D (mkHPrime δ f η) =
      mkHDoublePrime δ f (deRhamDiffPow δ n η)) : D = gaussManin hcomm hreg := by
  ext u; obtain ⟨η, rfl⟩ := mkHPrime_surjective δ f u; rw [hD, gaussManin_mkHPrime]

/-- Existence and uniqueness of `∇_{∂_t} : H'(f) →ₗ[k] H''(f)` sending `[df ∧ η]` to `[dη]`. -/
theorem existsUnique_gaussManin {δ : Fin (n + 1) → Derivation k O O}
    (hcomm : ∀ i j g, δ i (δ j g) = δ j (δ i g)) {f : O}
    (hreg : RingTheory.Sequence.IsWeaklyRegular O (List.ofFn fun i ↦ δ i f)) :
    ∃! D : BrieskornHPrime δ f →ₗ[k] BrieskornHDoublePrime δ f, ∀ η : ⋀[O]^n (Fin (n + 1) → O),
        D (mkHPrime δ f η) = mkHDoublePrime δ f (deRhamDiffPow δ n η) :=
  ⟨gaussManin hcomm hreg, gaussManin_mkHPrime hcomm hreg, gaussManin_unique hcomm hreg⟩

/-- **Polynomial connection Leibniz rule** for `gaussManin`:
`∇_{∂_t}(P • u) = P' • ι(u) + P • ∇_{∂_t}(u)`. -/
theorem gaussManin_smul_polynomial {δ : Fin (n + 1) → Derivation k O O}
    (hcomm : ∀ i j g, δ i (δ j g) = δ j (δ i g)) {f : O}
    (hreg : RingTheory.Sequence.IsWeaklyRegular O (List.ofFn fun i ↦ δ i f))
    (P : k[X]) (u : BrieskornHPrime δ f) : gaussManin hcomm hreg (P • u) =
      Polynomial.derivative P • brieskornIncl δ f u + P • gaussManin hcomm hreg u := by
  obtain ⟨η, rfl⟩ := mkHPrime_surjective δ f u
  rw [poly_smul_mkHPrime, gaussManin_mkHPrime, gaussManin_mkHPrime, brieskornIncl_mkHPrime,
    poly_smul_mkHDoublePrime, poly_smul_mkHDoublePrime, ← map_add]
  refine congrArg (mkHDoublePrime δ f) (Subtype.ext ?_)
  rw [coe_deRhamDiffPow_apply, Submodule.coe_smul, deRhamDiff_smul,
    df_def δ (Polynomial.aeval f P), deRhamDiff_aeval, smul_mul_assoc, Submodule.coe_add,
    Submodule.coe_smul, Submodule.coe_smul, coe_dfWedge_apply, coe_deRhamDiffPow_apply]

end GaussManin

section GaussManinPowerSeries

variable {k : Type*} [CommRing k] {n : ℕ}

/-- **Formal power-series connection Leibniz rule** for `gaussManin` on
`MvPowerSeries (Fin (n + 1)) k`: `∇_{∂_t}(g • u) = g' • ι(u) + g • ∇_{∂_t}(u)`. -/
theorem gaussManin_smul_powerSeries {f : MvPowerSeries (Fin (n + 1)) k}
    [hf : Fact (PowerSeries.HasSubst f)] (hcomm : ∀ i j (h : MvPowerSeries (Fin (n + 1)) k),
      MvPowerSeries.pderiv i (MvPowerSeries.pderiv j h) =
        MvPowerSeries.pderiv j (MvPowerSeries.pderiv i h))
    (hreg : RingTheory.Sequence.IsWeaklyRegular (MvPowerSeries (Fin (n + 1)) k)
      (List.ofFn fun i ↦ MvPowerSeries.pderiv i f))
    (g : PowerSeries k) (u : BrieskornHPrime (fun i ↦ MvPowerSeries.pderiv i) f) :
    gaussManin hcomm hreg (g • u) =
      PowerSeries.derivative g • brieskornIncl (fun i ↦ MvPowerSeries.pderiv i) f u +
        g • gaussManin hcomm hreg u := by
  let δ : Fin (n + 1) → Derivation k (MvPowerSeries (Fin (n + 1)) k)
      (MvPowerSeries (Fin (n + 1)) k) := fun i ↦ MvPowerSeries.pderiv i
  obtain ⟨η, rfl⟩ := mkHPrime_surjective δ f u
  have h1 : gaussManin hcomm hreg (g • mkHPrime δ f η) =
      mkHDoublePrime δ f (deRhamDiffPow δ n (PowerSeries.subst f g • η)) := by
    rw [powerSeries_smul_mkHPrime, gaussManin_mkHPrime]
  have h2 : PowerSeries.derivative g • brieskornIncl δ f (mkHPrime δ f η) +
      g • gaussManin hcomm hreg (mkHPrime δ f η) = mkHDoublePrime δ f
        (PowerSeries.subst f (PowerSeries.derivative g) • dfWedge δ f n η +
          PowerSeries.subst f g • deRhamDiffPow δ n η) := by
    rw [brieskornIncl_mkHPrime, gaussManin_mkHPrime, powerSeries_smul_mkHDoublePrime,
      powerSeries_smul_mkHDoublePrime, map_add]
  rw [h1, h2]
  refine congrArg (mkHDoublePrime δ f) (Subtype.ext ?_)
  rw [coe_deRhamDiffPow_apply, Submodule.coe_smul, deRhamDiff_smul,
    df_def δ (PowerSeries.subst f g), deRhamDiff_subst hf.out, smul_mul_assoc, Submodule.coe_add,
    Submodule.coe_smul, Submodule.coe_smul, coe_dfWedge_apply, coe_deRhamDiffPow_apply]

/-- Specialization of `gaussManin_smul_powerSeries` when `MvPowerSeries.constantCoeff f = 0`. -/
theorem gaussManin_smul_powerSeries_of_constantCoeff_eq_zero {f : MvPowerSeries (Fin (n + 1)) k}
    (hf0 : MvPowerSeries.constantCoeff f = 0)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (MvPowerSeries (Fin (n + 1)) k)
      (List.ofFn fun i ↦ MvPowerSeries.pderiv i f))
    (g : PowerSeries k) (u : BrieskornHPrime (fun i ↦ MvPowerSeries.pderiv i) f) :
    let : Fact (PowerSeries.HasSubst f) := ⟨PowerSeries.HasSubst.of_constantCoeff_zero hf0⟩
    gaussManin (fun i j h ↦ PaperLib.MvPowerSeries.pderiv_comm i j h) hreg (g • u) =
      PowerSeries.derivative g • brieskornIncl (fun i ↦ MvPowerSeries.pderiv i) f u +
        g • gaussManin (fun i j h ↦ PaperLib.MvPowerSeries.pderiv_comm i j h) hreg u :=
  @gaussManin_smul_powerSeries k _ n f ⟨PowerSeries.HasSubst.of_constantCoeff_zero hf0⟩
    (fun i j h ↦ PaperLib.MvPowerSeries.pderiv_comm i j h) hreg g u

end GaussManinPowerSeries

/-! ### 3. Meromorphic Localization Extension -/

section MeromorphicGaussManin

variable {k O : Type*} [CommRing k] [CommRing O] [Algebra k O] {n : ℕ}

/-- If `f ^ N ∈ J_δ(f)`, then `(X ^ N) • v ∈ LinearMap.range (brieskornIncl δ f)` for every
`v ∈ H''(f)`. -/
theorem pow_X_smul_mem_range_brieskornIncl {δ : Fin (n + 1) → Derivation k O O} {f : O} {N : ℕ}
    (hN : f ^ N ∈ Ideal.span (Set.range fun i ↦ δ i f)) (v : BrieskornHDoublePrime δ f) :
    (Polynomial.X ^ N : k[X]) • v ∈ LinearMap.range (brieskornIncl δ f) := by
  obtain ⟨ω, rfl⟩ := mkHDoublePrime_surjective δ f v
  obtain ⟨h, rfl⟩ := (topFormEquiv (O := O) (n := n)).surjective ω
  rw [poly_smul_mkHDoublePrime, mem_range_brieskornIncl_iff]
  change (Polynomial.aeval f (Polynomial.X ^ N : k[X]) • topFormEquiv h) ∈
    LinearMap.range (dfWedge δ f n)
  rw [map_pow, Polynomial.aeval_X, ← map_smul, smul_eq_mul, ← map_topFormEquiv_jacobian δ f]
  exact ⟨f ^ N * h, Ideal.mul_mem_right h _ hN, rfl⟩

/-- When `f ^ N ∈ J_δ(f)`, `LocalizedModule.map (Submonoid.powers X) (brieskornIncl δ f)` is
bijective. -/
theorem brieskornIncl_localizedMap_bijective {δ : Fin (n + 1) → Derivation k O O} {f : O} {N : ℕ}
    (hN : f ^ N ∈ Ideal.span (Set.range fun i ↦ δ i f)) : Function.Bijective
      (LocalizedModule.map (Submonoid.powers (Polynomial.X : k[X])) (brieskornIncl δ f)) := by
  refine ⟨LocalizedModule.map_injective _ _ (brieskornIncl_injective δ f), fun y ↦ ?_⟩
  induction y using LocalizedModule.induction_on with
  | h v s =>
    obtain ⟨u, hu⟩ := pow_X_smul_mem_range_brieskornIncl hN v
    let sN : Submonoid.powers (Polynomial.X : k[X]) := ⟨Polynomial.X ^ N, ⟨N, rfl⟩⟩
    refine ⟨LocalizedModule.mk u (sN * s), ?_⟩
    rw [LocalizedModule.map_mk, hu]
    exact LocalizedModule.mk_cancel_common_left sN s v

/-- The `Localization.Away X`-linear isomorphism `H'(f)[X⁻¹] ≃ₗ H''(f)[X⁻¹]` induced by
`brieskornIncl δ f` when `f ^ N ∈ J_δ(f)`. -/
noncomputable def brieskornInclLoc {δ : Fin (n + 1) → Derivation k O O} {f : O} {N : ℕ}
    (hN : f ^ N ∈ Ideal.span (Set.range fun i ↦ δ i f)) :
    LocalizedModule (Submonoid.powers (Polynomial.X : k[X])) (BrieskornHPrime δ f) ≃ₗ[
      Localization.Away (Polynomial.X : k[X])]
      LocalizedModule (Submonoid.powers (Polynomial.X : k[X])) (BrieskornHDoublePrime δ f) :=
  LinearEquiv.ofBijective
    (LocalizedModule.map (Submonoid.powers (Polynomial.X : k[X])) (brieskornIncl δ f))
    (brieskornIncl_localizedMap_bijective hN)

/-- Action of `brieskornInclLoc hN` on fractions `LocalizedModule.mk u s`. -/
@[simp, grind =] theorem brieskornInclLoc_mk {δ : Fin (n + 1) → Derivation k O O} {f : O} {N : ℕ}
    (hN : f ^ N ∈ Ideal.span (Set.range fun i ↦ δ i f))
    (u : BrieskornHPrime δ f) (s : Submonoid.powers (Polynomial.X : k[X])) :
    brieskornInclLoc hN (LocalizedModule.mk u s) = LocalizedModule.mk (brieskornIncl δ f u) s :=
  LocalizedModule.map_mk _ _ _ _

private theorem quot_deriv_wd {M : Type*} [AddCommGroup M] [Module k[X] M]
    {c s₁ s₂ : k[X]} {a b g₁ g₂ : M} (hinc : (c * s₂) • a = (c * s₁) • b)
    (hgm : (c.derivative * s₂ + c * s₂.derivative) • a + (c * s₂) • g₁ =
      (c.derivative * s₁ + c * s₁.derivative) • b + (c * s₁) • g₂) :
    (c * c * (s₂ * s₂)) • (s₁ • g₁ - s₁.derivative • a) =
      (c * c * (s₁ * s₁)) • (s₂ • g₂ - s₂.derivative • b) := by
  have hm := congrArg ((c * s₁ * s₂) • ·) hgm
  simp only [smul_add, add_smul, ← mul_smul] at hm
  have hc1 : (c * s₁ * s₂ * (c.derivative * s₂)) • a =
      (c * s₁ * s₂ * (c.derivative * s₁)) • b := by
    have := congrArg ((c.derivative * s₁ * s₂) • ·) hinc
    rw [← mul_smul, ← mul_smul,
      show c.derivative * s₁ * s₂ * (c * s₂) = c * s₁ * s₂ * (c.derivative * s₂) by ring,
      show c.derivative * s₁ * s₂ * (c * s₁) = c * s₁ * s₂ * (c.derivative * s₁) by ring] at this
    exact this
  have ha : (c * c * (s₂ * s₂) * s₁.derivative) • a =
      (c * s₁ * s₂ * (c * s₁.derivative)) • b := by
    have := congrArg ((c * s₂ * s₁.derivative) • ·) hinc
    rw [← mul_smul, ← mul_smul,
      show c * s₂ * s₁.derivative * (c * s₂) = c * c * (s₂ * s₂) * s₁.derivative by ring,
      show c * s₂ * s₁.derivative * (c * s₁) = c * s₁ * s₂ * (c * s₁.derivative) by ring] at this
    exact this
  have hb : (c * c * (s₁ * s₁) * s₂.derivative) • b =
      (c * s₁ * s₂ * (c * s₂.derivative)) • a := by
    have := congrArg ((c * s₁ * s₂.derivative) • ·) hinc.symm
    rw [← mul_smul, ← mul_smul,
      show c * s₁ * s₂.derivative * (c * s₁) = c * c * (s₁ * s₁) * s₂.derivative by ring,
      show c * s₁ * s₂.derivative * (c * s₂) = c * s₁ * s₂ * (c * s₂.derivative) by ring] at this
    exact this
  have hg1 : c * c * (s₂ * s₂) * s₁ = c * s₁ * s₂ * (c * s₂) := by ring
  have hg2 : c * c * (s₁ * s₁) * s₂ = c * s₁ * s₂ * (c * s₁) := by ring
  rw [hc1, add_assoc, add_assoc] at hm
  have hcore := add_left_cancel hm
  simp only [smul_sub, ← mul_smul, hg1, hg2, ha, hb]
  rw [sub_eq_iff_eq_add, sub_add_eq_add_sub, eq_sub_iff_add_eq]
  simpa only [add_comm] using hcore

/-- Auxiliary `k`-linear meromorphic Gauss–Manin map out of `H'(f)[X⁻¹]`. -/
noncomputable def gaussManinLoc {δ : Fin (n + 1) → Derivation k O O}
    (hcomm : ∀ i j g, δ i (δ j g) = δ j (δ i g)) {f : O}
    (hreg : RingTheory.Sequence.IsWeaklyRegular O (List.ofFn fun i ↦ δ i f)) :
    LocalizedModule (Submonoid.powers (Polynomial.X : k[X])) (BrieskornHPrime δ f) →ₗ[k]
      LocalizedModule (Submonoid.powers (Polynomial.X : k[X])) (BrieskornHDoublePrime δ f) where
  toFun x := LocalizedModule.liftOn x
    (fun p ↦ LocalizedModule.mk ((p.2 : k[X]) • gaussManin hcomm hreg p.1 -
        Polynomial.derivative (p.2 : k[X]) • brieskornIncl δ f p.1) (p.2 * p.2)) (by
      rintro ⟨u₁, s₁⟩ ⟨u₂, s₂⟩ ⟨c, hc⟩
      dsimp only at hc ⊢
      rw [Submonoid.smul_def, Submonoid.smul_def, Submonoid.smul_def, Submonoid.smul_def,
        ← mul_smul, ← mul_smul] at hc
      have hgm := congrArg (gaussManin hcomm hreg) hc
      rw [gaussManin_smul_polynomial, gaussManin_smul_polynomial,
        Polynomial.derivative_mul, Polynomial.derivative_mul] at hgm
      have hinc := congrArg (brieskornIncl δ f) hc
      rw [map_smul, map_smul] at hinc
      rw [LocalizedModule.mk_eq]
      refine ⟨c * c, ?_⟩
      simp only [Submonoid.smul_def, Submonoid.coe_mul, ← mul_smul]
      exact quot_deriv_wd hinc hgm)
  map_add' x y := by
    induction x, y using LocalizedModule.induction_on₂ with
    | h u₁ u₂ s₁ s₂ =>
      let p₁ : k[X] := s₁
      let p₂ : k[X] := s₂
      simp only [LocalizedModule.mk_add_mk, LocalizedModule.liftOn_mk, map_add,
        Submonoid.smul_def, gaussManin_smul_polynomial, map_smul, Submonoid.coe_mul,
        Polynomial.derivative_mul]
      rw [LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul, smul_add, smul_sub, ← mul_smul]
      change (p₁ * p₁ * (p₂ * p₂) * (p₁ * p₂ * p₂.derivative)) • brieskornIncl δ f u₁ +
          (p₁ * p₁ * (p₂ * p₂) * ((p₁ * p₂) * p₂)) • gaussManin hcomm hreg u₁ +
          ((p₁ * p₁ * (p₂ * p₂) * (p₁ * p₂ * p₁.derivative)) • brieskornIncl δ f u₂ +
            (p₁ * p₁ * (p₂ * p₂) * ((p₁ * p₂) * p₁)) • gaussManin hcomm hreg u₂) -
          (((p₁ * p₁ * (p₂ * p₂) * ((p₁.derivative * p₂ + p₁ * p₂.derivative) * p₂)) •
              brieskornIncl δ f u₁ +
            (p₁ * p₁ * (p₂ * p₂) * ((p₁.derivative * p₂ + p₁ * p₂.derivative) * p₁)) •
              brieskornIncl δ f u₂)) =
        ((p₁ * p₂ * (p₁ * p₂) * (p₂ * p₂ * p₁)) • gaussManin hcomm hreg u₁ -
            (p₁ * p₂ * (p₁ * p₂) * (p₂ * p₂ * p₁.derivative)) • brieskornIncl δ f u₁) +
          ((p₁ * p₂ * (p₁ * p₂) * (p₁ * p₁ * p₂)) • gaussManin hcomm hreg u₂ -
            (p₁ * p₂ * (p₁ * p₂) * (p₁ * p₁ * p₂.derivative)) • brieskornIncl δ f u₂)
      have e1 : p₁ * p₁ * (p₂ * p₂) * ((p₁ * p₂) * p₂) =
          p₁ * p₂ * (p₁ * p₂) * (p₂ * p₂ * p₁) := by ring
      have e2 : p₁ * p₁ * (p₂ * p₂) * ((p₁ * p₂) * p₁) =
          p₁ * p₂ * (p₁ * p₂) * (p₁ * p₁ * p₂) := by ring
      have e3 : p₁ * p₁ * (p₂ * p₂) * (p₁ * p₂ * p₂.derivative) -
          p₁ * p₁ * (p₂ * p₂) * ((p₁.derivative * p₂ + p₁ * p₂.derivative) * p₂) =
          -(p₁ * p₂ * (p₁ * p₂) * (p₂ * p₂ * p₁.derivative)) := by ring
      have e4 : p₁ * p₁ * (p₂ * p₂) * (p₁ * p₂ * p₁.derivative) -
          p₁ * p₁ * (p₂ * p₂) * ((p₁.derivative * p₂ + p₁ * p₂.derivative) * p₁) =
          -(p₁ * p₂ * (p₁ * p₂) * (p₁ * p₁ * p₂.derivative)) := by ring
      have lhs_eq : (p₁ * p₁ * (p₂ * p₂) * (p₁ * p₂ * p₂.derivative)) • brieskornIncl δ f u₁ +
            (p₁ * p₁ * (p₂ * p₂) * ((p₁ * p₂) * p₂)) • gaussManin hcomm hreg u₁ +
            ((p₁ * p₁ * (p₂ * p₂) * (p₁ * p₂ * p₁.derivative)) • brieskornIncl δ f u₂ +
              (p₁ * p₁ * (p₂ * p₂) * ((p₁ * p₂) * p₁)) • gaussManin hcomm hreg u₂) -
            (((p₁ * p₁ * (p₂ * p₂) * ((p₁.derivative * p₂ + p₁ * p₂.derivative) * p₂)) •
                brieskornIncl δ f u₁ +
              (p₁ * p₁ * (p₂ * p₂) * ((p₁.derivative * p₂ + p₁ * p₂.derivative) * p₁)) •
                brieskornIncl δ f u₂)) =
          ((p₁ * p₁ * (p₂ * p₂) * ((p₁ * p₂) * p₂)) • gaussManin hcomm hreg u₁ +
              ((p₁ * p₁ * (p₂ * p₂) * (p₁ * p₂ * p₂.derivative) -
                p₁ * p₁ * (p₂ * p₂) * ((p₁.derivative * p₂ + p₁ * p₂.derivative) * p₂)) •
                  brieskornIncl δ f u₁)) +
            ((p₁ * p₁ * (p₂ * p₂) * ((p₁ * p₂) * p₁)) • gaussManin hcomm hreg u₂ +
              ((p₁ * p₁ * (p₂ * p₂) * (p₁ * p₂ * p₁.derivative) -
                p₁ * p₁ * (p₂ * p₂) * ((p₁.derivative * p₂ + p₁ * p₂.derivative) * p₁)) •
                  brieskornIncl δ f u₂)) := by
        simp only [sub_smul]; abel
      rw [lhs_eq, e1, e2, e3, e4, neg_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg]
  map_smul' c x := by
    induction x using LocalizedModule.induction_on with
    | h u s =>
      have hcs : c • LocalizedModule.mk u s = LocalizedModule.mk (c • u) s :=
        LocalizedModule.smul'_mk c u s
      have hgm_c : gaussManin hcomm hreg (c • u) = c • gaussManin hcomm hreg u :=
        map_smul (gaussManin hcomm hreg) c u
      have hinc_c : brieskornIncl δ f (c • u) = c • brieskornIncl δ f u := by
        rw [← IsScalarTower.algebraMap_smul k[X] c u, map_smul, IsScalarTower.algebraMap_smul]
      rw [RingHom.id_apply, hcs, LocalizedModule.liftOn_mk, LocalizedModule.liftOn_mk,
        hgm_c, hinc_c, smul_comm (s : k[X]) c,
        smul_comm (Polynomial.derivative (s : k[X])) c, ← smul_sub, LocalizedModule.smul'_mk]

/-- Action of `gaussManinLoc` on fractions `LocalizedModule.mk u s`. -/
theorem gaussManinLoc_mk {δ : Fin (n + 1) → Derivation k O O}
    (hcomm : ∀ i j g, δ i (δ j g) = δ j (δ i g)) {f : O}
    (hreg : RingTheory.Sequence.IsWeaklyRegular O (List.ofFn fun i ↦ δ i f))
    (u : BrieskornHPrime δ f) (s : Submonoid.powers (Polynomial.X : k[X])) :
    gaussManinLoc hcomm hreg (LocalizedModule.mk u s) = LocalizedModule.mk
        ((s : k[X]) • gaussManin hcomm hreg u -
          Polynomial.derivative (s : k[X]) • brieskornIncl δ f u) (s * s) := by
  simp only [gaussManinLoc, LinearMap.coe_mk, AddHom.coe_mk, LocalizedModule.liftOn_mk]

/-- The `k`-linear meromorphic Gauss–Manin connection on
`LocalizedModule (Submonoid.powers X) (BrieskornHDoublePrime δ f)` when `f ^ N ∈ J_δ(f)`. -/
noncomputable def meromorphicGaussManin {δ : Fin (n + 1) → Derivation k O O}
    (hcomm : ∀ i j g, δ i (δ j g) = δ j (δ i g)) {f : O}
    (hreg : RingTheory.Sequence.IsWeaklyRegular O (List.ofFn fun i ↦ δ i f)) {N : ℕ}
    (hN : f ^ N ∈ Ideal.span (Set.range fun i ↦ δ i f)) :
    LocalizedModule (Submonoid.powers (Polynomial.X : k[X])) (BrieskornHDoublePrime δ f) →ₗ[k]
      LocalizedModule (Submonoid.powers (Polynomial.X : k[X])) (BrieskornHDoublePrime δ f) :=
  (gaussManinLoc hcomm hreg).comp
    ((brieskornInclLoc hN).symm.toLinearMap.restrictScalars k)

/-- Action of `meromorphicGaussManin` on `LocalizedModule.mk (brieskornIncl δ f u) s`. -/
@[simp, grind =]
theorem meromorphicGaussManin_brieskornInclLoc_mk {δ : Fin (n + 1) → Derivation k O O}
    (hcomm : ∀ i j g, δ i (δ j g) = δ j (δ i g)) {f : O}
    (hreg : RingTheory.Sequence.IsWeaklyRegular O (List.ofFn fun i ↦ δ i f)) {N : ℕ}
    (hN : f ^ N ∈ Ideal.span (Set.range fun i ↦ δ i f))
    (u : BrieskornHPrime δ f) (s : Submonoid.powers (Polynomial.X : k[X])) :
    meromorphicGaussManin hcomm hreg hN (LocalizedModule.mk (brieskornIncl δ f u) s) =
      LocalizedModule.mk ((s : k[X]) • gaussManin hcomm hreg u -
          Polynomial.derivative (s : k[X]) • brieskornIncl δ f u) (s * s) := by
  have hsymm : (brieskornInclLoc hN).symm (LocalizedModule.mk (brieskornIncl δ f u) s) =
      LocalizedModule.mk u s :=
    (brieskornInclLoc hN).symm_apply_eq.mpr (brieskornInclLoc_mk hN u s).symm
  change gaussManinLoc hcomm hreg
    ((brieskornInclLoc hN).symm (LocalizedModule.mk (brieskornIncl δ f u) s)) = _
  rw [hsymm, gaussManinLoc_mk]

/-- Compatibility of `meromorphicGaussManin` with `gaussManin` on `H'(f)`. -/
@[grind =]
theorem meromorphicGaussManin_mkLinearMap_brieskornIncl {δ : Fin (n + 1) → Derivation k O O}
    (hcomm : ∀ i j g, δ i (δ j g) = δ j (δ i g)) {f : O}
    (hreg : RingTheory.Sequence.IsWeaklyRegular O (List.ofFn fun i ↦ δ i f)) {N : ℕ}
    (hN : f ^ N ∈ Ideal.span (Set.range fun i ↦ δ i f)) (u : BrieskornHPrime δ f) :
    meromorphicGaussManin hcomm hreg hN
        (LocalizedModule.mkLinearMap (Submonoid.powers (Polynomial.X : k[X])) _
          (brieskornIncl δ f u)) =
      LocalizedModule.mkLinearMap (Submonoid.powers (Polynomial.X : k[X])) _
        (gaussManin hcomm hreg u) := by
  rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.mkLinearMap_apply,
    meromorphicGaussManin_brieskornInclLoc_mk, Submonoid.coe_one, Polynomial.derivative_one,
    zero_smul, sub_zero, one_smul, one_mul]

/-- **Laurent connection Leibniz rule** for `meromorphicGaussManin` over
`Localization.Away (Polynomial.X : k[X])`. -/
theorem meromorphicGaussManin_smul {δ : Fin (n + 1) → Derivation k O O}
    (hcomm : ∀ i j g, δ i (δ j g) = δ j (δ i g)) {f : O}
    (hreg : RingTheory.Sequence.IsWeaklyRegular O (List.ofFn fun i ↦ δ i f)) {N : ℕ}
    (hN : f ^ N ∈ Ideal.span (Set.range fun i ↦ δ i f))
    (φ : Localization.Away (Polynomial.X : k[X]))
    (v : LocalizedModule (Submonoid.powers (Polynomial.X : k[X])) (BrieskornHDoublePrime δ f)) :
    meromorphicGaussManin hcomm hreg hN (φ • v) =
      laurentDeriv φ • v + φ • meromorphicGaussManin hcomm hreg hN v := by
  obtain ⟨x, rfl⟩ := (brieskornInclLoc hN).surjective v
  induction x using LocalizedModule.induction_on with
  | h u t =>
    induction φ using Localization.induction_on with
    | H ps =>
      rcases ps with ⟨P, s⟩
      let ps_pol : k[X] := s
      let pt_pol : k[X] := t
      rw [brieskornInclLoc_mk, LocalizedModule.mk_smul_mk, ← map_smul,
        meromorphicGaussManin_brieskornInclLoc_mk, meromorphicGaussManin_brieskornInclLoc_mk,
        laurentDeriv_mk, LocalizedModule.mk_smul_mk, LocalizedModule.mk_smul_mk,
        LocalizedModule.mk_add_mk, gaussManin_smul_polynomial, map_smul, Submonoid.coe_mul,
        Polynomial.derivative_mul, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul, add_mul, smul_add, smul_sub,
        add_smul, sub_smul, ← mul_smul]
      let a := brieskornIncl δ f u
      let g := gaussManin hcomm hreg u
      change
        ((ps_pol * ps_pol * pt_pol * (ps_pol * (pt_pol * pt_pol))) *
            (ps_pol * pt_pol * P.derivative)) • a +
          ((ps_pol * ps_pol * pt_pol * (ps_pol * (pt_pol * pt_pol))) * (ps_pol * pt_pol * P)) • g -
          (((ps_pol * ps_pol * pt_pol * (ps_pol * (pt_pol * pt_pol))) *
              (ps_pol.derivative * pt_pol * P)) • a +
            ((ps_pol * ps_pol * pt_pol * (ps_pol * (pt_pol * pt_pol))) *
              (ps_pol * pt_pol.derivative * P)) • a) = (((ps_pol * pt_pol * (ps_pol * pt_pol)) *
              (ps_pol * (pt_pol * pt_pol) * (ps_pol * P.derivative))) • a -
            ((ps_pol * pt_pol * (ps_pol * pt_pol)) *
              (ps_pol * (pt_pol * pt_pol) * (P * ps_pol.derivative))) • a) +
          (((ps_pol * pt_pol * (ps_pol * pt_pol)) *
              (ps_pol * ps_pol * pt_pol * (P * pt_pol))) • g -
            ((ps_pol * pt_pol * (ps_pol * pt_pol)) *
              (ps_pol * ps_pol * pt_pol * (P * pt_pol.derivative))) • a)
      have e1 : (ps_pol * ps_pol * pt_pol * (ps_pol * (pt_pol * pt_pol))) * (ps_pol * pt_pol * P) =
          (ps_pol * pt_pol * (ps_pol * pt_pol)) * (ps_pol * ps_pol * pt_pol * (P * pt_pol)) := by
        ring
      have e2 : (ps_pol * ps_pol * pt_pol * (ps_pol * (pt_pol * pt_pol))) *
            (ps_pol * pt_pol * P.derivative) = (ps_pol * pt_pol * (ps_pol * pt_pol)) *
            (ps_pol * (pt_pol * pt_pol) * (ps_pol * P.derivative)) := by ring
      have e3 : (ps_pol * ps_pol * pt_pol * (ps_pol * (pt_pol * pt_pol))) *
            (ps_pol.derivative * pt_pol * P) = (ps_pol * pt_pol * (ps_pol * pt_pol)) *
            (ps_pol * (pt_pol * pt_pol) * (P * ps_pol.derivative)) := by ring
      have e4 : (ps_pol * ps_pol * pt_pol * (ps_pol * (pt_pol * pt_pol))) *
            (ps_pol * pt_pol.derivative * P) = (ps_pol * pt_pol * (ps_pol * pt_pol)) *
            (ps_pol * ps_pol * pt_pol * (P * pt_pol.derivative)) := by ring
      rw [e1, e2, e3, e4]; abel

/-- Uniqueness of the meromorphic Gauss–Manin connection on `H''(f)[X⁻¹]`. -/
theorem meromorphicGaussManin_unique {δ : Fin (n + 1) → Derivation k O O}
    (hcomm : ∀ i j g, δ i (δ j g) = δ j (δ i g)) {f : O}
    (hreg : RingTheory.Sequence.IsWeaklyRegular O (List.ofFn fun i ↦ δ i f)) {N : ℕ}
    (hN : f ^ N ∈ Ideal.span (Set.range fun i ↦ δ i f))
    (D : LocalizedModule (Submonoid.powers (Polynomial.X : k[X])) (BrieskornHDoublePrime δ f) →ₗ[k]
      LocalizedModule (Submonoid.powers (Polynomial.X : k[X])) (BrieskornHDoublePrime δ f))
    (hcompat : ∀ u : BrieskornHPrime δ f,
      D (LocalizedModule.mkLinearMap (Submonoid.powers (Polynomial.X : k[X])) _
          (brieskornIncl δ f u)) =
        LocalizedModule.mkLinearMap (Submonoid.powers (Polynomial.X : k[X])) _
          (gaussManin hcomm hreg u)) (hleib : ∀ (φ : Localization.Away (Polynomial.X : k[X]))
      (v : LocalizedModule (Submonoid.powers (Polynomial.X : k[X])) (BrieskornHDoublePrime δ f)),
      D (φ • v) = laurentDeriv φ • v + φ • D v) : D = meromorphicGaussManin hcomm hreg hN := by
  ext v
  obtain ⟨x, rfl⟩ := (brieskornInclLoc hN).surjective v
  induction x using LocalizedModule.induction_on with
  | h u s =>
    rw [brieskornInclLoc_mk]
    let T := Localization.Away (Polynomial.X : k[X])
    have hsmul_eq : (s : k[X]) • D (LocalizedModule.mk (brieskornIncl δ f u) s) = (s : k[X]) •
          meromorphicGaussManin hcomm hreg hN (LocalizedModule.mk (brieskornIncl δ f u) s) := by
      have hunit : (algebraMap k[X] T (s : k[X])) • LocalizedModule.mk (brieskornIncl δ f u) s =
          LocalizedModule.mkLinearMap (Submonoid.powers (Polynomial.X : k[X])) _
            (brieskornIncl δ f u) := by
        rw [← Localization.mk_one_eq_algebraMap, LocalizedModule.mk_smul_mk, one_mul,
          LocalizedModule.mkLinearMap_apply, ← Submonoid.smul_def, LocalizedModule.mk_cancel]
      have hd1 := hleib (algebraMap k[X] T (s : k[X]))
        (LocalizedModule.mk (brieskornIncl δ f u) s)
      have hd2 := meromorphicGaussManin_smul hcomm hreg hN (algebraMap k[X] T (s : k[X]))
        (LocalizedModule.mk (brieskornIncl δ f u) s)
      rw [hunit, hcompat, IsScalarTower.algebraMap_smul T] at hd1
      rw [hunit, meromorphicGaussManin_mkLinearMap_brieskornIncl,
        IsScalarTower.algebraMap_smul T] at hd2
      exact add_left_cancel (hd1.symm.trans hd2)
    exact sub_eq_zero.mp (LocalizedModule.eq_zero_of_smul_eq_zero (s : k[X]) s.2 _
      (by rw [smul_sub, hsmul_eq, sub_self]))

/-- Existence and uniqueness of the meromorphic Gauss–Manin connection on `H''(f)[X⁻¹]`. -/
theorem existsUnique_meromorphicGaussManin {δ : Fin (n + 1) → Derivation k O O}
    (hcomm : ∀ i j g, δ i (δ j g) = δ j (δ i g)) {f : O}
    (hreg : RingTheory.Sequence.IsWeaklyRegular O (List.ofFn fun i ↦ δ i f)) {N : ℕ}
    (hN : f ^ N ∈ Ideal.span (Set.range fun i ↦ δ i f)) :
    ∃! D : LocalizedModule (Submonoid.powers (Polynomial.X : k[X]))
        (BrieskornHDoublePrime δ f) →ₗ[k]
      LocalizedModule (Submonoid.powers (Polynomial.X : k[X])) (BrieskornHDoublePrime δ f),
      (∀ u : BrieskornHPrime δ f,
        D (LocalizedModule.mkLinearMap (Submonoid.powers (Polynomial.X : k[X])) _
            (brieskornIncl δ f u)) =
          LocalizedModule.mkLinearMap (Submonoid.powers (Polynomial.X : k[X])) _
            (gaussManin hcomm hreg u)) ∧ (∀ (φ : Localization.Away (Polynomial.X : k[X]))
        (v : LocalizedModule (Submonoid.powers (Polynomial.X : k[X])) (BrieskornHDoublePrime δ f)),
        D (φ • v) = laurentDeriv φ • v + φ • D v) :=
  ⟨meromorphicGaussManin hcomm hreg hN,
    ⟨meromorphicGaussManin_mkLinearMap_brieskornIncl hcomm hreg hN,
      meromorphicGaussManin_smul hcomm hreg hN⟩,
    fun D ⟨hc, hl⟩ ↦ meromorphicGaussManin_unique hcomm hreg hN D hc hl⟩

end MeromorphicGaussManin

/-! ### 4. Quasi-Homogeneous Regular Singularity and Brieskorn–Steenbrink Spectrum -/

section QuasiHomogeneous

variable {k O : Type*} [CommRing k] [CommRing O] [Algebra k O] {n : ℕ}

/-- The `O`-linear Euler functional `φ_E(∑_i v_i dz_i) = ∑_i w_i z_i v_i`. -/
noncomputable def eulerFunctional (w : Fin (n + 1) → k) (z : Fin (n + 1) → O) :
    Module.Dual O (Fin (n + 1) → O) :=
  Fintype.linearCombination O fun i ↦ algebraMap k O (w i) * z i

/-- Definitional formula for `eulerFunctional w z`. -/
theorem eulerFunctional_def (w : Fin (n + 1) → k) (z : Fin (n + 1) → O) :
    eulerFunctional w z = Fintype.linearCombination O fun i ↦ algebraMap k O (w i) * z i := rfl

/-- Evaluation of `eulerFunctional w z` on a vector `v : Fin (n + 1) → O`. -/
@[simp, grind =] theorem eulerFunctional_apply (w : Fin (n + 1) → k) (z v : Fin (n + 1) → O) :
    eulerFunctional w z v = ∑ i : Fin (n + 1), v i * (algebraMap k O (w i) * z i) := by
  simp [eulerFunctional_def, Fintype.linearCombination_apply]

/-- Interior contraction `ι_E : ⋀[O]^(p + 1) →ₗ[O] ⋀[O]^p` by `eulerFunctional w z`. -/
noncomputable def eulerContractPow (w : Fin (n + 1) → k) (z : Fin (n + 1) → O) (p : ℕ) :
    ⋀[O]^(p + 1) (Fin (n + 1) → O) →ₗ[O] ⋀[O]^p (Fin (n + 1) → O) :=
  TauCeti.koszulDifferential (eulerFunctional w z) p

/-- Definitional formula for `eulerContractPow w z p`. -/
theorem eulerContractPow_def (w : Fin (n + 1) → k) (z : Fin (n + 1) → O) (p : ℕ) :
    eulerContractPow w z p = TauCeti.koszulDifferential (eulerFunctional w z) p := rfl

/-- Underlying exterior-algebra contraction of `eulerContractPow w z p ω`. -/
@[simp] theorem coe_eulerContractPow_apply (w : Fin (n + 1) → k) (z : Fin (n + 1) → O) (p : ℕ)
    (ω : ⋀[O]^(p + 1) (Fin (n + 1) → O)) :
    (eulerContractPow w z p ω : ExteriorAlgebra O (Fin (n + 1) → O)) =
      contractLeft (Q := (0 : QuadraticForm O (Fin (n + 1) → O))) (eulerFunctional w z) ω.1 := by
  rw [eulerContractPow_def, TauCeti.coe_koszulDifferential_apply]

/-- If `∑_i w_i z_i (δ_i f) = f`, then `f • ω = df ∧ ι_E(ω)` for every top form `ω ∈ Ω^{n + 1}`. -/
theorem smul_eq_dfWedge_eulerContractPow {δ : Fin (n + 1) → Derivation k O O}
    {w : Fin (n + 1) → k} {z : Fin (n + 1) → O} {f : O}
    (heuler : ∑ i : Fin (n + 1), algebraMap k O (w i) * z i * δ i f = f)
    (ω : ⋀[O]^(n + 1) (Fin (n + 1) → O)) : f • ω = dfWedge δ f n (eulerContractPow w z n ω) := by
  have htop : df δ f * ω.1 = 0 := by
    let y : ⋀[O]^(1 + (n + 1)) (Fin (n + 1) → O) :=
      ⟨df δ f * ω.1, SetLike.mul_mem_graded (df_mem_exteriorPower_one δ f) ω.2⟩
    have hy : y = 0 := by
      rcases subsingleton_or_nontrivial O with _ | _
      · exact (Module.subsingleton O _).elim y 0
      · exact exteriorPower.eq_zero_of_finrank_lt (1 + (n + 1))
          (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; omega) y
    exact congrArg Subtype.val hy
  have hc := congrArg
    (contractLeft (Q := (0 : QuadraticForm O (Fin (n + 1) → O))) (eulerFunctional w z)) htop
  rw [df_eq_ι, contractLeft_ι_mul, map_zero, sub_eq_zero] at hc
  have heval : eulerFunctional w z (fun i ↦ δ i f) = f := by
    rw [eulerFunctional_apply, show ∑ i : Fin (n + 1), δ i f * (algebraMap k O (w i) * z i) =
          ∑ i : Fin (n + 1), algebraMap k O (w i) * z i * δ i f from
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _, heuler]
  rw [heval] at hc
  exact Subtype.ext (by rw [Submodule.coe_smul, coe_dfWedge_apply, df_eq_ι,
    coe_eulerContractPow_apply, hc])

/-- Under the weighted Euler identity `∑_i w_i z_i (δ_i f) = f`, `f ∈ J_δ(f)`. -/
theorem mem_jacobian_of_euler {δ : Fin (n + 1) → Derivation k O O}
    {w : Fin (n + 1) → k} {z : Fin (n + 1) → O} {f : O}
    (heuler : ∑ i : Fin (n + 1), algebraMap k O (w i) * z i * δ i f = f) :
    f ∈ Ideal.span (Set.range fun i ↦ δ i f) := by
  have hmem : ∑ i : Fin (n + 1), algebraMap k O (w i) * z i * δ i f ∈
      Ideal.span (Set.range fun i ↦ δ i f) :=
    sum_mem fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  rwa [heuler] at hmem

/-- Under the weighted Euler identity, `X • [ω] = ι([df ∧ ι_E ω])`. -/
theorem X_smul_mkHDoublePrime_eq_brieskornIncl {δ : Fin (n + 1) → Derivation k O O}
    {w : Fin (n + 1) → k} {z : Fin (n + 1) → O} {f : O}
    (heuler : ∑ i : Fin (n + 1), algebraMap k O (w i) * z i * δ i f = f)
    (ω : ⋀[O]^(n + 1) (Fin (n + 1) → O)) : (Polynomial.X : k[X]) • mkHDoublePrime δ f ω =
      brieskornIncl δ f (mkHPrime δ f (eulerContractPow w z n ω)) := by
  rw [poly_smul_mkHDoublePrime, Polynomial.aeval_X, smul_eq_dfWedge_eulerContractPow heuler,
    brieskornIncl_mkHPrime]

/-- Under the weighted Euler identity, `X • v ∈ LinearMap.range (brieskornIncl δ f)` for all
`v ∈ H''(f)`. -/
theorem X_smul_mem_range_brieskornIncl {δ : Fin (n + 1) → Derivation k O O}
    {w : Fin (n + 1) → k} {z : Fin (n + 1) → O} {f : O}
    (heuler : ∑ i : Fin (n + 1), algebraMap k O (w i) * z i * δ i f = f)
    (v : BrieskornHDoublePrime δ f) :
    (Polynomial.X : k[X]) • v ∈ LinearMap.range (brieskornIncl δ f) := by
  simpa using pow_X_smul_mem_range_brieskornIncl (N := 1)
    (by simpa using mem_jacobian_of_euler heuler) v

/-- The `k`-linear map `H''(f) →ₗ[k] H'(f)` lifting `X • -` when `X H''(f) ⊆ H'(f)`. -/
noncomputable def mulXToHPrime {δ : Fin (n + 1) → Derivation k O O}
    {w : Fin (n + 1) → k} {z : Fin (n + 1) → O} {f : O}
    (heuler : ∑ i : Fin (n + 1), algebraMap k O (w i) * z i * δ i f = f) :
    BrieskornHDoublePrime δ f →ₗ[k] BrieskornHPrime δ f where
  toFun v := (LinearEquiv.ofInjective (brieskornIncl δ f) (brieskornIncl_injective δ f)).symm
    ⟨(Polynomial.X : k[X]) • v, X_smul_mem_range_brieskornIncl heuler v⟩
  map_add' v₁ v₂ := by
    let e := LinearEquiv.ofInjective (brieskornIncl δ f) (brieskornIncl_injective δ f)
    apply brieskornIncl_injective δ f
    have happ (v : BrieskornHDoublePrime δ f) (hv : (Polynomial.X : k[X]) • v ∈
        LinearMap.range (brieskornIncl δ f)) :
        brieskornIncl δ f (e.symm ⟨(Polynomial.X : k[X]) • v, hv⟩) = (Polynomial.X : k[X]) • v :=
      congrArg Subtype.val (e.apply_symm_apply ⟨(Polynomial.X : k[X]) • v, hv⟩)
    rw [map_add, happ, happ, happ, smul_add]
  map_smul' c v := by
    let e := LinearEquiv.ofInjective (brieskornIncl δ f) (brieskornIncl_injective δ f)
    apply brieskornIncl_injective δ f
    have happ (v' : BrieskornHDoublePrime δ f) (hv' : (Polynomial.X : k[X]) • v' ∈
        LinearMap.range (brieskornIncl δ f)) :
        brieskornIncl δ f (e.symm ⟨(Polynomial.X : k[X]) • v', hv'⟩) = (Polynomial.X : k[X]) • v' :=
      congrArg Subtype.val (e.apply_symm_apply ⟨(Polynomial.X : k[X]) • v', hv'⟩)
    have hc (u : BrieskornHPrime δ f) : brieskornIncl δ f (c • u) = c • brieskornIncl δ f u := by
      rw [← IsScalarTower.algebraMap_smul k[X] c u, map_smul, IsScalarTower.algebraMap_smul]
    rw [RingHom.id_apply, hc, happ, happ, smul_comm (Polynomial.X : k[X]) c]

/-- `brieskornIncl δ f (mulXToHPrime heuler v)` equals `X • v`. -/
@[simp, grind =] theorem brieskornIncl_mulXToHPrime {δ : Fin (n + 1) → Derivation k O O}
    {w : Fin (n + 1) → k} {z : Fin (n + 1) → O} {f : O}
    (heuler : ∑ i : Fin (n + 1), algebraMap k O (w i) * z i * δ i f = f)
    (v : BrieskornHDoublePrime δ f) :
    brieskornIncl δ f (mulXToHPrime heuler v) = (Polynomial.X : k[X]) • v :=
  congrArg Subtype.val ((LinearEquiv.ofInjective (brieskornIncl δ f)
    (brieskornIncl_injective δ f)).apply_symm_apply _)

/-- Action of `mulXToHPrime heuler` on `mkHDoublePrime δ f ω` via Euler contraction. -/
@[simp, grind =] theorem mulXToHPrime_mkHDoublePrime {δ : Fin (n + 1) → Derivation k O O}
    {w : Fin (n + 1) → k} {z : Fin (n + 1) → O} {f : O}
    (heuler : ∑ i : Fin (n + 1), algebraMap k O (w i) * z i * δ i f = f)
    (ω : ⋀[O]^(n + 1) (Fin (n + 1) → O)) :
    mulXToHPrime heuler (mkHDoublePrime δ f ω) = mkHPrime δ f (eulerContractPow w z n ω) :=
  brieskornIncl_injective δ f (by
    rw [brieskornIncl_mulXToHPrime, X_smul_mkHDoublePrime_eq_brieskornIncl heuler])

/-- The `k`-linear logarithmic Gauss–Manin operator `(t ∇_{∂_t}) : H''(f) →ₗ[k] H''(f)` defined by
`v ↦ ∇_{∂_t}(t • v) - v`. -/
noncomputable def logGaussManin {δ : Fin (n + 1) → Derivation k O O}
    (hcomm : ∀ i j g, δ i (δ j g) = δ j (δ i g)) {f : O}
    (hreg : RingTheory.Sequence.IsWeaklyRegular O (List.ofFn fun i ↦ δ i f))
    {w : Fin (n + 1) → k} {z : Fin (n + 1) → O}
    (heuler : ∑ i : Fin (n + 1), algebraMap k O (w i) * z i * δ i f = f) :
    BrieskornHDoublePrime δ f →ₗ[k] BrieskornHDoublePrime δ f :=
  (gaussManin hcomm hreg).comp (mulXToHPrime heuler) - LinearMap.id

/-- Definitional formula for `logGaussManin hcomm hreg heuler v`. -/
theorem logGaussManin_def {δ : Fin (n + 1) → Derivation k O O}
    (hcomm : ∀ i j g, δ i (δ j g) = δ j (δ i g)) {f : O}
    (hreg : RingTheory.Sequence.IsWeaklyRegular O (List.ofFn fun i ↦ δ i f))
    {w : Fin (n + 1) → k} {z : Fin (n + 1) → O}
    (heuler : ∑ i : Fin (n + 1), algebraMap k O (w i) * z i * δ i f = f)
    (v : BrieskornHDoublePrime δ f) :
    logGaussManin hcomm hreg heuler v = gaussManin hcomm hreg (mulXToHPrime heuler v) - v := rfl

/-- Explicit action of `logGaussManin` on `[ω] ∈ H''(f)`:
`(t ∇_{∂_t})([ω]) = [d(ι_E ω)] - [ω]`. -/
@[simp, grind =] theorem logGaussManin_mkHDoublePrime {δ : Fin (n + 1) → Derivation k O O}
    (hcomm : ∀ i j g, δ i (δ j g) = δ j (δ i g)) {f : O}
    (hreg : RingTheory.Sequence.IsWeaklyRegular O (List.ofFn fun i ↦ δ i f))
    {w : Fin (n + 1) → k} {z : Fin (n + 1) → O}
    (heuler : ∑ i : Fin (n + 1), algebraMap k O (w i) * z i * δ i f = f)
    (ω : ⋀[O]^(n + 1) (Fin (n + 1) → O)) :
    logGaussManin hcomm hreg heuler (mkHDoublePrime δ f ω) =
      mkHDoublePrime δ f (deRhamDiffPow δ n (eulerContractPow w z n ω)) -
        mkHDoublePrime δ f ω := by
  rw [logGaussManin_def, mulXToHPrime_mkHDoublePrime, gaussManin_mkHPrime]

/-- Under localization to `H''(f)[X⁻¹]`, `logGaussManin` agrees with `X • meromorphicGaussManin`. -/
theorem mkLinearMap_logGaussManin {δ : Fin (n + 1) → Derivation k O O}
    (hcomm : ∀ i j g, δ i (δ j g) = δ j (δ i g)) {f : O}
    (hreg : RingTheory.Sequence.IsWeaklyRegular O (List.ofFn fun i ↦ δ i f))
    {w : Fin (n + 1) → k} {z : Fin (n + 1) → O}
    (heuler : ∑ i : Fin (n + 1), algebraMap k O (w i) * z i * δ i f = f)
    (v : BrieskornHDoublePrime δ f) :
    LocalizedModule.mkLinearMap (Submonoid.powers (Polynomial.X : k[X])) _
        (logGaussManin hcomm hreg heuler v) = (Polynomial.X : k[X]) •
        meromorphicGaussManin hcomm hreg (N := 1) (by simpa using mem_jacobian_of_euler heuler)
          (LocalizedModule.mkLinearMap (Submonoid.powers (Polynomial.X : k[X])) _ v) := by
  let hN : f ^ 1 ∈ Ideal.span (Set.range fun i ↦ δ i f) := by
    simpa using mem_jacobian_of_euler heuler
  let loc := LocalizedModule.mkLinearMap (Submonoid.powers (Polynomial.X : k[X]))
    (BrieskornHDoublePrime δ f)
  let T := Localization.Away (Polynomial.X : k[X])
  have hl := meromorphicGaussManin_smul hcomm hreg hN (algebraMap k[X] T Polynomial.X) (loc v)
  rw [laurentDeriv_algebraMap, Polynomial.derivative_X, map_one, one_smul,
    IsScalarTower.algebraMap_smul T, IsScalarTower.algebraMap_smul T, ← map_smul,
    ← brieskornIncl_mulXToHPrime heuler v, meromorphicGaussManin_mkLinearMap_brieskornIncl] at hl
  have hsub : loc (gaussManin hcomm hreg (mulXToHPrime heuler v)) - loc v =
      (Polynomial.X : k[X]) • meromorphicGaussManin hcomm hreg hN (loc v) := sub_eq_of_eq_add' hl
  rw [logGaussManin_def, LinearMap.map_sub]
  exact hsub

/-- Monomial top form `ω_m = (∏_j z_j^{m_j}) • dz_0 ∧ ⋯ ∧ dz_n ∈ Ω^{n + 1}`. -/
noncomputable def monomialTopForm (z : Fin (n + 1) → O) (m : Fin (n + 1) → ℕ) :
    ⋀[O]^(n + 1) (Fin (n + 1) → O) :=
  (∏ j : Fin (n + 1), z j ^ m j) • volForm

/-- Definitional formula for `monomialTopForm z m`. -/
theorem monomialTopForm_def (z : Fin (n + 1) → O) (m : Fin (n + 1) → ℕ) :
    monomialTopForm z m = (∏ j : Fin (n + 1), z j ^ m j) • volForm := rfl

/-- Spectral weight `α(m) = ∑_i w_i (m_i + 1) ∈ k` of a multi-index `m : Fin (n + 1) → ℕ`. -/
def spectralWeight (w : Fin (n + 1) → k) (m : Fin (n + 1) → ℕ) : k :=
  ∑ i : Fin (n + 1), w i * ((m i : k) + 1)

/-- Definitional formula for `spectralWeight w m`. -/
theorem spectralWeight_def (w : Fin (n + 1) → k) (m : Fin (n + 1) → ℕ) :
    spectralWeight w m = ∑ i : Fin (n + 1), w i * ((m i : k) + 1) := rfl

private theorem pderiv_z_mul_monomial {δ : Fin (n + 1) → Derivation k O O} {z : Fin (n + 1) → O}
    (hz : ∀ i j, δ i (z j) = if j = i then 1 else 0) (m : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    δ i (z i * ∏ j : Fin (n + 1), z j ^ m j) =
      ((m i : O) + 1) * ∏ j : Fin (n + 1), z j ^ m j := by
  have hprod : z i * ∏ j : Fin (n + 1), z j ^ m j =
      z i ^ (m i + 1) * ∏ j ∈ Finset.univ.erase i, z j ^ m j := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ z j ^ m j) (Finset.mem_univ i),
      ← mul_assoc, pow_succ']
  have hrest : δ i (∏ j ∈ Finset.univ.erase i, z j ^ m j) = 0 :=
    Finset.prod_induction _ (fun a ↦ δ i a = 0)
      (fun a b ha hb ↦ by simp [Derivation.leibniz, ha, hb]) (by simp)
      fun j hj ↦ by simp [Derivation.leibniz_pow, hz i j, Finset.ne_of_mem_erase hj]
  rw [hprod, Derivation.leibniz, hrest, smul_zero, zero_add, Derivation.leibniz_pow, hz i i,
    ite_eq_left rfl, Nat.add_sub_cancel]
  simp only [smul_eq_mul, mul_one, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [mul_comm (∏ j ∈ Finset.univ.erase i, z j ^ m j), mul_assoc,
    Finset.mul_prod_erase Finset.univ (fun j ↦ z j ^ m j) (Finset.mem_univ i)]

/-- Key exterior identity `d(ι_E ω_m) = α(m) • ω_m` on `Ω^{n + 1}` for dual coordinate derivations
`δ_i(z_j) = δ_{ij}`. -/
theorem deRhamDiffPow_eulerContractPow_monomialTopForm {δ : Fin (n + 1) → Derivation k O O}
    {z : Fin (n + 1) → O} (hz : ∀ i j, δ i (z j) = if j = i then 1 else 0)
    (w : Fin (n + 1) → k) (m : Fin (n + 1) → ℕ) :
    deRhamDiffPow δ n (eulerContractPow w z n (monomialTopForm z m)) =
      spectralWeight w m • monomialTopForm z m := by
  have hfunc : eulerFunctional w z =
      ∑ i : Fin (n + 1), (algebraMap k O (w i) * z i) • (Pi.basisFun O (Fin (n + 1))).coord i := by
    ext v; simp [eulerFunctional_apply, Module.Basis.coord_apply, Pi.basisFun_repr, mul_comm]
  have hvol : contractLeft (Q := (0 : QuadraticForm O (Fin (n + 1) → O)))
      (eulerFunctional w z) (volForm : ⋀[O]^(n + 1) (Fin (n + 1) → O)).1 = ∑ i : Fin (n + 1),
        (algebraMap k O (w i) * z i *
          ((TauCeti.ExteriorAlgebra.basisEraseSign i Finset.univ : ℤ) : O)) •
          extBasis (Finset.univ.erase i) := by
    rw [coe_volForm, hfunc, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, extBasis_def,
      TauCeti.ExteriorAlgebra.contractLeft_coord_basis, ite_eq_left (Finset.mem_univ i),
      ← extBasis_def, Units.smul_def, ← Int.cast_smul_eq_zsmul O, smul_smul]
  have hcont : (eulerContractPow w z n (monomialTopForm z m) :
      ExteriorAlgebra O (Fin (n + 1) → O)) = ∑ i : Fin (n + 1),
        (algebraMap k O (w i) * (z i * ∏ j, z j ^ m j) *
          ((TauCeti.ExteriorAlgebra.basisEraseSign i Finset.univ : ℤ) : O)) •
          extBasis (Finset.univ.erase i) := by
    rw [monomialTopForm_def, map_smul, Submodule.coe_smul, coe_eulerContractPow_apply, hvol,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]; congr 1; ring
  apply Subtype.ext
  rw [coe_deRhamDiffPow_apply, hcont, map_sum]
  have hterm (i : Fin (n + 1)) :
      deRhamDiff δ ((algebraMap k O (w i) * (z i * ∏ j, z j ^ m j) *
          ((TauCeti.ExteriorAlgebra.basisEraseSign i Finset.univ : ℤ) : O)) •
          extBasis (Finset.univ.erase i)) =
      (algebraMap k O (w i) * ((m i : O) + 1) * ∏ j, z j ^ m j) • extBasis Finset.univ := by
    rw [deRhamDiff_smul_extBasis, Finset.sum_eq_single i]
    · let εO : O := ((TauCeti.ExteriorAlgebra.basisEraseSign i Finset.univ : ℤ) : O)
      have hε0 : δ i εO = 0 := Derivation.map_intCast (δ i) _
      have hder : δ i (algebraMap k O (w i) * (z i * ∏ j, z j ^ m j) * εO) =
          algebraMap k O (w i) * (((m i : O) + 1) * ∏ j, z j ^ m j) * εO := by
        rw [Derivation.leibniz, hε0, smul_zero, zero_add, smul_eq_mul,
          ← Algebra.smul_def (w i), Derivation.map_smul, pderiv_z_mul_monomial hz,
          Algebra.smul_def]
        ring
      have hdz : (dz i : ExteriorAlgebra O (Fin (n + 1) → O)) * extBasis (Finset.univ.erase i) =
          εO • extBasis Finset.univ := by
        rw [← extBasis_singleton, extBasis_def,
          TauCeti.ExteriorAlgebra.basis_singleton_mul_basis_erase _ i Finset.univ
            (Finset.mem_univ i), ← extBasis_def, Units.smul_def, ← Int.cast_smul_eq_zsmul O]
      have hε : εO * εO = 1 := by
        have hu := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : O))
          (Int.units_mul_self (TauCeti.ExteriorAlgebra.basisEraseSign i Finset.univ))
        rwa [Units.val_mul, Int.cast_mul, Units.val_one, Int.cast_one] at hu
      change (δ i (algebraMap k O (w i) * (z i * ∏ j, z j ^ m j) * εO)) •
          (dz i * extBasis (Finset.univ.erase i)) = _
      rw [hder, hdz, smul_smul]
      congr 1
      calc algebraMap k O (w i) * (((m i : O) + 1) * ∏ j, z j ^ m j) * εO * εO
          = algebraMap k O (w i) * ((m i : O) + 1) * (∏ j, z j ^ m j) * (εO * εO) := by ring
        _ = algebraMap k O (w i) * ((m i : O) + 1) * ∏ j, z j ^ m j := by rw [hε, mul_one]
    · intro j _ hji
      rw [dz_def, extBasis_def, ← Pi.basisFun_apply O (Fin (n + 1)) j,
        TauCeti.ExteriorAlgebra.ι_mul_basis,
        ite_eq_left (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩), smul_zero]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  simp_rw [hterm, ← Finset.sum_smul]
  rw [← IsScalarTower.algebraMap_smul O (spectralWeight w m) (monomialTopForm z m),
    Submodule.coe_smul, monomialTopForm_def, Submodule.coe_smul, coe_volForm, smul_smul,
    spectralWeight_def, map_sum]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_add, map_natCast, map_one]

/-- **Brieskorn–Steenbrink spectral eigenvalue formula** in general coordinate form:
`(t ∇_{∂_t})([ω_m]) = (α(m) - 1) • [ω_m]` in `H''(f)`. -/
theorem logGaussManin_monomialTopForm {δ : Fin (n + 1) → Derivation k O O}
    (hcomm : ∀ i j g, δ i (δ j g) = δ j (δ i g)) {f : O}
    (hreg : RingTheory.Sequence.IsWeaklyRegular O (List.ofFn fun i ↦ δ i f))
    {w : Fin (n + 1) → k} {z : Fin (n + 1) → O} (hz : ∀ i j, δ i (z j) = if j = i then 1 else 0)
    (heuler : ∑ i : Fin (n + 1), algebraMap k O (w i) * z i * δ i f = f) (m : Fin (n + 1) → ℕ) :
    logGaussManin hcomm hreg heuler (mkHDoublePrime δ f (monomialTopForm z m)) =
      (spectralWeight w m - 1) • mkHDoublePrime δ f (monomialTopForm z m) := by
  rw [logGaussManin_mkHDoublePrime, deRhamDiffPow_eulerContractPow_monomialTopForm hz,
    map_smul, sub_smul, one_smul]

/-- **Brieskorn–Steenbrink spectral formula** on `MvPolynomial (Fin (n + 1)) k`. -/
theorem logGaussManin_mvPolynomial_monomialTopForm {f : MvPolynomial (Fin (n + 1)) k}
    (hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin (n + 1)) k)
      (List.ofFn fun i ↦ MvPolynomial.pderiv i f)) {w : Fin (n + 1) → k}
    (heuler : ∑ i : Fin (n + 1),
      algebraMap k (MvPolynomial (Fin (n + 1)) k) (w i) * MvPolynomial.X i *
        MvPolynomial.pderiv i f = f) (m : Fin (n + 1) → ℕ) :
    logGaussManin (fun i j g ↦ MvPolynomial.pderiv_comm i j g) hreg heuler
        (mkHDoublePrime (fun i ↦ MvPolynomial.pderiv i) f (monomialTopForm MvPolynomial.X m)) =
      (spectralWeight w m - 1) •
        mkHDoublePrime (fun i ↦ MvPolynomial.pderiv i) f (monomialTopForm MvPolynomial.X m) :=
  logGaussManin_monomialTopForm (fun i j g ↦ MvPolynomial.pderiv_comm i j g) hreg
    (fun i j ↦ by simp [MvPolynomial.pderiv_X, Pi.single_apply, eq_comm]) heuler m

/-- **Brieskorn–Steenbrink spectral formula** on `MvPowerSeries (Fin (n + 1)) k`. -/
theorem logGaussManin_mvPowerSeries_monomialTopForm {f : MvPowerSeries (Fin (n + 1)) k}
    (hreg : RingTheory.Sequence.IsWeaklyRegular (MvPowerSeries (Fin (n + 1)) k)
      (List.ofFn fun i ↦ MvPowerSeries.pderiv i f)) {w : Fin (n + 1) → k}
    (heuler : ∑ i : Fin (n + 1),
      algebraMap k (MvPowerSeries (Fin (n + 1)) k) (w i) * MvPowerSeries.X i *
        MvPowerSeries.pderiv i f = f) (m : Fin (n + 1) → ℕ) :
    logGaussManin (fun i j g ↦ PaperLib.MvPowerSeries.pderiv_comm i j g) hreg heuler
        (mkHDoublePrime (fun i ↦ MvPowerSeries.pderiv i) f (monomialTopForm MvPowerSeries.X m)) =
      (spectralWeight w m - 1) •
        mkHDoublePrime (fun i ↦ MvPowerSeries.pderiv i) f (monomialTopForm MvPowerSeries.X m) :=
  logGaussManin_monomialTopForm (fun i j g ↦ PaperLib.MvPowerSeries.pderiv_comm i j g) hreg
    (fun i j ↦ by simp [MvPowerSeries.pderiv_X, Pi.single_apply, eq_comm]) heuler m

end QuasiHomogeneous

/-! ### 5. Nontrivial Quasi-Homogeneous Spectral Witness over `ℚ` -/

section Witness

/-- The Fermat cubic `z₀³ + z₁³ ∈ MvPolynomial (Fin 2) ℚ` satisfies the quasi-homogeneous Euler
identity with weights `(1/3, 1/3)`. -/
theorem cubicWitness_euler : ∑ i : Fin 2,
      algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (1 / 3) * MvPolynomial.X i *
        MvPolynomial.pderiv i cubicWitness = cubicWitness := by
  rw [Fin.sum_univ_two, cubicWitness_pderiv, cubicWitness_pderiv, cubicWitness_def]
  have h3 : algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (1 / 3) * 3 = 1 := by
    rw [← map_ofNat (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)) 3, ← map_mul]; norm_num
  calc
    algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (1 / 3) * MvPolynomial.X 0 *
          (3 * MvPolynomial.X 0 ^ 2) +
        algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (1 / 3) * MvPolynomial.X 1 *
          (3 * MvPolynomial.X 1 ^ 2)
      = (algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (1 / 3) * 3) * MvPolynomial.X 0 ^ 3 +
          (algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (1 / 3) * 3) * MvPolynomial.X 1 ^ 3 := by ring
    _ = MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 := by rw [h3, one_mul, one_mul]

/-- Concrete spectral eigenvalue evaluation on `[dz₀ ∧ dz₁]` for `z₀³ + z₁³`:
`(t ∇_{∂_t})([dz₀ ∧ dz₁]) = (-1/3) • [dz₀ ∧ dz₁]`. -/
theorem cubicWitness_logGaussManin_zero :
    logGaussManin (fun i j g ↦ MvPolynomial.pderiv_comm i j g)
      cubicWitness_isWeaklyRegular (w := fun _ ↦ (1 / 3 : ℚ)) cubicWitness_euler
      (mkHDoublePrime (fun i : Fin 2 ↦ MvPolynomial.pderiv i) cubicWitness
        (monomialTopForm MvPolynomial.X 0)) = (-1 / 3 : ℚ) •
        mkHDoublePrime (fun i : Fin 2 ↦ MvPolynomial.pderiv i) cubicWitness
          (monomialTopForm MvPolynomial.X 0) := by
  rw [logGaussManin_mvPolynomial_monomialTopForm]
  congr 1
  rw [spectralWeight_def, Fin.sum_univ_two]; norm_num

end Witness

end Brieskorn
