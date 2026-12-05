module

public import PaperLib.AlgebraicGeometry.PlaneCurveBranch.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.RingTheory.LaurentSeries.Puiseux.Basic
public import TauCeti.RingTheory.LaurentSeries.Puiseux.Valuation
public import TauCeti.RingTheory.LaurentSeries.Rescale
public import TauCeti.RingTheory.PowerSeries.Coordinate.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.RingTheory.LaurentSeries.Substitution.Basic
import TauCeti.RingTheory.PowerSeries.Hensel

/-!
# Puiseux Series Roots and Normalized Parametrizations of Plane Curve Branches

Normalized Puiseux series parametrizations of complex analytic plane curve branches in
`TauCeti.analyticGerms ℂ (0 : Fin 2 → ℂ)`, pairwise distinctness of the `n = I₀(x, δ)` conjugate
Puiseux roots in `TauCeti.puiseuxField ℂ`, and the associated `ℂ`-algebra embeddings.

## Main declarations

* `AlgebraicGeometry.rootOfUnityℂ` (`rootOfUnityℂ_def`),
  `AlgebraicGeometry.puiseuxRootsOfBranch` (`puiseuxRootsOfBranch_def`): cyclic `n`-th roots of
  unity and normalized Puiseux series roots `Fin n → TauCeti.puiseuxField ℂ` of a non-vertical
  plane curve branch `δ` with `n = δ.natInterMult (planeCoordGerm 0) > 0`.
* `AlgebraicGeometry.puiseuxRootsOfBranch_injective`: pairwise distinctness of the `n` conjugate
  Puiseux roots.
* `AlgebraicGeometry.puiseuxBranchAlgHom`,
  `AlgebraicGeometry.puiseuxBranchAlgHom_planeCoordGerm_zero`,
  `AlgebraicGeometry.puiseuxBranchAlgHom_planeCoordGerm_one`,
  `AlgebraicGeometry.addVal_puiseuxBranchAlgHom_eq`: `ℂ`-algebra embeddings into
  `TauCeti.puiseuxField ℂ` and the normalized valuation identity `v_x(Φ_r(f)) = I₀(f, δ) / n`.
-/

@[expose] public section
open Filter Function IsLocalRing TauCeti TauCeti.analyticGerms
open scoped TauCeti.AlgebraicGeometry
namespace AlgebraicGeometry
section PuiseuxRoots

private noncomputable abbrev PlaneGerm := analyticGerms ℂ (0 : Fin 2 → ℂ)

private noncomputable abbrev LineGerm := analyticGerms ℂ (0 : ℂ)

/-- Analytic germ representation of `planeCoordGerm i`. -/
theorem planeCoordGerm_eq_ofAnalyticAt (i : Fin 2) :
    planeCoordGerm i =
      ofAnalyticAt (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i).analyticAt 0) := by
  rw [planeCoordGerm_def, coordGerm_def]
  exact ofAnalyticAt_congr (.of_forall fun z ↦ by simp)

/-- Pullback of `planeCoordGerm i` along a pointed analytic curve `g`. -/
theorem pullback_planeCoordGerm_general {g : ℂ → Fin 2 → ℂ} (hg : AnalyticAt ℂ g 0)
    (hg0 : g 0 = 0) (i : Fin 2) :
    pullbackAlgHom g hg hg0 (planeCoordGerm i) =
      ofAnalyticAt (fun t : ℂ ↦ g t i)
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i).analyticAt (g 0)).comp
          hg) := by
  rw [planeCoordGerm_eq_ofAnalyticAt i, pullbackAlgHom_apply, pullback_ofAnalyticAt]
  exact ofAnalyticAt_congr (.of_forall fun _ ↦ rfl)

private lemma maximalIdeal_planeGerm_eq_span :
    IsLocalRing.maximalIdeal PlaneGerm = Ideal.span {planeCoordGerm 0, planeCoordGerm 1} := by
  have hspan := TauCeti.analyticGerms.maximalIdeal_eq_span_coordGerm
    (Pi.basisFun ℂ (Fin 2)) (0 : Fin 2 → ℂ)
  rw [hspan]
  congr 1
  ext φ
  simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨rfl⟩ | ⟨rfl⟩)
    · left; rfl
    · right; rfl
  · rintro (rfl | rfl)
    · left; rfl
    · right; rfl

/-- Every plane branch avoids at least one coordinate germ `x` or `y`. -/
theorem branch_coordX_or_coordY_notMem
    (δ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ))) :
    planeCoordGerm 0 ∉ δ.branchPrime ∨ planeCoordGerm 1 ∉ δ.branchPrime := by
  rw [← not_and_or]
  rintro ⟨hx0, hx1⟩
  have hle : IsLocalRing.maximalIdeal PlaneGerm ≤ δ.branchPrime := by
    rw [maximalIdeal_planeGerm_eq_span, Ideal.span_le]
    rintro z (rfl | rfl)
    · exact hx0
    · exact hx1
  exact δ.ker_ne_maximalIdeal (le_antisymm δ.branchPrime_le_maximalIdeal hle)

private lemma branch_param_coordX_ne_zero {δ : AnalyticBranch PlaneGerm}
    (hn : 0 < δ.natInterMult (planeCoordGerm 0)) :
    δ.param (planeCoordGerm 0) ≠ 0 := by
  intro h0
  rw [AnalyticBranch.natInterMult_def, AnalyticBranch.interMult_def, h0, map_zero,
    PowerSeries.order_zero, ENat.toNat_top] at hn
  exact Nat.not_lt_zero 0 hn

/-- Equivalence `0 < δ.natInterMult x ↔ δ.interMult x = n`. -/
theorem branch_interMult_coordX_eq
    {δ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ))}
    (hn : 0 < δ.natInterMult (planeCoordGerm 0)) :
    δ.interMult (planeCoordGerm 0) = (δ.natInterMult (planeCoordGerm 0) : ℕ∞) := by
  refine (δ.natCast_natInterMult ?_).symm
  rw [AnalyticBranch.mem_branchPrime_iff]
  exact branch_param_coordX_ne_zero hn

/-- Existence of unit factorization of `δ.param (planeCoordGerm 0)`. -/
theorem exists_branchCoordXUnit
    (δ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (hn : 0 < δ.natInterMult (planeCoordGerm 0)) :
    ∃ u : (analyticGerms ℂ (0 : ℂ))ˣ,
      δ.param (planeCoordGerm 0) = uniformizer (0 : ℂ) ^ δ.natInterMult (planeCoordGerm 0) * u := by
  obtain ⟨m, u, hfac, -⟩ := exists_eq_uniformizer_pow_mul_unit (branch_param_coordX_ne_zero hn)
  have hm : m = δ.natInterMult (planeCoordGerm 0) := by
    have hord : δ.interMult (planeCoordGerm 0) = (m : ℕ∞) := by
      rw [AnalyticBranch.interMult_def, hfac, map_mul, map_pow, taylorSeriesAlgHom_uniformizer,
        PowerSeries.order_mul, PowerSeries.order_X_pow,
        PowerSeries.order_zero_of_isUnit (u.isUnit.map _), add_zero]
    rw [branch_interMult_coordX_eq hn, Nat.cast_inj] at hord
    exact hord.symm
  exact ⟨u, hm ▸ hfac⟩

/-- Unit part of `δ.param (planeCoordGerm 0)` in `analyticGerms ℂ (0 : ℂ)`. -/
noncomputable def branchCoordXUnit
    (δ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (hn : 0 < δ.natInterMult (planeCoordGerm 0)) : (analyticGerms ℂ (0 : ℂ))ˣ :=
  (exists_branchCoordXUnit δ hn).choose

/-- Factorization `δ.param x = uniformizer ^ n * branchCoordXUnit δ hn`. -/
theorem branchCoordXUnit_spec
    (δ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (hn : 0 < δ.natInterMult (planeCoordGerm 0)) :
    δ.param (planeCoordGerm 0) =
      uniformizer (0 : ℂ) ^ δ.natInterMult (planeCoordGerm 0) * branchCoordXUnit δ hn :=
  (exists_branchCoordXUnit δ hn).choose_spec

/-- Existence of a formal `n`-th root of `branchCoordXUnit δ hn`. -/
theorem exists_branchUnitRoot
    (δ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (hn : 0 < δ.natInterMult (planeCoordGerm 0)) :
    ∃ v : PowerSeries ℂ,
      v ^ δ.natInterMult (planeCoordGerm 0) =
        taylorSeriesAlgHom (0 : ℂ) (branchCoordXUnit δ hn) :=
  PowerSeries.exists_pow_eq_of_isUnit (Nat.cast_ne_zero.mpr hn.ne')
    ((branchCoordXUnit δ hn).isUnit.map (taylorSeriesAlgHom (0 : ℂ)).toRingHom)

/-- Convergent `n`-th root of `branchCoordXUnit δ hn`. -/
noncomputable def branchUnitRoot
    (δ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (hn : 0 < δ.natInterMult (planeCoordGerm 0)) : PowerSeries ℂ :=
  (exists_branchUnitRoot δ hn).choose

/-- Power identity `(branchUnitRoot δ hn) ^ n = branchCoordXUnit δ hn`. -/
theorem branchUnitRoot_pow
    (δ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (hn : 0 < δ.natInterMult (planeCoordGerm 0)) :
    branchUnitRoot δ hn ^ δ.natInterMult (planeCoordGerm 0) =
      taylorSeriesAlgHom (0 : ℂ) (branchCoordXUnit δ hn) :=
  (exists_branchUnitRoot δ hn).choose_spec

private lemma isUnit_branchUnitRoot (δ : AnalyticBranch PlaneGerm)
    (hn : 0 < δ.natInterMult (planeCoordGerm 0)) :
    IsUnit (branchUnitRoot δ hn) := by
  have hpow : IsUnit (branchUnitRoot δ hn ^ δ.natInterMult (planeCoordGerm 0)) := by
    rw [branchUnitRoot_pow]
    exact (branchCoordXUnit δ hn).isUnit.map (taylorSeriesAlgHom (0 : ℂ)).toRingHom
  exact (isUnit_pow_iff hn.ne').mp hpow

/-- Formal coordinate normalizing `δ.param x` to `T^n`. -/
noncomputable def branchNormCoord
    (δ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (hn : 0 < δ.natInterMult (planeCoordGerm 0)) : TauCeti.FormalCoordinate ℂ where
  toPowerSeries := PowerSeries.X * branchUnitRoot δ hn
  constantCoeff_toPowerSeries := by simp
  isUnit_coeff_one := by
    have hc : PowerSeries.coeff 1 (PowerSeries.X * branchUnitRoot δ hn) =
        PowerSeries.constantCoeff (branchUnitRoot δ hn) := by
      simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
    rw [hc]
    exact PowerSeries.isUnit_iff_constantCoeff.mp (isUnit_branchUnitRoot δ hn)

private lemma branchNormCoord_pow_eq_taylor_coordX (δ : AnalyticBranch PlaneGerm)
    (hn : 0 < δ.natInterMult (planeCoordGerm 0)) :
    (branchNormCoord δ hn).toPowerSeries ^ δ.natInterMult (planeCoordGerm 0) =
      taylorSeriesAlgHom (0 : ℂ) (δ.param (planeCoordGerm 0)) := by
  dsimp [branchNormCoord]
  rw [mul_pow, branchUnitRoot_pow, branchCoordXUnit_spec δ hn, map_mul, map_pow,
    taylorSeriesAlgHom_uniformizer]

/-- Normalized `y`-power series of a non-vertical plane branch `δ`. -/
noncomputable def branchNormSeries
    (δ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (hn : 0 < δ.natInterMult (planeCoordGerm 0)) : PowerSeries ℂ :=
  (branchNormCoord δ hn)⁻¹.substAlgEquiv
    (taylorSeriesAlgHom (0 : ℂ) (δ.param (planeCoordGerm 1)))

/-- Standard `n`-th root of unity `exp(2π i r / n)` in `ℂ`. -/
noncomputable def rootOfUnityℂ (n : ℕ) (r : Fin n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / n) ^ (r : ℕ)

/-- Definitional unfolding of `rootOfUnityℂ`. -/
theorem rootOfUnityℂ_def (n : ℕ) (r : Fin n) :
    rootOfUnityℂ n r = Complex.exp (2 * Real.pi * Complex.I / n) ^ (r : ℕ) := rfl

/-- Identity `(rootOfUnityℂ n r) ^ n = 1` for `0 < n`. -/
theorem rootOfUnityℂ_pow_eq_one {n : ℕ} (hn : 0 < n) (r : Fin n) :
    rootOfUnityℂ n r ^ n = 1 := by
  dsimp [rootOfUnityℂ]
  rw [← pow_mul, mul_comm (r : ℕ) n, pow_mul,
    (Complex.isPrimitiveRoot_exp n hn.ne').pow_eq_one, one_pow]

/-- Non-vanishing of the standard `n`-th root of unity `rootOfUnityℂ n r`. -/
theorem rootOfUnityℂ_ne_zero {n : ℕ} (hn : 0 < n) (r : Fin n) :
    rootOfUnityℂ n r ≠ 0 := by
  intro h0
  have h1 := rootOfUnityℂ_pow_eq_one hn r
  rw [h0, zero_pow hn.ne'] at h1
  exact zero_ne_one h1

private lemma rootOfUnityℂ_pow_eq_one_iff {n : ℕ} (hn : 0 < n) (r : Fin n) (k : ℕ) :
    rootOfUnityℂ n r ^ k = 1 ↔ n ∣ r.1 * k := by
  dsimp [rootOfUnityℂ]
  rw [← pow_mul, (Complex.isPrimitiveRoot_exp n hn.ne').pow_eq_one_iff_dvd]

/-- The `n = δ.natInterMult (planeCoordGerm 0)` Puiseux series roots
`y^{(0)}, …, y^{(n-1)} ∈ TauCeti.puiseuxField ℂ` of a non-vertical analytic plane curve branch `δ`,
obtained by normalizing `x = t^n u(t)` to `τ^n` via an `n`-th root of `u(t)` and scaling `τ` by
the cyclic `n`-th roots of unity `exp(2πi r / n)`. -/
noncomputable def puiseuxRootsOfBranch
    (δ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (hn : 0 < δ.natInterMult (planeCoordGerm 0))
    (r : Fin (δ.natInterMult (planeCoordGerm 0))) :
    TauCeti.puiseuxField ℂ :=
  TauCeti.puiseuxField.levelEmbedding ℂ ⟨δ.natInterMult (planeCoordGerm 0), hn⟩
    (PowerSeries.rescale (rootOfUnityℂ (δ.natInterMult (planeCoordGerm 0)) r)
      (branchNormSeries δ hn) : LaurentSeries ℂ)

/-- Definitional unfolding of `puiseuxRootsOfBranch`. -/
theorem puiseuxRootsOfBranch_def (δ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (hn : 0 < δ.natInterMult (planeCoordGerm 0)) (r : Fin (δ.natInterMult (planeCoordGerm 0))) :
    puiseuxRootsOfBranch δ hn r =
      TauCeti.puiseuxField.levelEmbedding ℂ ⟨δ.natInterMult (planeCoordGerm 0), hn⟩
        (PowerSeries.rescale (rootOfUnityℂ (δ.natInterMult (planeCoordGerm 0)) r)
          (branchNormSeries δ hn) : LaurentSeries ℂ) := rfl

private lemma levelEmbedding_injective_ℂ (n : ℕ+) :
    Function.Injective (TauCeti.puiseuxField.levelEmbedding ℂ n) := by
  intro x y h
  have h' : ((TauCeti.puiseuxField.levelEmbedding ℂ n x : TauCeti.puiseuxField ℂ) :
      HahnSeries ℚ ℂ) =
      (TauCeti.puiseuxField.levelEmbedding ℂ n y : TauCeti.puiseuxField ℂ) := congrArg Subtype.val h
  rw [TauCeti.puiseuxField.coe_levelEmbedding, TauCeti.puiseuxField.coe_levelEmbedding] at h'
  exact _root_.LaurentSeries.ramifiedEmbedding_injective n h'

private lemma planeGerm_decomp_mod_maximalIdeal_pow :
    ∀ (N : ℕ) (f : PlaneGerm), ∃ (P : MvPolynomial (Fin 2) ℂ) (rem : PlaneGerm),
      rem ∈ IsLocalRing.maximalIdeal PlaneGerm ^ N ∧ f = MvPolynomial.aeval planeCoordGerm P + rem
  | 0, f => ⟨0, f, by simp, by simp⟩
  | N + 1, f => by
    let c := localEval PlaneGerm f
    have hmem : f - algebraMap ℂ PlaneGerm c ∈ IsLocalRing.maximalIdeal PlaneGerm := by
      rw [mem_maximalIdeal_iff_localEval_eq_zero, map_sub, localEval_algebraMap, sub_self]
    rw [TauCeti.analyticGerms.mem_maximalIdeal_iff] at hmem
    obtain ⟨q, hq, -⟩ := TauCeti.analyticGerms.exists_eq_sum_coordGerm_mul
      (Pi.basisFun ℂ (Fin 2)) hmem
    obtain ⟨P₀, r₀, hr₀, hq₀⟩ := planeGerm_decomp_mod_maximalIdeal_pow N (q 0)
    obtain ⟨P₁, r₁, hr₁, hq₁⟩ := planeGerm_decomp_mod_maximalIdeal_pow N (q 1)
    have hx (i : Fin 2) : planeCoordGerm i ∈ IsLocalRing.maximalIdeal PlaneGerm := by
      rw [TauCeti.analyticGerms.mem_maximalIdeal_iff, planeCoordGerm_def, eval_coordGerm]
    refine ⟨MvPolynomial.C c + MvPolynomial.X 0 * P₀ + MvPolynomial.X 1 * P₁,
      planeCoordGerm 0 * r₀ + planeCoordGerm 1 * r₁,
      pow_succ' (IsLocalRing.maximalIdeal PlaneGerm) N ▸
        Ideal.add_mem _ (Ideal.mul_mem_mul (hx 0) hr₀) (Ideal.mul_mem_mul (hx 1) hr₁), ?_⟩
    have hf :
        f = algebraMap ℂ PlaneGerm c + (planeCoordGerm 0 * q 0 + planeCoordGerm 1 * q 1) := by
      calc f = algebraMap ℂ PlaneGerm c + (f - algebraMap ℂ PlaneGerm c) :=
            (add_sub_cancel _ _).symm
        _ = algebraMap ℂ PlaneGerm c + ∑ i : Fin 2, planeCoordGerm i * q i := by rw [hq]; rfl
        _ = algebraMap ℂ PlaneGerm c + (planeCoordGerm 0 * q 0 + planeCoordGerm 1 * q 1) := by
            rw [Fin.sum_univ_two]
    rw [hf, hq₀, hq₁]
    simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]; ring

private lemma order_taylorSeries_mem_maximalIdeal_pow
    {ψ : PlaneGerm →ₐ[ℂ] LineGerm} {z : PlaneGerm} {N : ℕ}
    (hz : z ∈ IsLocalRing.maximalIdeal PlaneGerm ^ N) :
    (N : ℕ∞) ≤ PowerSeries.order (taylorSeriesAlgHom (0 : ℂ) (ψ z)) := by
  have hmax : ∀ w ∈ IsLocalRing.maximalIdeal PlaneGerm,
      PowerSeries.constantCoeff (taylorSeriesAlgHom (0 : ℂ) (ψ w)) = 0 := by
    intro w hw
    have hmem : ψ w ∈ IsLocalRing.maximalIdeal LineGerm :=
      mem_maximalIdeal_iff_localEval_eq_zero.2
        (by rw [localEval_map, ← mem_maximalIdeal_iff_localEval_eq_zero]; exact hw)
    obtain ⟨gw, hgw, hgw_eq⟩ := exists_ofAnalyticAt (ψ w)
    rw [← hgw_eq, TauCeti.analyticGerms.mem_maximalIdeal_iff, eval_ofAnalyticAt] at hmem
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← hgw_eq, taylorSeriesAlgHom_ofAnalyticAt,
      TauCeti.coeff_taylorSeries]
    simpa using hmem
  have hpow_le :
      (IsLocalRing.maximalIdeal PlaneGerm ^ N).map
        ((taylorSeriesAlgHom (0 : ℂ)).comp ψ).toRingHom ≤
      Ideal.span {PowerSeries.X} ^ N := by
    rw [Ideal.map_pow]
    refine Ideal.pow_right_mono ?_ N
    rw [Ideal.map_le_iff_le_comap]
    intro w hw
    rw [Ideal.mem_comap, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    exact hmax w hw
  have hmemX := hpow_le (Ideal.mem_map_of_mem _ hz)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmemX
  obtain ⟨w, hw⟩ := hmemX
  change taylorSeriesAlgHom (0 : ℂ) (ψ z) = PowerSeries.X ^ N * w at hw
  rw [hw, PowerSeries.order_mul, PowerSeries.order_X_pow]
  exact le_self_add

/-- Extensionality on `analyticGerms ℂ (0 : Fin 2 → ℂ)` determined by `x` and `y`. -/
theorem planeGerm_algHom_ext
    {ψ₁ ψ₂ : analyticGerms ℂ (0 : Fin 2 → ℂ) →ₐ[ℂ] analyticGerms ℂ (0 : ℂ)}
    (h0 : ψ₁ (planeCoordGerm 0) = ψ₂ (planeCoordGerm 0))
    (h1 : ψ₁ (planeCoordGerm 1) = ψ₂ (planeCoordGerm 1)) :
    ψ₁ = ψ₂ := by
  refine AlgHom.ext fun f ↦ taylorSeriesAlgHom_injective (0 : ℂ) ?_
  ext m
  obtain ⟨P, rem, hrem, rfl⟩ := planeGerm_decomp_mod_maximalIdeal_pow (m + 1) f
  have hP :
      ψ₁ (MvPolynomial.aeval planeCoordGerm P) = ψ₂ (MvPolynomial.aeval planeCoordGerm P) := by
    induction P using MvPolynomial.induction_on with
    | C a => simp [AlgHom.commutes]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.aeval_X, hp]
      congr 1; fin_cases i <;> assumption
  have hr₁ := PowerSeries.coeff_of_lt_order m
    (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m)
      (order_taylorSeries_mem_maximalIdeal_pow (ψ := ψ₁) hrem))
  have hr₂ := PowerSeries.coeff_of_lt_order m
    (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m)
      (order_taylorSeries_mem_maximalIdeal_pow (ψ := ψ₂) hrem))
  simp [map_add, hP, hr₁, hr₂]

private lemma subst_inv_toPowerSeries_self (φ : TauCeti.FormalCoordinate ℂ) :
    φ⁻¹.substAlgEquiv φ.toPowerSeries = PowerSeries.X := by
  rw [TauCeti.FormalCoordinate.substAlgEquiv_apply, ← TauCeti.FormalCoordinate.toPowerSeries_mul,
    mul_inv_cancel, TauCeti.FormalCoordinate.toPowerSeries_one]

private lemma not_rescale_branchNormSeries_eq_self (δ : AnalyticBranch PlaneGerm)
    (hn : 0 < δ.natInterMult (planeCoordGerm 0))
    {k : ℕ} (hk0 : 0 < k) (hkn : k < δ.natInterMult (planeCoordGerm 0)) :
    PowerSeries.rescale (rootOfUnityℂ (δ.natInterMult (planeCoordGerm 0)) ⟨k, hkn⟩)
      (branchNormSeries δ hn) ≠ branchNormSeries δ hn := by
  intro heq
  let n := δ.natInterMult (planeCoordGerm 0)
  have hcoeff_y : ∀ m : ℕ, ¬ (n ∣ k * m) → PowerSeries.coeff m (branchNormSeries δ hn) = 0 := by
    intro m hndvd
    have hcm := congrArg (PowerSeries.coeff m) heq
    rw [PowerSeries.coeff_rescale] at hcm
    have hne1 : rootOfUnityℂ n ⟨k, hkn⟩ ^ m ≠ 1 := by
      intro h1
      exact hndvd ((rootOfUnityℂ_pow_eq_one_iff hn ⟨k, hkn⟩ m).mp h1)
    by_contra hm0
    exact hne1 (mul_right_cancel₀ hm0 (hcm.trans (one_mul _).symm))
  let η : PlaneGerm →ₐ[ℂ] PowerSeries ℂ :=
    (branchNormCoord δ hn)⁻¹.substAlgEquiv.toAlgHom.comp ((taylorSeriesAlgHom (0 : ℂ)).comp δ.param)
  have hη_x : η (planeCoordGerm 0) = (PowerSeries.X ^ n : PowerSeries ℂ) := by
    change (branchNormCoord δ hn)⁻¹.substAlgEquiv
      (taylorSeriesAlgHom (0 : ℂ) (δ.param (planeCoordGerm 0))) =
      (PowerSeries.X ^ n : PowerSeries ℂ)
    rw [← branchNormCoord_pow_eq_taylor_coordX δ hn,
      map_pow (branchNormCoord δ hn)⁻¹.substAlgEquiv, subst_inv_toPowerSeries_self]
  have hη_y : η (planeCoordGerm 1) = branchNormSeries δ hn := rfl
  have hη_coeff : ∀ (f : PlaneGerm) (m : ℕ), ¬ (n ∣ k * m) → PowerSeries.coeff m (η f) = 0 := by
    intro f m hndvd
    obtain ⟨P, rem, hrem, rfl⟩ := planeGerm_decomp_mod_maximalIdeal_pow (m + 1) f
    rw [map_add, map_add]
    have hP : PowerSeries.coeff m (η (MvPolynomial.aeval planeCoordGerm P)) = 0 := by
      have haev : η (MvPolynomial.aeval planeCoordGerm P) =
          MvPolynomial.aeval ![PowerSeries.X ^ n, branchNormSeries δ hn] P := by
        induction P using MvPolynomial.induction_on with
        | C a => simp [AlgHom.commutes]
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p i hp =>
          simp only [map_mul, MvPolynomial.aeval_X, hp]
          congr 1
          fin_cases i
          · exact hη_x
          · exact hη_y
      rw [haev]
      clear rem hrem haev
      induction P using MvPolynomial.induction_on generalizing m with
      | C a =>
        rw [MvPolynomial.aeval_C, PowerSeries.algebraMap_eq, PowerSeries.coeff_C]
        split_ifs with hm0
        · subst hm0; exact (hndvd (dvd_zero n)).elim
        · rfl
      | add p q hp hq => rw [map_add, map_add, hp m hndvd, hq m hndvd, add_zero]
      | mul_X p i hp =>
        rw [map_mul, MvPolynomial.aeval_X, PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun uv huv ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
        fin_cases i
        · dsimp
          rw [PowerSeries.coeff_X_pow]
          split_ifs with hv
          · have h1 : ¬ (n ∣ k * uv.1) := by
              intro hd
              apply hndvd
              rw [← huv, hv, mul_add]
              exact dvd_add hd (dvd_mul_of_dvd_right (dvd_refl n) k)
            rw [hp uv.1 h1, zero_mul]
          · rw [mul_zero]
        · dsimp
          by_cases h1 : n ∣ k * uv.1
          · have h2 : ¬ (n ∣ k * uv.2) := by
              intro hd
              apply hndvd
              rw [← huv, mul_add]
              exact dvd_add h1 hd
            rw [hcoeff_y uv.2 h2, mul_zero]
          · rw [hp uv.1 h1, zero_mul]
    have hr : PowerSeries.coeff m (η rem) = 0 := by
      have hmax : ∀ z ∈ IsLocalRing.maximalIdeal PlaneGerm,
          PowerSeries.constantCoeff (η z) = 0 := by
        intro z hz
        rw [mem_maximalIdeal_iff_localEval_eq_zero] at hz
        have hloc : IsLocalHom η.toRingHom := isLocalHom_of_localEval η
        have hmem : η z ∈ IsLocalRing.maximalIdeal (PowerSeries ℂ) :=
          (IsLocalRing.mem_maximalIdeal _).2 fun hu ↦
            (IsLocalRing.mem_maximalIdeal _).1
              ((mem_maximalIdeal_iff_localEval_eq_zero).2 hz)
              (isUnit_of_map_unit η.toRingHom _ hu)
        rwa [← PowerSeries.ker_coeff_eq_max_ideal, RingHom.mem_ker] at hmem
      have hpow_le : (IsLocalRing.maximalIdeal PlaneGerm ^ (m + 1)).map η.toRingHom ≤
          Ideal.span {PowerSeries.X} ^ (m + 1) := by
        rw [Ideal.map_pow]
        refine Ideal.pow_right_mono ?_ (m + 1)
        rw [Ideal.map_le_iff_le_comap]
        intro z hz
        rw [Ideal.mem_comap, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
        exact hmax z hz
      obtain ⟨w, hw⟩ := (Ideal.mem_span_singleton.mp
        (Ideal.span_singleton_pow (R := PowerSeries ℂ) PowerSeries.X (m + 1) ▸
          hpow_le (Ideal.mem_map_of_mem _ hrem)))
      change η rem = PowerSeries.X ^ (m + 1) * w at hw
      rw [hw, PowerSeries.coeff_X_pow_mul']
      simp
    rw [hP, hr, add_zero]
  obtain ⟨c, hc⟩ := δ.exists_uniformizer_pow_le_range
  have hdvd_shift : ∀ m : ℕ, n ∣ k * (c + m) := by
    intro m
    obtain ⟨fm, hfm⟩ := hc (uniformizer (0 : ℂ) ^ m)
    change δ.param fm = uniformizer (0 : ℂ) ^ c * uniformizer (0 : ℂ) ^ m at hfm
    rw [← pow_add] at hfm
    have hη_fm : η fm = (branchNormCoord δ hn)⁻¹.toPowerSeries ^ (c + m) := by
      change (branchNormCoord δ hn)⁻¹.substAlgEquiv (taylorSeriesAlgHom (0 : ℂ) (δ.param fm)) = _
      rw [hfm, map_pow, taylorSeriesAlgHom_uniformizer,
        map_pow (branchNormCoord δ hn)⁻¹.substAlgEquiv, TauCeti.FormalCoordinate.substAlgEquiv_X]
    have hne_fm : η fm ≠ 0 := by
      rw [hη_fm]; exact pow_ne_zero _ (TauCeti.FormalCoordinate.toPowerSeries_ne_zero _)
    have hord_fm : PowerSeries.order (η fm) = (c + m : ℕ) := by
      rw [hη_fm, PowerSeries.order_pow,
        TauCeti.FormalCoordinate.order_toPowerSeries (branchNormCoord δ hn)⁻¹]
      simp
    have hcm_ne : PowerSeries.coeff (c + m) (η fm) ≠ 0 := by
      have hco := PowerSeries.coeff_order hne_fm
      rwa [hord_fm, ENat.toNat_natCast] at hco
    by_contra hnd
    exact hcm_ne (hη_coeff fm (c + m) hnd)
  have hdvdk : n ∣ k := by
    have hsub : k * (c + 1) - k * c = k := by rw [mul_add, mul_one, Nat.add_sub_cancel_left]
    rw [← hsub]
    exact Nat.dvd_sub (hdvd_shift 1) (hdvd_shift 0)
  exact Nat.not_lt.mpr (Nat.le_of_dvd hk0 hdvdk) hkn

/-- Pairwise distinctness of the `n = δ.natInterMult (planeCoordGerm 0)` Puiseux roots of a
non-vertical plane branch `δ`. -/
theorem puiseuxRootsOfBranch_injective
    (δ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (hn : 0 < δ.natInterMult (planeCoordGerm 0)) :
    Function.Injective (puiseuxRootsOfBranch δ hn) := by
  intro r₁ r₂ heq
  let n := δ.natInterMult (planeCoordGerm 0)
  have h1 :
      (PowerSeries.rescale (rootOfUnityℂ n r₁) (branchNormSeries δ hn) : LaurentSeries ℂ) =
      (PowerSeries.rescale (rootOfUnityℂ n r₂) (branchNormSeries δ hn) : LaurentSeries ℂ) :=
    levelEmbedding_injective_ℂ ⟨n, hn⟩ heq
  have h2 :
      PowerSeries.rescale (rootOfUnityℂ n r₁) (branchNormSeries δ hn) =
      PowerSeries.rescale (rootOfUnityℂ n r₂) (branchNormSeries δ hn) :=
    HahnSeries.ofPowerSeries_injective h1
  by_contra hne
  have hne_val : r₁.1 ≠ r₂.1 := fun h ↦ hne (Fin.ext h)
  let k := (r₁.1 + (n - r₂.1)) % n
  have hk_lt : k < n := Nat.mod_lt _ hn
  have hk_pos : 0 < k := by
    rw [Nat.pos_iff_ne_zero]
    intro hk0
    have hdvd : n ∣ r₁.1 + (n - r₂.1) := Nat.dvd_of_mod_eq_zero hk0
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have hlt2 : r₁.1 + (n - r₂.1) < n := by omega
      have hpos2 : 0 < r₁.1 + (n - r₂.1) := by omega
      exact Nat.not_lt.mpr (Nat.le_of_dvd hpos2 hdvd) hlt2
    · have hsub : r₁.1 + (n - r₂.1) = n + (r₁.1 - r₂.1) := by omega
      rw [hsub, Nat.dvd_add_self_left] at hdvd
      exact Nat.not_lt.mpr (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have hpow_mod : ∀ a : ℕ,
      Complex.exp (2 * Real.pi * Complex.I / n) ^ (a % n) =
        Complex.exp (2 * Real.pi * Complex.I / n) ^ a := by
    intro a
    conv_rhs => rw [← Nat.mod_add_div a n, pow_add, pow_mul,
      (Complex.isPrimitiveRoot_exp n hn.ne').pow_eq_one, one_pow, mul_one]
  have hshift :
      PowerSeries.rescale (rootOfUnityℂ n ⟨k, hk_lt⟩) (branchNormSeries δ hn) =
        branchNormSeries δ hn := by
    ext m
    have hm := congrArg (PowerSeries.coeff m) h2
    simp only [PowerSeries.coeff_rescale] at hm ⊢
    have hmul := congrArg
      (fun z : ℂ ↦ rootOfUnityℂ n ⟨(n - r₂.1) % n, Nat.mod_lt _ hn⟩ ^ m * z) hm
    have hω :
        rootOfUnityℂ n ⟨(n - r₂.1) % n, Nat.mod_lt _ hn⟩ * rootOfUnityℂ n r₂ = 1 := by
      dsimp [rootOfUnityℂ]
      rw [hpow_mod (n - r₂.1), ← pow_add, Nat.sub_add_cancel r₂.2.le,
        (Complex.isPrimitiveRoot_exp n hn.ne').pow_eq_one]
    have hωL :
        rootOfUnityℂ n ⟨(n - r₂.1) % n, Nat.mod_lt _ hn⟩ * rootOfUnityℂ n r₁ =
          rootOfUnityℂ n ⟨k, hk_lt⟩ := by
      dsimp [rootOfUnityℂ, k]
      rw [hpow_mod (n - r₂.1), hpow_mod (r₁.1 + (n - r₂.1)), ← pow_add,
        add_comm (n - r₂.1) r₁.1]
    calc rootOfUnityℂ n ⟨k, hk_lt⟩ ^ m * PowerSeries.coeff m (branchNormSeries δ hn)
        = (rootOfUnityℂ n ⟨(n - r₂.1) % n, Nat.mod_lt _ hn⟩ ^ m * rootOfUnityℂ n r₁ ^ m) *
            PowerSeries.coeff m (branchNormSeries δ hn) := by
          rw [← mul_pow, hωL]
      _ = rootOfUnityℂ n ⟨(n - r₂.1) % n, Nat.mod_lt _ hn⟩ ^ m *
            (rootOfUnityℂ n r₁ ^ m * PowerSeries.coeff m (branchNormSeries δ hn)) := by
          ring
      _ = rootOfUnityℂ n ⟨(n - r₂.1) % n, Nat.mod_lt _ hn⟩ ^ m *
            (rootOfUnityℂ n r₂ ^ m * PowerSeries.coeff m (branchNormSeries δ hn)) := hmul
      _ = (rootOfUnityℂ n ⟨(n - r₂.1) % n, Nat.mod_lt _ hn⟩ * rootOfUnityℂ n r₂) ^ m *
            PowerSeries.coeff m (branchNormSeries δ hn) := by
          rw [mul_pow]; ring
      _ = PowerSeries.coeff m (branchNormSeries δ hn) := by
          rw [hω, one_pow, one_mul]
  exact not_rescale_branchNormSeries_eq_self δ hn hk_pos hk_lt hshift

/-- The `r`-th Puiseux `ℂ`-algebra homomorphism
`analyticGerms ℂ (0 : Fin 2 → ℂ) →ₐ[ℂ] TauCeti.puiseuxField ℂ` sending `x ↦ t` and
`y ↦ puiseuxRootsOfBranch δ hn r`. -/
noncomputable def puiseuxBranchAlgHom
    (δ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (hn : 0 < δ.natInterMult (planeCoordGerm 0))
    (r : Fin (δ.natInterMult (planeCoordGerm 0))) :
    analyticGerms ℂ (0 : Fin 2 → ℂ) →ₐ[ℂ] TauCeti.puiseuxField ℂ :=
  (TauCeti.puiseuxField.levelEmbedding ℂ ⟨δ.natInterMult (planeCoordGerm 0), hn⟩).comp
    ((TauCeti.LaurentSeries.rescale
        (Units.mk0 (rootOfUnityℂ (δ.natInterMult (planeCoordGerm 0)) r)
          (rootOfUnityℂ_ne_zero hn r))).toAlgHom.comp
      ((IsScalarTower.toAlgHom ℂ (PowerSeries ℂ) (LaurentSeries ℂ)).comp
        ((branchNormCoord δ hn)⁻¹.substAlgEquiv.toAlgHom.comp
          ((taylorSeriesAlgHom (0 : ℂ)).comp δ.param))))

private lemma puiseuxBranchAlgHom_apply_eq
    (δ : AnalyticBranch PlaneGerm) (hn : 0 < δ.natInterMult (planeCoordGerm 0))
    (r : Fin (δ.natInterMult (planeCoordGerm 0))) (f : PlaneGerm) :
    puiseuxBranchAlgHom δ hn r f =
      TauCeti.puiseuxField.levelEmbedding ℂ ⟨δ.natInterMult (planeCoordGerm 0), hn⟩
        ((PowerSeries.rescale (rootOfUnityℂ (δ.natInterMult (planeCoordGerm 0)) r)
          ((branchNormCoord δ hn)⁻¹.substAlgEquiv
            (taylorSeriesAlgHom (0 : ℂ) (δ.param f))) : PowerSeries ℂ) : LaurentSeries ℂ) := by
  simp only [puiseuxBranchAlgHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    IsScalarTower.coe_toAlgHom', _root_.LaurentSeries.coe_algebraMap,
    TauCeti.LaurentSeries.rescale_coe, Units.val_mk0]

/-- Under `puiseuxBranchAlgHom δ hn r`, the horizontal coordinate `planeCoordGerm 0` maps to the
canonical Puiseux uniformizer `t = single ℂ 1 1`. -/
@[simp, grind =]
theorem puiseuxBranchAlgHom_coordX
    (δ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (hn : 0 < δ.natInterMult (planeCoordGerm 0))
    (r : Fin (δ.natInterMult (planeCoordGerm 0))) :
    puiseuxBranchAlgHom δ hn r (planeCoordGerm 0) = TauCeti.puiseuxField.single ℂ 1 1 := by
  let n := δ.natInterMult (planeCoordGerm 0)
  rw [puiseuxBranchAlgHom_apply_eq]
  have h1 :
      (branchNormCoord δ hn)⁻¹.substAlgEquiv
        (taylorSeriesAlgHom (0 : ℂ) (δ.param (planeCoordGerm 0))) =
      (PowerSeries.X ^ n : PowerSeries ℂ) := by
    rw [← branchNormCoord_pow_eq_taylor_coordX δ hn,
      map_pow (branchNormCoord δ hn)⁻¹.substAlgEquiv, subst_inv_toPowerSeries_self]
  have h2 :
      PowerSeries.rescale (rootOfUnityℂ n r) (PowerSeries.X ^ n : PowerSeries ℂ) =
        PowerSeries.X ^ n := by
    ext m
    simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_X_pow]
    split_ifs with hm
    · subst hm; rw [rootOfUnityℂ_pow_eq_one hn r, one_mul]
    · rw [mul_zero]
  have h3 : ((PowerSeries.X ^ n : PowerSeries ℂ) : LaurentSeries ℂ) =
      HahnSeries.single (n : ℤ) 1 := by
    rw [map_pow, HahnSeries.ofPowerSeries_X, HahnSeries.single_pow, one_pow]
    simp
  rw [h1, h2, h3]
  exact TauCeti.puiseuxField.levelEmbedding_single_self ⟨n, hn⟩

/-- Under `puiseuxBranchAlgHom δ hn r`, the vertical coordinate `planeCoordGerm 1` maps to the
`r`-th Puiseux root `puiseuxRootsOfBranch δ hn r`. -/
@[simp, grind =]
theorem puiseuxBranchAlgHom_coordY
    (δ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (hn : 0 < δ.natInterMult (planeCoordGerm 0))
    (r : Fin (δ.natInterMult (planeCoordGerm 0))) :
    puiseuxBranchAlgHom δ hn r (planeCoordGerm 1) = puiseuxRootsOfBranch δ hn r :=
  puiseuxBranchAlgHom_apply_eq δ hn r (planeCoordGerm 1)

private lemma order_rescale_powerSeries {a : ℂ} (ha : a ≠ 0) (f : PowerSeries ℂ) :
    (PowerSeries.rescale a f).order = f.order := by
  by_cases hf : f = 0
  · simp [hf]
  · have htop : f.order ≠ ⊤ := PowerSeries.order_eq_top.not.mpr hf
    have hrf : PowerSeries.rescale a f ≠ 0 := by
      intro h0
      have hc := congrArg (PowerSeries.coeff f.order.toNat) h0
      rw [PowerSeries.coeff_rescale, map_zero, mul_eq_zero] at hc
      exact hc.elim (pow_ne_zero _ ha) (PowerSeries.coeff_order hf)
    have hle : ∀ m < f.order.toNat, PowerSeries.coeff m (PowerSeries.rescale a f) = 0 := by
      intro m hm
      have hm' : (m : ℕ∞) < f.order := by
        rw [← ENat.natCast_toNat htop, Nat.cast_lt]
        exact hm
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_of_lt_order m hm', mul_zero]
    have hne : PowerSeries.coeff f.order.toNat (PowerSeries.rescale a f) ≠ 0 := by
      rw [PowerSeries.coeff_rescale]
      exact mul_ne_zero (pow_ne_zero _ ha) (PowerSeries.coeff_order hf)
    rw [PowerSeries.order_eq_nat.mpr ⟨hne, hle⟩, ENat.natCast_toNat htop]

/-- The Puiseux valuation of `puiseuxBranchAlgHom δ hn r f` equals the normalized intersection
multiplicity `I_0(f, δ) / I_0(x, δ)` for every `f`. -/
theorem addVal_puiseuxBranchAlgHom
    (δ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (hn : 0 < δ.natInterMult (planeCoordGerm 0))
    (r : Fin (δ.natInterMult (planeCoordGerm 0)))
    (f : analyticGerms ℂ (0 : Fin 2 → ℂ)) :
    TauCeti.puiseuxField.addVal ℂ (puiseuxBranchAlgHom δ hn r f) =
      (δ.interMult f).map (fun m : ℕ ↦ (m : ℚ) / δ.natInterMult (planeCoordGerm 0)) := by
  let t0 := taylorSeriesAlgHom (0 : ℂ) (δ.param f)
  let t1 := (branchNormCoord δ hn)⁻¹.substAlgEquiv t0
  let t2 := PowerSeries.rescale (rootOfUnityℂ (δ.natInterMult (planeCoordGerm 0)) r) t1
  rw [puiseuxBranchAlgHom_apply_eq,
    TauCeti.puiseuxField.addVal_levelEmbedding ⟨δ.natInterMult (planeCoordGerm 0), hn⟩]
  have hord_t1 : t1.order = t0.order := by
    have hsub : ((branchNormCoord δ hn)⁻¹.substAlgEquiv t0 : LaurentSeries ℂ) =
        TauCeti.LaurentSeries.substAlgHom
          (branchNormCoord δ hn)⁻¹.constantCoeff_toPowerSeries
          (branchNormCoord δ hn)⁻¹.toPowerSeries_ne_zero (t0 : LaurentSeries ℂ) := by
      rw [← TauCeti.LaurentSeries.coe_substAlgEquiv,
        TauCeti.LaurentSeries.substAlgEquiv_coe]
    have htop := congrArg HahnSeries.orderTop hsub
    rw [TauCeti.LaurentSeries.orderTop_substAlgHom,
      TauCeti.FormalCoordinate.order_toPowerSeries (branchNormCoord δ hn)⁻¹,
      ENat.toNat_one, one_smul, PowerSeries.orderTop_coe, PowerSeries.orderTop_coe] at htop
    exact WithTop.map_injective Int.ofNat_injective htop
  have hord_t2 : t2.order = t1.order :=
    order_rescale_powerSeries (rootOfUnityℂ_ne_zero hn r) t1
  have hord_eq : t2.order = δ.interMult f := hord_t2.trans hord_t1
  rw [PowerSeries.orderTop_coe, hord_eq]
  cases δ.interMult f with
  | top => rfl
  | coe m => rfl

end PuiseuxRoots

section WeierstrassAndGenerators

open scoped Topology

private lemma eq_of_pow_eq_of_constantCoeff_eq {n : ℕ} (hn : 0 < n) {a b : PowerSeries ℂ}
    (hpow : a ^ n = b ^ n) (hcc : PowerSeries.constantCoeff a = PowerSeries.constantCoeff b)
    (hcc0 : PowerSeries.constantCoeff a ≠ 0) : a = b := by
  have hdiff : (a - b) * (∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)) = 0 := by
    rw [mul_comm, geom_sum₂_mul, hpow, sub_self]
  let S : PowerSeries ℂ := ∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)
  have hS_cc : PowerSeries.constantCoeff S = (n : ℂ) * PowerSeries.constantCoeff a ^ (n - 1) := by
    dsimp [S]
    rw [map_sum]
    have hterm : ∀ i ∈ Finset.range n,
        PowerSeries.constantCoeff (a ^ i * b ^ (n - 1 - i)) =
          PowerSeries.constantCoeff a ^ (n - 1) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [map_mul, map_pow, map_pow, ← hcc, ← pow_add]
      congr 1
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hS_unit : IsUnit S := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hS_cc]
    exact IsUnit.mk0 _ (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hcc0))
  exact sub_eq_zero.mp (hS_unit.mul_left_eq_zero.mp hdiff)

private lemma analyticAt_coeff_finset_prod {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ S, AnalyticAt ℂ (f i) 0) (j : ℕ) :
    AnalyticAt ℂ (fun s : ℂ ↦ (∏ i ∈ S, (Polynomial.X - Polynomial.C (f i s))).coeff j) 0 := by
  classical
  induction S using Finset.induction_on generalizing j with
  | empty =>
    simp only [Finset.prod_empty, Polynomial.coeff_one]
    exact analyticAt_const
  | @insert a S ha ih =>
    have hfa : AnalyticAt ℂ (f a) 0 := hf a (Finset.mem_insert_self a S)
    have hfS : ∀ i ∈ S, AnalyticAt ℂ (f i) 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod : ∀ s : ℂ,
        (∏ i ∈ insert a S, (Polynomial.X - Polynomial.C (f i s))).coeff j =
          (if j = 0 then 0 else (∏ i ∈ S, (Polynomial.X - Polynomial.C (f i s))).coeff (j - 1)) -
            f a s * (∏ i ∈ S, (Polynomial.X - Polynomial.C (f i s))).coeff j := by
      intro s
      rw [Finset.prod_insert ha, sub_mul, Polynomial.coeff_sub, Polynomial.C_mul',
        AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      cases j with
      | zero => simp
      | succ j => simp [Polynomial.coeff_X_mul]
    simp_rw [hprod]
    refine AnalyticAt.sub ?_ (hfa.mul (ih hfS j))
    split_ifs with hj0
    · exact analyticAt_const
    · exact ih hfS (j - 1)

private lemma ofScalars_apply_one (f : ℕ → ℂ) (k : ℕ) :
    FormalMultilinearSeries.ofScalars ℂ f k (fun _ ↦ 1) = f k := by
  simp [FormalMultilinearSeries.ofScalars, ContinuousMultilinearMap.mkPiAlgebraFin_apply]

private lemma ofAnalyticAt_pow_ℂ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : E} (f : E → ℂ) (hf : AnalyticAt ℂ f a) (n : ℕ) :
    ofAnalyticAt (fun x ↦ f x ^ n) (hf.pow n) = ofAnalyticAt f hf ^ n := by
  induction n with
  | zero =>
    calc ofAnalyticAt (fun x ↦ f x ^ 0) (hf.pow 0)
        = ofAnalyticAt (1 : E → ℂ) analyticAt_const :=
          ofAnalyticAt_congr (.of_forall fun _ ↦ pow_zero _)
      _ = 1 := ofAnalyticAt_one (𝕜 := ℂ) (a := a)
      _ = ofAnalyticAt f hf ^ 0 := (pow_zero _).symm
  | succ n ih =>
    rw [pow_succ, ← ih, ← ofAnalyticAt_mul]
    exact ofAnalyticAt_congr (.of_forall fun _ ↦ pow_succ _ n)

private lemma norm_cmm_ℂ {k : ℕ} (f : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ ℂ) ℂ) :
    ‖f‖ = ‖f (fun _ ↦ 1)‖ := by
  refine le_antisymm (f.opNorm_le_bound (norm_nonneg _) fun x ↦ ?_) ?_
  · have h1 : f x = (∏ i, x i) • f (fun _ ↦ 1) := by
      have h2 := f.map_smul_univ x (fun _ ↦ 1)
      simpa using h2
    rw [h1, norm_smul, norm_prod, mul_comm]
  · simpa using f.le_opNorm (fun _ ↦ 1)

private lemma taylorSeries_comp {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0) :
    TauCeti.taylorSeries (fun t ↦ f (g t)) 0 =
      (TauCeti.taylorSeries f 0).subst (TauCeti.taylorSeries g 0) := by
  have hg_cc : PowerSeries.constantCoeff (TauCeti.taylorSeries g 0) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, TauCeti.coeff_taylorSeries]
    exact hg0
  ext m
  rw [PowerSeries.coeff_subst_eq_sum_range _ hg_cc m]
  have hiter_an : ∀ k : ℕ, AnalyticAt ℂ ((Function.swap dslope (0 : ℂ))^[k] f) 0 := by
    intro k
    induction k with
    | zero => exact hf
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.dslope 0
  have hdecomp :
      (fun t : ℂ ↦ f (g t)) =
        (fun t : ℂ ↦ ∑ j ∈ Finset.range (m + 1),
          (Function.swap dslope (0 : ℂ))^[j] f 0 * g t ^ j) +
        (fun t : ℂ ↦ t ^ (m + 1)) *
          (fun t : ℂ ↦
            dslope g 0 t ^ (m + 1) * (Function.swap dslope (0 : ℂ))^[m + 1] f (g t)) := by
    ext t
    have htaylor := TauCeti.sum_add_pow_sub_smul_iterate_dslope f 0 (g t) (m + 1)
    have hgt : g t = t * dslope g 0 t := by
      simpa [hg0, smul_eq_mul] using (sub_smul_dslope g 0 t).symm
    simp only [Pi.add_apply, Pi.mul_apply, sub_zero, smul_eq_mul] at htaylor ⊢
    rw [← htaylor]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    · rw [hgt, mul_pow, mul_assoc]
  have hsum_an : ∀ N : ℕ,
      AnalyticAt ℂ (fun t : ℂ ↦ ∑ j ∈ Finset.range N,
        (Function.swap dslope (0 : ℂ))^[j] f 0 * g t ^ j) 0 := by
    intro N
    induction N with
    | zero => simp [analyticAt_const]
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (analyticAt_const.mul (hg.pow N))
  have hrem_an :
      AnalyticAt ℂ (fun t : ℂ ↦ dslope g 0 t ^ (m + 1) *
        (Function.swap dslope (0 : ℂ))^[m + 1] f (g t)) 0 :=
    ((hg.dslope 0).pow (m + 1)).mul ((hiter_an (m + 1)).comp_of_eq hg hg0)
  have hprod_an :
      AnalyticAt ℂ ((fun t : ℂ ↦ t ^ (m + 1)) * fun t : ℂ ↦
        dslope g 0 t ^ (m + 1) * (Function.swap dslope (0 : ℂ))^[m + 1] f (g t)) 0 :=
    (analyticAt_id.pow (m + 1)).mul hrem_an
  rw [hdecomp, TauCeti.taylorSeries_add (hsum_an (m + 1)) hprod_an, map_add]
  have hrem_coeff :
      PowerSeries.coeff m (TauCeti.taylorSeries ((fun t : ℂ ↦ t ^ (m + 1)) *
        (fun t : ℂ ↦ dslope g 0 t ^ (m + 1) *
          (Function.swap dslope (0 : ℂ))^[m + 1] f (g t))) 0) = 0 := by
    have hid_pow : AnalyticAt ℂ (fun t : ℂ ↦ t ^ (m + 1)) 0 := analyticAt_id.pow (m + 1)
    have hpowX : TauCeti.taylorSeries (fun t : ℂ ↦ t ^ (m + 1)) 0 = PowerSeries.X ^ (m + 1) := by
      have heq : (fun t : ℂ ↦ t ^ (m + 1)) = (fun t : ℂ ↦ t - 0) ^ (m + 1) := by ext t; simp
      rw [heq, TauCeti.taylorSeries_pow (analyticAt_id.sub analyticAt_const) (m + 1),
        TauCeti.taylorSeries_sub_const]
    rw [TauCeti.taylorSeries_mul hid_pow hrem_an, hpowX, PowerSeries.coeff_X_pow_mul']
    simp
  rw [hrem_coeff, add_zero]
  have hsum_ts : ∀ N : ℕ,
      TauCeti.taylorSeries (fun t : ℂ ↦ ∑ j ∈ Finset.range N,
        (Function.swap dslope (0 : ℂ))^[j] f 0 * g t ^ j) 0 =
      ∑ j ∈ Finset.range N,
        PowerSeries.C ((Function.swap dslope (0 : ℂ))^[j] f 0) * TauCeti.taylorSeries g 0 ^ j := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hg_pow : AnalyticAt ℂ (fun t : ℂ ↦ g t ^ N) 0 := hg.pow N
      have hts_pow : TauCeti.taylorSeries (fun t : ℂ ↦ g t ^ N) 0 = TauCeti.taylorSeries g 0 ^ N :=
        TauCeti.taylorSeries_pow hg N
      have heq :
          (fun t : ℂ ↦ ∑ j ∈ Finset.range (N + 1),
            (Function.swap dslope (0 : ℂ))^[j] f 0 * g t ^ j) =
          (fun t : ℂ ↦ ∑ j ∈ Finset.range N,
            (Function.swap dslope (0 : ℂ))^[j] f 0 * g t ^ j) +
          (fun _ : ℂ ↦ (Function.swap dslope (0 : ℂ))^[N] f 0) * (fun t : ℂ ↦ g t ^ N) := by
        ext t; simp [Finset.sum_range_succ]
      rw [heq, TauCeti.taylorSeries_add (hsum_an N) (analyticAt_const.mul hg_pow), ih,
        TauCeti.taylorSeries_mul analyticAt_const hg_pow, TauCeti.taylorSeries_const,
        hts_pow, Finset.sum_range_succ]
  rw [hsum_ts (m + 1), map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.coeff_C_mul, TauCeti.coeff_taylorSeries, smul_eq_mul]

/-- Analytic `n`-th root extraction for rotation-invariant punctured-disc maps. -/
theorem exists_analytic_root_of_invariant {n : ℕ} (hn : 0 < n) {F : ℂ → ℂ}
    (hF : AnalyticAt ℂ F 0)
    (hinv : ∀ s : ℂ, F (Complex.exp (2 * Real.pi * Complex.I / n) * s) = F s) :
    ∃ c : ℂ → ℂ, AnalyticAt ℂ c 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), c (s ^ n) = F s := by
  obtain ⟨p, rp, hp_ball⟩ := hF
  let ω₁ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp_ball.r_pos
  let ρ₁ : NNReal := min ρ₀ 1
  have hρ₁_pos : 0 < ρ₁ := lt_min (ENNReal.coe_pos.mp hρ₀_pos) zero_lt_one
  have hρ₁_lt : (ρ₁ : ENNReal) < rp :=
    lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (min_le_left _ _)) hρ₀_lt
  have hsum_all : Summable (fun m : ℕ ↦ ‖p m (fun _ ↦ 1)‖ * (ρ₁ : ℝ) ^ m) := by
    have hρ_eb : (ρ₁ : ℂ) ∈ Metric.eball (0 : ℂ) rp := by
      rw [Metric.mem_eball, edist_zero_right]
      have hρ_coe : ‖(ρ₁ : ℂ)‖ = (ρ₁ : ℝ) := by
        rw [Complex.norm_real, Real.norm_of_nonneg ρ₁.coe_nonneg]
      rw [← ofReal_norm, hρ_coe, ENNReal.ofReal_coe_nnreal]
      exact hρ₁_lt
    have hsum1 := (hp_ball.hasSum hρ_eb).summable.norm
    have hterm : ∀ m : ℕ, ‖p m (fun _ ↦ (ρ₁ : ℂ))‖ = ‖p m (fun _ ↦ 1)‖ * (ρ₁ : ℝ) ^ m := by
      intro m
      rw [p.apply_eq_prod_smul_coeff, FormalMultilinearSeries.coeff, smul_eq_mul, norm_mul,
        norm_prod, Finset.prod_const, Finset.card_fin, Complex.norm_real,
        Real.norm_of_nonneg ρ₁.coe_nonneg, mul_comm]
      rfl
    simp_rw [hterm] at hsum1
    exact hsum1
  have hp_vanish : ∀ m : ℕ, ¬ (n ∣ m) → p m (fun _ ↦ 1) = 0 := by
    intro m hndvd
    let L : ℂ →L[ℂ] ℂ := ω₁ • ContinuousLinearMap.id ℂ ℂ
    have hL0 : L 0 = 0 := map_zero L
    have hball_q : HasFPowerSeriesOnBall (F ∘ L) (p.compContinuousLinearMap L) 0 (rp / ‖L‖ₑ) :=
      (by simpa [hL0] using hp_ball : HasFPowerSeriesOnBall F p (L 0) rp).compContinuousLinearMap
    have hcomp_eq : (F ∘ L) = fun s : ℂ ↦ F (ω₁ * s) := rfl
    have hts := TauCeti.taylorSeries_congr (a := 0) (.of_forall hinv)
    have hc := congrArg (PowerSeries.coeff m) hts
    have hc1 := hball_q.hasFPowerSeriesAt.coeff_taylorSeries m
    have hc2 := hp_ball.hasFPowerSeriesAt.coeff_taylorSeries m
    rw [← hcomp_eq, hc1, hc2] at hc
    have hcoeff_L : (p.compContinuousLinearMap L).coeff m = ω₁ ^ m * p.coeff m := by
      rw [FormalMultilinearSeries.coeff, FormalMultilinearSeries.compContinuousLinearMap,
        ContinuousMultilinearMap.compContinuousLinearMap_apply,
        p.apply_eq_prod_smul_coeff, smul_eq_mul]
      have hprod : (∏ i : Fin m, L ((1 : Fin m → ℂ) i)) = ω₁ ^ m := by simp [L]
      rw [hprod, mul_comm]
    rw [hcoeff_L] at hc
    have hωm : ω₁ ^ m ≠ 1 := by
      dsimp [ω₁]
      rw [(Complex.isPrimitiveRoot_exp n hn.ne').pow_eq_one_iff_dvd]
      exact hndvd
    by_contra hm0
    exact hωm (mul_right_cancel₀ hm0 (hc.trans (one_mul _).symm))
  let c : ℂ → ℂ := fun x ↦ ∑' k : ℕ, p (n * k) (fun _ ↦ 1) * x ^ k
  have hsum_sub : Summable (fun k : ℕ ↦ ‖p (n * k) (fun _ ↦ 1)‖ * (ρ₁ : ℝ) ^ (n * k)) :=
    hsum_all.comp_injective (mul_right_injective₀ hn.ne')
  let qc : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun k : ℕ ↦ p (n * k) (fun _ ↦ 1)
  have hball_c : HasFPowerSeriesOnBall c qc 0 (ρ₁ ^ n) :=
    { r_le := by
        refine ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ ?_
        rw [← ENNReal.coe_pow, ENNReal.coe_lt_coe] at hr'
        have hr'_lt : (r' : ℝ) < (ρ₁ : ℝ) ^ n := by exact_mod_cast hr'
        refine qc.le_radius_of_tendsto (l := 0) ?_
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          hsum_sub.tendsto_atTop_zero (fun _ ↦ by positivity) (fun k ↦ ?_)
        rw [norm_cmm_ℂ]
        change ‖qc k (fun _ ↦ 1)‖ * (r' : ℝ) ^ k ≤ _
        rw [ofScalars_apply_one]
        have hrk : (r' : ℝ) ^ k ≤ ((ρ₁ : ℝ) ^ n) ^ k :=
          pow_le_pow_left₀ r'.coe_nonneg hr'_lt.le k
        rw [← pow_mul] at hrk
        exact mul_le_mul_of_nonneg_left hrk (norm_nonneg _)
      r_pos := ENNReal.coe_pos.mpr (pow_pos hρ₁_pos n)
      hasSum := fun {x} hx ↦ by
        rw [Metric.mem_eball, edist_zero_right, ← ENNReal.coe_pow, eNorm_lt_coe] at hx
        have hx_le : ‖x‖ ≤ (ρ₁ : ℝ) ^ n := by
          have : (‖x‖ : ℝ) < ((ρ₁ ^ n : NNReal) : ℝ) := hx
          simpa using this.le
        have hsum_x : Summable (fun k : ℕ ↦ p (n * k) (fun _ ↦ 1) * x ^ k) := by
          refine Summable.of_norm_bounded hsum_sub fun k ↦ ?_
          rw [norm_mul, norm_pow]
          have hrk : ‖x‖ ^ k ≤ ((ρ₁ : ℝ) ^ n) ^ k := pow_le_pow_left₀ (norm_nonneg _) hx_le k
          rw [← pow_mul] at hrk
          exact mul_le_mul_of_nonneg_left hrk (norm_nonneg _)
        have hterm_eq : ∀ k : ℕ, qc k (fun _ ↦ x) = p (n * k) (fun _ ↦ 1) * x ^ k := by
          intro k
          rw [qc.apply_eq_prod_smul_coeff, FormalMultilinearSeries.coeff, smul_eq_mul,
            Finset.prod_const, Finset.card_fin, mul_comm]
          exact congrArg (· * x ^ k) (ofScalars_apply_one _ k)
        simp_rw [hterm_eq, zero_add]
        exact hsum_x.hasSum }
  refine ⟨c, hball_c.analyticAt, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (NNReal.coe_pos.mpr hρ₁_pos)] with s hs
  rw [Metric.mem_ball, dist_zero_right] at hs
  have hs_eb : s ∈ Metric.eball (0 : ℂ) rp := by
    rw [Metric.mem_eball, edist_zero_right]
    have hlt_coe : ‖s‖ₑ < (ρ₁ : ENNReal) := eNorm_lt_coe.mpr hs
    exact lt_of_lt_of_le hlt_coe (le_trans (ENNReal.coe_le_coe.mpr (min_le_left _ _)) hρ₀_lt.le)
  have hsum_eq : F s = ∑' m : ℕ, p m (fun _ ↦ 1) * s ^ m := by
    have hs1 := (hp_ball.hasSum hs_eb).tsum_eq.symm
    rw [zero_add] at hs1
    have hterm : ∀ m : ℕ, p m (fun _ ↦ s) = p m (fun _ ↦ 1) * s ^ m := fun m ↦ by
      rw [p.apply_eq_prod_smul_coeff, FormalMultilinearSeries.coeff, smul_eq_mul,
        Finset.prod_const, Finset.card_fin, mul_comm]
      rfl
    simp_rw [hterm] at hs1
    exact hs1
  rw [hsum_eq]
  have hemb : Function.Injective (fun k : ℕ ↦ n * k) := mul_right_injective₀ hn.ne'
  have htsum :
      (∑' k : ℕ, p (n * k) (fun _ ↦ 1) * s ^ (n * k)) =
        ∑' m : ℕ, p m (fun _ ↦ 1) * s ^ m :=
    hemb.tsum_eq (f := fun m : ℕ ↦ p m (fun _ ↦ 1) * s ^ m) fun m hm ↦ by
      by_contra hnot
      rw [Function.mem_support, hp_vanish m fun ⟨k, hk⟩ ↦ hnot ⟨k, hk.symm⟩, zero_mul] at hm
      exact hm rfl
  exact (tsum_congr fun k ↦ by rw [← pow_mul]).trans htsum

/-- Analyticity of elementary symmetric coefficients of the Puiseux roots of `δ`. -/
theorem exists_weierstrassCoeff_analytic
    (δ : AnalyticBranch (analyticGerms ℂ (0 : Fin 2 → ℂ)))
    (hn : 0 < δ.natInterMult (planeCoordGerm 0)) :
    ∃ (c : ℕ → ℂ → ℂ) (hc : ∀ j, AnalyticAt ℂ (c j) 0),
      (∀ j < δ.natInterMult (planeCoordGerm 0), c j 0 = 0) ∧
      (∀ (gx gy : ℂ → ℂ) (hgx : AnalyticAt ℂ gx 0) (hgy : AnalyticAt ℂ gy 0),
        ofAnalyticAt gx hgx = δ.param (planeCoordGerm 0) →
        ofAnalyticAt gy hgy = δ.param (planeCoordGerm 1) →
        ∀ᶠ t in 𝓝 (0 : ℂ),
          gy t ^ δ.natInterMult (planeCoordGerm 0) +
            ∑ j ∈ Finset.range (δ.natInterMult (planeCoordGerm 0)),
              c j (gx t) * gy t ^ j = 0) ∧
      (∀ (hn' : 0 < δ.natInterMult (planeCoordGerm 0)) (Y : TauCeti.puiseuxField ℂ),
        Y ^ δ.natInterMult (planeCoordGerm 0) +
          ∑ j ∈ Finset.range (δ.natInterMult (planeCoordGerm 0)),
            TauCeti.puiseuxField.levelEmbedding ℂ 1
              (taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt (c j) (hc j)) : LaurentSeries ℂ) *
                Y ^ j =
          ∏ r : Fin (δ.natInterMult (planeCoordGerm 0)), (Y - puiseuxRootsOfBranch δ hn' r)) ∧
      (∃ (y_conj : Fin (δ.natInterMult (planeCoordGerm 0)) → ℂ → ℂ),
        (∀ r, AnalyticAt ℂ (y_conj r) 0) ∧
        (∀ r, y_conj r 0 = 0) ∧
        (∀ r₁ r₂, r₁ ≠ r₂ → ∀ᶠ s in 𝓝[≠] (0 : ℂ), y_conj r₁ s ≠ y_conj r₂ s) ∧
        (∀ᶠ s in 𝓝 (0 : ℂ), ∀ y : ℂ,
          y ^ δ.natInterMult (planeCoordGerm 0) +
            ∑ j ∈ Finset.range (δ.natInterMult (planeCoordGerm 0)),
              c j (s ^ δ.natInterMult (planeCoordGerm 0)) * y ^ j =
          ∏ r : Fin (δ.natInterMult (planeCoordGerm 0)), (y - y_conj r s)) ∧
        (∀ (g : (Fin 2 → ℂ) → ℂ) (hg : AnalyticAt ℂ g 0),
          ofAnalyticAt g hg ∈ δ.branchPrime →
          ∀ r : Fin (δ.natInterMult (planeCoordGerm 0)), ∀ᶠ s in 𝓝 (0 : ℂ),
            g ![s ^ δ.natInterMult (planeCoordGerm 0), y_conj r s] = 0)) := by
  let n := δ.natInterMult (planeCoordGerm 0)
  obtain ⟨g_u, hg_u, hgu⟩ := exists_ofAnalyticAt (branchCoordXUnit δ hn : LineGerm)
  obtain ⟨g_y₀, hg_y₀, hgy₀⟩ := exists_ofAnalyticAt (δ.param (planeCoordGerm 1))
  let v := branchUnitRoot δ hn
  let c₀ : ℂ := PowerSeries.constantCoeff v
  have hc₀_pow : c₀ ^ n = g_u 0 := by
    have h1 := congrArg PowerSeries.constantCoeff (branchUnitRoot_pow δ hn)
    rw [map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff, ← hgu,
      taylorSeriesAlgHom_ofAnalyticAt, TauCeti.coeff_taylorSeries] at h1
    simpa [c₀, v, n] using h1
  have hgu0 : g_u 0 ≠ 0 := by
    have hu_unit := (branchCoordXUnit δ hn).isUnit
    rw [← hgu, TauCeti.analyticGerms.isUnit_iff, eval_ofAnalyticAt] at hu_unit
    exact hu_unit
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn.ne'] at hc₀_pow
    exact hgu0 hc₀_pow.symm
  let d₀ : ℂ := (n : ℂ) * c₀ ^ (n - 1)
  have hd₀_ne : d₀ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hc₀_ne)
  let p_n : ℂ → ℂ := fun z ↦ z ^ n
  have hp_n : HasStrictFDerivAt p_n (ContinuousLinearMap.smulRight (1 : StrongDual ℂ ℂ) d₀) c₀ := by
    convert hasStrictFDerivAt_pow (x := c₀) n using 1
    ext
    simp [d₀, nsmul_eq_mul, mul_comm]
  let L₀ : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 d₀ hd₀_ne)
  have hL₀ : (L₀ : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.smulRight (1 : StrongDual ℂ ℂ) d₀ := by
    ext; simp [L₀]
  have hp_n' : HasStrictFDerivAt p_n (L₀ : ℂ →L[ℂ] ℂ) c₀ := hL₀ ▸ hp_n
  let inv_n := hp_n'.localInverse p_n L₀ c₀
  have hinv_n_an : AnalyticAt ℂ inv_n (g_u 0) := by
    rw [← hc₀_pow]
    exact hp_n'.analyticAt_localInverse (analyticAt_id.pow n)
  have hinv_n_0 : inv_n (g_u 0) = c₀ := by
    rw [← hc₀_pow]
    exact hp_n'.localInverse_apply_image
  have hinv_n_right : ∀ᶠ w in 𝓝 (g_u 0), (inv_n w) ^ n = w := by
    rw [← hc₀_pow]
    exact hp_n'.eventually_right_inverse
  let g_v : ℂ → ℂ := fun t ↦ inv_n (g_u t)
  have hg_v : AnalyticAt ℂ g_v 0 := hinv_n_an.comp hg_u
  have hgv0 : g_v 0 = c₀ := hinv_n_0
  have hgv_pow : ∀ᶠ t in 𝓝 (0 : ℂ), (g_v t) ^ n = g_u t :=
    hg_u.continuousAt.eventually hinv_n_right
  let τ : ℂ → ℂ := fun t ↦ t * g_v t
  have hτ_an : AnalyticAt ℂ τ 0 := analyticAt_id.mul hg_v
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτ_deriv :
      HasStrictFDerivAt τ (ContinuousLinearMap.smulRight (1 : StrongDual ℂ ℂ) c₀) 0 := by
    have hmul := (hasStrictFDerivAt_id (0 : ℂ)).mul hg_v.hasStrictFDerivAt
    change HasStrictFDerivAt (id * g_v) _ 0
    convert hmul using 1
    ext
    simp [hgv0, mul_comm]
  let Lτ : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 c₀ hc₀_ne)
  have hLτ : (Lτ : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.smulRight (1 : StrongDual ℂ ℂ) c₀ := by
    ext; simp [Lτ]
  have hτ_deriv' : HasStrictFDerivAt τ (Lτ : ℂ →L[ℂ] ℂ) 0 := hLτ ▸ hτ_deriv
  let τ_inv := hτ_deriv'.localInverse τ Lτ 0
  have hτ_inv_an : AnalyticAt ℂ τ_inv 0 := by
    have h1 := hτ_deriv'.analyticAt_localInverse hτ_an
    rwa [hτ0] at h1
  have hτ_inv0 : τ_inv 0 = 0 := by
    calc τ_inv 0 = τ_inv (τ 0) := by rw [hτ0]
      _ = 0 := hτ_deriv'.localInverse_apply_image
  have hτ_left : ∀ᶠ t in 𝓝 (0 : ℂ), τ_inv (τ t) = t := hτ_deriv'.eventually_left_inverse
  let y_norm : ℂ → ℂ := fun s ↦ g_y₀ (τ_inv s)
  have hy_norm : AnalyticAt ℂ y_norm 0 :=
    hg_y₀.comp_of_eq hτ_inv_an hτ_inv0
  have hy_norm0 : y_norm 0 = 0 := by
    change g_y₀ (τ_inv 0) = 0
    rw [hτ_inv0]
    have hy0 : eval 0 (δ.param (planeCoordGerm 1)) = 0 := by
      rw [← localEval_analyticGerms, localEval_map, localEval_analyticGerms,
        planeCoordGerm_def, eval_coordGerm]
    rwa [← hgy₀, eval_ofAnalyticAt] at hy0
  let y_conj : Fin n → ℂ → ℂ := fun r s ↦ y_norm (rootOfUnityℂ n r * s)
  have hy_conj : ∀ r : Fin n, AnalyticAt ℂ (y_conj r) 0 := fun r ↦
    hy_norm.comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero _)
  let W_poly : ℂ → Polynomial ℂ := fun s ↦
    ∏ r : Fin n, (Polynomial.X - Polynomial.C (y_conj r s))
  have hW_an : ∀ j : ℕ, AnalyticAt ℂ (fun s : ℂ ↦ (W_poly s).coeff j) 0 := fun j ↦
    analyticAt_coeff_finset_prod Finset.univ y_conj (fun r _ ↦ hy_conj r) j
  let ω₁ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hW_inv : ∀ s : ℂ, W_poly (ω₁ * s) = W_poly s := by
    intro s
    dsimp [W_poly]
    let σ : Fin n ≃ Fin n :=
      { toFun := fun r ↦ ⟨(1 + r.1) % n, Nat.mod_lt _ hn⟩
        invFun := fun r ↦ ⟨(r.1 + (n - 1)) % n, Nat.mod_lt _ hn⟩
        left_inv := fun r ↦ Fin.ext (by
          dsimp
          rw [Nat.mod_add_mod]
          have h1 : 1 + r.1 + (n - 1) = r.1 + n := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt r.2])
        right_inv := fun r ↦ Fin.ext (by
          dsimp
          rw [Nat.add_mod_mod]
          have h1 : 1 + (r.1 + (n - 1)) = r.1 + n := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt r.2]) }
    refine Fintype.prod_equiv σ _ _ fun r ↦ ?_
    congr 2
    dsimp [y_conj, σ, ω₁, rootOfUnityℂ]
    rw [← mul_assoc, ← pow_succ, add_comm r.1 1]
    have hpow_mod :
        Complex.exp (2 * Real.pi * Complex.I / n) ^ ((1 + r.1) % n) =
          Complex.exp (2 * Real.pi * Complex.I / n) ^ (1 + r.1) := by
      conv_rhs => rw [← Nat.mod_add_div (1 + r.1) n, pow_add, pow_mul,
        (Complex.isPrimitiveRoot_exp n hn.ne').pow_eq_one, one_pow, mul_one]
    rw [hpow_mod]
  choose c hc_an hc_pow using fun j : ℕ ↦
    exists_analytic_root_of_invariant hn (hW_an j)
      (fun s ↦ congrArg (fun P ↦ P.coeff j) (hW_inv s))
  have hc_zero : ∀ j < n, c j 0 = 0 := by
    intro j hj
    have h0 : c j (0 ^ n) = (W_poly 0).coeff j := (hc_pow j).self_of_nhds
    rw [zero_pow hn.ne'] at h0
    rw [h0]
    have hW0 : W_poly 0 = Polynomial.X ^ n := by
      dsimp [W_poly, y_conj]
      simp [hy_norm0]
    rw [hW0, Polynomial.coeff_X_pow, ite_eq_right]
    exact fun h ↦ (hj.ne h).elim
  have hτ_series :
      (branchNormCoord δ hn).toPowerSeries =
        taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt τ hτ_an) := by
    have hp1 : taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt τ hτ_an) =
        PowerSeries.X * taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt g_v hg_v) := by
      have hτ_eq : ofAnalyticAt τ hτ_an = uniformizer (0 : ℂ) * ofAnalyticAt g_v hg_v := by
        rw [uniformizer_def, ← ofAnalyticAt_mul]
        exact ofAnalyticAt_congr (.of_forall fun t ↦ by
          change t * g_v t = (t - 0) * g_v t; rw [sub_zero])
      rw [hτ_eq, map_mul, taylorSeriesAlgHom_uniformizer]
    have hgv_eq : taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt g_v hg_v) = branchUnitRoot δ hn := by
      refine eq_of_pow_eq_of_constantCoeff_eq hn ?_ ?_ ?_
      · rw [branchUnitRoot_pow, ← map_pow, ← ofAnalyticAt_pow_ℂ, ← hgu]
        exact congrArg (taylorSeriesAlgHom (0 : ℂ)) (ofAnalyticAt_congr hgv_pow)
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff, taylorSeriesAlgHom_ofAnalyticAt,
          TauCeti.coeff_taylorSeries]; simpa [c₀, v, n] using hgv0
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff, taylorSeriesAlgHom_ofAnalyticAt,
          TauCeti.coeff_taylorSeries]; simpa [hgv0] using hc₀_ne
    dsimp [branchNormCoord]; rw [hp1, hgv_eq]
  have hτ_inv_series :
      (branchNormCoord δ hn)⁻¹.toPowerSeries =
        taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt τ_inv hτ_inv_an) := by
    have hcomp_id :
        (branchNormCoord δ hn).substAlgEquiv
            (taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt τ_inv hτ_inv_an)) = PowerSeries.X := by
      have hcomp_an : AnalyticAt ℂ (fun t ↦ τ_inv (τ t)) 0 := hτ_inv_an.comp_of_eq hτ_an hτ0
      have hcomp_ts :
          taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt (fun t ↦ τ_inv (τ t)) hcomp_an) =
            PowerSeries.X := by
        rw [← taylorSeriesAlgHom_uniformizer]; congr 1; rw [uniformizer_def]
        refine ofAnalyticAt_congr ?_
        filter_upwards [hτ_left] with t ht; simp [ht]
      have hsub_eq :
          (branchNormCoord δ hn).substAlgEquiv
              (taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt τ_inv hτ_inv_an)) =
            taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt (fun t ↦ τ_inv (τ t)) hcomp_an) := by
        rw [TauCeti.FormalCoordinate.substAlgEquiv_apply, hτ_series,
          taylorSeriesAlgHom_ofAnalyticAt, taylorSeriesAlgHom_ofAnalyticAt,
          taylorSeriesAlgHom_ofAnalyticAt]
        exact (taylorSeries_comp hτ_inv_an hτ_an hτ0).symm
      exact hsub_eq.trans hcomp_ts
    have hinv := congrArg (branchNormCoord δ hn)⁻¹.substAlgEquiv hcomp_id
    rw [← TauCeti.FormalCoordinate.substAlgEquiv_symm, AlgEquiv.symm_apply_apply,
      TauCeti.FormalCoordinate.substAlgEquiv_symm,
      TauCeti.FormalCoordinate.substAlgEquiv_X] at hinv
    exact hinv.symm
  have hynorm_series :
      taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt y_norm hy_norm) = branchNormSeries δ hn := by
    dsimp [branchNormSeries]
    rw [TauCeti.FormalCoordinate.substAlgEquiv_apply, hτ_inv_series,
      taylorSeriesAlgHom_ofAnalyticAt, taylorSeriesAlgHom_ofAnalyticAt, ← hgy₀,
      taylorSeriesAlgHom_ofAnalyticAt]
    exact taylorSeries_comp hg_y₀ hτ_inv_an hτ_inv0
  have hyconj_series : ∀ r : Fin n,
      taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt (y_conj r) (hy_conj r)) =
        PowerSeries.rescale (rootOfUnityℂ n r) (branchNormSeries δ hn) := by
    intro r
    dsimp [y_conj]
    rw [← hynorm_series, taylorSeriesAlgHom_ofAnalyticAt, taylorSeriesAlgHom_ofAnalyticAt,
      taylorSeries_comp hy_norm (g := fun s : ℂ ↦ rootOfUnityℂ n r * s)
        (analyticAt_const.mul analyticAt_id) (mul_zero _)]
    have hlin : TauCeti.taylorSeries (fun s : ℂ ↦ rootOfUnityℂ n r * s) 0 =
        PowerSeries.C (rootOfUnityℂ n r) * PowerSeries.X := by
      have heq : (fun s : ℂ ↦ rootOfUnityℂ n r * s) =
          (fun _ : ℂ ↦ rootOfUnityℂ n r) * (fun s : ℂ ↦ s - 0) := by
        ext s; simp
      rw [heq, TauCeti.taylorSeries_mul analyticAt_const (analyticAt_id.sub analyticAt_const),
        TauCeti.taylorSeries_const, TauCeti.taylorSeries_sub_const]
    rw [hlin]
    ext m
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_subst_eq_sum_range _ (by simp) m,
      Finset.sum_eq_single m]
    · rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self,
        mul_one, smul_eq_mul, mul_comm]
    · intro k _ hkm; simp [mul_pow, ← map_pow, hkm.symm]
    · intro hm; exact (hm (Finset.mem_range.mpr (Nat.lt_succ_self m))).elim
  have hc_roots :
      ∀ (hn' : 0 < δ.natInterMult (planeCoordGerm 0)) (Y : TauCeti.puiseuxField ℂ),
        Y ^ δ.natInterMult (planeCoordGerm 0) +
          ∑ j ∈ Finset.range (δ.natInterMult (planeCoordGerm 0)),
            TauCeti.puiseuxField.levelEmbedding ℂ 1
              (taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt (c j) (hc_an j)) : LaurentSeries ℂ) *
                Y ^ j =
          ∏ r : Fin (δ.natInterMult (planeCoordGerm 0)), (Y - puiseuxRootsOfBranch δ hn' r) := by
    intro hn' Y
    let p_n : ℕ+ := ⟨n, hn'⟩
    let eₙ := TauCeti.puiseuxField.levelEmbedding ℂ p_n
    have hc_coeff_eq : ∀ j ∈ Finset.range n,
        TauCeti.puiseuxField.levelEmbedding ℂ 1
          (taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt (c j) (hc_an j)) : LaurentSeries ℂ) =
        eₙ (taylorSeriesAlgHom (0 : ℂ)
          (ofAnalyticAt (fun s ↦ (W_poly s).coeff j) (hW_an j)) : LaurentSeries ℂ) := by
      intro j _
      have hcomp_an : AnalyticAt ℂ (fun s : ℂ ↦ c j (s ^ n)) 0 :=
        (hc_an j).comp_of_eq (analyticAt_id.pow n) (zero_pow hn'.ne')
      have hts_eq :
          taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt (fun s : ℂ ↦ c j (s ^ n)) hcomp_an) =
            taylorSeriesAlgHom (0 : ℂ)
              (ofAnalyticAt (fun s ↦ (W_poly s).coeff j) (hW_an j)) :=
        congrArg (taylorSeriesAlgHom (0 : ℂ)) (ofAnalyticAt_congr (hc_pow j))
      have hexp_ps :
          taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt (fun s : ℂ ↦ c j (s ^ n)) hcomp_an) =
            PowerSeries.expand n hn'.ne'
              (taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt (c j) (hc_an j))) := by
        rw [taylorSeriesAlgHom_ofAnalyticAt, taylorSeriesAlgHom_ofAnalyticAt,
          taylorSeries_comp (hc_an j) (g := fun s : ℂ ↦ s ^ n)
            (analyticAt_id.pow n) (zero_pow hn'.ne')]
        have hpow : TauCeti.taylorSeries (fun s : ℂ ↦ s ^ n) 0 = PowerSeries.X ^ n := by
          have heq : (fun s : ℂ ↦ s ^ n) = (fun s : ℂ ↦ s - 0) ^ n := by ext s; simp
          rw [heq, TauCeti.taylorSeries_pow (analyticAt_id.sub analyticAt_const) n,
            TauCeti.taylorSeries_sub_const]
        rw [hpow]
        ext m
        rw [PowerSeries.coeff_subst_eq_sum_range _ (by simp [n, hn'.ne']) m]
        by_cases hdvd : n ∣ m
        · obtain ⟨q, rfl⟩ := hdvd
          rw [PowerSeries.coeff_expand_mul, Finset.sum_eq_single q]
          · rw [← pow_mul, PowerSeries.coeff_X_pow_self, smul_eq_mul, mul_one]
          · intro k _ hkq
            have hne : n * q ≠ n * k := fun h ↦ hkq (mul_left_cancel₀ hn'.ne' h.symm)
            simp [← pow_mul, hne]
          · intro hq
            exact (hq (Finset.mem_range.mpr
              (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left q hn')))).elim
        · rw [PowerSeries.coeff_expand_of_not_dvd (h := hdvd)]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hne : m ≠ n * k := fun h ↦ hdvd ⟨k, h⟩
          simp [← pow_mul, hne]
      have hexp_eq :
          (taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt (fun s : ℂ ↦ c j (s ^ n)) hcomp_an) :
            LaurentSeries ℂ) =
          _root_.LaurentSeries.expand ℂ p_n
            (taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt (c j) (hc_an j)) : LaurentSeries ℂ) := by
        rw [hexp_ps, _root_.LaurentSeries.expand_coe p_n]; rfl
      rw [← hts_eq, hexp_eq]
      apply Subtype.ext
      dsimp [eₙ]
      rw [TauCeti.puiseuxField.coe_levelEmbedding 1,
        TauCeti.puiseuxField.coe_levelEmbedding p_n]
      exact (congrArg (fun d ↦ _root_.LaurentSeries.ramifiedEmbedding ℂ d _)
        (one_mul p_n).symm).trans (_root_.LaurentSeries.ramifiedEmbedding_expand 1 p_n _) |>.symm
    let P_puiseux : Polynomial (TauCeti.puiseuxField ℂ) :=
      ∏ r : Fin n, (Polynomial.X - Polynomial.C (puiseuxRootsOfBranch δ hn' r))
    have hP_deg : P_puiseux.natDegree = n := by
      dsimp [P_puiseux]
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]; simp
    have hP_mon : P_puiseux.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hP_coeff : ∀ j ∈ Finset.range n,
        P_puiseux.coeff j =
          eₙ (taylorSeriesAlgHom (0 : ℂ)
            (ofAnalyticAt (fun s ↦ (W_poly s).coeff j) (hW_an j)) : LaurentSeries ℂ) := by
      intro j _
      let Φ : PowerSeries ℂ →+* TauCeti.puiseuxField ℂ :=
        eₙ.toRingHom.comp (IsScalarTower.toAlgHom ℂ (PowerSeries ℂ) (LaurentSeries ℂ)).toRingHom
      have hmap : P_puiseux =
          (∏ r : Fin n, (Polynomial.X - Polynomial.C
            (taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt (y_conj r) (hy_conj r))))).map Φ := by
        dsimp [P_puiseux]; rw [Polynomial.map_prod]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; congr 1
        dsimp [Φ, eₙ, p_n, puiseuxRootsOfBranch]; rw [hyconj_series r]
      rw [hmap, Polynomial.coeff_map]; dsimp [Φ, eₙ]; congr 1
      have hprod_S : ∀ (S : Finset (Fin n)) (k : ℕ),
          (∏ r ∈ S, (Polynomial.X - Polynomial.C
              (taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt (y_conj r) (hy_conj r))))).coeff k =
            taylorSeriesAlgHom (0 : ℂ)
              (ofAnalyticAt
                (fun s ↦ (∏ r ∈ S, (Polynomial.X - Polynomial.C (y_conj r s))).coeff k)
                (analyticAt_coeff_finset_prod S y_conj (fun r _ ↦ hy_conj r) k)) := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          intro k; simp only [Finset.prod_empty, Polynomial.coeff_one]
          split_ifs with hk0
          · subst hk0; symm
            exact (congrArg (taylorSeriesAlgHom (0 : ℂ))
              (ofAnalyticAt_one (𝕜 := ℂ) (a := (0 : ℂ)))).trans (map_one _)
          · symm
            exact (congrArg (taylorSeriesAlgHom (0 : ℂ))
              (ofAnalyticAt_zero (𝕜 := ℂ) (a := (0 : ℂ)))).trans (map_zero _)
        | @insert a S ha ih =>
          intro k
          have hS_an : ∀ m : ℕ, AnalyticAt ℂ
              (fun s : ℂ ↦ (∏ r ∈ S, (Polynomial.X - Polynomial.C (y_conj r s))).coeff m) 0 :=
            fun m ↦ analyticAt_coeff_finset_prod S y_conj (fun r _ ↦ hy_conj r) m
          have h1_an : AnalyticAt ℂ
              (fun s : ℂ ↦ if k = 0 then 0 else
                (∏ r ∈ S, (Polynomial.X - Polynomial.C (y_conj r s))).coeff (k - 1)) 0 := by
            split_ifs; exacts [analyticAt_const, hS_an (k - 1)]
          have hrec_eq :
              ofAnalyticAt
                (fun s ↦ (∏ r ∈ insert a S, (Polynomial.X - Polynomial.C (y_conj r s))).coeff k)
                (analyticAt_coeff_finset_prod (insert a S) y_conj (fun r _ ↦ hy_conj r) k) =
              ofAnalyticAt
                (fun s : ℂ ↦ if k = 0 then 0 else
                  (∏ r ∈ S, (Polynomial.X - Polynomial.C (y_conj r s))).coeff (k - 1)) h1_an -
              ofAnalyticAt (y_conj a) (hy_conj a) *
                ofAnalyticAt
                  (fun s : ℂ ↦ (∏ r ∈ S, (Polynomial.X - Polynomial.C (y_conj r s))).coeff k)
                  (hS_an k) := by
            rw [← ofAnalyticAt_mul, ← ofAnalyticAt_sub]
            refine ofAnalyticAt_congr (.of_forall fun s ↦ ?_)
            dsimp only [Pi.sub_apply, Pi.mul_apply]
            rw [Finset.prod_insert ha, sub_mul, Polynomial.coeff_sub, Polynomial.C_mul',
              AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
            cases k with
            | zero => simp
            | succ k => simp [Polynomial.coeff_X_mul]
          rw [hrec_eq, map_sub, map_mul, ← ih k, Finset.prod_insert ha, sub_mul,
            Polynomial.coeff_sub, Polynomial.C_mul', AddMonoidAlgebra.coeff_smul_apply,
            smul_eq_mul]; congr 1
          cases k with
          | zero =>
            have h0 : ofAnalyticAt
                (fun s : ℂ ↦ if (0 : ℕ) = 0 then (0 : ℂ) else
                  (∏ r ∈ S, (Polynomial.X - Polynomial.C (y_conj r s))).coeff (0 - 1)) h1_an = 0 :=
              (ofAnalyticAt_congr (.of_forall fun _ ↦ by simp)).trans
                (ofAnalyticAt_zero (𝕜 := ℂ) (a := (0 : ℂ)))
            rw [h0, map_zero (taylorSeriesAlgHom (0 : ℂ))]; simp
          | succ k =>
            rw [Polynomial.coeff_X_mul]
            have hsucc : ofAnalyticAt
                (fun s : ℂ ↦ if k + 1 = 0 then (0 : ℂ) else
                  (∏ r ∈ S, (Polynomial.X - Polynomial.C (y_conj r s))).coeff (k + 1 - 1)) h1_an =
                ofAnalyticAt
                  (fun s : ℂ ↦ (∏ r ∈ S, (Polynomial.X - Polynomial.C (y_conj r s))).coeff k)
                  (hS_an k) := ofAnalyticAt_congr (.of_forall fun _ ↦ by simp)
            rw [hsucc]; exact ih k
      exact congrArg (HahnSeries.ofPowerSeries ℤ ℂ) (hprod_S Finset.univ j)
    have heval_P : P_puiseux.eval Y = Y ^ n + ∑ j ∈ Finset.range n,
        TauCeti.puiseuxField.levelEmbedding ℂ 1
          (taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt (c j) (hc_an j)) : LaurentSeries ℂ) *
            Y ^ j := by
      rw [Polynomial.eval_eq_sum_range, hP_deg, Finset.sum_range_succ, add_comm,
        ← hP_deg, hP_mon.coeff_natDegree, one_mul]; congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [hc_coeff_eq j (hP_deg ▸ hj), hP_coeff j (hP_deg ▸ hj)]
    rw [← heval_P, Polynomial.eval_prod]; exact Finset.prod_congr rfl fun r _ ↦ by simp
  have hW_deg : ∀ s : ℂ, (W_poly s).natDegree = n := fun s ↦ by
    dsimp [W_poly]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]; simp
  have hW_mon : ∀ s : ℂ, (W_poly s).Monic := fun s ↦
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hall_c : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ j ∈ Finset.range n, c j (s ^ n) = (W_poly s).coeff j :=
    (eventually_all_finset (Finset.range n)).mpr fun j _ ↦ hc_pow j
  have hgx_spec_of : ∀ (gx : ℂ → ℂ) (hgx : AnalyticAt ℂ gx 0),
      ofAnalyticAt gx hgx = δ.param (planeCoordGerm 0) →
      gx =ᶠ[𝓝 (0 : ℂ)] fun t : ℂ ↦ t ^ n * g_u t := fun gx hgx hgx_eq ↦ by
    have h1 : ofAnalyticAt gx hgx =
        ofAnalyticAt (fun t : ℂ ↦ t ^ n * g_u t) ((analyticAt_id.pow n).mul hg_u) := by
      rw [hgx_eq, branchCoordXUnit_spec δ hn, ← hgu, uniformizer_def, ← ofAnalyticAt_pow_ℂ,
        ← ofAnalyticAt_mul]
      exact ofAnalyticAt_congr (.of_forall fun t ↦ by
        change (t - 0) ^ n * g_u t = t ^ n * g_u t; rw [sub_zero])
    exact ofAnalyticAt_eq_ofAnalyticAt_iff.mp h1
  refine ⟨c, hc_an, hc_zero, ?_, hc_roots, ?_⟩
  · intro gx gy hgx hgy hgx_eq hgy_eq
    have hgx_spec := hgx_spec_of gx hgx hgx_eq
    have hgy_spec : gy =ᶠ[𝓝 (0 : ℂ)] g_y₀ :=
      ofAnalyticAt_eq_ofAnalyticAt_iff.mp (hgy_eq.trans hgy₀.symm)
    have hτ_tendsto : Tendsto τ (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
      convert hτ_an.continuousAt.tendsto; exact hτ0.symm
    filter_upwards [hgx_spec, hgy_spec, hgv_pow, hτ_left, hτ_tendsto.eventually hall_c] with
      t hgx_t hgy_t hgv_t hleft hc_t
    have hgx_τ : gx t = τ t ^ n := by rw [hgx_t, ← hgv_t]; dsimp [τ]; ring
    rw [hgx_τ, hgy_t]
    have hpoly_eval : g_y₀ t ^ n + ∑ j ∈ Finset.range n, (W_poly (τ t)).coeff j * g_y₀ t ^ j =
        (W_poly (τ t)).eval (g_y₀ t) := by
      rw [Polynomial.eval_eq_sum_range, hW_deg, Finset.sum_range_succ, add_comm,
        ← hW_deg, (hW_mon (τ t)).coeff_natDegree, one_mul]
    rw [Finset.sum_congr rfl (fun j hj ↦ by rw [hc_t j hj]), hpoly_eval]
    dsimp [W_poly]; rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩)
      (by simp [y_conj, y_norm, rootOfUnityℂ, hleft])
  · refine ⟨y_conj, hy_conj, fun r ↦ by simp [y_conj, hy_norm0], ?_, ?_, ?_⟩
    · intro r₁ r₂ hne
      rcases ((hy_conj r₁).sub (hy_conj r₂)).eventually_eq_zero_or_eventually_ne_zero with h0 | h1
      · exfalso
        have hts : taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt (y_conj r₁) (hy_conj r₁)) =
            taylorSeriesAlgHom (0 : ℂ) (ofAnalyticAt (y_conj r₂) (hy_conj r₂)) := by
          rw [← sub_eq_zero, ← map_sub, ← ofAnalyticAt_sub,
            ofAnalyticAt_congr (g := (0 : ℂ → ℂ)) (hg := analyticAt_const) h0,
            ofAnalyticAt_zero, map_zero]
        rw [hyconj_series r₁, hyconj_series r₂] at hts
        apply hne (puiseuxRootsOfBranch_injective δ hn _)
        change TauCeti.puiseuxField.levelEmbedding ℂ ⟨n, hn⟩
            (HahnSeries.ofPowerSeries ℤ ℂ
              (PowerSeries.rescale (rootOfUnityℂ n r₁) (branchNormSeries δ hn))) =
          TauCeti.puiseuxField.levelEmbedding ℂ ⟨n, hn⟩
            (HahnSeries.ofPowerSeries ℤ ℂ
              (PowerSeries.rescale (rootOfUnityℂ n r₂) (branchNormSeries δ hn)))
        rw [hts]
      · filter_upwards [h1] with s hs; exact sub_ne_zero.mp hs
    · filter_upwards [hall_c] with s hc_s y
      have heval :
          y ^ n + ∑ j ∈ Finset.range n, (W_poly s).coeff j * y ^ j = (W_poly s).eval y := by
        rw [Polynomial.eval_eq_sum_range, hW_deg, Finset.sum_range_succ, add_comm, ← hW_deg,
          (hW_mon s).coeff_natDegree, one_mul]
      rw [Finset.sum_congr rfl (fun j hj ↦ by rw [hc_s j hj]), heval]
      dsimp [W_poly]; rw [Polynomial.eval_prod]; exact Finset.prod_congr rfl fun r _ ↦ by simp
    · intro g hg hmem r
      obtain ⟨gx, hgx, hgx_eq⟩ := exists_ofAnalyticAt (δ.param (planeCoordGerm 0))
      have hgx_spec := hgx_spec_of gx hgx hgx_eq
      have hgx0 : gx 0 = 0 := by
        have h0 : eval 0 (δ.param (planeCoordGerm 0)) = 0 := by
          rw [← localEval_analyticGerms, localEval_map, localEval_analyticGerms,
            planeCoordGerm_def, eval_coordGerm]
        rwa [← hgx_eq, eval_ofAnalyticAt] at h0
      have hgy0 : g_y₀ 0 = 0 := by
        have h0 : eval 0 (δ.param (planeCoordGerm 1)) = 0 := by
          rw [← localEval_analyticGerms, localEval_map, localEval_analyticGerms,
            planeCoordGerm_def, eval_coordGerm]
        rwa [← hgy₀, eval_ofAnalyticAt] at h0
      have hg_pair : AnalyticAt ℂ (fun t : ℂ ↦ ![gx t, g_y₀ t]) 0 :=
        AnalyticAt.pi fun i ↦ by fin_cases i <;> assumption
      have hg_pair0 : (![gx 0, g_y₀ 0] : Fin 2 → ℂ) = 0 := by
        ext i; fin_cases i <;> simp [hgx0, hgy0]
      have hpull : pullbackAlgHom (fun t : ℂ ↦ ![gx t, g_y₀ t]) hg_pair hg_pair0 = δ.param :=
        planeGerm_algHom_ext ((pullback_planeCoordGerm_general hg_pair hg_pair0 0).trans hgx_eq)
          ((pullback_planeCoordGerm_general hg_pair hg_pair0 1).trans hgy₀)
      have hg0_t : ∀ᶠ t in 𝓝 (0 : ℂ), g ![gx t, g_y₀ t] = 0 := by
        have h0 :
            pullbackAlgHom (fun t : ℂ ↦ ![gx t, g_y₀ t]) hg_pair hg_pair0
              (ofAnalyticAt g hg) = 0 := by
          rw [hpull]; exact (AnalyticBranch.mem_branchPrime_iff δ).mp hmem
        rw [pullbackAlgHom_apply, pullback_ofAnalyticAt, ← ofAnalyticAt_zero] at h0
        exact ofAnalyticAt_eq_ofAnalyticAt_iff.mp h0
      let σ_s : ℂ → ℂ := fun s ↦ τ_inv (rootOfUnityℂ n r * s)
      have hσ_tend : Tendsto σ_s (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
        have hcont : ContinuousAt σ_s 0 := hτ_inv_an.continuousAt.comp_of_eq
          ((continuous_const.mul continuous_id).continuousAt) (mul_zero _)
        simpa [σ_s, hτ_inv0] using hcont.tendsto
      have hτ_right : ∀ᶠ w in 𝓝 (0 : ℂ), τ (τ_inv w) = w := by
        have h1 := hτ_deriv'.eventually_right_inverse; rwa [hτ0] at h1
      have hrot_tend : Tendsto (fun s : ℂ ↦ rootOfUnityℂ n r * s) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
        have hcont : ContinuousAt (fun s : ℂ ↦ rootOfUnityℂ n r * s) 0 :=
          (continuous_const.mul continuous_id).continuousAt
        simpa using hcont.tendsto
      filter_upwards [hσ_tend.eventually (hg0_t.and (hgx_spec.and hgv_pow)),
        hrot_tend.eventually hτ_right] with s ⟨hg_s, hgx_s, hgv_s⟩ hright_s
      have hsn_eq : gx (σ_s s) = s ^ n := by
        calc gx (σ_s s) = σ_s s ^ n * g_u (σ_s s) := hgx_s
          _ = (σ_s s * g_v (σ_s s)) ^ n := by rw [← hgv_s]; ring
          _ = (rootOfUnityℂ n r * s) ^ n := by
              rw [show σ_s s * g_v (σ_s s) = τ (σ_s s) from rfl, hright_s]
          _ = s ^ n := by rw [mul_pow, rootOfUnityℂ_pow_eq_one hn r, one_mul]
      dsimp [y_conj, y_norm, σ_s] at hsn_eq hg_s ⊢; rwa [← hsn_eq]

end WeierstrassAndGenerators
end AlgebraicGeometry
