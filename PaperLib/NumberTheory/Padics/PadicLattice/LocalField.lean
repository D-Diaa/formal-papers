/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Padics.PadicLattice.Basic
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.Monogenic
public import TauCeti.NumberTheory.LocalField.WorkedExamples.TriadicSqrtThree

import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.NumberTheory.LocalField.Eisenstein.TotallyRamified
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.NumberTheory.LocalField.Norm.Basic
import TauCeti.NumberTheory.LocalField.Unramified.Basic

/-!
# Spectral Norms and Orthogonal Integral Bases of Local-Field Extensions

The spectral norm on a finite compatible extension `K / ℚ_[p]` extends the normalized `p`-adic
absolute value on `ℚ_[p]` and satisfies `|x|_p = |N_{K/ℚ_p}(x)|_p^{1/[K:ℚ_p]}`. Equipping `K`
with this norm via the type synonym `PaperLib.PadicLattice.WithPadicNorm K p` yields a
finite-dimensional ultrametric `ℚ_[p]`-Banach space whose closed unit ball `{v | ‖v‖ ≤ 1}` is the
ring of integers `𝒪[K]`.

Every uniformizer `ϖ` of `𝒪[K]` has spectral norm `p^{-1/e}` where `e = e(K/ℚ_p)` is the
absolute ramification index, so the powers `1, ϖ, …, ϖ^{e-1}` have strictly decreasing norms
strictly above `|p|_p = p^{-1}`. When `K / ℚ_[p]` is totally ramified, `1, ϖ, …, ϖ^{e-1}` form an
orthogonal `ℚ_[p]`-basis of `WithPadicNorm K p` and a `ℤ_[p]`-basis of the unit ball. For a
general finite extension `K / ℚ_[p]` of residue degree `f = f(K/ℚ_p)`, lifting any `𝔽_p`-basis of
the residue field `𝓀[K]` to units `s_0, …, s_{f-1} ∈ 𝒪[K]ˣ` yields an orthogonal `ℚ_[p]`-basis
`{s_i ϖ^j}_{i < f, j < e}` whose `ℤ_[p]`-span is `{v | ‖v‖ ≤ 1}`.

## Main declarations

* `PaperLib.PadicLattice.padicExtNorm`: spectral norm on a finite compatible extension `K / ℚ_[p]`.
* `PaperLib.PadicLattice.WithPadicNorm`, `PaperLib.PadicLattice.toWithPadicNorm`,
  `PaperLib.PadicLattice.toWithPadicNormLinearEquiv`: type synonym carrying `NormedAddCommGroup`,
  `NormedSpace ℚ_[p]`, `IsUltrametricDist`, `Module ℤ_[p]`, and `IsScalarTower ℤ_[p] ℚ_[p]`.
* `PaperLib.PadicLattice.padicExtNorm_eq_norm_rpow`: field-norm formula
  `padicExtNorm K p x = ‖Algebra.norm ℚ_[p] x‖ ^ (1 / (Module.finrank ℚ_[p] K : ℝ))`.
* `PaperLib.PadicLattice.padicExtNorm_uniformizer`,
  `PaperLib.PadicLattice.padicExtNorm_uniformizer_strictAnti`,
  `PaperLib.PadicLattice.padicExtNorm_natCast_prime_lt_uniformizer_pow`: uniformizer spectral norm
  `p^{-1/e}` and strict monotonicity of uniformizer powers above `|p|_p`.
* `PaperLib.PadicLattice.isOrthogonalBasis_totallyRamified_pow`,
  `PaperLib.PadicLattice.span_integerRing_totallyRamified_pow`: orthogonal `ℚ_[p]`-basis and
  `ℤ_[p]`-integral basis `{ϖ^j}` for totally ramified extensions.
* `PaperLib.PadicLattice.exists_isOrthogonalBasis_integerRing`: orthogonal `ℚ_[p]`-basis and
  `ℤ_[p]`-integral basis `{s_i ϖ^j}` for general finite local-field extensions `K / ℚ_[p]`.
* `PaperLib.PadicLattice.padicExtNorm_padic`,
  `PaperLib.PadicLattice.isOrthogonalBasis_triadicSqrtThree`,
  `PaperLib.PadicLattice.span_integerRing_triadicSqrtThree`,
  `PaperLib.PadicLattice.padicExtNorm_triadicSqrtThree_add_mul`: concrete instances on `ℚ_[p]` and
  `TauCeti.TriadicSqrtThree`.

## References

* A. Weil, *Basic Number Theory*, Springer, 1967, Chapter I, §§3–4.
* J.-P. Serre, *Local Fields*, Springer, 1979, Chapter II, §2 and Chapter III, §§5–6.
* J. Neukirch, *Algebraic Number Theory*, Springer, 1999, Chapter II, §§4–6.
-/

public section
noncomputable section

open Filter Function IsLocalRing Metric Module Set Submodule TauCeti ValuativeRel
open scoped IntermediateField NNReal

namespace PaperLib.PadicLattice

/-! ### 1. Spectral norm on finite extensions of `ℚ_[p]` -/

section SpectralNorm

/-- The spectral norm on a finite compatible extension `K` of `ℚ_[p]`, extending the normalized
`p`-adic absolute value on `ℚ_[p]`. -/
@[expose]
def padicExtNorm (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] [TauCeti.FinitePadicExtension K p]
    (x : K) : ℝ :=
  @norm K (TauCeti.algebraicExtensionNormedField ℚ_[p] K).toNorm x

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime] [TauCeti.FinitePadicExtension K p]

/-- Unfolding lemma expressing `padicExtNorm` via `TauCeti.algebraicExtensionNormedField`. -/
theorem padicExtNorm_def (x : K) :
    padicExtNorm K p x = @norm K (TauCeti.algebraicExtensionNormedField ℚ_[p] K).toNorm x :=
  rfl

/-- The spectral norm of `0` is `0`. -/
@[simp]
theorem padicExtNorm_zero : padicExtNorm K p 0 = 0 := by
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] K
  exact norm_zero

/-- The spectral norm of `1` is `1`. -/
@[simp]
theorem padicExtNorm_one : padicExtNorm K p 1 = 1 := by
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] K
  exact norm_one

/-- The spectral norm is nonnegative. -/
theorem padicExtNorm_nonneg (x : K) : 0 ≤ padicExtNorm K p x := by
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] K
  exact norm_nonneg x

/-- The spectral norm of a nonzero element is strictly positive. -/
theorem padicExtNorm_pos_of_ne_zero {x : K} (hx : x ≠ 0) : 0 < padicExtNorm K p x := by
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] K
  exact norm_pos_iff.2 hx

/-- The spectral norm vanishes if and only if the element is `0`. -/
@[simp]
theorem padicExtNorm_eq_zero_iff {x : K} : padicExtNorm K p x = 0 ↔ x = 0 := by
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] K
  exact norm_eq_zero

/-- The spectral norm is invariant under negation. -/
@[simp]
theorem padicExtNorm_neg (x : K) : padicExtNorm K p (-x) = padicExtNorm K p x := by
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] K
  exact norm_neg x

/-- The spectral norm is multiplicative. -/
theorem padicExtNorm_mul (x y : K) :
    padicExtNorm K p (x * y) = padicExtNorm K p x * padicExtNorm K p y := by
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] K
  exact norm_mul x y

/-- The spectral norm commutes with natural-number powers. -/
theorem padicExtNorm_pow (x : K) (n : ℕ) :
    padicExtNorm K p (x ^ n) = padicExtNorm K p x ^ n := by
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] K
  exact norm_pow x n

/-- The spectral norm commutes with inversion. -/
theorem padicExtNorm_inv (x : K) : padicExtNorm K p x⁻¹ = (padicExtNorm K p x)⁻¹ := by
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] K
  exact norm_inv x

/-- The spectral norm commutes with division. -/
theorem padicExtNorm_div (x y : K) :
    padicExtNorm K p (x / y) = padicExtNorm K p x / padicExtNorm K p y := by
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] K
  exact norm_div x y

/-- The spectral norm satisfies the ultrametric triangle inequality. -/
theorem padicExtNorm_add_le (x y : K) :
    padicExtNorm K p (x + y) ≤ max (padicExtNorm K p x) (padicExtNorm K p y) := by
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] K
  have := TauCeti.algebraicExtensionNormedField_isUltrametricDist ℚ_[p] K
  exact IsUltrametricDist.norm_add_le_max x y

/-- The spectral norm satisfies the ultrametric triangle inequality for subtraction. -/
theorem padicExtNorm_sub_le (x y : K) :
    padicExtNorm K p (x - y) ≤ max (padicExtNorm K p x) (padicExtNorm K p y) := by
  rw [sub_eq_add_neg]
  exact (padicExtNorm_add_le x (-y)).trans_eq (by rw [padicExtNorm_neg])

/-- When two elements have distinct spectral norms, the norm of their sum equals the maximum
of their norms. -/
theorem padicExtNorm_add_eq_max_of_ne {x y : K}
    (h : padicExtNorm K p x ≠ padicExtNorm K p y) :
    padicExtNorm K p (x + y) = max (padicExtNorm K p x) (padicExtNorm K p y) := by
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] K
  have := TauCeti.algebraicExtensionNormedField_isUltrametricDist ℚ_[p] K
  exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h

/-- The spectral norm restricts to the `p`-adic absolute value on `ℚ_[p]`. -/
@[simp]
theorem padicExtNorm_algebraMap (r : ℚ_[p]) :
    padicExtNorm K p (algebraMap ℚ_[p] K r) = ‖r‖ := by
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] K
  rw [padicExtNorm_def, TauCeti.algebraicExtensionNormedField_norm_algebraMap]
  exact congrArg NNReal.toReal (Padic.normalizedAbsoluteValue_eq_nnnorm p r)

/-- Scalar multiplication by `ℚ_[p]` scales the spectral norm by `‖r‖`. -/
theorem padicExtNorm_smul (r : ℚ_[p]) (x : K) :
    padicExtNorm K p (r • x) = ‖r‖ * padicExtNorm K p x := by
  rw [Algebra.smul_def, padicExtNorm_mul, padicExtNorm_algebraMap]

/-- The prime `p` has spectral norm `p⁻¹` in every finite extension `K / ℚ_[p]`. -/
@[simp]
theorem padicExtNorm_natCast_prime : padicExtNorm K p (p : K) = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K) p, padicExtNorm_algebraMap, Padic.norm_p]

/-- Order on `padicExtNorm` agrees with the valuative relation `≤ᵥ` on `K`. -/
theorem padicExtNorm_le_iff_vle (x y : K) :
    padicExtNorm K p x ≤ padicExtNorm K p y ↔ x ≤ᵥ y :=
  (TauCeti.vle_iff_algebraicExtensionNormedField_norm_le ℚ_[p] x y).symm

/-- Equality of spectral norms is equivalent to equality of canonical valuations on `K`. -/
theorem padicExtNorm_eq_iff_valuation_eq (x y : K) :
    padicExtNorm K p x = padicExtNorm K p y ↔
      ValuativeRel.valuation K x = ValuativeRel.valuation K y := by
  simp only [le_antisymm_iff, padicExtNorm_le_iff_vle, (ValuativeRel.valuation K).vle_iff_le]

/-- An element of `K` belongs to the ring of integers `𝒪[K]` if and only if its spectral norm
is at most `1`. -/
theorem mem_integerRing_iff_padicExtNorm_le_one (x : K) :
    x ∈ 𝒪[K] ↔ padicExtNorm K p x ≤ 1 := by
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] K
  have hw : ((ValuativeRel.valuation K).comap (algebraMap ℚ_[p] K)).IsEquiv
      (ValuativeRel.valuation ℚ_[p]) :=
    ValuativeRel.isEquiv ((ValuativeRel.valuation K).comap (algebraMap ℚ_[p] K))
      (ValuativeRel.valuation ℚ_[p])
  rw [padicExtNorm_def (K := K) (p := p) x,
    TauCeti.algebraicExtensionNormedField_norm_le_one_iff (K := ℚ_[p]) (M := K) hw x]
  exact Valuation.mem_integer_iff (ValuativeRel.valuation K) x

/-- An element of `𝒪[K]` is a unit of `𝒪[K]` if and only if its spectral norm equals `1`. -/
theorem isUnit_integerRing_iff_padicExtNorm_eq_one (x : 𝒪[K]) :
    IsUnit x ↔ padicExtNorm K p (x : K) = 1 := by
  have heq := padicExtNorm_eq_iff_valuation_eq (K := K) (p := p) (x : K) 1
  rw [(Valuation.integer.integers (ValuativeRel.valuation K)).isUnit_iff_valuation_eq_one,
    ← map_one (ValuativeRel.valuation K)]
  change ValuativeRel.valuation K (x : K) = ValuativeRel.valuation K 1 ↔
    padicExtNorm K p (x : K) = 1
  rw [← heq, padicExtNorm_one]

/-- An element of `𝒪[K]` belongs to the maximal ideal `𝓂[K]` if and only if its spectral norm is
strictly less than `1`. -/
theorem mem_maximalIdeal_iff_padicExtNorm_lt_one (x : 𝒪[K]) :
    x ∈ IsLocalRing.maximalIdeal 𝒪[K] ↔ padicExtNorm K p (x : K) < 1 := by
  have hunit := isUnit_integerRing_iff_padicExtNorm_eq_one (K := K) (p := p) x
  have hmem := (mem_integerRing_iff_padicExtNorm_le_one (K := K) (p := p) (x : K)).1 x.2
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunit]
  exact ⟨fun h ↦ lt_of_le_of_ne hmem h, ne_of_lt⟩

end SpectralNorm

/-! ### 2. Normed-space synonym `WithPadicNorm` -/

section WithPadicNorm

/-- Type synonym for a finite local-field extension `K` of `ℚ_[p]` equipped with the spectral
norm extending the `p`-adic norm on `ℚ_[p]`. -/
@[expose]
def WithPadicNorm (K : Type*) (_p : ℕ) : Type _ := K

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [Algebra ℚ_[p] K]
  [Algebra.IsAlgebraic ℚ_[p] K]

@[instance_reducible]
instance instNormedAddCommGroupWithPadicNorm : NormedAddCommGroup (WithPadicNorm K p) where
  toAddCommGroup := (inferInstance : AddCommGroup K)
  norm := @norm K (TauCeti.algebraicExtensionNormedField ℚ_[p] K).toNorm
  dist := @dist K (TauCeti.algebraicExtensionNormedField ℚ_[p] K).toPseudoMetricSpace.toDist
  dist_self := (TauCeti.algebraicExtensionNormedField ℚ_[p] K).dist_self
  dist_comm := (TauCeti.algebraicExtensionNormedField ℚ_[p] K).dist_comm
  dist_triangle := (TauCeti.algebraicExtensionNormedField ℚ_[p] K).dist_triangle
  edist := (TauCeti.algebraicExtensionNormedField ℚ_[p] K).edist
  edist_dist := (TauCeti.algebraicExtensionNormedField ℚ_[p] K).edist_dist
  eq_of_dist_eq_zero := (TauCeti.algebraicExtensionNormedField ℚ_[p] K).eq_of_dist_eq_zero
  dist_eq := (TauCeti.algebraicExtensionNormedField ℚ_[p] K).dist_eq

@[instance_reducible]
instance instNormedSpaceWithPadicNorm : NormedSpace ℚ_[p] (WithPadicNorm K p) where
  smul r x := @id (WithPadicNorm K p) (algebraMap ℚ_[p] K r * @id K x)
  one_smul x := by
    change algebraMap ℚ_[p] K 1 * @id K x = @id K x
    rw [map_one, one_mul]
  mul_smul r s x := by
    change algebraMap ℚ_[p] K (r * s) * @id K x =
      algebraMap ℚ_[p] K r * (algebraMap ℚ_[p] K s * @id K x)
    rw [map_mul, mul_assoc]
  smul_zero r := by
    change algebraMap ℚ_[p] K r * 0 = 0
    rw [mul_zero]
  smul_add r x y := by
    change algebraMap ℚ_[p] K r * (@id K x + @id K y) =
      algebraMap ℚ_[p] K r * @id K x + algebraMap ℚ_[p] K r * @id K y
    rw [mul_add]
  add_smul r s x := by
    change algebraMap ℚ_[p] K (r + s) * @id K x =
      algebraMap ℚ_[p] K r * @id K x + algebraMap ℚ_[p] K s * @id K x
    rw [map_add, add_mul]
  zero_smul x := by
    change algebraMap ℚ_[p] K 0 * @id K x = 0
    rw [map_zero, zero_mul]
  norm_smul_le r x := by
    let _ : NormedField K := TauCeti.algebraicExtensionNormedField ℚ_[p] K
    change ‖algebraMap ℚ_[p] K r * @id K x‖ ≤ ‖r‖ * ‖@id K x‖
    rw [norm_mul, TauCeti.algebraicExtensionNormedField_norm_algebraMap]
    exact le_of_eq (congrArg (· * ‖@id K x‖) (congrArg NNReal.toReal
      (Padic.normalizedAbsoluteValue_eq_nnnorm p r)))

instance instIsUltrametricDistWithPadicNorm : IsUltrametricDist (WithPadicNorm K p) :=
  TauCeti.algebraicExtensionNormedField_isUltrametricDist ℚ_[p] K

@[instance_reducible]
instance instModulePadicIntWithPadicNorm : Module ℤ_[p] (WithPadicNorm K p) :=
  Module.compHom (WithPadicNorm K p) (algebraMap ℤ_[p] ℚ_[p])

instance instIsScalarTowerPadicIntWithPadicNorm :
    IsScalarTower ℤ_[p] ℚ_[p] (WithPadicNorm K p) :=
  ⟨fun c r v ↦ by
    change (algebraMap ℤ_[p] ℚ_[p] c * r) • v = algebraMap ℤ_[p] ℚ_[p] c • (r • v)
    rw [mul_smul]⟩

variable (K p) in
/-- Canonical additive equivalence between `K` and `WithPadicNorm K p`. -/
@[expose]
def toWithPadicNorm : K ≃+ WithPadicNorm K p where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

variable (K p) in
/-- Canonical `ℚ_[p]`-linear equivalence between `K` and `WithPadicNorm K p`. -/
@[expose]
def toWithPadicNormLinearEquiv : K ≃ₗ[ℚ_[p]] WithPadicNorm K p where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    rw [Algebra.smul_def]
    rfl

instance instModuleFiniteWithPadicNorm [Module.Finite ℚ_[p] K] :
    Module.Finite ℚ_[p] (WithPadicNorm K p) :=
  Module.Finite.equiv (toWithPadicNormLinearEquiv K p)

instance instCompleteSpaceWithPadicNorm [Module.Finite ℚ_[p] K] :
    CompleteSpace (WithPadicNorm K p) := by
  let nf : NormedField K := TauCeti.algebraicExtensionNormedField ℚ_[p] K
  have hK : @CompleteSpace K nf.toUniformSpace :=
    TauCeti.algebraicExtensionNormedField_completeSpace ℚ_[p] K
  exact ⟨fun hf ↦ hK.complete hf⟩

/-- Coercing `toWithPadicNormLinearEquiv` to a function yields `toWithPadicNorm`. -/
@[simp]
theorem coe_toWithPadicNormLinearEquiv :
    ⇑(toWithPadicNormLinearEquiv K p) = toWithPadicNorm K p :=
  rfl

/-- Coercing the inverse of `toWithPadicNormLinearEquiv` yields `(toWithPadicNorm K p).symm`. -/
@[simp]
theorem coe_toWithPadicNormLinearEquiv_symm :
    ⇑(toWithPadicNormLinearEquiv K p).symm = (toWithPadicNorm K p).symm :=
  rfl

/-- `toWithPadicNorm` intertwines `ℚ_[p]`-scalar multiplication. -/
@[simp]
theorem toWithPadicNorm_smul (r : ℚ_[p]) (x : K) :
    toWithPadicNorm K p (r • x) = r • toWithPadicNorm K p x := by
  rw [Algebra.smul_def]
  rfl

/-- The inverse of `toWithPadicNorm` intertwines `ℚ_[p]`-scalar multiplication. -/
@[simp]
theorem symm_toWithPadicNorm_smul (r : ℚ_[p]) (v : WithPadicNorm K p) :
    (toWithPadicNorm K p).symm (r • v) = r • (toWithPadicNorm K p).symm v := by
  rw [Algebra.smul_def]
  rfl

/-- The `ℚ_[p]`-dimension of `WithPadicNorm K p` equals `[K : ℚ_[p]]`. -/
@[simp]
theorem finrank_withPadicNorm :
    Module.finrank ℚ_[p] (WithPadicNorm K p) = Module.finrank ℚ_[p] K :=
  (toWithPadicNormLinearEquiv K p).finrank_eq.symm

end WithPadicNorm

section WithPadicNormExt

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime] [TauCeti.FinitePadicExtension K p]

/-- The norm on `WithPadicNorm K p` agrees with `padicExtNorm K p`. -/
@[simp]
theorem norm_toWithPadicNorm (x : K) :
    ‖toWithPadicNorm K p x‖ = padicExtNorm K p x :=
  rfl

/-- Evaluating `padicExtNorm` on the inverse image under `toWithPadicNorm` recovers the norm on
`WithPadicNorm K p`. -/
@[simp]
theorem padicExtNorm_symm_toWithPadicNorm (v : WithPadicNorm K p) :
    padicExtNorm K p ((toWithPadicNorm K p).symm v) = ‖v‖ :=
  rfl

end WithPadicNormExt

/-! ### 3. Field-norm formula and uniformizer norms -/

section FieldNormAndUniformizer

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime] [TauCeti.FinitePadicExtension K p]

/-- **Field-norm formula for the spectral norm**: for every `x` in a finite local-field extension
`K / ℚ_[p]`, `padicExtNorm K p x = ‖Algebra.norm ℚ_[p] x‖ ^ (1 / [K : ℚ_[p]])`. -/
theorem padicExtNorm_eq_norm_rpow (x : K) :
    padicExtNorm K p x =
      ‖Algebra.norm ℚ_[p] x‖ ^ (1 / (Module.finrank ℚ_[p] K : ℝ)) := by
  have hx : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  let pb := IntermediateField.adjoin.powerBasis hx
  have hgen : algebraMap ℚ_[p]⟮x⟯ K pb.gen = x := by
    rw [IntermediateField.adjoin.powerBasis_gen]
    rfl
  have hmin : minpoly ℚ_[p] pb.gen = minpoly ℚ_[p] x := by
    rw [← minpoly.algebraMap_eq (algebraMap ℚ_[p]⟮x⟯ K).injective pb.gen, hgen]
  have hnorm_x : ‖Algebra.norm ℚ_[p] x‖ =
      ‖(minpoly ℚ_[p] x).coeff 0‖ ^ Module.finrank ℚ_[p]⟮x⟯ K := by
    rw [Algebra.norm_eq_norm_adjoin ℚ_[p] x, ← IntermediateField.adjoin.powerBasis_gen hx,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb, hmin, norm_pow, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul]
  have hspec : padicExtNorm K p x =
      ‖(minpoly ℚ_[p] x).coeff 0‖ ^ (1 / (minpoly ℚ_[p] x).natDegree : ℝ) := by
    let _ := TauCeti.normalizedNontriviallyNormedField ℚ_[p]
    have _ := TauCeti.normalizedNormedField_completeSpace ℚ_[p]
    have _ := TauCeti.normalizedNormedField_isUltrametricDist ℚ_[p]
    have h1 := spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K := ℚ_[p]) (L := K) x
    have h2 : @norm ℚ_[p] (TauCeti.normalizedNontriviallyNormedField ℚ_[p]).toNorm
        ((minpoly ℚ_[p] x).coeff 0) = ‖(minpoly ℚ_[p] x).coeff 0‖ := by
      rw [TauCeti.normalizedNormedField_norm_def]
      exact congrArg NNReal.toReal
        (Padic.normalizedAbsoluteValue_eq_nnnorm p ((minpoly ℚ_[p] x).coeff 0))
    rw [padicExtNorm_def, TauCeti.algebraicExtensionNormedField_norm_def, h1, h2]
  have hmul : (minpoly ℚ_[p] x).natDegree * Module.finrank ℚ_[p]⟮x⟯ K =
      Module.finrank ℚ_[p] K := by
    rw [← IntermediateField.adjoin.finrank hx, Module.finrank_mul_finrank]
  have hm_ne : (Module.finrank ℚ_[p]⟮x⟯ K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hd_ne : ((minpoly ℚ_[p] x).natDegree : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (minpoly.natDegree_pos hx).ne'
  rw [hspec, hnorm_x, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), ← hmul, Nat.cast_mul]
  congr 1
  field_simp

/-- Raising a uniformizer `ϖ` of `𝒪[K]` to the absolute ramification index `e(K/ℚ_[p])` yields an
element of spectral norm `p⁻¹ = padicExtNorm K p p`. -/
theorem padicExtNorm_uniformizer_pow_ramificationIndex {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) :
    padicExtNorm K p ((ϖ : K) ^ TauCeti.absoluteRamificationIndex K p) =
      padicExtNorm K p (p : K) := by
  rw [padicExtNorm_eq_iff_valuation_eq]
  have hp_ne : (p : ℕ) ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hpval : padicValNat p p = 1 := by
    simpa only [Padic.natCastValuation_eq_padicValNat] using Padic.natCastValuation_self (p := p)
  have hv := TauCeti.valuation_natCast_eq_pow_mul_padicValNat (K := K) (p := p) hϖ hp_ne
  rw [hpval, mul_one, ← map_pow] at hv
  exact hv.symm

/-- **Uniformizer spectral norm**: any uniformizer `ϖ` of `𝒪[K]` has spectral norm
`p ^ (-1 / e)`, where `e = TauCeti.absoluteRamificationIndex K p`. -/
theorem padicExtNorm_uniformizer {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) :
    padicExtNorm K p (ϖ : K) =
      (p : ℝ) ^ (-(1 : ℝ) / (TauCeti.absoluteRamificationIndex K p : ℝ)) := by
  set e := TauCeti.absoluteRamificationIndex K p
  have he_pos : 0 < e := TauCeti.absoluteRamificationIndex_pos K p
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg p)
  have hpow : padicExtNorm K p (ϖ : K) ^ e = (p : ℝ)⁻¹ := by
    rw [← padicExtNorm_pow, padicExtNorm_uniformizer_pow_ramificationIndex hϖ,
      padicExtNorm_natCast_prime]
  have hrpow : padicExtNorm K p (ϖ : K) = ((p : ℝ)⁻¹) ^ (1 / (e : ℝ)) := by
    rw [one_div]
    exact (Real.eq_rpow_inv (padicExtNorm_nonneg _) hp_nonneg
      (Nat.cast_ne_zero.2 he_pos.ne')).2 (by rw [Real.rpow_natCast]; exact hpow)
  rw [hrpow, ← Real.rpow_neg_one (p : ℝ), ← Real.rpow_mul (Nat.cast_nonneg p)]
  ring_nf

/-- Spectral norm of a natural-number power of a uniformizer `ϖ`. -/
theorem padicExtNorm_uniformizer_pow {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (n : ℕ) :
    padicExtNorm K p ((ϖ : K) ^ n) =
      (p : ℝ) ^ (-(n : ℝ) / (TauCeti.absoluteRamificationIndex K p : ℝ)) := by
  rw [padicExtNorm_pow, padicExtNorm_uniformizer hϖ, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg p)]
  ring_nf

/-- Every uniformizer `ϖ` of `𝒪[K]` has strictly positive spectral norm. -/
theorem padicExtNorm_uniformizer_pos {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) :
    0 < padicExtNorm K p (ϖ : K) :=
  padicExtNorm_pos_of_ne_zero (fun h ↦ hϖ.ne_zero (Subtype.ext h))

/-- Every uniformizer `ϖ` of `𝒪[K]` has spectral norm strictly less than `1`. -/
theorem padicExtNorm_uniformizer_lt_one {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) :
    padicExtNorm K p (ϖ : K) < 1 := by
  rw [padicExtNorm_uniformizer hϖ]
  have hp_gt : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have he_pos : (0 : ℝ) < TauCeti.absoluteRamificationIndex K p :=
    Nat.cast_pos.2 (TauCeti.absoluteRamificationIndex_pos K p)
  exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt (div_neg_of_neg_of_pos neg_one_lt_zero he_pos)

/-- **Strict monotonicity of uniformizer powers**: the spectral norm `n ↦ padicExtNorm K p (ϖ ^ n)`
is strictly decreasing on `ℕ`. -/
theorem padicExtNorm_uniformizer_strictAnti {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) :
    StrictAnti fun n : ℕ ↦ padicExtNorm K p ((ϖ : K) ^ n) := by
  intro m n hmn
  simp only [padicExtNorm_pow]
  exact pow_lt_pow_right_of_lt_one₀ (padicExtNorm_uniformizer_pos hϖ)
    (padicExtNorm_uniformizer_lt_one hϖ) hmn

/-- The `(e - 1)`-th power of a uniformizer `ϖ` has spectral norm strictly greater than `|p|_p`. -/
theorem padicExtNorm_natCast_prime_lt_uniformizer_pow {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) :
    padicExtNorm K p (p : K) <
      padicExtNorm K p ((ϖ : K) ^ (TauCeti.absoluteRamificationIndex K p - 1)) := by
  rw [← padicExtNorm_uniformizer_pow_ramificationIndex hϖ]
  exact padicExtNorm_uniformizer_strictAnti hϖ
    (Nat.sub_lt (TauCeti.absoluteRamificationIndex_pos K p) Nat.one_pos)

end FieldNormAndUniformizer

/-! ### 4. Orthogonal integral bases of local-field extensions -/

section OrthogonalIntegralBases

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime] [TauCeti.FinitePadicExtension K p]

/-- Identification of `TauCeti.absoluteRamificationIndex K p` with
`TauCeti.ramificationIndex ℚ_[p] K`. -/
private theorem absoluteRamificationIndex_eq_ramificationIndex :
    TauCeti.absoluteRamificationIndex K p = TauCeti.ramificationIndex ℚ_[p] K := by
  have hp0 : ((p : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h1 := TauCeti.natCastValuation_eq_ramificationIndex_mul (K := ℚ_[p]) (L := K) p hp0
  rw [Padic.natCastValuation_self, mul_one] at h1
  exact (TauCeti.absoluteRamificationIndex_eq_natCastValuation K p).trans h1

/-- Lift a nonzero `c : ℚ_[p]` divided by a maximal-norm coordinate `c k` to `𝒪[ℚ_[p]]`. -/
private def unitScaleLift {ι : Type*} (c : ι → ℚ_[p]) (k : ι)
    (hk_max : ∀ i, ‖c i‖ ≤ ‖c k‖) (i : ι) : 𝒪[ℚ_[p]] :=
  (Padic.integerRingEquiv p).symm
    (Padic.lift (c i / c k) (by
      rw [norm_div]
      exact div_le_one_of_le₀ (hk_max i) (norm_nonneg _)))

private theorem coe_unitScaleLift {ι : Type*} (c : ι → ℚ_[p]) (k : ι)
    (hk_max : ∀ i, ‖c i‖ ≤ ‖c k‖) (i : ι) :
    ((unitScaleLift c k hk_max i : 𝒪[ℚ_[p]]) : ℚ_[p]) = c i / c k := by
  rw [unitScaleLift, Padic.coe_integerRingEquiv_symm_apply]
  rfl

private theorem unitScaleLift_self {ι : Type*} (c : ι → ℚ_[p]) (k : ι)
    (hk_ne : c k ≠ 0) (hk_max : ∀ i, ‖c i‖ ≤ ‖c k‖) :
    unitScaleLift c k hk_max k = 1 := by
  apply Subtype.ext
  rw [coe_unitScaleLift, div_self hk_ne, OneMemClass.coe_one]

/-- For a fixed power `ϖ ^ j`, a nontrivial `ℚ_[p]`-linear combination of `{s_i ϖ^j}_{i < f}`
factors as `c_k * U * ϖ ^ j` with `U ∈ 𝒪[K]ˣ` and `‖c_k‖ = max_i ‖c_i‖`. -/
private theorem exists_unit_mul_of_residueBasis_sum {f : ℕ} (s : Fin f → 𝒪[K]ˣ)
    (hs_li : LinearIndependent 𝓀[ℚ_[p]] (fun i ↦ IsLocalRing.residue 𝒪[K] (s i : 𝒪[K])))
    (ϖ : 𝒪[K]) (j : ℕ) {c : Fin f → ℚ_[p]} (hc : ∃ i, c i ≠ 0) :
    ∃ (k : Fin f) (U : 𝒪[K]ˣ),
      c k ≠ 0 ∧
      (∀ i, ‖c i‖ ≤ ‖c k‖) ∧
      (∑ i : Fin f, algebraMap ℚ_[p] K (c i) * ((s i : K) * (ϖ : K) ^ j)) =
        algebraMap ℚ_[p] K (c k) * ((U : 𝒪[K]) : K) * (ϖ : K) ^ j := by
  obtain ⟨i₀, hi₀⟩ := hc
  have huniv : (Finset.univ : Finset (Fin f)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  obtain ⟨k, _, hk_sup⟩ := Finset.exists_mem_eq_sup' huniv (fun i ↦ ‖c i‖)
  have hk_max : ∀ i, ‖c i‖ ≤ ‖c k‖ := fun i ↦ by
    rw [← hk_sup]
    exact Finset.le_sup' (fun m ↦ ‖c m‖) (Finset.mem_univ i)
  have hk_ne : c k ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (norm_pos_iff.2 hi₀) (hk_max i₀))
  let u := unitScaleLift c k hk_max
  let U₀ : 𝒪[K] := ∑ i : Fin f, algebraMap 𝒪[ℚ_[p]] 𝒪[K] (u i) * (s i : 𝒪[K])
  have hU₀_res : IsLocalRing.residue 𝒪[K] U₀ ≠ 0 := by
    have hres_eq : IsLocalRing.residue 𝒪[K] U₀ =
        ∑ i : Fin f, IsLocalRing.residue 𝒪[ℚ_[p]] (u i) •
          IsLocalRing.residue 𝒪[K] (s i : 𝒪[K]) := by
      simp only [U₀, map_sum, map_mul, IsLocalRing.ResidueField.algebraMap_residue,
        Algebra.smul_def]
    rw [hres_eq]
    intro h0
    have hk_res := Fintype.linearIndependent_iff.1 hs_li
      (fun i ↦ IsLocalRing.residue 𝒪[ℚ_[p]] (u i)) h0 k
    have huk1 : IsLocalRing.residue 𝒪[ℚ_[p]] (u k) = 1 := by
      dsimp only [u]
      rw [unitScaleLift_self c k hk_ne hk_max, map_one]
    exact one_ne_zero (huk1.symm.trans hk_res)
  obtain ⟨U, hU⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit U₀).1 hU₀_res
  refine ⟨k, U, hk_ne, hk_max, ?_⟩
  have hU_coe : ((U : 𝒪[K]) : K) =
      ∑ i : Fin f, algebraMap ℚ_[p] K (c i / c k) * (s i : K) := by
    rw [hU]
    simp only [U₀, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul,
      Valuation.HasExtension.val_algebraMap]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [coe_unitScaleLift]
  rw [hU_coe, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hci : algebraMap ℚ_[p] K (c i) =
      algebraMap ℚ_[p] K (c k) * algebraMap ℚ_[p] K (c i / c k) := by
    rw [← map_mul, mul_div_cancel₀ _ hk_ne]
  rw [hci]
  ring

/-- Orthogonality of a single `j`-block `{s_i ϖ^j}_{i < f}`. -/
private theorem norm_sum_residueBasis_mul_pow {f : ℕ} (s : Fin f → 𝒪[K]ˣ)
    (hs_li : LinearIndependent 𝓀[ℚ_[p]] (fun i ↦ IsLocalRing.residue 𝒪[K] (s i : 𝒪[K])))
    (ϖ : 𝒪[K]) (j : ℕ) (c : Fin f → ℚ_[p])
    (huniv : (Finset.univ : Finset (Fin f)).Nonempty) :
    ‖∑ i : Fin f, c i • toWithPadicNorm K p ((s i : K) * (ϖ : K) ^ j)‖ =
      Finset.univ.sup' huniv fun i ↦ ‖c i • toWithPadicNorm K p ((s i : K) * (ϖ : K) ^ j)‖ := by
  have hs_norm : ∀ i : Fin f, padicExtNorm K p (s i : K) = 1 := fun i ↦
    (isUnit_integerRing_iff_padicExtNorm_eq_one (s i : 𝒪[K])).1 (s i).isUnit
  have hterm_norm : ∀ i : Fin f,
      ‖c i • toWithPadicNorm K p ((s i : K) * (ϖ : K) ^ j)‖ =
        ‖c i‖ * padicExtNorm K p (ϖ : K) ^ j := by
    intro i
    rw [norm_smul, norm_toWithPadicNorm, padicExtNorm_mul, hs_norm i, one_mul, padicExtNorm_pow]
  by_cases hc : ∃ i, c i ≠ 0
  · obtain ⟨k, U, _, hk_max, hsum⟩ := exists_unit_mul_of_residueBasis_sum s hs_li ϖ j hc
    have hU_norm : padicExtNorm K p ((U : 𝒪[K]) : K) = 1 :=
      (isUnit_integerRing_iff_padicExtNorm_eq_one (U : 𝒪[K])).1 U.isUnit
    have hcoe_sum : (∑ i : Fin f, c i • toWithPadicNorm K p ((s i : K) * (ϖ : K) ^ j)) =
        toWithPadicNorm K p
          (∑ i : Fin f, algebraMap ℚ_[p] K (c i) * ((s i : K) * (ϖ : K) ^ j)) := by
      apply (toWithPadicNormLinearEquiv K p).symm.injective
      simp [Algebra.smul_def]
    have hnorm_lhs : ‖∑ i : Fin f, c i • toWithPadicNorm K p ((s i : K) * (ϖ : K) ^ j)‖ =
        ‖c k‖ * padicExtNorm K p (ϖ : K) ^ j := by
      rw [hcoe_sum, norm_toWithPadicNorm, hsum, padicExtNorm_mul, padicExtNorm_mul,
        padicExtNorm_algebraMap, hU_norm, mul_one, padicExtNorm_pow]
    rw [hnorm_lhs]
    refine le_antisymm ?_ ?_
    · rw [← hterm_norm k]
      exact Finset.le_sup' (fun i ↦ ‖c i • toWithPadicNorm K p ((s i : K) * (ϖ : K) ^ j)‖)
        (Finset.mem_univ k)
    · refine Finset.sup'_le huniv _ fun i _ ↦ ?_
      rw [hterm_norm i]
      exact mul_le_mul_of_nonneg_right (hk_max i) (pow_nonneg (padicExtNorm_nonneg (ϖ : K)) j)
  · push Not at hc
    have h0 : ∑ i : Fin f, c i • toWithPadicNorm K p ((s i : K) * (ϖ : K) ^ j) = 0 := by
      simp [hc]
    rw [h0, norm_zero]
    symm
    rcases huniv with ⟨i₀, hi₀⟩
    refine le_antisymm (Finset.sup'_le ⟨i₀, hi₀⟩ _ fun i _ ↦ by simp [hc i]) ?_
    have hi0_norm : ‖c i₀ • toWithPadicNorm K p ((s i₀ : K) * (ϖ : K) ^ j)‖ = 0 := by
      simp [hc i₀]
    rw [← hi0_norm]
    exact Finset.le_sup' (fun i ↦ ‖c i • toWithPadicNorm K p ((s i : K) * (ϖ : K) ^ j)‖) hi₀

/-- Nonzero blocks for distinct exponents `j₁ ≠ j₂ < e` have strictly distinct spectral norms. -/
private theorem norm_sum_residueBasis_mul_pow_ne {f : ℕ} (s : Fin f → 𝒪[K]ˣ)
    (hs_li : LinearIndependent 𝓀[ℚ_[p]] (fun i ↦ IsLocalRing.residue 𝒪[K] (s i : 𝒪[K])))
    {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ)
    {j₁ j₂ : Fin (TauCeti.absoluteRamificationIndex K p)} (hj : j₁ ≠ j₂)
    (c₁ c₂ : Fin f → ℚ_[p])
    (hB₁ : (∑ i : Fin f, c₁ i • toWithPadicNorm K p ((s i : K) * (ϖ : K) ^ (j₁ : ℕ))) ≠ 0)
    (hB₂ : (∑ i : Fin f, c₂ i • toWithPadicNorm K p ((s i : K) * (ϖ : K) ^ (j₂ : ℕ))) ≠ 0) :
    ‖∑ i : Fin f, c₁ i • toWithPadicNorm K p ((s i : K) * (ϖ : K) ^ (j₁ : ℕ))‖ ≠
      ‖∑ i : Fin f, c₂ i • toWithPadicNorm K p ((s i : K) * (ϖ : K) ^ (j₂ : ℕ))‖ := by
  intro heq
  have hϖ_ne : (ϖ : K) ≠ 0 := fun h ↦ hϖ.ne_zero (Subtype.ext h)
  have hc₁ : ∃ i, c₁ i ≠ 0 := by
    by_contra h
    push Not at h
    exact hB₁ (by simp [h])
  have hc₂ : ∃ i, c₂ i ≠ 0 := by
    by_contra h
    push Not at h
    exact hB₂ (by simp [h])
  obtain ⟨k₁, U₁, hk₁_ne, _, hsum₁⟩ :=
    exists_unit_mul_of_residueBasis_sum s hs_li ϖ (j₁ : ℕ) hc₁
  obtain ⟨k₂, U₂, hk₂_ne, _, hsum₂⟩ :=
    exists_unit_mul_of_residueBasis_sum s hs_li ϖ (j₂ : ℕ) hc₂
  let x₁ : K := algebraMap ℚ_[p] K (c₁ k₁) * ((U₁ : 𝒪[K]) : K) * (ϖ : K) ^ (j₁ : ℕ)
  let x₂ : K := algebraMap ℚ_[p] K (c₂ k₂) * ((U₂ : 𝒪[K]) : K) * (ϖ : K) ^ (j₂ : ℕ)
  have hx₁_ne : x₁ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ((map_ne_zero (algebraMap ℚ_[p] K)).2 hk₁_ne) ?_)
      (pow_ne_zero _ hϖ_ne)
    exact fun h ↦ U₁.ne_zero (Subtype.ext h)
  have hx₂_ne : x₂ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ((map_ne_zero (algebraMap ℚ_[p] K)).2 hk₂_ne) ?_)
      (pow_ne_zero _ hϖ_ne)
    exact fun h ↦ U₂.ne_zero (Subtype.ext h)
  have hnorm_eq : padicExtNorm K p x₁ = padicExtNorm K p x₂ := by
    have h1 : (∑ i : Fin f, c₁ i • toWithPadicNorm K p ((s i : K) * (ϖ : K) ^ (j₁ : ℕ))) =
        toWithPadicNorm K p x₁ := by
      apply (toWithPadicNormLinearEquiv K p).symm.injective
      simp [x₁, Algebra.smul_def, ← hsum₁]
    have h2 : (∑ i : Fin f, c₂ i • toWithPadicNorm K p ((s i : K) * (ϖ : K) ^ (j₂ : ℕ))) =
        toWithPadicNorm K p x₂ := by
      apply (toWithPadicNormLinearEquiv K p).symm.injective
      simp [x₂, Algebra.smul_def, ← hsum₂]
    rwa [h1, h2, norm_toWithPadicNorm, norm_toWithPadicNorm] at heq
  have hval_div :
      TauCeti.normalizedValuation K (Units.mk0 x₁ hx₁_ne / Units.mk0 x₂ hx₂_ne) = 1 := by
    rw [TauCeti.normalizedValuation_eq_one_iff, Units.val_div_eq_div_val, Units.val_mk0,
      Units.val_mk0, map_div₀, (padicExtNorm_eq_iff_valuation_eq x₁ x₂).1 hnorm_eq,
      div_self ((ValuativeRel.valuation K).ne_zero_iff.2 hx₂_ne)]
  have hval_eq : TauCeti.normalizedValuation K (Units.mk0 x₁ hx₁_ne) =
      TauCeti.normalizedValuation K (Units.mk0 x₂ hx₂_ne) :=
    div_eq_one.1 (by rwa [← map_div])
  have htoAdd := congrArg Multiplicative.toAdd hval_eq
  have hunit_val : ∀ (U : 𝒪[K]ˣ) (hU : ((U : 𝒪[K]) : K) ≠ 0),
      (TauCeti.normalizedValuation K (Units.mk0 ((U : 𝒪[K]) : K) hU)).toAdd = 0 := by
    intro U hU
    rw [toAdd_eq_zero, TauCeti.normalizedValuation_eq_one_iff]
    exact (Valuation.integer.integers (ValuativeRel.valuation K)).one_of_isUnit U.isUnit
  have hdecompose : ∀ (ck : ℚ_[p]) (hck : ck ≠ 0) (U : 𝒪[K]ˣ) (j : ℕ),
      let x := algebraMap ℚ_[p] K ck * ((U : 𝒪[K]) : K) * (ϖ : K) ^ j
      ∀ hx : x ≠ 0,
      (TauCeti.normalizedValuation K (Units.mk0 x hx)).toAdd =
        (TauCeti.absoluteRamificationIndex K p : ℤ) *
          (TauCeti.normalizedValuation ℚ_[p] (Units.mk0 ck hck)).toAdd + (j : ℤ) := by
    intro ck hck U j x hx
    have hU : ((U : 𝒪[K]) : K) ≠ 0 := fun h ↦ U.ne_zero (Subtype.ext h)
    have hmk : Units.mk0 x hx =
        Units.map (algebraMap ℚ_[p] K : ℚ_[p] →* K) (Units.mk0 ck hck) *
          Units.mk0 ((U : 𝒪[K]) : K) hU * (Units.mk0 (ϖ : K) hϖ_ne) ^ j := by
      ext
      simp [x]
    rw [hmk]
    simp only [map_mul, map_pow, toAdd_mul, toAdd_pow,
      TauCeti.toAdd_normalizedValuation_algebraMap,
      ← absoluteRamificationIndex_eq_ramificationIndex (K := K) (p := p),
      hunit_val U hU, TauCeti.normalizedValuation_irreducible hϖ, toAdd_ofAdd,
      nsmul_eq_mul, mul_one, add_zero]
  rw [hdecompose (c₁ k₁) hk₁_ne U₁ (j₁ : ℕ) hx₁_ne,
    hdecompose (c₂ k₂) hk₂_ne U₂ (j₂ : ℕ) hx₂_ne] at htoAdd
  have hmod := congrArg (fun m : ℤ ↦ m % (TauCeti.absoluteRamificationIndex K p : ℤ)) htoAdd
  rw [Int.mul_add_emod_self_left, Int.mul_add_emod_self_left,
    Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.2 j₁.isLt),
    Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.2 j₂.isLt)] at hmod
  exact hj (Fin.ext (Int.ofNat.inj hmod))

/-- In an ultrametric normed group, a finite sum whose nonzero summands have pairwise distinct
norms has norm equal to the maximum of the norms of its summands. -/
private theorem norm_sum_eq_sup'_of_pairwise_ne {ι V : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup V] [IsUltrametricDist V] (B : ι → V)
    (hpair : ∀ j₁ j₂, j₁ ≠ j₂ → B j₁ ≠ 0 → B j₂ ≠ 0 → ‖B j₁‖ ≠ ‖B j₂‖) :
    ‖∑ j : ι, B j‖ = Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖B j‖ := by
  classical
  let s_ne : Finset ι := Finset.univ.filter (fun j ↦ B j ≠ 0)
  rcases s_ne.eq_empty_or_nonempty with hs_empty | hs_ne
  · have hB0 : ∀ j, B j = 0 := by
      intro j
      by_contra h
      have hj : j ∈ s_ne := Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩
      rw [hs_empty] at hj
      exact Finset.notMem_empty j hj
    simp [hB0]
  · have hsum_filter : ∑ j : ι, B j = ∑ j ∈ s_ne, B j :=
      (Finset.sum_filter_ne_zero Finset.univ).symm
    have hs_ind : ∀ (t : Finset ι) (ht : t.Nonempty),
        (∀ j₁ ∈ t, ∀ j₂ ∈ t, j₁ ≠ j₂ → ‖B j₁‖ ≠ ‖B j₂‖) →
        ‖∑ j ∈ t, B j‖ = t.sup' ht fun j ↦ ‖B j‖ := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro ht; exact absurd rfl (Finset.nonempty_iff_ne_empty.1 ht)
      | @insert j t hj_notMem ih =>
        intro ht hpair_t
        rcases t.eq_empty_or_nonempty with rfl | ht_ne
        · simp
        · have hpair_sub : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → ‖B a‖ ≠ ‖B b‖ :=
            fun a ha b hb hab ↦ hpair_t a (Finset.mem_insert_of_mem ha)
              b (Finset.mem_insert_of_mem hb) hab
          have ih_t := ih ht_ne hpair_sub
          have hne_sum : ‖B j‖ ≠ ‖∑ x ∈ t, B x‖ := by
            rw [ih_t]
            obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_sup' ht_ne (fun x ↦ ‖B x‖)
            rw [hk_eq]
            exact hpair_t j (Finset.mem_insert_self j t) k (Finset.mem_insert_of_mem hk_mem)
              (fun hjk ↦ hj_notMem (hjk ▸ hk_mem))
          rw [Finset.sum_insert hj_notMem, Finset.sup'_insert ht_ne, ← ih_t]
          exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne_sum
    have hs_sup : ‖∑ j ∈ s_ne, B j‖ = s_ne.sup' hs_ne fun j ↦ ‖B j‖ :=
      hs_ind s_ne hs_ne fun j₁ hj₁ j₂ hj₂ hij ↦
        hpair j₁ j₂ hij (Finset.mem_filter.1 hj₁).2 (Finset.mem_filter.1 hj₂).2
    rw [hsum_filter, hs_sup]
    rcases hs_ne with ⟨j₀, hj₀⟩
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le ⟨j₀, hj₀⟩ _ fun j _ ↦ Finset.le_sup' (fun x ↦ ‖B x‖) (Finset.mem_univ j)
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      by_cases hj : B j = 0
      · rw [hj, norm_zero]
        exact (norm_nonneg (B j₀)).trans (Finset.le_sup' (fun x ↦ ‖B x‖) hj₀)
      · exact Finset.le_sup' (fun x ↦ ‖B x‖) (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)

/-- **Orthogonality criterion for residue-basis lifts**: given `s : Fin f → 𝒪[K]ˣ` whose residues
are `𝓀[ℚ_[p]]`-linearly independent (where `f = f(K/ℚ_[p])`) and a uniformizer `ϖ` of `𝒪[K]`, the
family `{s_i ϖ^j}_{i < f, j < e}` is an orthogonal `ℚ_[p]`-basis of `WithPadicNorm K p`. -/
theorem isOrthogonalBasis_of_residueBasis_mul_uniformizer_pow
    (s : Fin (TauCeti.inertiaDegree ℚ_[p] K) → 𝒪[K]ˣ)
    (hs_li : LinearIndependent 𝓀[ℚ_[p]] (fun i ↦ IsLocalRing.residue 𝒪[K] (s i : 𝒪[K])))
    {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) :
    Ultrametric.IsOrthogonalBasis ℚ_[p]
      (fun ij : Fin (TauCeti.inertiaDegree ℚ_[p] K) × Fin (TauCeti.absoluteRamificationIndex K p) ↦
        toWithPadicNorm K p ((s ij.1 : K) * (ϖ : K) ^ (ij.2 : ℕ))) := by
  classical
  have : Nonempty (Fin (TauCeti.inertiaDegree ℚ_[p] K)) :=
    Fin.pos_iff_nonempty.1 TauCeti.inertiaDegree_pos
  have : Nonempty (Fin (TauCeti.absoluteRamificationIndex K p)) :=
    Fin.pos_iff_nonempty.1 (TauCeti.absoluteRamificationIndex_pos K p)
  let α : Fin (TauCeti.inertiaDegree ℚ_[p] K) × Fin (TauCeti.absoluteRamificationIndex K p) →
      WithPadicNorm K p :=
    fun ij ↦ toWithPadicNorm K p ((s ij.1 : K) * (ϖ : K) ^ (ij.2 : ℕ))
  have hs_norm : ∀ i, padicExtNorm K p (s i : K) = 1 := fun i ↦
    (isUnit_integerRing_iff_padicExtNorm_eq_one (s i : 𝒪[K])).1 (s i).isUnit
  have hα_ne : ∀ ij, α ij ≠ 0 := by
    intro ⟨i, j⟩ h0
    have hnorm0 : ‖α (i, j)‖ = 0 := by simp [h0]
    rw [norm_toWithPadicNorm, padicExtNorm_mul, hs_norm i, one_mul, padicExtNorm_pow] at hnorm0
    exact (pow_pos (padicExtNorm_uniformizer_pos hϖ) (j : ℕ)).ne' hnorm0
  have horth : Ultrametric.IsOrthogonalFamily ℚ_[p] α := by
    rw [Ultrametric.isOrthogonalFamily_univ_iff_norm_eq]
    intro c
    let B : Fin (TauCeti.absoluteRamificationIndex K p) → WithPadicNorm K p :=
      fun j ↦ ∑ i, c (i, j) • α (i, j)
    have hB_norm : ‖∑ j, B j‖ = Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖B j‖ :=
      norm_sum_eq_sup'_of_pairwise_ne B
        fun j₁ j₂ hij h1 h2 ↦ norm_sum_residueBasis_mul_pow_ne s hs_li hϖ hij _ _ h1 h2
    rw [Fintype.sum_prod_type_right]
    change ‖∑ j, B j‖ = _
    rw [hB_norm]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      rw [norm_sum_residueBasis_mul_pow s hs_li ϖ (j : ℕ) (fun i ↦ c (i, j)) Finset.univ_nonempty]
      refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      exact Finset.le_sup' (fun ij ↦ ‖c ij • α ij‖) (Finset.mem_univ (i, j))
    · refine Finset.sup'_le Finset.univ_nonempty _ fun ⟨i, j⟩ _ ↦ ?_
      have hi_le : ‖c (i, j) • α (i, j)‖ ≤ ‖B j‖ := by
        rw [norm_sum_residueBasis_mul_pow s hs_li ϖ (j : ℕ) (fun i' ↦ c (i', j))
          Finset.univ_nonempty]
        exact Finset.le_sup' (fun i' ↦ ‖c (i', j) • α (i', j)‖) (Finset.mem_univ i)
      exact hi_le.trans (Finset.le_sup' (fun j' ↦ ‖B j'‖) (Finset.mem_univ j))
  have hli : LinearIndependent ℚ_[p] α := horth.linearIndependent hα_ne
  have hspan : Submodule.span ℚ_[p] (Set.range α) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hli, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      finrank_withPadicNorm, absoluteRamificationIndex_eq_ramificationIndex (K := K) (p := p),
      ← TauCeti.ramificationIndex_mul_inertiaDegree ℚ_[p] K, mul_comm]
  exact Ultrametric.isOrthogonalBasis_def.2 ⟨hli, hspan, horth⟩

/-- **Integral spanning criterion for residue-basis lifts**: given `s : Fin f → 𝒪[K]ˣ` whose
residues are `𝓀[ℚ_[p]]`-linearly independent (where `f = f(K/ℚ_[p])`) and a uniformizer `ϖ` of
`𝒪[K]`, the `ℤ_[p]`-span of `{s_i ϖ^j}_{i < f, j < e}` equals the closed unit ball
`{v : WithPadicNorm K p | ‖v‖ ≤ 1}`. -/
theorem span_integerRing_of_residueBasis_mul_uniformizer_pow
    (s : Fin (TauCeti.inertiaDegree ℚ_[p] K) → 𝒪[K]ˣ)
    (hs_li : LinearIndependent 𝓀[ℚ_[p]] (fun i ↦ IsLocalRing.residue 𝒪[K] (s i : 𝒪[K])))
    {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) :
    (Submodule.span ℤ_[p]
        (Set.range fun
          ij : Fin (TauCeti.inertiaDegree ℚ_[p] K) × Fin (TauCeti.absoluteRamificationIndex K p) ↦
          toWithPadicNorm K p ((s ij.1 : K) * (ϖ : K) ^ (ij.2 : ℕ))) :
        Set (WithPadicNorm K p)) =
      {v : WithPadicNorm K p | ‖v‖ ≤ 1} := by
  classical
  have : Nonempty (Fin (TauCeti.inertiaDegree ℚ_[p] K)) :=
    Fin.pos_iff_nonempty.1 TauCeti.inertiaDegree_pos
  have : Nonempty (Fin (TauCeti.absoluteRamificationIndex K p)) :=
    Fin.pos_iff_nonempty.1 (TauCeti.absoluteRamificationIndex_pos K p)
  let α : Fin (TauCeti.inertiaDegree ℚ_[p] K) × Fin (TauCeti.absoluteRamificationIndex K p) →
      WithPadicNorm K p :=
    fun ij ↦ toWithPadicNorm K p ((s ij.1 : K) * (ϖ : K) ^ (ij.2 : ℕ))
  have horth : Ultrametric.IsOrthogonalBasis ℚ_[p] α :=
    isOrthogonalBasis_of_residueBasis_mul_uniformizer_pow s hs_li hϖ
  have hs_norm : ∀ i, padicExtNorm K p (s i : K) = 1 := fun i ↦
    (isUnit_integerRing_iff_padicExtNorm_eq_one (s i : 𝒪[K])).1 (s i).isUnit
  have hα_norm : ∀ ij, ‖α ij‖ = padicExtNorm K p (ϖ : K) ^ (ij.2 : ℕ) := by
    intro ⟨i, j⟩
    simp only [α, norm_toWithPadicNorm, padicExtNorm_mul, hs_norm i, one_mul, padicExtNorm_pow]
  have hα_le : ∀ ij, ‖α ij‖ ≤ 1 := fun ij ↦ by
    rw [hα_norm]
    exact pow_le_one₀ (padicExtNorm_nonneg _) (padicExtNorm_uniformizer_lt_one hϖ).le
  ext v
  rw [SetLike.mem_coe, Set.mem_ofPred_eq, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨a, rfl⟩
    have hterm : ∀ ij, ‖a ij • α ij‖ ≤ 1 := by
      intro ij
      have hsmul : a ij • α ij = ((a ij : ℤ_[p]) : ℚ_[p]) • α ij := rfl
      rw [hsmul, norm_smul]
      calc
        ‖((a ij : ℤ_[p]) : ℚ_[p])‖ * ‖α ij‖ ≤ 1 * 1 :=
          mul_le_mul (PadicInt.norm_le_one (a ij)) (hα_le ij) (norm_nonneg (α ij)) zero_le_one
        _ = 1 := one_mul 1
    have hsum_le : ∀ (t : Finset (Fin (TauCeti.inertiaDegree ℚ_[p] K) ×
        Fin (TauCeti.absoluteRamificationIndex K p))),
        (∀ ij ∈ t, ‖a ij • α ij‖ ≤ 1) → ‖∑ ij ∈ t, a ij • α ij‖ ≤ 1 := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simp
      | @insert ij t hij ih =>
        intro ht
        rw [Finset.sum_insert hij]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · exact ht ij (Finset.mem_insert_self ij t)
        · exact ih fun x hx ↦ ht x (Finset.mem_insert_of_mem hx)
    exact hsum_le Finset.univ fun ij _ ↦ hterm ij
  · intro hv
    let b := horth.toBasis
    let c : Fin (TauCeti.inertiaDegree ℚ_[p] K) × Fin (TauCeti.absoluteRamificationIndex K p) →
        ℚ_[p] := b.repr v
    have hv_sum : ∑ ij, c ij • α ij = v := by
      have h := b.sum_repr v
      simpa [b, c] using h
    have hc_le : ∀ ij, ‖c ij‖ ≤ 1 := by
      intro ⟨i, j⟩
      have hle_v : ‖c (i, j) • α (i, j)‖ ≤ 1 := by
        have hsup := horth.norm_sum_eq_sup' Finset.univ_nonempty c
        rw [hv_sum] at hsup
        have hle := Finset.le_sup' (fun ij ↦ ‖c ij • α ij‖) (Finset.mem_univ (i, j))
        exact (hle.trans hsup.symm.le).trans hv
      by_contra hgt
      rw [not_le] at hgt
      have hck_ne : c (i, j) ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hgt
        exact absurd hgt one_pos.not_gt
      have hp_gt : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
      have hp_le : (p : ℝ) ≤ ‖c (i, j)‖ := by
        rw [Padic.norm_eq_zpow_neg_valuation hck_ne] at hgt ⊢
        have hval_ge : (1 : ℤ) ≤ -(c (i, j)).valuation := by
          by_contra hle
          rw [not_le] at hle
          have hle0 : -(c (i, j)).valuation ≤ 0 := by omega
          have h1 : (p : ℝ) ^ (-(c (i, j)).valuation) ≤ 1 := by
            simpa using (zpow_le_zpow_iff_right₀ hp_gt).2 hle0
          exact h1.not_gt hgt
        simpa using (zpow_le_zpow_iff_right₀ hp_gt).2 hval_ge
      have hr_pos : 0 < padicExtNorm K p (ϖ : K) := padicExtNorm_uniformizer_pos hϖ
      have hr_lt : padicExtNorm K p (ϖ : K) < 1 := padicExtNorm_uniformizer_lt_one hϖ
      have hpow_lt : padicExtNorm K p (ϖ : K) ^ TauCeti.absoluteRamificationIndex K p <
          padicExtNorm K p (ϖ : K) ^ (j : ℕ) :=
        pow_lt_pow_right_of_lt_one₀ hr_pos hr_lt j.isLt
      have hpe : (p : ℝ) *
          padicExtNorm K p (ϖ : K) ^ TauCeti.absoluteRamificationIndex K p = 1 := by
        rw [← padicExtNorm_pow, padicExtNorm_uniformizer_pow_ramificationIndex hϖ,
          padicExtNorm_natCast_prime, mul_inv_cancel₀ (zero_lt_one.trans hp_gt).ne']
      have h1 : (1 : ℝ) < ‖c (i, j) • α (i, j)‖ := by
        rw [norm_smul, hα_norm (i, j)]
        calc
          (1 : ℝ) = (p : ℝ) *
              padicExtNorm K p (ϖ : K) ^ TauCeti.absoluteRamificationIndex K p := hpe.symm
          _ < (p : ℝ) * padicExtNorm K p (ϖ : K) ^ (j : ℕ) :=
            mul_lt_mul_of_pos_left hpow_lt (zero_lt_one.trans hp_gt)
          _ ≤ ‖c (i, j)‖ * padicExtNorm K p (ϖ : K) ^ (j : ℕ) :=
            mul_le_mul_of_nonneg_right hp_le (pow_nonneg hr_pos.le (j : ℕ))
      linarith
    refine ⟨fun ij ↦ Padic.lift (c ij) (hc_le ij), ?_⟩
    rw [← hv_sum]
    exact Finset.sum_congr rfl fun ij _ ↦ rfl

/-- Helper giving `LinearIndependent 𝓀[ℚ_[p]]` for the constant residue family `1` when
`inertiaDegree ℚ_[p] K = 1`. -/
private theorem linearIndependent_residue_one_of_inertiaDegree_eq_one
    (hf : TauCeti.inertiaDegree ℚ_[p] K = 1) :
    LinearIndependent 𝓀[ℚ_[p]]
      (fun _ : Fin (TauCeti.inertiaDegree ℚ_[p] K) ↦
        IsLocalRing.residue 𝒪[K] ((1 : 𝒪[K]ˣ) : 𝒪[K])) := by
  have : Subsingleton (Fin (TauCeti.inertiaDegree ℚ_[p] K)) :=
    Fin.subsingleton_iff_le_one.2 hf.le
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hsum : ∑ x : Fin (TauCeti.inertiaDegree ℚ_[p] K), c x • (1 : 𝓀[K]) = c i • (1 : 𝓀[K]) :=
    Finset.sum_eq_single i (fun j _ hj ↦ absurd (Subsingleton.elim j i) hj)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)
  simp only [Units.val_one, map_one] at hc
  rw [hsum, Algebra.smul_def, mul_one] at hc
  exact (map_eq_zero_iff _ (algebraMap 𝓀[ℚ_[p]] 𝓀[K]).injective).1 hc

/-- **Totally ramified uniformizer power basis**: when `K / ℚ_[p]` is totally ramified, the powers
`1, ϖ, …, ϖ ^ ([K : ℚ_[p]] - 1)` of any uniformizer `ϖ` of `𝒪[K]` form an orthogonal `ℚ_[p]`-basis
of `WithPadicNorm K p`. -/
theorem isOrthogonalBasis_totallyRamified_pow (hKR : TauCeti.IsTotallyRamified ℚ_[p] K)
    {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) :
    Ultrametric.IsOrthogonalBasis ℚ_[p]
      (fun i : Fin (Module.finrank ℚ_[p] K) ↦ toWithPadicNorm K p ((ϖ : K) ^ (i : ℕ))) := by
  have hf : TauCeti.inertiaDegree ℚ_[p] K = 1 :=
    TauCeti.IsTotallyRamified.inertiaDegree_eq_one hKR
  have he : TauCeti.absoluteRamificationIndex K p = Module.finrank ℚ_[p] K := by
    rw [absoluteRamificationIndex_eq_ramificationIndex (K := K) (p := p)]
    exact (TauCeti.isTotallyRamified_iff_ramificationIndex_eq_finrank ℚ_[p] K).1 hKR
  let s : Fin (TauCeti.inertiaDegree ℚ_[p] K) → 𝒪[K]ˣ := fun _ ↦ 1
  have hb := isOrthogonalBasis_of_residueBasis_mul_uniformizer_pow s
    (linearIndependent_residue_one_of_inertiaDegree_eq_one hf) hϖ
  let eIdx : Fin (Module.finrank ℚ_[p] K) ≃
      Fin (TauCeti.inertiaDegree ℚ_[p] K) × Fin (TauCeti.absoluteRamificationIndex K p) :=
    { toFun := fun i ↦
        (⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one hf.symm⟩,
          ⟨i.1, Nat.lt_of_lt_of_eq i.isLt he.symm⟩)
      invFun := fun ij ↦ ⟨ij.2.1, Nat.lt_of_lt_of_eq ij.2.isLt he⟩
      left_inv := fun i ↦ Fin.ext rfl
      right_inv := fun ⟨i, j⟩ ↦ Prod.ext (Fin.ext (by omega)) (Fin.ext rfl) }
  convert hb.comp_equiv eIdx using 1
  ext i
  simp [s, eIdx]

/-- **Totally ramified integral power basis**: when `K / ℚ_[p]` is totally ramified, the
`ℤ_[p]`-span of `1, ϖ, …, ϖ ^ ([K : ℚ_[p]] - 1)` for any uniformizer `ϖ` of `𝒪[K]` is the closed
unit ball `{v : WithPadicNorm K p | ‖v‖ ≤ 1}`. -/
theorem span_integerRing_totallyRamified_pow (hKR : TauCeti.IsTotallyRamified ℚ_[p] K)
    {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) :
    (Submodule.span ℤ_[p]
        (Set.range fun i : Fin (Module.finrank ℚ_[p] K) ↦
          toWithPadicNorm K p ((ϖ : K) ^ (i : ℕ))) :
        Set (WithPadicNorm K p)) =
      {v : WithPadicNorm K p | ‖v‖ ≤ 1} := by
  have hf : TauCeti.inertiaDegree ℚ_[p] K = 1 :=
    TauCeti.IsTotallyRamified.inertiaDegree_eq_one hKR
  have he : TauCeti.absoluteRamificationIndex K p = Module.finrank ℚ_[p] K := by
    rw [absoluteRamificationIndex_eq_ramificationIndex (K := K) (p := p)]
    exact (TauCeti.isTotallyRamified_iff_ramificationIndex_eq_finrank ℚ_[p] K).1 hKR
  let s : Fin (TauCeti.inertiaDegree ℚ_[p] K) → 𝒪[K]ˣ := fun _ ↦ 1
  have hspan := span_integerRing_of_residueBasis_mul_uniformizer_pow s
    (linearIndependent_residue_one_of_inertiaDegree_eq_one hf) hϖ
  let eIdx : Fin (Module.finrank ℚ_[p] K) ≃
      Fin (TauCeti.inertiaDegree ℚ_[p] K) × Fin (TauCeti.absoluteRamificationIndex K p) :=
    { toFun := fun i ↦
        (⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one hf.symm⟩,
         ⟨i.1, Nat.lt_of_lt_of_eq i.isLt he.symm⟩)
      invFun := fun ij ↦ ⟨ij.2.1, Nat.lt_of_lt_of_eq ij.2.isLt he⟩
      left_inv := fun i ↦ Fin.ext rfl
      right_inv := fun ⟨i, j⟩ ↦ Prod.ext (Fin.ext (by omega)) (Fin.ext rfl) }
  have hrange : (Set.range fun i : Fin (Module.finrank ℚ_[p] K) ↦
      toWithPadicNorm K p ((ϖ : K) ^ (i : ℕ))) =
      Set.range fun ij : Fin (TauCeti.inertiaDegree ℚ_[p] K) ×
          Fin (TauCeti.absoluteRamificationIndex K p) ↦
        toWithPadicNorm K p ((s ij.1 : K) * (ϖ : K) ^ (ij.2 : ℕ)) := by
    rw [← eIdx.surjective.range_comp]
    simp [Function.comp_def, s, eIdx]
  rwa [hrange]

/-- **Orthogonal integral basis of a finite local-field extension**: for any finite compatible
extension `K / ℚ_[p]` with `e = TauCeti.absoluteRamificationIndex K p` and
`f = TauCeti.inertiaDegree ℚ_[p] K`, there exist units `s : Fin f → 𝒪[K]ˣ` and a uniformizer
`ϖ : 𝒪[K]` (`Irreducible ϖ`) such that `{s_i ϖ^j}_{i < f, j < e}` is an orthogonal `ℚ_[p]`-basis
of `WithPadicNorm K p` whose `ℤ_[p]`-span is `{v : WithPadicNorm K p | ‖v‖ ≤ 1}`, with equal norms
for fixed `j`, strictly decreasing norms across `j`, and `|p|_p < |s_i ϖ^{e-1}|_p`. -/
theorem exists_isOrthogonalBasis_integerRing :
    let e := TauCeti.absoluteRamificationIndex K p
    let f := TauCeti.inertiaDegree ℚ_[p] K
    ∃ (s : Fin f → 𝒪[K]ˣ) (ϖ : 𝒪[K]),
      Irreducible ϖ ∧
      Ultrametric.IsOrthogonalBasis ℚ_[p]
        (fun ij : Fin f × Fin e ↦
          toWithPadicNorm K p ((s ij.1 : K) * (ϖ : K) ^ (ij.2 : ℕ))) ∧
      (Submodule.span ℤ_[p]
          (Set.range fun ij : Fin f × Fin e ↦
            toWithPadicNorm K p ((s ij.1 : K) * (ϖ : K) ^ (ij.2 : ℕ))) :
          Set (WithPadicNorm K p)) =
        {v : WithPadicNorm K p | ‖v‖ ≤ 1} ∧
      (∀ (j : Fin e) (i₁ i₂ : Fin f),
        padicExtNorm K p ((s i₁ : K) * (ϖ : K) ^ (j : ℕ)) =
          padicExtNorm K p ((s i₂ : K) * (ϖ : K) ^ (j : ℕ))) ∧
      (∀ (i₁ i₂ : Fin f) {j₁ j₂ : Fin e}, j₁ < j₂ →
        padicExtNorm K p ((s i₂ : K) * (ϖ : K) ^ (j₂ : ℕ)) <
          padicExtNorm K p ((s i₁ : K) * (ϖ : K) ^ (j₁ : ℕ))) ∧
      (∀ i : Fin f,
        padicExtNorm K p (p : K) <
          padicExtNorm K p ((s i : K) * (ϖ : K) ^ (e - 1))) := by
  intro e f
  let bRes : Module.Basis (Fin f) 𝓀[ℚ_[p]] 𝓀[K] :=
    (Module.finBasis 𝓀[ℚ_[p]] 𝓀[K]).reindex (finCongr (TauCeti.inertiaDegree_def ℚ_[p] K).symm)
  have hs_lift : ∀ i : Fin f, ∃ u : 𝒪[K]ˣ, IsLocalRing.residue 𝒪[K] (u : 𝒪[K]) = bRes i := by
    intro i
    obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective (R := 𝒪[K]) (bRes i)
    have hne : IsLocalRing.residue 𝒪[K] x ≠ 0 := hx ▸ bRes.ne_zero i
    obtain ⟨u, hu⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit x).1 hne
    exact ⟨u, hu ▸ hx⟩
  choose s hs_res using hs_lift
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hs_li : LinearIndependent 𝓀[ℚ_[p]] (fun i ↦ IsLocalRing.residue 𝒪[K] (s i : 𝒪[K])) := by
    simpa only [hs_res] using bRes.linearIndependent
  have hs_norm : ∀ i : Fin f, padicExtNorm K p (s i : K) = 1 := fun i ↦
    (isUnit_integerRing_iff_padicExtNorm_eq_one (s i : 𝒪[K])).1 (s i).isUnit
  refine ⟨s, ϖ, hϖ, isOrthogonalBasis_of_residueBasis_mul_uniformizer_pow s hs_li hϖ,
    span_integerRing_of_residueBasis_mul_uniformizer_pow s hs_li hϖ, ?_, ?_, ?_⟩
  · intro j i₁ i₂
    simp only [padicExtNorm_mul, hs_norm, one_mul]
  · intro i₁ i₂ j₁ j₂ hj
    simp only [padicExtNorm_mul, hs_norm, one_mul]
    exact padicExtNorm_uniformizer_strictAnti hϖ hj
  · intro i
    rw [padicExtNorm_mul, hs_norm i, one_mul]
    exact padicExtNorm_natCast_prime_lt_uniformizer_pow hϖ

end OrthogonalIntegralBases

/-! ### 5. Concrete witnesses on `ℚ_[p]` and `ℚ₃(√3)` -/

section Witnesses

/-- Canonical `FinitePadicExtension ℚ_[p] p` instance for `ℚ_[p]` over itself. -/
scoped instance instFinitePadicExtensionPadic (p : ℕ) [Fact p.Prime] :
    TauCeti.FinitePadicExtension ℚ_[p] p where
  algebra := Algebra.id ℚ_[p]
  toModuleFinite := @Module.Finite.self ℚ_[p] _
  toValuativeExtension := TauCeti.valuativeExtension_self ℚ_[p]

open scoped PaperLib.PadicLattice in
/-- On `ℚ_[p]` itself, the spectral norm agrees with Mathlib's `p`-adic norm. -/
@[simp]
theorem padicExtNorm_padic (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) :
    padicExtNorm ℚ_[p] p x = ‖x‖ := by
  simpa using padicExtNorm_algebraMap (K := ℚ_[p]) (p := p) x

/-- In the tame quadratic extension `ℚ₃(√3)`, the uniformizer `√3` has spectral norm `3⁻¹/²`. -/
theorem padicExtNorm_triadicSqrtThree_sqrtThree :
    padicExtNorm TauCeti.TriadicSqrtThree 3 TauCeti.TriadicSqrtThree.sqrtThree =
      (3 : ℝ) ^ (-(1 : ℝ) / 2) := by
  have h : (TauCeti.TriadicSqrtThree.integerSqrtThree : TauCeti.TriadicSqrtThree) =
      TauCeti.TriadicSqrtThree.sqrtThree :=
    TauCeti.TriadicSqrtThree.coe_integerSqrtThree
  have he : TauCeti.absoluteRamificationIndex TauCeti.TriadicSqrtThree 3 = 2 := by
    rw [absoluteRamificationIndex_eq_ramificationIndex (K := TauCeti.TriadicSqrtThree) (p := 3),
      TauCeti.TriadicSqrtThree.ramificationIndex_eq_two]
  rw [← h, padicExtNorm_uniformizer TauCeti.TriadicSqrtThree.irreducible_integerSqrtThree, he]
  norm_num

/-- The powers `{1, √3}` form an orthogonal `ℚ_[3]`-basis of `WithPadicNorm TriadicSqrtThree 3`. -/
theorem isOrthogonalBasis_triadicSqrtThree :
    Ultrametric.IsOrthogonalBasis ℚ_[3]
      (fun i : Fin 2 ↦
        toWithPadicNorm TauCeti.TriadicSqrtThree 3
          (TauCeti.TriadicSqrtThree.sqrtThree ^ (i : ℕ))) := by
  have h := isOrthogonalBasis_totallyRamified_pow (K := TauCeti.TriadicSqrtThree) (p := 3)
    TauCeti.TriadicSqrtThree.isTotallyRamified
    TauCeti.TriadicSqrtThree.irreducible_integerSqrtThree
  let e : Fin 2 ≃ Fin (Module.finrank ℚ_[3] TauCeti.TriadicSqrtThree) :=
    finCongr TauCeti.TriadicSqrtThree.finrank_eq_two.symm
  convert h.comp_equiv e using 1
  ext i
  simp [e, TauCeti.TriadicSqrtThree.coe_integerSqrtThree]

/-- The `ℤ_[3]`-span of `{1, √3}` in `WithPadicNorm TriadicSqrtThree 3` is the closed unit ball
`{v | ‖v‖ ≤ 1}` (corresponding to `𝒪[ℚ₃(√3)] = ℤ₃[√3]`). -/
theorem span_integerRing_triadicSqrtThree :
    (Submodule.span ℤ_[3]
        (Set.range fun i : Fin 2 ↦
          toWithPadicNorm TauCeti.TriadicSqrtThree 3
            (TauCeti.TriadicSqrtThree.sqrtThree ^ (i : ℕ))) :
        Set (WithPadicNorm TauCeti.TriadicSqrtThree 3)) =
      {v : WithPadicNorm TauCeti.TriadicSqrtThree 3 | ‖v‖ ≤ 1} := by
  have h := span_integerRing_totallyRamified_pow (K := TauCeti.TriadicSqrtThree) (p := 3)
    TauCeti.TriadicSqrtThree.isTotallyRamified
    TauCeti.TriadicSqrtThree.irreducible_integerSqrtThree
  let e : Fin 2 ≃ Fin (Module.finrank ℚ_[3] TauCeti.TriadicSqrtThree) :=
    finCongr TauCeti.TriadicSqrtThree.finrank_eq_two.symm
  have hrange : (Set.range fun i : Fin 2 ↦
      toWithPadicNorm TauCeti.TriadicSqrtThree 3
        (TauCeti.TriadicSqrtThree.sqrtThree ^ (i : ℕ))) =
      Set.range fun i : Fin (Module.finrank ℚ_[3] TauCeti.TriadicSqrtThree) ↦
        toWithPadicNorm TauCeti.TriadicSqrtThree 3
          ((TauCeti.TriadicSqrtThree.integerSqrtThree : TauCeti.TriadicSqrtThree) ^ (i : ℕ)) := by
    rw [← e.symm.surjective.range_comp]
    simp [Function.comp_def, e, TauCeti.TriadicSqrtThree.coe_integerSqrtThree]
  rwa [hrange]

/-- Explicit spectral norm on `ℚ₃(√3)`: `|a + b √3|_3 = max |a|_3 (|b|_3 · 3⁻¹/²)` for all
`a, b ∈ ℚ_[3]`. -/
theorem padicExtNorm_triadicSqrtThree_add_mul (a b : ℚ_[3]) :
    padicExtNorm TauCeti.TriadicSqrtThree 3
        (algebraMap ℚ_[3] TauCeti.TriadicSqrtThree a +
          algebraMap ℚ_[3] TauCeti.TriadicSqrtThree b * TauCeti.TriadicSqrtThree.sqrtThree) =
      max ‖a‖ (‖b‖ * (3 : ℝ) ^ (-(1 : ℝ) / 2)) := by
  let α : Fin 2 → WithPadicNorm TauCeti.TriadicSqrtThree 3 :=
    fun i ↦ toWithPadicNorm TauCeti.TriadicSqrtThree 3
      (TauCeti.TriadicSqrtThree.sqrtThree ^ (i : ℕ))
  let c : Fin 2 → ℚ_[3] := ![a, b]
  have hsum : (∑ i : Fin 2, c i • α i) =
      toWithPadicNorm TauCeti.TriadicSqrtThree 3
        (algebraMap ℚ_[3] TauCeti.TriadicSqrtThree a +
          algebraMap ℚ_[3] TauCeti.TriadicSqrtThree b * TauCeti.TriadicSqrtThree.sqrtThree) := by
    apply (toWithPadicNormLinearEquiv TauCeti.TriadicSqrtThree 3).symm.injective
    simp [Fin.sum_univ_two, c, α, Algebra.smul_def]
  have horth := isOrthogonalBasis_triadicSqrtThree.norm_sum_eq_sup' Finset.univ_nonempty c
  rw [hsum, norm_toWithPadicNorm] at horth
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 2 ↦ ‖c i • α i‖) =
      max ‖c 0 • α 0‖ ‖c 1 • α 1‖ := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
      (max_le (Finset.le_sup' (fun i ↦ ‖c i • α i‖) (Finset.mem_univ 0))
        (Finset.le_sup' (fun i ↦ ‖c i • α i‖) (Finset.mem_univ 1)))
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h0 : ‖c 0 • α 0‖ = ‖a‖ := by
    simp [c, α, norm_smul]
  have h1 : ‖c 1 • α 1‖ = ‖b‖ * (3 : ℝ) ^ (-(1 : ℝ) / 2) := by
    simp [c, α, norm_smul, padicExtNorm_triadicSqrtThree_sqrtThree]
  rw [horth, hsup, h0, h1]

/-- In `ℚ₃(√3)`, `|3|_3 = 1/3 < 3⁻¹/² = |√3|_3`. -/
theorem padicExtNorm_triadicSqrtThree_three_lt_sqrtThree :
    padicExtNorm TauCeti.TriadicSqrtThree 3 (3 : TauCeti.TriadicSqrtThree) <
      padicExtNorm TauCeti.TriadicSqrtThree 3 TauCeti.TriadicSqrtThree.sqrtThree := by
  have he : TauCeti.absoluteRamificationIndex TauCeti.TriadicSqrtThree 3 = 2 := by
    rw [absoluteRamificationIndex_eq_ramificationIndex (K := TauCeti.TriadicSqrtThree) (p := 3),
      TauCeti.TriadicSqrtThree.ramificationIndex_eq_two]
  have h := padicExtNorm_natCast_prime_lt_uniformizer_pow
    (K := TauCeti.TriadicSqrtThree) (p := 3)
    TauCeti.TriadicSqrtThree.irreducible_integerSqrtThree
  rw [he] at h
  simpa [TauCeti.TriadicSqrtThree.coe_integerSqrtThree] using h

end Witnesses

end PaperLib.PadicLattice
