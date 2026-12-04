module

public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic

/-!
# Unit-Polyradius Tate Algebras: Core Constructors and Gauss Norm API

For an ultrametric normed ring `F` and `n : ℕ`, this module introduces the canonical unit-polyradius
Tate algebra `MvPowerSeries.TateAlgebra n F` (`F⟨x₁, …, xₙ⟩`) as an abbreviation for `TauCeti`'s
restricted multivariate power series subring `MvPowerSeries.IsRestricted.subring` at unit radii
`fun _ : Fin n ↦ (1 : ℝ)` and develops its core algebraic and analytic API:

1. **Constructors and coefficient extraction (`MvPowerSeries.TateAlgebra`)**:
   - `F`-linear coefficient extraction `coeff`, constant coefficient homomorphism `constantCoeff`,
     scalar embedding `C`, restricted monomials `monomial`, coordinate variables `X`, and
     coefficient extensionality `ext`.
2. **Gauss norm, norm attainment, and monomial series expansion**:
   - Direct bridges from the inherited `TauCeti` Gauss norm `‖f‖` to coefficient suprema:
     `norm_eq_iSup_coeff`, `norm_coeff_le_norm`, `norm_le_iff`, `norm_lt_iff`, `norm_C`,
     `norm_monomial`, `norm_X`, ultrametric triangle inequalities `norm_add_le_max`,
     `norm_sub_le_max`, and `norm_add_eq_max_of_ne`, constant-term norm domination
     `norm_eq_of_norm_sub_C_lt`, and unit-inverse Gauss norm `norm_units_inv`.
   - Finiteness of coefficient superlevel sets `finite_le_norm_coeff` and attainment loci
     `finite_achievesNorm`, norm attainment `exists_norm_coeff_eq_norm`, and existence and
     uniqueness of the lexicographically minimal norm-achieving multi-index
     `existsUnique_lex_min_achievesNorm` for nonzero series (`Finsupp.Lex`).
   - Unconditional monomial series expansion `hasSum_monomial_coeff` and `tsum_monomial_coeff` in
     the Gauss norm topology, continuous `F`-algebra homomorphism rigidity
     `algHom_ext_of_continuous` and `algHom_eq_iff_of_continuous`, continuous additive
     multiplicativity from monomials `map_mul_of_continuous_of_monomial`, and geometric-series
     units `isUnit_one_sub_of_norm_lt_one` and `isUnit_one_add_of_norm_lt_one`.

## Main declarations

- `MvPowerSeries.TateAlgebra`: the `n`-variable unit-polyradius Tate algebra `F⟨x₁, …, xₙ⟩`.
- `MvPowerSeries.TateAlgebra.coeff`, `MvPowerSeries.TateAlgebra.constantCoeff`,
  `MvPowerSeries.TateAlgebra.C`, `MvPowerSeries.TateAlgebra.monomial`,
  `MvPowerSeries.TateAlgebra.X`: canonical constructors and coefficient extractors.
- `MvPowerSeries.TateAlgebra.existsUnique_lex_min_achievesNorm`: unique lexicographically minimal
  multi-index attaining `‖f‖` for `f ≠ 0`.
- `MvPowerSeries.TateAlgebra.hasSum_monomial_coeff`,
  `MvPowerSeries.TateAlgebra.algHom_ext_of_continuous`,
  `MvPowerSeries.TateAlgebra.map_mul_of_continuous_of_monomial`: unconditional monomial expansion
  and continuous homomorphism principles.
- `MvPowerSeries.TateAlgebra.isUnit_one_sub_of_norm_lt_one`,
  `MvPowerSeries.TateAlgebra.isUnit_one_add_of_norm_lt_one`: geometric-series units.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MvPowerSeries

/-- The `n`-variable unit-polyradius Tate algebra `F⟨x₁, …, xₙ⟩` of strictly convergent
multivariate power series over an ultrametric normed ring `F`. -/
abbrev TateAlgebra (n : ℕ) (F : Type*) [NormedRing F] [IsUltrametricDist F] : Type _ :=
  MvPowerSeries.IsRestricted.subring (R := F) (fun _ : Fin n ↦ (1 : ℝ))

namespace TateAlgebra

/-! ### 1. Constructors, coefficient extraction, and Gauss norm API -/

section CoreAPI

variable {n : ℕ} {F : Type*} [NormedCommRing F] [IsUltrametricDist F]

/-- A formal power series `f : MvPowerSeries (Fin n) F` belongs to the unit-polyradius
restricted subring if and only if its coefficient norms tend to `0` along `cofinite`. -/
theorem mem_unitSubring_iff (f : MvPowerSeries (Fin n) F) :
    f ∈ MvPowerSeries.IsRestricted.subring (fun _ : Fin n ↦ (1 : ℝ)) ↔
      Tendsto (fun I : Fin n →₀ ℕ ↦ ‖MvPowerSeries.coeff I f‖) cofinite (𝓝 0) := by
  simp [MvPowerSeries.IsRestricted.mem_subring, MvPowerSeries.IsRestricted]

/-- The `F`-linear map extracting the `I`-th coefficient of an element of `TateAlgebra n F`. -/
noncomputable def coeff (I : Fin n →₀ ℕ) : TateAlgebra n F →ₗ[F] F where
  toFun f := MvPowerSeries.coeff I (f : MvPowerSeries (Fin n) F)
  map_add' f g := map_add (MvPowerSeries.coeff I) (f : MvPowerSeries (Fin n) F) g
  map_smul' c f := by
    rw [TauCeti.MvPowerSeries.coe_smul_isRestrictedSubring, map_smul, RingHom.id_apply]

/-- Explicit function formula for `TateAlgebra.coeff I` via `MvPowerSeries.coeff I`. -/
theorem coeff_def (I : Fin n →₀ ℕ) :
    ⇑(coeff I : TateAlgebra n F →ₗ[F] F) =
      fun f : TateAlgebra n F ↦ MvPowerSeries.coeff I (f : MvPowerSeries (Fin n) F) :=
  rfl

/-- Applying `TateAlgebra.coeff I` agrees with `MvPowerSeries.coeff I` on the underlying series. -/
theorem coeff_apply (I : Fin n →₀ ℕ) (f : TateAlgebra n F) :
    coeff I f = MvPowerSeries.coeff I (f : MvPowerSeries (Fin n) F) :=
  rfl

/-- Two series in `TateAlgebra n F` are equal if all of their coefficients agree. -/
@[ext]
theorem ext {f g : TateAlgebra n F} (h : ∀ I : Fin n →₀ ℕ, coeff I f = coeff I g) : f = g :=
  Subtype.ext (MvPowerSeries.ext h)

/-- The constant-coefficient ring homomorphism `TateAlgebra n F →+* F`. -/
noncomputable def constantCoeff : TateAlgebra n F →+* F :=
  MvPowerSeries.constantCoeff.comp
    (MvPowerSeries.IsRestricted.subring (fun _ : Fin n ↦ (1 : ℝ))).subtype

/-- Explicit coercion formula for `TateAlgebra.constantCoeff`. -/
theorem constantCoeff_def (f : TateAlgebra n F) :
    constantCoeff f = MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin n) F) :=
  rfl

/-- The zero-index coefficient `coeff 0 f` equals `constantCoeff f`. -/
@[simp, grind =]
theorem coeff_zero (f : TateAlgebra n F) : coeff 0 f = constantCoeff f :=
  MvPowerSeries.coeff_zero_eq_constantCoeff_apply (f : MvPowerSeries (Fin n) F)

/-- The `I`-th coefficient of `1 : TateAlgebra n F` is `1` when `I = 0` and `0` otherwise. -/
@[simp, grind =]
theorem coeff_one (I : Fin n →₀ ℕ) :
    coeff I (1 : TateAlgebra n F) = if I = 0 then 1 else 0 :=
  MvPowerSeries.coeff_one I

/-- The constant-series ring homomorphism `F →+* TateAlgebra n F`. -/
noncomputable def C : F →+* TateAlgebra n F :=
  algebraMap F (TateAlgebra n F)

/-- `TateAlgebra.C` is the `F`-algebra structure map `algebraMap F (TateAlgebra n F)`. -/
theorem C_def : (C : F →+* TateAlgebra n F) = algebraMap F (TateAlgebra n F) :=
  rfl

/-- Applying `TateAlgebra.C` evaluates `algebraMap F (TateAlgebra n F)`. -/
theorem C_apply (c : F) : (C c : TateAlgebra n F) = algebraMap F (TateAlgebra n F) c :=
  rfl

/-- Coercing `C c : TateAlgebra n F` to `MvPowerSeries (Fin n) F` yields `MvPowerSeries.C c`. -/
@[simp, grind =]
theorem coe_C (c : F) : ((C c : TateAlgebra n F) : MvPowerSeries (Fin n) F) = MvPowerSeries.C c :=
  rfl

/-- The constant coefficient of a constant series `C c` in `TateAlgebra n F` equals `c`. -/
@[simp, grind =]
theorem constantCoeff_C (c : F) : constantCoeff (C c : TateAlgebra n F) = c := by
  rw [constantCoeff_def, coe_C, MvPowerSeries.constantCoeff_C]

/-- The `I`-th coefficient of `C c` in `TateAlgebra n F` is `c` when `I = 0` and `0` otherwise. -/
@[simp, grind =]
theorem coeff_C (I : Fin n →₀ ℕ) (c : F) :
    coeff I (C c : TateAlgebra n F) = if I = 0 then c else 0 :=
  MvPowerSeries.coeff_C I c

/-- Left multiplication by `C c` scales every coefficient of `f : TateAlgebra n F` on the left by
`c`. -/
@[simp, grind =]
theorem coeff_C_mul (I : Fin n →₀ ℕ) (c : F) (f : TateAlgebra n F) :
    coeff I (C c * f) = c * coeff I f :=
  MvPowerSeries.coeff_C_mul I (f : MvPowerSeries (Fin n) F) c

/-- Right multiplication by `C c` scales every coefficient of `f : TateAlgebra n F` on the right by
`c`. -/
@[simp, grind =]
theorem coeff_mul_C (I : Fin n →₀ ℕ) (f : TateAlgebra n F) (c : F) :
    coeff I (f * C c) = coeff I f * c :=
  MvPowerSeries.coeff_mul_C I (f : MvPowerSeries (Fin n) F) c

/-- The restricted monomial `a x^I` in `TateAlgebra n F`. -/
noncomputable def monomial (I : Fin n →₀ ℕ) (a : F) : TateAlgebra n F :=
  ⟨MvPowerSeries.monomial I a, MvPowerSeries.isRestricted_monomial _ I a⟩

/-- Explicit subtype formula for `TateAlgebra.monomial`. -/
theorem monomial_def (I : Fin n →₀ ℕ) (a : F) :
    monomial I a = ⟨MvPowerSeries.monomial I a, MvPowerSeries.isRestricted_monomial _ I a⟩ :=
  rfl

/-- Coercing `monomial I a : TateAlgebra n F` to `MvPowerSeries (Fin n) F` yields
`MvPowerSeries.monomial I a`. -/
@[simp, grind =]
theorem coe_monomial (I : Fin n →₀ ℕ) (a : F) :
    ((monomial I a : TateAlgebra n F) : MvPowerSeries (Fin n) F) = MvPowerSeries.monomial I a :=
  rfl

/-- The monomial `monomial I 0` with zero scalar coefficient equals `0`. -/
@[simp, grind =]
theorem monomial_zero (I : Fin n →₀ ℕ) : monomial I (0 : F) = 0 :=
  Subtype.ext (map_zero (MvPowerSeries.monomial I))

/-- `monomial I` is additive in its scalar coefficient. -/
@[simp, grind =]
theorem monomial_add (I : Fin n →₀ ℕ) (a b : F) :
    monomial I (a + b) = monomial I a + monomial I b :=
  Subtype.ext (map_add (MvPowerSeries.monomial I) a b)

/-- The `J`-th coefficient of `monomial I a` in `TateAlgebra n F` is `a` when `J = I` and `0`
otherwise. -/
@[simp, grind =]
theorem coeff_monomial (I J : Fin n →₀ ℕ) (a : F) :
    coeff J (monomial I a : TateAlgebra n F) = if J = I then a else 0 :=
  MvPowerSeries.coeff_monomial J I a

/-- The constant coefficient of `monomial I a` in `TateAlgebra n F` is `a` when `I = 0` and `0`
otherwise. -/
@[simp, grind =]
theorem constantCoeff_monomial (I : Fin n →₀ ℕ) (a : F) :
    constantCoeff (monomial I a : TateAlgebra n F) = if I = 0 then a else 0 := by
  rw [← coeff_zero, coeff_monomial]
  exact if_congr eq_comm rfl rfl

/-- The `I`-th coefficient of `monomial I a` in `TateAlgebra n F` equals `a`. -/
theorem coeff_monomial_same (I : Fin n →₀ ℕ) (a : F) :
    coeff I (monomial I a : TateAlgebra n F) = a :=
  MvPowerSeries.coeff_monomial_same I a

/-- The zero-degree monomial `monomial 0 a` in `TateAlgebra n F` equals the constant series
`C a`. -/
@[simp, grind =]
theorem monomial_zero_eq_C (a : F) : monomial (0 : Fin n →₀ ℕ) a = C a :=
  Subtype.ext (MvPowerSeries.monomial_zero_eq_C_apply a)

/-- The product of two monomials in `TateAlgebra n F` adds their multi-indices and multiplies their
scalar coefficients. -/
@[simp, grind =]
theorem monomial_mul_monomial (I J : Fin n →₀ ℕ) (a b : F) :
    monomial I a * monomial J b = monomial (I + J) (a * b) :=
  Subtype.ext (MvPowerSeries.monomial_mul_monomial I J a b)

/-- The `i`-th coordinate variable `X i` in `TateAlgebra n F`. -/
noncomputable def X (i : Fin n) : TateAlgebra n F :=
  ⟨MvPowerSeries.X i, MvPowerSeries.isRestricted_monomial _ (Finsupp.single i 1) 1⟩

/-- Explicit subtype formula for `TateAlgebra.X`. -/
theorem X_def (i : Fin n) :
    (X i : TateAlgebra n F) =
      ⟨MvPowerSeries.X i, MvPowerSeries.isRestricted_monomial _ (Finsupp.single i 1) 1⟩ :=
  rfl

/-- Coercing `X i : TateAlgebra n F` to `MvPowerSeries (Fin n) F` yields `MvPowerSeries.X i`. -/
@[simp, grind =]
theorem coe_X (i : Fin n) :
    ((X i : TateAlgebra n F) : MvPowerSeries (Fin n) F) = MvPowerSeries.X i :=
  rfl

/-- The constant coefficient of every coordinate variable `X i` in `TateAlgebra n F` is `0`. -/
@[simp, grind =]
theorem constantCoeff_X (i : Fin n) : constantCoeff (X i : TateAlgebra n F) = 0 :=
  MvPowerSeries.constantCoeff_X i

/-- The `I`-th coefficient of `X i` in `TateAlgebra n F` is `1` when `I = Finsupp.single i 1` and
`0` otherwise. -/
@[simp, grind =]
theorem coeff_X (i : Fin n) (I : Fin n →₀ ℕ) :
    coeff I (X i : TateAlgebra n F) = if I = Finsupp.single i 1 then 1 else 0 :=
  MvPowerSeries.coeff_X I i

/-- Each coordinate variable `X i` equals the monic monomial `monomial (Finsupp.single i 1) 1`. -/
theorem X_eq_monomial (i : Fin n) : (X i : TateAlgebra n F) = monomial (Finsupp.single i 1) 1 :=
  Subtype.ext (MvPowerSeries.X_def (s := i))

/-- Each coordinate power `X i ^ k` equals `monomial (Finsupp.single i k) 1`. -/
theorem X_pow_eq_monomial (i : Fin n) (k : ℕ) :
    (X i : TateAlgebra n F) ^ k = monomial (Finsupp.single i k) 1 :=
  Subtype.ext (MvPowerSeries.X_pow_eq i k)

/-- The `I`-th coefficient of `X i ^ k` in `TateAlgebra n F` is `1` when `I = Finsupp.single i k`
and `0` otherwise. -/
@[simp, grind =]
theorem coeff_X_pow (i : Fin n) (k : ℕ) (I : Fin n →₀ ℕ) :
    coeff I ((X i : TateAlgebra n F) ^ k) = if I = Finsupp.single i k then 1 else 0 :=
  MvPowerSeries.coeff_X_pow I i k

/-- The product `∏ i, X i ^ I i` in `TateAlgebra n F` equals the monic monomial `monomial I 1`. -/
theorem prod_X_pow_eq_monomial (I : Fin n →₀ ℕ) :
    (∏ i : Fin n, (X i : TateAlgebra n F) ^ I i) = monomial I 1 := by
  have hgen (s : Finset (Fin n)) :
      (∏ i ∈ s, (X i : TateAlgebra n F) ^ I i) =
        monomial (∑ i ∈ s, Finsupp.single i (I i)) 1 := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ih, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  rw [hgen Finset.univ, Finsupp.univ_sum_single]

/-- Every monomial `monomial I a` factors as `C a * ∏ i, X i ^ I i`. -/
theorem monomial_eq_C_mul_prod_X_pow (I : Fin n →₀ ℕ) (a : F) :
    monomial I a = C a * ∏ i : Fin n, (X i : TateAlgebra n F) ^ I i := by
  rw [prod_X_pow_eq_monomial, ← monomial_zero_eq_C, monomial_mul_monomial, zero_add, mul_one]

/-- The Gauss norm `‖f‖` on `TateAlgebra n F` equals the supremum `⨆ I, ‖coeff I f‖`. -/
theorem norm_eq_iSup_coeff (f : TateAlgebra n F) :
    ‖f‖ = ⨆ I : Fin n →₀ ℕ, ‖coeff I f‖ := by
  rw [MvPowerSeries.norm_eq_gaussNorm]
  simp [MvPowerSeries.gaussNorm, coeff_apply]

/-- Every coefficient of `f : TateAlgebra n F` has norm bounded above by `‖f‖`. -/
theorem norm_coeff_le_norm (f : TateAlgebra n F) (I : Fin n →₀ ℕ) :
    ‖coeff I f‖ ≤ ‖f‖ :=
  MvPowerSeries.norm_coeff_le_norm f I

/-- The constant coefficient of `f : TateAlgebra n F` has norm bounded above by `‖f‖`. -/
theorem norm_constantCoeff_le (f : TateAlgebra n F) :
    ‖constantCoeff f‖ ≤ ‖f‖ :=
  MvPowerSeries.norm_constantCoeff_le f

/-- A nonnegative upper bound `‖f‖ ≤ M` holds if and only if every coefficient satisfies
`‖coeff I f‖ ≤ M`. -/
theorem norm_le_iff {f : TateAlgebra n F} {M : ℝ} (hM : 0 ≤ M) :
    ‖f‖ ≤ M ↔ ∀ I : Fin n →₀ ℕ, ‖coeff I f‖ ≤ M := by
  have _ := hM
  simpa [coeff_apply] using MvPowerSeries.norm_le_iff (f := f) (r := M)

/-- A strict upper bound `‖f‖ < M` holds if and only if every coefficient satisfies
`‖coeff I f‖ < M`. -/
theorem norm_lt_iff {f : TateAlgebra n F} {M : ℝ} :
    ‖f‖ < M ↔ ∀ I : Fin n →₀ ℕ, ‖coeff I f‖ < M := by
  simpa [coeff_apply] using MvPowerSeries.norm_lt_iff (f := f) (r := M)

/-- The Gauss norm of a constant series `C c` in `TateAlgebra n F` equals `‖c‖`. -/
@[simp, grind =]
theorem norm_C (c : F) : ‖(C c : TateAlgebra n F)‖ = ‖c‖ :=
  MvPowerSeries.norm_algebraMap_isRestrictedSubring c

/-- The Gauss norm of a monomial `monomial I a` in `TateAlgebra n F` equals `‖a‖`. -/
@[simp, grind =]
theorem norm_monomial (I : Fin n →₀ ℕ) (a : F) :
    ‖(monomial I a : TateAlgebra n F)‖ = ‖a‖ := by
  simp [monomial_def]

/-- When `‖(1 : F)‖ = 1`, each coordinate variable `X i` in `TateAlgebra n F` has Gauss norm `1`. -/
@[simp, grind =]
theorem norm_X [NormOneClass F] (i : Fin n) : ‖(X i : TateAlgebra n F)‖ = 1 :=
  MvPowerSeries.norm_X (c := fun _ : Fin n ↦ (1 : ℝ)) i

/-- Ultrametric inequality for sums in `TateAlgebra n F`. -/
theorem norm_add_le_max (f g : TateAlgebra n F) : ‖f + g‖ ≤ max ‖f‖ ‖g‖ :=
  IsUltrametricDist.norm_add_le_max f g

/-- Ultrametric inequality for differences in `TateAlgebra n F`. -/
theorem norm_sub_le_max (f g : TateAlgebra n F) : ‖f - g‖ ≤ max ‖f‖ ‖g‖ := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_add_le_max f (-g)

/-- Strict ultrametric equality for sums of elements with distinct Gauss norms in
`TateAlgebra n F`. -/
theorem norm_add_eq_max_of_ne {f g : TateAlgebra n F} (h : ‖f‖ ≠ ‖g‖) :
    ‖f + g‖ = max ‖f‖ ‖g‖ :=
  IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h

/-- If `f` is strictly closer to `C c` than `‖c‖`, then `‖f‖ = ‖c‖`. -/
theorem norm_eq_of_norm_sub_C_lt {f : TateAlgebra n F} {c : F} (hf : ‖f - C c‖ < ‖c‖) :
    ‖f‖ = ‖c‖ := by
  have heq : f = C c + (f - C c) := (add_sub_cancel _ _).symm
  have hne : ‖(C c : TateAlgebra n F)‖ ≠ ‖f - C c‖ := by
    rw [norm_C]
    exact hf.ne'
  rw [heq, norm_add_eq_max_of_ne hne, norm_C, max_eq_left hf.le]

/-- When `F` has unit identity norm and multiplicative norm, the Gauss norm of the inverse of a
unit `u : (TateAlgebra n F)ˣ` equals `‖(u : TateAlgebra n F)‖⁻¹`. -/
theorem norm_units_inv [NormOneClass F] [NormMulClass F] (u : (TateAlgebra n F)ˣ) :
    ‖(↑u⁻¹ : TateAlgebra n F)‖ = ‖(u : TateAlgebra n F)‖⁻¹ := by
  have hmul : ‖(↑u⁻¹ : TateAlgebra n F)‖ * ‖(u : TateAlgebra n F)‖ = 1 := by
    rw [← norm_mul, Units.inv_mul, norm_one]
  exact (mul_eq_one_iff_eq_inv₀ (right_ne_zero_of_mul_eq_one hmul)).mp hmul

/-- The coefficient norms of any `f : TateAlgebra n F` tend to `0` along the cofinite filter. -/
theorem tendsto_norm_coeff_cofinite (f : TateAlgebra n F) :
    Tendsto (fun I : Fin n →₀ ℕ ↦ ‖coeff I f‖) cofinite (𝓝 0) := by
  have hf : MvPowerSeries.IsRestricted (fun _ : Fin n ↦ (1 : ℝ)) (f : MvPowerSeries (Fin n) F) :=
    f.2
  simpa [MvPowerSeries.IsRestricted, coeff_apply] using hf

/-- For every `ε > 0`, only finitely many multi-indices `I` satisfy `ε ≤ ‖coeff I f‖`. -/
theorem finite_le_norm_coeff (f : TateAlgebra n F) {ε : ℝ} (hε : 0 < ε) :
    {I : Fin n →₀ ℕ | ε ≤ ‖coeff I f‖}.Finite := by
  simpa [Filter.eventually_cofinite, not_lt] using
    (tendsto_norm_coeff_cofinite f).eventually (gt_mem_nhds hε)

/-- Every series `f : TateAlgebra n F` attains its Gauss norm at some multi-index `I`. -/
theorem exists_norm_coeff_eq_norm (f : TateAlgebra n F) :
    ∃ I : Fin n →₀ ℕ, ‖coeff I f‖ = ‖f‖ :=
  MvPowerSeries.exists_norm_coeff_eq_norm f

/-- For any nonzero `f : TateAlgebra n F`, the set of multi-indices attaining `‖f‖` is finite. -/
theorem finite_achievesNorm {f : TateAlgebra n F} (hf : f ≠ 0) :
    {I : Fin n →₀ ℕ | ‖coeff I f‖ = ‖f‖}.Finite :=
  (finite_le_norm_coeff f (norm_pos_iff.mpr hf)).subset fun _ hI ↦ hI.symm.le

/-- Every nonzero `f : TateAlgebra n F` has a unique lexicographically minimal multi-index `I`
(with respect to `Finsupp.Lex (· < ·) (· < ·)`) at which `‖coeff I f‖ = ‖f‖`. -/
theorem existsUnique_lex_min_achievesNorm {f : TateAlgebra n F} (hf : f ≠ 0) :
    ∃! I : Fin n →₀ ℕ, ‖coeff I f‖ = ‖f‖ ∧
      ∀ J : Fin n →₀ ℕ, Finsupp.Lex (· < ·) (· < ·) J I → ‖coeff J f‖ < ‖f‖ := by
  classical
  have hfin := finite_achievesNorm hf
  obtain ⟨I₀, hI₀⟩ := exists_norm_coeff_eq_norm f
  have hne : (hfin.toFinset.image toLex).Nonempty :=
    ⟨toLex I₀, Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hI₀)⟩
  obtain ⟨I, hImem, hIeq⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
  have hI : ‖coeff I f‖ = ‖f‖ := hfin.mem_toFinset.mp hImem
  have hImin (J : Fin n →₀ ℕ) (hJ : Finsupp.Lex (· < ·) (· < ·) J I) : ‖coeff J f‖ < ‖f‖ := by
    refine lt_of_le_of_ne (norm_coeff_le_norm f J) fun hJeq ↦ ?_
    have hle := Finset.min'_le _ _ (Finset.mem_image_of_mem toLex (hfin.mem_toFinset.mpr hJeq))
    exact not_lt_of_ge (hIeq ▸ hle) hJ
  refine ⟨I, ⟨hI, hImin⟩, fun I' ⟨hI', hI'min⟩ ↦ ?_⟩
  rcases lt_trichotomy (toLex I') (toLex I) with hlt | heq | hgt
  · exact False.elim ((hImin I' hlt).ne hI')
  · exact ofLex_inj.mp heq
  · exact False.elim ((hI'min I hgt).ne hI)

/-- Every `f : TateAlgebra n F` is the unconditional sum of its monomials `monomial I (coeff I f)`
in the Gauss norm topology. -/
theorem hasSum_monomial_coeff (f : TateAlgebra n F) :
    HasSum (fun I : Fin n →₀ ℕ ↦ monomial I (coeff I f)) f := by
  classical
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  have hfin := finite_le_norm_coeff f (half_pos hε)
  refine ⟨hfin.toFinset, fun s hs ↦ ?_⟩
  rw [dist_eq_norm]
  refine ((norm_le_iff (half_pos hε).le).mpr fun J ↦ ?_).trans_lt (half_lt_self hε)
  rw [map_sub, map_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq]
  split_ifs with hJs
  · simp [(half_pos hε).le]
  · rw [zero_sub, norm_neg]
    by_contra! hlt
    exact hJs (hs (hfin.mem_toFinset.mpr hlt.le))

/-- Unconditional `tsum` expansion of `f : TateAlgebra n F` into its monomials. -/
theorem tsum_monomial_coeff (f : TateAlgebra n F) :
    (∑' I : Fin n →₀ ℕ, monomial I (coeff I f)) = f :=
  (hasSum_monomial_coeff f).tsum_eq

/-- Two continuous `F`-algebra homomorphisms from `TateAlgebra n F` into a Hausdorff topological
`F`-algebra `A` are equal if they agree on every coordinate variable `X i`. -/
theorem algHom_ext_of_continuous {A : Type*} [Semiring A] [TopologicalSpace A] [T2Space A]
    [Algebra F A] {Φ Ψ : TateAlgebra n F →ₐ[F] A}
    (hΦ : Continuous Φ) (hΨ : Continuous Ψ) (hX : ∀ i : Fin n, Φ (X i) = Ψ (X i)) :
    Φ = Ψ := by
  have hprod (I : Fin n →₀ ℕ) (s : Finset (Fin n)) :
      Φ (∏ i ∈ s, (X i : TateAlgebra n F) ^ I i) =
        Ψ (∏ i ∈ s, (X i : TateAlgebra n F) ^ I i) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih => rw [Finset.prod_cons, map_mul, map_mul, map_pow, map_pow, hX a, ih]
  ext f
  have hmon : (Φ.toRingHom.toAddMonoidHom ∘ fun I ↦ monomial I (coeff I f)) =
      (Ψ.toRingHom.toAddMonoidHom ∘ fun I ↦ monomial I (coeff I f)) := by
    funext I
    change Φ (monomial I (coeff I f)) = Ψ (monomial I (coeff I f))
    rw [monomial_eq_C_mul_prod_X_pow, C_apply, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes,
      hprod I Finset.univ]
  exact (hmon ▸ (hasSum_monomial_coeff f).map Φ.toRingHom.toAddMonoidHom hΦ).unique
    ((hasSum_monomial_coeff f).map Ψ.toRingHom.toAddMonoidHom hΨ)

/-- Two continuous `F`-algebra homomorphisms from `TateAlgebra n F` into a Hausdorff topological
`F`-algebra `A` coincide if and only if they agree on every coordinate variable `X i`. -/
theorem algHom_eq_iff_of_continuous {A : Type*} [Semiring A] [TopologicalSpace A] [T2Space A]
    [Algebra F A] {Φ Ψ : TateAlgebra n F →ₐ[F] A}
    (hΦ : Continuous Φ) (hΨ : Continuous Ψ) :
    Φ = Ψ ↔ ∀ i : Fin n, Φ (X i) = Ψ (X i) :=
  ⟨fun h _ ↦ h ▸ rfl, algHom_ext_of_continuous hΦ hΨ⟩

/-- A continuous additive homomorphism from `TateAlgebra n F` into a Hausdorff topological
semiring `A` with continuous multiplication (in particular, any Hausdorff topological ring) that is
multiplicative on pairs of monomials is multiplicative everywhere. -/
theorem map_mul_of_continuous_of_monomial {A : Type*} [Semiring A] [TopologicalSpace A]
    [ContinuousMul A] [T2Space A]
    (L : TateAlgebra n F →+ A) (hL : Continuous L)
    (hmon : ∀ (I J : Fin n →₀ ℕ) (a b : F),
      L (monomial I a * monomial J b) = L (monomial I a) * L (monomial J b))
    (f g : TateAlgebra n F) : L (f * g) = L f * L g := by
  have hleft (I : Fin n →₀ ℕ) (a : F) : L (monomial I a * g) = L (monomial I a) * L g := by
    have h₁ := (hasSum_monomial_coeff g).map (L.comp (AddMonoidHom.mulLeft (monomial I a)))
      (hL.comp (continuous_const_mul _))
    have h₂ := (hasSum_monomial_coeff g).map ((AddMonoidHom.mulLeft (L (monomial I a))).comp L)
      ((continuous_const_mul _).comp hL)
    have heq : (L.comp (AddMonoidHom.mulLeft (monomial I a)) ∘
          fun J ↦ monomial J (coeff J g)) =
        ((AddMonoidHom.mulLeft (L (monomial I a))).comp L ∘ fun J ↦ monomial J (coeff J g)) :=
      funext fun J ↦ hmon I J a (coeff J g)
    exact (heq ▸ h₁).unique h₂
  have h₁ := (hasSum_monomial_coeff f).map (L.comp (AddMonoidHom.mulRight g))
    (hL.comp (continuous_mul_const _))
  have h₂ := (hasSum_monomial_coeff f).map ((AddMonoidHom.mulRight (L g)).comp L)
    ((continuous_mul_const _).comp hL)
  have heq : (L.comp (AddMonoidHom.mulRight g) ∘ fun I ↦ monomial I (coeff I f)) =
      ((AddMonoidHom.mulRight (L g)).comp L ∘ fun I ↦ monomial I (coeff I f)) :=
    funext fun I ↦ hleft I (coeff I f)
  exact (heq ▸ h₁).unique h₂

/-- Over a complete ultrametric normed commutative ring `F`, if `‖r‖ < 1` in `TateAlgebra n F`,
then `1 - r` is a unit. -/
theorem isUnit_one_sub_of_norm_lt_one [CompleteSpace F] {r : TateAlgebra n F} (hr : ‖r‖ < 1) :
    IsUnit (1 - r) :=
  _root_.isUnit_one_sub_of_norm_lt_one hr

/-- Over a complete ultrametric normed commutative ring `F`, if `‖r‖ < 1` in `TateAlgebra n F`,
then `1 + r` is a unit. -/
theorem isUnit_one_add_of_norm_lt_one [CompleteSpace F] {r : TateAlgebra n F} (hr : ‖r‖ < 1) :
    IsUnit (1 + r) := by
  simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one ((norm_neg r).trans_lt hr)

end CoreAPI

end TateAlgebra

end MvPowerSeries
