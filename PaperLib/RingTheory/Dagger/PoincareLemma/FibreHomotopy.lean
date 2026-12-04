module

public import PaperLib.RingTheory.Dagger.DeRhamComplex.Cohomology

import TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates

/-!
# Zero-Evaluation Retraction and Fibre-Integration Homotopy on Washnitzer Algebras

Over a complete ultrametric normed field `K` of characteristic zero, termwise integration in a
single overconvergent coordinate preserves overconvergence (`washnitzerAlgebra.primitive`).
Combining termwise integration with exterior contraction in the ordered coordinate basis of
`washnitzerAlgebra (Option σ) K` produces an explicit cochain homotopy retracting the
overconvergent de Rham complex of `W_{σ ⊔ {*}}(K)` onto that of `W_σ(K)`:

1. **Zero-evaluation retraction and termwise `Y`-integration (`optionEvalZero`,
   `primitive_pderiv_none`)**:
   `washnitzerAlgebra.optionEvalZero` evaluates the separated coordinate `Y = X none` at `0` with
   `optionEvalZero ∘ optionC = id` and `primitive_pderiv_none : I_Y(∂_Y f) = f - ι_Y(ev_0 f)`.
2. **Fibre integration and Cartan homotopy identity (`fibreIntegration`,
   `fibreIntegrationHomotopy`, `fibreHomotopy`, `washnitzerOptionHomotopyEquiv`)**:
   In the ordered exterior basis of `W' = W_{σ ⊔ {*}}(K)`, `Omega.fibreIntegration` contracts by
   `(washnitzerBasis (Option σ) K).coord none` and integrates each exterior-basis coefficient via
   `washnitzerAlgebra.primitive (Option σ) K none`, inducing degreewise maps
   `Omega.fibreIntegrationHomotopy σ K p : ⋀[W']^(p + 1) (Omega K W') →ₗ[K] ⋀[W']^p (Omega K W')`.
   On `ExteriorAlgebra W' (Omega K W')` and on each `⋀[W']^p (Omega K W')`,
   `id - ι_Y^* ∘ ev_0^* = h_Y^0 ∘ d^0` in degree `0` and
   `id - ι_Y^* ∘ ev_0^* = d^{p-1} ∘ h_Y^{p-1} + h_Y^p ∘ d^p` in every degree `p ≥ 1`, packaging
   into `Omega.fibreHomotopy` and `Omega.washnitzerOptionHomotopyEquiv`.

## Main declarations

* `Dagger.washnitzerAlgebra.optionEvalZero`,
  `Dagger.washnitzerAlgebra.primitive_pderiv_none`
* `Dagger.Omega.fibreIntegration`,
  `Dagger.Omega.fibreIntegrationHomotopy`,
  `Dagger.Omega.exteriorDiff_fibreIntegration_add_fibreIntegration_exteriorDiff`,
  `Dagger.Omega.exteriorPowerMap_optionEvalZero_comp_optionC`,
  `Dagger.Omega.fibreIntegrationHomotopy_comp_deRhamDiff_zero`,
  `Dagger.Omega.deRhamDiff_comp_fibreIntegrationHomotopy_add_succ`,
  `Dagger.Omega.id_sub_optionC_comp_optionEvalZero_eq_if`,
  `Dagger.Omega.deRhamComplexMap_optionC_comp_optionEvalZero`,
  `Dagger.Omega.fibreHomotopy`,
  `Dagger.Omega.washnitzerOptionHomotopyEquiv`
-/

public section

open CategoryTheory CliffordAlgebra

namespace Dagger

open TauCeti.Dagger

/-! ### 1. Zero-evaluation retraction `optionEvalZero` and termwise `Y`-integration -/

namespace washnitzerAlgebra

open TauCeti.Dagger.washnitzerAlgebra

section OptionEvalZero

variable {σ R : Type*} [NormedCommRing R] [IsUltrametricDist R]

/-- Zero-evaluation `R`-algebra retraction `R⟨X, Y⟩† →ₐ[R] R⟨X⟩†` setting the separated coordinate
`Y = X none` to `0` by extracting the constant coefficient of `optionSeries`. -/
noncomputable def optionEvalZero :
    washnitzerAlgebra (Option σ) R →ₐ[R] washnitzerAlgebra σ R where
  toRingHom := (PowerSeries.constantCoeff (R := washnitzerAlgebra σ R)).comp
    (optionSeries (σ := σ) (R := R)).toRingHom
  commutes' r := by
    change PowerSeries.constantCoeff (optionSeries (algebraMap R _ r)) = _
    rw [AlgHom.commutes, PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C]

/-- Defining formula for `optionEvalZero` as the constant coefficient of `optionSeries`. -/
theorem optionEvalZero_def (f : washnitzerAlgebra (Option σ) R) :
    optionEvalZero f = PowerSeries.constantCoeff (optionSeries f) :=
  (rfl)

/-- Coercion of `optionEvalZero f` to `MvPowerSeries σ R` extracts the degree-`0` coefficient
of `MvPowerSeries.optionEquivLeft σ R f`. -/
@[simp, grind =]
theorem coe_optionEvalZero (f : washnitzerAlgebra (Option σ) R) :
    (optionEvalZero f : MvPowerSeries σ R) =
      PowerSeries.coeff 0 (MvPowerSeries.optionEquivLeft σ R (f : MvPowerSeries (Option σ) R)) := by
  rw [optionEvalZero_def, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coe_coeff_optionSeries]

/-- Power-series coefficients of `optionEvalZero f` are obtained by setting the `none` exponent to
`0`. -/
@[grind =]
theorem coeff_optionEvalZero (f : washnitzerAlgebra (Option σ) R) (t : σ →₀ ℕ) :
    MvPowerSeries.coeff t (optionEvalZero f : MvPowerSeries σ R) =
      MvPowerSeries.coeff (t.optionElim 0) (f : MvPowerSeries (Option σ) R) := by
  rw [coe_optionEvalZero, MvPowerSeries.coeff_coeff_optionEquivLeft]

/-- `optionEvalZero` is a left inverse to `optionC`. -/
@[simp, grind =]
theorem optionEvalZero_optionC (f : washnitzerAlgebra σ R) :
    optionEvalZero (optionC f) = f := by
  rw [optionEvalZero_def, optionSeries_optionC, PowerSeries.constantCoeff_C]

/-- Composition `optionEvalZero.comp optionC` equals the identity `R`-algebra homomorphism on
`washnitzerAlgebra σ R`. -/
@[simp]
theorem optionEvalZero_comp_optionC :
    (optionEvalZero (σ := σ) (R := R)).comp optionC = AlgHom.id R (washnitzerAlgebra σ R) :=
  AlgHom.ext optionEvalZero_optionC

/-- `optionEvalZero` sends the separated variable `X none` to `0`. -/
@[simp, grind =]
theorem optionEvalZero_X_none :
    optionEvalZero (X (Option σ) R none) = 0 := by
  rw [optionEvalZero_def, optionSeries_X_none, PowerSeries.constantCoeff_X]

/-- `optionEvalZero` sends each base variable `X (some i)` to `X i`. -/
@[simp, grind =]
theorem optionEvalZero_X_some (i : σ) :
    optionEvalZero (X (Option σ) R (some i)) = X σ R i := by
  rw [← optionC_X, optionEvalZero_optionC]

/-- Power-series coefficients of `optionC g` vanish when the `none` exponent is nonzero and
agree with those of `g` otherwise. -/
@[scoped grind =]
theorem coeff_optionC (g : washnitzerAlgebra σ R) (n : Option σ →₀ ℕ) :
    MvPowerSeries.coeff n (optionC g : MvPowerSeries (Option σ) R) =
      if n none = 0 then MvPowerSeries.coeff n.some (g : MvPowerSeries σ R) else 0 := by
  have h1 := congrArg (fun p : PowerSeries (MvPowerSeries σ R) ↦
    MvPowerSeries.coeff n.some (PowerSeries.coeff (n none) p))
    (congrArg (MvPowerSeries.optionEquivLeft σ R) (coe_optionC g))
  simpa only [AlgEquiv.apply_symm_apply, MvPowerSeries.coeff_coeff_optionEquivLeft,
    Finsupp.optionElim_some, PowerSeries.coeff_C, apply_ite (MvPowerSeries.coeff n.some),
    map_zero] using h1

/-- Elements in the image of `optionC` have zero partial derivative with respect to `none`. -/
@[scoped simp]
theorem pderiv_none_optionC (g : washnitzerAlgebra σ R) :
    pderiv (Option σ) R none (optionC g) = 0 := by
  apply Subtype.ext
  ext n
  rw [coe_pderiv, MvPowerSeries.coeff_pderiv, coeff_optionC, Finsupp.add_apply,
    Finsupp.single_eq_same, ite_eq_right (Nat.add_one_ne_zero _), zero_mul, Subalgebra.coe_zero,
    map_zero]

/-- Partial differentiation in a base variable `some i` commutes with `optionC`. -/
@[scoped simp]
theorem pderiv_some_optionC (i : σ) (g : washnitzerAlgebra σ R) :
    pderiv (Option σ) R (some i) (optionC g) = optionC (pderiv σ R i g) := by
  apply Subtype.ext
  ext n
  have hne : none ≠ some i := Option.some_ne_none i |>.symm
  rw [coe_pderiv, MvPowerSeries.coeff_pderiv, coeff_optionC, coeff_optionC, Finsupp.add_apply,
    Finsupp.single_eq_of_ne hne, add_zero]
  split_ifs with hn
  · rw [Finsupp.some_add, Finsupp.some_single_some, coe_pderiv, MvPowerSeries.coeff_pderiv,
      Finsupp.some_apply]
  · rw [zero_mul]

end OptionEvalZero

section OptionPrimitive

variable {σ K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]

/-- Fundamental theorem of calculus in the separated overconvergent variable `Y = X none`:
`I_Y (∂_Y f) = f - optionC (optionEvalZero f)`. -/
theorem primitive_pderiv_none (f : washnitzerAlgebra (Option σ) K) :
    primitive (Option σ) K none (pderiv (Option σ) K none f) =
      f - optionC (optionEvalZero f) := by
  apply Subtype.ext
  ext n
  rw [coe_primitive, coe_pderiv, MvPowerSeries.coeff_primitive_pderiv, AddSubgroupClass.coe_sub,
    map_sub, coeff_optionC, coeff_optionEvalZero]
  split_ifs with hn
  · have hopt : n.some.optionElim 0 = n := by
      rw [← hn]; exact Finsupp.optionElim_some n
    rw [hopt, sub_self]
  · rw [sub_zero]

/-- Termwise `Y`-integration `primitive (Option σ) K none f` vanishes upon evaluation at `Y = 0`. -/
@[simp]
theorem optionEvalZero_primitive_none (f : washnitzerAlgebra (Option σ) K) :
    optionEvalZero (primitive (Option σ) K none f) = 0 := by
  apply Subtype.ext
  ext t
  rw [coeff_optionEvalZero, coe_primitive, MvPowerSeries.coeff_primitive_of_eq_zero none _
    (Finsupp.optionElim_apply_none 0 t), Subalgebra.coe_zero, map_zero]

end OptionPrimitive

end washnitzerAlgebra

/-! ### 2. Fibre-integration homotopy and Cartan homotopy identity on `W_{σ ⊔ {*}}(K)` -/

namespace Omega

open TauCeti.Dagger.Omega

private theorem algebraMap_zeroEquiv_symm {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (r : R) :
    (((exteriorPower.zeroEquiv R M).symm r : ⋀[R]^0 M) : ExteriorAlgebra R M) =
      algebraMap R (ExteriorAlgebra R M) r := by
  have h0 (g : Fin 0 → M) :
      ((exteriorPower.ιMulti R 0 g : ⋀[R]^0 M) : ExteriorAlgebra R M) = 1 := by
    rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply, List.ofFn_zero,
      List.prod_nil]
  rw [exteriorPower.zeroEquiv_symm_apply, Submodule.coe_smul, h0, Algebra.algebraMap_eq_smul_one]

private theorem exists_algebraMap_of_mem_exteriorPower_zero {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^0 M) :
    ∃ r : R, x = algebraMap R (ExteriorAlgebra R M) r := by
  obtain ⟨r, hr⟩ := (exteriorPower.zeroEquiv R M).symm.surjective ⟨x, hx⟩
  exact ⟨r, (congrArg Subtype.val hr).symm.trans (algebraMap_zeroEquiv_symm r)⟩

private theorem ι_mul_contractLeft_add_contractLeft_ι_mul_eq_zero {R M I : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (b : Module.Basis I R M) {i j : I} (hij : i ≠ j)
    (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.ι R (b j) * contractLeft (Q := (0 : QuadraticForm R M)) (b.coord i) x +
      contractLeft (Q := (0 : QuadraticForm R M)) (b.coord i) (ExteriorAlgebra.ι R (b j) * x) =
      0 := by
  have hc : b.coord i (b j) = 0 := by
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hij]
  rw [contractLeft_ι_mul, hc, zero_smul, zero_sub, add_neg_cancel]

private theorem ι_mul_contractLeft_add_contractLeft_ι_mul_self {R M I : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (b : Module.Basis I R M) (i : I)
    (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.ι R (b i) * contractLeft (Q := (0 : QuadraticForm R M)) (b.coord i) x +
      contractLeft (Q := (0 : QuadraticForm R M)) (b.coord i) (ExteriorAlgebra.ι R (b i) * x) =
      x := by
  have hc : b.coord i (b i) = 1 := by
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  rw [contractLeft_ι_mul, hc, one_smul, add_sub_cancel]

private theorem smul_ι_mul_contractLeft_add_sub_smul {R M I : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [LinearOrder I] (b : Module.Basis I R M) (i : I)
    (f g : R) (S : Finset I) :
    f • (ExteriorAlgebra.ι R (b i) *
        contractLeft (Q := (0 : QuadraticForm R M)) (b.coord i) (b.ExteriorAlgebra S)) +
      (f - g) • contractLeft (Q := (0 : QuadraticForm R M)) (b.coord i)
        (ExteriorAlgebra.ι R (b i) * b.ExteriorAlgebra S) =
      f • b.ExteriorAlgebra S - if i ∈ S then 0 else g • b.ExteriorAlgebra S := by
  have hdiag := ι_mul_contractLeft_add_contractLeft_ι_mul_self b i (b.ExteriorAlgebra S)
  have hproj := TauCeti.ExteriorAlgebra.ι_mul_contractLeft_coord_basis b i S
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi] at hproj ⊢
    have h2 : contractLeft (Q := (0 : QuadraticForm R M)) (b.coord i)
        (ExteriorAlgebra.ι R (b i) * b.ExteriorAlgebra S) = 0 := by
      rw [TauCeti.ExteriorAlgebra.ι_mul_basis, ite_eq_left hi, map_zero]
    rw [hproj, h2, smul_zero, add_zero, sub_zero]
  · rw [ite_eq_right hi] at hproj ⊢
    have h2 : contractLeft (Q := (0 : QuadraticForm R M)) (b.coord i)
        (ExteriorAlgebra.ι R (b i) * b.ExteriorAlgebra S) = b.ExteriorAlgebra S := by
      rw [hproj, zero_add] at hdiag; exact hdiag
    rw [hproj, h2, smul_zero, zero_add, sub_smul]

section FibreIntegration

variable (σ K : Type*) [Fintype σ] [LinearOrder (Option σ)]
  [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]

local notation "W" => washnitzerAlgebra σ K
local notation "W'" => washnitzerAlgebra (Option σ) K

/-- Coordinate-level `K`-linear termwise `Y`-integration on exterior coordinate vectors
`Finset (Option σ) → W'`. -/
private noncomputable def coordPrimitive :
    (Finset (Option σ) → W') →ₗ[K] (Finset (Option σ) → W') :=
  LinearMap.pi fun S ↦
    (washnitzerAlgebra.primitive (Option σ) K none).comp (LinearMap.proj S)

omit [Fintype σ] [LinearOrder (Option σ)] [CompleteSpace K] in
private theorem coordPrimitive_apply (φ : Finset (Option σ) → W') (S : Finset (Option σ)) :
    coordPrimitive σ K φ S = washnitzerAlgebra.primitive (Option σ) K none (φ S) :=
  (rfl)

/-- Total `K`-linear **fibre-integration operator** on `ExteriorAlgebra W' (Omega K W')`:
contracts with `(washnitzerBasis (Option σ) K).coord none` (`∂ / ∂Y`) and applies termwise
`Y`-integration `washnitzerAlgebra.primitive (Option σ) K none` to each coordinate in the ordered
exterior basis `(washnitzerBasis (Option σ) K).ExteriorAlgebra`. -/
noncomputable def fibreIntegration :
    ExteriorAlgebra W' (Omega K W') →ₗ[K] ExteriorAlgebra W' (Omega K W') :=
  ((washnitzerBasis (Option σ) K).ExteriorAlgebra.equivFun.symm.toLinearMap.restrictScalars K) ∘ₗ
    coordPrimitive σ K ∘ₗ
    (((washnitzerBasis (Option σ) K).exteriorContraction none).restrictScalars K) ∘ₗ
    ((washnitzerBasis (Option σ) K).ExteriorAlgebra.equivFun.toLinearMap.restrictScalars K)

variable {σ K}

private theorem equivFun_fibreIntegration (x : ExteriorAlgebra W' (Omega K W')) :
    (washnitzerBasis (Option σ) K).ExteriorAlgebra.equivFun (fibreIntegration σ K x) =
      coordPrimitive σ K
        ((washnitzerBasis (Option σ) K).exteriorContraction none
          ((washnitzerBasis (Option σ) K).ExteriorAlgebra.equivFun x)) := by
  dsimp only [fibreIntegration, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_toLinearMap]
  exact (washnitzerBasis (Option σ) K).ExteriorAlgebra.equivFun.apply_symm_apply _

/-- Action of `fibreIntegration σ K` on an exterior-basis monomial `f • dX_S`: it integrates `f`
with respect to `Y = X none` and contracts `dX_S` by `(washnitzerBasis (Option σ) K).coord none`. -/
@[simp, grind =]
theorem fibreIntegration_smul_basis (f : W') (S : Finset (Option σ)) :
    fibreIntegration σ K (f • (washnitzerBasis (Option σ) K).ExteriorAlgebra S) =
      washnitzerAlgebra.primitive (Option σ) K none f •
        contractLeft (Q := (0 : QuadraticForm W' (Omega K W')))
          ((washnitzerBasis (Option σ) K).coord none)
          ((washnitzerBasis (Option σ) K).ExteriorAlgebra S) := by
  let b := washnitzerBasis (Option σ) K
  apply b.ExteriorAlgebra.equivFun.injective
  ext T : 1
  rw [equivFun_fibreIntegration, coordPrimitive_apply, LinearEquiv.map_smul,
    LinearMap.map_smul, LinearEquiv.map_smul, Pi.smul_apply, Pi.smul_apply,
    b.exteriorContraction_equivFun, TauCeti.ExteriorAlgebra.contractLeft_coord_basis]
  split_ifs with hS
  · rw [Units.smul_def, map_zsmul, Pi.smul_apply, b.ExteriorAlgebra.equivFun_self]
    split_ifs with hT
    · rw [smul_comm, smul_eq_mul (a := f), mul_one, map_zsmul, smul_comm,
        smul_eq_mul (a := washnitzerAlgebra.primitive (Option σ) K none f), mul_one]
    · rw [smul_zero, smul_zero, map_zero, smul_zero]
  · simp

/-- `fibreIntegration σ K` vanishes on degree-`0` elements (`algebraMap W' _ f`). -/
@[simp]
theorem fibreIntegration_algebraMap (f : W') :
    fibreIntegration σ K (algebraMap W' (ExteriorAlgebra W' (Omega K W')) f) = 0 := by
  have h1 : algebraMap W' (ExteriorAlgebra W' (Omega K W')) f =
      f • (washnitzerBasis (Option σ) K).ExteriorAlgebra ∅ := by
    rw [(washnitzerBasis (Option σ) K).exteriorAlgebra_eq_prod_map_sort]; simp [Algebra.smul_def]
  rw [h1, fibreIntegration_smul_basis, TauCeti.ExteriorAlgebra.contractLeft_coord_basis,
    ite_eq_right (Finset.notMem_empty _), smul_zero]

/-- `fibreIntegration σ K` lowers exterior degree by `1`: it maps `⋀[W']^(p + 1) (Omega K W')` into
`⋀[W']^p (Omega K W')`. -/
theorem fibreIntegration_mem_exteriorPower {p : ℕ} {x : ExteriorAlgebra W' (Omega K W')}
    (hx : x ∈ ⋀[W']^(p + 1) (Omega K W')) :
    fibreIntegration σ K x ∈ ⋀[W']^p (Omega K W') := by
  let b := washnitzerBasis (Option σ) K
  obtain ⟨φ, hφ⟩ := (b.exteriorPower (p + 1)).repr.symm.surjective ⟨x, hx⟩
  have hx_eq : x = ∑ S : Set.powersetCard (Option σ) (p + 1), φ S • b.ExteriorAlgebra S.1 := by
    have hval := (congrArg Subtype.val hφ).symm
    rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply, Finsupp.sum_fintype] at hval
    · simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower,
        ← ExteriorAlgebra.basis_eq_coe_basis] using hval
    · intro _; exact zero_smul _ _
  rw [hx_eq, map_sum]
  refine sum_mem fun S _ ↦ ?_
  rw [fibreIntegration_smul_basis]
  have hS_mem : b.ExteriorAlgebra S.1 ∈ ⋀[W']^(p + 1) (Omega K W') := by
    rw [ExteriorAlgebra.basis_eq_coe_basis b S]; exact (b.exteriorPower (p + 1) S).2
  exact Submodule.smul_mem _ _
    (TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower (b.coord none) hS_mem)

variable (σ K) in
/-- Degree-`p` **fibre-integration homotopy**
`h_Y^p : ⋀[W']^(p + 1) (Omega K W') →ₗ[K] ⋀[W']^p (Omega K W')`. -/
noncomputable def fibreIntegrationHomotopy (p : ℕ) :
    (⋀[W']^(p + 1) (Omega K W')) →ₗ[K] ⋀[W']^p (Omega K W') where
  toFun ω := ⟨fibreIntegration σ K ω.1, fibreIntegration_mem_exteriorPower ω.2⟩
  map_add' ω₁ ω₂ := Subtype.ext (map_add (fibreIntegration σ K) ω₁.1 ω₂.1)
  map_smul' c ω := Subtype.ext ((fibreIntegration σ K).map_smul c ω.1)

/-- Coercion of `fibreIntegrationHomotopy σ K p ω` to `ExteriorAlgebra W' (Omega K W')`. -/
@[simp, grind =]
theorem coe_fibreIntegrationHomotopy (p : ℕ) (ω : ⋀[W']^(p + 1) (Omega K W')) :
    (fibreIntegrationHomotopy σ K p ω : ExteriorAlgebra W' (Omega K W')) =
      fibreIntegration σ K ω.1 :=
  (rfl)

omit [CharZero K] in
/-- Action of `exteriorMap optionC ∘ exteriorMap optionEvalZero` on an exterior-basis monomial
`f • dX_S` of `W'`: it vanishes if `none ∈ S`, and otherwise evaluates `f` at `Y = 0`. -/
private theorem exteriorMap_optionC_optionEvalZero_smul_basis {τ : Type*} [Finite τ]
    [LinearOrder (Option τ)] (f : washnitzerAlgebra (Option τ) K) (S : Finset (Option τ)) :
    exteriorMap (washnitzerAlgebra.optionC (σ := τ) (R := K))
        (exteriorMap (washnitzerAlgebra.optionEvalZero (σ := τ) (R := K))
          (f • (washnitzerBasis (Option τ) K).ExteriorAlgebra S)) =
      if none ∈ S then 0
      else washnitzerAlgebra.optionC (washnitzerAlgebra.optionEvalZero f) •
        (washnitzerBasis (Option τ) K).ExteriorAlgebra S := by
  let b := washnitzerBasis (Option τ) K
  let Wτ' := washnitzerAlgebra (Option τ) K
  rw [← exteriorMap_comp_apply, exteriorMap_smul, AlgHom.comp_apply]
  by_cases hnone : none ∈ S
  · rw [ite_eq_left hnone, b.exteriorAlgebra_eq_prod_map_sort]
    have hmem : ExteriorAlgebra.ι Wτ' (b none) ∈
        ((S.sort.map b).map (ExteriorAlgebra.ι Wτ')) := by
      rw [List.mem_map]; refine ⟨b none, List.mem_map.mpr ⟨none, ?_, rfl⟩, rfl⟩
      rwa [Finset.mem_sort]
    have hzero_list : ∀ L : List (ExteriorAlgebra Wτ' (Omega K Wτ')),
        ExteriorAlgebra.ι Wτ' (b none) ∈ L →
        exteriorMap ((washnitzerAlgebra.optionC (σ := τ) (R := K)).comp
          washnitzerAlgebra.optionEvalZero) L.prod = 0 := by
      intro L hL
      induction L with
      | nil => cases hL
      | cons u L ih =>
        rw [List.prod_cons, map_mul]
        rcases List.mem_cons.mp hL with rfl | hL'
        · rw [exteriorMap_ι, washnitzerBasis_apply, mapSemilinear_d, AlgHom.comp_apply,
            washnitzerAlgebra.optionEvalZero_X_none, map_zero, map_zero, map_zero, zero_mul]
        · rw [ih hL', mul_zero]
    rw [hzero_list _ hmem, smul_zero]
  · rw [ite_eq_right hnone]
    congr 1
    rw [b.exteriorAlgebra_eq_prod_map_sort]
    have hfix : ∀ L : List (Option τ), (∀ j ∈ L, j ≠ none) →
        exteriorMap ((washnitzerAlgebra.optionC (σ := τ) (R := K)).comp
          washnitzerAlgebra.optionEvalZero) (((L.map b).map (ExteriorAlgebra.ι Wτ')).prod) =
          ((L.map b).map (ExteriorAlgebra.ι Wτ')).prod := by
      intro L hL
      induction L with
      | nil => simp
      | cons j L ih =>
        obtain ⟨i, rfl⟩ : ∃ i : τ, j = some i :=
          Option.ne_none_iff_exists'.mp (hL j List.mem_cons_self)
        simp only [List.map_cons, List.prod_cons, map_mul, exteriorMap_ι, b, washnitzerBasis_apply,
          mapSemilinear_d, AlgHom.comp_apply, washnitzerAlgebra.optionEvalZero_X_some,
          washnitzerAlgebra.optionC_X]
        rw [ih fun k hk ↦ hL k (List.mem_cons_of_mem _ hk)]
    exact hfix S.sort fun j hj ↦ fun hjeq ↦ hnone (hjeq ▸ (Finset.mem_sort _).mp hj)

private theorem exteriorDiff_fibreIntegration_smul_basis (f : W') (S : Finset (Option σ)) :
    exteriorDiff K W'
        (fibreIntegration σ K (f • (washnitzerBasis (Option σ) K).ExteriorAlgebra S)) =
      ∑ j : Option σ, washnitzerAlgebra.pderiv (Option σ) K j
          (washnitzerAlgebra.primitive (Option σ) K none f) •
        (ExteriorAlgebra.ι W' (washnitzerBasis (Option σ) K j) *
          contractLeft (Q := (0 : QuadraticForm W' (Omega K W')))
            ((washnitzerBasis (Option σ) K).coord none)
            ((washnitzerBasis (Option σ) K).ExteriorAlgebra S)) := by
  rw [fibreIntegration_smul_basis, TauCeti.ExteriorAlgebra.contractLeft_coord_basis]
  split_ifs with hnone
  · rw [smul_comm, LinearMap.map_smul_of_tower, exteriorDiff_washnitzer_smul_basis,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← washnitzerBasis_apply, mul_smul_comm, smul_comm, mul_smul_comm]
  · simp [mul_zero, smul_zero]

private theorem fibreIntegration_ι_mul_smul_basis (g : W') (j : Option σ)
    (S : Finset (Option σ)) :
    fibreIntegration σ K (ExteriorAlgebra.ι W' (washnitzerBasis (Option σ) K j) *
        (g • (washnitzerBasis (Option σ) K).ExteriorAlgebra S)) =
      washnitzerAlgebra.primitive (Option σ) K none g •
        contractLeft (Q := (0 : QuadraticForm W' (Omega K W')))
          ((washnitzerBasis (Option σ) K).coord none)
          (ExteriorAlgebra.ι W' (washnitzerBasis (Option σ) K j) *
            (washnitzerBasis (Option σ) K).ExteriorAlgebra S) := by
  rw [mul_smul_comm, TauCeti.ExteriorAlgebra.ι_mul_basis]
  split_ifs with hjs
  · rw [smul_zero, map_zero, map_zero, smul_zero]
  · rw [smul_comm g, LinearMap.map_smul_of_tower, fibreIntegration_smul_basis,
      smul_comm _ (washnitzerAlgebra.primitive (Option σ) K none g),
      LinearMap.map_smul_of_tower]

private theorem fibreIntegration_exteriorDiff_smul_basis (f : W') (S : Finset (Option σ)) :
    fibreIntegration σ K
        (exteriorDiff K W' (f • (washnitzerBasis (Option σ) K).ExteriorAlgebra S)) =
      ∑ j : Option σ, washnitzerAlgebra.primitive (Option σ) K none
          (washnitzerAlgebra.pderiv (Option σ) K j f) •
        contractLeft (Q := (0 : QuadraticForm W' (Omega K W')))
          ((washnitzerBasis (Option σ) K).coord none)
          (ExteriorAlgebra.ι W' (washnitzerBasis (Option σ) K j) *
            (washnitzerBasis (Option σ) K).ExteriorAlgebra S) := by
  rw [exteriorDiff_washnitzer_smul_basis, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← washnitzerBasis_apply, fibreIntegration_ι_mul_smul_basis]

/-- **Cartan homotopy identity on the full exterior algebra of `W' = W_{σ ⊔ {*}}(K)`**:
`d ∘ h_Y + h_Y ∘ d = id - ι_Y^* ∘ ev_0^*`. -/
theorem exteriorDiff_fibreIntegration_add_fibreIntegration_exteriorDiff
    (x : ExteriorAlgebra W' (Omega K W')) :
    exteriorDiff K W' (fibreIntegration σ K x) + fibreIntegration σ K (exteriorDiff K W' x) =
      x - exteriorMap (washnitzerAlgebra.optionC (σ := σ) (R := K))
        (exteriorMap (washnitzerAlgebra.optionEvalZero (σ := σ) (R := K)) x) := by
  let b := washnitzerBasis (Option σ) K
  suffices hmon : ∀ (f : W') (S : Finset (Option σ)),
      exteriorDiff K W' (fibreIntegration σ K (f • b.ExteriorAlgebra S)) +
        fibreIntegration σ K (exteriorDiff K W' (f • b.ExteriorAlgebra S)) =
      f • b.ExteriorAlgebra S -
        exteriorMap (washnitzerAlgebra.optionC (σ := σ) (R := K))
          (exteriorMap (washnitzerAlgebra.optionEvalZero (σ := σ) (R := K))
            (f • b.ExteriorAlgebra S)) by
    rw [← b.ExteriorAlgebra.sum_repr x]
    simp only [map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun S _ ↦ hmon (b.ExteriorAlgebra.repr x S) S
  intro f S
  have hd_h := exteriorDiff_fibreIntegration_smul_basis (σ := σ) (K := K) f S
  have hh_d := fibreIntegration_exteriorDiff_smul_basis (σ := σ) (K := K) f S
  rw [hd_h, hh_d, ← Finset.sum_add_distrib, Fintype.sum_option]
  have hrest : ∑ i : σ,
      (washnitzerAlgebra.pderiv (Option σ) K (some i)
          (washnitzerAlgebra.primitive (Option σ) K none f) •
        (ExteriorAlgebra.ι W' (b (some i)) *
          contractLeft (Q := (0 : QuadraticForm W' (Omega K W'))) (b.coord none)
            (b.ExteriorAlgebra S)) +
      washnitzerAlgebra.primitive (Option σ) K none
          (washnitzerAlgebra.pderiv (Option σ) K (some i) f) •
        contractLeft (Q := (0 : QuadraticForm W' (Omega K W'))) (b.coord none)
          (ExteriorAlgebra.ι W' (b (some i)) * b.ExteriorAlgebra S)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : none ≠ some i := Option.some_ne_none i |>.symm
    rw [washnitzerAlgebra.pderiv_primitive_of_ne hne, ← smul_add]
    have hanti : ExteriorAlgebra.ι W' (b (some i)) *
        contractLeft (Q := (0 : QuadraticForm W' (Omega K W'))) (b.coord none)
          (b.ExteriorAlgebra S) +
        contractLeft (Q := (0 : QuadraticForm W' (Omega K W'))) (b.coord none)
          (ExteriorAlgebra.ι W' (b (some i)) * b.ExteriorAlgebra S) = 0 :=
      ι_mul_contractLeft_add_contractLeft_ι_mul_eq_zero b hne (b.ExteriorAlgebra S)
    rw [hanti, smul_zero]
  have hmain := smul_ι_mul_contractLeft_add_sub_smul b none f
    (washnitzerAlgebra.optionC (washnitzerAlgebra.optionEvalZero f)) S
  have hp1 := congrArg (fun u : W' ↦ u • (ExteriorAlgebra.ι W' (b none) *
    contractLeft (Q := (0 : QuadraticForm W' (Omega K W'))) (b.coord none)
      (b.ExteriorAlgebra S)))
    (washnitzerAlgebra.pderiv_primitive (σ := Option σ) (K := K) none f)
  have hp2 := congrArg (fun u : W' ↦ u •
    contractLeft (Q := (0 : QuadraticForm W' (Omega K W'))) (b.coord none)
      (ExteriorAlgebra.ι W' (b none) * b.ExteriorAlgebra S))
    (washnitzerAlgebra.primitive_pderiv_none (σ := σ) (K := K) f)
  have hex := congrArg (fun u ↦ f • b.ExteriorAlgebra S - u)
    (exteriorMap_optionC_optionEvalZero_smul_basis (K := K) f S).symm
  let t0 := washnitzerAlgebra.pderiv (Option σ) K none
      (washnitzerAlgebra.primitive (Option σ) K none f) •
    (ExteriorAlgebra.ι W' (b none) *
      contractLeft (Q := (0 : QuadraticForm W' (Omega K W'))) (b.coord none)
        (b.ExteriorAlgebra S)) +
    washnitzerAlgebra.primitive (Option σ) K none
      (washnitzerAlgebra.pderiv (Option σ) K none f) •
    contractLeft (Q := (0 : QuadraticForm W' (Omega K W'))) (b.coord none)
      (ExteriorAlgebra.ι W' (b none) * b.ExteriorAlgebra S)
  exact (congrArg (t0 + ·) hrest).trans
    ((add_zero t0).trans ((congrArg₂ (· + ·) hp1 hp2).trans (hmain.trans hex)))

omit [CharZero K] in
/-- Retraction identity `ev_0^* ∘ ι_Y^* = id` on `⋀[W]^p (Omega K W)`. -/
@[simp]
theorem exteriorPowerMap_optionEvalZero_comp_optionC {τ : Type*} [Finite τ] (p : ℕ) :
    (exteriorPowerMap (washnitzerAlgebra.optionEvalZero (σ := τ) (R := K)) p).comp
      (exteriorPowerMap (washnitzerAlgebra.optionC (σ := τ) (R := K)) p) = LinearMap.id := by
  rw [← exteriorPowerMap_comp, washnitzerAlgebra.optionEvalZero_comp_optionC, exteriorPowerMap_id]

/-- Degree-`0` Cartan homotopy identity on `W' = W_{σ ⊔ {*}}(K)`:
`id - ι_Y^* ∘ ev_0^* = h_Y^0 ∘ d^0_{W'/K}`. -/
theorem fibreIntegrationHomotopy_comp_deRhamDiff_zero :
    LinearMap.id -
      (exteriorPowerMap (washnitzerAlgebra.optionC (σ := σ) (R := K)) 0).comp
        (exteriorPowerMap (washnitzerAlgebra.optionEvalZero (σ := σ) (R := K)) 0) =
      (fibreIntegrationHomotopy σ K 0).comp (deRhamDiff K W' 0) := by
  ext ω : 1
  apply Subtype.ext
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, Submodule.coe_sub,
    coe_exteriorPowerMap_apply, coe_fibreIntegrationHomotopy, coe_deRhamDiff]
  have h := (exteriorDiff_fibreIntegration_add_fibreIntegration_exteriorDiff ω.1).symm
  obtain ⟨f, hf⟩ := exists_algebraMap_of_mem_exteriorPower_zero ω.2
  have h0 : fibreIntegration σ K ω.1 = 0 := by rw [hf, fibreIntegration_algebraMap]
  rw [h0, map_zero, zero_add] at h
  exact h

/-- Positive-degree Cartan homotopy identity on `W' = W_{σ ⊔ {*}}(K)`: for every `p : ℕ`
(corresponding to degree `p + 1 ≥ 1`),
`id - ι_Y^* ∘ ev_0^* = d^p_{W'/K} ∘ h_Y^p + h_Y^{p+1} ∘ d^{p+1}_{W'/K}`. -/
theorem deRhamDiff_comp_fibreIntegrationHomotopy_add_succ (p : ℕ) :
    LinearMap.id -
      (exteriorPowerMap (washnitzerAlgebra.optionC (σ := σ) (R := K)) (p + 1)).comp
        (exteriorPowerMap (washnitzerAlgebra.optionEvalZero (σ := σ) (R := K)) (p + 1)) =
      (deRhamDiff K W' p).comp (fibreIntegrationHomotopy σ K p) +
        (fibreIntegrationHomotopy σ K (p + 1)).comp (deRhamDiff K W' (p + 1)) := by
  ext ω : 1
  apply Subtype.ext
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, LinearMap.add_apply,
    Submodule.coe_sub, Submodule.coe_add, coe_exteriorPowerMap_apply, coe_deRhamDiff,
    coe_fibreIntegrationHomotopy]
  exact (exteriorDiff_fibreIntegration_add_fibreIntegration_exteriorDiff ω.1).symm

/-- Unified degree-`p` Cartan homotopy identity on `W' = W_{σ ⊔ {*}}(K)` for all `p : ℕ`
(with `p ≥ 1` guarded by `1 ≤ p`). -/
theorem id_sub_optionC_comp_optionEvalZero_eq_if (p : ℕ) :
    LinearMap.id -
      (exteriorPowerMap (washnitzerAlgebra.optionC (σ := σ) (R := K)) p).comp
        (exteriorPowerMap (washnitzerAlgebra.optionEvalZero (σ := σ) (R := K)) p) =
      if hp : p = 0 then
        hp ▸ (fibreIntegrationHomotopy σ K 0).comp (deRhamDiff K W' 0)
      else
        have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hp)
        hp1 ▸ ((deRhamDiff K W' (p - 1)).comp (fibreIntegrationHomotopy σ K (p - 1)) +
          (fibreIntegrationHomotopy σ K (p - 1 + 1)).comp (deRhamDiff K W' (p - 1 + 1))) := by
  cases p with
  | zero => simp [fibreIntegrationHomotopy_comp_deRhamDiff_zero]
  | succ p => simp [deRhamDiff_comp_fibreIntegrationHomotopy_add_succ]

end FibreIntegration

section RetractionHomotopyHelper

universe u v
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {A B : Type v} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
variable [IsDaggerAlgebra K A] [IsDaggerAlgebra K B]

private noncomputable def retractionHomotopyHom
    (h : ∀ p : ℕ, (⋀[A]^(p + 1) (Omega K A)) →ₗ[K] ⋀[A]^p (Omega K A)) :
    ∀ i j : ℕ, (deRhamComplex K A).X i ⟶ (deRhamComplex K A).X j
  | j + 1, i =>
    if hij : j = i then
      eqToHom (by subst hij; rfl) ≫ (deRhamComplexXIso K A (i + 1)).hom ≫
        ModuleCat.ofHom (h i) ≫ (deRhamComplexXIso K A i).inv
    else 0
  | 0, _ => 0

private noncomputable def deRhamRetractionHomotopy
    (g : B →ₐ[K] A) (f : A →ₐ[K] B)
    (h : ∀ p : ℕ, (⋀[A]^(p + 1) (Omega K A)) →ₗ[K] ⋀[A]^p (Omega K A))
    (h0 : ∀ ω : ⋀[A]^0 (Omega K A),
      ω.1 - (exteriorPowerMap (g.comp f) 0 ω).1 = (h 0 (deRhamDiff K A 0 ω)).1)
    (hs : ∀ (p : ℕ) (ω : ⋀[A]^(p + 1) (Omega K A)),
      ω.1 - (exteriorPowerMap (g.comp f) (p + 1) ω).1 =
        (h (p + 1) (deRhamDiff K A (p + 1) ω) + deRhamDiff K A p (h p ω)).1) :
    Homotopy (𝟙 (deRhamComplex K A)) (deRhamComplexMap f ≫ deRhamComplexMap g) := by
  refine Homotopy.equivSubZero.symm
    { hom := retractionHomotopyHom h
      zero := fun i j hij ↦ by
        cases i with
        | zero => rfl
        | succ i =>
          have hne : i ≠ j := fun heq ↦ hij (by simpa [ComplexShape.up_Rel] using heq.symm)
          dsimp only [retractionHomotopyHom]
          rw [dite_eq_right hne]
      comm := fun p ↦ ?_ }
  rw [HomologicalComplex.zero_f_apply, add_zero, HomologicalComplex.sub_f_apply,
    HomologicalComplex.id_f, ← deRhamComplexMap_comp]
  refine (cancel_mono (deRhamComplexXIso K A p).hom).mp ?_
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  have hlhs : ((𝟙 ((deRhamComplex K A).X p) - (deRhamComplexMap (g.comp f)).f p) ≫
      (deRhamComplexXIso K A p).hom).hom x =
      (deRhamComplexXIso K A p).hom x -
        exteriorPowerMap (g.comp f) p ((deRhamComplexXIso K A p).hom x) := by
    rw [Preadditive.sub_comp, Category.id_comp, deRhamComplexMap_f_hom]
    rfl
  rw [hlhs, Submodule.coe_sub]
  cases p with
  | zero =>
    rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel 0 1 from rfl),
      prevD_eq_zero _ 0 (by simp [ComplexShape.up_Rel]), add_zero]
    dsimp only [retractionHomotopyHom]
    rw [dite_eq_left rfl, eqToHom_refl, Category.id_comp, Category.assoc, Category.assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, deRhamComplex_d_assoc]
    exact h0 ((deRhamComplexXIso K A 0).hom x)
  | succ p =>
    rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel (p + 1) (p + 2) from rfl),
      prevD_eq _ (show (ComplexShape.up ℕ).Rel p (p + 1) from rfl)]
    dsimp only [retractionHomotopyHom]
    rw [dite_eq_left rfl, dite_eq_left rfl, eqToHom_refl, eqToHom_refl, Category.id_comp,
      Category.id_comp, Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, deRhamComplex_d_assoc, Category.assoc, Category.assoc,
      Category.assoc, deRhamComplex_d, Iso.inv_hom_id_assoc]
    exact hs p ((deRhamComplexXIso K A (p + 1)).hom x)

end RetractionHomotopyHelper

section FibreCochainHomotopy

universe u v
variable (σ : Type v) (K : Type u) [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- Retraction identity `deRhamComplexMap optionC ≫ deRhamComplexMap optionEvalZero = 𝟙` in
`CochainComplex (ModuleCat K) ℕ`. -/
@[simp]
theorem deRhamComplexMap_optionC_comp_optionEvalZero [Finite σ] :
    deRhamComplexMap (washnitzerAlgebra.optionC (σ := σ) (R := K)) ≫
      deRhamComplexMap (washnitzerAlgebra.optionEvalZero (σ := σ) (R := K)) =
      𝟙 (deRhamComplex K (washnitzerAlgebra σ K)) := by
  rw [← deRhamComplexMap_comp, washnitzerAlgebra.optionEvalZero_comp_optionC, deRhamComplexMap_id]

section WithLinearOrder

variable [Fintype σ] [LinearOrder (Option σ)] [CharZero K]

private theorem fibreHomotopy_zero_val
    (ω : ⋀[washnitzerAlgebra (Option σ) K]^0 (Omega K (washnitzerAlgebra (Option σ) K))) :
    ω.1 - (exteriorPowerMap ((washnitzerAlgebra.optionC (σ := σ) (R := K)).comp
      (washnitzerAlgebra.optionEvalZero (σ := σ) (R := K))) 0 ω).1 =
      (fibreIntegrationHomotopy σ K 0
        (deRhamDiff K (washnitzerAlgebra (Option σ) K) 0 ω)).1 := by
  have h := congrArg Subtype.val
    (LinearMap.congr_fun (fibreIntegrationHomotopy_comp_deRhamDiff_zero (σ := σ) (K := K)) ω)
  simpa only [exteriorPowerMap_comp, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.comp_apply, Submodule.coe_sub] using h

private theorem fibreHomotopy_succ_val (p : ℕ)
    (ω : ⋀[washnitzerAlgebra (Option σ) K]^(p + 1) (Omega K (washnitzerAlgebra (Option σ) K))) :
    ω.1 - (exteriorPowerMap ((washnitzerAlgebra.optionC (σ := σ) (R := K)).comp
      (washnitzerAlgebra.optionEvalZero (σ := σ) (R := K))) (p + 1) ω).1 =
      (fibreIntegrationHomotopy σ K (p + 1)
        (deRhamDiff K (washnitzerAlgebra (Option σ) K) (p + 1) ω) +
        deRhamDiff K (washnitzerAlgebra (Option σ) K) p
          (fibreIntegrationHomotopy σ K p ω)).1 := by
  rw [coe_exteriorPowerMap_apply, exteriorMap_comp_apply, Submodule.coe_add,
    coe_fibreIntegrationHomotopy, coe_deRhamDiff, coe_deRhamDiff, coe_fibreIntegrationHomotopy]
  exact (exteriorDiff_fibreIntegration_add_fibreIntegration_exteriorDiff ω.1).symm.trans
    (add_comm _ _)

/-- Categorical cochain `Homotopy` from `𝟙 (deRhamComplex K (washnitzerAlgebra (Option σ) K))` to
`deRhamComplexMap optionEvalZero ≫ deRhamComplexMap optionC`. -/
noncomputable def fibreHomotopy :
    Homotopy (𝟙 (deRhamComplex K (washnitzerAlgebra (Option σ) K)))
      (deRhamComplexMap (washnitzerAlgebra.optionEvalZero (σ := σ) (R := K)) ≫
        deRhamComplexMap (washnitzerAlgebra.optionC (σ := σ) (R := K))) :=
  deRhamRetractionHomotopy
    (washnitzerAlgebra.optionC (σ := σ) (R := K))
    (washnitzerAlgebra.optionEvalZero (σ := σ) (R := K))
    (fibreIntegrationHomotopy σ K)
    (fibreHomotopy_zero_val σ K)
    (fibreHomotopy_succ_val σ K)

/-- **Overconvergent fibre homotopy equivalence**: `optionC` and `optionEvalZero` form a
categorical `HomotopyEquiv` between `deRhamComplex K (washnitzerAlgebra σ K)` and
`deRhamComplex K (washnitzerAlgebra (Option σ) K)`. -/
noncomputable def washnitzerOptionHomotopyEquiv :
    HomotopyEquiv (deRhamComplex K (washnitzerAlgebra σ K))
      (deRhamComplex K (washnitzerAlgebra (Option σ) K)) where
  hom := deRhamComplexMap (washnitzerAlgebra.optionC (σ := σ) (R := K))
  inv := deRhamComplexMap (washnitzerAlgebra.optionEvalZero (σ := σ) (R := K))
  homotopyHomInvId := Homotopy.ofEq (deRhamComplexMap_optionC_comp_optionEvalZero σ K)
  homotopyInvHomId := (fibreHomotopy σ K).symm

/-- The forward morphism of `washnitzerOptionHomotopyEquiv σ K` is
`deRhamComplexMap optionC`. -/
@[simp]
theorem washnitzerOptionHomotopyEquiv_hom :
    (washnitzerOptionHomotopyEquiv σ K).hom =
      deRhamComplexMap (washnitzerAlgebra.optionC (σ := σ) (R := K)) :=
  (rfl)

/-- The inverse morphism of `washnitzerOptionHomotopyEquiv σ K` is
`deRhamComplexMap optionEvalZero`. -/
@[simp]
theorem washnitzerOptionHomotopyEquiv_inv :
    (washnitzerOptionHomotopyEquiv σ K).inv =
      deRhamComplexMap (washnitzerAlgebra.optionEvalZero (σ := σ) (R := K)) :=
  (rfl)

end WithLinearOrder

end FibreCochainHomotopy

end Omega

end Dagger
