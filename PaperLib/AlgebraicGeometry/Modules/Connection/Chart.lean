module

public import PaperLib.AlgebraicGeometry.Modules.Connection.Higgs
public import TauCeti.AlgebraicGeometry.Modules.Biprod
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

/-!
# Open-Chart Connections, Chart Higgs Modules, and Geometric Witnesses on `𝔸¹`

Over a morphism of schemes `f : X ⟶ S` and open subsets `U ≤ f ⁻¹ᵁ V`, the pullback-restriction
homomorphism makes `Γ(X, U)` a commutative `Γ(S, V)`-algebra and `Γ(M, U)` a `Γ(X, U)`-module in
a scalar tower for every `M : X.Modules`. Under standard Lean axioms, this module develops:

1. **Open-chart derivations, connections, and Higgs modules**: relative derivations
   `ChartDerivation`, chart connections `ChartConnection`, integrability `IsIntegrable`, Katz's
   `p`-curvature `pCurvature` and single-derivation `p`-curvature Higgs modules
   `pCurvatureSingleHiggsModule`, and chart Higgs modules `ChartHiggsModule`.
2. **Section equivalences and affine spectra derivations**: canonical `Γ(X, U)`-linear section
   equivalences `unitSectionsLinearEquiv` on `𝟙_ X.Modules` and `biprodSectionsLinearEquiv` on
   binary biproducts `M ⊞ N`, together with `specGlobalChartDerivation` transporting derivations
   along `Spec.map`.
3. **Cartier's exact-`1`-form `p`-curvature formula**: integrability and the identity
   `pCurvature (d + d s₀) D = (D s₀) ^ p • LinearMap.id` for `chartUnitExactOneFormConnection`.
4. **Geometric witnesses on the relative affine line `𝔸¹`**: the rank-`2` nilpotent Jordan chart
   Higgs module `affineLineJordanChartHiggs` (of nilpotence level `1`, nonzero along `∂_T` over any
   nontrivial base ring) and the non-nilpotent characteristic-`p` exact-`1`-form `p`-curvature
   witnesses `affineLineExactOneFormConnection`, `affineLineExactOneFormSingleHiggs`, and
   `affineLineExactOneFormChartHiggs` of `d + d T` over `𝔸¹_{𝔽_p}`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.chartAlgebra`,
  `AlgebraicGeometry.Scheme.Modules.chartBaseModule`,
  `AlgebraicGeometry.Scheme.Modules.chartScalarTower`,
  `AlgebraicGeometry.Scheme.Modules.ChartDerivation`,
  `AlgebraicGeometry.Scheme.Modules.zero_apply_chartDerivation`,
  `AlgebraicGeometry.Scheme.Modules.chartDerivationApply`,
  `AlgebraicGeometry.Scheme.Modules.chartDerivationApply_add`,
  `AlgebraicGeometry.Scheme.Modules.chartDerivationApply_smul`: open-chart scalar tower and
  relative derivation modules over `U ≤ f ⁻¹ᵁ V`.
* `AlgebraicGeometry.Scheme.Modules.ChartConnection`,
  `AlgebraicGeometry.Scheme.Modules.ChartConnection.IsIntegrable`,
  `AlgebraicGeometry.Scheme.Modules.ChartConnection.pCurvature`,
  `AlgebraicGeometry.Scheme.Modules.ChartConnection.pCurvatureSingleHiggsModule`,
  `AlgebraicGeometry.Scheme.Modules.ChartHiggsModule`: open-chart connections, `p`-curvature, and
  chart Higgs modules on `X.Modules`.
* `AlgebraicGeometry.Scheme.Modules.unitSectionsLinearEquiv`,
  `AlgebraicGeometry.Scheme.Modules.biprodSectionsLinearEquiv`,
  `AlgebraicGeometry.Scheme.Modules.specGlobalChartDerivation`,
  `AlgebraicGeometry.Scheme.Modules.specGlobalChartDerivation_coord`: canonical section
  equivalences and transported derivations on affine spectra.
* `AlgebraicGeometry.Scheme.Modules.chartUnitExactOneFormConnection`,
  `AlgebraicGeometry.Scheme.Modules.isIntegrable_chartUnitExactOneFormConnection`,
  `AlgebraicGeometry.Scheme.Modules.pCurvature_chartUnitExactOneFormConnection`: integrability and
  Cartier's `p`-curvature formula on `𝟙_ X.Modules`.
* `AlgebraicGeometry.Scheme.Modules.affineLineScheme`,
  `AlgebraicGeometry.Scheme.Modules.affineLineJordanChartHiggs`,
  `AlgebraicGeometry.Scheme.Modules.isNilpotentHiggs_affineLineJordanChartHiggs`,
  `AlgebraicGeometry.Scheme.Modules.affineLineExactOneFormConnection`,
  `AlgebraicGeometry.Scheme.Modules.pCurvature_affineLineExactOneFormConnection`,
  `AlgebraicGeometry.Scheme.Modules.affineLineExactOneFormChartHiggs`,
  `AlgebraicGeometry.Scheme.Modules.not_isNilpotentHiggs_affineLineExactOneFormChartHiggs`:
  geometric nilpotent and characteristic-`p` non-nilpotent witnesses on `𝔸¹`.
-/

@[expose] public section

open Polynomial CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

section Charts

universe u

/-- Local `Γ(S, V)`-algebra structure on `Γ(X, U)` for an open chart `U ≤ f ⁻¹ᵁ V`. -/
@[instance_reducible]
noncomputable def chartAlgebra {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens)
    (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V) : Algebra ↑Γ(S, V) ↑Γ(X, U) :=
  (f.appLE V U hUV).hom.toAlgebra

/-- Local `Γ(S, V)`-module structure on `Γ(M, U)` for `M : X.Modules` over
`U ≤ f ⁻¹ᵁ V`. -/
@[instance_reducible]
noncomputable def chartBaseModule {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens)
    (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V) (M : X.Modules) : Module ↑Γ(S, V) ↑Γ(M, U) :=
  Module.compHom ↑Γ(M, U) (f.appLE V U hUV).hom

/-- Scalar tower `IsScalarTower Γ(S, V) Γ(X, U) Γ(M, U)` on an open chart
`U ≤ f ⁻¹ᵁ V`. -/
theorem chartScalarTower {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens)
    (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V) (M : X.Modules) :
    @IsScalarTower ↑Γ(S, V) ↑Γ(X, U) ↑Γ(M, U)
      (chartAlgebra f V U hUV).toSMul _ (chartBaseModule f V U hUV M).toSMul :=
  let _ : Algebra ↑Γ(S, V) ↑Γ(X, U) := chartAlgebra f V U hUV
  let _ : Module ↑Γ(S, V) ↑Γ(M, U) := chartBaseModule f V U hUV M
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Relative derivation module `Derivation Γ(S, V) Γ(X, U) Γ(X, U)` over `U ≤ f ⁻¹ᵁ V`. -/
def ChartDerivation {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens)
    (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V) : Type u :=
  @_root_.Derivation ↑Γ(S, V) ↑Γ(X, U) ↑Γ(X, U) _ _ _ (chartAlgebra f V U hUV) _
    (@Algebra.toModule ↑Γ(S, V) ↑Γ(X, U) _ _ (chartAlgebra f V U hUV))

/-- Additive commutative group structure on `ChartDerivation f V U hUV`. -/
noncomputable instance instAddCommGroupChartDerivation {X S : Scheme.{u}} (f : X ⟶ S)
    (V : S.Opens) (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V) :
    AddCommGroup (ChartDerivation f V U hUV) :=
  @_root_.Derivation.instAddCommGroup ↑Γ(S, V) _ ↑Γ(X, U) _ (chartAlgebra f V U hUV)
    ↑Γ(X, U) _ _
    (@Algebra.toModule ↑Γ(S, V) ↑Γ(X, U) _ _ (chartAlgebra f V U hUV))

/-- `Γ(X, U)`-module structure on `ChartDerivation f V U hUV`. -/
noncomputable instance instModuleChartDerivation {X S : Scheme.{u}} (f : X ⟶ S)
    (V : S.Opens) (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V) :
    Module ↑Γ(X, U) (ChartDerivation f V U hUV) :=
  @_root_.Derivation.instModule ↑Γ(S, V) ↑Γ(X, U) ↑Γ(X, U) _ _ _ (chartAlgebra f V U hUV) _
    (@Algebra.toModule ↑Γ(S, V) ↑Γ(X, U) _ _ (chartAlgebra f V U hUV)) ↑Γ(X, U) _ _
    (@SMulCommClass.mk ↑Γ(S, V) ↑Γ(X, U) ↑Γ(X, U) (chartAlgebra f V U hUV).toSMul _
      fun _ _ _ ↦ mul_left_comm _ _ _)
    (SMulCommClass.mk fun _ _ _ ↦ mul_left_comm _ _ _)

/-- Coercion of `ChartDerivation f V U hUV` to functions `Γ(X, U) → Γ(X, U)`. -/
noncomputable instance instFunLikeChartDerivation {X S : Scheme.{u}} (f : X ⟶ S)
    (V : S.Opens) (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V) :
    FunLike (ChartDerivation f V U hUV) ↑Γ(X, U) ↑Γ(X, U) :=
  @_root_.Derivation.instFunLike ↑Γ(S, V) ↑Γ(X, U) ↑Γ(X, U) _ _ _ (chartAlgebra f V U hUV) _
    (@Algebra.toModule ↑Γ(S, V) ↑Γ(X, U) _ _ (chartAlgebra f V U hUV))

/-- Evaluating the zero chart derivation on any local section yields `0`. -/
@[simp]
lemma zero_apply_chartDerivation {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens) (U : X.Opens)
    (hUV : U ≤ f ⁻¹ᵁ V) (a : ↑Γ(X, U)) : (0 : ChartDerivation f V U hUV) a = 0 := rfl

/-- Pointwise evaluation of a `ChartDerivation` on a local section `a : Γ(X, U)`. -/
noncomputable def chartDerivationApply {X S : Scheme.{u}} {f : X ⟶ S} {V : S.Opens} {U : X.Opens}
    {hUV : U ≤ f ⁻¹ᵁ V} (D : ChartDerivation f V U hUV) (a : ↑Γ(X, U)) : ↑Γ(X, U) :=
  let fn {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
      (d : _root_.Derivation R A A) (x : A) : A := d x
  @fn ↑Γ(S, V) ↑Γ(X, U) _ _ (chartAlgebra f V U hUV) D a

/-- Pointwise additivity of `chartDerivationApply` in the chart derivation. -/
@[simp, grind =] theorem chartDerivationApply_add {X S : Scheme.{u}} {f : X ⟶ S} {V : S.Opens}
    {U : X.Opens} {hUV : U ≤ f ⁻¹ᵁ V} (D₁ D₂ : ChartDerivation f V U hUV)
    (a : ↑Γ(X, U)) :
    chartDerivationApply (D₁ + D₂) a =
      chartDerivationApply D₁ a + chartDerivationApply D₂ a := rfl

/-- Pointwise `Γ(X, U)`-scalar homogeneity of `chartDerivationApply` in the chart derivation. -/
@[simp, grind =] theorem chartDerivationApply_smul {X S : Scheme.{u}} {f : X ⟶ S} {V : S.Opens}
    {U : X.Opens} {hUV : U ≤ f ⁻¹ᵁ V} (c : ↑Γ(X, U)) (D : ChartDerivation f V U hUV)
    (a : ↑Γ(X, U)) : chartDerivationApply (c • D) a = c * chartDerivationApply D a := rfl

/-- A chart connection on `M : X.Modules` over `(U, V)` (`U ≤ f ⁻¹ᵁ V`) along `f : X ⟶ S`,
i.e. a `Γ(S, V)`-connection on `Γ(M, U)` over `Γ(X, U)`. -/
def ChartConnection {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens)
    (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V) (M : X.Modules) : Type u :=
  @ModuleConnection ↑Γ(S, V) ↑Γ(X, U) ↑Γ(M, U) _ _ (chartAlgebra f V U hUV) _
    (chartBaseModule f V U hUV M) _

/-- Integrability predicate for a `ChartConnection` on `M : X.Modules` over `U ≤ f ⁻¹ᵁ V`. -/
def ChartConnection.IsIntegrable {X S : Scheme.{u}} {f : X ⟶ S} {V : S.Opens}
    {U : X.Opens} {hUV : U ≤ f ⁻¹ᵁ V} {M : X.Modules}
    (conn : ChartConnection f V U hUV M) : Prop :=
  @ModuleConnection.IsIntegrable ↑Γ(S, V) ↑Γ(X, U) ↑Γ(M, U) _ _ (chartAlgebra f V U hUV) _
    (chartBaseModule f V U hUV M) _ conn

/-- Bundled `Γ(X, U)`-linear `p`-curvature of a `ChartConnection` when `Γ(X, U)` has prime
characteristic `p`. -/
noncomputable def ChartConnection.pCurvature {X S : Scheme.{u}} {f : X ⟶ S} {V : S.Opens}
    {U : X.Opens} {hUV : U ≤ f ⁻¹ᵁ V} {M : X.Modules} (p : ℕ) [Fact p.Prime]
    [CharP ↑Γ(X, U) p] (conn : ChartConnection f V U hUV M)
    (D : ChartDerivation f V U hUV) : Module.End ↑Γ(X, U) ↑Γ(M, U) :=
  @ModuleConnection.pCurvature ↑Γ(S, V) ↑Γ(X, U) ↑Γ(M, U) _ _ (chartAlgebra f V U hUV) _
    (chartBaseModule f V U hUV M) _ (chartScalarTower f V U hUV M) p _ _ conn D

/-- Single-derivation `p`-curvature `HiggsModule` induced by an integrable `ChartConnection`. -/
noncomputable def ChartConnection.pCurvatureSingleHiggsModule {X S : Scheme.{u}} {f : X ⟶ S}
    {V : S.Opens} {U : X.Opens} {hUV : U ≤ f ⁻¹ᵁ V} {M : X.Modules} (p : ℕ) [Fact p.Prime]
    [CharP ↑Γ(X, U) p] {conn : ChartConnection f V U hUV M} (hconn : conn.IsIntegrable)
    (D : ChartDerivation f V U hUV) : HiggsModule ↑Γ(X, U) ↑Γ(X, U) ↑Γ(M, U) :=
  @ModuleConnection.pCurvatureSingleHiggsModule ↑Γ(S, V) ↑Γ(X, U) ↑Γ(M, U) _ _
    (chartAlgebra f V U hUV) _ (chartBaseModule f V U hUV M) _ (chartScalarTower f V U hUV M)
    p _ _ conn hconn D

/-- Chart Higgs module on `M : X.Modules` over `(U, V)` (`U ≤ f ⁻¹ᵁ V`) along `f : X ⟶ S`,
with coefficient module `ChartDerivation f V U hUV`. -/
abbrev ChartHiggsModule {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens)
    (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V) (M : X.Modules) : Type u :=
  HiggsModule ↑Γ(X, U) (ChartDerivation f V U hUV) ↑Γ(M, U)

/-- Canonical `Γ(X, U)`-linear equivalence `Γ(X, U) ≃ₗ[Γ(X, U)] Γ(𝟙_ X.Modules, U)` on
the monoidal unit structure module `𝟙_ X.Modules`. -/
noncomputable def unitSectionsLinearEquiv (X : Scheme.{u}) (U : X.Opens) :
    ↑Γ(X, U) ≃ₗ[↑Γ(X, U)] ↑Γ(𝟙_ X.Modules, U) :=
  ⟨⟨⟨id, fun _ _ ↦ rfl⟩, fun r a ↦ (@Scheme.Modules.unit_smul_eq_mul X U r a).symm⟩,
    id, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical `Γ(X, U)`-linear equivalence `Γ(M, U) × Γ(N, U) ≃ₗ[Γ(X, U)] Γ(M ⊞ N, U)`
for a binary biproduct in `X.Modules`. -/
noncomputable def biprodSectionsLinearEquiv {X : Scheme.{u}} (M N : X.Modules) (U : X.Opens) :
    (↑Γ(M, U) × ↑Γ(N, U)) ≃ₗ[↑Γ(X, U)] ↑Γ(M ⊞ N, U) where
  toFun xy := (biprod.inl : M ⟶ M ⊞ N).app U xy.1 + (biprod.inr : N ⟶ M ⊞ N).app U xy.2
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' r xy := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Scheme.Modules.Hom.app_smul,
      smul_add]
  invFun s := ((biprod.fst : M ⊞ N ⟶ M).app U s, (biprod.snd : M ⊞ N ⟶ N).app U s)
  left_inv xy := by
    ext <;> simp [map_add, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]
  right_inv s := by
    have htot := congrArg (fun φ : M ⊞ N ⟶ M ⊞ N ↦ φ.app U s)
      (biprod.total :
        (biprod.fst : M ⊞ N ⟶ M) ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 (M ⊞ N))
    simpa only [Scheme.Modules.Hom.add_app, AddCommGrpCat.hom_add, AddMonoidHom.add_apply,
      Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Scheme.Modules.Hom.id_app,
      ConcreteCategory.id_apply] using htot

/-- Transport an algebraic `R`-derivation of `A` to a global chart derivation on
`Spec.map (CommRingCat.ofHom (algebraMap R A))`. -/
noncomputable def specGlobalChartDerivation {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (D : _root_.Derivation R A A) :
    ChartDerivation (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⊤ ⊤
      (Scheme.Hom.preimage_top _ ▸ le_rfl) :=
  let φ : CommRingCat.of R ⟶ CommRingCat.of A := CommRingCat.ofHom (algebraMap R A)
  let f : Spec (.of A) ⟶ Spec (.of R) := Spec.map φ
  let eR : ↑Γ(Spec (.of R), ⊤) ≃+* R := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  let eA : ↑Γ(Spec (.of A), ⊤) ≃+* A := (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
  let fn {R₀ A₀ : Type u} [CommRing R₀] [CommRing A₀] [Algebra R₀ A₀]
      (gR : R₀ →+* R) (gA : A₀ ≃+* A)
      (hr : ∀ r : R₀, gA (algebraMap R₀ A₀ r) = algebraMap R A (gR r)) :
      _root_.Derivation R₀ A₀ A₀ :=
    { toLinearMap :=
        { toFun := fun s ↦ gA.symm (D (gA s))
          map_add' := fun s₁ s₂ ↦ by simp [map_add]
          map_smul' := fun r s ↦ by
            rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul, hr,
              ← Algebra.smul_def, D.map_smul, Algebra.smul_def, map_mul, ← hr,
              gA.symm_apply_apply] }
      map_one_eq_zero' := by simp
      leibniz' := fun s₁ s₂ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, map_mul, D.leibniz, map_add,
          gA.symm_apply_apply] }
  @fn ↑Γ(Spec (.of R), ⊤) ↑Γ(Spec (.of A), ⊤) _ _
    (chartAlgebra f ⊤ ⊤ (f.preimage_top ▸ le_rfl))
    eR.toRingHom eA (fun r ↦ ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality φ) r)

/-- Evaluation of `specGlobalChartDerivation D` on global sections identified via
`Scheme.ΓSpecIso`. -/
@[simp, grind =] theorem specGlobalChartDerivation_coord {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (D : _root_.Derivation R A A) (a : A) :
    chartDerivationApply (specGlobalChartDerivation D) ((Scheme.ΓSpecIso (.of A)).inv a) =
      (Scheme.ΓSpecIso (.of A)).inv (D a) := by
  change (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm
    (D ((Scheme.ΓSpecIso (.of A)).hom ((Scheme.ΓSpecIso (.of A)).inv a))) = _
  rw [(Scheme.ΓSpecIso (.of A)).inv_hom_id_apply]; rfl

/-- Relative affine line `𝔸¹_K = Spec (.of (Polynomial K))` over `Spec (.of K)`. -/
noncomputable abbrev affineLineScheme (K : Type u) [CommRing K] : Scheme.{u} := Spec (.of K[X])

/-- Structure morphism `𝔸¹_K ⟶ Spec (.of K)` induced by `algebraMap K (Polynomial K)`. -/
noncomputable def affineLineToSpec (K : Type u) [CommRing K] :
    affineLineScheme K ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K K[X]))

/-- Global coordinate section `T ∈ Γ(𝔸¹_K, ⊤)` corresponding to `Polynomial.X`. -/
noncomputable def affineLineCoord (K : Type u) [CommRing K] : ↑Γ(affineLineScheme K, ⊤) :=
  (Scheme.ΓSpecIso (.of (Polynomial K))).inv X

/-- Global coordinate derivation `∂_T` on `𝔸¹_K ⟶ Spec (.of K)`. -/
noncomputable def affineLineDeriv (K : Type u) [CommRing K] :
    ChartDerivation (affineLineToSpec K) ⊤ ⊤ (Scheme.Hom.preimage_top _ ▸ le_rfl) :=
  specGlobalChartDerivation (Polynomial.derivative' (R := K))

/-- The coordinate derivation `∂_T` evaluates to `1` on the coordinate section `T`. -/
@[simp, grind =] theorem affineLineDeriv_coord (K : Type u) [CommRing K] :
    chartDerivationApply (affineLineDeriv K) (affineLineCoord K) = 1 := by
  change chartDerivationApply (specGlobalChartDerivation (Polynomial.derivative' (R := K)))
    ((Scheme.ΓSpecIso (.of (Polynomial K))).inv X) = 1
  rw [specGlobalChartDerivation_coord, Polynomial.derivative'_apply, derivative_X, map_one]

/-- Coordinate evaluation `Γ(𝔸¹_K, ⊤)`-linear map `D ↦ D(T)` on global chart derivations of
`𝔸¹_K ⟶ Spec (.of K)`. -/
noncomputable def affineLineEvalCoord (K : Type u) [CommRing K] :
    ChartDerivation (affineLineToSpec K) ⊤ ⊤
      (Scheme.Hom.preimage_top _ ▸ le_rfl) →ₗ[↑Γ(affineLineScheme K, ⊤)]
      ↑Γ(affineLineScheme K, ⊤) where
  toFun D := chartDerivationApply D (affineLineCoord K)
  map_add' D₁ D₂ := chartDerivationApply_add D₁ D₂ (affineLineCoord K)
  map_smul' c D := by rw [RingHom.id_apply, chartDerivationApply_smul, smul_eq_mul]

/-- Evaluation of `affineLineEvalCoord K` on a global chart derivation `D`. -/
@[simp, grind =] theorem affineLineEvalCoord_apply (K : Type u) [CommRing K]
    (D : ChartDerivation (affineLineToSpec K) ⊤ ⊤ (Scheme.Hom.preimage_top _ ▸ le_rfl)) :
    affineLineEvalCoord K D = chartDerivationApply D (affineLineCoord K) := rfl

/-- Exact-`1`-form chart connection `d + d s₀` on `𝟙_ X.Modules` over `U ≤ f ⁻¹ᵁ V`. -/
noncomputable def chartUnitExactOneFormConnection {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens)
    (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V) (s₀ : ↑Γ(X, U)) :
    ChartConnection f V U hUV (𝟙_ X.Modules) :=
  let fn {R A E : Type u} [CommRing R] [CommRing A] [Algebra R A]
      [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower R A E]
      (x₀ : A) (e : A ≃ₗ[A] E) : ModuleConnection R A E :=
    (ModuleConnection.exactOneFormConnection R x₀).ofLinearEquiv e
  @fn ↑Γ(S, V) ↑Γ(X, U) ↑Γ(𝟙_ X.Modules, U) _ _ (chartAlgebra f V U hUV) _
    (chartBaseModule f V U hUV _) _ (chartScalarTower f V U hUV _) s₀
    (unitSectionsLinearEquiv X U)

/-- Every `chartUnitExactOneFormConnection` is integrable. -/
theorem isIntegrable_chartUnitExactOneFormConnection {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens)
    (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V) (s₀ : ↑Γ(X, U)) :
    (chartUnitExactOneFormConnection f V U hUV s₀).IsIntegrable := by
  let fn {R A E : Type u} [CommRing R] [CommRing A] [Algebra R A]
      [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower R A E]
      (x₀ : A) (e : A ≃ₗ[A] E) :
      ((ModuleConnection.exactOneFormConnection R x₀).ofLinearEquiv e).IsIntegrable :=
    (ModuleConnection.isIntegrable_ofLinearEquiv_iff _ _).mpr
      (ModuleConnection.isIntegrable_exactOneFormConnection (R := R) x₀)
  exact @fn ↑Γ(S, V) ↑Γ(X, U) ↑Γ(𝟙_ X.Modules, U) _ _ (chartAlgebra f V U hUV) _
    (chartBaseModule f V U hUV _) _ (chartScalarTower f V U hUV _) s₀
    (unitSectionsLinearEquiv X U)

/-- Cartier's `p`-curvature formula for `chartUnitExactOneFormConnection` on `𝟙_ X.Modules`. -/
@[simp, grind =] theorem pCurvature_chartUnitExactOneFormConnection {X S : Scheme.{u}} (f : X ⟶ S)
    (V : S.Opens) (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V) (p : ℕ) [Fact p.Prime]
    [CharP ↑Γ(X, U) p] (s₀ : ↑Γ(X, U)) (D : ChartDerivation f V U hUV) :
    (chartUnitExactOneFormConnection f V U hUV s₀).pCurvature p D =
      (chartDerivationApply D s₀) ^ p • LinearMap.id := by
  let fn {R A E : Type u} [CommRing R] [CommRing A] [Algebra R A] [CharP A p]
      [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower R A E]
      (x₀ : A) (e : A ≃ₗ[A] E) (d : _root_.Derivation R A A) :
      ((ModuleConnection.exactOneFormConnection R x₀).ofLinearEquiv e).pCurvature p d =
        (d x₀) ^ p • LinearMap.id := by
    rw [ModuleConnection.pCurvature_ofLinearEquiv,
      ModuleConnection.pCurvature_exactOneFormConnection]
    refine LinearMap.ext fun s ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LinearMap.smul_apply, LinearMap.id_apply, e.map_smul, e.apply_symm_apply,
      LinearMap.smul_apply, LinearMap.id_apply]
  exact @fn ↑Γ(S, V) ↑Γ(X, U) ↑Γ(𝟙_ X.Modules, U) _ _ (chartAlgebra f V U hUV) _ _
    (chartBaseModule f V U hUV _) _ (chartScalarTower f V U hUV _) s₀
    (unitSectionsLinearEquiv X U) D

/-- Global section equivalence
`(Γ(𝔸¹_K, ⊤) × Γ(𝔸¹_K, ⊤)) ≃ₗ[Γ(𝔸¹_K, ⊤)] Γ(𝟙_ (𝔸¹_K).Modules ⊞ 𝟙_ (𝔸¹_K).Modules, ⊤)` on
`𝒪_{𝔸¹_K} ⊞ 𝒪_{𝔸¹_K}`. -/
noncomputable def affineLineRankTwoSectionsEquiv (K : Type u) [CommRing K] :
    (↑Γ(affineLineScheme K, ⊤) × ↑Γ(affineLineScheme K, ⊤)) ≃ₗ[↑Γ(affineLineScheme K, ⊤)]
      ↑Γ(𝟙_ (affineLineScheme K).Modules ⊞ 𝟙_ (affineLineScheme K).Modules, ⊤) :=
  ((unitSectionsLinearEquiv (affineLineScheme K) ⊤).prodCongr
    (unitSectionsLinearEquiv (affineLineScheme K) ⊤)).trans
      (biprodSectionsLinearEquiv
        (𝟙_ (affineLineScheme K).Modules) (𝟙_ (affineLineScheme K).Modules) ⊤)

/-- Rank-`2` Jordan `ChartHiggsModule` `(x, y) ↦ (0, a * T * x)` transported to global sections
of `𝟙_ (affineLineScheme K).Modules ⊞ 𝟙_ (affineLineScheme K).Modules` on
`𝔸¹_K ⟶ Spec (.of K)`. -/
noncomputable def affineLineJordanChartHiggs (K : Type u) [CommRing K] :
    ChartHiggsModule (affineLineToSpec K) ⊤ ⊤ (Scheme.Hom.preimage_top _ ▸ le_rfl)
      (𝟙_ (affineLineScheme K).Modules ⊞ 𝟙_ (affineLineScheme K).Modules) :=
  ((HiggsModule.jordanHiggsModule (affineLineCoord K)).comap
    (affineLineEvalCoord K)).ofLinearEquiv (affineLineRankTwoSectionsEquiv K)

/-- On `𝔸¹_K ⟶ Spec (.of K)`, `affineLineJordanChartHiggs K` has nilpotence level `1`. -/
theorem hasNilpotenceLevel_one_affineLineJordanChartHiggs (K : Type u) [CommRing K] :
    (affineLineJordanChartHiggs K).HasNilpotenceLevel 1 := by
  rw [affineLineJordanChartHiggs, HiggsModule.hasNilpotenceLevel_ofLinearEquiv_iff]
  exact (HiggsModule.hasNilpotenceLevel_one_jordanHiggsModule (affineLineCoord K)).comap
    (affineLineEvalCoord K)

/-- On `𝔸¹_K ⟶ Spec (.of K)`, `affineLineJordanChartHiggs K` is a nilpotent Higgs module. -/
theorem isNilpotentHiggs_affineLineJordanChartHiggs (K : Type u) [CommRing K] :
    (affineLineJordanChartHiggs K).IsNilpotentHiggs :=
  (hasNilpotenceLevel_one_affineLineJordanChartHiggs K).isNilpotentHiggs

/-- Over any nontrivial commutative ring `K`, `affineLineJordanChartHiggs K` acts nontrivially
along `∂_T` (and in particular is nonzero). -/
theorem affineLineJordanChartHiggs_deriv_ne_zero (K : Type u) [CommRing K] [Nontrivial K] :
    affineLineJordanChartHiggs K (affineLineDeriv K) ≠ 0 := by
  intro h
  have h1 := LinearMap.congr_fun h (affineLineRankTwoSectionsEquiv K (1, 0))
  simp only [affineLineJordanChartHiggs, HiggsModule.ofLinearEquiv_apply,
    LinearEquiv.symm_apply_apply, HiggsModule.comap_apply, affineLineEvalCoord_apply,
    affineLineDeriv_coord, HiggsModule.jordanHiggsModule_apply, one_mul, mul_one,
    LinearMap.zero_apply] at h1
  have hpair : ((0 : ↑Γ(affineLineScheme K, ⊤)), affineLineCoord K) = (0, 0) :=
    (affineLineRankTwoSectionsEquiv K).injective
      (h1.trans (map_zero (affineLineRankTwoSectionsEquiv K)).symm)
  have hcoord : affineLineCoord K = 0 := congrArg Prod.snd hpair
  have hX : (X : Polynomial K) = 0 := by
    simpa [affineLineCoord] using congrArg (Scheme.ΓSpecIso (.of (Polynomial K))).hom hcoord
  exact X_ne_zero hX

/-- Over any nontrivial commutative ring `K`, `affineLineJordanChartHiggs K` is a nonzero
`ChartHiggsModule` on
`𝟙_ (affineLineScheme K).Modules ⊞ 𝟙_ (affineLineScheme K).Modules`. -/
theorem affineLineJordanChartHiggs_ne_zero (K : Type u) [CommRing K] [Nontrivial K] :
    (affineLineJordanChartHiggs K).theta ≠ 0 :=
  fun h ↦ affineLineJordanChartHiggs_deriv_ne_zero K (LinearMap.congr_fun h (affineLineDeriv K))

end Charts

section CharPWitnesses

/-- Characteristic `p` instance on global sections `Γ(𝔸¹_{𝔽_p}, ⊤)`. -/
scoped instance instCharPAffineLineGlobalSections (p : ℕ) :
    CharP ↑Γ(affineLineScheme (ZMod p), ⊤) p := by
  let e := (Scheme.ΓSpecIso (.of (Polynomial (ZMod p)))).commRingCatIsoToRingEquiv
  refine ⟨fun n ↦ ?_⟩
  rw [← EmbeddingLike.map_eq_zero_iff (f := e), map_natCast]
  exact CharP.cast_eq_zero_iff (Polynomial (ZMod p)) p n

/-- Global exact-`1`-form chart connection `d + d T` on the structure sheaf
`𝟙_ (affineLineScheme (ZMod p)).Modules` over `𝔸¹_{𝔽_p} ⟶ Spec (.of (ZMod p))`. -/
noncomputable def affineLineExactOneFormConnection (p : ℕ) :
    ChartConnection (affineLineToSpec (ZMod p)) ⊤ ⊤ (Scheme.Hom.preimage_top _ ▸ le_rfl)
      (𝟙_ (affineLineScheme (ZMod p)).Modules) :=
  chartUnitExactOneFormConnection (affineLineToSpec (ZMod p)) ⊤ ⊤
    (Scheme.Hom.preimage_top _ ▸ le_rfl)
    (affineLineCoord (ZMod p))

/-- The global chart connection `d + d T` on `𝟙_ (affineLineScheme (ZMod p)).Modules` is
integrable. -/
theorem isIntegrable_affineLineExactOneFormConnection (p : ℕ) :
    (affineLineExactOneFormConnection p).IsIntegrable :=
  isIntegrable_chartUnitExactOneFormConnection (affineLineToSpec (ZMod p)) ⊤ ⊤
    (Scheme.Hom.preimage_top _ ▸ le_rfl) (affineLineCoord (ZMod p))

/-- On `𝔸¹_{𝔽_p} ⟶ Spec (.of (ZMod p))` (`p` prime), the `p`-curvature of `d + d T` on
`𝟙_ (affineLineScheme (ZMod p)).Modules` along `∂_T` equals `LinearMap.id`. -/
@[simp, grind =] theorem pCurvature_affineLineExactOneFormConnection (p : ℕ) [Fact p.Prime] :
    (affineLineExactOneFormConnection p).pCurvature p (affineLineDeriv (ZMod p)) =
      LinearMap.id := by
  rw [affineLineExactOneFormConnection, pCurvature_chartUnitExactOneFormConnection,
    affineLineDeriv_coord, one_pow, one_smul]

/-- On `𝔸¹_{𝔽_p} ⟶ Spec (.of (ZMod p))` (`p` prime), the `p`-curvature of `d + d T` along
`∂_T` is nonzero. -/
theorem pCurvature_affineLineExactOneFormConnection_ne_zero (p : ℕ) [Fact p.Prime] :
    (affineLineExactOneFormConnection p).pCurvature p (affineLineDeriv (ZMod p)) ≠ 0 := by
  have : Nontrivial ↑Γ(affineLineScheme (ZMod p), ⊤) :=
    (Scheme.ΓSpecIso (.of (Polynomial (ZMod p)))).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  rw [pCurvature_affineLineExactOneFormConnection p]
  intro h
  have h1 := LinearMap.congr_fun h (unitSectionsLinearEquiv (affineLineScheme (ZMod p)) ⊤ 1)
  simp only [LinearMap.id_apply, LinearMap.zero_apply] at h1
  exact one_ne_zero ((unitSectionsLinearEquiv (affineLineScheme (ZMod p)) ⊤).injective
    (h1.trans (map_zero _).symm))

/-- Single-derivation `p`-curvature `HiggsModule` of `d + d T` along `∂_T` on
`𝟙_ (affineLineScheme (ZMod p)).Modules`. -/
noncomputable def affineLineExactOneFormSingleHiggs (p : ℕ) [Fact p.Prime] :
    HiggsModule ↑Γ(affineLineScheme (ZMod p), ⊤) ↑Γ(affineLineScheme (ZMod p), ⊤)
      ↑Γ(𝟙_ (affineLineScheme (ZMod p)).Modules, ⊤) :=
  (affineLineExactOneFormConnection p).pCurvatureSingleHiggsModule p
    (isIntegrable_affineLineExactOneFormConnection p) (affineLineDeriv (ZMod p))

/-- On `𝔸¹_{𝔽_p} ⟶ Spec (.of (ZMod p))` (`p` prime), the single-derivation `p`-curvature
Higgs module of `d + d T` on `𝟙_ (affineLineScheme (ZMod p)).Modules` is not nilpotent. -/
theorem not_isNilpotentHiggs_affineLineExactOneFormSingleHiggs (p : ℕ) [Fact p.Prime] :
    ¬ (affineLineExactOneFormSingleHiggs p).IsNilpotentHiggs := by
  have : Nontrivial ↑Γ(affineLineScheme (ZMod p), ⊤) :=
    (Scheme.ΓSpecIso (.of (Polynomial (ZMod p)))).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  let e := unitSectionsLinearEquiv (affineLineScheme (ZMod p)) ⊤
  have heq : (affineLineExactOneFormSingleHiggs p).ofLinearEquiv e.symm =
      HiggsModule.idHiggsModule ↑Γ(affineLineScheme (ZMod p), ⊤) := by
    ext a b
    change e.symm ((a • (affineLineExactOneFormConnection p).pCurvature p
      (affineLineDeriv (ZMod p))) (e b)) = a * b
    rw [pCurvature_affineLineExactOneFormConnection p, LinearMap.smul_apply, LinearMap.id_apply,
      ← e.map_smul, e.symm_apply_apply, smul_eq_mul]
  rw [← HiggsModule.isNilpotentHiggs_ofLinearEquiv_iff (affineLineExactOneFormSingleHiggs p)
    e.symm, heq]
  exact HiggsModule.not_isNilpotentHiggs_idHiggsModule

/-- Global `p`-curvature `ChartHiggsModule` of `d + d T` on
`𝟙_ (affineLineScheme (ZMod p)).Modules`. -/
noncomputable def affineLineExactOneFormChartHiggs (p : ℕ) [Fact p.Prime] :
    ChartHiggsModule (affineLineToSpec (ZMod p)) ⊤ ⊤ (Scheme.Hom.preimage_top _ ▸ le_rfl)
      (𝟙_ (affineLineScheme (ZMod p)).Modules) :=
  (affineLineExactOneFormSingleHiggs p).comap (affineLineEvalCoord (ZMod p))

/-- The global `p`-curvature `ChartHiggsModule` of `d + d T` on
`𝟙_ (affineLineScheme (ZMod p)).Modules` is not nilpotent. -/
theorem not_isNilpotentHiggs_affineLineExactOneFormChartHiggs (p : ℕ) [Fact p.Prime] :
    ¬ (affineLineExactOneFormChartHiggs p).IsNilpotentHiggs := by
  let secDeriv : ↑Γ(affineLineScheme (ZMod p), ⊤) →ₗ[↑Γ(affineLineScheme (ZMod p), ⊤)]
      ChartDerivation (affineLineToSpec (ZMod p)) ⊤ ⊤ (Scheme.Hom.preimage_top _ ▸ le_rfl) :=
    LinearMap.toSpanSingleton ↑Γ(affineLineScheme (ZMod p), ⊤) _ (affineLineDeriv (ZMod p))
  intro hnil
  have hsec : (affineLineExactOneFormChartHiggs p).comap secDeriv =
      affineLineExactOneFormSingleHiggs p := by
    ext a s
    have hmap : affineLineEvalCoord (ZMod p) (secDeriv a) = a := by
      rw [LinearMap.toSpanSingleton_apply, LinearMap.map_smul, affineLineEvalCoord_apply,
        affineLineDeriv_coord, smul_eq_mul, mul_one]
    rw [HiggsModule.comap_apply, affineLineExactOneFormChartHiggs, HiggsModule.comap_apply, hmap]
  exact not_isNilpotentHiggs_affineLineExactOneFormSingleHiggs p (hsec ▸ hnil.comap secDeriv)

end CharPWitnesses

end AlgebraicGeometry.Scheme.Modules
