module

public import PaperLib.RingTheory.Dagger.DeRhamComplex.Cohomology
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.Padics.PadicNumbers

import PaperLib.RingTheory.Dagger.PoincareLemma.FibreHomotopy
import Mathlib.Analysis.Normed.Field.Ultra

/-!
# The Overconvergent Poincaré Lemma and Characteristic-`p` Sharpness

Building on the fibre-integration homotopy equivalence in
`PaperLib.RingTheory.Dagger.PoincareLemma.FibreHomotopy`, this module proves the overconvergent
Poincaré lemma in all degrees over a characteristic-zero complete ultrametric normed field `K` and
establishes sharpness of the characteristic-zero hypothesis in prime characteristic `p`:

1. **Inductive homotopy equivalence and acyclicity (`washnitzerSingleZeroHomotopyEquiv`,
   `ker_deRhamDiff_zero_washnitzer`, `deRhamCohomologyZeroWashnitzerEquiv`,
   `exists_deRhamDiff_eq_of_deRhamDiff_eq_zero`, `exactForms_eq_closedForms_washnitzer`,
   `subsingleton_deRhamCohomology_washnitzer_of_pos`)**:
   Inducting over `[Finite σ]` identifies `(CochainComplex.single₀ _).obj K` up to categorical
   cochain homotopy equivalence with `Omega.deRhamComplex K (washnitzerAlgebra σ K)`, computes
   `ker(d^0) = range(K → W_σ(K))` and `H^0_dR(W_σ(K)/K) ≃ₗ[K] K`, and proves that every closed
   overconvergent `p`-form (`p ≥ 1`) is exact (`H^p_dR(W_σ(K)/K) = 0`).
2. **Characteristic-`p` non-exactness (`charPForm`,
   `nontrivial_deRhamCohomology_one_washnitzerFinOne_of_charP`)**:
   Over any complete ultrametric normed field `K` of prime characteristic `p`, the `1`-form
   `ω_p = X_0^(p - 1) • d X_0` on `W_1(K)` is closed and nonzero yet not exact, witnessing
   `Nontrivial (deRhamCohomology K (washnitzerAlgebra (Fin 1) K) 1)`.
3. **Concrete witnesses (`instNontrivialDeRhamCohomologyZeroPadicTwo`,
   `zmodPrime_deRhamCohomology_one_nontrivial`)**:
   Instantiates characteristic zero on `ℚ_[2]` and prime characteristic on `ZMod p` equipped with
   its discrete complete ultrametric norm.

## Main declarations

* `Dagger.Omega.deRhamComplexIsoOfAlgEquiv`,
  `Dagger.Omega.deRhamComplexIsoOfAlgEquiv_hom`,
  `Dagger.Omega.deRhamComplexIsoOfAlgEquiv_inv`,
  `Dagger.Omega.singleZeroIsoWashnitzerFinZero`,
  `Dagger.Omega.singleZeroIsoWashnitzerFinZero_hom_f_zero`,
  `Dagger.Omega.washnitzerSingleZeroHomotopyEquiv`,
  `Dagger.Omega.washnitzerSingleZeroHomotopyEquiv_hom_f_zero`,
  `Dagger.Omega.ker_deRhamDiff_zero_washnitzer`,
  `Dagger.Omega.deRhamCohomologyZeroWashnitzerEquiv`,
  `Dagger.Omega.deRhamCohomologyZeroWashnitzerEquiv_symm_apply`,
  `Dagger.Omega.exists_deRhamDiff_eq_of_deRhamDiff_eq_zero`,
  `Dagger.Omega.exists_deRhamDiff_sub_one_eq`,
  `Dagger.Omega.exactForms_eq_closedForms_washnitzer`,
  `Dagger.Omega.subsingleton_deRhamCohomology_washnitzer_of_pos`,
  `Dagger.Omega.instSubsingletonDeRhamCohomologyWashnitzerSucc`
* `Dagger.Omega.charPForm`,
  `Dagger.Omega.coe_charPForm`,
  `Dagger.Omega.deRhamDiff_charPForm`,
  `Dagger.Omega.charPForm_ne_zero`,
  `Dagger.Omega.charPForm_not_mem_range_deRhamDiff_zero`,
  `Dagger.Omega.mk_charPForm_ne_zero`,
  `Dagger.Omega.nontrivial_deRhamCohomology_one_washnitzerFinOne_of_charP`
* `Dagger.Omega.instNontrivialDeRhamCohomologyZeroPadicTwo`,
  `Dagger.Omega.zmodPrime_deRhamCohomology_one_nontrivial`
-/

public section

open CategoryTheory

namespace Dagger.Omega

open TauCeti.Dagger TauCeti.Dagger.Omega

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

/-! ### 1. Overconvergent Poincaré lemma in all degrees on `W_σ(K)` (`CharZero K`) -/

section PoincareLemma

/-- Canonical linear order on `Option (Fin n)` transferred along `finSuccEquiv n`. -/
private local instance instLinearOrderOptionFin (n : ℕ) : LinearOrder (Option (Fin n)) :=
  LinearOrder.lift' (finSuccEquiv n).symm (finSuccEquiv n).symm.injective

/-- Categorical cochain isomorphism on `deRhamComplex` induced by an algebra isomorphism in the
same universe. -/
noncomputable def deRhamComplexIsoOfAlgEquiv.{u, v} {K : Type u} [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {A B : Type v} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
    [IsDaggerAlgebra K A] [IsDaggerAlgebra K B] (e : A ≃ₐ[K] B) :
    deRhamComplex K A ≅ deRhamComplex K B where
  hom := deRhamComplexMap e.toAlgHom
  inv := deRhamComplexMap e.symm.toAlgHom
  hom_inv_id := by rw [← deRhamComplexMap_comp, AlgEquiv.symm_comp, deRhamComplexMap_id]
  inv_hom_id := by rw [← deRhamComplexMap_comp, AlgEquiv.comp_symm, deRhamComplexMap_id]

/-- The forward morphism of `deRhamComplexIsoOfAlgEquiv e` is `deRhamComplexMap e.toAlgHom`. -/
@[simp]
theorem deRhamComplexIsoOfAlgEquiv_hom.{u, v} {K : Type u} [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {A B : Type v} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
    [IsDaggerAlgebra K A] [IsDaggerAlgebra K B] (e : A ≃ₐ[K] B) :
    (deRhamComplexIsoOfAlgEquiv e).hom = deRhamComplexMap e.toAlgHom :=
  (rfl)

/-- The inverse morphism of `deRhamComplexIsoOfAlgEquiv e` is
`deRhamComplexMap e.symm.toAlgHom`. -/
@[simp]
theorem deRhamComplexIsoOfAlgEquiv_inv.{u, v} {K : Type u} [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {A B : Type v} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
    [IsDaggerAlgebra K A] [IsDaggerAlgebra K B] (e : A ≃ₐ[K] B) :
    (deRhamComplexIsoOfAlgEquiv e).inv = deRhamComplexMap e.symm.toAlgHom :=
  (rfl)

section SingleZeroHomotopyEquiv

universe u
variable (K : Type u) [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- Base-case cochain isomorphism `(CochainComplex.single₀ (ModuleCat K)).obj K ≅
deRhamComplex K (washnitzerAlgebra (Fin 0) K)` induced by `algebraMap K W₀`. -/
noncomputable def singleZeroIsoWashnitzerFinZero :
    (CochainComplex.single₀ (ModuleCat K)).obj (ModuleCat.of K K) ≅
      deRhamComplex K (washnitzerAlgebra (Fin 0) K) := by
  let W₀ := washnitzerAlgebra (Fin 0) K
  let e₀ : ModuleCat.of K K ≅ (deRhamComplex K W₀).X 0 :=
    (washnitzerAlgebra.isEmptyAlgEquiv (Fin 0) K).symm.toLinearEquiv.toModuleIso
      ≪≫ ((exteriorPower.zeroEquiv W₀ (Omega K W₀)).restrictScalars K).symm.toModuleIso
      ≪≫ (deRhamComplexXIso K W₀ 0).symm
  have hd0 : e₀.hom ≫ (deRhamComplex K W₀).d 0 1 = 0 := by
    have : Subsingleton (⋀[W₀]^1 (Omega K W₀)) :=
      instSubsingletonExteriorPowerWashnitzerEmptySucc K 0
    refine (cancel_mono (deRhamComplexXIso K W₀ 1).hom).mp ?_
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun _ ↦ Subsingleton.elim _ _
  refine
    { hom := (CochainComplex.fromSingle₀Equiv (deRhamComplex K W₀) (ModuleCat.of K K)).symm
        ⟨e₀.hom, hd0⟩
      inv := (CochainComplex.toSingle₀Equiv (deRhamComplex K W₀) (ModuleCat.of K K)).symm e₀.inv
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply HomologicalComplex.to_single_hom_ext
    simp
  · ext p : 1
    cases p with
    | zero => simp
    | succ p =>
      have : Subsingleton (⋀[W₀]^(p + 1) (Omega K W₀)) :=
        instSubsingletonExteriorPowerWashnitzerEmptySucc K p
      refine (cancel_mono (deRhamComplexXIso K W₀ (p + 1)).hom).mp ?_
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun _ ↦ Subsingleton.elim _ _

/-- Inductive `HomotopyEquiv` `(single₀).obj K ≃ deRhamComplex K (washnitzerAlgebra (Fin n) K)` for
every `n : ℕ`. -/
private noncomputable def washnitzerFinHomotopyEquiv [CharZero K] :
    (n : ℕ) →
      HomotopyEquiv ((CochainComplex.single₀ (ModuleCat K)).obj (ModuleCat.of K K))
        (deRhamComplex K (washnitzerAlgebra (Fin n) K))
  | 0 => HomotopyEquiv.ofIso (singleZeroIsoWashnitzerFinZero K)
  | n + 1 =>
    let eOpt : washnitzerAlgebra (Option (Fin n)) K ≃ₐ[K] washnitzerAlgebra (Fin (n + 1)) K :=
      washnitzerAlgebra.renameAlgEquiv (finSuccEquiv n).symm
    (washnitzerFinHomotopyEquiv n).trans <|
      (washnitzerOptionHomotopyEquiv (Fin n) K).trans
        (HomotopyEquiv.ofIso (deRhamComplexIsoOfAlgEquiv eOpt))

private noncomputable def scalarToDeRhamZero (A : Type u) [CommRing A] [Algebra K A]
    [IsDaggerAlgebra K A] :
    ((CochainComplex.single₀ (ModuleCat K)).obj (ModuleCat.of K K)).X 0 ⟶ (deRhamComplex K A).X 0 :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (ModuleCat.of K K)).hom ≫
    ModuleCat.ofHom (Algebra.linearMap K A) ≫
    ModuleCat.ofHom ((exteriorPower.zeroEquiv A (Omega K A)).restrictScalars K).symm.toLinearMap ≫
    (deRhamComplexXIso K A 0).inv

/-- Degree-`0` component of `(singleZeroIsoWashnitzerFinZero K).hom`: it agrees with the scalar
structure map `K → washnitzerAlgebra (Fin 0) K` followed by `zeroEquiv.symm` and
`(deRhamComplexXIso K _ 0).inv`. -/
theorem singleZeroIsoWashnitzerFinZero_hom_f_zero :
    (singleZeroIsoWashnitzerFinZero K).hom.f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (ModuleCat.of K K)).hom ≫
        ModuleCat.ofHom (Algebra.linearMap K (washnitzerAlgebra (Fin 0) K)) ≫
        ModuleCat.ofHom ((exteriorPower.zeroEquiv (washnitzerAlgebra (Fin 0) K)
          (Omega K (washnitzerAlgebra (Fin 0) K))).restrictScalars K).symm.toLinearMap ≫
        (deRhamComplexXIso K (washnitzerAlgebra (Fin 0) K) 0).inv := by
  dsimp only [singleZeroIsoWashnitzerFinZero]
  rw [CochainComplex.fromSingle₀Equiv, Equiv.coe_fn_symm_mk,
    HomologicalComplex.mkHomFromSingle_f]
  simp only [Iso.trans_hom, LinearEquiv.toModuleIso_hom, Iso.symm_hom]
  have heq : (washnitzerAlgebra.isEmptyAlgEquiv (Fin 0) K).symm.toLinearEquiv.toLinearMap =
      Algebra.linearMap K (washnitzerAlgebra (Fin 0) K) := by
    ext1; simp
  rw [heq]

private theorem scalarToDeRhamZero_comp_d (A : Type u) [CommRing A] [Algebra K A]
    [IsDaggerAlgebra K A] :
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (ModuleCat.of K K)).inv ≫
      scalarToDeRhamZero K A ≫ (deRhamComplex K A).d 0 1 = 0 := by
  refine (cancel_mono (deRhamComplexXIso K A 1).hom).mp ?_
  dsimp only [scalarToDeRhamZero]
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, deRhamComplex_d,
    Limits.zero_comp]
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun c ↦ Subtype.ext ?_
  simp [algebraMap_zeroEquiv_symm, exteriorDiff_algebraMap]

private theorem scalarToDeRhamZero_comp_map {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [IsDaggerAlgebra K A] [IsDaggerAlgebra K B] (f : A →ₐ[K] B) :
    scalarToDeRhamZero K A ≫ (deRhamComplexMap f).f 0 = scalarToDeRhamZero K B := by
  refine (cancel_mono (deRhamComplexXIso K B 0).hom).mp ?_
  dsimp only [scalarToDeRhamZero]
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, deRhamComplexMap_f_hom,
    Iso.inv_hom_id_assoc, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]
  congr 2
  refine LinearMap.ext fun c ↦ Subtype.ext ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.restrictScalars_symm_apply,
    Algebra.linearMap_apply, coe_exteriorPowerMap_apply, algebraMap_zeroEquiv_symm,
    exteriorMap_algebraMap, f.commutes]

private theorem washnitzerFinHomotopyEquiv_hom_f_zero [CharZero K] :
    ∀ m : ℕ,
      (washnitzerFinHomotopyEquiv K m).hom.f 0 =
        scalarToDeRhamZero K (washnitzerAlgebra (Fin m) K)
  | 0 => singleZeroIsoWashnitzerFinZero_hom_f_zero K
  | m + 1 => by
    have htrans : (washnitzerFinHomotopyEquiv K (m + 1)).hom.f 0 =
        (washnitzerFinHomotopyEquiv K m).hom.f 0 ≫
          (deRhamComplexMap (washnitzerAlgebra.optionC (σ := Fin m) (R := K))).f 0 ≫
          (deRhamComplexMap (washnitzerAlgebra.renameAlgEquiv (R := K)
            (finSuccEquiv m).symm).toAlgHom).f 0 := by
      change (washnitzerFinHomotopyEquiv K m).hom.f 0 ≫
          (washnitzerOptionHomotopyEquiv (Fin m) K).hom.f 0 ≫
          (deRhamComplexMap (washnitzerAlgebra.renameAlgEquiv (R := K)
            (finSuccEquiv m).symm).toAlgHom).f 0 = _
      rw [washnitzerOptionHomotopyEquiv_hom]
    rw [htrans, washnitzerFinHomotopyEquiv_hom_f_zero m, ← Category.assoc,
      scalarToDeRhamZero_comp_map, scalarToDeRhamZero_comp_map]

/-- **Cochain homotopy equivalence `K[0] ≃ Ω^•_{W_σ(K)/K}`**: for every finite index set
`σ : Type u` over a characteristic-zero complete ultrametric normed field `K : Type u`, the scalar
structure map `K → washnitzerAlgebra σ K` induces a `HomotopyEquiv` in
`CochainComplex (ModuleCat K) ℕ` from `(CochainComplex.single₀ (ModuleCat K)).obj K` to
`deRhamComplex K (washnitzerAlgebra σ K)`. -/
noncomputable def washnitzerSingleZeroHomotopyEquiv (σ : Type u) [Finite σ] [CharZero K] :
    HomotopyEquiv ((CochainComplex.single₀ (ModuleCat K)).obj (ModuleCat.of K K))
      (deRhamComplex K (washnitzerAlgebra σ K)) := by
  classical
  let _ := Fintype.ofFinite σ
  let eσ : washnitzerAlgebra (Fin (Fintype.card σ)) K ≃ₐ[K] washnitzerAlgebra σ K :=
    washnitzerAlgebra.renameAlgEquiv (Fintype.equivFin σ).symm
  let H := (washnitzerFinHomotopyEquiv K (Fintype.card σ)).trans
    (HomotopyEquiv.ofIso (deRhamComplexIsoOfAlgEquiv eσ))
  let φK : (CochainComplex.single₀ (ModuleCat K)).obj (ModuleCat.of K K) ⟶
      deRhamComplex K (washnitzerAlgebra σ K) :=
    (CochainComplex.fromSingle₀Equiv _ _).symm
      ⟨(HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (ModuleCat.of K K)).inv ≫
        scalarToDeRhamZero K (washnitzerAlgebra σ K),
        scalarToDeRhamZero_comp_d K (washnitzerAlgebra σ K)⟩
  have hH_eq : H.hom = φK := by
    apply (CochainComplex.fromSingle₀Equiv _ _).injective
    apply Subtype.ext
    change H.hom.f 0 = φK.f 0
    have hH0 : H.hom.f 0 =
        (washnitzerFinHomotopyEquiv K (Fintype.card σ)).hom.f 0 ≫
          (deRhamComplexMap eσ.toAlgHom).f 0 := rfl
    have hφ0 : φK.f 0 = scalarToDeRhamZero K (washnitzerAlgebra σ K) := by
      dsimp only [φK]
      rw [CochainComplex.fromSingle₀Equiv, Equiv.coe_fn_symm_mk,
        HomologicalComplex.mkHomFromSingle_f, Iso.hom_inv_id_assoc]
    rw [hH0, hφ0, washnitzerFinHomotopyEquiv_hom_f_zero, scalarToDeRhamZero_comp_map]
  exact H.copy (Homotopy.ofEq hH_eq)

/-- Degree-`0` component of `(washnitzerSingleZeroHomotopyEquiv K σ).hom`: it agrees with the
scalar structure map `K → washnitzerAlgebra σ K` followed by `zeroEquiv.symm` and
`(deRhamComplexXIso K _ 0).inv`. -/
theorem washnitzerSingleZeroHomotopyEquiv_hom_f_zero (σ : Type u) [Finite σ] [CharZero K] :
    (washnitzerSingleZeroHomotopyEquiv K σ).hom.f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (ModuleCat.of K K)).hom ≫
        ModuleCat.ofHom (Algebra.linearMap K (washnitzerAlgebra σ K)) ≫
        ModuleCat.ofHom ((exteriorPower.zeroEquiv (washnitzerAlgebra σ K)
          (Omega K (washnitzerAlgebra σ K))).restrictScalars K).symm.toLinearMap ≫
        (deRhamComplexXIso K (washnitzerAlgebra σ K) 0).inv := by
  dsimp only [washnitzerSingleZeroHomotopyEquiv, HomotopyEquiv.copy]
  rw [CochainComplex.fromSingle₀Equiv, Equiv.coe_fn_symm_mk,
    HomologicalComplex.mkHomFromSingle_f, Iso.hom_inv_id_assoc]
  rfl

end SingleZeroHomotopyEquiv

section UniversePolymorphicPoincare

variable (σ K : Type*) [Finite σ] [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K]

local notation "W" => washnitzerAlgebra σ K

/-- **Degree-zero kernel on `W_σ(K)`**: in characteristic zero, `ker(d^0_{W_σ(K)/K})` is precisely
the `K`-scalar line `LinearMap.range (zeroEquiv.symm ∘ₗ Algebra.linearMap K W)`. -/
theorem ker_deRhamDiff_zero_washnitzer :
    LinearMap.ker (deRhamDiff K W 0) =
      LinearMap.range (((exteriorPower.zeroEquiv W (Omega K W)).restrictScalars K).symm.toLinearMap
        ∘ₗ Algebra.linearMap K W) := by
  classical
  let _ := Fintype.ofFinite σ
  ext ω
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  obtain ⟨g, rfl⟩ := ((exteriorPower.zeroEquiv W (Omega K W)).restrictScalars K).symm.surjective ω
  have hval : ((((exteriorPower.zeroEquiv W (Omega K W)).restrictScalars K).symm g :
      ⋀[W]^0 (Omega K W)) : ExteriorAlgebra W (Omega K W)) =
      algebraMap W (ExteriorAlgebra W (Omega K W)) g :=
    algebraMap_zeroEquiv_symm g
  constructor
  · intro hd0
    have hd_zero : d K W g = 0 := by
      have hv := congrArg Subtype.val hd0
      rw [coe_deRhamDiff, hval, exteriorDiff_algebraMap, Submodule.coe_zero,
        ExteriorAlgebra.ι_eq_zero_iff] at hv
      exact hv
    have hp : ∀ i : σ, washnitzerAlgebra.pderiv σ K i g = 0 := fun i ↦ by
      rw [← washnitzerBasis_repr_d, hd_zero, map_zero, Finsupp.zero_apply]
    obtain ⟨c, rfl⟩ := (washnitzerAlgebra.forall_pderiv_eq_zero_iff g).mp hp
    exact ⟨c, rfl⟩
  · rintro ⟨c, hc⟩
    have hg : g = algebraMap K W c :=
      ((exteriorPower.zeroEquiv W (Omega K W)).restrictScalars K).symm.injective hc.symm
    subst hg
    apply Subtype.ext
    rw [coe_deRhamDiff, hval, exteriorDiff_algebraMap, (d K W).map_algebraMap, map_zero,
      Submodule.coe_zero]

/-- Canonical `K`-linear isomorphism `H^0_dR(W_σ(K) / K) ≃ₗ[K] K` for any finite set `σ` in
characteristic zero. -/
noncomputable def deRhamCohomologyZeroWashnitzerEquiv :
    deRhamCohomology K W 0 ≃ₗ[K] K := by
  let ι₀ : K →ₗ[K] ⋀[W]^0 (Omega K W) :=
    ((exteriorPower.zeroEquiv W (Omega K W)).restrictScalars K).symm.toLinearMap ∘ₗ
      Algebra.linearMap K W
  have hinj_ι : Function.Injective ι₀ :=
    ((exteriorPower.zeroEquiv W (Omega K W)).restrictScalars K).symm.injective.comp
      (RingHom.injective (algebraMap K W))
  have hker_eq : LinearMap.range ι₀ = closedForms K W 0 := by
    ext x; rw [mem_closedForms, ← LinearMap.mem_ker, ker_deRhamDiff_zero_washnitzer σ K]
  let eZ : K ≃ₗ[K] closedForms K W 0 :=
    (LinearEquiv.ofInjective ι₀ hinj_ι).trans (LinearEquiv.ofEq _ _ hker_eq)
  have hinj : Function.Injective ((deRhamCohomology.mk K W 0).comp eZ.toLinearMap) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker, LinearMap.comp_apply, deRhamCohomology.mk_eq_zero_iff,
      exactForms_zero, Submodule.mem_bot] at hc
    exact eZ.map_eq_zero_iff.mp (Subtype.ext hc)
  have hsurj : Function.Surjective ((deRhamCohomology.mk K W 0).comp eZ.toLinearMap) :=
    (deRhamCohomology.mk_surjective K W 0).comp eZ.surjective
  exact (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).symm

/-- The inverse of `deRhamCohomologyZeroWashnitzerEquiv σ K` maps `c : K` to the cohomology class
of the constant `0`-form corresponding to `algebraMap K (washnitzerAlgebra σ K) c`. -/
@[simp]
theorem deRhamCohomologyZeroWashnitzerEquiv_symm_apply (c : K) :
    (deRhamCohomologyZeroWashnitzerEquiv σ K).symm c =
      deRhamCohomology.mk K W 0
        ⟨((exteriorPower.zeroEquiv W (Omega K W)).restrictScalars K).symm (algebraMap K W c),
          (mem_closedForms K W _).mpr <|
            LinearMap.mem_ker.mp <|
              (ker_deRhamDiff_zero_washnitzer σ K).symm ▸ ⟨c, rfl⟩⟩ :=
  (rfl)

private theorem exactForms_step_option {n p : ℕ}
    (ih : ∀ ω₀ : ⋀[washnitzerAlgebra (Fin n) K]^(p + 1) (Omega K (washnitzerAlgebra (Fin n) K)),
      deRhamDiff K (washnitzerAlgebra (Fin n) K) (p + 1) ω₀ = 0 →
      ∃ η₀ : ⋀[washnitzerAlgebra (Fin n) K]^p (Omega K (washnitzerAlgebra (Fin n) K)),
        deRhamDiff K (washnitzerAlgebra (Fin n) K) p η₀ = ω₀)
    {ω' : ⋀[washnitzerAlgebra (Option (Fin n)) K]^(p + 1)
      (Omega K (washnitzerAlgebra (Option (Fin n)) K))}
    (hω' : deRhamDiff K (washnitzerAlgebra (Option (Fin n)) K) (p + 1) ω' = 0) :
    ∃ η' : ⋀[washnitzerAlgebra (Option (Fin n)) K]^p
        (Omega K (washnitzerAlgebra (Option (Fin n)) K)),
      deRhamDiff K (washnitzerAlgebra (Option (Fin n)) K) p η' = ω' := by
  let ev₀ := Dagger.washnitzerAlgebra.optionEvalZero (σ := Fin n) (R := K)
  let ιY := TauCeti.Dagger.washnitzerAlgebra.optionC (σ := Fin n) (R := K)
  have hω₀ : deRhamDiff K (washnitzerAlgebra (Fin n) K) (p + 1)
      (exteriorPowerMap ev₀ (p + 1) ω') = 0 := by
    have hc := LinearMap.congr_fun (exteriorPowerMap_comp_deRhamDiff ev₀ (p + 1)) ω'
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hω', map_zero] at hc
    exact hc.symm
  obtain ⟨η₀, hη₀⟩ := ih (exteriorPowerMap ev₀ (p + 1) ω') hω₀
  refine ⟨exteriorPowerMap ιY p η₀ + fibreIntegrationHomotopy (Fin n) K p ω', ?_⟩
  have hcartan := LinearMap.congr_fun
    (deRhamDiff_comp_fibreIntegrationHomotopy_add_succ (σ := Fin n) (K := K) p) ω'
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    LinearMap.add_apply, hω', map_zero, add_zero] at hcartan
  have hpull := LinearMap.congr_fun (exteriorPowerMap_comp_deRhamDiff ιY p) η₀
  simp only [LinearMap.comp_apply, hη₀] at hpull
  rw [map_add, ← hpull, ← hcartan, add_sub_cancel]

/-- Inductive exactness on `washnitzerAlgebra (Fin n) K` in positive degrees `p + 1`. -/
private theorem exactForms_eq_closedForms_washnitzerFin :
    ∀ (n p : ℕ) (ω : ⋀[washnitzerAlgebra (Fin n) K]^(p + 1)
        (Omega K (washnitzerAlgebra (Fin n) K))),
      deRhamDiff K (washnitzerAlgebra (Fin n) K) (p + 1) ω = 0 →
      ∃ η : ⋀[washnitzerAlgebra (Fin n) K]^p (Omega K (washnitzerAlgebra (Fin n) K)),
        deRhamDiff K (washnitzerAlgebra (Fin n) K) p η = ω
  | 0, p, ω, _ =>
    ⟨0, Subsingleton.elim _ _⟩
  | n + 1, p, ω, hω => by
    let eOpt : washnitzerAlgebra (Option (Fin n)) K ≃ₐ[K] washnitzerAlgebra (Fin (n + 1)) K :=
      washnitzerAlgebra.renameAlgEquiv (finSuccEquiv n).symm
    have hω' : deRhamDiff K (washnitzerAlgebra (Option (Fin n)) K) (p + 1)
        (exteriorPowerMap eOpt.symm.toAlgHom (p + 1) ω) = 0 := by
      have hc := LinearMap.congr_fun
        (exteriorPowerMap_comp_deRhamDiff eOpt.symm.toAlgHom (p + 1)) ω
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hω, map_zero] at hc
      exact hc.symm
    obtain ⟨η', hη'⟩ := exactForms_step_option K
      (exactForms_eq_closedForms_washnitzerFin n p) hω'
    refine ⟨exteriorPowerMap eOpt.toAlgHom p η', ?_⟩
    have hpush := LinearMap.congr_fun (exteriorPowerMap_comp_deRhamDiff eOpt.toAlgHom p) η'
    simp only [LinearMap.comp_apply, hη'] at hpush
    rw [← hpush, ← LinearMap.comp_apply, ← exteriorPowerMap_comp, AlgEquiv.comp_symm,
      exteriorPowerMap_id, LinearMap.id_apply]

variable {σ K} in
/-- **Overconvergent Poincaré lemma (`p + 1` form)**: over any characteristic-zero complete
ultrametric normed field `K` and finite variable set `σ`, every closed overconvergent `(p + 1)`-form
on `washnitzerAlgebra σ K` is exact. -/
theorem exists_deRhamDiff_eq_of_deRhamDiff_eq_zero {p : ℕ}
    {ω : ⋀[W]^(p + 1) (Omega K W)} (hω : deRhamDiff K W (p + 1) ω = 0) :
    ∃ η : ⋀[W]^p (Omega K W), deRhamDiff K W p η = ω := by
  classical
  let _ := Fintype.ofFinite σ
  let eσ : washnitzerAlgebra (Fin (Fintype.card σ)) K ≃ₐ[K] W :=
    washnitzerAlgebra.renameAlgEquiv (Fintype.equivFin σ).symm
  have hω_fin : deRhamDiff K _ (p + 1) (exteriorPowerMap eσ.symm.toAlgHom (p + 1) ω) = 0 := by
    have hc := LinearMap.congr_fun (exteriorPowerMap_comp_deRhamDiff eσ.symm.toAlgHom (p + 1)) ω
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hω, map_zero] at hc
    exact hc.symm
  obtain ⟨η₀, hη₀⟩ := exactForms_eq_closedForms_washnitzerFin K (Fintype.card σ) p _ hω_fin
  refine ⟨exteriorPowerMap eσ.toAlgHom p η₀, ?_⟩
  have hpush := LinearMap.congr_fun (exteriorPowerMap_comp_deRhamDiff eσ.toAlgHom p) η₀
  simp only [LinearMap.comp_apply, hη₀] at hpush
  rw [← hpush, ← LinearMap.comp_apply, ← exteriorPowerMap_comp, AlgEquiv.comp_symm,
    exteriorPowerMap_id, LinearMap.id_apply]

variable {σ K} in
/-- **Overconvergent Poincaré lemma (`p ≥ 1` form)**: for every `p ≥ 1` and every closed
overconvergent `p`-form `ω ∈ ⋀[W]^p (Omega K W)`, there exists `η ∈ ⋀[W]^(p - 1) (Omega K W)` whose
image under `deRhamDiff K W (p - 1)` (transported along `(p - 1) + 1 = p`) equals `ω`. -/
theorem exists_deRhamDiff_sub_one_eq {p : ℕ} (hp : 1 ≤ p)
    {ω : ⋀[W]^p (Omega K W)} (hω : deRhamDiff K W p ω = 0) :
    ∃ η : ⋀[W]^(p - 1) (Omega K W),
      Nat.sub_add_cancel hp ▸ deRhamDiff K W (p - 1) η = ω := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  simpa using exists_deRhamDiff_eq_of_deRhamDiff_eq_zero hω

/-- In every positive degree `p ≥ 1`, `exactForms K W p = closedForms K W p` on
`W = washnitzerAlgebra σ K` in characteristic zero. -/
theorem exactForms_eq_closedForms_washnitzer {p : ℕ} (hp : 1 ≤ p) :
    exactForms K W p = closedForms K W p := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  refine le_antisymm (exactForms_le_closedForms K W (q + 1)) fun ω hω ↦ ?_
  rw [exactForms_succ, LinearMap.mem_range]
  exact exists_deRhamDiff_eq_of_deRhamDiff_eq_zero (mem_closedForms K W ω |>.mp hω)

/-- **Vanishing of positive-degree overconvergent de Rham cohomology on `W_σ(K)`**: in
characteristic zero, `H^p_dR(W_σ(K) / K) = 0` for every `p ≥ 1`. -/
theorem subsingleton_deRhamCohomology_washnitzer_of_pos {p : ℕ} (hp : 1 ≤ p) :
    Subsingleton (deRhamCohomology K W p) := by
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨ω, rfl⟩ := deRhamCohomology.mk_surjective K W p c
  rw [deRhamCohomology.mk_eq_zero_iff, exactForms_eq_closedForms_washnitzer σ K hp]
  exact ω.2

/-- Typeclass instance witnessing `H^(p + 1)_dR(W_σ(K) / K) = 0` in characteristic zero. -/
instance instSubsingletonDeRhamCohomologyWashnitzerSucc (p : ℕ) :
    Subsingleton (deRhamCohomology K W (p + 1)) :=
  subsingleton_deRhamCohomology_washnitzer_of_pos σ K (Nat.succ_pos p)

end UniversePolymorphicPoincare

end PoincareLemma

/-! ### 2. Characteristic-`p` non-exactness on `W_1(K)` -/

section CharPSharpness

variable (K : Type*) [NormedField K] [IsUltrametricDist K]

local notation "W₁" => washnitzerAlgebra (Fin 1) K

/-- The characteristic-`p` closed non-exact overconvergent `1`-form
`ω_p := X_0^(p - 1) • d X_0 ∈ ⋀[W₁]^1 (Omega K W₁)` on `W₁ = K⟨X_0⟩†` for `p ≥ 1`. -/
noncomputable def charPForm (p : ℕ) (_hp : 1 ≤ p) : ⋀[W₁]^1 (Omega K W₁) :=
  ⟨ExteriorAlgebra.ι W₁
      (washnitzerAlgebra.X (Fin 1) K 0 ^ (p - 1) • d K W₁ (washnitzerAlgebra.X (Fin 1) K 0)),
    TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _⟩

/-- Underlying exterior-algebra element of `charPForm K p hp`. -/
@[simp]
theorem coe_charPForm (p : ℕ) (hp : 1 ≤ p) :
    (charPForm K p hp : ExteriorAlgebra W₁ (Omega K W₁)) =
      ExteriorAlgebra.ι W₁
        (washnitzerAlgebra.X (Fin 1) K 0 ^ (p - 1) • d K W₁ (washnitzerAlgebra.X (Fin 1) K 0)) :=
  (rfl)

variable [CompleteSpace K]

/-- `ω_p = X_0^(p - 1) • d X_0` is closed (`d^1_{W₁/K}(ω_p) = 0`). -/
@[simp]
theorem deRhamDiff_charPForm (p : ℕ) (hp : 1 ≤ p) :
    deRhamDiff K W₁ 1 (charPForm K p hp) = 0 := by
  have hpdim : presentationDim K W₁ ≤ 1 := (presentationDim_washnitzerAlgebra_fin_one K).le
  have : Subsingleton (⋀[W₁]^2 (Omega K W₁)) :=
    subsingleton_exteriorPower_of_presentationDim_lt K W₁ (Nat.lt_succ_of_le hpdim)
  exact Subsingleton.elim _ _

/-- `ω_p = X_0^(p - 1) • d X_0` is nonzero in `⋀[W₁]^1 (Omega K W₁)`. -/
theorem charPForm_ne_zero (p : ℕ) (hp : 1 ≤ p) : charPForm K p hp ≠ 0 := by
  intro h0
  have hval := congrArg Subtype.val h0
  rw [coe_charPForm, Submodule.coe_zero, ExteriorAlgebra.ι_eq_zero_iff,
    ← washnitzerBasis_apply] at hval
  have hrepr := congrArg (fun η ↦ (washnitzerBasis (Fin 1) K).repr η 0) hval
  rw [LinearEquiv.map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same, LinearEquiv.map_zero, Finsupp.zero_apply] at hrepr
  exact pow_ne_zero (p - 1) (washnitzerAlgebra.X_ne_zero (R := K) (0 : Fin 1)) hrepr

/-- **Characteristic-`p` non-exactness**: `ω_p = X_0^(p - 1) • d X_0` does not lie in
`LinearMap.range (deRhamDiff K W₁ 0)` (`exactForms K W₁ 1`). -/
theorem charPForm_not_mem_range_deRhamDiff_zero (p : ℕ) [Fact p.Prime] [CharP K p] :
    charPForm K p (Fact.out : p.Prime).one_lt.le ∉ LinearMap.range (deRhamDiff K W₁ 0) := by
  rintro ⟨η, hη⟩
  obtain ⟨g, hg⟩ := exists_algebraMap_of_mem_exteriorPower_zero η.2
  have hval := congrArg Subtype.val hη
  rw [coe_deRhamDiff, hg, exteriorDiff_algebraMap, coe_charPForm, ExteriorAlgebra.ι_inj] at hval
  have hcoord := congrArg (fun ξ ↦ (washnitzerBasis (Fin 1) K).repr ξ 0) hval
  rw [washnitzerBasis_repr_d, ← washnitzerBasis_apply, LinearEquiv.map_smul,
    Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same] at hcoord
  have hps := congrArg (fun f : W₁ ↦
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) (p - 1)) (f : MvPowerSeries (Fin 1) K)) hcoord
  have hp_pos : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hlhs : MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) (p - 1))
      (washnitzerAlgebra.pderiv (Fin 1) K 0 g : MvPowerSeries (Fin 1) K) = 0 := by
    rw [washnitzerAlgebra.coe_pderiv, MvPowerSeries.coeff_pderiv, Finsupp.single_eq_same,
      Nat.cast_sub hp_pos, Nat.cast_one, sub_add_cancel, CharP.cast_eq_zero, mul_zero]
  have hrhs : MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) (p - 1))
      ((washnitzerAlgebra.X (Fin 1) K 0 ^ (p - 1) : W₁) : MvPowerSeries (Fin 1) K) = 1 := by
    rw [Subalgebra.coe_pow, washnitzerAlgebra.coe_X, MvPowerSeries.X_pow_eq,
      MvPowerSeries.coeff_monomial_same]
  rw [hlhs, hrhs] at hps
  exact zero_ne_one hps

/-- The cohomology class `[ω_p]` in `H^1_dR(W_1(K) / K)` is nonzero. -/
theorem mk_charPForm_ne_zero (p : ℕ) [Fact p.Prime] [CharP K p] :
    deRhamCohomology.mk K W₁ 1
      ⟨charPForm K p (Fact.out : p.Prime).one_lt.le,
        (mem_closedForms K W₁ _).mpr
          (deRhamDiff_charPForm K p (Fact.out : p.Prime).one_lt.le)⟩ ≠ 0 := by
  rw [Ne, deRhamCohomology.mk_eq_zero_iff, exactForms_succ]
  exact charPForm_not_mem_range_deRhamDiff_zero K p

/-- **Characteristic-`p` failure of the overconvergent Poincaré lemma**: over any complete
ultrametric normed field `K` of prime characteristic `p`, `H^1_dR(W_1(K) / K)` is nontrivial. -/
theorem nontrivial_deRhamCohomology_one_washnitzerFinOne_of_charP (p : ℕ) [Fact p.Prime]
    [CharP K p] :
    Nontrivial (deRhamCohomology K W₁ 1) :=
  ⟨⟨deRhamCohomology.mk K W₁ 1
      ⟨charPForm K p (Fact.out : p.Prime).one_lt.le,
        (mem_closedForms K W₁ _).mpr
          (deRhamDiff_charPForm K p (Fact.out : p.Prime).one_lt.le)⟩, 0,
    mk_charPForm_ne_zero K p⟩⟩

end CharPSharpness

/-! ### 3. Concrete `[Nontrivial]` witnesses in characteristic `0` (`ℚ_[2]`) and `p` (`ZMod p`) -/

section ConcreteWitnesses

/-- Concrete `[Nontrivial]` characteristic-zero witness: `H^0_dR(W_2(ℚ_[2]) / ℚ_[2])` is nontrivial
(isomorphic to `ℚ_[2]`), while `H^1_dR` and `H^2_dR` vanish by the overconvergent Poincaré lemma. -/
instance instNontrivialDeRhamCohomologyZeroPadicTwo :
    Nontrivial (deRhamCohomology ℚ_[2] (washnitzerAlgebra (Fin 2) ℚ_[2]) 0) :=
  (deRhamCohomologyZeroWashnitzerEquiv (Fin 2) ℚ_[2]).toEquiv.nontrivial

/-- Concrete characteristic-`p` witness over `ZMod p` equipped with its discrete complete
ultrametric norm: `H^1_dR(W_1(𝔽_p) / 𝔽_p)` is nontrivial for every prime `p`. -/
theorem zmodPrime_deRhamCohomology_one_nontrivial (p : ℕ) [Fact p.Prime] :
    let nf : NormedField (ZMod p) :=
      (AbsoluteValue.trivial : AbsoluteValue (ZMod p) ℝ).toNormedField
    have hu : @IsUltrametricDist (ZMod p) nf.toPseudoMetricSpace.toDist := by
      let _ : NormedField (ZMod p) := nf
      exact IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one fun n ↦ by
        by_cases h : (n : ZMod p) = 0
        · simp [h]
        · have hn : ‖(n : ZMod p)‖ = 1 := AbsoluteValue.trivial_apply h
          rw [hn]
    have hc : @CompleteSpace (ZMod p) nf.toUniformSpace := by
      let _ : NormedField (ZMod p) := nf
      have : DiscreteTopology (ZMod p) :=
        discreteTopology_iff_forall_isOpen.mpr fun s ↦
          Metric.isOpen_iff.mpr fun x hx ↦ ⟨1 / 2, by norm_num, fun y hy ↦ by
            have hd : dist y x < 1 / 2 := hy
            rw [dist_eq_norm] at hd
            by_cases hsub : y - x = 0
            · rwa [sub_eq_zero.mp hsub]
            · have hn : ‖y - x‖ = 1 := AbsoluteValue.trivial_apply hsub
              rw [hn] at hd; norm_num at hd⟩
      infer_instance
    @Nontrivial (@deRhamCohomology (ZMod p) (@washnitzerAlgebra (Fin 1) (ZMod p)
        nf.toNormedCommRing hu) nf hu hc
        (@washnitzerAlgebra (Fin 1) (ZMod p) nf.toNormedCommRing hu).toCommRing
        (@washnitzerAlgebra (Fin 1) (ZMod p) nf.toNormedCommRing hu).algebra
        (@IsDaggerAlgebra.washnitzerAlgebra (ZMod p) nf hu (Fin 1) inferInstance) 1) := by
  intro nf hu hc
  let _ : NormedField (ZMod p) := nf
  exact nontrivial_deRhamCohomology_one_washnitzerFinOne_of_charP (ZMod p) p

end ConcreteWitnesses

end Dagger.Omega
