module

public import PaperLib.AlgebraicGeometry.Curves.ArithmeticCurve.GoodReduction
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Isomorphism
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Uniqueness

/-!
# DVR Ramification, Model Domination Joins, and Minimal Models of Arithmetic Curves

This module develops reusable arithmetic-curve foundations over a discrete valuation ring `R` with
fraction field `K`:

1. **Choice-free DVR ramification index and valuation scaling
   (`PaperLib.IsDiscreteValuationRing.ramificationENat`,
   `PaperLib.IsDiscreteValuationRing.ramificationIdx`,
   `PaperLib.IsDiscreteValuationRing.addVal_algebraMap`,
   `PaperLib.IsDiscreteValuationRing.ramificationIdx_tower`)**:
   defined directly via `IsDiscreteValuationRing.idealOrderIsoENat` without `Classical.choose`,
   satisfying $\nu_{R'}(x) = e(R'/R) \nu_R(x)$ and tower multiplicativity, and specialized to
   `TauCeti.FiniteDVRExtension` via
   `PaperLib.AlgebraicGeometry.FiniteDVRExtension.ramificationIdx`.
2. **Normal/regular curve models, domination order, and domination joins
   (`PaperLib.AlgebraicGeometry.IsNormalModel`,
   `PaperLib.AlgebraicGeometry.IsRegularProperModel`,
   `PaperLib.AlgebraicGeometry.ModelDominates`,
   `PaperLib.AlgebraicGeometry.IsFamilyModelJoin`,
   `PaperLib.AlgebraicGeometry.IsModelJoin`)**: antisymmetry up to unique model isomorphism on
   proper models, regularity of $\mathbb{P}^1_R$, and canonical uniqueness of joins
   $\bigvee_i \mathcal{M}_i$.
3. **Minimal regular models, contractions of vertical curves, canonical models, and potential
   reduction (`PaperLib.AlgebraicGeometry.IsMinimalRegularModel`,
   `PaperLib.AlgebraicGeometry.IsContractionOf`,
   `PaperLib.AlgebraicGeometry.IsCanonicalCurveModelOf`,
   `PaperLib.AlgebraicGeometry.IsPrestableCurveModel`,
   `PaperLib.AlgebraicGeometry.HasPotentialGoodCurveReduction`,
   `PaperLib.AlgebraicGeometry.HasPotentialNodalCurveReduction`)**: uniqueness up to unique
   isomorphism, comparison between minimal regular models and regular domination joins, and
   implications among good, nodal, and potential reduction.

## Main declarations

* `PaperLib.IsDiscreteValuationRing.ramificationENat`,
  `PaperLib.IsDiscreteValuationRing.ramificationIdx`,
  `PaperLib.IsDiscreteValuationRing.ramificationENat_eq_addVal_uniformizer`,
  `PaperLib.IsDiscreteValuationRing.ramificationIdx_pos`,
  `PaperLib.IsDiscreteValuationRing.addVal_algebraMap`,
  `PaperLib.IsDiscreteValuationRing.ramificationIdx_tower`,
  `PaperLib.AlgebraicGeometry.FiniteDVRExtension.ramificationIdx`.
* `PaperLib.AlgebraicGeometry.IsNormalModel`,
  `PaperLib.AlgebraicGeometry.IsNormalProperModel`,
  `PaperLib.AlgebraicGeometry.IsRegularModel`,
  `PaperLib.AlgebraicGeometry.IsRegularProperModel`,
  `PaperLib.AlgebraicGeometry.IsRegularProperModel.isNormalProperModel`,
  `PaperLib.AlgebraicGeometry.isRegularProperModel_projectiveLine`.
* `PaperLib.AlgebraicGeometry.ModelDominates`,
  `PaperLib.AlgebraicGeometry.isoOfDominatesAntisymm`,
  `PaperLib.AlgebraicGeometry.IsFamilyModelJoin`,
  `PaperLib.AlgebraicGeometry.IsModelJoin`,
  `PaperLib.AlgebraicGeometry.IsMinimalRegularModel`,
  `PaperLib.AlgebraicGeometry.IsContractionOf`,
  `PaperLib.AlgebraicGeometry.IsCanonicalCurveModelOf`,
  `PaperLib.AlgebraicGeometry.IsPrestableCurveModel`,
  `PaperLib.AlgebraicGeometry.HasPotentialGoodCurveReduction`,
  `PaperLib.AlgebraicGeometry.HasPotentialNodalCurveReduction`.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford Univ. Press (2002),
  Sections 8.3, 9.3, 9.4, and 10.1.
-/

public section

namespace PaperLib

namespace IsDiscreteValuationRing

open _root_.IsDiscreteValuationRing

section Ramification

variable (R R' : Type*) [CommRing R] [IsDomain R] [_root_.IsDiscreteValuationRing R]
  [CommRing R'] [IsDomain R'] [_root_.IsDiscreteValuationRing R'] [Algebra R R']

/-- Extended ramification index $e_\infty(R'/R) \in \mathbb{N}_\infty$ of an algebra map `R → R'`
between discrete valuation rings, defined choice-freely via `idealOrderIsoENat R'` applied to the
extended maximal ideal `(maximalIdeal R).map (algebraMap R R')`. -/
noncomputable def ramificationENat : ℕ∞ :=
  OrderDual.ofDual (idealOrderIsoENat R' ((IsLocalRing.maximalIdeal R).map (algebraMap R R')))

theorem ramificationENat_def :
    ramificationENat R R' =
      OrderDual.ofDual
        (idealOrderIsoENat R' ((IsLocalRing.maximalIdeal R).map (algebraMap R R'))) :=
  (rfl)

/-- Natural-number ramification index $e(R'/R) := \mathrm{toNat}(e_\infty(R'/R)) \in \mathbb{N}$ of
an algebra map `R → R'` between discrete valuation rings. -/
noncomputable def ramificationIdx : ℕ :=
  (ramificationENat R R').toNat

theorem ramificationIdx_def :
    ramificationIdx R R' = (ramificationENat R R').toNat :=
  (rfl)

/-- For any uniformizer `ϖ` of `R` (`Irreducible ϖ`),
`ramificationENat R R' = addVal R' (algebraMap R R' ϖ)`. -/
theorem ramificationENat_eq_addVal_uniformizer {ϖ : R} (hϖ : Irreducible ϖ) :
    ramificationENat R R' = addVal R' (algebraMap R R' ϖ) := by
  rw [ramificationENat_def, hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton,
    idealOrderIsoENat_apply, OrderDual.ofDual_toDual, addVal_eq_iff_associated]
  exact Submodule.IsPrincipal.associated_generator_span_self (algebraMap R R' ϖ)

/-- If `R'` is `R`-torsion-free (`FaithfulSMul R R'`), then `ramificationENat R R' ≠ ⊤`. -/
theorem ramificationENat_ne_top [FaithfulSMul R R'] : ramificationENat R R' ≠ ⊤ := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
  rw [ramificationENat_eq_addVal_uniformizer R R' hϖ, ne_eq, addVal_eq_top_iff]
  exact (map_ne_zero_iff (algebraMap R R')
    (FaithfulSMul.algebraMap_injective R R')).mpr hϖ.ne_zero

@[simp]
theorem coe_ramificationIdx [FaithfulSMul R R'] :
    (ramificationIdx R R' : ℕ∞) = ramificationENat R R' :=
  ENat.natCast_toNat (ramificationENat_ne_top R R')

theorem coe_ramificationIdx_eq_addVal_uniformizer [FaithfulSMul R R'] {ϖ : R}
    (hϖ : Irreducible ϖ) :
    (ramificationIdx R R' : ℕ∞) = addVal R' (algebraMap R R' ϖ) := by
  rw [coe_ramificationIdx, ramificationENat_eq_addVal_uniformizer R R' hϖ]

/-- If `algebraMap R R'` is a local homomorphism, then `ramificationENat R R' ≠ 0`. -/
theorem ramificationENat_ne_zero [IsLocalHom (algebraMap R R')] :
    ramificationENat R R' ≠ 0 := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
  rw [ramificationENat_eq_addVal_uniformizer R R' hϖ, ne_eq, addVal_eq_zero_iff]
  exact fun hu ↦ hϖ.not_isUnit (isUnit_of_map_unit (algebraMap R R') ϖ hu)

/-- For any injective local homomorphism `R → R'` of discrete valuation rings,
`0 < ramificationIdx R R'`. -/
theorem ramificationIdx_pos [FaithfulSMul R R'] [IsLocalHom (algebraMap R R')] :
    0 < ramificationIdx R R' := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ramificationENat_ne_zero R R' ?_
  rw [← coe_ramificationIdx R R', h0, Nat.cast_zero]

/-- **DVR valuation scaling formula**: for any injective local homomorphism `R → R'` of discrete
valuation rings and every `x : R`,
`addVal R' (algebraMap R R' x) = ramificationIdx R R' * addVal R x`. -/
theorem addVal_algebraMap [FaithfulSMul R R'] [IsLocalHom (algebraMap R R')] (x : R) :
    addVal R' (algebraMap R R' x) = ramificationIdx R R' * addVal R x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero, addVal_zero, addVal_zero, coe_ramificationIdx,
      ENat.mul_top (ramificationENat_ne_zero R R')]
  · obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
    obtain ⟨n, u, rfl⟩ := eq_unit_mul_pow_irreducible hx hϖ
    have hu' : IsUnit (algebraMap R R' u) := u.isUnit.map (algebraMap R R')
    rw [addVal_def' u hϖ n, map_mul, map_pow, addVal_mul, addVal_eq_zero_iff.mpr hu',
      zero_add, addVal_pow, ← coe_ramificationIdx_eq_addVal_uniformizer R R' hϖ, nsmul_eq_mul,
      mul_comm]

@[simp]
theorem ramificationIdx_self : ramificationIdx R R = 1 := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
  have h := ramificationENat_eq_addVal_uniformizer R R hϖ
  change ramificationENat R R = addVal R ϖ at h
  rw [addVal_uniformizer hϖ] at h
  rw [ramificationIdx_def, h]
  rfl

end Ramification

/-- **Multiplicativity of DVR ramification index in towers**: `e(R''/R) = e(R''/R') * e(R'/R)`. -/
theorem ramificationIdx_tower (R R' R'' : Type*)
    [CommRing R] [IsDomain R] [_root_.IsDiscreteValuationRing R]
    [CommRing R'] [IsDomain R'] [_root_.IsDiscreteValuationRing R']
    [CommRing R''] [IsDomain R''] [_root_.IsDiscreteValuationRing R'']
    [Algebra R R'] [Algebra R' R''] [Algebra R R''] [IsScalarTower R R' R'']
    [FaithfulSMul R R'] [FaithfulSMul R' R''] [IsLocalHom (algebraMap R' R'')] :
    ramificationIdx R R'' = ramificationIdx R' R'' * ramificationIdx R R' := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
  have h1 := ramificationENat_eq_addVal_uniformizer R R'' hϖ
  rw [IsScalarTower.algebraMap_apply R R' R'' ϖ,
    addVal_algebraMap R' R'' (algebraMap R R' ϖ),
    ← coe_ramificationIdx_eq_addVal_uniformizer R R' hϖ, ← Nat.cast_mul] at h1
  rw [ramificationIdx_def, h1, ENat.toNat_natCast]

end IsDiscreteValuationRing

namespace AlgebraicGeometry

namespace FiniteDVRExtension

universe u

variable {R K : Type u} [CommRing R] [IsDomain R] [_root_.IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- The ramification index $e(\mathcal{O}_E / R) \ge 1$ of a chosen finite separable DVR extension
`E : TauCeti.FiniteDVRExtension R K`. -/
noncomputable def ramificationIdx (E : TauCeti.FiniteDVRExtension R K) : ℕ :=
  PaperLib.IsDiscreteValuationRing.ramificationIdx R E.localRing

theorem ramificationIdx_def (E : TauCeti.FiniteDVRExtension R K) :
    ramificationIdx E = PaperLib.IsDiscreteValuationRing.ramificationIdx R E.localRing :=
  (rfl)

theorem ramificationIdx_pos (E : TauCeti.FiniteDVRExtension R K) :
    0 < ramificationIdx E :=
  PaperLib.IsDiscreteValuationRing.ramificationIdx_pos R E.localRing

theorem addVal_algebraMap (E : TauCeti.FiniteDVRExtension R K) (x : R) :
    _root_.IsDiscreteValuationRing.addVal E.localRing (algebraMap R E.localRing x) =
      ramificationIdx E * _root_.IsDiscreteValuationRing.addVal R x :=
  PaperLib.IsDiscreteValuationRing.addVal_algebraMap R E.localRing x

end FiniteDVRExtension

open CategoryTheory _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

section CurveModels

variable {R K : Type u} [CommRing R] [IsDomain R] [_root_.IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)}

/-- A model `M : TauCeti.Model R K C toK` is **normal** if its total space `M.total` is a normal
scheme (`TauCeti.AlgebraicGeometry.IsNormalScheme`). -/
def IsNormalModel (M : TauCeti.Model R K C toK) : Prop :=
  IsNormalScheme M.total

@[simp]
theorem isNormalModel_iff (M : TauCeti.Model R K C toK) :
    IsNormalModel M ↔ IsNormalScheme M.total :=
  Iff.rfl

/-- A model `M : TauCeti.Model R K C toK` is **normal and proper** over `R` if it is proper and its
total space is a normal scheme. -/
def IsNormalProperModel (M : TauCeti.Model R K C toK) : Prop :=
  M.IsProper ∧ IsNormalScheme M.total

@[simp]
theorem isNormalProperModel_iff (M : TauCeti.Model R K C toK) :
    IsNormalProperModel M ↔ M.IsProper ∧ IsNormalScheme M.total :=
  Iff.rfl

theorem IsNormalProperModel.isProper {M : TauCeti.Model R K C toK}
    (hM : IsNormalProperModel M) : M.IsProper :=
  hM.1

theorem IsNormalProperModel.isNormalModel {M : TauCeti.Model R K C toK}
    (hM : IsNormalProperModel M) : IsNormalModel M :=
  hM.2

/-- A model `M : TauCeti.Model R K C toK` is **regular** if its total space `M.total` is a regular
scheme (`TauCeti.AlgebraicGeometry.IsRegular`). -/
def IsRegularModel (M : TauCeti.Model R K C toK) : Prop :=
  TauCeti.AlgebraicGeometry.IsRegular M.total

@[simp]
theorem isRegularModel_iff (M : TauCeti.Model R K C toK) :
    IsRegularModel M ↔ TauCeti.AlgebraicGeometry.IsRegular M.total :=
  Iff.rfl

/-- A model `M : TauCeti.Model R K C toK` is **regular and proper** over `R` if it is proper and its
total space is a regular scheme. -/
def IsRegularProperModel (M : TauCeti.Model R K C toK) : Prop :=
  M.IsProper ∧ TauCeti.AlgebraicGeometry.IsRegular M.total

@[simp]
theorem isRegularProperModel_iff (M : TauCeti.Model R K C toK) :
    IsRegularProperModel M ↔ M.IsProper ∧ TauCeti.AlgebraicGeometry.IsRegular M.total :=
  Iff.rfl

theorem IsRegularProperModel.isProper {M : TauCeti.Model R K C toK}
    (hM : IsRegularProperModel M) : M.IsProper :=
  hM.1

theorem IsRegularProperModel.isRegularModel {M : TauCeti.Model R K C toK}
    (hM : IsRegularProperModel M) : IsRegularModel M :=
  hM.2

/-- Every regular model is a normal model (Stacks Tag 0569). -/
theorem IsRegularModel.isNormalModel {M : TauCeti.Model R K C toK}
    (hM : IsRegularModel M) : IsNormalModel M := by
  have : TauCeti.AlgebraicGeometry.IsRegular M.total := hM
  exact TauCeti.AlgebraicGeometry.IsRegular.isNormal (X := M.total)

/-- Every regular proper model is a normal proper model. -/
theorem IsRegularProperModel.isNormalProperModel {M : TauCeti.Model R K C toK}
    (hM : IsRegularProperModel M) : IsNormalProperModel M :=
  ⟨hM.1, hM.isRegularModel.isNormalModel⟩

/-- Any proper model smooth over `Spec R` is a regular proper model. -/
theorem isRegularProperModel_of_smooth (M : TauCeti.Model R K C toK) (hproper : M.IsProper)
    [Smooth M.toBase] : IsRegularProperModel M :=
  ⟨hproper, TauCeti.AlgebraicGeometry.IsRegular.of_smooth M.toBase⟩

/-- The projective line $\mathbb{P}^1_R$ (`TauCeti.Model.projectiveLine R K`) is a regular proper
model of $\mathbb{P}^1_K$ over `R`. -/
theorem isRegularProperModel_projectiveLine :
    IsRegularProperModel (TauCeti.Model.projectiveLine R K) := by
  have : Smooth (TauCeti.Model.projectiveLine R K).toBase :=
    (TauCeti.Model.smoothOfRelativeDimension_projectiveLine R K).smooth
  exact isRegularProperModel_of_smooth (TauCeti.Model.projectiveLine R K)
    (TauCeti.Model.isProper_projectiveLine R K)

/-- Uniqueness of model morphisms into a proper model (`Subsingleton (M ⟶ N)`). -/
theorem subsingleton_hom_of_isProper (M : TauCeti.Model R K C toK)
    {N : TauCeti.Model R K C toK} (hN : N.IsProper) : Subsingleton (M ⟶ N) :=
  have : IsSeparated N.toBase := hN.toIsSeparated
  inferInstance

/-- Uniqueness of model isomorphisms into a proper model (`Subsingleton (M ≅ N)`). -/
theorem subsingleton_iso_of_isProper (M : TauCeti.Model R K C toK)
    {N : TauCeti.Model R K C toK} (hN : N.IsProper) : Subsingleton (M ≅ N) :=
  have : IsSeparated N.toBase := hN.toIsSeparated
  inferInstance

/-- **Model domination preorder**: `ModelDominates M N` holds iff there exists a model morphism
`M ⟶ N` (compatible with the fixed generic-fiber identifications with `C`). -/
def ModelDominates (M N : TauCeti.Model R K C toK) : Prop :=
  Nonempty (M ⟶ N)

theorem modelDominates_def (M N : TauCeti.Model R K C toK) :
    ModelDominates M N = Nonempty (M ⟶ N) :=
  (rfl)

@[refl]
theorem ModelDominates.refl (M : TauCeti.Model R K C toK) : ModelDominates M M :=
  ⟨𝟙 M⟩

theorem ModelDominates.trans {L M N : TauCeti.Model R K C toK}
    (hLM : ModelDominates L M) (hMN : ModelDominates M N) : ModelDominates L N := by
  obtain ⟨f⟩ := hLM
  obtain ⟨g⟩ := hMN
  exact ⟨f ≫ g⟩

theorem ModelDominates.of_iso {M N : TauCeti.Model R K C toK} (e : M ≅ N) :
    ModelDominates M N :=
  ⟨e.hom⟩

/-- **Antisymmetry of domination on proper models**: given morphisms `f : M ⟶ N` and `g : N ⟶ M`
between proper models of `C` over `R`, `f` and `g` are mutually inverse model isomorphisms. -/
noncomputable def isoOfDominatesAntisymm {M N : TauCeti.Model R K C toK}
    (hM : M.IsProper) (hN : N.IsProper) (f : M ⟶ N) (g : N ⟶ M) : M ≅ N where
  hom := f
  inv := g
  hom_inv_id := (subsingleton_hom_of_isProper M hM).elim (f ≫ g) (𝟙 M)
  inv_hom_id := (subsingleton_hom_of_isProper N hN).elim (g ≫ f) (𝟙 N)

@[simp]
theorem isoOfDominatesAntisymm_hom {M N : TauCeti.Model R K C toK}
    (hM : M.IsProper) (hN : N.IsProper) (f : M ⟶ N) (g : N ⟶ M) :
    (isoOfDominatesAntisymm hM hN f g).hom = f :=
  (rfl)

@[simp]
theorem isoOfDominatesAntisymm_inv {M N : TauCeti.Model R K C toK}
    (hM : M.IsProper) (hN : N.IsProper) (f : M ⟶ N) (g : N ⟶ M) :
    (isoOfDominatesAntisymm hM hN f g).inv = g :=
  (rfl)

theorem ModelDominates.nonempty_iso_of_antisymm {M N : TauCeti.Model R K C toK}
    (hM : M.IsProper) (hN : N.IsProper)
    (hMN : ModelDominates M N) (hNM : ModelDominates N M) : Nonempty (M ≅ N) := by
  obtain ⟨f⟩ := hMN
  obtain ⟨g⟩ := hNM
  exact ⟨isoOfDominatesAntisymm hM hN f g⟩

/-- **Domination join** $\bigvee_{i \in \iota} \mathcal{M}_i$ of an indexed family of models: `W` is
a normal proper model dominating every `fam i`, and is dominated by every normal proper model that
dominates every `fam i` (realized geometrically as the normalization of the schematic closure of the
diagonal embedding of `C` inside the fiber product over `Spec R`). -/
def IsFamilyModelJoin {ι : Type*} (fam : ι → TauCeti.Model R K C toK)
    (W : TauCeti.Model R K C toK) : Prop :=
  IsNormalProperModel W ∧
    (∀ i : ι, ModelDominates W (fam i)) ∧
    ∀ M : TauCeti.Model R K C toK, IsNormalProperModel M →
      (∀ i : ι, ModelDominates M (fam i)) → ModelDominates M W

theorem isFamilyModelJoin_def {ι : Type*} (fam : ι → TauCeti.Model R K C toK)
    (W : TauCeti.Model R K C toK) :
    IsFamilyModelJoin fam W =
      (IsNormalProperModel W ∧
        (∀ i : ι, ModelDominates W (fam i)) ∧
        ∀ M : TauCeti.Model R K C toK, IsNormalProperModel M →
          (∀ i : ι, ModelDominates M (fam i)) → ModelDominates M W) :=
  (rfl)

/-- Uniqueness up to unique isomorphism of the domination join $\bigvee_i \mathcal{M}_i$. -/
theorem IsFamilyModelJoin.unique_iso {ι : Type*} {fam : ι → TauCeti.Model R K C toK}
    {W₁ W₂ : TauCeti.Model R K C toK}
    (h₁ : IsFamilyModelJoin fam W₁) (h₂ : IsFamilyModelJoin fam W₂) :
    Nonempty (W₁ ≅ W₂) ∧ Subsingleton (W₁ ≅ W₂) :=
  ⟨ModelDominates.nonempty_iso_of_antisymm h₁.1.1 h₂.1.1
      (h₂.2.2 W₁ h₁.1 h₁.2.1) (h₁.2.2 W₂ h₂.1 h₂.2.1),
    subsingleton_iso_of_isProper W₁ h₂.1.1⟩

/-- Binary domination join $M_1 \vee M_2$ of two models of `C` over `R`. -/
def IsModelJoin (M₁ M₂ W : TauCeti.Model R K C toK) : Prop :=
  IsFamilyModelJoin (fun b : Bool ↦ cond b M₁ M₂) W

theorem isModelJoin_iff (M₁ M₂ W : TauCeti.Model R K C toK) :
    IsModelJoin M₁ M₂ W ↔ IsFamilyModelJoin (fun b : Bool ↦ cond b M₁ M₂) W :=
  Iff.rfl

theorem IsModelJoin.unique_iso {M₁ M₂ W₁ W₂ : TauCeti.Model R K C toK}
    (h₁ : IsModelJoin M₁ M₂ W₁) (h₂ : IsModelJoin M₁ M₂ W₂) :
    Nonempty (W₁ ≅ W₂) ∧ Subsingleton (W₁ ≅ W₂) :=
  IsFamilyModelJoin.unique_iso h₁ h₂

/-- A **minimal regular model** $\mathcal{C}$ of `C` over `R` is a regular proper model dominated by
every regular proper model of `C` over `R` (Liu, Section 9.3.3). -/
def IsMinimalRegularModel (M : TauCeti.Model R K C toK) : Prop :=
  IsRegularProperModel M ∧
    ∀ N : TauCeti.Model R K C toK, IsRegularProperModel N → ModelDominates N M

theorem isMinimalRegularModel_def (M : TauCeti.Model R K C toK) :
    IsMinimalRegularModel M =
      (IsRegularProperModel M ∧
        ∀ N : TauCeti.Model R K C toK, IsRegularProperModel N → ModelDominates N M) :=
  (rfl)

/-- Uniqueness up to unique isomorphism of the minimal regular model $\mathcal{C}$ over `R`. -/
theorem IsMinimalRegularModel.unique_iso {M₁ M₂ : TauCeti.Model R K C toK}
    (h₁ : IsMinimalRegularModel M₁) (h₂ : IsMinimalRegularModel M₂) :
    Nonempty (M₁ ≅ M₂) ∧ Subsingleton (M₁ ≅ M₂) :=
  ⟨ModelDominates.nonempty_iso_of_antisymm h₁.1.1 h₂.1.1
      (h₂.2 M₁ h₁.1) (h₁.2 M₂ h₂.1),
    subsingleton_iso_of_isProper M₁ h₂.1.1⟩

/-- If the minimal regular model `M` dominates every member of `fam` and `W` is the domination join
$\bigvee_i \mathrm{fam}_i$, then `M` dominates `W`. -/
theorem IsMinimalRegularModel.dominates_familyJoin {ι : Type*}
    {fam : ι → TauCeti.Model R K C toK} {M W : TauCeti.Model R K C toK}
    (hM : IsMinimalRegularModel M) (hW : IsFamilyModelJoin fam W)
    (hdom : ∀ i : ι, ModelDominates M (fam i)) :
    ModelDominates M W :=
  hW.2.2 M hM.1.isNormalProperModel hdom

/-- **Regularity criterion for minimal regular models via domination joins**: if the minimal regular
model `M` dominates every `fam i`, `W` is the domination join $\bigvee_i \mathrm{fam}_i$, and `W` is
regular (`IsRegularModel W`), then `W` is itself a minimal regular model and `M ≅ W` up to unique
isomorphism. -/
theorem IsMinimalRegularModel.iso_of_isFamilyModelJoin_isRegular {ι : Type*}
    {fam : ι → TauCeti.Model R K C toK} {M W : TauCeti.Model R K C toK}
    (hM : IsMinimalRegularModel M) (hW : IsFamilyModelJoin fam W)
    (hdom : ∀ i : ι, ModelDominates M (fam i)) (hW_reg : IsRegularModel W) :
    IsMinimalRegularModel W ∧ Nonempty (M ≅ W) ∧ Subsingleton (M ≅ W) := by
  have hW_rp : IsRegularProperModel W := ⟨hW.1.1, hW_reg⟩
  have hMW : ModelDominates M W := hM.dominates_familyJoin hW hdom
  have hWM : ModelDominates W M := hM.2 W hW_rp
  have hW_min : IsMinimalRegularModel W :=
    ⟨hW_rp, fun N hN ↦ (hM.2 N hN).trans hMW⟩
  exact ⟨hW_min, ModelDominates.nonempty_iso_of_antisymm hM.1.1 hW.1.1 hMW hWM,
    subsingleton_iso_of_isProper M hW.1.1⟩

/-- Universal contraction of a set `S : Set C_mod.total` of points of `C_mod` onto a normal proper
model `M` via `f : C_mod ⟶ M`: every `η ∈ S` maps to a closed point of `M.total`
(`IsClosed ({f.hom η} : Set M.total)`), and every model morphism from `C_mod` to a normal proper
model `N` sending `S` to closed points factors through `M`. -/
def IsContractionOf (C_mod : TauCeti.Model R K C toK) (S : Set C_mod.total)
    (M : TauCeti.Model R K C toK) (f : C_mod ⟶ M) : Prop :=
  IsNormalProperModel M ∧
    (∀ η ∈ S, IsClosed ({f.hom η} : Set M.total)) ∧
    ∀ (N : TauCeti.Model R K C toK), IsNormalProperModel N →
      ∀ g : C_mod ⟶ N, (∀ η ∈ S, IsClosed ({g.hom η} : Set N.total)) → ModelDominates M N

theorem isContractionOf_def (C_mod : TauCeti.Model R K C toK) (S : Set C_mod.total)
    (M : TauCeti.Model R K C toK) (f : C_mod ⟶ M) :
    IsContractionOf C_mod S M f =
      (IsNormalProperModel M ∧
        (∀ η ∈ S, IsClosed ({f.hom η} : Set M.total)) ∧
        ∀ (N : TauCeti.Model R K C toK), IsNormalProperModel N →
          ∀ g : C_mod ⟶ N, (∀ η ∈ S, IsClosed ({g.hom η} : Set N.total)) → ModelDominates M N) :=
  (rfl)

/-- Uniqueness up to unique isomorphism of universal contractions `IsContractionOf C_mod S`. -/
theorem IsContractionOf.unique_iso {C_mod : TauCeti.Model R K C toK} {S : Set C_mod.total}
    {M₁ M₂ : TauCeti.Model R K C toK} {f₁ : C_mod ⟶ M₁} {f₂ : C_mod ⟶ M₂}
    (h₁ : IsContractionOf C_mod S M₁ f₁) (h₂ : IsContractionOf C_mod S M₂ f₂) :
    Nonempty (M₁ ≅ M₂) ∧ Subsingleton (M₁ ≅ M₂) :=
  ⟨ModelDominates.nonempty_iso_of_antisymm h₁.1.1 h₂.1.1
      (h₁.2.2 M₂ h₂.1 f₂ h₂.2.1) (h₂.2.2 M₁ h₁.1 f₁ h₁.2.1),
    subsingleton_iso_of_isProper M₁ h₂.1.1⟩

/-- Contracting the empty set on a normal proper model `C_mod` is realized by `𝟙 C_mod`. -/
theorem isContractionOf_empty {C_mod : TauCeti.Model R K C toK}
    (hC : IsNormalProperModel C_mod) :
    IsContractionOf C_mod ∅ C_mod (𝟙 C_mod) :=
  ⟨hC, fun _ h ↦ False.elim h, fun _ _ g _ ↦ ⟨g⟩⟩

/-- Monotonicity of universal contractions: if `S₁ ⊆ S₂`, the contraction of `S₁` dominates the
contraction of `S₂`. -/
theorem IsContractionOf.dominates_of_subset {C_mod : TauCeti.Model R K C toK}
    {S₁ S₂ : Set C_mod.total} (hsub : S₁ ⊆ S₂)
    {M₁ M₂ : TauCeti.Model R K C toK} {f₁ : C_mod ⟶ M₁} {f₂ : C_mod ⟶ M₂}
    (h₁ : IsContractionOf C_mod S₁ M₁ f₁) (h₂ : IsContractionOf C_mod S₂ M₂ f₂) :
    ModelDominates M₁ M₂ :=
  h₁.2.2 M₂ h₂.1 f₂ (fun η hη ↦ h₂.2.1 η (hsub hη))

/-- **Canonical model** $\mathcal{C}^{\mathrm{can}}$ attached to a minimal regular model `C_min`
and its set `minusTwoPoints : Set C_min.total` of generic points of vertical $(-2)$-curves
($\deg(\omega_{\mathcal{C}/R}|_\Gamma) = 0$, Liu Definition 9.4.21). -/
def IsCanonicalCurveModelOf (C_min : TauCeti.Model R K C toK)
    (minusTwoPoints : Set C_min.total) (M : TauCeti.Model R K C toK) : Prop :=
  IsMinimalRegularModel C_min ∧ ∃ f : C_min ⟶ M, IsContractionOf C_min minusTwoPoints M f

theorem isCanonicalCurveModelOf_iff (C_min : TauCeti.Model R K C toK)
    (minusTwoPoints : Set C_min.total) (M : TauCeti.Model R K C toK) :
    IsCanonicalCurveModelOf C_min minusTwoPoints M ↔
      IsMinimalRegularModel C_min ∧ ∃ f : C_min ⟶ M, IsContractionOf C_min minusTwoPoints M f :=
  Iff.rfl

theorem IsCanonicalCurveModelOf.unique_iso {C_min : TauCeti.Model R K C toK}
    {minusTwoPoints : Set C_min.total} {M₁ M₂ : TauCeti.Model R K C toK}
    (h₁ : IsCanonicalCurveModelOf C_min minusTwoPoints M₁)
    (h₂ : IsCanonicalCurveModelOf C_min minusTwoPoints M₂) :
    Nonempty (M₁ ≅ M₂) ∧ Subsingleton (M₁ ≅ M₂) := by
  obtain ⟨_, f₁, hf₁⟩ := h₁
  obtain ⟨_, f₂, hf₂⟩ := h₂
  exact IsContractionOf.unique_iso hf₁ hf₂

theorem IsCanonicalCurveModelOf.dominated_by_minimalRegular {C_min : TauCeti.Model R K C toK}
    {minusTwoPoints : Set C_min.total} {M : TauCeti.Model R K C toK}
    (h : IsCanonicalCurveModelOf C_min minusTwoPoints M) :
    ModelDominates C_min M := by
  obtain ⟨_, f, _⟩ := h
  exact ⟨f⟩

/-- A model `M : TauCeti.Model R K C toK` is a **prestable curve model** if its structure morphism
is a prestable family (`AlgebraicGeometry.PrestableFamily M.toBase`, Stacks Tag 0E6T). -/
def IsPrestableCurveModel (M : TauCeti.Model R K C toK) : Prop :=
  PrestableFamily M.toBase

@[simp]
theorem isPrestableCurveModel_iff (M : TauCeti.Model R K C toK) :
    IsPrestableCurveModel M ↔ PrestableFamily M.toBase :=
  Iff.rfl

theorem IsPrestableCurveModel.isProper {M : TauCeti.Model R K C toK}
    (hM : IsPrestableCurveModel M) : M.IsProper :=
  (M.prestableFamily_toBase_iff.mp hM).1

theorem IsPrestableCurveModel.hasNodalReduction {M : TauCeti.Model R K C toK}
    (hM : IsPrestableCurveModel M) : TauCeti.HasNodalReduction R K C toK := by
  have : PrestableFamily M.toBase := hM
  exact TauCeti.HasNodalReduction.of_prestable_model M

end CurveModels

section PotentialReduction

/-- A curve `C ⟶ Spec K` has **potential good reduction** over `(R, K)` if there exists a finite
separable DVR extension `E : TauCeti.FiniteDVRExtension R K` over which the base change $C_{E}$ has
good reduction (`PaperLib.AlgebraicGeometry.HasGoodReduction`). -/
def HasPotentialGoodCurveReduction (R K : Type u) [CommRing R] [IsDomain R]
    [_root_.IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (C : Scheme.{u}) (toK : C ⟶ Spec (.of K)) : Prop :=
  ∃ E : TauCeti.FiniteDVRExtension R K,
    HasGoodReduction E.localRing E.extensionField
      (TauCeti.genericFiber K E.extensionField toK).left
      (TauCeti.genericFiber K E.extensionField toK).hom

theorem hasPotentialGoodCurveReduction_def (R K : Type u) [CommRing R] [IsDomain R]
    [_root_.IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (C : Scheme.{u}) (toK : C ⟶ Spec (.of K)) :
    HasPotentialGoodCurveReduction R K C toK =
      ∃ E : TauCeti.FiniteDVRExtension R K,
        HasGoodReduction E.localRing E.extensionField
          (TauCeti.genericFiber K E.extensionField toK).left
          (TauCeti.genericFiber K E.extensionField toK).hom :=
  (rfl)

/-- A curve `C ⟶ Spec K` has **potential nodal (semistable) reduction** over `(R, K)` if there
exists a finite separable DVR extension `E : TauCeti.FiniteDVRExtension R K` over which $C_{E}$ has
nodal reduction (`TauCeti.HasNodalReduction`). -/
def HasPotentialNodalCurveReduction (R K : Type u) [CommRing R] [IsDomain R]
    [_root_.IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (C : Scheme.{u}) (toK : C ⟶ Spec (.of K)) : Prop :=
  ∃ E : TauCeti.FiniteDVRExtension R K,
    TauCeti.HasNodalReduction E.localRing E.extensionField
      (TauCeti.genericFiber K E.extensionField toK).left
      (TauCeti.genericFiber K E.extensionField toK).hom

theorem hasPotentialNodalCurveReduction_def (R K : Type u) [CommRing R] [IsDomain R]
    [_root_.IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (C : Scheme.{u}) (toK : C ⟶ Spec (.of K)) :
    HasPotentialNodalCurveReduction R K C toK =
      ∃ E : TauCeti.FiniteDVRExtension R K,
        TauCeti.HasNodalReduction E.localRing E.extensionField
          (TauCeti.genericFiber K E.extensionField toK).left
          (TauCeti.genericFiber K E.extensionField toK).hom :=
  (rfl)

variable {R K : Type u} [CommRing R] [IsDomain R] [_root_.IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)}

/-- Potential good reduction implies potential nodal reduction. -/
theorem HasPotentialGoodCurveReduction.hasPotentialNodalCurveReduction
    (h : HasPotentialGoodCurveReduction R K C toK) :
    HasPotentialNodalCurveReduction R K C toK := by
  obtain ⟨E, hE⟩ := h
  exact ⟨E, hE.hasNodalReduction⟩

/-- Good reduction over `R` implies potential good reduction over `(R, K)`. -/
theorem HasPotentialGoodCurveReduction.of_hasGoodReduction
    (h : HasGoodReduction R K C toK) :
    HasPotentialGoodCurveReduction R K C toK := by
  obtain ⟨E, _⟩ := TauCeti.FiniteDVRExtension.exists_algEquiv_extensionField R K K
  exact ⟨E, h.baseChange E⟩

/-- Nodal reduction over `R` implies potential nodal reduction over `(R, K)`. -/
theorem HasPotentialNodalCurveReduction.of_hasNodalReduction
    (h : TauCeti.HasNodalReduction R K C toK) :
    HasPotentialNodalCurveReduction R K C toK := by
  obtain ⟨E, _⟩ := TauCeti.FiniteDVRExtension.exists_algEquiv_extensionField R K K
  exact ⟨E, h.baseChange E⟩

end PotentialReduction

end AlgebraicGeometry

end PaperLib
