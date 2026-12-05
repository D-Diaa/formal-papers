module

public import PaperLib.AlgebraicGeometry.Picard.Cech
public import TauCeti.AlgebraicGeometry.CartierDivisor.ClassGroup
public import TauCeti.AlgebraicGeometry.CartierDivisor.Transition
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine

/-!
# Cartier Equation Families, Transition `1`-Cocycles, and Čech Cohomology Comparison

On an integral scheme `X` with rational-function sheaf `𝒦_X` and regular-unit sheaf `𝒪_X^×`,
this module develops compatible Cartier equation families `f_i ∈ Γ(U_i, 𝒦_X^×)` and unique cover
gluing, constructs the multiplicative transition `1`-cocycle `g(D, f) ∈ Ž¹(U, 𝒪_X^×)` and cover
Čech class `δ_U(D) ∈ Ȟ¹_mult(U, 𝒪_X^×)`, proves the canonical isomorphism `𝓛_{g(D, f)} ≅ 𝒪_X(D)`,
and establishes the surjective global connecting homomorphism `δ : CaDiv(X) →+ Ȟ¹(X, 𝒪_X^×)` with
kernel `CaDiv_prin(X)` and concrete witnesses on `ℙ¹_ℚ`.

## Main declarations

* `AlgebraicGeometry.Scheme.IsCartierEquationFamily`: compatibility predicate for rational-unit
  sections `f_i ∈ Γ(U_i, 𝒦_X^×)` differing on overlaps by regular units.
* `AlgebraicGeometry.Scheme.CartierDivisor.HasCoverEquations`,
  `AlgebraicGeometry.Scheme.CartierDivisor.HasFunctionFieldEquations`: representation of `D` by
  rational-unit sections or function-field units on `U`.
* `AlgebraicGeometry.Scheme.CartierDivisor.ofEquationFamily`: unique Cartier divisor glued from a
  compatible Cartier equation family on an open cover `U`.
* `AlgebraicGeometry.Scheme.CartierDivisor.transitionCocycle`,
  `AlgebraicGeometry.Scheme.CartierDivisor.coverCechClass`: multiplicative transition `1`-cocycle
  `g(D, f) : UnitOneCocycle U` and cover Čech class `CoverUnitCechH1 U`.
* `AlgebraicGeometry.Scheme.CartierDivisor.sheafToGluedModule`,
  `AlgebraicGeometry.Scheme.CartierDivisor.gluedModuleIsoSheaf`,
  `AlgebraicGeometry.Scheme.CartierDivisor.gluedInvertibleSheafIso`,
  `AlgebraicGeometry.Scheme.CartierDivisor.coverUnitCechH1ToPic_coverCechClass`: canonical
  `𝒪_X`-module and `InvertibleSheaf X` isomorphisms `𝓛_{g(D, f)} ≅ 𝒪_X(D)` and compatibility with
  `coverUnitCechH1ToPic`.
* `AlgebraicGeometry.Scheme.CartierDivisor.toCechCohomologyOne`,
  `AlgebraicGeometry.Scheme.CartierDivisor.classGroupAddEquivCechCohomologyOne`: surjective global
  connecting homomorphism `CaDiv(X) →+ Ȟ¹(X, 𝒪_X^×)` with kernel `principalSubgroup X` and induced
  Cartier class group isomorphism `CaCl(X) ≃+ Ȟ¹(X, 𝒪_X^×)`.
* `AlgebraicGeometry.Scheme.CartierDivisor.exists_projectiveLine_toCechCohomologyOne_witnesses`:
  concrete non-principal and nonzero principal Cartier divisor witnesses on `projectiveLine ℚ`.
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.CategoryTheory

universe u v

namespace AlgebraicGeometry.Scheme

open TauCeti.AlgebraicGeometry.Scheme

section EquationFamily

variable {X : Scheme.{u}} [IsIntegral X] {ι : Type v}

private lemma restrictOpen_rationalUnit_zero {V W : X.Opens} (h : W ≤ V) :
    (TopCat.Presheaf.restrictOpen (F :=
      (rationalUnitSheaf X).presheaf)
        ((0 : Additive (((rationalFunctionsRing X).presheaf.obj (op V))ˣ))) (W) (h)) = 0 :=
  AddMonoidHom.map_zero ((rationalUnitSheaf X).presheaf.map (homOfLE h).op).hom

private lemma restrictOpen_rationalUnit_add {V W : X.Opens} (h : W ≤ V)
    (a b : Additive (((rationalFunctionsRing X).presheaf.obj (op V))ˣ)) :
    (TopCat.Presheaf.restrictOpen (F :=
      (rationalUnitSheaf X).presheaf) (a + b) (W) (h)) = (TopCat.Presheaf.restrictOpen (F :=
        (rationalUnitSheaf X).presheaf) (a) (W) (h)) + (TopCat.Presheaf.restrictOpen (F :=
          (rationalUnitSheaf X).presheaf) (b) (W) (h)) :=
  AddMonoidHom.map_add ((rationalUnitSheaf X).presheaf.map (homOfLE h).op).hom a b

private lemma restrictOpen_rationalUnit_neg {V W : X.Opens} (h : W ≤ V)
    (a : Additive (((rationalFunctionsRing X).presheaf.obj (op V))ˣ)) :
    (TopCat.Presheaf.restrictOpen (F :=
      (rationalUnitSheaf X).presheaf) (-a) (W) (h)) = -(TopCat.Presheaf.restrictOpen (F :=
        (rationalUnitSheaf X).presheaf) (a) (W) (h)) :=
  AddMonoidHom.map_neg ((rationalUnitSheaf X).presheaf.map (homOfLE h).op).hom a

/-- A family `f` of rational-unit sections `f i ∈ Γ(U i, 𝒦_X^×)` is a compatible Cartier equation
family on `U : ι → X.Opens` if on every overlap `U i ⊓ U j` the ratio `f i / f j` comes from a
regular unit `r ∈ Γ(X, U i ⊓ U j)ˣ`. -/
def IsCartierEquationFamily (U : ι →
    X.Opens) (f : (∀ i : ι,
      Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ))) : Prop :=
  ∀ i j : ι, ∃ r : Γ(X, U i ⊓ U j)ˣ,
    ((toRationalUnitSheaf X).hom.app (op (U i ⊓ U j))).hom (Additive.ofMul r) =
      (TopCat.Presheaf.restrictOpen (F :=
        (rationalUnitSheaf X).presheaf) (f i) (U i ⊓ U j) (inf_le_left)) -
          (TopCat.Presheaf.restrictOpen (F :=
            (rationalUnitSheaf X).presheaf) (f j) (U i ⊓ U j) (inf_le_right))

/-- Definitional equation for `IsCartierEquationFamily`. -/
theorem isCartierEquationFamily_def (U : ι →
    X.Opens) (f : (∀ i : ι, Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ))) :
    IsCartierEquationFamily U f = ∀ i j : ι, ∃ r : Γ(X, U i ⊓ U j)ˣ,
      ((toRationalUnitSheaf X).hom.app (op (U i ⊓ U j))).hom (Additive.ofMul r) =
        (TopCat.Presheaf.restrictOpen (F :=
          (rationalUnitSheaf X).presheaf) (f i) (U i ⊓ U j) (inf_le_left)) -
            (TopCat.Presheaf.restrictOpen (F :=
              (rationalUnitSheaf X).presheaf) (f j) (U i ⊓ U j) (inf_le_right)) := by rfl

/-- Characterization of `IsCartierEquationFamily` by overlap regular-unit ratios. -/
@[grind =] theorem isCartierEquationFamily_iff {U : ι →
  X.Opens} {f : (∀ i : ι, Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ))} :
    IsCartierEquationFamily U f ↔ ∀ i j : ι, ∃ r : Γ(X, U i ⊓ U j)ˣ,
      ((toRationalUnitSheaf X).hom.app (op (U i ⊓ U j))).hom (Additive.ofMul r) =
        (TopCat.Presheaf.restrictOpen (F :=
          (rationalUnitSheaf X).presheaf) (f i) (U i ⊓ U j) (inf_le_left)) -
            (TopCat.Presheaf.restrictOpen (F :=
              (rationalUnitSheaf X).presheaf) (f j) (U i ⊓ U j) (inf_le_right)) := by rfl

/-- A family of rational-unit sections is a compatible Cartier equation family on `U` if and only
if the induced local Cartier-divisor sections are compatible on overlaps. -/
theorem isCartierEquationFamily_iff_isCompatible (U : ι →
    X.Opens) {f : (∀ i : ι, Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ))} :
    IsCartierEquationFamily U f ↔
      TopCat.Presheaf.IsCompatible (cartierDivisorSheaf X).obj U
        (fun i ↦ ((toCartierDivisorSheaf X).hom.app (op (U i))).hom (f i)) :=
  forall₂_congr fun i j ↦ by
    let fi := (TopCat.Presheaf.restrictOpen (F :=
      (rationalUnitSheaf X).presheaf) (f i) (U i ⊓ U j) (inf_le_left))
    let fj := (TopCat.Presheaf.restrictOpen (F :=
      (rationalUnitSheaf X).presheaf) (f j) (U i ⊓ U j) (inf_le_right))
    have hcomp : (((toCartierDivisorSheaf X).hom.app (op (U i))).hom (f i)) |_ (U i ⊓ U j) =
        (((toCartierDivisorSheaf X).hom.app (op (U j))).hom (f j)) |_ (U i ⊓ U j) ↔
        ((toCartierDivisorSheaf X).hom.app (op (U i ⊓ U j))).hom fi =
        ((toCartierDivisorSheaf X).hom.app (op (U i ⊓ U j))).hom fj := by
      rw [TopCat.Presheaf.map_restrict (toCartierDivisorSheaf X).hom inf_le_left (f i),
        TopCat.Presheaf.map_restrict (toCartierDivisorSheaf X).hom inf_le_right (f j)]
    exact (⟨fun ⟨r, hr⟩ ↦ ⟨Additive.ofMul r, hr⟩, fun ⟨r, hr⟩ ↦ ⟨Additive.toMul r, hr⟩⟩ :
      (∃ r : Γ(X, U i ⊓ U j)ˣ, _) ↔ _).trans
      ((toCartierDivisorSheaf_app_eq_iff X fi fj).symm.trans hcomp.symm)

/-- The trivial family of rational units is a compatible Cartier equation family. -/
@[simp] theorem isCartierEquationFamily_zero (U : ι → X.Opens) :
    IsCartierEquationFamily U (0 : (∀ i : ι,
      Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ))) := fun i j ↦
  ⟨1, (AddMonoidHom.map_zero ((toRationalUnitSheaf X).hom.app (op (U i ⊓ U j))).hom).trans <| by
    simp only [Pi.zero_apply, restrictOpen_rationalUnit_zero, sub_self]⟩

section EquationOps

variable {U : ι →
  X.Opens} {f f' : (∀ i : ι, Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ))}

/-- Pointwise addition of rational-unit families preserves `IsCartierEquationFamily`. -/
theorem IsCartierEquationFamily.add (hf : IsCartierEquationFamily U f)
    (hf' : IsCartierEquationFamily U f') : IsCartierEquationFamily U (f + f') := fun i j ↦ by
  obtain ⟨r, hr⟩ := hf i j; obtain ⟨r', hr'⟩ := hf' i j
  refine ⟨r * r', (AddMonoidHom.map_add ((toRationalUnitSheaf X).hom.app (op (U i ⊓ U j))).hom
    (Additive.ofMul r) (Additive.ofMul r')).trans ?_⟩
  rw [hr, hr', Pi.add_apply, Pi.add_apply, restrictOpen_rationalUnit_add,
    restrictOpen_rationalUnit_add]; abel

/-- Pointwise negation of rational-unit families preserves `IsCartierEquationFamily`. -/
theorem IsCartierEquationFamily.neg (hf : IsCartierEquationFamily U f) :
    IsCartierEquationFamily U (-f) := fun i j ↦ by
  obtain ⟨r, hr⟩ := hf i j
  refine ⟨r⁻¹, (AddMonoidHom.map_neg ((toRationalUnitSheaf X).hom.app (op (U i ⊓ U j))).hom
    (Additive.ofMul r)).trans ?_⟩
  rw [hr, Pi.neg_apply, Pi.neg_apply, restrictOpen_rationalUnit_neg, restrictOpen_rationalUnit_neg]
  abel

/-- Pointwise subtraction of rational-unit families preserves `IsCartierEquationFamily`. -/
theorem IsCartierEquationFamily.sub (hf : IsCartierEquationFamily U f)
    (hf' : IsCartierEquationFamily U f') : IsCartierEquationFamily U (f - f') :=
  sub_eq_add_neg f f' ▸ hf.add hf'.neg

end EquationOps
end EquationFamily

namespace CartierDivisor

open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

/-! ### Cover equations, function-field equations, and unique cover gluing -/

section CoverEquations

variable {X : Scheme.{u}} [IsIntegral X] {ι : Type v}

/-- A family `f` of rational-unit sections `f i ∈ Γ(U i, 𝒦_X^×)` represents `D : CartierDivisor X`
on `U : ι → X.Opens` if the quotient class of `f i` equals `D |_ U i` for every `i : ι`. -/
def HasCoverEquations (D : CartierDivisor X) (U : ι →
    X.Opens) (f : (∀ i : ι,
      Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ))) : Prop :=
  ∀ i : ι, ((toCartierDivisorSheaf X).hom.app (op (U i))).hom (f i) = D |_ (U i)

/-- Definitional equation for `HasCoverEquations`. -/
theorem hasCoverEquations_def (D : CartierDivisor X) (U : ι →
    X.Opens) (f : (∀ i : ι, Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ))) :
    HasCoverEquations D U f =
      ∀ i : ι, ((toCartierDivisorSheaf X).hom.app (op (U i))).hom (f i) = D |_ (U i) := by rfl

/-- Characterization of `HasCoverEquations` by local Cartier-divisor restrictions. -/
@[grind =] theorem hasCoverEquations_iff {D : CartierDivisor X} {U : ι → X.Opens}
    {f : (∀ i : ι,
      Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ))} : HasCoverEquations D U f ↔
      ∀ i : ι, ((toCartierDivisorSheaf X).hom.app (op (U i))).hom (f i) = D |_ (U i) := by rfl

/-- Zero equations represent the zero Cartier divisor on any open family `U`. -/
@[simp] theorem hasCoverEquations_zero (U : ι → X.Opens) :
    HasCoverEquations (0 : CartierDivisor X) U (0 : (∀ i : ι,
      Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ))) := fun i ↦
  (AddMonoidHom.map_zero ((toCartierDivisorSheaf X).hom.app (op (U i))).hom).trans <| by
    simp only [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict, map_zero]

section CoverEquationOps

variable {U : ι →
  X.Opens} {D E : CartierDivisor X} {f f' : (∀ i : ι,
    Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ))}

/-- Adding representing equation families represents the sum of Cartier divisors. -/
theorem HasCoverEquations.add (hf : HasCoverEquations D U f) (hf' : HasCoverEquations E U f') :
    HasCoverEquations (D + E) U (f + f') := fun i ↦
  (AddMonoidHom.map_add ((toCartierDivisorSheaf X).hom.app (op (U i))).hom (f i) (f' i)).trans <| by
    rw [hf i, hf' i]; simp only [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict, map_add]

/-- Negating a representing equation family represents the negated Cartier divisor. -/
theorem HasCoverEquations.neg (hf : HasCoverEquations D U f) :
    HasCoverEquations (-D) U (-f) := fun i ↦
  (AddMonoidHom.map_neg ((toCartierDivisorSheaf X).hom.app (op (U i))).hom (f i)).trans <| by
    rw [hf i]; simp only [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict, map_neg]

/-- Subtracting representing equation families represents the difference of Cartier divisors. -/
theorem HasCoverEquations.sub (hf : HasCoverEquations D U f) (hf' : HasCoverEquations E U f') :
    HasCoverEquations (D - E) U (f - f') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact hf.add hf'.neg

/-- Any equation family representing a global Cartier divisor `D` is compatible on overlaps. -/
theorem HasCoverEquations.isCartierEquationFamily (hf : HasCoverEquations D U f) :
    IsCartierEquationFamily U f := fun i j ↦ by
  obtain ⟨r, hr, -⟩ := existsUnique_transitionUnit X D (f i) (f j) (hf i) (hf j)
  exact ⟨Additive.toMul r, hr⟩

end CoverEquationOps
/-- Every Cartier divisor admits a point-neighborhood open cover carrying local equations. -/
theorem exists_pointOpenCover_hasCoverEquations (D : CartierDivisor X) :
    ∃ (V : TauCeti.Topology.PointOpenCover X) (f : (∀ i : X,
      Additive (((rationalFunctionsRing X).presheaf.obj (op (V.opens i)))ˣ))),
      HasCoverEquations D V.opens f := by
  obtain ⟨W, f, hxW, -, hf⟩ := exists_local_equation_cover X D; exact ⟨⟨W, hxW⟩, f, hf⟩

/-- Over nonempty open subsets `U : ι → X.Opens`, `g : ι → X.functionFieldˣ` represents `D` if
`rationalUnitClass X (U i) (g i) = D |_ U i` for every `i : ι`. -/
def HasFunctionFieldEquations (D : CartierDivisor X) (U : ι → X.Opens) [∀ i : ι, Nonempty (U i)]
    (g : ι → X.functionFieldˣ) : Prop :=
  ∀ i : ι, rationalUnitClass X (U i) (Additive.ofMul (g i)) = D |_ (U i)

/-- Definitional equation for `HasFunctionFieldEquations`. -/
theorem hasFunctionFieldEquations_def (D : CartierDivisor X) (U : ι → X.Opens)
    [∀ i : ι, Nonempty (U i)] (g : ι → X.functionFieldˣ) : HasFunctionFieldEquations D U g =
      ∀ i : ι, rationalUnitClass X (U i) (Additive.ofMul (g i)) = D |_ (U i) := by rfl

/-- Characterization of `HasFunctionFieldEquations` by local rational-unit classes. -/
@[grind =] theorem hasFunctionFieldEquations_iff {D : CartierDivisor X} {U : ι → X.Opens}
    [∀ i : ι, Nonempty (U i)] {g : ι → X.functionFieldˣ} : HasFunctionFieldEquations D U g ↔
      ∀ i : ι, rationalUnitClass X (U i) (Additive.ofMul (g i)) = D |_ (U i) := by rfl

/-- Over nonempty open subsets, `HasCoverEquations` is equivalent to `HasFunctionFieldEquations`
via `rationalUnitSectionsEquiv`. -/
theorem hasCoverEquations_iff_hasFunctionFieldEquations {D : CartierDivisor X}
    (U : ι → X.Opens) [∀ i : ι, Nonempty (U i)] {f : (∀ i : ι,
      Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ))} :
    HasCoverEquations D U f ↔ HasFunctionFieldEquations D U
      (fun i ↦ Additive.toMul (rationalUnitSectionsEquiv X (U i) (f i))) :=
  forall_congr' fun i ↦ by rw [rationalUnitClass_apply, ofMul_toMul, AddEquiv.symm_apply_apply]

/-- Over nonempty open subsets, `HasFunctionFieldEquations` is equivalent to `HasCoverEquations`
via `(rationalUnitSectionsEquiv X (U i)).symm`. -/
theorem hasFunctionFieldEquations_iff_hasCoverEquations {D : CartierDivisor X}
    (U : ι → X.Opens) [∀ i : ι, Nonempty (U i)] {g : ι → X.functionFieldˣ} :
    HasFunctionFieldEquations D U g ↔ HasCoverEquations D U
      (fun i ↦ (rationalUnitSectionsEquiv X (U i)).symm (Additive.ofMul (g i))) :=
  forall_congr' fun i ↦ by rw [rationalUnitClass_apply]

/-- Constant equation `1` represents the zero Cartier divisor on any nonempty open family. -/
@[simp] theorem hasFunctionFieldEquations_one (U : ι → X.Opens) [∀ i : ι, Nonempty (U i)] :
    HasFunctionFieldEquations (0 : CartierDivisor X) U 1 := fun _ ↦ by
  simp only [Pi.one_apply, ofMul_one, map_zero, TopCat.Presheaf.restrictOpen,
    TopCat.Presheaf.restrict]

/-- Constant equation `g` represents `principalCartierDivisor X g` on any nonempty open family. -/
@[simp] theorem hasFunctionFieldEquations_principalCartierDivisor (U : ι → X.Opens)
    [∀ i : ι, Nonempty (U i)] (g : X.functionFieldˣ) :
    HasFunctionFieldEquations (principalCartierDivisor X g) U (fun _ ↦ g) := fun i ↦
  (principalCartierDivisor_restrict X g (U i)).symm

/-- Multiplying function-field equation families represents the sum of Cartier divisors. -/
theorem HasFunctionFieldEquations.mul {U : ι → X.Opens} [∀ i : ι, Nonempty (U i)]
    {D E : CartierDivisor X} {g g' : ι → X.functionFieldˣ}
    (hg : HasFunctionFieldEquations D U g) (hg' : HasFunctionFieldEquations E U g') :
    HasFunctionFieldEquations (D + E) U (g * g') := fun i ↦ by
  rw [Pi.mul_apply, ofMul_mul, map_add, hg i, hg' i]
  simp only [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict, map_add]

/-- Inverting a function-field equation family represents the negated Cartier divisor. -/
theorem HasFunctionFieldEquations.inv {U : ι → X.Opens} [∀ i : ι, Nonempty (U i)]
    {D : CartierDivisor X} {g : ι → X.functionFieldˣ} (hg : HasFunctionFieldEquations D U g) :
    HasFunctionFieldEquations (-D) U g⁻¹ := fun i ↦ rationalUnitClass_inv_eq_neg_of_eq (hg i)

/-- Every compatible Cartier equation family on an open cover `U` glues to a unique global Cartier
divisor represented by `f`. -/
theorem existsUnique_hasCoverEquations (U : ι → X.Opens) (hU : IsOpenCover U)
    (f : (∀ i : ι,
      Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ)))
        (hf : IsCartierEquationFamily U f) :
    ∃! D : CartierDivisor X, HasCoverEquations D U f := by
  obtain ⟨D, hD, huniq⟩ := (cartierDivisorSheaf X).existsUnique_gluing' U ⊤ (fun _ ↦ homOfLE le_top)
    (by rw [hU.iSup_eq_top]) (fun i ↦ ((toCartierDivisorSheaf X).hom.app (op (U i))).hom (f i))
    ((isCartierEquationFamily_iff_isCompatible U).mp hf)
  exact ⟨D, fun i ↦ (hD i).symm, fun E hE ↦ huniq E fun i ↦ (hE i).symm⟩

/-- The unique global Cartier divisor on `X` glued from a compatible Cartier equation family `f` on
an open cover `U`. -/
noncomputable def ofEquationFamily (U : ι →
    X.Opens) (hU : IsOpenCover U) (f : (∀ i : ι,
      Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ)))
    (hf : IsCartierEquationFamily U f) : CartierDivisor X :=
  (existsUnique_hasCoverEquations U hU f hf).choose

/-- Definitional equation for `ofEquationFamily`. -/
theorem ofEquationFamily_def (U : ι →
    X.Opens) (hU : IsOpenCover U) (f : (∀ i : ι,
      Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ)))
    (hf : IsCartierEquationFamily U f) :
    ofEquationFamily U hU f hf = (existsUnique_hasCoverEquations U hU f hf).choose := by rfl

/-- The glued Cartier divisor `ofEquationFamily U hU f hf` is represented on `U` by `f`. -/
theorem hasCoverEquations_ofEquationFamily (U : ι → X.Opens) (hU : IsOpenCover U)
    (f : (∀ i : ι,
      Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ)))
        (hf : IsCartierEquationFamily U f) :
    HasCoverEquations (ofEquationFamily U hU f hf) U f :=
  (existsUnique_hasCoverEquations U hU f hf).choose_spec.1

/-- Restricting `ofEquationFamily U hU f hf` to `U i` recovers the Cartier class of `f i`. -/
@[simp] theorem ofEquationFamily_restrict (U : ι → X.Opens) (hU : IsOpenCover U)
    (f : (∀ i : ι,
      Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ)))
        (hf : IsCartierEquationFamily U f) (i : ι) :
    ofEquationFamily U hU f hf |_ (U i) =
      ((toCartierDivisorSheaf X).hom.app (op (U i))).hom (f i) :=
  ((hasCoverEquations_ofEquationFamily U hU f hf) i).symm

/-- Uniqueness of cover gluing: any Cartier divisor represented by `f` on an open cover `U` equals
`ofEquationFamily U hU f hf`. -/
theorem eq_ofEquationFamily {D : CartierDivisor X} (U : ι → X.Opens) (hU : IsOpenCover U)
    {f : (∀ i : ι,
      Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ))}
        (hf : IsCartierEquationFamily U f) (hD : HasCoverEquations D U f) :
    D = ofEquationFamily U hU f hf := (existsUnique_hasCoverEquations U hU f hf).choose_spec.2 D hD

/-- Gluing the zero equation family yields the zero Cartier divisor. -/
@[simp] theorem ofEquationFamily_zero (U : ι → X.Opens) (hU : IsOpenCover U) :
    ofEquationFamily U hU 0 (isCartierEquationFamily_zero U) = 0 :=
  (eq_ofEquationFamily U hU (isCartierEquationFamily_zero U) (hasCoverEquations_zero U)).symm

/-- Gluing commutes with addition of compatible Cartier equation families. -/
@[simp] theorem ofEquationFamily_add (U : ι →
  X.Opens) (hU : IsOpenCover U) {f f' : (∀ i : ι,
    Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ))}
    (hf : IsCartierEquationFamily U f) (hf' : IsCartierEquationFamily U f') :
    ofEquationFamily U hU (f + f') (hf.add hf') =
      ofEquationFamily U hU f hf + ofEquationFamily U hU f' hf' :=
  (eq_ofEquationFamily U hU (hf.add hf') ((hasCoverEquations_ofEquationFamily U hU f hf).add
    (hasCoverEquations_ofEquationFamily U hU f' hf'))).symm

/-- Gluing commutes with negation of compatible Cartier equation families. -/
@[simp] theorem ofEquationFamily_neg (U : ι →
  X.Opens) (hU : IsOpenCover U) {f : (∀ i : ι,
    Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ))}
    (hf : IsCartierEquationFamily U f) :
    ofEquationFamily U hU (-f) hf.neg = -ofEquationFamily U hU f hf :=
  (eq_ofEquationFamily U hU hf.neg (hasCoverEquations_ofEquationFamily U hU f hf).neg).symm

/-- Gluing commutes with subtraction of compatible Cartier equation families. -/
@[simp] theorem ofEquationFamily_sub (U : ι →
  X.Opens) (hU : IsOpenCover U) {f f' : (∀ i : ι,
    Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ))}
    (hf : IsCartierEquationFamily U f) (hf' : IsCartierEquationFamily U f') :
    ofEquationFamily U hU (f - f') (hf.sub hf') =
      ofEquationFamily U hU f hf - ofEquationFamily U hU f' hf' :=
  (eq_ofEquationFamily U hU (hf.sub hf') ((hasCoverEquations_ofEquationFamily U hU f hf).sub
    (hasCoverEquations_ofEquationFamily U hU f' hf'))).symm

end CoverEquations

/-! ### Multiplicative transition `1`-cocycle, coboundary invariance, and cover Čech class -/

section TransitionCocycle

private lemma toMul_restrictOpen_regularUnitSheaf {X : Scheme.{u}} {V W : X.Opens} (h : W ≤ V)
    (r : Additive (Γ(X, V)ˣ)) :
    Additive.toMul (TopCat.Presheaf.restrictOpen (F := (regularUnitSheaf X).presheaf) r W h) =
      Scheme.resUnits h (Additive.toMul r) :=
  (congrArg Additive.toMul (CategoryTheory.Sheaf.additiveUnitsFunctor_obj_map_apply
    (Opens.grothendieckTopology X) X.sheaf (homOfLE h).op r)).trans
    (by rw [Scheme.resUnits_def]; rfl)

variable {X : Scheme.{u}} [IsIntegral X] {ι : Type v}

/-- The multiplicative transition Čech `1`-cocycle `g(D, f) ∈ Ž¹(U, 𝒪_X^×)` of a Cartier divisor
`D` with representing equations `f` on `U : ι → X.Opens`, given on `U i ⊓ U j` by `f i / f j`. -/
noncomputable def transitionCocycle (D : CartierDivisor X) (U : ι →
    X.Opens) (f : (∀ i : ι, Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ)))
    (hf : HasCoverEquations D U f) : UnitOneCocycle U :=
  ⟨fun i j ↦ Additive.toMul (D.transitionUnit (f i) (f j) (hasCoverEquations_iff.mp hf i)
      (hasCoverEquations_iff.mp hf j)),
    (mem_unitOneCocycleSubgroup_iff U).mpr fun i j k ↦ by
      have hcoc := congrArg Additive.toMul
        (D.transitionUnit_cocycle (f i) (f j) (f k) (hf i) (hf j) (hf k) le_rfl)
      have hik := toMul_restrictOpen_regularUnitSheaf
        (inf_le_inf_right (U k) inf_le_left : (U i ⊓ U j) ⊓ U k ≤ U i ⊓ U k)
        (D.transitionUnit (f i) (f k) (hf i) (hf k))
      have hij := toMul_restrictOpen_regularUnitSheaf (inf_le_left : (U i ⊓ U j) ⊓ U k ≤ U i ⊓ U j)
        (D.transitionUnit (f i) (f j) (hf i) (hf j))
      have hjk := toMul_restrictOpen_regularUnitSheaf
        (inf_le_inf_right (U k) inf_le_right : (U i ⊓ U j) ⊓ U k ≤ U j ⊓ U k)
        (D.transitionUnit (f j) (f k) (hf j) (hf k))
      let a : Additive (Γ(X, (U i ⊓ U j) ⊓ U k)ˣ) := TopCat.Presheaf.restrictOpen
        (F := (regularUnitSheaf X).presheaf) (D.transitionUnit (f i) (f j) (hf i) (hf j))
        ((U i ⊓ U j) ⊓ U k) inf_le_left
      let b : Additive (Γ(X, (U i ⊓ U j) ⊓ U k)ˣ) := TopCat.Presheaf.restrictOpen
        (F := (regularUnitSheaf X).presheaf) (D.transitionUnit (f j) (f k) (hf j) (hf k))
        ((U i ⊓ U j) ⊓ U k) (inf_le_inf_right (U k) inf_le_right)
      exact hik.symm.trans (hcoc.trans ((toMul_add a b).trans (congrArg₂ (· * ·) hij hjk)))⟩

/-- Definitional equation for the underlying cochain of `transitionCocycle`. -/
theorem transitionCocycle_def (D : CartierDivisor X) (U : ι →
    X.Opens) (f : (∀ i : ι, Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ)))
    (hf : HasCoverEquations D U f) : (transitionCocycle D U f hf).1 = fun i j ↦
      Additive.toMul (D.transitionUnit (f i) (f j) (hasCoverEquations_iff.mp hf i)
        (hasCoverEquations_iff.mp hf j)) := by rfl

/-- Entrywise evaluation of `transitionCocycle` in terms of `transitionUnit`. -/
@[simp, grind =] theorem transitionCocycle_apply {D : CartierDivisor X} {U : ι → X.Opens}
    {f : (∀ i : ι,
      Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ))}
        (hf : HasCoverEquations D U f) (i j : ι) :
    (transitionCocycle D U f hf).1 i j = Additive.toMul (D.transitionUnit (f i) (f j)
      (hasCoverEquations_iff.mp hf i) (hasCoverEquations_iff.mp hf j)) := by rfl

/-- On each overlap `U i ⊓ U j`, `transitionCocycle` maps in `𝒦_X^×` to the difference of the
restricted local equations `f i` and `f j`. -/
theorem toRationalUnitSheaf_transitionCocycle_apply {D : CartierDivisor X} {U : ι → X.Opens}
    {f : (∀ i : ι,
      Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ))}
        (hf : HasCoverEquations D U f) (i j : ι) :
    ((toRationalUnitSheaf X).hom.app (op (U i ⊓ U j))).hom
        (Additive.ofMul ((transitionCocycle D U f hf).1 i j)) =
      (TopCat.Presheaf.restrictOpen (F :=
        (rationalUnitSheaf X).presheaf) (f i) (U i ⊓ U j) (inf_le_left)) -
          (TopCat.Presheaf.restrictOpen (F :=
            (rationalUnitSheaf X).presheaf) (f j) (U i ⊓ U j) (inf_le_right)) :=
  D.transitionUnit_spec (f i) (f j) (hasCoverEquations_iff.mp hf i) (hasCoverEquations_iff.mp hf j)

/-- Over any nonempty open `W ≤ U i ⊓ U j` with `U i` and `U j` nonempty, the transition cocycle
satisfies `g_{ij}|_W * f_j = f_i` inside `X.functionFieldˣ`. -/
theorem regularUnitToFunctionField_transitionCocycle_mul {D : CartierDivisor X} {U : ι → X.Opens}
    {f : (∀ i : ι,
      Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ))}
        (hf : HasCoverEquations D U f) {i j : ι} {W : X.Opens}
    [Nonempty (U i)] [Nonempty (U j)] [Nonempty W] (hW : W ≤ U i ⊓ U j) :
    regularUnitToFunctionField X W
        (Scheme.resUnits hW ((transitionCocycle D U f hf).1 i j)) *
      Additive.toMul (rationalUnitSectionsEquiv X (U j) (f j)) =
      Additive.toMul (rationalUnitSectionsEquiv X (U i) (f i)) := by
  have hspec := congrArg (rationalUnitSectionsEquiv X W)
    (D.transitionUnit_restrict_spec (f i) (f j) (hf i) (hf j) hW)
  have hr := rationalUnitSectionsEquiv_toRationalUnitSheaf_app X W
    (Additive.toMul (TopCat.Presheaf.restrictOpen (F := (regularUnitSheaf X).presheaf)
      (D.transitionUnit (f i) (f j) (hf i) (hf j)) W hW))
  have h1 := (congrArg (fun u ↦ Additive.ofMul (regularUnitToFunctionField X W u))
      (toMul_restrictOpen_regularUnitSheaf hW
        (D.transitionUnit (f i) (f j) (hf i) (hf j))).symm).trans
    (hr.symm.trans (hspec.trans (map_sub (rationalUnitSectionsEquiv X W) _ _)))
  have hres {Z : X.Opens} [Nonempty Z] (hWZ : W ≤ Z)
      (s : Additive (((rationalFunctionsRing X).presheaf.obj (op Z))ˣ)) :
      rationalUnitSectionsEquiv X W (TopCat.Presheaf.restrictOpen (F :=
        (rationalUnitSheaf X).presheaf) (s) (W) (hWZ)) = rationalUnitSectionsEquiv X Z s := by
    rw [← (rationalUnitSectionsEquiv X Z).symm_apply_apply s,
      rationalUnitSectionsEquiv_symm_restrict X hWZ, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply]
  rw [hres (hW.trans inf_le_left) (f i), hres (hW.trans inf_le_right) (f j),
    ← transitionCocycle_apply hf i j] at h1
  exact Additive.ofMul.injective (by rw [ofMul_mul, h1, ofMul_toMul, ofMul_toMul, sub_add_cancel])

/-- The transition `1`-cocycle of `0` with respect to zero equations is `1`. -/
@[simp] theorem transitionCocycle_zero (U : ι → X.Opens) :
    transitionCocycle (0 : CartierDivisor X) U 0 (hasCoverEquations_zero U) = 1 :=
  Subtype.ext <| funext₂ fun i j ↦ by
    rw [transitionCocycle_apply, Subgroup.coe_one, Pi.one_apply]
    exact congrArg Additive.toMul (transitionUnit_eq_of_spec (0 : CartierDivisor X) 0 0
      (hasCoverEquations_zero U i) (hasCoverEquations_zero U j) (r := 0) <|
      (AddMonoidHom.map_zero ((toRationalUnitSheaf X).hom.app (op (U i ⊓ U j))).hom).trans <| by
        rw [restrictOpen_rationalUnit_zero, restrictOpen_rationalUnit_zero, sub_self]).symm

section CocycleOps

variable {U : ι →
  X.Opens} {D E : CartierDivisor X} {f f' : (∀ i : ι,
    Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ))}

/-- The transition `1`-cocycle of `D + E` with respect to `f + f'` is the product of the two
transition `1`-cocycles. -/
@[simp] theorem transitionCocycle_add (hf : HasCoverEquations D U f)
    (hf' : HasCoverEquations E U f') :
    transitionCocycle (D + E) U (f + f') (hf.add hf') =
      transitionCocycle D U f hf * transitionCocycle E U f' hf' :=
  Subtype.ext <| funext₂ fun i j ↦ by
    change (transitionCocycle (D + E) U (f + f') (hf.add hf')).1 i j =
      (transitionCocycle D U f hf).1 i j * (transitionCocycle E U f' hf').1 i j
    rw [transitionCocycle_apply, transitionCocycle_apply, transitionCocycle_apply, ← toMul_add]
    refine congrArg Additive.toMul (transitionUnit_eq_of_spec (D + E) ((f + f') i) ((f + f') j)
      (hf.add hf' i) (hf.add hf' j) ?_).symm
    refine (AddMonoidHom.map_add ((toRationalUnitSheaf X).hom.app (op (U i ⊓ U j))).hom _ _).trans
      ?_
    refine (congrArg₂ (· + ·) (D.transitionUnit_spec (f i) (f j) (hf i) (hf j))
      (E.transitionUnit_spec (f' i) (f' j) (hf' i) (hf' j))).trans ?_
    rw [Pi.add_apply, Pi.add_apply, restrictOpen_rationalUnit_add, restrictOpen_rationalUnit_add]
    abel

/-- The transition `1`-cocycle of `-D` with respect to `-f` is the inverse of the transition
`1`-cocycle of `D` with respect to `f`. -/
@[simp] theorem transitionCocycle_neg (hf : HasCoverEquations D U f) :
    transitionCocycle (-D) U (-f) hf.neg = (transitionCocycle D U f hf)⁻¹ := by
  refine mul_eq_one_iff_eq_inv.mp ?_; rw [← transitionCocycle_add hf.neg hf]
  refine Subtype.ext <| funext₂ fun i j ↦ ?_
  rw [transitionCocycle_apply, Subgroup.coe_one, Pi.one_apply]
  refine congrArg Additive.toMul (transitionUnit_eq_of_spec (-D + D) ((-f + f) i) ((-f + f) j)
    (hf.neg.add hf i) (hf.neg.add hf j) (r := 0) ?_).symm
  exact (AddMonoidHom.map_zero ((toRationalUnitSheaf X).hom.app (op (U i ⊓ U j))).hom).trans <| by
    simp only [Pi.add_apply, Pi.neg_apply, neg_add_cancel, restrictOpen_rationalUnit_zero, sub_self]

/-- The transition `1`-cocycle of `D - E` with respect to `f - f'` is the quotient of the two
transition `1`-cocycles. -/
@[simp] theorem transitionCocycle_sub (hf : HasCoverEquations D U f)
    (hf' : HasCoverEquations E U f') :
    transitionCocycle (D - E) U (f - f') (hf.sub hf') =
      transitionCocycle D U f hf / transitionCocycle E U f' hf' := by
  have hcongr : ∀ (D₁ : CartierDivisor X) (f₁ : (∀ i : ι,
    Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ)))
      (h₁ : HasCoverEquations D₁ U f₁)
      (h₂ : HasCoverEquations (D + -E) U (f + -f')), D₁ = D + -E → f₁ = f + -f' →
      transitionCocycle D₁ U f₁ h₁ = transitionCocycle (D + -E) U (f + -f') h₂ := by
    rintro _ _ _ _ rfl rfl; rfl
  rw [hcongr _ _ (hf.sub hf') (hf.add hf'.neg) (sub_eq_add_neg D E) (sub_eq_add_neg f f'),
    transitionCocycle_add hf hf'.neg, transitionCocycle_neg hf', div_eq_mul_inv]

/-- Two equation families `f, f'` representing the same Cartier divisor `D` on `U` differ by a
unique family of regular units `u : ∀ i, Γ(X, U i)ˣ`. -/
theorem existsUnique_unit_of_hasCoverEquations (hf : HasCoverEquations D U f)
    (hf' : HasCoverEquations D U f') :
    ∃! u : ∀ i : ι, Γ(X, U i)ˣ, ∀ i : ι,
      ((toRationalUnitSheaf X).hom.app (op (U i))).hom (Additive.ofMul (u i)) = f i - f' i := by
  have hex (i : ι) := existsUnique_regularUnit_sub_of_toCartierDivisorSheaf_app_eq X (f i) (f' i)
    ((hf i).trans (hf' i).symm)
  exact ⟨fun i ↦ Additive.toMul (hex i).choose, fun i ↦ (hex i).choose_spec.1,
    fun v hv ↦ funext fun i ↦ Additive.ofMul.injective ((hex i).choose_spec.2 _ (hv i))⟩

/-- If `f` and `f'` represent the same Cartier divisor `D` on `U` with `f_i = u_i * f'_i`, then
`transitionCocycle` changes by `unitCoboundaryHom U u`. -/
theorem transitionCocycle_eq_unitCoboundaryHom_mul (hf : HasCoverEquations D U f)
    (hf' : HasCoverEquations D U f') {u : ∀ i : ι, Γ(X, U i)ˣ}
    (hu : ∀ i : ι,
      ((toRationalUnitSheaf X).hom.app (op (U i))).hom (Additive.ofMul (u i)) = f i - f' i) :
    transitionCocycle D U f hf = unitCoboundaryHom U u * transitionCocycle D U f' hf' := by
  refine Subtype.ext <| funext₂ fun i j ↦ ?_
  change (transitionCocycle D U f hf).1 i j =
    (unitCoboundaryHom U u).1 i j * (transitionCocycle D U f' hf').1 i j
  rw [unitCoboundaryHom_apply_coe]
  apply Additive.ofMul.injective; apply toRationalUnitSheaf_app_injective X (U i ⊓ U j)
  let hhom := ((toRationalUnitSheaf X).hom.app (op (U i ⊓ U j))).hom
  have hu_res (k : ι) (hk : U i ⊓ U j ≤ U k) :
      hhom (Additive.ofMul (Scheme.resUnits hk (u k))) =
        (TopCat.Presheaf.restrictOpen (F :=
          (rationalUnitSheaf X).presheaf) (f k) (U i ⊓ U j) (hk)) -
            (TopCat.Presheaf.restrictOpen (F :=
              (rationalUnitSheaf X).presheaf) (f' k) (U i ⊓ U j) (hk)) := by
    have h1 : Additive.ofMul (Scheme.resUnits hk (u k)) =
        TopCat.Presheaf.restrictOpen (F := (regularUnitSheaf X).presheaf)
          (Additive.ofMul (u k)) (U i ⊓ U j) hk :=
      Additive.toMul.injective (toMul_restrictOpen_regularUnitSheaf hk (Additive.ofMul (u k))).symm
    have h2 := TopCat.Presheaf.map_restrict (toRationalUnitSheaf X).hom hk (Additive.ofMul (u k))
    exact (congrArg hhom h1).trans (h2.trans <|
      (congrArg (fun x ↦ (TopCat.Presheaf.restrictOpen (F :=
        (rationalUnitSheaf X).presheaf) (x) (U i ⊓ U j) (hk))) (hu k)).trans
      ((restrictOpen_rationalUnit_add hk (f k) (-f' k)).trans
        (congrArg₂ (· + ·) rfl (restrictOpen_rationalUnit_neg hk (f' k)))))
  refine (toRationalUnitSheaf_transitionCocycle_apply hf i j).trans (Eq.trans ?_ (Eq.symm <|
    (AddMonoidHom.map_add hhom _ _).trans <| congrArg₂ (· + ·)
      ((AddMonoidHom.map_add hhom _ _).trans <|
        congrArg₂ (· + ·) (hu_res i inf_le_left)
          ((AddMonoidHom.map_neg hhom _).trans (congrArg Neg.neg (hu_res j inf_le_right))))
      (toRationalUnitSheaf_transitionCocycle_apply hf' i j)))
  abel

/-- Any two equation families representing the same Cartier divisor `D` on `U` yield cohomologous
transition `1`-cocycles. -/
theorem isUnitCohomologous_transitionCocycle (hf : HasCoverEquations D U f)
    (hf' : HasCoverEquations D U f') :
    IsUnitCohomologous U (transitionCocycle D U f hf) (transitionCocycle D U f' hf') := by
  obtain ⟨u, hu, -⟩ := existsUnique_unit_of_hasCoverEquations hf hf'
  rw [isUnitCohomologous_iff_div_mem_range, transitionCocycle_eq_unitCoboundaryHom_mul hf hf' hu,
    mul_div_cancel_right]
  exact ⟨u, rfl⟩

end CocycleOps
/-- The cover-level multiplicative Čech class `δ_U(D) ∈ Ȟ¹_mult(U, 𝒪_X^×)` associated to a
Cartier divisor `D` represented by `f` on `U`. -/
noncomputable def coverCechClass (D : CartierDivisor X) (U : ι →
    X.Opens) (f : (∀ i : ι, Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ)))
    (hf : HasCoverEquations D U f) : CoverUnitCechH1 U :=
  QuotientGroup.mk (transitionCocycle D U f hf)

/-- Definitional equation for `coverCechClass` as a quotient-group class. -/
theorem coverCechClass_def (D : CartierDivisor X) (U : ι →
    X.Opens) (f : (∀ i : ι, Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ)))
    (hf : HasCoverEquations D U f) :
    coverCechClass D U f hf = QuotientGroup.mk (transitionCocycle D U f hf) := by rfl

section CoverCechClassAPI

variable {U : ι →
  X.Opens} {D E : CartierDivisor X} {f f' : (∀ i : ι,
    Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ))}

/-- Well-definedness of `coverCechClass`: any two equation families representing `D` on `U` define
the same class in `CoverUnitCechH1 U`. -/
theorem coverCechClass_eq (hf : HasCoverEquations D U f) (hf' : HasCoverEquations D U f') :
    coverCechClass D U f hf = coverCechClass D U f' hf' :=
  CoverUnitCechH1.mk_eq_mk_iff.mpr (isUnitCohomologous_transitionCocycle hf hf')

/-- The cover Čech class of `0` with respect to zero equations is `1`. -/
@[simp] theorem coverCechClass_zero (U : ι → X.Opens) :
    coverCechClass (0 : CartierDivisor X) U 0 (hasCoverEquations_zero U) = 1 := by
  rw [coverCechClass_def, transitionCocycle_zero, QuotientGroup.mk_one]

/-- `coverCechClass` maps sums of divisors and equation families to products. -/
@[simp] theorem coverCechClass_add (hf : HasCoverEquations D U f)
    (hf' : HasCoverEquations E U f') :
    coverCechClass (D + E) U (f + f') (hf.add hf') =
      coverCechClass D U f hf * coverCechClass E U f' hf' := by
  rw [coverCechClass_def, coverCechClass_def, coverCechClass_def, transitionCocycle_add,
    QuotientGroup.mk_mul]

/-- `coverCechClass` maps negated divisors and equation families to inverses. -/
@[simp] theorem coverCechClass_neg (hf : HasCoverEquations D U f) :
    coverCechClass (-D) U (-f) hf.neg = (coverCechClass D U f hf)⁻¹ := by
  rw [coverCechClass_def, coverCechClass_def, transitionCocycle_neg, QuotientGroup.mk_inv]

/-- `coverCechClass` maps differences of divisors and equation families to quotients. -/
@[simp] theorem coverCechClass_sub (hf : HasCoverEquations D U f)
    (hf' : HasCoverEquations E U f') :
    coverCechClass (D - E) U (f - f') (hf.sub hf') =
      coverCechClass D U f hf / coverCechClass E U f' hf' := by
  rw [coverCechClass_def, coverCechClass_def, coverCechClass_def, transitionCocycle_sub,
    QuotientGroup.mk_div]

end CoverCechClassAPI
end TransitionCocycle

/-! ### Glued invertible sheaf comparison and global Čech connecting homomorphism -/

section GluedComparison

private lemma subsingleton_sections_of_not_nonempty {X : Scheme.{u}} {W : X.Opens}
    (hW : ¬ Nonempty W) : Subsingleton Γ(X, W) :=
  CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty
    (SetLike.ext' (Set.not_nonempty_iff_eq_empty.mp fun ⟨x, hx⟩ ↦ hW ⟨⟨x, hx⟩⟩)))

private lemma nonempty_of_le {X : Scheme.{u}} {A B : X.Opens} [hA : Nonempty A] (h : A ≤ B) :
    Nonempty B := ⟨⟨(Classical.choice hA).1, h (Classical.choice hA).2⟩⟩

variable {X : Scheme.{u}} [IsIntegral X] {ι : Type u}

private lemma eq_of_germToFunctionField_eq {W : X.Opens} {a b : Γ(X, W)}
    (h : ∀ [Nonempty W], X.germToFunctionField W a = X.germToFunctionField W b) : a = b := by
  by_cases hW : Nonempty W
  · let _ := hW; exact X.germToFunctionField_injective W h
  · exact @Subsingleton.elim _ (subsingleton_sections_of_not_nonempty hW) a b

private lemma germToFunctionField_res {V W : X.Opens} [Nonempty V] [Nonempty W] (h : W ≤ V)
    (r : Γ(X, V)) :
    X.germToFunctionField W (X.presheaf.map (homOfLE h).op r) = X.germToFunctionField V r := by
  rw [← rationalFunctionsEquiv_toRationalFunctions_app, toRationalFunctions_app_map,
    rationalFunctionsEquiv_map, rationalFunctionsEquiv_toRationalFunctions_app]

private noncomputable def localCoord (D : CartierDivisor X) (U : ι →
    X.Opens) (f : (∀ i : ι, Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ)))
    (hf : HasCoverEquations D U f) (V : X.Opens) (q : Γ(D.sheaf, V)) (i : ι) : Γ(X, V ⊓ U i) := by
  classical
  exact if hW : Nonempty (V ⊓ U i : X.Opens) then
    let _ : Nonempty (V ⊓ U i : X.Opens) := hW
    let _ : Nonempty (U i) := nonempty_of_le (inf_le_right : V ⊓ U i ≤ U i)
    have hfi : rationalUnitClass X (U i)
        (Additive.ofMul (Additive.toMul (rationalUnitSectionsEquiv X (U i) (f i)))) = D |_ (U i) :=
      by rw [rationalUnitClass_apply, ofMul_toMul, AddEquiv.symm_apply_apply]; exact hf i
    ((mem_sections_iff_of_rationalUnitClass_eq (inf_le_right : V ⊓ U i ≤ U i) hfi).mp
      (sheafι_app_mem D (V ⊓ U i)
        (D.sheaf.presheaf.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op q))).choose
  else 0

private lemma germToFunctionField_localCoord {D : CartierDivisor X} {U : ι → X.Opens}
    {f : (∀ i : ι,
      Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ))}
        (hf : HasCoverEquations D U f) (V : X.Opens) (q : Γ(D.sheaf, V)) (i : ι)
    [Nonempty V] [Nonempty (U i)] [hW : Nonempty (V ⊓ U i : X.Opens)] :
    X.germToFunctionField (V ⊓ U i) (localCoord D U f hf V q i) =
      ((Additive.toMul (rationalUnitSectionsEquiv X (U i) (f i)) : X.functionFieldˣ) :
        X.functionField) * rationalFunctionsEquiv V (Scheme.Modules.Hom.app D.sheafι V q) := by
  have hfi : rationalUnitClass X (U i)
      (Additive.ofMul (Additive.toMul (rationalUnitSectionsEquiv X (U i) (f i)))) = D |_ (U i) :=
    by rw [rationalUnitClass_apply, ofMul_toMul, AddEquiv.symm_apply_apply]; exact hf i
  have hchoose := ((mem_sections_iff_of_rationalUnitClass_eq (inf_le_right : V ⊓ U i ≤ U i) hfi).mp
    (sheafι_app_mem D (V ⊓ U i)
      (D.sheaf.presheaf.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op q))).choose_spec
  have hnat : Scheme.Modules.Hom.app D.sheafι (V ⊓ U i)
      (D.sheaf.presheaf.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op q) =
      (rationalFunctions X).presheaf.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op
        (Scheme.Modules.Hom.app D.sheafι V q) :=
    D.sheafι.mapPresheaf.naturality_apply (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op q
  simp only [localCoord, dite_eq_left hW]
  exact hchoose.trans (by rw [hnat, rationalFunctionsEquiv_map])

private lemma localCoord_map {D : CartierDivisor X} {U : ι →
    X.Opens} {f : (∀ i : ι, Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ))}
    (hf : HasCoverEquations D U f) {V W : X.Opens} (φ : W ⟶ V) (s : Γ(D.sheaf, V)) (i : ι) :
    localCoord D U f hf W (D.sheaf.presheaf.map φ.op s) i =
      X.presheaf.map (homOfLE (inf_le_inf_right (U i) φ.le)).op (localCoord D U f hf V s i) := by
  refine eq_of_germToFunctionField_eq ?_; intro
  let _ : Nonempty W := nonempty_of_le (inf_le_left : W ⊓ U i ≤ W)
  let _ : Nonempty (U i) := nonempty_of_le (inf_le_right : W ⊓ U i ≤ U i)
  let _ : Nonempty V := nonempty_of_le φ.le
  let _ : Nonempty (V ⊓ U i : X.Opens) := nonempty_of_le (inf_le_inf_right (U i) φ.le)
  have hnat : Scheme.Modules.Hom.app D.sheafι W (D.sheaf.presheaf.map φ.op s) =
      (rationalFunctions X).presheaf.map φ.op (Scheme.Modules.Hom.app D.sheafι V s) :=
    D.sheafι.mapPresheaf.naturality_apply φ.op s
  rw [germToFunctionField_res, germToFunctionField_localCoord, germToFunctionField_localCoord,
    hnat, rationalFunctionsEquiv_map]

/-- Morphism of `𝒪_X`-modules `𝒪_X(D) ⟶ 𝓛_{g(D, f)}` multiplying a rational section of `𝒪_X(D)`
over `V` by `f i` on each `V ⊓ U i`. -/
noncomputable def sheafToGluedModule (D : CartierDivisor X) (U : ι →
    X.Opens) (f : (∀ i : ι, Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ)))
    (hf : HasCoverEquations D U f) :
    D.sheaf ⟶ gluedModuleOfCocycle U (transitionCocycle D U f hf) :=
  liftToGluedModule U (transitionCocycle D U f hf) (localCoord D U f hf)
    (fun V s t i ↦ by
      refine eq_of_germToFunctionField_eq ?_; intro
      let _ : Nonempty V := nonempty_of_le (inf_le_left : V ⊓ U i ≤ V)
      let _ : Nonempty (U i) := nonempty_of_le (inf_le_right : V ⊓ U i ≤ U i)
      rw [map_add, germToFunctionField_localCoord, germToFunctionField_localCoord,
        germToFunctionField_localCoord, map_add, map_add, mul_add])
    (fun V r s i ↦ by
      refine eq_of_germToFunctionField_eq ?_; intro
      let _ : Nonempty V := nonempty_of_le (inf_le_left : V ⊓ U i ≤ V)
      let _ : Nonempty (U i) := nonempty_of_le (inf_le_right : V ⊓ U i ≤ U i)
      rw [map_mul, germToFunctionField_res, germToFunctionField_localCoord,
        germToFunctionField_localCoord, Scheme.Modules.Hom.app_smul, map_smul, Algebra.smul_def,
        RingHom.algebraMap_toAlgebra, mul_left_comm])
    (localCoord_map hf)
    (fun V s ↦ (isCocycleSectionTuple_iff U (transitionCocycle D U f hf)).mpr fun i j ↦ by
      refine eq_of_germToFunctionField_eq ?_; intro
      let _ : Nonempty (V ⊓ U i : X.Opens) := nonempty_of_le (inf_le_left : (V ⊓ U i) ⊓ U j ≤ _)
      let _ : Nonempty (V ⊓ U j : X.Opens) :=
        nonempty_of_le (inf_le_inf_right (U j) inf_le_left : (V ⊓ U i) ⊓ U j ≤ _)
      let _ : Nonempty (U i ⊓ U j : X.Opens) :=
        nonempty_of_le (inf_le_inf inf_le_right le_rfl : (V ⊓ U i) ⊓ U j ≤ _)
      let _ : Nonempty V := nonempty_of_le (inf_le_left : V ⊓ U i ≤ V)
      let _ : Nonempty (U i) := nonempty_of_le (inf_le_right : V ⊓ U i ≤ U i)
      let _ : Nonempty (U j) := nonempty_of_le (inf_le_right : V ⊓ U j ≤ U j)
      rw [map_mul, germToFunctionField_res (inf_le_left : (V ⊓ U i) ⊓ U j ≤ V ⊓ U i),
        germToFunctionField_res (inf_le_inf_right (U j) inf_le_left : (V ⊓ U i) ⊓ U j ≤ V ⊓ U j),
        germToFunctionField_localCoord, germToFunctionField_localCoord]
      have htrans := congrArg Units.val (regularUnitToFunctionField_transitionCocycle_mul hf
        (W := (V ⊓ U i) ⊓ U j) (inf_le_inf inf_le_right le_rfl))
      rw [Units.val_mul, regularUnitToFunctionField_apply, Units.coe_map,
        Scheme.resUnits_coe] at htrans
      change _ = X.germToFunctionField ((V ⊓ U i) ⊓ U j) _ * (_ * _)
      rw [← mul_assoc]; exact congrArg (· * _) htrans.symm)

/-- Over any nonempty intersection `V ⊓ U i`, `sheafToGluedModule` evaluates in `X.functionField`
as multiplication of the rational section of `𝒪_X(D)` by `f i`. -/
theorem germToFunctionField_gluedSectionVal_sheafToGluedModule_app {D : CartierDivisor X}
    {U : ι → X.Opens} {f : (∀ i : ι,
      Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ))}
        (hf : HasCoverEquations D U f) (V : X.Opens)
    (q : Γ(D.sheaf, V)) (i : ι) [Nonempty V] [Nonempty (U i)] [Nonempty (V ⊓ U i : X.Opens)] :
    X.germToFunctionField (V ⊓ U i)
        (gluedSectionVal U ((sheafToGluedModule D U f hf).app V q) i) =
      ((Additive.toMul (rationalUnitSectionsEquiv X (U i) (f i)) : X.functionFieldˣ) :
        X.functionField) * rationalFunctionsEquiv V (Scheme.Modules.Hom.app D.sheafι V q) :=
  (congrArg (X.germToFunctionField (V ⊓ U i))
    (gluedSectionVal_liftToGluedModule_app U _ _ _ _ (localCoord_map hf) _ V q i)).trans
    (germToFunctionField_localCoord hf V q i)

/-- When `U : ι → X.Opens` covers `X`, `sheafToGluedModule D U f hf` is an isomorphism of
`𝒪_X`-modules. -/
theorem isIso_sheafToGluedModule {D : CartierDivisor X} {U : ι → X.Opens} (hU : IsOpenCover U)
    {f : (∀ i : ι,
      Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ))}
        (hf : HasCoverEquations D U f) : IsIso (sheafToGluedModule D U f hf) := by
  have := D.isInvertible_sheaf
  refine Scheme.Modules.isIso_of_forall_exists_bijective_smul (sheafToGluedModule D U f hf) fun x ↦
    ?_
  obtain ⟨k, hxk⟩ := hU.exists_mem x
  let _ : Nonempty (U k) := ⟨⟨x, hxk⟩⟩
  let fk : X.functionFieldˣ := Additive.toMul (rationalUnitSectionsEquiv X (U k) (f k))
  have hfk : rationalUnitClass X (U k) (Additive.ofMul fk) = D |_ (U k) := by
    rw [rationalUnitClass_apply, ofMul_toMul, AddEquiv.symm_apply_apply]; exact hf k
  have hmem : (rationalFunctionsEquiv (U k)).symm ((fk⁻¹ : X.functionFieldˣ) : X.functionField) ∈
      D.sections (U k) := (mem_sections_iff_of_rationalUnitClass_eq le_rfl hfk).mpr ⟨1, by simp⟩
  let sk : Γ(D.sheaf, U k) := sectionMk _ hmem
  refine ⟨U k, hxk, sk, fun W φ ↦ ?_⟩
  have hsk : (sheafToGluedModule D U f hf).app (U k) sk =
      gluedBasisSection U (transitionCocycle D U f hf) k := by
    refine gluedSection_ext U fun i ↦ by
      refine eq_of_germToFunctionField_eq ?_; intro
      let _ : Nonempty (U i) := nonempty_of_le (inf_le_right : U k ⊓ U i ≤ U i)
      rw [germToFunctionField_gluedSectionVal_sheafToGluedModule_app hf (U k) sk i,
        gluedSectionVal_gluedBasisSection, sheafι_app_sectionMk, LinearEquiv.apply_symm_apply]
      have hu := congrArg Units.val (mul_inv_eq_iff_eq_mul.mpr
        (regularUnitToFunctionField_transitionCocycle_mul hf
          (W := U k ⊓ U i) (le_of_eq (inf_comm (U k) (U i)))).symm :
        Additive.toMul (rationalUnitSectionsEquiv X (U i) (f i)) * fk⁻¹ = _)
      rw [Units.val_mul, regularUnitToFunctionField_apply, Units.coe_map] at hu; exact hu
  rw [hsk]; exact bijective_smul_gluedBasisSection U (transitionCocycle D U f hf) k W φ

/-- Canonical isomorphism `gluedModuleOfCocycle U (transitionCocycle D U f hf) ≅ D.sheaf` on an
open cover `U` carrying representing equations `f` of `D`. -/
noncomputable def gluedModuleIsoSheaf (D : CartierDivisor X) (U : ι → X.Opens) (hU : IsOpenCover U)
    (f : (∀ i : ι,
      Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ)))
        (hf : HasCoverEquations D U f) :
    gluedModuleOfCocycle U (transitionCocycle D U f hf) ≅ D.sheaf :=
  have := isIso_sheafToGluedModule hU hf; (asIso (sheafToGluedModule D U f hf)).symm

/-- The inverse of `gluedModuleIsoSheaf` is `sheafToGluedModule`. -/
@[simp, grind =] theorem gluedModuleIsoSheaf_inv {D : CartierDivisor X} {U : ι → X.Opens}
    (hU : IsOpenCover U) {f : (∀ i : ι,
      Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ))}
        (hf : HasCoverEquations D U f) :
    (gluedModuleIsoSheaf D U hU f hf).inv = sheafToGluedModule D U f hf := by rfl

/-- Bundled isomorphism of invertible sheaves
`gluedInvertibleSheaf U hU (transitionCocycle D U f hf) ≅ D.toInvertibleSheaf`. -/
noncomputable def gluedInvertibleSheafIso (D : CartierDivisor X) (U : ι → X.Opens)
    (hU : IsOpenCover U) (f : (∀ i : ι,
      Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ)))
        (hf : HasCoverEquations D U f) :
    gluedInvertibleSheaf U hU (transitionCocycle D U f hf) ≅ D.toInvertibleSheaf :=
  ObjectProperty.isoMk _ (gluedModuleIsoSheaf D U hU f hf ≪≫ eqToIso D.toInvertibleSheaf_obj.symm)

/-- Under `coverUnitCechH1ToPic U hU`, `coverCechClass D U f hf` maps to `D.toLineBundleClass`. -/
@[simp, grind =] theorem coverUnitCechH1ToPic_coverCechClass {D : CartierDivisor X}
    {U : ι → X.Opens} (hU : IsOpenCover U) {f : (∀ i : ι,
      Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ))}
        (hf : HasCoverEquations D U f) :
    coverUnitCechH1ToPic U hU (coverCechClass D U f hf) = D.toLineBundleClass := by
  rw [coverCechClass_def, coverUnitCechH1ToPic_mk]
  exact (toLineBundleClass_eq_mk_iff.mpr ⟨(gluedModuleIsoSheaf D U hU f hf).symm⟩).symm

end GluedComparison
section GlobalCohomology

variable (X : Scheme.{u}) [IsIntegral X]

/-- The global Čech connecting homomorphism `δ : CaDiv(X) →+ Ȟ¹(X, 𝒪_X^×)` from Cartier divisors on
an integral scheme `X` to first Čech cohomology of the regular-unit sheaf `𝒪_X^×`. -/
noncomputable def toCechCohomologyOne :
    CartierDivisor X →+
      ((TauCeti.Topology.cechCohomology X.toTopCat AddCommGrpCat.{u} 1).obj
        X.additiveUnitSheaf.obj : Type u) :=
  (cechCohomologyOneUnitsAddEquivPic X).symm.toAddMonoidHom.comp toLineBundleClassHom

/-- Definitional equation for `toCechCohomologyOne`. -/
theorem toCechCohomologyOne_def : toCechCohomologyOne X =
    (cechCohomologyOneUnitsAddEquivPic X).symm.toAddMonoidHom.comp toLineBundleClassHom := by rfl

/-- Evaluates `toCechCohomologyOne X D` via `(cechCohomologyOneUnitsAddEquivPic X).symm`. -/
theorem toCechCohomologyOne_eq_symm_toLineBundleClass (D : CartierDivisor X) :
    toCechCohomologyOne X D =
      (cechCohomologyOneUnitsAddEquivPic X).symm (Additive.ofMul D.toLineBundleClass) := by
  rw [toCechCohomologyOne_def, AddMonoidHom.comp_apply, toLineBundleClassHom_apply]; rfl

/-- Composing `toCechCohomologyOne X` with `cechCohomologyOneUnitsAddEquivPic X` recovers
`D ↦ [𝒪_X(D)]`. -/
@[simp, grind =] theorem cechCohomologyOneUnitsAddEquivPic_toCechCohomologyOne
    (D : CartierDivisor X) : cechCohomologyOneUnitsAddEquivPic X (toCechCohomologyOne X D) =
      Additive.ofMul D.toLineBundleClass := by
  rw [toCechCohomologyOne_eq_symm_toLineBundleClass, AddEquiv.apply_symm_apply]

/-- Cover-evaluation formula for `toCechCohomologyOne X` on any `u`-small open cover `U` of `X`
carrying local equations `f` of `D`. -/
theorem toCechCohomologyOne_eq_toCechCohomology {ι : Type u} (U : ι → X.Opens)
    (hU : IsOpenCover U) (D : CartierDivisor X) (f : (∀ i : ι,
      Additive (((rationalFunctionsRing X).presheaf.obj (op (U i)))ˣ)))
    (hf : HasCoverEquations D U f) :
    toCechCohomologyOne X D =
      ((TauCeti.Topology.toCechCohomology (X := X.toTopCat) AddCommGrpCat.{u} 1 U hU).app
        X.additiveUnitSheaf.obj).hom
        ((homologyOneCechUnitsAddEquiv U).symm
          (Additive.ofMul (coverCechClass D U f hf))) := by
  apply (cechCohomologyOneUnitsAddEquivPic X).injective
  rw [cechCohomologyOneUnitsAddEquivPic_toCechCohomologyOne,
    cechCohomologyOneUnitsAddEquivPic_toCechCohomology, AddEquiv.apply_symm_apply, toMul_ofMul,
    coverUnitCechH1ToPic_coverCechClass]

/-- Point-cover evaluation formula for `toCechCohomologyOne X` on any point-neighborhood open cover
`V` carrying local equations `f` of `D`. -/
theorem toCechCohomologyOne_eq_cechCohomologyι (V : TauCeti.Topology.PointOpenCover X)
    (D : CartierDivisor X) (f : (∀ i : X,
      Additive (((rationalFunctionsRing X).presheaf.obj (op (V.opens i)))ˣ)))
        (hf : HasCoverEquations D V.opens f) :
    toCechCohomologyOne X D =
      ((cechCohomologyι (TauCeti.Topology.PointOpenCover.toFormalCoproduct (X := X.toTopCat))
        (fun _ _ h ↦ h) 1 V).app X.additiveUnitSheaf.obj).hom
        ((homologyOneCechUnitsAddEquiv V.opens).symm
          (Additive.ofMul (coverCechClass D V.opens f hf))) := by
  rw [toCechCohomologyOne_eq_toCechCohomology X V.opens V.isOpenCover D f hf,
    TauCeti.Topology.toCechCohomology_opens]; rfl

/-- Principal Cartier divisors lie in the kernel of `toCechCohomologyOne X`. -/
@[simp, grind =] theorem toCechCohomologyOne_principalCartierDivisor (f : X.functionFieldˣ) :
    toCechCohomologyOne X (principalCartierDivisor X f) = 0 := by
  apply (cechCohomologyOneUnitsAddEquivPic X).injective
  rw [cechCohomologyOneUnitsAddEquivPic_toCechCohomologyOne,
    toLineBundleClass_principalCartierDivisor, ofMul_one, map_zero]

/-- On every integral scheme `X`, `toCechCohomologyOne X` is surjective onto `Ȟ¹(X, 𝒪_X^×)`. -/
theorem toCechCohomologyOne_surjective : Function.Surjective (toCechCohomologyOne X) := fun z ↦ by
  obtain ⟨D, hD⟩ := toLineBundleClass_surjective
    (Additive.toMul (cechCohomologyOneUnitsAddEquivPic X z))
  exact ⟨D, (cechCohomologyOneUnitsAddEquivPic X).injective <| by
    rw [cechCohomologyOneUnitsAddEquivPic_toCechCohomologyOne, hD, ofMul_toMul]⟩

/-- The kernel of `toCechCohomologyOne X` is `principalSubgroup X`. -/
@[simp, grind =] theorem ker_toCechCohomologyOne :
    (toCechCohomologyOne X).ker = principalSubgroup X := by
  ext D
  rw [AddMonoidHom.mem_ker, ← (cechCohomologyOneUnitsAddEquivPic X).injective.eq_iff,
    cechCohomologyOneUnitsAddEquivPic_toCechCohomologyOne, map_zero, ← ofMul_one,
    Additive.ofMul.injective.eq_iff, toLineBundleClass_eq_one_iff, mem_principalSubgroup]

variable {X} in
/-- A Cartier divisor maps to `0` in `Ȟ¹(X, 𝒪_X^×)` if and only if it is principal. -/
theorem toCechCohomologyOne_eq_zero_iff {D : CartierDivisor X} :
    toCechCohomologyOne X D = 0 ↔ ∃ f : X.functionFieldˣ, principalCartierDivisor X f = D := by
  rw [← AddMonoidHom.mem_ker, ker_toCechCohomologyOne, mem_principalSubgroup]

/-- Canonical additive isomorphism `CaCl(X) ≃+ Ȟ¹(X, 𝒪_X^×)` induced by `toCechCohomologyOne X`. -/
noncomputable def classGroupAddEquivCechCohomologyOne :
    ClassGroup X ≃+
      ((TauCeti.Topology.cechCohomology X.toTopCat AddCommGrpCat.{u} 1).obj
        X.additiveUnitSheaf.obj : Type u) :=
  (classGroupAddEquivLineBundleClass X).trans (cechCohomologyOneUnitsAddEquivPic X).symm

/-- `classGroupAddEquivCechCohomologyOne X` sends `divisorClass D` to `toCechCohomologyOne X D`. -/
@[simp, grind =] theorem classGroupAddEquivCechCohomologyOne_divisorClass (D : CartierDivisor X) :
    classGroupAddEquivCechCohomologyOne X (divisorClass D) = toCechCohomologyOne X D := by
  change (cechCohomologyOneUnitsAddEquivPic X).symm
      (classGroupAddEquivLineBundleClass X (divisorClass D)) = _
  rw [classGroupAddEquivLineBundleClass_divisorClass, toCechCohomologyOne_eq_symm_toLineBundleClass]

/-- Inverse evaluation of `classGroupAddEquivCechCohomologyOne X` on `toCechCohomologyOne X D`. -/
@[simp, grind =] theorem classGroupAddEquivCechCohomologyOne_symm_toCechCohomologyOne
    (D : CartierDivisor X) :
    (classGroupAddEquivCechCohomologyOne X).symm (toCechCohomologyOne X D) = divisorClass D := by
  rw [← classGroupAddEquivCechCohomologyOne_divisorClass, AddEquiv.symm_apply_apply]

end GlobalCohomology

/-! ### Non-vacuity and non-tautology witnesses on `ℙ¹_ℚ` -/

section Witnesses

/-- On the nontrivial integral scheme `projectiveLine ℚ`, there exist a Cartier divisor with
nonzero `toCechCohomologyOne`, a nonzero principal Cartier divisor in `ker (toCechCohomologyOne _)`,
and an open cover carrying both nonzero compatible Cartier equation families and incompatible
rational-unit families. -/
theorem exists_projectiveLine_toCechCohomologyOne_witnesses :
    Nontrivial (projectiveLine ℚ) ∧
      (∃ D : CartierDivisor (projectiveLine ℚ), toCechCohomologyOne (projectiveLine ℚ) D ≠ 0) ∧
      (∃ g : (projectiveLine ℚ).functionFieldˣ, principalCartierDivisor (projectiveLine ℚ) g ≠ 0 ∧
        toCechCohomologyOne (projectiveLine ℚ) (principalCartierDivisor (projectiveLine ℚ) g) = 0) ∧
      (∃ U : Bool → (projectiveLine ℚ).Opens, IsOpenCover U ∧
        (∃ f, f ≠ 0 ∧ IsCartierEquationFamily U f) ∧ (∃ f, ¬ IsCartierEquationFamily U f)) := by
  let P := projectiveLine ℚ
  have _ : Nonempty (⊤ : P.Opens) := ⟨⟨Classical.arbitrary P, trivial⟩⟩
  let a₁ : LineBundleClass P := Additive.toMul ((projectiveLine.picardDegreeEquiv ℚ).symm 1)
  obtain ⟨D, hD⟩ := toLineBundleClass_surjective a₁
  have hD_ne : toCechCohomologyOne P D ≠ 0 := fun h0 ↦ one_ne_zero <| by
    simpa only [Function.comp_apply, cechCohomologyOneUnitsAddEquivPic_toCechCohomologyOne, hD, a₁,
      ofMul_toMul, AddEquiv.apply_symm_apply, map_zero] using
      congrArg (projectiveLine.picardDegreeEquiv ℚ ∘ cechCohomologyOneUnitsAddEquivPic P) h0
  let W₀ : P.Opens := projectiveLine.awayι ℚ 0 ''ᵁ ⊤
  let sX : Γ(P, W₀) := (projectiveLine.chartSectionsEquiv ℚ 0).symm Polynomial.X
  have hsX : P.germToFunctionField W₀ sX ≠ 0 := fun h0 ↦ Polynomial.X_ne_zero (R := ℚ) <| by
    simpa [sX] using congrArg (projectiveLine.chartSectionsEquiv ℚ 0)
      (P.germToFunctionField_injective W₀ (h0.trans (map_zero _).symm))
  let g : P.functionFieldˣ := Units.mk0 (P.germToFunctionField W₀ sX) hsX
  have h_class_ne : rationalUnitClass P ⊤ (Additive.ofMul g) ≠ 0 := fun h0 ↦ by
    obtain ⟨r, hr⟩ := (rationalUnitClass_eq_rationalUnitClass_iff P ⊤ g 1).mp
      (h0.trans (map_zero _).symm)
    have hrW : P.germToFunctionField W₀ (P.presheaf.map (homOfLE le_top).op (r : Γ(P, ⊤))) =
        P.germToFunctionField W₀ sX := by
      rw [← rationalFunctionsEquiv_toRationalFunctions_app, toRationalFunctions_app_map,
        rationalFunctionsEquiv_map, rationalFunctionsEquiv_toRationalFunctions_app]
      simpa [g] using congrArg Units.val hr
    have hu : IsUnit sX := P.germToFunctionField_injective W₀ hrW ▸
      (r.isUnit.map (P.presheaf.map (homOfLE le_top).op).hom)
    exact Polynomial.not_isUnit_X
      (by simpa [sX] using hu.map (projectiveLine.chartSectionsEquiv ℚ 0).toRingHom)
  have hg_ne : principalCartierDivisor P g ≠ 0 := fun hg ↦ h_class_ne <| by
    rw [← principalCartierDivisor_restrict P g ⊤, hg]
    simp only [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict, map_zero]
  obtain ⟨y⟩ : Nonempty (Spec (.of (Polynomial ℚ))) := inferInstanceAs (Nonempty (PrimeSpectrum _))
  have hNontriv : Nontrivial P := ⟨⟨projectiveLine.polynomialChartι ℚ 0 y,
    projectiveLine.infinity ℚ,
    fun hp ↦ projectiveLine.infinity_notMem_range_polynomialChartι ℚ ⟨y, hp⟩⟩⟩
  let U : Bool → P.Opens := fun _ ↦ ⊤
  have hU : IsOpenCover U :=
    IsOpenCover.mk (top_unique fun _ _ ↦ Opens.mem_iSup.mpr ⟨true, trivial⟩)
  let gTop := (rationalUnitSectionsEquiv P ⊤).symm (Additive.ofMul g)
  have hgTop : ((toCartierDivisorSheaf P).hom.app (op (⊤ : P.Opens))).hom gTop =
      rationalUnitClass P ⊤ (Additive.ofMul g) := (rationalUnitClass_apply P ⊤ _).symm
  let f₁ : (∀ i : Bool, Additive (((rationalFunctionsRing P).presheaf.obj (op (U i)))ˣ)) :=
    fun _ ↦ gTop
  have hf₁_fam : IsCartierEquationFamily U f₁ := HasCoverEquations.isCartierEquationFamily
    ((hasFunctionFieldEquations_iff_hasCoverEquations U).mp
      (hasFunctionFieldEquations_principalCartierDivisor U g))
  have hf₁_ne : f₁ ≠ 0 := fun h0 ↦ h_class_ne <| hgTop.symm.trans <|
    (congrArg _ (congrFun h0 true)).trans
      (AddMonoidHom.map_zero ((toCartierDivisorSheaf P).hom.app (op (⊤ : P.Opens))).hom)
  let f₂ : (∀ i : Bool, Additive (((rationalFunctionsRing P).presheaf.obj (op (U i)))ˣ)) :=
    fun b ↦ if b then gTop else 0
  have hf₂_not : ¬ IsCartierEquationFamily U f₂ := fun hf₂ ↦ h_class_ne <| hgTop.symm.trans <|
    ((ofEquationFamily_restrict U hU f₂ hf₂ true).symm.trans
      (ofEquationFamily_restrict U hU f₂ hf₂ false)).trans
      (AddMonoidHom.map_zero ((toCartierDivisorSheaf P).hom.app (op (⊤ : P.Opens))).hom)
  exact ⟨hNontriv, ⟨D, hD_ne⟩, ⟨g, hg_ne, toCechCohomologyOne_principalCartierDivisor P g⟩,
    ⟨U, hU, ⟨f₁, hf₁_ne, hf₁_fam⟩, ⟨f₂, hf₂_not⟩⟩⟩

end Witnesses
end CartierDivisor
end AlgebraicGeometry.Scheme
