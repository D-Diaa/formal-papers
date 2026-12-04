module

public import PaperLib.AlgebraicGeometry.Motives.SmProj
public import PaperLib.AlgebraicGeometry.Motives.ProjectiveChowMotive.BraidedKaroubi

/-!
# Grothendieck's Category of Rational Chow Motives over a Field

Let $k$ be a field. Working under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), this module constructs Grothendieck's contravariant category of pure rational Chow
motives over `AlgebraicGeometry.SmProj k` **parameterized by** an abstract rational Chow
correspondence ring `R : PaperLib.AlgebraicGeometry.ChowCorrespondenceRing k` on
`PaperLib.AlgebraicGeometry.HigherChow.rationalChowGroup`:

1. **Twisted smooth projective generators and correspondence modules**:
   `PaperLib.AlgebraicGeometry.TwistedSmProj k` pairs `X : AlgebraicGeometry.SmProj k` with an
   integer Tate shift `m : ℤ`, with degree-zero rational correspondence module `A.Corr B` given by
   `rationalChowGroup (A.variety.prod B.variety).scheme (B.variety.dim + A.twist - B.twist)`,
   unit `(Spec k, 0)`, product `(X ×_k Y, m + n)`, and dual `(X, X.dim - m)`.
2. **Fulton's correspondence algebra and the category `ChowMotivesOf R`**:
   `PaperLib.AlgebraicGeometry.ChowCorrAlgebra k` and
   `PaperLib.AlgebraicGeometry.ChowCorrespondenceRing k` package equational correspondence
   composition, exterior product, symmetric monoidal coherence, diagonal rigidity, contravariant
   graph functoriality, and unit/self-braiding normalizations on `TwistedSmProj k`. Endowing
   `PaperLib.AlgebraicGeometry.ChowPreMotive R` with `Category`, `Preadditive`, `Linear ℚ`,
   `MonoidalCategory`, `MonoidalPreadditive`, `MonoidalLinear ℚ`, `BraidedCategory`,
   `SymmetricCategory`, and `RigidCategory`, its additive Karoubi completion
   `PaperLib.AlgebraicGeometry.ChowMotivesOf R := Karoubi (Mat_ (ChowPreMotive R))` inherits a
   complete `ℚ`-linear idempotent-complete finite-biproduct symmetric monoidal rigid spherical
   structure. The geometric pinning predicate `IsFultonCorrespondenceRing k R` and canonical
   geometric instantiation `PaperLib.AlgebraicGeometry.fultonCorrespondenceRing k` are provided in
   `PaperLib.AlgebraicGeometry.Motives.ChowPillars`.
3. **Contravariant motive functor, Tate bundle, Poincaré duality, and Chow cycle equivalence**:
   constructs `chowMotiveFunctorOf R : (AlgebraicGeometry.SmProj k)ᵒᵖ ⥤ ChowMotivesOf R` (object
   shorthand `motiveOf R X`), `tateLineBundleOf R`, `motiveChowCycleLinearEquiv R X r` identifying
   `((tateLineBundleOf R).line (-r) ⟶ motiveOf R X) ≃ₗ[ℚ] rationalChowGroup X.scheme (X.dim - r)`,
   `endTensorUnitRingEquiv R : End (𝟙_ (ChowMotivesOf R)) ≃+* ℚ`, `IsEvenLineObject` on Tate lines,
   vanishing of `negligibleIdeal` between all Tate lines, and `motivePoincareDualityIso R X`.
4. **Base-case and sharpness theorems (parameterized over `R`)**:
   proves for any `R : ChowCorrespondenceRing k` under standard Lean axioms that
   `motiveOf R (SmProj.spec k)` is nonzero, of abelian type, and Kimura finite-dimensional, that
   every nonempty integral `X : SmProj k` has nontrivial codimension-0 motivic Chow group and
   nonzero Chow motive, and that `symmetrizer (motiveOf R (SmProj.spec k)) m` never lies in
   `negligibleIdeal` (`¬ IsOddlyFiniteDim (motiveOf R (SmProj.spec k))`).

## Main declarations

- `PaperLib.AlgebraicGeometry.isEvenLineObject_map`,
  `PaperLib.AlgebraicGeometry.SmProj.instSubsingletonHomSpec`,
  `PaperLib.AlgebraicGeometry.SmProj.prodCommIso_spec_hom`
- `PaperLib.AlgebraicGeometry.TwistedSmProj`,
  `PaperLib.AlgebraicGeometry.TwistedSmProj.Corr`,
  `PaperLib.AlgebraicGeometry.ChowCorrAlgebra`,
  `PaperLib.AlgebraicGeometry.ChowCorrIso`,
  `PaperLib.AlgebraicGeometry.ChowCorrespondenceRing`
- `PaperLib.AlgebraicGeometry.ChowPreMotive`,
  `PaperLib.AlgebraicGeometry.ChowMotivesOf`,
  `PaperLib.AlgebraicGeometry.embedPre`,
  `PaperLib.AlgebraicGeometry.embedPreHomLinearEquiv`,
  `PaperLib.AlgebraicGeometry.chowMotiveFunctorOf`,
  `PaperLib.AlgebraicGeometry.motiveOf`,
  `PaperLib.AlgebraicGeometry.motiveSpecIso`,
  `PaperLib.AlgebraicGeometry.motiveProdIso`,
  `PaperLib.AlgebraicGeometry.tateLineBundleOf`,
  `PaperLib.AlgebraicGeometry.curveChowMotivesOf`
- `PaperLib.AlgebraicGeometry.motiveChowCycleLinearEquiv`,
  `PaperLib.AlgebraicGeometry.endTensorUnitRingEquiv`,
  `PaperLib.AlgebraicGeometry.instIsReducedEndTensorUnit`,
  `PaperLib.AlgebraicGeometry.subsingleton_tateLine_hom_of_ne`,
  `PaperLib.AlgebraicGeometry.negligibleIdeal_hom_tateLine_eq_bot`,
  `PaperLib.AlgebraicGeometry.isEvenLineObject_tateLine_one`,
  `PaperLib.AlgebraicGeometry.motivePoincareDualityIso`
- `PaperLib.AlgebraicGeometry.not_isZero_motiveOf`,
  `PaperLib.AlgebraicGeometry.isAbelianTypeMotive_motiveOf_spec`,
  `PaperLib.AlgebraicGeometry.not_symmetrizer_mem_negligibleIdeal_motiveOf_spec`,
  `PaperLib.AlgebraicGeometry.not_isOddlyFiniteDim_motiveOf_spec`
-/

public section

open scoped TensorProduct ZeroObject
open scoped PaperLib.CategoryTheory.Idempotents PaperLib.CategoryTheory.Idempotents.Karoubi
open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents MonoidalCategory
open BraidedCategory ExactPairing
open AlgebraicGeometry PaperLib.AlgebraicGeometry.HigherChow

namespace PaperLib.AlgebraicGeometry

universe u

/-! ### 1. Even-Line Functoriality and `Spec k` Terminality Helpers -/

/-- Braided strong monoidal functors preserve `TauCeti.IsEvenLineObject`. -/
theorem isEvenLineObject_map {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [SymmetricCategory C] [MonoidalCategory D] [SymmetricCategory D]
    (F : C ⥤ D) [F.Braided] {L : C} (hL : TauCeti.IsEvenLineObject L) :
    TauCeti.IsEvenLineObject (F.obj L) := by
  rw [TauCeti.isEvenLineObject_iff] at hL ⊢
  have hb := Functor.Braided.braided (F := F) L L
  rw [hL, F.map_id, Category.comp_id] at hb
  exact (cancel_mono (Functor.Monoidal.μIso F L L).hom).mp
    (hb.symm.trans (Category.id_comp _).symm)

section SmProjSpec

/-- `AlgebraicGeometry.SmProj.spec k` is terminal in `AlgebraicGeometry.SmProj k`: any two
`k`-morphisms `Z ⟶ AlgebraicGeometry.SmProj.spec k` coincide. -/
instance SmProj.instSubsingletonHomSpec {k : Type u} [Field k]
    (Z : AlgebraicGeometry.SmProj k) :
    Subsingleton (Z ⟶ AlgebraicGeometry.SmProj.spec k) :=
  ⟨fun f g ↦ AlgebraicGeometry.SmProj.Hom.ext <| by
    have hf : f.hom = (Z.scheme ↘ Spec (.of k)) :=
      (Category.comp_id f.hom).symm.trans (comp_over f.hom (Spec (.of k)))
    have hg : g.hom = (Z.scheme ↘ Spec (.of k)) :=
      (Category.comp_id g.hom).symm.trans (comp_over g.hom (Spec (.of k)))
    exact hf.trans hg.symm⟩

/-- On `(AlgebraicGeometry.SmProj.spec k).prod (AlgebraicGeometry.SmProj.spec k)`, the swap
morphism `(prodCommIso _ _).hom` equals the identity morphism. -/
@[simp]
theorem SmProj.prodCommIso_spec_hom (k : Type u) [Field k] :
    (AlgebraicGeometry.SmProj.prodCommIso
      (AlgebraicGeometry.SmProj.spec k) (AlgebraicGeometry.SmProj.spec k)).hom =
      𝟙 ((AlgebraicGeometry.SmProj.spec k).prod (AlgebraicGeometry.SmProj.spec k)) :=
  AlgebraicGeometry.SmProj.hom_ext_prod (Subsingleton.elim _ _) (Subsingleton.elim _ _)

end SmProjSpec

/-! ### 2. Twisted Smooth Projective Generators and Fulton's Correspondence Ring -/

/-- A generating object `(X, m)` of Grothendieck's correspondence category over `k`, pairing a
smooth projective `k`-scheme `variety : AlgebraicGeometry.SmProj k` with an integer Tate shift
`twist : ℤ`. -/
structure TwistedSmProj (k : Type u) [Field k] where
  /-- Underlying smooth projective `k`-scheme. -/
  variety : AlgebraicGeometry.SmProj k
  /-- Integer Tate shift `m ∈ ℤ`. -/
  twist : ℤ

namespace TwistedSmProj

/-- Monoidal unit generator `(Spec k, 0)`. -/
@[expose] noncomputable def unit (k : Type u) [Field k] : TwistedSmProj k :=
  ⟨AlgebraicGeometry.SmProj.spec k, 0⟩

@[simp]
theorem unit_variety (k : Type u) [Field k] :
    (unit k).variety = AlgebraicGeometry.SmProj.spec k := rfl

@[simp]
theorem unit_twist (k : Type u) [Field k] : (unit k).twist = 0 := rfl

variable {k : Type u} [Field k]

/-- Tensor product `(X ×_k Y, m + n)` of twisted smooth projective generators. -/
@[expose] noncomputable def prod (A B : TwistedSmProj k) : TwistedSmProj k :=
  ⟨A.variety.prod B.variety, A.twist + B.twist⟩

@[simp]
theorem prod_variety (A B : TwistedSmProj k) :
    (A.prod B).variety = A.variety.prod B.variety := rfl

@[simp]
theorem prod_twist (A B : TwistedSmProj k) : (A.prod B).twist = A.twist + B.twist := rfl

/-- Poincaré dual `(X, X.dim - m)` of a twisted smooth projective generator `(X, m)`. -/
@[expose] def dual (A : TwistedSmProj k) : TwistedSmProj k :=
  ⟨A.variety, (A.variety.dim : ℤ) - A.twist⟩

@[simp]
theorem dual_variety (A : TwistedSmProj k) : A.dual.variety = A.variety := rfl

@[simp]
theorem dual_twist (A : TwistedSmProj k) : A.dual.twist = (A.variety.dim : ℤ) - A.twist := rfl

/-- Rational Chow correspondence `ℚ`-vector space from `A = (X, m)` to `B = (Y, n)` in
Grothendieck's contravariant convention:
`Corr((X, m), (Y, n)) := CH_{dim Y + m - n}(X ×_k Y)_ℚ = CH^{dim X + n - m}(X ×_k Y)_ℚ`. -/
abbrev Corr (A B : TwistedSmProj k) : Type u :=
  rationalChowGroup (A.variety.prod B.variety).scheme ((B.variety.dim : ℤ) + A.twist - B.twist)

end TwistedSmProj

/-- Base `ℚ`-linear correspondence composition algebra on `TwistedSmProj k`. -/
structure ChowCorrAlgebra (k : Type u) [Field k] where
  /-- Diagonal identity correspondence `[Δ_X]_ℚ ∈ Corr(A, A)`. -/
  idCorr (A : TwistedSmProj k) : A.Corr A
  /-- `ℚ`-bilinear composition of correspondences `Corr(A, B) →ₗ[ℚ] Corr(B, C) →ₗ[ℚ] Corr(A, C)`. -/
  comp (A B C : TwistedSmProj k) : A.Corr B →ₗ[ℚ] B.Corr C →ₗ[ℚ] A.Corr C
  /-- Left identity law `[Δ_A]_ℚ ∘ f = f`. -/
  id_comp {A B : TwistedSmProj k} (f : A.Corr B) : comp A A B (idCorr A) f = f
  /-- Right identity law `f ∘ [Δ_B]_ℚ = f`. -/
  comp_id {A B : TwistedSmProj k} (f : A.Corr B) : comp A B B f (idCorr B) = f
  /-- Associativity `(f ∘ g) ∘ h = f ∘ (g ∘ h)` of correspondence composition. -/
  comp_assoc {A B C D : TwistedSmProj k} (f : A.Corr B) (g : B.Corr C) (h : C.Corr D) :
    comp A C D (comp A B C f g) h = comp A B D f (comp B C D g h)

/-- An invertible correspondence pair between `A` and `B` relative to `C₀ : ChowCorrAlgebra k`. -/
structure ChowCorrIso {k : Type u} [Field k] (C₀ : ChowCorrAlgebra k)
    (A B : TwistedSmProj k) where
  /-- Forward correspondence `A → B`. -/
  hom : A.Corr B
  /-- Inverse correspondence `B → A`. -/
  inv : B.Corr A
  /-- Left-inverse identity `hom ∘ inv = idCorr A`. -/
  hom_inv_id : C₀.comp A B A hom inv = C₀.idCorr A
  /-- Right-inverse identity `inv ∘ hom = idCorr B`. -/
  inv_hom_id : C₀.comp B A B inv hom = C₀.idCorr B

/-- Fulton–Manin–Scholl `ℚ`-linear symmetric monoidal rigid correspondence ring on
`TwistedSmProj k`, equipping `rationalChowGroup` correspondences with exterior tensor products,
symmetric braiding, diagonal Poincaré duality pairings, and contravariant graph functoriality. -/
structure ChowCorrespondenceRing (k : Type u) [Field k] extends ChowCorrAlgebra k where
  /-- Exterior tensor product `f ×_k g` of correspondences. -/
  tensorCorr (A₁ B₁ A₂ B₂ : TwistedSmProj k) :
    A₁.Corr B₁ →ₗ[ℚ] A₂.Corr B₂ →ₗ[ℚ] (A₁.prod A₂).Corr (B₁.prod B₂)
  /-- Exterior product of diagonal identities is the product diagonal identity. -/
  tensor_id (A B : TwistedSmProj k) :
    tensorCorr A A B B (idCorr A) (idCorr B) = idCorr (A.prod B)
  /-- Interchange law `(f₁ ⊗ f₂) ∘ (g₁ ⊗ g₂) = (f₁ ∘ g₁) ⊗ (f₂ ∘ g₂)`. -/
  tensor_comp {A₁ B₁ C₁ A₂ B₂ C₂ : TwistedSmProj k}
      (f₁ : A₁.Corr B₁) (g₁ : B₁.Corr C₁) (f₂ : A₂.Corr B₂) (g₂ : B₂.Corr C₂) :
    comp _ _ _ (tensorCorr A₁ B₁ A₂ B₂ f₁ f₂) (tensorCorr B₁ C₁ B₂ C₂ g₁ g₂) =
      tensorCorr A₁ C₁ A₂ C₂ (comp A₁ B₁ C₁ f₁ g₁) (comp A₂ B₂ C₂ f₂ g₂)
  /-- Associativity correspondence isomorphism `((A ⊗ B) ⊗ C) ≅ (A ⊗ (B ⊗ C))`. -/
  assocIso (A B C : TwistedSmProj k) :
    ChowCorrIso toChowCorrAlgebra ((A.prod B).prod C) (A.prod (B.prod C))
  /-- Left-unit correspondence isomorphism `((Spec k, 0) ⊗ A) ≅ A`. -/
  leftUnitorIso (A : TwistedSmProj k) :
    ChowCorrIso toChowCorrAlgebra ((TwistedSmProj.unit k).prod A) A
  /-- Right-unit correspondence isomorphism `(A ⊗ (Spec k, 0)) ≅ A`. -/
  rightUnitorIso (A : TwistedSmProj k) :
    ChowCorrIso toChowCorrAlgebra (A.prod (TwistedSmProj.unit k)) A
  /-- Naturality of the associator correspondence. -/
  assoc_naturality {A₁ A₂ B₁ B₂ C₁ C₂ : TwistedSmProj k}
      (f₁ : A₁.Corr A₂) (f₂ : B₁.Corr B₂) (f₃ : C₁.Corr C₂) :
    comp _ _ _ (tensorCorr _ _ _ _ (tensorCorr _ _ _ _ f₁ f₂) f₃) (assocIso A₂ B₂ C₂).hom =
      comp _ _ _ (assocIso A₁ B₁ C₁).hom (tensorCorr _ _ _ _ f₁ (tensorCorr _ _ _ _ f₂ f₃))
  /-- Naturality of the left-unitor correspondence. -/
  leftUnitor_naturality {A B : TwistedSmProj k} (f : A.Corr B) :
    comp _ _ _ (tensorCorr _ _ _ _ (idCorr (TwistedSmProj.unit k)) f) (leftUnitorIso B).hom =
      comp _ _ _ (leftUnitorIso A).hom f
  /-- Naturality of the right-unitor correspondence. -/
  rightUnitor_naturality {A B : TwistedSmProj k} (f : A.Corr B) :
    comp _ _ _ (tensorCorr _ _ _ _ f (idCorr (TwistedSmProj.unit k))) (rightUnitorIso B).hom =
      comp _ _ _ (rightUnitorIso A).hom f
  /-- Mac Lane pentagon identity for correspondence associators. -/
  pentagon (A B C D : TwistedSmProj k) :
    comp _ _ _ (tensorCorr _ _ _ _ (assocIso A B C).hom (idCorr D))
      (comp _ _ _ (assocIso A (B.prod C) D).hom
        (tensorCorr _ _ _ _ (idCorr A) (assocIso B C D).hom)) =
      comp _ _ _ (assocIso (A.prod B) C D).hom (assocIso A B (C.prod D)).hom
  /-- Mac Lane triangle identity for correspondence unitors and associators. -/
  triangle (A B : TwistedSmProj k) :
    comp _ _ _ (assocIso A (TwistedSmProj.unit k) B).hom
      (tensorCorr _ _ _ _ (idCorr A) (leftUnitorIso B).hom) =
      tensorCorr _ _ _ _ (rightUnitorIso A).hom (idCorr B)
  /-- Symmetry correspondence isomorphism `(A ⊗ B) ≅ (B ⊗ A)`. -/
  braidingIso (A B : TwistedSmProj k) :
    ChowCorrIso toChowCorrAlgebra (A.prod B) (B.prod A)
  /-- Naturality of the symmetry correspondence. -/
  braiding_naturality {A₁ A₂ B₁ B₂ : TwistedSmProj k} (f : A₁.Corr A₂) (g : B₁.Corr B₂) :
    comp _ _ _ (tensorCorr _ _ _ _ f g) (braidingIso A₂ B₂).hom =
      comp _ _ _ (braidingIso A₁ B₁).hom (tensorCorr _ _ _ _ g f)
  /-- Forward hexagon identity for the symmetry correspondence. -/
  hexagon_forward (A B C : TwistedSmProj k) :
    comp _ _ _ (assocIso A B C).hom
      (comp _ _ _ (braidingIso A (B.prod C)).hom (assocIso B C A).hom) =
      comp _ _ _ (tensorCorr _ _ _ _ (braidingIso A B).hom (idCorr C))
        (comp _ _ _ (assocIso B A C).hom (tensorCorr _ _ _ _ (idCorr B) (braidingIso A C).hom))
  /-- Reverse hexagon identity for the symmetry correspondence. -/
  hexagon_reverse (A B C : TwistedSmProj k) :
    comp _ _ _ (assocIso A B C).inv
      (comp _ _ _ (braidingIso (A.prod B) C).hom (assocIso C A B).inv) =
      comp _ _ _ (tensorCorr _ _ _ _ (idCorr A) (braidingIso B C).hom)
        (comp _ _ _ (assocIso A C B).inv (tensorCorr _ _ _ _ (braidingIso A C).hom (idCorr B)))
  /-- Involutivity `β_{A, B} ∘ β_{B, A} = id` of the symmetry correspondence. -/
  symmetry (A B : TwistedSmProj k) :
    comp _ _ _ (braidingIso A B).hom (braidingIso B A).hom = idCorr (A.prod B)
  /-- Diagonal coevaluation correspondence `(Spec k, 0) → A ⊗ Aᘁ`. -/
  coev (A : TwistedSmProj k) : (TwistedSmProj.unit k).Corr (A.prod A.dual)
  /-- Diagonal evaluation correspondence `Aᘁ ⊗ A → (Spec k, 0)`. -/
  ev (A : TwistedSmProj k) : (A.dual.prod A).Corr (TwistedSmProj.unit k)
  /-- First zigzag snake identity for `(A, Aᘁ)`. -/
  coev_ev (A : TwistedSmProj k) :
    comp _ _ _ (tensorCorr _ _ _ _ (coev A) (idCorr A))
      (comp _ _ _ (assocIso A A.dual A).hom (tensorCorr _ _ _ _ (idCorr A) (ev A))) =
      comp _ _ _ (leftUnitorIso A).hom (rightUnitorIso A).inv
  /-- Second zigzag snake identity for `(A, Aᘁ)`. -/
  ev_coev (A : TwistedSmProj k) :
    comp _ _ _ (tensorCorr _ _ _ _ (idCorr A.dual) (coev A))
      (comp _ _ _ (assocIso A.dual A A.dual).inv (tensorCorr _ _ _ _ (ev A) (idCorr A.dual))) =
      comp _ _ _ (rightUnitorIso A.dual).hom (leftUnitorIso A.dual).inv
  /-- Contravariant transpose-graph correspondence `[Γ_f^t]_ℚ ∈ Corr((X, m), (Y, m))` of a
  `k`-morphism `f : Y ⟶ X` at any shift `m : ℤ`. -/
  graphMap {X Y : AlgebraicGeometry.SmProj k} (f : Y ⟶ X) (m : ℤ) :
    TwistedSmProj.Corr ⟨X, m⟩ ⟨Y, m⟩
  /-- Identity morphism maps to the diagonal correspondence `[Δ_X]_ℚ`. -/
  graphMap_id (X : AlgebraicGeometry.SmProj k) (m : ℤ) :
    graphMap (𝟙 X) m = idCorr ⟨X, m⟩
  /-- Contravariant composition law `[Γ_{g ≫ f}^t]_ℚ = [Γ_f^t]_ℚ ∘ [Γ_g^t]_ℚ`. -/
  graphMap_comp {X Y Z : AlgebraicGeometry.SmProj k} (g : Z ⟶ Y) (f : Y ⟶ X) (m : ℤ) :
    graphMap (g ≫ f) m = comp ⟨X, m⟩ ⟨Y, m⟩ ⟨Z, m⟩ (graphMap f m) (graphMap g m)
  /-- The diagonal `[Δ_{Spec k}]_ℚ` has degree `1 ∈ ℚ` at the unique point of
  `Spec k ×_k Spec k`. -/
  deg_id_unit :
    rationalChowGroupUniqueZeroEquiv
        ((AlgebraicGeometry.SmProj.spec k).prod (AlgebraicGeometry.SmProj.spec k)).scheme
        (idCorr (TwistedSmProj.unit k)) = 1
  /-- Self-braiding `β_{A, A}` equals the transpose graph of the factor-swap `prodCommIso` with no
  Koszul sign. -/
  braiding_self (A : TwistedSmProj k) :
    (braidingIso A A).hom =
      graphMap (AlgebraicGeometry.SmProj.prodCommIso A.variety A.variety).hom
        (A.twist + A.twist)

/-! ### 3. The Correspondence Pre-Category `ChowPreMotive R` and Envelope `ChowMotivesOf R` -/

/-- Object wrapper for the `ℚ`-linear rigid symmetric monoidal category of shifted smooth projective
generators attached to `R : ChowCorrespondenceRing k`. -/
structure ChowPreMotive {k : Type u} [Field k] (R : ChowCorrespondenceRing k) where
  /-- Underlying shifted smooth projective generator `(X, m)`. -/
  toTwisted : TwistedSmProj k

namespace ChowPreMotive

variable {k : Type u} [Field k] {R : ChowCorrespondenceRing k}

/-- Category structure on `ChowPreMotive R` with morphisms `A.toTwisted.Corr B.toTwisted`. -/
noncomputable instance instCategory (R : ChowCorrespondenceRing k) :
    Category.{u} (ChowPreMotive R) where
  Hom A B := A.toTwisted.Corr B.toTwisted
  id A := R.idCorr A.toTwisted
  comp {A B C} f g := R.comp A.toTwisted B.toTwisted C.toTwisted f g
  id_comp f := R.id_comp f
  comp_id f := R.comp_id f
  assoc f g h := R.comp_assoc f g h

/-- Additive group structure on correspondences in `ChowPreMotive R`. -/
noncomputable instance instAddCommGroupHom (R : ChowCorrespondenceRing k)
    (A B : ChowPreMotive R) : AddCommGroup (A ⟶ B) :=
  inferInstanceAs (AddCommGroup (A.toTwisted.Corr B.toTwisted))

/-- Preadditive structure on `ChowPreMotive R` from biadditivity of correspondence composition. -/
noncomputable instance instPreadditive (R : ChowCorrespondenceRing k) :
    Preadditive (ChowPreMotive R) where
  homGroup A B := instAddCommGroupHom R A B
  add_comp A B C f f' g := by
    change R.comp A.toTwisted B.toTwisted C.toTwisted (f + f') g = _
    rw [map_add, LinearMap.add_apply]
    rfl
  comp_add A B C f g g' := by
    change R.comp A.toTwisted B.toTwisted C.toTwisted f (g + g') = _
    exact map_add (R.comp A.toTwisted B.toTwisted C.toTwisted f) g g'

/-- `ℚ`-vector space structure on correspondences in `ChowPreMotive R`. -/
noncomputable instance instModuleHom (R : ChowCorrespondenceRing k)
    (A B : ChowPreMotive R) :
    Module ℚ (A ⟶ B) :=
  inferInstanceAs (Module ℚ (A.toTwisted.Corr B.toTwisted))

/-- `ℚ`-linear category structure on `ChowPreMotive R`. -/
noncomputable instance instLinearRat (R : ChowCorrespondenceRing k) :
    Linear ℚ (ChowPreMotive R) where
  homModule A B := instModuleHom R A B
  smul_comp A B C q f g := by
    change R.comp A.toTwisted B.toTwisted C.toTwisted (q • f) g = _
    rw [map_smul, LinearMap.smul_apply]
    rfl
  comp_smul A B C f q g := by
    change R.comp A.toTwisted B.toTwisted C.toTwisted f (q • g) = _
    exact map_smul (R.comp A.toTwisted B.toTwisted C.toTwisted f) q g

/-- Lift a `ChowCorrIso` to a categorical `Iso` in `ChowPreMotive R`. -/
@[expose] noncomputable def isoOfCorrIso {A B : TwistedSmProj k}
    (e : ChowCorrIso R.toChowCorrAlgebra A B) :
    (⟨A⟩ : ChowPreMotive R) ≅ ⟨B⟩ where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

/-- Monoidal structure data on `ChowPreMotive R` from fiber products and exterior products. -/
noncomputable instance instMonoidalCategoryStruct (R : ChowCorrespondenceRing k) :
    MonoidalCategoryStruct (ChowPreMotive R) where
  tensorObj A B := ⟨A.toTwisted.prod B.toTwisted⟩
  tensorUnit := ⟨TwistedSmProj.unit k⟩
  tensorHom f g := R.tensorCorr _ _ _ _ f g
  whiskerLeft A _ _ g := R.tensorCorr _ _ _ _ (𝟙 A) g
  whiskerRight f B := R.tensorCorr _ _ _ _ f (𝟙 B)
  associator A B C := isoOfCorrIso (R.assocIso A.toTwisted B.toTwisted C.toTwisted)
  leftUnitor A := isoOfCorrIso (R.leftUnitorIso A.toTwisted)
  rightUnitor A := isoOfCorrIso (R.rightUnitorIso A.toTwisted)

@[simp]
theorem tensorObj_toTwisted (A B : ChowPreMotive R) :
    (A ⊗ B).toTwisted = A.toTwisted.prod B.toTwisted := rfl

@[simp]
theorem tensorUnit_toTwisted (R : ChowCorrespondenceRing k) :
    (𝟙_ (ChowPreMotive R)).toTwisted = TwistedSmProj.unit k := rfl

/-- Monoidal category instance on `ChowPreMotive R`. -/
noncomputable instance instMonoidalCategory (R : ChowCorrespondenceRing k) :
    MonoidalCategory (ChowPreMotive R) where
  tensorHom_def {A₁ B₁ A₂ B₂} f g := by
    change R.tensorCorr A₁.toTwisted B₁.toTwisted A₂.toTwisted B₂.toTwisted f g =
      R.comp _ _ _
        (R.tensorCorr A₁.toTwisted B₁.toTwisted A₂.toTwisted A₂.toTwisted f
          (R.idCorr A₂.toTwisted))
        (R.tensorCorr B₁.toTwisted B₁.toTwisted A₂.toTwisted B₂.toTwisted
          (R.idCorr B₁.toTwisted) g)
    rw [R.tensor_comp, R.comp_id, R.id_comp]
  id_tensorHom_id A B := R.tensor_id A.toTwisted B.toTwisted
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := R.tensor_comp f₁ g₁ f₂ g₂
  whiskerLeft_id A B := R.tensor_id A.toTwisted B.toTwisted
  id_whiskerRight A B := R.tensor_id A.toTwisted B.toTwisted
  associator_naturality f₁ f₂ f₃ := R.assoc_naturality f₁ f₂ f₃
  leftUnitor_naturality f := R.leftUnitor_naturality f
  rightUnitor_naturality f := R.rightUnitor_naturality f
  pentagon A B C D := R.pentagon A.toTwisted B.toTwisted C.toTwisted D.toTwisted
  triangle A B := R.triangle A.toTwisted B.toTwisted

/-- Monoidal preadditive structure on `ChowPreMotive R`. -/
noncomputable instance instMonoidalPreadditive (R : ChowCorrespondenceRing k) :
    MonoidalPreadditive (ChowPreMotive R) where
  whiskerLeft_zero {A B C} :=
    map_zero (R.tensorCorr A.toTwisted A.toTwisted B.toTwisted C.toTwisted (R.idCorr A.toTwisted))
  zero_whiskerRight {A B C} := by
    change R.tensorCorr B.toTwisted C.toTwisted A.toTwisted A.toTwisted 0
      (R.idCorr A.toTwisted) = 0
    rw [map_zero, LinearMap.zero_apply]
  whiskerLeft_add {A B C} f g :=
    map_add (R.tensorCorr A.toTwisted A.toTwisted B.toTwisted C.toTwisted
      (R.idCorr A.toTwisted)) f g
  add_whiskerRight {A B C} f g := by
    change R.tensorCorr B.toTwisted C.toTwisted A.toTwisted A.toTwisted (f + g)
      (R.idCorr A.toTwisted) = _
    rw [map_add, LinearMap.add_apply]
    rfl

/-- Monoidal `ℚ`-linear structure on `ChowPreMotive R`. -/
noncomputable instance instMonoidalLinearRat (R : ChowCorrespondenceRing k) :
    MonoidalLinear ℚ (ChowPreMotive R) where
  whiskerLeft_smul A {B C} q f :=
    map_smul (R.tensorCorr A.toTwisted A.toTwisted B.toTwisted C.toTwisted
      (R.idCorr A.toTwisted)) q f
  smul_whiskerRight q {A B} f C := by
    change R.tensorCorr A.toTwisted B.toTwisted C.toTwisted C.toTwisted (q • f)
      (R.idCorr C.toTwisted) = _
    rw [map_smul, LinearMap.smul_apply]
    rfl

/-- Braided monoidal structure on `ChowPreMotive R` from factor-swap correspondences. -/
noncomputable instance instBraidedCategory (R : ChowCorrespondenceRing k) :
    BraidedCategory (ChowPreMotive R) where
  braiding A B := isoOfCorrIso (R.braidingIso A.toTwisted B.toTwisted)
  braiding_naturality_right A {_ _} f := R.braiding_naturality (𝟙 A) f
  braiding_naturality_left {_ _} f C := R.braiding_naturality f (𝟙 C)
  hexagon_forward A B C := R.hexagon_forward A.toTwisted B.toTwisted C.toTwisted
  hexagon_reverse A B C := R.hexagon_reverse A.toTwisted B.toTwisted C.toTwisted

/-- Symmetric monoidal structure on `ChowPreMotive R`. -/
noncomputable instance instSymmetricCategory (R : ChowCorrespondenceRing k) :
    SymmetricCategory (ChowPreMotive R) where
  symmetry A B := R.symmetry A.toTwisted B.toTwisted

/-- Right dual `(X, X.dim - m)` of `A = (X, m)` in `ChowPreMotive R` via diagonal pairings. -/
noncomputable instance instHasRightDual (R : ChowCorrespondenceRing k)
    (A : ChowPreMotive R) :
    HasRightDual A where
  rightDual := ⟨A.toTwisted.dual⟩
  exact :=
    { coevaluation' := R.coev A.toTwisted
      evaluation' := R.ev A.toTwisted
      coevaluation_evaluation' := R.ev_coev A.toTwisted
      evaluation_coevaluation' := R.coev_ev A.toTwisted }

@[simp]
theorem rightDual_toTwisted (A : ChowPreMotive R) :
    (Aᘁ).toTwisted = A.toTwisted.dual := rfl

/-- Left dual of `A` in `ChowPreMotive R`, obtained from its right dual via symmetric braiding. -/
noncomputable instance instHasLeftDual (R : ChowCorrespondenceRing k)
    (A : ChowPreMotive R) :
    HasLeftDual A where
  leftDual := Aᘁ
  exact := BraidedCategory.exactPairing_swap A Aᘁ

/-- Rigid symmetric monoidal category structure on `ChowPreMotive R`. -/
noncomputable instance instRigidCategory (R : ChowCorrespondenceRing k) :
    RigidCategory (ChowPreMotive R) where

/-- Isomorphism `(X, m) ≅ (Y, m)` in `ChowPreMotive R` induced by a scheme isomorphism `e : X ≅ Y`
in `AlgebraicGeometry.SmProj k`. -/
@[expose] noncomputable def graphIso (R : ChowCorrespondenceRing k)
    {X Y : AlgebraicGeometry.SmProj k} (e : X ≅ Y) (m : ℤ) :
    (⟨⟨X, m⟩⟩ : ChowPreMotive R) ≅ ⟨⟨Y, m⟩⟩ where
  hom := R.graphMap e.inv m
  inv := R.graphMap e.hom m
  hom_inv_id := (R.graphMap_comp e.hom e.inv m).symm.trans <| by
    rw [e.hom_inv_id, R.graphMap_id]; rfl
  inv_hom_id := (R.graphMap_comp e.inv e.hom m).symm.trans <| by
    rw [e.inv_hom_id, R.graphMap_id]; rfl

end ChowPreMotive

/-- Grothendieck's idempotent-complete `ℚ`-linear symmetric monoidal rigid category of pure rational
Chow motives attached to `R : ChowCorrespondenceRing k`, constructed as the Karoubi envelope of the
additive matrix envelope `Mat_ (ChowPreMotive R)`. -/
abbrev ChowMotivesOf {k : Type u} [Field k] (R : ChowCorrespondenceRing k) :
    Type (u + 1) :=
  Karoubi (Mat_ (ChowPreMotive R))

private noncomputable def rationalChowGroupCongr {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    {m n : ℤ} (h : m = n) :
    rationalChowGroup Z m ≃ₗ[ℚ] rationalChowGroup Z n :=
  h ▸ LinearEquiv.refl ℚ (rationalChowGroup Z m)

section ChowMotivesAPI

variable {k : Type u} [Field k] (R : ChowCorrespondenceRing k)

/-- Canonical braided strong monoidal `ℚ`-linear embedding `ChowPreMotive R ⥤ ChowMotivesOf R`. -/
noncomputable abbrev embedPre : ChowPreMotive R ⥤ ChowMotivesOf R :=
  Mat_.embedding (ChowPreMotive R) ⋙ toKaroubi (Mat_ (ChowPreMotive R))

/-- Full faithfulness of `embedPre R` as a canonical `ℚ`-linear equivalence on Hom spaces:
morphisms `(embedPre R).obj A ⟶ (embedPre R).obj B` in `ChowMotivesOf R` are `ℚ`-linearly
isomorphic to rational Chow correspondences `A.toTwisted.Corr B.toTwisted`. -/
noncomputable def embedPreHomLinearEquiv (A B : ChowPreMotive R) :
    ((embedPre R).obj A ⟶ (embedPre R).obj B) ≃ₗ[ℚ] A.toTwisted.Corr B.toTwisted where
  toFun f := f.f PUnit.unit PUnit.unit
  invFun g := (embedPre R).map g
  left_inv _ := Karoubi.hom_ext_iff.mpr (Mat_.hom_ext _ _ fun ⟨⟩ ⟨⟩ ↦ rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `embedPreHomLinearEquiv` on an embedded morphism `(embedPre R).map g`. -/
theorem embedPreHomLinearEquiv_map (A B : ChowPreMotive R) (g : A ⟶ B) :
    embedPreHomLinearEquiv R A B ((embedPre R).map g) = g := by
  unfold embedPreHomLinearEquiv; rfl

/-- Evaluation of `(embedPreHomLinearEquiv R A B).symm` as `(embedPre R).map`. -/
theorem embedPreHomLinearEquiv_symm (A B : ChowPreMotive R) (g : A.toTwisted.Corr B.toTwisted) :
    (embedPreHomLinearEquiv R A B).symm g = (embedPre R).map g := by
  unfold embedPreHomLinearEquiv; rfl

/-- Contravariant Chow motive functor `h : (AlgebraicGeometry.SmProj k)ᵒᵖ ⥤ ChowMotivesOf R`,
sending `X` to the generator `(X, 0)` and a `k`-morphism `f : Y ⟶ X` to its transpose graph
correspondence `[Γ_f^t]_ℚ`. -/
@[expose] noncomputable def chowMotiveFunctorOf :
    (AlgebraicGeometry.SmProj k)ᵒᵖ ⥤ ChowMotivesOf R where
  obj X := (embedPre R).obj ⟨⟨X.unop, 0⟩⟩
  map {X Y} u := (embedPre R).map (R.graphMap u.unop 0)
  map_id X := by
    change (embedPre R).map (R.graphMap (𝟙 X.unop) 0) = 𝟙 _
    rw [R.graphMap_id]
    exact (embedPre R).map_id ⟨⟨X.unop, 0⟩⟩
  map_comp {X Y Z} u v := by
    change (embedPre R).map (R.graphMap (v.unop ≫ u.unop) 0) = _
    rw [R.graphMap_comp]
    exact (embedPre R).map_comp (R.graphMap u.unop 0) (R.graphMap v.unop 0)

/-- The pure rational Chow motive `h(X)` of a smooth projective `k`-scheme `X` in
`ChowMotivesOf R`. -/
noncomputable abbrev motiveOf (X : AlgebraicGeometry.SmProj k) : ChowMotivesOf R :=
  (chowMotiveFunctorOf R).obj (.op X)

@[simp]
theorem chowMotiveFunctorOf_obj (X : AlgebraicGeometry.SmProj k) :
    (chowMotiveFunctorOf R).obj (.op X) = motiveOf R X := rfl

/-- The Chow motive `h(Spec k)` is canonically isomorphic (in fact definitionally equal) to the
monoidal unit `𝟙_ (ChowMotivesOf R)`. -/
@[expose] noncomputable def motiveSpecIso :
    motiveOf R (AlgebraicGeometry.SmProj.spec k) ≅ 𝟙_ (ChowMotivesOf R) :=
  Iso.refl _

/-- Multiplicativity `h(X ×_k Y) ≅ h(X) ⊗ h(Y)` of Chow motives on fiber products over `Spec k`. -/
noncomputable def motiveProdIso (X Y : AlgebraicGeometry.SmProj k) :
    motiveOf R (X.prod Y) ≅ motiveOf R X ⊗ motiveOf R Y :=
  (Functor.Monoidal.μIso (embedPre R) ⟨⟨X, 0⟩⟩ ⟨⟨Y, 0⟩⟩).symm

/-- Canonical `TateLineBundle` on `ChowMotivesOf R`, with `m`-th Tate line `𝟙(m) = (Spec k, m)`
(so the Lefschetz motive is `𝕃 = line (-1) = (Spec k, -1)`). -/
@[expose] noncomputable def tateLineBundleOf : TateLineBundle (ChowMotivesOf R) where
  line m := (embedPre R).obj ⟨⟨AlgebraicGeometry.SmProj.spec k, m⟩⟩
  unitIso := Iso.refl _
  addIso m n :=
    (embedPre R).mapIso (ChowPreMotive.graphIso R
      (AlgebraicGeometry.SmProj.specProdIso (AlgebraicGeometry.SmProj.spec k)).symm
      (m + n)) ≪≫
      (Functor.Monoidal.μIso (embedPre R)
        ⟨⟨AlgebraicGeometry.SmProj.spec k, m⟩⟩ ⟨⟨AlgebraicGeometry.SmProj.spec k, n⟩⟩).symm

@[simp]
theorem tateLineBundleOf_line (m : ℤ) :
    (tateLineBundleOf R).line m = (embedPre R).obj ⟨⟨AlgebraicGeometry.SmProj.spec k, m⟩⟩ := rfl

/-- Generating set of Chow motives of `1`-dimensional smooth projective `k`-schemes in
`ChowMotivesOf R` (whose thick tensor closure is the subcategory of motives of abelian type). -/
@[expose] def curveChowMotivesOf : Set (ChowMotivesOf R) :=
  {M | ∃ C : AlgebraicGeometry.SmProj k, C.dim = 1 ∧ M = motiveOf R C}

/-- **Canonical `ℚ`-linear identification of motivic Chow groups with geometric rational Chow
groups**: for every `X : AlgebraicGeometry.SmProj k` and `r : ℤ`, morphisms from
`(tateLineBundleOf R).line (-r)` to `motiveOf R X` are `ℚ`-linearly isomorphic to
`rationalChowGroup X.scheme (X.dim - r) = CH^r(X)_ℚ`. -/
noncomputable def motiveChowCycleLinearEquiv (X : AlgebraicGeometry.SmProj k) (r : ℤ) :
    ((tateLineBundleOf R).line (-r) ⟶ motiveOf R X) ≃ₗ[ℚ]
      rationalChowGroup X.scheme ((X.dim : ℤ) - r) :=
  (embedPreHomLinearEquiv R ⟨⟨AlgebraicGeometry.SmProj.spec k, -r⟩⟩ ⟨⟨X, 0⟩⟩).trans <|
    (rationalChowGroupLinearEquivOfIso
      (AlgebraicGeometry.SmProj.schemeIsoOfIso (AlgebraicGeometry.SmProj.specProdIso X))
      ((X.dim : ℤ) + -r - 0)).trans <|
      rationalChowGroupCongr (by omega)

/-- Canonical `ℚ`-linear equivalence `(𝟙_ (ChowMotivesOf R) ⟶ 𝟙_ (ChowMotivesOf R)) ≃ₗ[ℚ] ℚ`
evaluating a `0`-correspondence on `Spec k ×_k Spec k` at its unique point. -/
noncomputable def unitEndLinearEquiv :
    (𝟙_ (ChowMotivesOf R) ⟶ 𝟙_ (ChowMotivesOf R)) ≃ₗ[ℚ] ℚ :=
  (embedPreHomLinearEquiv R (𝟙_ (ChowPreMotive R)) (𝟙_ (ChowPreMotive R))).trans
    (rationalChowGroupUniqueZeroEquiv
      ((AlgebraicGeometry.SmProj.spec k).prod (AlgebraicGeometry.SmProj.spec k)).scheme)

@[simp]
theorem unitEndLinearEquiv_id : unitEndLinearEquiv R (𝟙 (𝟙_ (ChowMotivesOf R))) = 1 := by
  change unitEndLinearEquiv R (𝟙 ((embedPre R).obj (𝟙_ (ChowPreMotive R)))) = 1
  rw [← (embedPre R).map_id (𝟙_ (ChowPreMotive R))]
  exact R.deg_id_unit

/-- Every endomorphism `u : 𝟙_ (ChowMotivesOf R) ⟶ 𝟙_ (ChowMotivesOf R)` equals
`(unitEndLinearEquiv R u) • 𝟙 _`. -/
theorem eq_unitEndLinearEquiv_smul_id (u : 𝟙_ (ChowMotivesOf R) ⟶ 𝟙_ (ChowMotivesOf R)) :
    u = unitEndLinearEquiv R u • 𝟙 (𝟙_ (ChowMotivesOf R)) :=
  (unitEndLinearEquiv R).injective <| by
    rw [map_smul, unitEndLinearEquiv_id, smul_eq_mul, mul_one]

/-- **Endomorphism ring isomorphism `End (𝟙_ (ChowMotivesOf R)) ≃+* ℚ`**. -/
noncomputable def endTensorUnitRingEquiv : End (𝟙_ (ChowMotivesOf R)) ≃+* ℚ where
  toFun u := unitEndLinearEquiv R u.asHom
  invFun q := End.of (q • 𝟙 (𝟙_ (ChowMotivesOf R)))
  left_inv u := End.ext (eq_unitEndLinearEquiv_smul_id R u.asHom).symm
  right_inv q := by
    change unitEndLinearEquiv R (q • 𝟙 (𝟙_ (ChowMotivesOf R))) = q
    rw [map_smul, unitEndLinearEquiv_id, smul_eq_mul, mul_one]
  map_mul' u v := by
    change unitEndLinearEquiv R (v.asHom ≫ u.asHom) =
      unitEndLinearEquiv R u.asHom * unitEndLinearEquiv R v.asHom
    conv_lhs =>
      rw [eq_unitEndLinearEquiv_smul_id R v.asHom, eq_unitEndLinearEquiv_smul_id R u.asHom]
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, map_smul,
      unitEndLinearEquiv_id, smul_eq_mul, mul_one, mul_comm]
  map_add' u v := (unitEndLinearEquiv R).map_add u.asHom v.asHom

/-- The endomorphism ring `End (𝟙_ (ChowMotivesOf R))` is reduced (isomorphic to `ℚ`). -/
instance instIsReducedEndTensorUnit : _root_.IsReduced (End (𝟙_ (ChowMotivesOf R))) :=
  ⟨fun u ⟨n, hn⟩ ↦ (endTensorUnitRingEquiv R).injective <| by
    have hq : (endTensorUnitRingEquiv R u) ^ n = 0 := by
      rw [← map_pow, hn, map_zero]
    simpa using eq_zero_of_pow_eq_zero hq⟩

/-- Distinct Tate lines `(tateLineBundleOf R).line r` and `(tateLineBundleOf R).line s` (`r ≠ s`)
have zero Hom group in `ChowMotivesOf R`. -/
theorem subsingleton_tateLine_hom_of_ne {r s : ℤ} (hrs : r ≠ s) :
    Subsingleton ((tateLineBundleOf R).line r ⟶ (tateLineBundleOf R).line s) := by
  have hsub :
      Subsingleton (TwistedSmProj.Corr
        ⟨AlgebraicGeometry.SmProj.spec k, r⟩ ⟨AlgebraicGeometry.SmProj.spec k, s⟩) :=
    subsingleton_rationalChowGroup_of_unique_of_ne_zero
      ((AlgebraicGeometry.SmProj.spec k).prod (AlgebraicGeometry.SmProj.spec k)).scheme
      (by simp; omega)
  exact (embedPreHomLinearEquiv R
    ⟨⟨AlgebraicGeometry.SmProj.spec k, r⟩⟩
    ⟨⟨AlgebraicGeometry.SmProj.spec k, s⟩⟩).injective.subsingleton

/-- All morphisms between any two Tate lines `(tateLineBundleOf R).line r` and
`(tateLineBundleOf R).line s` have trivial intersection with the numerical ideal:
`(PaperLib.CategoryTheory.negligibleIdeal _).hom (line r) (line s) = ⊥`. -/
theorem negligibleIdeal_hom_tateLine_eq_bot (r s : ℤ) :
    (PaperLib.CategoryTheory.negligibleIdeal (ChowMotivesOf R)).hom
      ((tateLineBundleOf R).line r) ((tateLineBundleOf R).line s) = ⊥ := by
  by_cases hrs : r = s
  · subst hrs
    exact TauCeti.negligibleIdeal_hom_tateLine_self (tateLineBundleOf R) r
  · have := subsingleton_tateLine_hom_of_ne R hrs
    exact eq_bot_iff.mpr fun f _ ↦ AddSubgroup.mem_bot.mpr (Subsingleton.elim f 0)

/-- The Tate line `(tateLineBundleOf R).line 1 = (Spec k, 1)` is an even line object in
`ChowMotivesOf R` (its self-braiding is `+1`, with no Koszul sign). -/
theorem isEvenLineObject_tateLine_one :
    TauCeti.IsEvenLineObject ((tateLineBundleOf R).line 1) := by
  have hpre :
      TauCeti.IsEvenLineObject (⟨⟨AlgebraicGeometry.SmProj.spec k, 1⟩⟩ : ChowPreMotive R) := by
    rw [TauCeti.isEvenLineObject_iff]
    change (R.braidingIso
      ⟨AlgebraicGeometry.SmProj.spec k, 1⟩ ⟨AlgebraicGeometry.SmProj.spec k, 1⟩).hom = _
    rw [R.braiding_self, SmProj.prodCommIso_spec_hom, R.graphMap_id]
    rfl
  exact isEvenLineObject_map (embedPre R) hpre

/-- **Motivic Poincaré duality** in `ChowMotivesOf R`: for every `X : AlgebraicGeometry.SmProj k`,
the right dual of `motiveOf R X` is canonically isomorphic to
`(tateLineBundleOf R).twistObj (motiveOf R X) X.dim`. -/
noncomputable def motivePoincareDualityIso (X : AlgebraicGeometry.SmProj k) :
    (motiveOf R X)ᘁ ≅ (tateLineBundleOf R).twistObj (motiveOf R X) (X.dim : ℤ) :=
  let X₀ : ChowPreMotive R := ⟨⟨X, 0⟩⟩
  let prePD : X₀ᘁ ≅ X₀ ⊗ ⟨⟨AlgebraicGeometry.SmProj.spec k, (X.dim : ℤ)⟩⟩ :=
    eqToIso (congrArg (fun t ↦ (⟨⟨X, t⟩⟩ : ChowPreMotive R)) (sub_zero (X.dim : ℤ))) ≪≫
      ChowPreMotive.graphIso R (AlgebraicGeometry.SmProj.prodSpecIso X).symm (X.dim : ℤ) ≪≫
      eqToIso (congrArg (fun t ↦ (⟨⟨X.prod (AlgebraicGeometry.SmProj.spec k), t⟩⟩ :
        ChowPreMotive R)) (zero_add (X.dim : ℤ)).symm)
  ((toKaroubi (Mat_ (ChowPreMotive R))).mapRightDualIso
      ((Mat_.embedding (ChowPreMotive R)).obj X₀)).symm ≪≫
    (embedPre R).mapIso prePD ≪≫
    (Functor.Monoidal.μIso (embedPre R) X₀
      ⟨⟨AlgebraicGeometry.SmProj.spec k, (X.dim : ℤ)⟩⟩).symm

/-! ### 4. Base-Case and Sharpness Theorems (parameterized by `R`) -/

/-- **Nonvanishing (under standard Lean axioms)**: for every nonempty integral smooth projective
`k`-scheme `X`, its codimension-`0` motivic Chow group is nontrivial and `motiveOf R X` is not a
zero object. -/
theorem not_isZero_motiveOf (X : AlgebraicGeometry.SmProj k)
    [Nonempty X.scheme] [IsIntegral X.scheme] :
    Nontrivial ((tateLineBundleOf R).line 0 ⟶ motiveOf R X) ∧ ¬ IsZero (motiveOf R X) := by
  let e := motiveChowCycleLinearEquiv R X 0
  have hdim : (X.dim : ℤ) - 0 = (X.dim : ℤ) := sub_zero _
  let c : (tateLineBundleOf R).line 0 ⟶ motiveOf R X :=
    e.symm (rationalChowGroupCongr hdim.symm X.fundamentalRationalChowClass)
  have hc : c ≠ 0 := fun h0 ↦ by
    have h1 : rationalChowGroupCongr hdim.symm X.fundamentalRationalChowClass = 0 :=
      (e.apply_symm_apply _).symm.trans ((congrArg e h0).trans e.map_zero)
    have h2 : X.fundamentalRationalChowClass = 0 :=
      (rationalChowGroupCongr hdim.symm).injective (h1.trans (map_zero _).symm)
    exact X.fundamentalRationalChowClass_ne_zero h2
  exact ⟨⟨c, 0, hc⟩, fun hZ ↦ hc (hZ.eq_of_tgt c 0)⟩

/-- **Base case (under standard Lean axioms)**: for any `R : ChowCorrespondenceRing k`,
`motiveOf R (SmProj.spec k)` is nonzero, of abelian type, and Kimura finite-dimensional in
`ChowMotivesOf R`. -/
theorem isAbelianTypeMotive_motiveOf_spec :
    ¬ IsZero (motiveOf R (AlgebraicGeometry.SmProj.spec k)) ∧
      TauCeti.IsAbelianTypeMotive (curveChowMotivesOf R) (tateLineBundleOf R)
        (motiveOf R (AlgebraicGeometry.SmProj.spec k)) ∧
      TauCeti.IsKimuraFiniteDim (motiveOf R (AlgebraicGeometry.SmProj.spec k)) := by
  have h1 : (𝟙 (𝟙_ (ChowMotivesOf R))) ≠ 0 := fun h0 ↦ by
    have h := congrArg (unitEndLinearEquiv R) h0
    rw [unitEndLinearEquiv_id, map_zero] at h
    exact one_ne_zero h
  exact ⟨fun hZ ↦ h1 (hZ.eq_of_src _ _),
    TauCeti.IsAbelianTypeMotive.tensorUnit.of_iso ⟨(motiveSpecIso R).symm⟩,
    TauCeti.isEvenlyFiniteDim_tensorUnit.isKimuraFiniteDim.of_iso (motiveSpecIso R).symm⟩

private noncomputable def tensorPowTensorUnitIso {C : Type*} [Category* C] [MonoidalCategory C] :
    ∀ m : ℕ, TauCeti.tensorPow (𝟙_ C) m ≅ 𝟙_ C
  | 0 => Iso.refl (𝟙_ C)
  | m + 1 => whiskerLeftIso (𝟙_ C) (tensorPowTensorUnitIso m) ≪≫ λ_ (𝟙_ C)

/-- **Sharpness theorem (under standard Lean axioms) (even-dimension counterexample to odd
symmetrizer vanishing)**: on the `0`-dimensional (even-dimensional) variety `SmProj.spec k`, for
every `m : ℕ`, `TauCeti.symmetrizer (motiveOf R (SmProj.spec k)) m` does **not** lie in
`PaperLib.CategoryTheory.negligibleIdeal` (and in particular `motiveOf R (SmProj.spec k)` is not
oddly finite-dimensional). -/
theorem not_symmetrizer_mem_negligibleIdeal_motiveOf_spec (m : ℕ) :
    TauCeti.symmetrizer (motiveOf R (AlgebraicGeometry.SmProj.spec k)) m ∉
      (PaperLib.CategoryTheory.negligibleIdeal (ChowMotivesOf R)).hom
        (TauCeti.tensorPow (motiveOf R (AlgebraicGeometry.SmProj.spec k)) m)
        (TauCeti.tensorPow (motiveOf R (AlgebraicGeometry.SmProj.spec k)) m) := by
  intro hmem
  have hEven : TauCeti.IsEvenLineObject (motiveOf R (AlgebraicGeometry.SmProj.spec k)) :=
    TauCeti.isEvenLineObject_tensorUnit.of_iso (motiveSpecIso R).symm
  rw [hEven.symmetrizer_eq_id m] at hmem
  let e : TauCeti.tensorPow (motiveOf R (AlgebraicGeometry.SmProj.spec k)) m ≅
      𝟙_ (ChowMotivesOf R) :=
    tensorPowTensorUnitIso m
  have hid : 𝟙 (𝟙_ (ChowMotivesOf R)) ∈
      (PaperLib.CategoryTheory.negligibleIdeal (ChowMotivesOf R)).hom
        (𝟙_ (ChowMotivesOf R)) (𝟙_ (ChowMotivesOf R)) := by
    have hconj := (PaperLib.CategoryTheory.negligibleIdeal (ChowMotivesOf R)).comp_mem_left e.inv
      ((PaperLib.CategoryTheory.negligibleIdeal (ChowMotivesOf R)).comp_mem_right e.hom hmem)
    simpa using hconj
  rw [PaperLib.CategoryTheory.negligibleIdeal_hom_unit, AddSubgroup.mem_bot] at hid
  have h10 := congrArg (unitEndLinearEquiv R) hid
  rw [unitEndLinearEquiv_id, map_zero] at h10
  exact one_ne_zero h10

/-- `motiveOf R (SmProj.spec k)` is not oddly finite-dimensional in `ChowMotivesOf R`. -/
theorem not_isOddlyFiniteDim_motiveOf_spec :
    ¬ TauCeti.IsOddlyFiniteDim (motiveOf R (AlgebraicGeometry.SmProj.spec k)) := by
  rw [TauCeti.isOddlyFiniteDim_iff]
  rintro ⟨d, hd⟩
  refine not_symmetrizer_mem_negligibleIdeal_motiveOf_spec R (d + 1) ?_
  rw [hd]
  exact zero_mem _

end ChowMotivesAPI

end PaperLib.AlgebraicGeometry
