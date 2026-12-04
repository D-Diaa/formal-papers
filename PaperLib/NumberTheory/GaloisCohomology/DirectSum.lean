module

public import PaperLib.NumberTheory.GaloisCohomology.Defs

import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Isomorphism Invariance and Direct-Sum Decompositions in Galois Cohomology

This module establishes equivariant isomorphism invariance and binary direct-sum decompositions for
low-degree group cohomology invariants, Tate local duality, archimedean defects, and local and
global Euler–Poincaré characteristic classes on `Rep k G`:

1. **Isomorphism equivalences and product decompositions over commutative rings**: over any
   commutative ring `k`, any isomorphism `e : A ≅ B` in `Rep k G` induces $k$-linear equivalences on
   inhomogeneous $1$-cocycles and $1$-coboundaries
   (`GaloisCohomology.cocycles₁LinearEquivOfIso`,
   `GaloisCohomology.coboundaries₁LinearEquivOfIso`, complementing Mathlib's functorial
   isomorphisms on $G$-invariants, pulled-back invariants, and degree-$n$ group cohomology via
   `Rep.invariantsFunctor`, `Rep.resFunctor`, and `groupCohomology.functor`). For Mathlib's
   concrete binary biproduct `(Rep.binaryBicone A B).pt` on $A \times B$ equipped with the diagonal
   $G$-action `A.ρ.prod B.ρ`, coordinatewise projection and inclusion define canonical $k$-linear
   product equivalences on $G$-invariants (`GaloisCohomology.invariantsProdLinearEquiv`),
   $f$-pulled-back invariants (`GaloisCohomology.compInvariantsProdLinearEquiv`), $1$-cocycles
   (`GaloisCohomology.cocycles₁ProdLinearEquiv`), and $1$-coboundaries
   (`GaloisCohomology.coboundaries₁ProdLinearEquiv`), alongside `TauCeti`'s degree-$n$ group
   cohomology biproduct equivalence
   `CategoryTheory.Limits.BinaryBicone.IsBilimit.groupCohomologyProdEquiv` applied to
   `Rep.binaryBiconeIsBilimit A B`.
2. **Isomorphism invariance over fields**: over any field `k`, any isomorphism `e : A ≅ B` in
   `Rep k G` preserves all five low-degree Euler–Poincaré and archimedean invariants and preserves
   `GaloisCohomology.SatisfiesTateLocalDuality`, `GaloisCohomology.SatisfiesLocalEulerPoincare`,
   and `GaloisCohomology.SatisfiesGlobalEulerPoincare`.
3. **Finite-dimensionality, dimension additivity, and direct-sum closure**: over any field `k`,
   each associated space on `(Rep.binaryBicone A B).pt` is finite-dimensional over $k$ if and only
   if its summands for $A$ and $B$ are both finite-dimensional over $k$, all constituent dimensions
   and all five homological invariants decompose additively on `(Rep.binaryBicone A B).pt`, and all
   three `FiniteDimensional`-guarded homological classes are closed under
   `(Rep.binaryBicone A B).pt`.

## Main declarations

- `GaloisCohomology.cocycles₁LinearEquivOfIso`, `GaloisCohomology.coboundaries₁LinearEquivOfIso`:
  $k$-linear equivalences on $Z^1(G, -)$ and $B^1(G, -)$ induced by an isomorphism in `Rep k G`
  over any commutative ring `k`.
- `GaloisCohomology.invariantsProdLinearEquiv`, `GaloisCohomology.compInvariantsProdLinearEquiv`,
  `GaloisCohomology.cocycles₁ProdLinearEquiv`, `GaloisCohomology.coboundaries₁ProdLinearEquiv`:
  canonical $k$-linear product equivalences on `(Rep.binaryBicone A B).pt` for invariants,
  pulled-back invariants, $1$-cocycles, and $1$-coboundaries over any commutative ring `k`.
- `GaloisCohomology.localEulerPoincareChar_congr`, `GaloisCohomology.expectedLocalH1Dim_congr`,
  `GaloisCohomology.cocycleOneFormula_congr`, `GaloisCohomology.signedArchimedeanDefect_congr`,
  `GaloisCohomology.archimedeanDefect_congr`, `GaloisCohomology.satisfiesTateLocalDuality_congr`,
  `GaloisCohomology.satisfiesLocalEulerPoincare_congr`,
  `GaloisCohomology.satisfiesGlobalEulerPoincare_congr`: isomorphism invariance of all low-degree
  invariants and Euler–Poincaré / Tate duality classes.
- `GaloisCohomology.finiteDimensional_binaryBicone_V_iff`,
  `GaloisCohomology.finiteDimensional_groupCohomology_binaryBicone_iff`,
  `GaloisCohomology.localEulerPoincareChar_binaryBicone`,
  `GaloisCohomology.expectedLocalH1Dim_binaryBicone`,
  `GaloisCohomology.cocycleOneFormula_binaryBicone`,
  `GaloisCohomology.signedArchimedeanDefect_binaryBicone`,
  `GaloisCohomology.archimedeanDefect_binaryBicone`,
  `GaloisCohomology.satisfiesTateLocalDuality_binaryBicone`,
  `GaloisCohomology.satisfiesLocalEulerPoincare_binaryBicone`,
  `GaloisCohomology.satisfiesGlobalEulerPoincare_binaryBicone`: direct-sum finite-dimensionality
  characterizations, invariant additivity, and class closure on `(Rep.binaryBicone A B).pt`.
-/

@[expose] public section

namespace GaloisCohomology

section CommRingInvariantsProdEquiv

universe u v w

open CategoryTheory

variable {k : Type u} {G : Type v} [CommRing k] [Group G] (A B : Rep.{w} k G)

/-- Canonical $k$-linear isomorphism $(A \oplus B)^G \simeq_k A^G \times B^G$ on $G$-invariant
subspaces of the binary biproduct representation `(Rep.binaryBicone A B).pt` over any commutative
ring `k`. -/
def invariantsProdLinearEquiv :
    (Rep.binaryBicone A B).pt.ρ.invariants ≃ₗ[k] (A.ρ.invariants × B.ρ.invariants) where
  toFun x := (⟨x.1.1, fun g ↦ (Prod.ext_iff.mp (x.2 g)).1⟩,
    ⟨x.1.2, fun g ↦ (Prod.ext_iff.mp (x.2 g)).2⟩)
  map_add' x₁ x₂ := Prod.ext (Subtype.ext (by rfl)) (Subtype.ext (by rfl))
  map_smul' r x := Prod.ext (Subtype.ext (by rfl)) (Subtype.ext (by rfl))
  invFun y := ⟨(y.1.1, y.2.1), fun g ↦ Prod.ext (y.1.2 g) (y.2.2 g)⟩
  left_inv x := Subtype.ext (by rfl)
  right_inv y := Prod.ext (Subtype.ext (by rfl)) (Subtype.ext (by rfl))

/-- Definitional unfolding of `GaloisCohomology.invariantsProdLinearEquiv`. -/
lemma invariantsProdLinearEquiv_def :
    invariantsProdLinearEquiv A B =
      { toFun := fun x ↦ (⟨x.1.1, fun g ↦ (Prod.ext_iff.mp (x.2 g)).1⟩,
          ⟨x.1.2, fun g ↦ (Prod.ext_iff.mp (x.2 g)).2⟩)
        map_add' := fun x₁ x₂ ↦ Prod.ext (Subtype.ext (by rfl)) (Subtype.ext (by rfl))
        map_smul' := fun r x ↦ Prod.ext (Subtype.ext (by rfl)) (Subtype.ext (by rfl))
        invFun := fun y ↦ ⟨(y.1.1, y.2.1), fun g ↦ Prod.ext (y.1.2 g) (y.2.2 g)⟩
        left_inv := fun x ↦ Subtype.ext (by rfl)
        right_inv := fun y ↦ Prod.ext (Subtype.ext (by rfl)) (Subtype.ext (by rfl)) } := rfl

/-- Forward coordinate projection of `GaloisCohomology.invariantsProdLinearEquiv`. -/
@[simp, grind =]
lemma invariantsProdLinearEquiv_apply (x : (Rep.binaryBicone A B).pt.ρ.invariants) :
    invariantsProdLinearEquiv A B x =
      (⟨x.1.1, fun g ↦ (Prod.ext_iff.mp (x.2 g)).1⟩,
        ⟨x.1.2, fun g ↦ (Prod.ext_iff.mp (x.2 g)).2⟩) := rfl

/-- Inverse pairing of `GaloisCohomology.invariantsProdLinearEquiv` in `(A ⊕ B).V`. -/
@[simp, grind =]
lemma invariantsProdLinearEquiv_symm_apply (y : A.ρ.invariants × B.ρ.invariants) :
    ((invariantsProdLinearEquiv A B).symm y : (Rep.binaryBicone A B).pt.V) = (y.1.1, y.2.1) := rfl

/-- Canonical $k$-linear isomorphism
$(f^*(A \oplus B))^{G_v} \simeq_k (f^* A)^{G_v} \times (f^* B)^{G_v}$ on pulled-back $G_v$-invariant
subspaces of `(Rep.binaryBicone A B).pt` along any group homomorphism $f : G_v \to* G$ over any
commutative ring `k`. -/
def compInvariantsProdLinearEquiv {Gv : Type*} [Group Gv] (f : Gv →* G) :
    Representation.invariants ((Rep.binaryBicone A B).pt.ρ.comp f) ≃ₗ[k]
      (Representation.invariants (A.ρ.comp f) × Representation.invariants (B.ρ.comp f)) where
  toFun x := (⟨x.1.1, fun g ↦ (Prod.ext_iff.mp (x.2 g)).1⟩,
    ⟨x.1.2, fun g ↦ (Prod.ext_iff.mp (x.2 g)).2⟩)
  map_add' x₁ x₂ := Prod.ext (Subtype.ext (by rfl)) (Subtype.ext (by rfl))
  map_smul' r x := Prod.ext (Subtype.ext (by rfl)) (Subtype.ext (by rfl))
  invFun y := ⟨(y.1.1, y.2.1), fun g ↦ Prod.ext (y.1.2 g) (y.2.2 g)⟩
  left_inv x := Subtype.ext (by rfl)
  right_inv y := Prod.ext (Subtype.ext (by rfl)) (Subtype.ext (by rfl))

/-- Definitional unfolding of `GaloisCohomology.compInvariantsProdLinearEquiv`. -/
lemma compInvariantsProdLinearEquiv_def {Gv : Type*} [Group Gv] (f : Gv →* G) :
    compInvariantsProdLinearEquiv A B f =
      { toFun := fun x ↦ (⟨x.1.1, fun g ↦ (Prod.ext_iff.mp (x.2 g)).1⟩,
          ⟨x.1.2, fun g ↦ (Prod.ext_iff.mp (x.2 g)).2⟩)
        map_add' := fun x₁ x₂ ↦ Prod.ext (Subtype.ext (by rfl)) (Subtype.ext (by rfl))
        map_smul' := fun r x ↦ Prod.ext (Subtype.ext (by rfl)) (Subtype.ext (by rfl))
        invFun := fun y ↦ ⟨(y.1.1, y.2.1), fun g ↦ Prod.ext (y.1.2 g) (y.2.2 g)⟩
        left_inv := fun x ↦ Subtype.ext (by rfl)
        right_inv := fun y ↦ Prod.ext (Subtype.ext (by rfl)) (Subtype.ext (by rfl)) } := rfl

/-- Forward coordinate projection of `GaloisCohomology.compInvariantsProdLinearEquiv`. -/
@[simp, grind =]
lemma compInvariantsProdLinearEquiv_apply {Gv : Type*} [Group Gv] (f : Gv →* G)
    (x : Representation.invariants ((Rep.binaryBicone A B).pt.ρ.comp f)) :
    compInvariantsProdLinearEquiv A B f x =
      (⟨x.1.1, fun g ↦ (Prod.ext_iff.mp (x.2 g)).1⟩,
        ⟨x.1.2, fun g ↦ (Prod.ext_iff.mp (x.2 g)).2⟩) := rfl

/-- Inverse pairing of `GaloisCohomology.compInvariantsProdLinearEquiv` in `(A ⊕ B).V`. -/
@[simp, grind =]
lemma compInvariantsProdLinearEquiv_symm_apply {Gv : Type*} [Group Gv] (f : Gv →* G)
    (y : Representation.invariants (A.ρ.comp f) × Representation.invariants (B.ρ.comp f)) :
    ((compInvariantsProdLinearEquiv A B f).symm y : (Rep.binaryBicone A B).pt.V) =
      (y.1.1, y.2.1) := rfl

end CommRingInvariantsProdEquiv

section CommRingCocycleEquiv

universe u

open CategoryTheory groupCohomology

variable {k G : Type u} [CommRing k] [Group G]

/-- The $k$-linear isomorphism $Z^1(G, A) \simeq_k Z^1(G, B)$ on inhomogeneous $1$-cocycles induced
by an isomorphism $e : A \cong B$ in `Rep k G` over any commutative ring `k`. -/
def cocycles₁LinearEquivOfIso {A B : Rep.{u} k G} (e : A ≅ B) :
    cocycles₁ A ≃ₗ[k] cocycles₁ B where
  toFun c := ⟨fun g ↦ e.hom.hom (c g), (mem_cocycles₁_iff _).mpr fun g h ↦ by
    have hgh : c (g * h) = A.ρ g (c h) + c g := ((mem_cocycles₁_iff c.1).mp c.2) g h
    rw [hgh, map_add, Rep.hom_comm_apply]⟩
  map_add' c₁ c₂ := cocycles₁_ext fun g ↦ map_add e.hom.hom (c₁ g) (c₂ g)
  map_smul' r c := cocycles₁_ext fun g ↦ map_smul e.hom.hom r (c g)
  invFun c := ⟨fun g ↦ e.inv.hom (c g), (mem_cocycles₁_iff _).mpr fun g h ↦ by
    have hgh : c (g * h) = B.ρ g (c h) + c g := ((mem_cocycles₁_iff c.1).mp c.2) g h
    rw [hgh, map_add, Rep.hom_comm_apply]⟩
  left_inv c := cocycles₁_ext fun g ↦ ConcreteCategory.congr_hom e.hom_inv_id (c g)
  right_inv c := cocycles₁_ext fun g ↦ ConcreteCategory.congr_hom e.inv_hom_id (c g)

/-- Definitional unfolding of `GaloisCohomology.cocycles₁LinearEquivOfIso`. -/
lemma cocycles₁LinearEquivOfIso_def {A B : Rep.{u} k G} (e : A ≅ B) :
    cocycles₁LinearEquivOfIso e =
      { toFun := fun c ↦ ⟨fun g ↦ e.hom.hom (c g), (mem_cocycles₁_iff _).mpr fun g h ↦ by
          have hgh : c (g * h) = A.ρ g (c h) + c g := ((mem_cocycles₁_iff c.1).mp c.2) g h
          rw [hgh, map_add, Rep.hom_comm_apply]⟩
        map_add' := fun c₁ c₂ ↦ cocycles₁_ext fun g ↦ map_add e.hom.hom (c₁ g) (c₂ g)
        map_smul' := fun r c ↦ cocycles₁_ext fun g ↦ map_smul e.hom.hom r (c g)
        invFun := fun c ↦ ⟨fun g ↦ e.inv.hom (c g), (mem_cocycles₁_iff _).mpr fun g h ↦ by
          have hgh : c (g * h) = B.ρ g (c h) + c g := ((mem_cocycles₁_iff c.1).mp c.2) g h
          rw [hgh, map_add, Rep.hom_comm_apply]⟩
        left_inv := fun c ↦ cocycles₁_ext fun g ↦ ConcreteCategory.congr_hom e.hom_inv_id (c g)
        right_inv := fun c ↦
          cocycles₁_ext fun g ↦ ConcreteCategory.congr_hom e.inv_hom_id (c g) } := rfl

/-- Pointwise evaluation of `GaloisCohomology.cocycles₁LinearEquivOfIso`. -/
@[simp, grind =]
lemma cocycles₁LinearEquivOfIso_apply {A B : Rep.{u} k G} (e : A ≅ B) (c : cocycles₁ A) (g : G) :
    cocycles₁LinearEquivOfIso e c g = e.hom.hom (c g) := rfl

/-- Pointwise inverse evaluation of `GaloisCohomology.cocycles₁LinearEquivOfIso`. -/
@[simp, grind =]
lemma cocycles₁LinearEquivOfIso_symm_apply {A B : Rep.{u} k G} (e : A ≅ B) (c : cocycles₁ B)
    (g : G) :
    (cocycles₁LinearEquivOfIso e).symm c g = e.inv.hom (c g) := rfl

/-- Identity functoriality of `GaloisCohomology.cocycles₁LinearEquivOfIso`. -/
@[simp, grind =]
lemma cocycles₁LinearEquivOfIso_refl (A : Rep.{u} k G) :
    cocycles₁LinearEquivOfIso (Iso.refl A) = LinearEquiv.refl k (cocycles₁ A) := by
  ext c g
  rfl

/-- Composition functoriality of `GaloisCohomology.cocycles₁LinearEquivOfIso`. -/
@[simp, grind =]
lemma cocycles₁LinearEquivOfIso_trans {A B C : Rep.{u} k G} (e₁ : A ≅ B) (e₂ : B ≅ C) :
    cocycles₁LinearEquivOfIso (e₁ ≪≫ e₂) =
      (cocycles₁LinearEquivOfIso e₁).trans (cocycles₁LinearEquivOfIso e₂) := by
  ext c g
  rfl

/-- The $k$-linear isomorphism $B^1(G, A) \simeq_k B^1(G, B)$ on inhomogeneous $1$-coboundaries
induced by an isomorphism $e : A \cong B$ in `Rep k G` over any commutative ring `k`. -/
def coboundaries₁LinearEquivOfIso {A B : Rep.{u} k G} (e : A ≅ B) :
    coboundaries₁ A ≃ₗ[k] coboundaries₁ B where
  toFun c := ⟨fun g ↦ e.hom.hom (c g), by
    rcases c.2 with ⟨a, ha⟩
    refine ⟨e.hom.hom a, funext fun g ↦ ?_⟩
    have hga : A.ρ g a - a = c g := congrFun ha g
    calc
      B.ρ g (e.hom.hom a) - e.hom.hom a = e.hom.hom (A.ρ g a - a) := by
        rw [map_sub, Rep.hom_comm_apply]
      _ = e.hom.hom (c g) := congrArg e.hom.hom hga⟩
  map_add' c₁ c₂ := coboundaries₁_ext fun g ↦ map_add e.hom.hom (c₁ g) (c₂ g)
  map_smul' r c := coboundaries₁_ext fun g ↦ map_smul e.hom.hom r (c g)
  invFun c := ⟨fun g ↦ e.inv.hom (c g), by
    rcases c.2 with ⟨b, hb⟩
    refine ⟨e.inv.hom b, funext fun g ↦ ?_⟩
    have hgb : B.ρ g b - b = c g := congrFun hb g
    calc
      A.ρ g (e.inv.hom b) - e.inv.hom b = e.inv.hom (B.ρ g b - b) := by
        rw [map_sub, Rep.hom_comm_apply]
      _ = e.inv.hom (c g) := congrArg e.inv.hom hgb⟩
  left_inv c := coboundaries₁_ext fun g ↦ ConcreteCategory.congr_hom e.hom_inv_id (c g)
  right_inv c := coboundaries₁_ext fun g ↦ ConcreteCategory.congr_hom e.inv_hom_id (c g)

/-- Definitional unfolding of `GaloisCohomology.coboundaries₁LinearEquivOfIso`. -/
lemma coboundaries₁LinearEquivOfIso_def {A B : Rep.{u} k G} (e : A ≅ B) :
    coboundaries₁LinearEquivOfIso e =
      { toFun := fun c ↦ ⟨fun g ↦ e.hom.hom (c g), by
          rcases c.2 with ⟨a, ha⟩
          refine ⟨e.hom.hom a, funext fun g ↦ ?_⟩
          have hga : A.ρ g a - a = c g := congrFun ha g
          calc
            B.ρ g (e.hom.hom a) - e.hom.hom a = e.hom.hom (A.ρ g a - a) := by
              rw [map_sub, Rep.hom_comm_apply]
            _ = e.hom.hom (c g) := congrArg e.hom.hom hga⟩
        map_add' := fun c₁ c₂ ↦ coboundaries₁_ext fun g ↦ map_add e.hom.hom (c₁ g) (c₂ g)
        map_smul' := fun r c ↦ coboundaries₁_ext fun g ↦ map_smul e.hom.hom r (c g)
        invFun := fun c ↦ ⟨fun g ↦ e.inv.hom (c g), by
          rcases c.2 with ⟨b, hb⟩
          refine ⟨e.inv.hom b, funext fun g ↦ ?_⟩
          have hgb : B.ρ g b - b = c g := congrFun hb g
          calc
            A.ρ g (e.inv.hom b) - e.inv.hom b = e.inv.hom (B.ρ g b - b) := by
              rw [map_sub, Rep.hom_comm_apply]
            _ = e.inv.hom (c g) := congrArg e.inv.hom hgb⟩
        left_inv := fun c ↦ coboundaries₁_ext fun g ↦ ConcreteCategory.congr_hom e.hom_inv_id (c g)
        right_inv := fun c ↦
          coboundaries₁_ext fun g ↦ ConcreteCategory.congr_hom e.inv_hom_id (c g) } := rfl

/-- Pointwise evaluation of `GaloisCohomology.coboundaries₁LinearEquivOfIso`. -/
@[simp, grind =]
lemma coboundaries₁LinearEquivOfIso_apply {A B : Rep.{u} k G} (e : A ≅ B) (c : coboundaries₁ A)
    (g : G) :
    coboundaries₁LinearEquivOfIso e c g = e.hom.hom (c g) := rfl

/-- Pointwise inverse evaluation of `GaloisCohomology.coboundaries₁LinearEquivOfIso`. -/
@[simp, grind =]
lemma coboundaries₁LinearEquivOfIso_symm_apply {A B : Rep.{u} k G} (e : A ≅ B)
    (c : coboundaries₁ B) (g : G) :
    (coboundaries₁LinearEquivOfIso e).symm c g = e.inv.hom (c g) := rfl

/-- Identity functoriality of `GaloisCohomology.coboundaries₁LinearEquivOfIso`. -/
@[simp, grind =]
lemma coboundaries₁LinearEquivOfIso_refl (A : Rep.{u} k G) :
    coboundaries₁LinearEquivOfIso (Iso.refl A) = LinearEquiv.refl k (coboundaries₁ A) := by
  ext c g
  rfl

/-- Composition functoriality of `GaloisCohomology.coboundaries₁LinearEquivOfIso`. -/
@[simp, grind =]
lemma coboundaries₁LinearEquivOfIso_trans {A B C : Rep.{u} k G} (e₁ : A ≅ B) (e₂ : B ≅ C) :
    coboundaries₁LinearEquivOfIso (e₁ ≪≫ e₂) =
      (coboundaries₁LinearEquivOfIso e₁).trans (coboundaries₁LinearEquivOfIso e₂) := by
  ext c g
  rfl

/-- Canonical $k$-linear isomorphism $Z^1(G, A \oplus B) \simeq_k Z^1(G, A) \times Z^1(G, B)$ on
inhomogeneous $1$-cocycle spaces of `(Rep.binaryBicone A B).pt` over any commutative ring `k`. -/
def cocycles₁ProdLinearEquiv (A B : Rep.{u} k G) :
    cocycles₁ (Rep.binaryBicone A B).pt ≃ₗ[k] (cocycles₁ A × cocycles₁ B) where
  toFun c :=
    (⟨fun g ↦ (c g).1, (mem_cocycles₁_iff _).mpr fun g h ↦
        (Prod.ext_iff.mp (((mem_cocycles₁_iff c.1).mp c.2) g h)).1⟩,
     ⟨fun g ↦ (c g).2, (mem_cocycles₁_iff _).mpr fun g h ↦
        (Prod.ext_iff.mp (((mem_cocycles₁_iff c.1).mp c.2) g h)).2⟩)
  map_add' c₁ c₂ := Prod.ext (cocycles₁_ext fun g ↦ by rfl) (cocycles₁_ext fun g ↦ by rfl)
  map_smul' r c := Prod.ext (cocycles₁_ext fun g ↦ by rfl) (cocycles₁_ext fun g ↦ by rfl)
  invFun p :=
    ⟨fun g ↦ (p.1 g, p.2 g), (mem_cocycles₁_iff _).mpr fun g h ↦
      Prod.ext (((mem_cocycles₁_iff p.1.1).mp p.1.2) g h)
        (((mem_cocycles₁_iff p.2.1).mp p.2.2) g h)⟩
  left_inv c := cocycles₁_ext fun g ↦ Prod.eta (c g)
  right_inv p := Prod.ext (cocycles₁_ext fun g ↦ by rfl) (cocycles₁_ext fun g ↦ by rfl)

/-- Definitional unfolding of `GaloisCohomology.cocycles₁ProdLinearEquiv`. -/
lemma cocycles₁ProdLinearEquiv_def (A B : Rep.{u} k G) :
    cocycles₁ProdLinearEquiv A B =
      { toFun := fun c ↦
          (⟨fun g ↦ (c g).1, (mem_cocycles₁_iff _).mpr fun g h ↦
              (Prod.ext_iff.mp (((mem_cocycles₁_iff c.1).mp c.2) g h)).1⟩,
           ⟨fun g ↦ (c g).2, (mem_cocycles₁_iff _).mpr fun g h ↦
              (Prod.ext_iff.mp (((mem_cocycles₁_iff c.1).mp c.2) g h)).2⟩)
        map_add' := fun c₁ c₂ ↦
          Prod.ext (cocycles₁_ext fun g ↦ by rfl) (cocycles₁_ext fun g ↦ by rfl)
        map_smul' := fun r c ↦
          Prod.ext (cocycles₁_ext fun g ↦ by rfl) (cocycles₁_ext fun g ↦ by rfl)
        invFun := fun p ↦
          ⟨fun g ↦ (p.1 g, p.2 g), (mem_cocycles₁_iff _).mpr fun g h ↦
            Prod.ext (((mem_cocycles₁_iff p.1.1).mp p.1.2) g h)
              (((mem_cocycles₁_iff p.2.1).mp p.2.2) g h)⟩
        left_inv := fun c ↦ cocycles₁_ext fun g ↦ Prod.eta (c g)
        right_inv := fun p ↦
          Prod.ext (cocycles₁_ext fun g ↦ by rfl) (cocycles₁_ext fun g ↦ by rfl) } := rfl

/-- Forward coordinate projection of `GaloisCohomology.cocycles₁ProdLinearEquiv`. -/
@[simp, grind =]
lemma cocycles₁ProdLinearEquiv_apply (A B : Rep.{u} k G)
    (c : cocycles₁ (Rep.binaryBicone A B).pt) :
    cocycles₁ProdLinearEquiv A B c =
      (⟨fun g ↦ (c g).1, (mem_cocycles₁_iff _).mpr fun g h ↦
          (Prod.ext_iff.mp (((mem_cocycles₁_iff c.1).mp c.2) g h)).1⟩,
       ⟨fun g ↦ (c g).2, (mem_cocycles₁_iff _).mpr fun g h ↦
          (Prod.ext_iff.mp (((mem_cocycles₁_iff c.1).mp c.2) g h)).2⟩) := rfl

/-- Inverse coordinate pairing of `GaloisCohomology.cocycles₁ProdLinearEquiv`. -/
@[simp, grind =]
lemma cocycles₁ProdLinearEquiv_symm_apply (A B : Rep.{u} k G)
    (p : cocycles₁ A × cocycles₁ B) (g : G) :
    (cocycles₁ProdLinearEquiv A B).symm p g = (p.1 g, p.2 g) := rfl

/-- Canonical $k$-linear isomorphism $B^1(G, A \oplus B) \simeq_k B^1(G, A) \times B^1(G, B)$ on
inhomogeneous $1$-coboundary spaces of `(Rep.binaryBicone A B).pt` over any commutative ring `k`. -/
def coboundaries₁ProdLinearEquiv (A B : Rep.{u} k G) :
    coboundaries₁ (Rep.binaryBicone A B).pt ≃ₗ[k] (coboundaries₁ A × coboundaries₁ B) where
  toFun c :=
    (⟨fun g ↦ (c g).1, by
        rcases c.2 with ⟨ab, hab⟩
        exact ⟨ab.1, funext fun g ↦ (Prod.ext_iff.mp (congrFun hab g)).1⟩⟩,
     ⟨fun g ↦ (c g).2, by
        rcases c.2 with ⟨ab, hab⟩
        exact ⟨ab.2, funext fun g ↦ (Prod.ext_iff.mp (congrFun hab g)).2⟩⟩)
  map_add' c₁ c₂ := Prod.ext (coboundaries₁_ext fun g ↦ by rfl) (coboundaries₁_ext fun g ↦ by rfl)
  map_smul' r c := Prod.ext (coboundaries₁_ext fun g ↦ by rfl) (coboundaries₁_ext fun g ↦ by rfl)
  invFun p :=
    ⟨fun g ↦ (p.1 g, p.2 g), by
      rcases p.1.2 with ⟨a, ha⟩
      rcases p.2.2 with ⟨b, hb⟩
      exact ⟨(a, b), funext fun g ↦ Prod.ext (congrFun ha g) (congrFun hb g)⟩⟩
  left_inv c := coboundaries₁_ext fun g ↦ Prod.eta (c g)
  right_inv p := Prod.ext (coboundaries₁_ext fun g ↦ by rfl) (coboundaries₁_ext fun g ↦ by rfl)

/-- Definitional unfolding of `GaloisCohomology.coboundaries₁ProdLinearEquiv`. -/
lemma coboundaries₁ProdLinearEquiv_def (A B : Rep.{u} k G) :
    coboundaries₁ProdLinearEquiv A B =
      { toFun := fun c ↦
          (⟨fun g ↦ (c g).1, by
              rcases c.2 with ⟨ab, hab⟩
              exact ⟨ab.1, funext fun g ↦ (Prod.ext_iff.mp (congrFun hab g)).1⟩⟩,
           ⟨fun g ↦ (c g).2, by
              rcases c.2 with ⟨ab, hab⟩
              exact ⟨ab.2, funext fun g ↦ (Prod.ext_iff.mp (congrFun hab g)).2⟩⟩)
        map_add' := fun c₁ c₂ ↦
          Prod.ext (coboundaries₁_ext fun g ↦ by rfl) (coboundaries₁_ext fun g ↦ by rfl)
        map_smul' := fun r c ↦
          Prod.ext (coboundaries₁_ext fun g ↦ by rfl) (coboundaries₁_ext fun g ↦ by rfl)
        invFun := fun p ↦
          ⟨fun g ↦ (p.1 g, p.2 g), by
            rcases p.1.2 with ⟨a, ha⟩
            rcases p.2.2 with ⟨b, hb⟩
            exact ⟨(a, b), funext fun g ↦ Prod.ext (congrFun ha g) (congrFun hb g)⟩⟩
        left_inv := fun c ↦ coboundaries₁_ext fun g ↦ Prod.eta (c g)
        right_inv := fun p ↦
          Prod.ext (coboundaries₁_ext fun g ↦ by rfl) (coboundaries₁_ext fun g ↦ by rfl) } := rfl

/-- Forward coordinate projection of `GaloisCohomology.coboundaries₁ProdLinearEquiv`. -/
@[simp, grind =]
lemma coboundaries₁ProdLinearEquiv_apply (A B : Rep.{u} k G)
    (c : coboundaries₁ (Rep.binaryBicone A B).pt) :
    coboundaries₁ProdLinearEquiv A B c =
      (⟨fun g ↦ (c g).1, by
          rcases c.2 with ⟨ab, hab⟩
          exact ⟨ab.1, funext fun g ↦ (Prod.ext_iff.mp (congrFun hab g)).1⟩⟩,
       ⟨fun g ↦ (c g).2, by
          rcases c.2 with ⟨ab, hab⟩
          exact ⟨ab.2, funext fun g ↦ (Prod.ext_iff.mp (congrFun hab g)).2⟩⟩) := rfl

/-- Inverse coordinate pairing of `GaloisCohomology.coboundaries₁ProdLinearEquiv`. -/
@[simp, grind =]
lemma coboundaries₁ProdLinearEquiv_symm_apply (A B : Rep.{u} k G)
    (p : coboundaries₁ A × coboundaries₁ B) (g : G) :
    (coboundaries₁ProdLinearEquiv A B).symm p g = (p.1 g, p.2 g) := rfl

end CommRingCocycleEquiv

section IsomorphismInvariance

universe u

open CategoryTheory groupCohomology

variable {k G : Type u} [Field k] [Group G]

private lemma finrank_carrier_congr {A B : Rep.{u} k G} (e : A ≅ B) :
    Module.finrank k A.V = Module.finrank k B.V :=
  ((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).mapIso e).toLinearEquiv.finrank_eq

private lemma finiteDimensional_carrier_congr_iff {A B : Rep.{u} k G} (e : A ≅ B) :
    FiniteDimensional k A.V ↔ FiniteDimensional k B.V :=
  Module.Finite.equiv_iff ((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).mapIso e).toLinearEquiv

private lemma finrank_groupCohomology_congr {A B : Rep.{u} k G} (e : A ≅ B) (n : ℕ) :
    Module.finrank k (groupCohomology A n) = Module.finrank k (groupCohomology B n) :=
  ((groupCohomology.functor k G n).mapIso e).toLinearEquiv.finrank_eq

private lemma finiteDimensional_groupCohomology_congr_iff {A B : Rep.{u} k G} (e : A ≅ B) (n : ℕ) :
    FiniteDimensional k (groupCohomology A n) ↔ FiniteDimensional k (groupCohomology B n) :=
  Module.Finite.equiv_iff ((groupCohomology.functor k G n).mapIso e).toLinearEquiv

private lemma finrank_comp_invariants_congr {Gv : Type u} [Group Gv]
    {A B : Rep.{u} k G} (e : A ≅ B) (f : Gv →* G) :
    Module.finrank k (Representation.invariants (A.ρ.comp f)) =
      Module.finrank k (Representation.invariants (B.ρ.comp f)) :=
  ((Rep.resFunctor f ⋙ Rep.invariantsFunctor k Gv).mapIso e).toLinearEquiv.finrank_eq

/-- Isomorphism invariance of `GaloisCohomology.localEulerPoincareChar` along `e : A ≅ B` in
`Rep k G`. -/
theorem localEulerPoincareChar_congr {A B : Rep.{u} k G} (e : A ≅ B) :
    localEulerPoincareChar A = localEulerPoincareChar B := by
  simp only [localEulerPoincareChar_apply, finrank_groupCohomology_congr e]

/-- Isomorphism invariance of `GaloisCohomology.expectedLocalH1Dim` along `e : A ≅ B` in
`Rep k G`. -/
theorem expectedLocalH1Dim_congr {A B : Rep.{u} k G} (e : A ≅ B) (localDegree : ℕ) :
    expectedLocalH1Dim A localDegree = expectedLocalH1Dim B localDegree := by
  simp only [expectedLocalH1Dim_apply, finrank_groupCohomology_congr e, finrank_carrier_congr e]

/-- Isomorphism invariance of `GaloisCohomology.cocycleOneFormula` along `e : A ≅ B` in
`Rep k G`. -/
theorem cocycleOneFormula_congr {A B : Rep.{u} k G} (e : A ≅ B) :
    cocycleOneFormula A = cocycleOneFormula B := by
  simp only [cocycleOneFormula_apply, finrank_groupCohomology_congr e, finrank_carrier_congr e]

/-- Isomorphism invariance of `GaloisCohomology.SatisfiesTateLocalDuality` in both representation
arguments along isomorphisms `eA : A₁ ≅ A₂` and `eD : D₁ ≅ D₂` in `Rep k G`. -/
theorem satisfiesTateLocalDuality_congr {A₁ A₂ D₁ D₂ : Rep.{u} k G}
    (eA : A₁ ≅ A₂) (eD : D₁ ≅ D₂) :
    SatisfiesTateLocalDuality A₁ D₁ ↔ SatisfiesTateLocalDuality A₂ D₂ := by
  simp only [satisfiesTateLocalDuality_iff, finiteDimensional_groupCohomology_congr_iff eA 2,
    finiteDimensional_groupCohomology_congr_iff eD 0, finrank_groupCohomology_congr eA 2,
    finrank_groupCohomology_congr eD 0]

/-- Isomorphism invariance of `GaloisCohomology.SatisfiesLocalEulerPoincare` along `e : A ≅ B` in
`Rep k G`. -/
theorem satisfiesLocalEulerPoincare_congr {A B : Rep.{u} k G} (e : A ≅ B) (localDegree : ℕ) :
    SatisfiesLocalEulerPoincare A localDegree ↔ SatisfiesLocalEulerPoincare B localDegree := by
  simp only [satisfiesLocalEulerPoincare_iff, finiteDimensional_carrier_congr_iff e,
    finiteDimensional_groupCohomology_congr_iff e, finrank_groupCohomology_congr e,
    finrank_carrier_congr e]

/-- Isomorphism invariance of `GaloisCohomology.signedArchimedeanDefect` along `e : A ≅ B` in
`Rep k G`. -/
theorem signedArchimedeanDefect_congr {Gv : Type u} [Group Gv] {A B : Rep.{u} k G}
    (e : A ≅ B) (f : Gv →* G) (realPlaceCount : ℕ) :
    signedArchimedeanDefect A f realPlaceCount = signedArchimedeanDefect B f realPlaceCount := by
  simp only [signedArchimedeanDefect_apply, finrank_carrier_congr e,
    finrank_comp_invariants_congr e f]

/-- Isomorphism invariance of `GaloisCohomology.archimedeanDefect` along `e : A ≅ B` in
`Rep k G`. -/
theorem archimedeanDefect_congr {Gv : Type u} [Group Gv] {A B : Rep.{u} k G}
    (e : A ≅ B) (f : Gv →* G) (realPlaceCount : ℕ) :
    archimedeanDefect A f realPlaceCount = archimedeanDefect B f realPlaceCount := by
  simp only [archimedeanDefect_apply, finrank_carrier_congr e, finrank_comp_invariants_congr e f]

/-- Isomorphism invariance of `GaloisCohomology.SatisfiesGlobalEulerPoincare` along `e : A ≅ B` in
`Rep k G`. -/
theorem satisfiesGlobalEulerPoincare_congr {Gv : Type u} [Group Gv] {A B : Rep.{u} k G}
    (e : A ≅ B) (f : Gv →* G) (realPlaceCount : ℕ) :
    SatisfiesGlobalEulerPoincare A f realPlaceCount ↔
      SatisfiesGlobalEulerPoincare B f realPlaceCount := by
  simp only [satisfiesGlobalEulerPoincare_iff_signedArchimedeanDefect,
    finiteDimensional_carrier_congr_iff e, finiteDimensional_groupCohomology_congr_iff e,
    finrank_groupCohomology_congr e, signedArchimedeanDefect_congr e f realPlaceCount]

end IsomorphismInvariance

section DirectSumAdditivityAndClosure

universe u

open CategoryTheory groupCohomology

variable {k G : Type u} [Field k] [Group G] (A B : Rep.{u} k G)

private lemma finiteDimensional_prod_iff {U W : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup W] [Module k W] :
    FiniteDimensional k (U × W) ↔ FiniteDimensional k U ∧ FiniteDimensional k W :=
  ⟨fun _ ↦ ⟨Module.Finite.of_surjective (LinearMap.fst k U W) Prod.fst_surjective,
      Module.Finite.of_surjective (LinearMap.snd k U W) Prod.snd_surjective⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

private lemma finiteDimensional_of_prodLinearEquiv_iff {X U W : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    (e : X ≃ₗ[k] (U × W)) :
    FiniteDimensional k X ↔ FiniteDimensional k U ∧ FiniteDimensional k W :=
  (Module.Finite.equiv_iff e).trans finiteDimensional_prod_iff

/-- The underlying representation space of `(Rep.binaryBicone A B).pt` is finite-dimensional over
$k$ if and only if both $A$ and $B$ are finite-dimensional over $k$. -/
theorem finiteDimensional_binaryBicone_V_iff :
    FiniteDimensional k (Rep.binaryBicone A B).pt.V ↔
      FiniteDimensional k A.V ∧ FiniteDimensional k B.V :=
  finiteDimensional_prod_iff

/-- The $G$-invariant subspace of `(Rep.binaryBicone A B).pt` is finite-dimensional over $k$ if and
only if both $A^G$ and $B^G$ are finite-dimensional over $k$. -/
theorem finiteDimensional_invariants_binaryBicone_iff :
    FiniteDimensional k (Rep.binaryBicone A B).pt.ρ.invariants ↔
      FiniteDimensional k A.ρ.invariants ∧ FiniteDimensional k B.ρ.invariants :=
  finiteDimensional_of_prodLinearEquiv_iff (invariantsProdLinearEquiv A B)

/-- For any group homomorphism $f : G_v \to* G$, the pulled-back $G_v$-invariant subspace of
`(Rep.binaryBicone A B).pt` is finite-dimensional over $k$ if and only if both $(f^* A)^{G_v}$ and
$(f^* B)^{G_v}$ are finite-dimensional over $k$. -/
theorem finiteDimensional_comp_invariants_binaryBicone_iff {Gv : Type*} [Group Gv] (f : Gv →* G) :
    FiniteDimensional k (Representation.invariants ((Rep.binaryBicone A B).pt.ρ.comp f)) ↔
      FiniteDimensional k (Representation.invariants (A.ρ.comp f)) ∧
        FiniteDimensional k (Representation.invariants (B.ρ.comp f)) :=
  finiteDimensional_of_prodLinearEquiv_iff (compInvariantsProdLinearEquiv A B f)

/-- The inhomogeneous $1$-cocycle space $Z^1(G, A \oplus B)$ of `(Rep.binaryBicone A B).pt` is
finite-dimensional over $k$ if and only if both $Z^1(G, A)$ and $Z^1(G, B)$ are finite-dimensional
over $k$. -/
theorem finiteDimensional_cocycles₁_binaryBicone_iff :
    FiniteDimensional k (cocycles₁ (Rep.binaryBicone A B).pt) ↔
      FiniteDimensional k (cocycles₁ A) ∧ FiniteDimensional k (cocycles₁ B) :=
  finiteDimensional_of_prodLinearEquiv_iff (cocycles₁ProdLinearEquiv A B)

/-- The inhomogeneous $1$-coboundary space $B^1(G, A \oplus B)$ of `(Rep.binaryBicone A B).pt` is
finite-dimensional over $k$ if and only if both $B^1(G, A)$ and $B^1(G, B)$ are finite-dimensional
over $k$. -/
theorem finiteDimensional_coboundaries₁_binaryBicone_iff :
    FiniteDimensional k (coboundaries₁ (Rep.binaryBicone A B).pt) ↔
      FiniteDimensional k (coboundaries₁ A) ∧ FiniteDimensional k (coboundaries₁ B) :=
  finiteDimensional_of_prodLinearEquiv_iff (coboundaries₁ProdLinearEquiv A B)

/-- In every degree $n \in \mathbb{N}$, $H^n(G, A \oplus B)$ of `(Rep.binaryBicone A B).pt` is
finite-dimensional over $k$ if and only if both $H^n(G, A)$ and $H^n(G, B)$ are finite-dimensional
over $k$. -/
theorem finiteDimensional_groupCohomology_binaryBicone_iff (n : ℕ) :
    FiniteDimensional k (groupCohomology (Rep.binaryBicone A B).pt n) ↔
      FiniteDimensional k (groupCohomology A n) ∧ FiniteDimensional k (groupCohomology B n) :=
  finiteDimensional_of_prodLinearEquiv_iff
    ((Rep.binaryBiconeIsBilimit A B).groupCohomologyProdEquiv n)

/-- Additivity of underlying vector-space dimension on `(Rep.binaryBicone A B).pt`:
$\dim_k (A \oplus B) = \dim_k A + \dim_k B$. -/
theorem finrank_binaryBicone_V [FiniteDimensional k A.V] [FiniteDimensional k B.V] :
    Module.finrank k (Rep.binaryBicone A B).pt.V = Module.finrank k A.V + Module.finrank k B.V :=
  Module.finrank_prod

/-- Additivity of $G$-invariant dimension on `(Rep.binaryBicone A B).pt`:
$\dim_k (A \oplus B)^G = \dim_k A^G + \dim_k B^G$. -/
theorem finrank_invariants_binaryBicone
    [FiniteDimensional k A.ρ.invariants] [FiniteDimensional k B.ρ.invariants] :
    Module.finrank k (Rep.binaryBicone A B).pt.ρ.invariants =
      Module.finrank k A.ρ.invariants + Module.finrank k B.ρ.invariants :=
  (invariantsProdLinearEquiv A B).finrank_eq.trans Module.finrank_prod

/-- Additivity of pulled-back $G_v$-invariant dimension along $f : G_v \to* G$ on
`(Rep.binaryBicone A B).pt`:
$\dim_k (f^*(A \oplus B))^{G_v} = \dim_k (f^* A)^{G_v} + \dim_k (f^* B)^{G_v}$. -/
theorem finrank_comp_invariants_binaryBicone {Gv : Type*} [Group Gv] (f : Gv →* G)
    [FiniteDimensional k (Representation.invariants (A.ρ.comp f))]
    [FiniteDimensional k (Representation.invariants (B.ρ.comp f))] :
    Module.finrank k (Representation.invariants ((Rep.binaryBicone A B).pt.ρ.comp f)) =
      Module.finrank k (Representation.invariants (A.ρ.comp f)) +
        Module.finrank k (Representation.invariants (B.ρ.comp f)) :=
  (compInvariantsProdLinearEquiv A B f).finrank_eq.trans Module.finrank_prod

/-- Additivity of inhomogeneous $1$-cocycle dimension on `(Rep.binaryBicone A B).pt`:
$\dim_k Z^1(G, A \oplus B) = \dim_k Z^1(G, A) + \dim_k Z^1(G, B)$. -/
theorem finrank_cocycles₁_binaryBicone
    [FiniteDimensional k (cocycles₁ A)] [FiniteDimensional k (cocycles₁ B)] :
    Module.finrank k (cocycles₁ (Rep.binaryBicone A B).pt) =
      Module.finrank k (cocycles₁ A) + Module.finrank k (cocycles₁ B) :=
  (cocycles₁ProdLinearEquiv A B).finrank_eq.trans Module.finrank_prod

/-- Additivity of inhomogeneous $1$-coboundary dimension on `(Rep.binaryBicone A B).pt`:
$\dim_k B^1(G, A \oplus B) = \dim_k B^1(G, A) + \dim_k B^1(G, B)$. -/
theorem finrank_coboundaries₁_binaryBicone
    [FiniteDimensional k (coboundaries₁ A)] [FiniteDimensional k (coboundaries₁ B)] :
    Module.finrank k (coboundaries₁ (Rep.binaryBicone A B).pt) =
      Module.finrank k (coboundaries₁ A) + Module.finrank k (coboundaries₁ B) :=
  (coboundaries₁ProdLinearEquiv A B).finrank_eq.trans Module.finrank_prod

/-- Additivity of degree-$n$ group cohomology dimension on `(Rep.binaryBicone A B).pt`:
$\dim_k H^n(G, A \oplus B) = \dim_k H^n(G, A) + \dim_k H^n(G, B)$. -/
theorem finrank_groupCohomology_binaryBicone (n : ℕ)
    [FiniteDimensional k (groupCohomology A n)] [FiniteDimensional k (groupCohomology B n)] :
    Module.finrank k (groupCohomology (Rep.binaryBicone A B).pt n) =
      Module.finrank k (groupCohomology A n) + Module.finrank k (groupCohomology B n) :=
  ((Rep.binaryBiconeIsBilimit A B).groupCohomologyProdEquiv n).finrank_eq.trans Module.finrank_prod

/-- Direct-sum additivity of `GaloisCohomology.localEulerPoincareChar` on
`(Rep.binaryBicone A B).pt` when $H^0$, $H^1$, and $H^2$ of $A$ and $B$ are finite-dimensional over
$k$. -/
theorem localEulerPoincareChar_binaryBicone
    [FiniteDimensional k (groupCohomology A 0)] [FiniteDimensional k (groupCohomology A 1)]
    [FiniteDimensional k (groupCohomology A 2)]
    [FiniteDimensional k (groupCohomology B 0)] [FiniteDimensional k (groupCohomology B 1)]
    [FiniteDimensional k (groupCohomology B 2)] :
    localEulerPoincareChar (Rep.binaryBicone A B).pt =
      localEulerPoincareChar A + localEulerPoincareChar B := by
  simp only [localEulerPoincareChar_apply, finrank_groupCohomology_binaryBicone, Nat.cast_add]
  ring

/-- Direct-sum additivity of `GaloisCohomology.expectedLocalH1Dim` on `(Rep.binaryBicone A B).pt`
when $A$, $B$, $H^2(G, A)$, and $H^2(G, B)$ are finite-dimensional over $k$. -/
theorem expectedLocalH1Dim_binaryBicone (localDegree : ℕ)
    [FiniteDimensional k A.V] [FiniteDimensional k B.V]
    [FiniteDimensional k (groupCohomology A 2)] [FiniteDimensional k (groupCohomology B 2)] :
    expectedLocalH1Dim (Rep.binaryBicone A B).pt localDegree =
      expectedLocalH1Dim A localDegree + expectedLocalH1Dim B localDegree := by
  have : FiniteDimensional k (groupCohomology A 0) :=
    finiteDimensional_groupCohomology_zero_of_finiteDimensional A
  have : FiniteDimensional k (groupCohomology B 0) :=
    finiteDimensional_groupCohomology_zero_of_finiteDimensional B
  simp only [expectedLocalH1Dim_apply, finrank_groupCohomology_binaryBicone, finrank_binaryBicone_V,
    Nat.cast_add]
  ring

/-- Direct-sum additivity of `GaloisCohomology.cocycleOneFormula` on `(Rep.binaryBicone A B).pt`
when $A$, $B$, $H^1(G, A)$, and $H^1(G, B)$ are finite-dimensional over $k$. -/
theorem cocycleOneFormula_binaryBicone
    [FiniteDimensional k A.V] [FiniteDimensional k B.V]
    [FiniteDimensional k (groupCohomology A 1)] [FiniteDimensional k (groupCohomology B 1)] :
    cocycleOneFormula (Rep.binaryBicone A B).pt = cocycleOneFormula A + cocycleOneFormula B := by
  have : FiniteDimensional k (groupCohomology A 0) :=
    finiteDimensional_groupCohomology_zero_of_finiteDimensional A
  have : FiniteDimensional k (groupCohomology B 0) :=
    finiteDimensional_groupCohomology_zero_of_finiteDimensional B
  simp only [cocycleOneFormula_apply, finrank_groupCohomology_binaryBicone, finrank_binaryBicone_V,
    Nat.cast_add]
  ring

/-- Direct-sum additivity of `GaloisCohomology.signedArchimedeanDefect` on
`(Rep.binaryBicone A B).pt` when $A$ and $B$ are finite-dimensional over $k$. -/
theorem signedArchimedeanDefect_binaryBicone {Gv : Type u} [Group Gv] (f : Gv →* G)
    (realPlaceCount : ℕ) [FiniteDimensional k A.V] [FiniteDimensional k B.V] :
    signedArchimedeanDefect (Rep.binaryBicone A B).pt f realPlaceCount =
      signedArchimedeanDefect A f realPlaceCount + signedArchimedeanDefect B f realPlaceCount := by
  simp only [signedArchimedeanDefect_apply, finrank_binaryBicone_V,
    finrank_comp_invariants_binaryBicone, Nat.cast_add]
  ring

/-- Direct-sum additivity of `GaloisCohomology.archimedeanDefect` on `(Rep.binaryBicone A B).pt`
when $A$ and $B$ are finite-dimensional over $k$. -/
theorem archimedeanDefect_binaryBicone {Gv : Type u} [Group Gv] (f : Gv →* G)
    (realPlaceCount : ℕ) [FiniteDimensional k A.V] [FiniteDimensional k B.V] :
    archimedeanDefect (Rep.binaryBicone A B).pt f realPlaceCount =
      archimedeanDefect A f realPlaceCount + archimedeanDefect B f realPlaceCount := by
  have : FiniteDimensional k (Rep.binaryBicone A B).pt.V :=
    (finiteDimensional_binaryBicone_V_iff A B).mpr ⟨inferInstance, inferInstance⟩
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_add, natCast_archimedeanDefect, natCast_archimedeanDefect, natCast_archimedeanDefect]
  exact signedArchimedeanDefect_binaryBicone A B f realPlaceCount

/-- Direct-sum closure of `GaloisCohomology.SatisfiesTateLocalDuality`: if $(A, DA)$ and $(B, DB)$
satisfy Tate local duality, then so does
`((Rep.binaryBicone A B).pt, (Rep.binaryBicone DA DB).pt)`. -/
theorem satisfiesTateLocalDuality_binaryBicone (DA DB : Rep.{u} k G)
    [SatisfiesTateLocalDuality A DA] [SatisfiesTateLocalDuality B DB] :
    SatisfiesTateLocalDuality (Rep.binaryBicone A B).pt (Rep.binaryBicone DA DB).pt := by
  obtain ⟨hA2, hDA0, heqA⟩ := (satisfiesTateLocalDuality_iff A DA).mp inferInstance
  obtain ⟨hB2, hDB0, heqB⟩ := (satisfiesTateLocalDuality_iff B DB).mp inferInstance
  have : FiniteDimensional k (groupCohomology A 2) := hA2
  have : FiniteDimensional k (groupCohomology B 2) := hB2
  have : FiniteDimensional k (groupCohomology DA 0) := hDA0
  have : FiniteDimensional k (groupCohomology DB 0) := hDB0
  have : FiniteDimensional k (groupCohomology (Rep.binaryBicone A B).pt 2) :=
    (finiteDimensional_groupCohomology_binaryBicone_iff A B 2).mpr ⟨hA2, hB2⟩
  have : FiniteDimensional k (groupCohomology (Rep.binaryBicone DA DB).pt 0) :=
    (finiteDimensional_groupCohomology_binaryBicone_iff DA DB 0).mpr ⟨hDA0, hDB0⟩
  refine SatisfiesTateLocalDuality.of_finrank_eq ?_
  rw [finrank_groupCohomology_binaryBicone, finrank_groupCohomology_binaryBicone, heqA, heqB]

/-- Direct-sum closure of `GaloisCohomology.SatisfiesLocalEulerPoincare`: if $A$ and $B$ satisfy
Tate's local Euler–Poincaré formula at `localDegree`, then so does `(Rep.binaryBicone A B).pt`. -/
theorem satisfiesLocalEulerPoincare_binaryBicone (localDegree : ℕ)
    [SatisfiesLocalEulerPoincare A localDegree] [SatisfiesLocalEulerPoincare B localDegree] :
    SatisfiesLocalEulerPoincare (Rep.binaryBicone A B).pt localDegree := by
  obtain ⟨hAV, hA1, hA2, heqA⟩ :=
    (satisfiesLocalEulerPoincare_iff_localEulerPoincareChar A localDegree).mp inferInstance
  obtain ⟨hBV, hB1, hB2, heqB⟩ :=
    (satisfiesLocalEulerPoincare_iff_localEulerPoincareChar B localDegree).mp inferInstance
  have : FiniteDimensional k A.V := hAV
  have : FiniteDimensional k B.V := hBV
  have : FiniteDimensional k (groupCohomology A 0) :=
    SatisfiesLocalEulerPoincare.finiteDimensional_h0 (localDegree := localDegree)
  have : FiniteDimensional k (groupCohomology B 0) :=
    SatisfiesLocalEulerPoincare.finiteDimensional_h0 (localDegree := localDegree)
  have : FiniteDimensional k (groupCohomology A 1) := hA1
  have : FiniteDimensional k (groupCohomology B 1) := hB1
  have : FiniteDimensional k (groupCohomology A 2) := hA2
  have : FiniteDimensional k (groupCohomology B 2) := hB2
  rw [satisfiesLocalEulerPoincare_iff_localEulerPoincareChar]
  refine ⟨(finiteDimensional_binaryBicone_V_iff A B).mpr ⟨hAV, hBV⟩,
    (finiteDimensional_groupCohomology_binaryBicone_iff A B 1).mpr ⟨hA1, hB1⟩,
    (finiteDimensional_groupCohomology_binaryBicone_iff A B 2).mpr ⟨hA2, hB2⟩, ?_⟩
  rw [localEulerPoincareChar_binaryBicone, finrank_binaryBicone_V, heqA, heqB, Nat.cast_add]
  ring

/-- Direct-sum closure of `GaloisCohomology.SatisfiesGlobalEulerPoincare`: if $(A, f, d_{F^+})$ and
$(B, f, d_{F^+})$ satisfy the global Euler–Poincaré formula, then so does
`((Rep.binaryBicone A B).pt, f, d_{F^+})`. -/
theorem satisfiesGlobalEulerPoincare_binaryBicone {Gv : Type u} [Group Gv] (f : Gv →* G)
    (realPlaceCount : ℕ)
    [SatisfiesGlobalEulerPoincare A f realPlaceCount]
    [SatisfiesGlobalEulerPoincare B f realPlaceCount] :
    SatisfiesGlobalEulerPoincare (Rep.binaryBicone A B).pt f realPlaceCount := by
  obtain ⟨hAV, hA1, hA2, heqA⟩ :=
    (satisfiesGlobalEulerPoincare_iff_signedArchimedeanDefect A f realPlaceCount).mp inferInstance
  obtain ⟨hBV, hB1, hB2, heqB⟩ :=
    (satisfiesGlobalEulerPoincare_iff_signedArchimedeanDefect B f realPlaceCount).mp inferInstance
  have : FiniteDimensional k A.V := hAV
  have : FiniteDimensional k B.V := hBV
  have : FiniteDimensional k (groupCohomology A 0) :=
    SatisfiesGlobalEulerPoincare.finiteDimensional_h0 (f := f) (realPlaceCount := realPlaceCount)
  have : FiniteDimensional k (groupCohomology B 0) :=
    SatisfiesGlobalEulerPoincare.finiteDimensional_h0 (f := f) (realPlaceCount := realPlaceCount)
  have : FiniteDimensional k (groupCohomology A 1) := hA1
  have : FiniteDimensional k (groupCohomology B 1) := hB1
  have : FiniteDimensional k (groupCohomology A 2) := hA2
  have : FiniteDimensional k (groupCohomology B 2) := hB2
  rw [satisfiesGlobalEulerPoincare_iff_signedArchimedeanDefect]
  refine ⟨(finiteDimensional_binaryBicone_V_iff A B).mpr ⟨hAV, hBV⟩,
    (finiteDimensional_groupCohomology_binaryBicone_iff A B 1).mpr ⟨hA1, hB1⟩,
    (finiteDimensional_groupCohomology_binaryBicone_iff A B 2).mpr ⟨hA2, hB2⟩, ?_⟩
  rw [finrank_groupCohomology_binaryBicone, finrank_groupCohomology_binaryBicone,
    finrank_groupCohomology_binaryBicone, signedArchimedeanDefect_binaryBicone]
  push_cast
  linarith

end DirectSumAdditivityAndClosure

end GaloisCohomology
