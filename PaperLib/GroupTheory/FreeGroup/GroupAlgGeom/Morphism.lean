module

public import TauCeti.GroupTheory.GroupAlgGeom.EquationallyNoetherian
public import TauCeti.GroupTheory.GroupAlgGeom.Zariski

import TauCeti.GroupTheory.GroupAlgGeom.ChangeOfCoordinates
import TauCeti.GroupTheory.GroupAlgGeom.WordMap

/-!
# Coefficient Isomorphisms, Polynomial Morphisms, Products, and Graphs

This module develops the category of algebraic sets over a group receiving coefficients through an
arbitrary homomorphism `ι : G →* H`, building on `TauCeti.GroupTheory.GroupAlgGeom`:

1. **Coefficient-preserving group isomorphisms (`GEquiv`)**: bundled `G`-isomorphisms with
   `EquivLike`/`MulEquivClass` instances, computable symmetry, upgrade of bijective `GHom`s,
   evaluation naturality, solution-set bijections (`GEquiv.vEquiv`), radical equality
   (`Rad_eq_of_gEquiv`), coordinate-group `G`-isomorphisms (`GEquiv.coordGroupGEquiv`), Zariski
   homeomorphisms (`GEquiv.zariskiHomeomorph`), invariance of domains, equational Noetherianity,
   separation, and discrimination, and `CoordGroup.gEquivOfCoordinateChange`.
2. **Algebraic sets (`IsAlgebraicSet`)**: fixed-point criterion `V ι (I ι A) = A`, closure under
   `Set.univ` and intersections, Zariski closedness and domain characterization, and the sharp
   empty-set criterion `IsAlgebraicSet ι (∅ : Set (X → H)) ↔ ∃ g : G, ι g ≠ 1`.
3. **Polynomial morphisms and coordinate-group equivalence (`PolyHom`, `PolyEquiv`)**: Zariski
   subspace continuity, the Baumslag–Myasnikov–Remeslennikov contravariant equivalence with
   coordinate-group `G`-homomorphisms (`PolyHom.coordHomEquiv`) with contravariant functoriality,
   and the induced equivalence on polynomial isomorphisms (`PolyEquiv.coordGEquiv`).
4. **Cartesian products and graphs (`prodSystem`, `graphSystem`)**: categorical products
   (`PolyHom.prodEquiv`) and graph varieties (`graphPolyEquiv`, `graphCoordGEquiv`).
5. **Non-vacuity witnesses**: empty loci over `FreeGroup (Fin 2)` vs trivial coefficients, and a
   non-identity polynomial shear automorphism `(x, y) ↦ (x * y, y)` over any `[Nontrivial H]`.

## Main declarations

* `PaperLib.GroupAlgGeom.GEquiv`, `PaperLib.GroupAlgGeom.GEquiv.vEquiv`,
  `PaperLib.GroupAlgGeom.Rad_eq_of_gEquiv`, `PaperLib.GroupAlgGeom.GEquiv.coordGroupGEquiv`,
  `PaperLib.GroupAlgGeom.GEquiv.zariskiHomeomorph`,
  `PaperLib.GroupAlgGeom.CoordGroup.gEquivOfCoordinateChange`
* `PaperLib.GroupAlgGeom.IsAlgebraicSet`, `PaperLib.GroupAlgGeom.isAlgebraicSet_iff_V_I_eq`,
  `PaperLib.GroupAlgGeom.isAlgebraicSet_empty_iff`
* `PaperLib.GroupAlgGeom.PolyHom`, `PaperLib.GroupAlgGeom.PolyHom.continuous`,
  `PaperLib.GroupAlgGeom.PolyHom.toCoordHom`, `PaperLib.GroupAlgGeom.PolyHom.ofCoordHom`,
  `PaperLib.GroupAlgGeom.PolyHom.coordHomEquiv`,
  `PaperLib.GroupAlgGeom.PolyHom.toCoordHom_comp`, `PaperLib.GroupAlgGeom.PolyEquiv`,
  `PaperLib.GroupAlgGeom.PolyEquiv.coordGEquiv`
* `PaperLib.GroupAlgGeom.inlGX`, `PaperLib.GroupAlgGeom.inrGX`,
  `PaperLib.GroupAlgGeom.prodSystem`, `PaperLib.GroupAlgGeom.prodVEquiv`,
  `PaperLib.GroupAlgGeom.fstPolyHom`, `PaperLib.GroupAlgGeom.sndPolyHom`,
  `PaperLib.GroupAlgGeom.PolyHom.prodMk`, `PaperLib.GroupAlgGeom.PolyHom.prodEquiv`,
  `PaperLib.GroupAlgGeom.graphSystem`, `PaperLib.GroupAlgGeom.graphPolyEquiv`,
  `PaperLib.GroupAlgGeom.graphCoordGEquiv`
* `PaperLib.GroupAlgGeom.isAlgebraicSet_empty_freeGroup_id`,
  `PaperLib.GroupAlgGeom.not_isAlgebraicSet_empty_trivial_coeff`,
  `PaperLib.GroupAlgGeom.shearPolyEquiv`, `PaperLib.GroupAlgGeom.shearPolyEquiv_ne_refl`

## References

* G. Baumslag, A. Myasnikov, and V. Remeslennikov, *Algebraic Geometry over Groups I. Algebraic
  Sets and Ideal Theory*, J. Algebra (1999), `doi:10.1006/jabr.1999.7881`.
* A. G. Myasnikov and V. N. Remeslennikov, *Algebraic Geometry over Groups II. Logical
  Foundations*, J. Algebra (2000), `doi:10.1006/jabr.2000.8414`.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Springer-Verlag (1977),
  ISBN 3-540-07642-5.
-/

public section

namespace PaperLib.GroupAlgGeom

open TauCeti.GroupAlgGeom Monoid.Coprod

/-! ### 1. Coefficient-Preserving Group Isomorphisms -/

section GEquivDef

variable {G H K L : Type*} [Group G] [Group H] [Group K] [Group L]

/-- A `G`-isomorphism between groups receiving coefficients from `G` through `ιH` and `ιK`: a
group isomorphism `e : H ≃* K` fixing every coefficient (`e (ιH g) = ιK g`). -/
structure GEquiv (ιH : G →* H) (ιK : G →* K) extends H ≃* K where
  /-- A `G`-isomorphism preserves the image of every coefficient in `G`. -/
  map_coeff' : ∀ g : G, toFun (ιH g) = ιK g

/-- Reinterpret a `G`-isomorphism as a multiplicative equivalence. -/
add_decl_doc GEquiv.toMulEquiv

namespace GEquiv

variable {ιH : G →* H} {ιK : G →* K} {ιL : G →* L}

/-- `G`-isomorphisms coerce to bijections via `EquivLike`. -/
instance instEquivLike : EquivLike (GEquiv ιH ιK) H K where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact MulEquiv.ext (congrFun h₁)

/-- `G`-isomorphisms preserve multiplication via `MulEquivClass`. -/
instance instMulEquivClass : MulEquivClass (GEquiv ιH ιK) H K where
  map_mul e := e.map_mul'

@[simp, grind =] theorem toMulEquiv_eq_coe (e : GEquiv ιH ιK) : e.toMulEquiv = (e : H ≃* K) := (rfl)

@[simp, grind =] theorem coe_toMulEquiv (e : GEquiv ιH ιK) : ⇑(e : H ≃* K) = e := (rfl)

@[simp, grind =] theorem coe_mk (e : H ≃* K) (h : ∀ g : G, e.toFun (ιH g) = ιK g) :
    ⇑(⟨e, h⟩ : GEquiv ιH ιK) = e := (rfl)

/-- Two `G`-isomorphisms with the same underlying function are equal. -/
@[ext] theorem ext {e₁ e₂ : GEquiv ιH ιK} (h : ∀ x : H, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Two `G`-isomorphisms are equal if and only if they agree pointwise. -/
add_decl_doc GEquiv.ext_iff

@[simp, grind =] theorem map_coeff (e : GEquiv ιH ιK) (g : G) : e (ιH g) = ιK g := e.map_coeff' g

/-- Reinterpret a `G`-isomorphism as a `G`-homomorphism. -/
def toGHom (e : GEquiv ιH ιK) : GHom ιH ιK := ⟨(e : H ≃* K).toMonoidHom, e.map_coeff⟩

@[simp, grind =] theorem coe_toGHom (e : GEquiv ιH ιK) : ⇑e.toGHom = e := (rfl)

variable (ιH) in
/-- The identity `G`-isomorphism. -/
protected def refl : GEquiv ιH ιH := ⟨.refl H, fun _ ↦ rfl⟩

@[simp, grind =] theorem coe_refl : ⇑(GEquiv.refl ιH) = id := (rfl)

@[simp, grind =] theorem refl_toGHom : (GEquiv.refl ιH).toGHom = GHom.id ιH := by ext; simp

/-- The inverse of a `G`-isomorphism, constructed computably from `e.toMulEquiv.symm`. -/
def symm (e : GEquiv ιH ιK) : GEquiv ιK ιH :=
  ⟨e.toMulEquiv.symm, fun g ↦ e.toMulEquiv.symm_apply_eq.mpr (e.map_coeff g).symm⟩

/-- Coercion of `e.symm` coincides with the inverse of the underlying multiplicative equivalence. -/
theorem coe_symm (e : GEquiv ιH ιK) : ⇑e.symm = ⇑(e : H ≃* K).symm := (rfl)

@[simp, grind =] theorem symm_symm (e : GEquiv ιH ιK) : e.symm.symm = e := (rfl)

@[simp, grind =] theorem apply_symm_apply (e : GEquiv ιH ιK) (y : K) : e (e.symm y) = y :=
  e.toMulEquiv.apply_symm_apply y

@[simp, grind =] theorem symm_apply_apply (e : GEquiv ιH ιK) (x : H) : e.symm (e x) = x :=
  e.toMulEquiv.symm_apply_apply x

/-- The inverse of a `G`-isomorphism sends `ιK g` back to `ιH g` for every `g : G`. -/
theorem symm_map_coeff (e : GEquiv ιH ιK) (g : G) : e.symm (ιK g) = ιH g := e.symm.map_coeff g

/-- The composite of two `G`-isomorphisms. -/
def trans (e₁ : GEquiv ιH ιK) (e₂ : GEquiv ιK ιL) : GEquiv ιH ιL :=
  ⟨e₁.toMulEquiv.trans e₂.toMulEquiv, fun g ↦ by simp⟩

@[simp, grind =] theorem coe_trans (e₁ : GEquiv ιH ιK) (e₂ : GEquiv ιK ιL) :
    ⇑(e₁.trans e₂) = e₂ ∘ e₁ := (rfl)

@[simp, grind =] theorem trans_toGHom (e₁ : GEquiv ιH ιK) (e₂ : GEquiv ιK ιL) :
    (e₁.trans e₂).toGHom = e₂.toGHom.comp e₁.toGHom := by ext; simp

@[simp, grind =] theorem toGHom_comp_symm_toGHom (e : GEquiv ιH ιK) :
    e.toGHom.comp e.symm.toGHom = GHom.id ιK := by ext; simp

@[simp, grind =] theorem symm_toGHom_comp_toGHom (e : GEquiv ιH ιK) :
    e.symm.toGHom.comp e.toGHom = GHom.id ιH := by ext; simp

/-- Upgrade a bijective `G`-homomorphism to a `G`-isomorphism. -/
noncomputable def ofBijective (φ : GHom ιH ιK) (hφ : Function.Bijective φ) : GEquiv ιH ιK :=
  ⟨MulEquiv.ofBijective φ.toMonoidHom hφ, φ.map_coeff⟩

@[simp, grind =] theorem coe_ofBijective (φ : GHom ιH ιK) (hφ : Function.Bijective φ) :
    ⇑(ofBijective φ hφ) = φ := (rfl)

@[simp, grind =] theorem ofBijective_toGHom (φ : GHom ιH ιK) (hφ : Function.Bijective φ) :
    (ofBijective φ hφ).toGHom = φ := by ext; rfl

end GEquiv

end GEquivDef

section GEquivTransport

variable {G H K L X Y : Type*} [Group G] [Group H] [Group K] [Group L]
variable {ιH : G →* H} {ιK : G →* K}

/-- Postcomposing `v : X → H` with a `G`-isomorphism `e` commutes with word evaluation. -/
@[simp, grind =] theorem eval_comp_gEquiv (e : GEquiv ιH ιK) (v : X → H) (w : GX G X) :
    eval ιK (e ∘ v) w = e (eval ιH v w) := (map_eval e.toGHom w).symm

namespace GEquiv

/-- A `G`-isomorphism transports the solution locus `V ιH S` bijectively onto `V ιK S`. -/
def vEquiv (e : GEquiv ιH ιK) (S : Set (GX G X)) : V ιH S ≃ V ιK S :=
  ⟨fun v ↦ ⟨e ∘ v.1, mem_V.mpr fun s hs ↦ by rw [eval_comp_gEquiv, mem_V.mp v.2 s hs, map_one]⟩,
    fun u ↦ ⟨e.symm ∘ u.1, mem_V.mpr fun s hs ↦ by
      rw [eval_comp_gEquiv, mem_V.mp u.2 s hs, map_one]⟩,
    fun v ↦ Subtype.ext (funext fun x ↦ e.symm_apply_apply (v.1 x)),
    fun u ↦ Subtype.ext (funext fun x ↦ e.apply_symm_apply (u.1 x))⟩

@[simp, grind =] theorem vEquiv_apply_coe (e : GEquiv ιH ιK) (S : Set (GX G X)) (v : V ιH S) :
    (e.vEquiv S v : X → K) = e ∘ v.1 := (rfl)

@[simp, grind =] theorem vEquiv_symm (e : GEquiv ιH ιK) (S : Set (GX G X)) :
    (e.vEquiv S).symm = e.symm.vEquiv S := by ext : 1; rfl

private theorem preimage_comp_V (e : GEquiv ιH ιK) (S : Set (GX G X)) :
    (e ∘ ·) ⁻¹' V ιK S = V ιH S := by ext v; simp [mem_V]

end GEquiv

/-- `G`-isomorphic target groups assign the exact same radical subgroup to every system `S`. -/
theorem Rad_eq_of_gEquiv (e : GEquiv ιH ιK) (S : Set (GX G X)) : Rad ιH S = Rad ιK S := by
  ext w; simp only [mem_Rad]
  refine ⟨fun hw u hu ↦ ?_, fun hw v hv ↦ (MulEquivClass.map_eq_one_iff (f := e)).mp
    (by simpa using hw (e ∘ v) (e.vEquiv S ⟨v, hv⟩).2)⟩
  have h := hw (e.symm ∘ u) (e.symm.vEquiv S ⟨u, hu⟩).2
  have hu' : e ∘ (e.symm ∘ u) = u := funext fun x ↦ e.apply_symm_apply (u x)
  have he' : eval ιK u w = e (eval ιH (e.symm ∘ u) w) := by rw [← eval_comp_gEquiv, hu']
  exact he'.trans (by rw [h, map_one])

namespace GEquiv

/-- A `G`-isomorphism between target groups induces a canonical `G`-isomorphism between the
coordinate groups of any system `S`. -/
def coordGroupGEquiv (e : GEquiv ιH ιK) (S : Set (GX G X)) :
    GEquiv (CoordGroup.coeff ιH S) (CoordGroup.coeff ιK S) :=
  ⟨QuotientGroup.congr (Rad ιH S) (Rad ιK S) (.refl (GX G X))
    (by rw [← Rad_eq_of_gEquiv e S]; exact Subgroup.map_id (Rad ιH S)),
    fun g ↦ by simp [CoordGroup.coeff_apply]⟩

@[simp, grind =] theorem coordGroupGEquiv_mk (e : GEquiv ιH ιK) (S : Set (GX G X)) (w : GX G X) :
    e.coordGroupGEquiv S (w : CoordGroup ιH S) = (w : CoordGroup ιK S) := (rfl)

@[simp, grind =] theorem coordGroupGEquiv_symm (e : GEquiv ιH ιK) (S : Set (GX G X)) :
    (e.coordGroupGEquiv S).symm = e.symm.coordGroupGEquiv S := by
  ext q; obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q; rfl

/-- Coordinatewise postcomposition with `e : GEquiv ιH ιK` is a Zariski homeomorphism. -/
def zariskiHomeomorph (e : GEquiv ιH ιK) (X : Type*) :
    @Homeomorph (X → H) (X → K) (zariskiTopology ιH X) (zariskiTopology ιK X) := by
  let _ : TopologicalSpace (X → H) := zariskiTopology ιH X
  let _ : TopologicalSpace (X → K) := zariskiTopology ιK X
  exact ⟨⟨(e ∘ ·), (e.symm ∘ ·), fun v ↦ funext fun x ↦ e.symm_apply_apply (v x),
      fun u ↦ funext fun x ↦ e.apply_symm_apply (u x)⟩,
    continuous_into_zariskiTopology_iff.mpr fun S ↦ e.preimage_comp_V S ▸ isClosed_V S,
    continuous_into_zariskiTopology_iff.mpr fun S ↦ e.symm.preimage_comp_V S ▸ isClosed_V S⟩

@[simp, grind =] theorem zariskiHomeomorph_apply (e : GEquiv ιH ιK) (v : X → H) :
    e.zariskiHomeomorph X v = e ∘ v := (rfl)

@[simp, grind =] theorem zariskiHomeomorph_symm (e : GEquiv ιH ιK) (X : Type*) :
    @Homeomorph.symm (X → H) (X → K) (zariskiTopology ιH X) (zariskiTopology ιK X)
      (e.zariskiHomeomorph X) = e.symm.zariskiHomeomorph X := by
  let _ : TopologicalSpace (X → H) := zariskiTopology ιH X
  let _ : TopologicalSpace (X → K) := zariskiTopology ιK X
  ext; rfl

/-- Being a `G`-domain is invariant under `G`-isomorphisms. -/
theorem isGDomain_iff (e : GEquiv ιH ιK) : IsGDomain ιH ↔ IsGDomain ιK :=
  ⟨fun h ↦ h.of_injective e.symm.toGHom (EquivLike.injective e.symm),
    fun h ↦ h.of_injective e.toGHom (EquivLike.injective e)⟩

/-- Equational Noetherianity is invariant under `G`-isomorphisms. -/
theorem isEquationallyNoetherian_iff (e : GEquiv ιH ιK) :
    IsEquationallyNoetherian ιH ↔ IsEquationallyNoetherian ιK :=
  ⟨fun h ↦ h.of_injective e.symm.toGHom (EquivLike.injective e.symm),
    fun h ↦ h.of_injective e.toGHom (EquivLike.injective e)⟩

/-- Separation is invariant in its source group under `G`-isomorphisms. -/
theorem isSeparatedBy_left_iff (e : GEquiv ιH ιK) (ιL : G →* L) :
    IsSeparatedBy ιH ιL ↔ IsSeparatedBy ιK ιL :=
  ⟨fun h ↦ h.of_injective e.symm.toGHom (EquivLike.injective e.symm),
    fun h ↦ h.of_injective e.toGHom (EquivLike.injective e)⟩

private lemma comp_ne_one_of_gEquiv {ιL : G →* L} (e : GEquiv ιH ιK) {φ : GHom ιL ιH} {x : L}
    (h : φ x ≠ 1) : (e.toGHom.comp φ) x ≠ 1 := by
  simpa [GHom.coe_comp] using (MulEquivClass.map_ne_one_iff (f := e)).mpr h

/-- Separation is invariant in its target group under `G`-isomorphisms. -/
theorem isSeparatedBy_right_iff (ιL : G →* L) (e : GEquiv ιH ιK) :
    IsSeparatedBy ιL ιH ↔ IsSeparatedBy ιL ιK := by
  rw [isSeparatedBy_def, isSeparatedBy_def]
  exact ⟨fun h x hx ↦ let ⟨φ, hφ⟩ := h x hx; ⟨e.toGHom.comp φ, comp_ne_one_of_gEquiv e hφ⟩,
    fun h x hx ↦ let ⟨ψ, hψ⟩ := h x hx; ⟨e.symm.toGHom.comp ψ, comp_ne_one_of_gEquiv e.symm hψ⟩⟩

/-- Discrimination is invariant in its source group under `G`-isomorphisms. -/
theorem isDiscriminatedBy_left_iff (e : GEquiv ιH ιK) (ιL : G →* L) :
    IsDiscriminatedBy ιH ιL ↔ IsDiscriminatedBy ιK ιL :=
  ⟨fun h ↦ h.of_injective e.symm.toGHom (EquivLike.injective e.symm),
    fun h ↦ h.of_injective e.toGHom (EquivLike.injective e)⟩

/-- Discrimination is invariant in its target group under `G`-isomorphisms. -/
theorem isDiscriminatedBy_right_iff (ιL : G →* L) (e : GEquiv ιH ιK) :
    IsDiscriminatedBy ιL ιH ↔ IsDiscriminatedBy ιL ιK := by
  rw [isDiscriminatedBy_def, isDiscriminatedBy_def]
  exact ⟨fun h s hs ↦ let ⟨φ, hφ⟩ := h s hs
      ⟨e.toGHom.comp φ, fun x hx ↦ comp_ne_one_of_gEquiv e (hφ x hx)⟩,
    fun h s hs ↦ let ⟨ψ, hψ⟩ := h s hs
      ⟨e.symm.toGHom.comp ψ, fun x hx ↦ comp_ne_one_of_gEquiv e.symm (hψ x hx)⟩⟩

end GEquiv

/-- A bijective coefficient-preserving coordinate change `σ : G[Y] →* G[X]` upgrades
`CoordGroup.equivOfCoordinateChange` to a `G`-isomorphism of coordinate groups. -/
noncomputable def CoordGroup.gEquivOfCoordinateChange (ι : G →* H)
    (σ : GHom (inl : G →* GX G Y) (inl : G →* GX G X)) (hσ : Function.Bijective σ)
    (S : Set (GX G X)) : GEquiv (CoordGroup.coeff ι (σ ⁻¹' S)) (CoordGroup.coeff ι S) :=
  ⟨CoordGroup.equivOfCoordinateChange ι σ hσ S, CoordGroup.equivOfCoordinateChange_coeff ι σ hσ S⟩

@[simp, grind =] theorem CoordGroup.gEquivOfCoordinateChange_mk (ι : G →* H)
    (σ : GHom (inl : G →* GX G Y) (inl : G →* GX G X)) (hσ : Function.Bijective σ)
    (S : Set (GX G X)) (w : GX G Y) :
    CoordGroup.gEquivOfCoordinateChange ι σ hσ S (w : CoordGroup ι (σ ⁻¹' S)) =
      (σ w : CoordGroup ι S) := CoordGroup.equivOfCoordinateChange_mk ι σ hσ S w

@[simp, grind =] theorem CoordGroup.gEquivOfCoordinateChange_symm_mk (ι : G →* H)
    (σ : GHom (inl : G →* GX G Y) (inl : G →* GX G X)) (hσ : Function.Bijective σ)
    (S : Set (GX G X)) (w : GX G X) :
    (CoordGroup.gEquivOfCoordinateChange ι σ hσ S).symm (w : CoordGroup ι S) =
      ((σ.symmOfBijective hσ) w : CoordGroup ι (σ ⁻¹' S)) :=
  CoordGroup.equivOfCoordinateChange_symm_mk ι σ hσ S w

@[simp, grind =] theorem CoordGroup.gEquivOfCoordinateChange_toGHom (ι : G →* H)
    (σ : GHom (inl : G →* GX G Y) (inl : G →* GX G X)) (hσ : Function.Bijective σ)
    (S : Set (GX G X)) :
    (CoordGroup.gEquivOfCoordinateChange ι σ hσ S).toGHom = CoordGroup.homOfWordMap ι σ S := by
  ext; simp

end GEquivTransport

/-! ### 2. Algebraic Sets and the Sharp Empty-Set Criterion -/

section AlgebraicSetPred

variable {G H X : Type*} [Group G] [Group H] {ι : G →* H}

/-- A subset `A ⊆ H^X` is *algebraic* over `ι : G →* H` when `A = V ι S` for some `S ⊆ G[X]`. -/
def IsAlgebraicSet (ι : G →* H) (A : Set (X → H)) : Prop := ∃ S : Set (GX G X), A = V ι S

/-- Defining formula for `IsAlgebraicSet`. -/
theorem isAlgebraicSet_def (ι : G →* H) (A : Set (X → H)) :
    IsAlgebraicSet ι A ↔ ∃ S : Set (GX G X), A = V ι S := Iff.rfl

@[simp] theorem isAlgebraicSet_V (S : Set (GX G X)) : IsAlgebraicSet ι (V ι S) := ⟨S, rfl⟩

@[simp] theorem isAlgebraicSet_univ : IsAlgebraicSet ι (Set.univ : Set (X → H)) := ⟨∅, V_empty.symm⟩

/-- A subset `A ⊆ H^X` is algebraic if and only if it is fixed by `V ι ∘ I ι`. -/
theorem isAlgebraicSet_iff_V_I_eq {A : Set (X → H)} :
    IsAlgebraicSet ι A ↔ V ι (I ι A) = A :=
  ⟨fun ⟨S, hS⟩ ↦ hS ▸ V_I_V S, fun hA ↦ ⟨I ι A, hA.symm⟩⟩

/-- Binary intersection of algebraic sets is algebraic. -/
theorem IsAlgebraicSet.inter {A B : Set (X → H)} (hA : IsAlgebraicSet ι A)
    (hB : IsAlgebraicSet ι B) : IsAlgebraicSet ι (A ∩ B) := by
  obtain ⟨S, rfl⟩ := hA; obtain ⟨T, rfl⟩ := hB; exact ⟨S ∪ T, (V_union S T).symm⟩

/-- Arbitrary indexed intersection of algebraic sets is algebraic. -/
theorem isAlgebraicSet_iInter {κ : Sort*} {A : κ → Set (X → H)}
    (hA : ∀ k, IsAlgebraicSet ι (A k)) : IsAlgebraicSet ι (⋂ k, A k) := by
  classical choose S hS using hA; exact ⟨⋃ k, S k, (Set.iInter_congr hS).trans (V_iUnion S).symm⟩

/-- Intersection of any set of algebraic sets is algebraic. -/
theorem isAlgebraicSet_sInter {𝒜 : Set (Set (X → H))}
    (h𝒜 : ∀ A ∈ 𝒜, IsAlgebraicSet ι A) : IsAlgebraicSet ι (⋂₀ 𝒜) :=
  Set.sInter_eq_biInter ▸ isAlgebraicSet_iInter fun A ↦ isAlgebraicSet_iInter fun hA ↦ h𝒜 A hA

/-- Over a `G`-domain, the union of two algebraic sets is algebraic. -/
theorem IsAlgebraicSet.union (hdom : IsGDomain ι) {A B : Set (X → H)}
    (hA : IsAlgebraicSet ι A) (hB : IsAlgebraicSet ι B) : IsAlgebraicSet ι (A ∪ B) := by
  obtain ⟨S, rfl⟩ := hA; obtain ⟨T, rfl⟩ := hB
  exact ⟨unionEquations S T, (V_unionEquations hdom S T).symm⟩

/-- Every algebraic set is Zariski closed, without any hypothesis on `G`, `H`, or `ι`. -/
theorem IsAlgebraicSet.isClosed {A : Set (X → H)} (hA : IsAlgebraicSet ι A) :
    @IsClosed (X → H) (zariskiTopology ι X) A := by obtain ⟨S, rfl⟩ := hA; exact isClosed_V S

/-- Over a `G`-domain with nontrivial coefficient image, Zariski closed sets are algebraic. -/
theorem isAlgebraicSet_iff_isClosed (hdom : IsGDomain ι) (hcoeff : ∃ g : G, ι g ≠ 1)
    (A : Set (X → H)) : IsAlgebraicSet ι A ↔ @IsClosed (X → H) (zariskiTopology ι X) A :=
  (isClosed_iff_V hdom hcoeff A).symm

/-- **Sharp Empty-Set Criterion**: without any assumptions on `G`, `H`, `X`, or `ι`, the empty
subset `∅ : Set (X → H)` is algebraic over `ι` if and only if `∃ g : G, ι g ≠ 1`. -/
theorem isAlgebraicSet_empty_iff : IsAlgebraicSet ι (∅ : Set (X → H)) ↔ ∃ g : G, ι g ≠ 1 := by
  refine ⟨fun ⟨S, hS⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ⟨{inl g}, (V_singleton_inl_eq_empty hg).symm⟩⟩
  by_contra htriv; push Not at htriv
  have heval : eval ι (fun _ : X ↦ (1 : H)) = 1 :=
    hom_ext (MonoidHom.ext fun g ↦ by simp [htriv g]) (FreeGroup.ext_hom _ _ fun _ ↦ by simp)
  have hmem : (fun _ : X ↦ (1 : H)) ∈ V ι S := mem_V.mpr fun s _ ↦ by simp [heval]
  rw [← hS] at hmem; exact Set.notMem_empty _ hmem

end AlgebraicSetPred

/-! ### 3. Polynomial Morphisms and Contravariant Coordinate-Group Equivalence -/

section PolyHomSection

variable {G H X Y Z W : Type*} [Group G] [Group H]

/-- A *polynomial morphism* between algebraic sets `V ι S ⊆ H^X` and `V ι T ⊆ H^Y` over `ι` is a
map `V ι S → V ι T` induced on `V ι S` by some tuple of words `w : Y → G[X]`. -/
structure PolyHom (ι : G →* H) (S : Set (GX G X)) (T : Set (GX G Y)) where
  /-- Underlying map on solution sets. -/
  toFun : V ι S → V ι T
  /-- Existence of a tuple of words representing `toFun` at every point of `V ι S`. -/
  exists_wordMap' : ∃ w : Y → GX G X, ∀ v : V ι S, (toFun v : Y → H) = wordMap ι w v.1

namespace PolyHom

variable {ι : G →* H} {S : Set (GX G X)} {T : Set (GX G Y)} {R : Set (GX G Z)} {Q : Set (GX G W)}

/-- Polynomial morphisms coerce to functions `V ι S → V ι T` via `FunLike`. -/
instance instFunLike : FunLike (PolyHom ι S T) (V ι S) (V ι T) where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =] theorem coe_mk (f : V ι S → V ι T)
    (hf : ∃ w : Y → GX G X, ∀ v : V ι S, (f v : Y → H) = wordMap ι w v.1) :
    ⇑(⟨f, hf⟩ : PolyHom ι S T) = f := (rfl)

/-- Two polynomial morphisms with the same values on every point of `V ι S` are equal. -/
@[ext] theorem ext {f g : PolyHom ι S T} (h : ∀ v : V ι S, (f v : Y → H) = (g v : Y → H)) :
    f = g := DFunLike.ext f g fun v ↦ Subtype.ext (h v)

/-- Two polynomial morphisms are equal if and only if their values agree on every point of
`V ι S`. -/
add_decl_doc PolyHom.ext_iff

/-- Every polynomial morphism is represented on `V ι S` by a tuple of words `Y → G[X]`. -/
theorem exists_wordMap (f : PolyHom ι S T) :
    ∃ w : Y → GX G X, ∀ v : V ι S, (f v : Y → H) = wordMap ι w v.1 := f.exists_wordMap'

private theorem mapsTo_wordMap (ι : G →* H) (S : Set (GX G X)) (T : Set (GX G Y))
    (w : Y → GX G X) (h : ∀ v ∈ V ι S, wordMap ι w v ∈ V ι T) :
    Set.MapsTo (wordMap ι w) (V ι S) (V ι T) := h

/-- Any word tuple representing `f : PolyHom ι S T` maps `V ι S` into `V ι T`. -/
theorem mapsToWordMap_of_rep (f : PolyHom ι S T) {w : Y → GX G X}
    (hw : ∀ v : V ι S, (f v : Y → H) = wordMap ι w v.1) :
    Set.MapsTo (wordMap ι w) (V ι S) (V ι T) :=
  mapsTo_wordMap ι S T w fun v hv ↦ hw ⟨v, hv⟩ ▸ (f ⟨v, hv⟩).2

/-- Construct a polynomial morphism `V ι S → V ι T` from `w : Y → G[X]` mapping `V ι S` to
`V ι T`. -/
def ofWordMap (w : Y → GX G X) (hw : Set.MapsTo (wordMap ι w) (V ι S) (V ι T)) : PolyHom ι S T :=
  ⟨fun v ↦ ⟨wordMap ι w v.1, hw v.2⟩, ⟨w, fun _ ↦ rfl⟩⟩

@[simp, grind =] theorem ofWordMap_apply_coe (w : Y → GX G X)
    (hw : Set.MapsTo (wordMap ι w) (V ι S) (V ι T)) (v : V ι S) :
    (ofWordMap w hw v : Y → H) = wordMap ι w v.1 := (rfl)

/-- Two word tuples define the same polynomial morphism iff they agree at all points of `V ι S`. -/
theorem ofWordMap_eq_iff {w w' : Y → GX G X}
    (hw : Set.MapsTo (wordMap ι w) (V ι S) (V ι T))
    (hw' : Set.MapsTo (wordMap ι w') (V ι S) (V ι T)) :
    ofWordMap w hw = ofWordMap w' hw' ↔ ∀ v ∈ V ι S, wordMap ι w v = wordMap ι w' v :=
  ⟨fun h v hv ↦ by
      simpa only [ofWordMap_apply_coe] using congrArg Subtype.val (DFunLike.congr_fun h ⟨v, hv⟩),
    fun h ↦ by ext v : 1; exact h v.1 v.2⟩

variable (ι S) in
/-- The identity polynomial morphism on `V ι S`, represented by `x ↦ inr (FreeGroup.of x)`. -/
protected def id : PolyHom ι S S :=
  ⟨_root_.id, ⟨fun x ↦ inr (FreeGroup.of x), fun v ↦ (wordMap_id v.1).symm⟩⟩

@[simp, grind =] theorem coe_id : ⇑(PolyHom.id ι S) = _root_.id := (rfl)

/-- Composition of polynomial morphisms, represented by word substitution. -/
def comp (g : PolyHom ι T R) (f : PolyHom ι S T) : PolyHom ι S R where
  toFun := g ∘ f
  exists_wordMap' := by
    obtain ⟨w, hw⟩ := f.exists_wordMap; obtain ⟨u, hu⟩ := g.exists_wordMap
    exact ⟨fun z ↦ eval (inl : G →* GX G X) w (u z), fun v ↦ by
      rw [Function.comp_apply, hu (f v), hw v, wordMap_wordMap]⟩

@[simp, grind =] theorem coe_comp (g : PolyHom ι T R) (f : PolyHom ι S T) :
    ⇑(g.comp f) = g ∘ f := (rfl)

/-- Pointwise evaluation of a composite polynomial morphism. -/
theorem comp_apply (g : PolyHom ι T R) (f : PolyHom ι S T) (v : V ι S) :
    g.comp f v = g (f v) := (rfl)

@[simp, grind =] theorem id_comp (f : PolyHom ι S T) : (PolyHom.id ι T).comp f = f := by ext; rfl

@[simp, grind =] theorem comp_id (f : PolyHom ι S T) : f.comp (PolyHom.id ι S) = f := by ext; rfl

/-- Associativity of composition for polynomial morphisms. -/
theorem comp_assoc (h : PolyHom ι R Q) (g : PolyHom ι T R) (f : PolyHom ι S T) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl

/-- Every polynomial morphism `V ι S → V ι T` is continuous in the Zariski subspace topologies. -/
theorem continuous (f : PolyHom ι S T) :
    @Continuous (V ι S) (V ι T)
      (@instTopologicalSpaceSubtype (X → H) (· ∈ V ι S) (zariskiTopology ι X))
      (@instTopologicalSpaceSubtype (Y → H) (· ∈ V ι T) (zariskiTopology ι Y)) f := by
  let _ : TopologicalSpace (X → H) := zariskiTopology ι X
  let _ : TopologicalSpace (Y → H) := zariskiTopology ι Y
  obtain ⟨w, hw⟩ := f.exists_wordMap
  have hval : Continuous (fun v : V ι S ↦ wordMap ι w v.1) :=
    (continuous_wordMap w).comp continuous_subtype_val
  have hf : (f : V ι S → V ι T) = fun v : V ι S ↦ ⟨wordMap ι w v.1, hw v ▸ (f v).2⟩ :=
    funext fun v ↦ Subtype.ext (hw v)
  exact hf ▸ hval.subtype_mk fun v ↦ hw v ▸ (f v).2

/-- The contravariant coordinate-group `G`-homomorphism `f^* : G_{R(T)} → G_{R(S)}` induced by a
polynomial morphism `f : PolyHom ι S T`. -/
noncomputable def toCoordHom (f : PolyHom ι S T) :
    GHom (CoordGroup.coeff ι T) (CoordGroup.coeff ι S) :=
  CoordGroup.homOfMapsToWordMap ι S T f.exists_wordMap.choose
    (f.mapsToWordMap_of_rep f.exists_wordMap.choose_spec)

/-- For any representing word tuple `w` of `f`, `f.toCoordHom` coincides with
`CoordGroup.homOfMapsToWordMap ι S T w hw`. -/
theorem toCoordHom_eq_homOfMapsToWordMap (f : PolyHom ι S T) (w : Y → GX G X)
    (hw : ∀ v : V ι S, (f v : Y → H) = wordMap ι w v.1) :
    f.toCoordHom = CoordGroup.homOfMapsToWordMap ι S T w (f.mapsToWordMap_of_rep hw) :=
  (CoordGroup.homOfMapsToWordMap_eq_iff ι S T _ _ _ _).mpr fun v hv ↦ by
    rw [← f.exists_wordMap.choose_spec ⟨v, hv⟩, ← hw ⟨v, hv⟩]

@[simp, grind =] theorem toCoordHom_ofWordMap (w : Y → GX G X)
    (hw : Set.MapsTo (wordMap ι w) (V ι S) (V ι T)) :
    (ofWordMap w hw).toCoordHom = CoordGroup.homOfMapsToWordMap ι S T w hw :=
  (ofWordMap w hw).toCoordHom_eq_homOfMapsToWordMap w fun _ ↦ rfl

/-- Evaluating `f.toCoordHom` at `v : V ι S` recovers `f v` under `CoordGroup.homEquiv`. -/
@[simp, grind =] theorem homEquiv_comp_toCoordHom (f : PolyHom ι S T) (v : V ι S) :
    CoordGroup.homEquiv ι T ((CoordGroup.evalGHom v.1 v.2).comp f.toCoordHom) = f v := by
  apply Subtype.ext; obtain ⟨w, hw⟩ := f.exists_wordMap
  rw [f.toCoordHom_eq_homOfMapsToWordMap w hw, CoordGroup.homEquiv_comp_homOfMapsToWordMap, ← hw v]

/-- Construct the polynomial morphism `V ι S → V ι T` corresponding to a `G`-homomorphism of
coordinate groups `φ : GHom (CoordGroup.coeff ι T) (CoordGroup.coeff ι S)`. -/
def ofCoordHom (φ : GHom (CoordGroup.coeff ι T) (CoordGroup.coeff ι S)) : PolyHom ι S T where
  toFun v := CoordGroup.homEquiv ι T ((CoordGroup.evalGHom v.1 v.2).comp φ)
  exists_wordMap' := by
    obtain ⟨w, hw, rfl⟩ := CoordGroup.exists_wordMap_representation ι S T φ
    exact ⟨w, fun v ↦ CoordGroup.homEquiv_comp_homOfMapsToWordMap ι S T w hw v⟩

@[simp, grind =] theorem ofCoordHom_apply (φ : GHom (CoordGroup.coeff ι T) (CoordGroup.coeff ι S))
    (v : V ι S) : ofCoordHom φ v = CoordGroup.homEquiv ι T ((CoordGroup.evalGHom v.1 v.2).comp φ) :=
  (rfl)

@[simp, grind =] theorem ofCoordHom_toCoordHom (f : PolyHom ι S T) : ofCoordHom f.toCoordHom = f :=
  by ext v : 1; exact congrArg Subtype.val (f.homEquiv_comp_toCoordHom v)

@[simp, grind =] theorem toCoordHom_ofCoordHom
    (φ : GHom (CoordGroup.coeff ι T) (CoordGroup.coeff ι S)) : (ofCoordHom φ).toCoordHom = φ := by
  obtain ⟨w, hw, rfl⟩ := CoordGroup.exists_wordMap_representation ι S T φ
  have hrep : ofCoordHom (CoordGroup.homOfMapsToWordMap ι S T w hw) = ofWordMap w hw := by
    ext v : 1; exact CoordGroup.homEquiv_comp_homOfMapsToWordMap ι S T w hw v
  rw [hrep, toCoordHom_ofWordMap]

variable (ι S T) in
/-- **Contravariant Equivalence with Coordinate Groups** (Baumslag–Myasnikov–Remeslennikov):
polynomial morphisms `V ι S → V ι T` correspond bijectively to `G`-homomorphisms
`G_{R(T)} → G_{R(S)}`. -/
noncomputable def coordHomEquiv :
    PolyHom ι S T ≃ GHom (CoordGroup.coeff ι T) (CoordGroup.coeff ι S) :=
  ⟨toCoordHom, ofCoordHom, ofCoordHom_toCoordHom, toCoordHom_ofCoordHom⟩

@[simp, grind =] theorem coordHomEquiv_apply (f : PolyHom ι S T) :
    coordHomEquiv ι S T f = f.toCoordHom := (rfl)

@[simp, grind =] theorem coordHomEquiv_symm_apply
    (φ : GHom (CoordGroup.coeff ι T) (CoordGroup.coeff ι S)) :
    (coordHomEquiv ι S T).symm φ = ofCoordHom φ := (rfl)

@[simp, grind =] theorem toCoordHom_id :
    (PolyHom.id ι S).toCoordHom = GHom.id (CoordGroup.coeff ι S) :=
  (coordHomEquiv ι S S).symm.injective (by ext; simp)

/-- Contravariant functoriality of `toCoordHom`: `(g.comp f)^* = f^* ∘ g^*`. -/
@[simp, grind =] theorem toCoordHom_comp (g : PolyHom ι T R) (f : PolyHom ι S T) :
    (g.comp f).toCoordHom = f.toCoordHom.comp g.toCoordHom := by
  apply (coordHomEquiv ι S R).symm.injective; ext v
  have hv : CoordGroup.evalGHom (f v).1 (f v).2 =
      (CoordGroup.evalGHom v.1 v.2).comp f.toCoordHom := by
    rw [← CoordGroup.homEquiv_symm_apply]
    exact (Equiv.symm_apply_eq (CoordGroup.homEquiv ι T)).mpr (f.homEquiv_comp_toCoordHom v).symm
  simp only [coordHomEquiv_symm_apply, ofCoordHom_toCoordHom, comp_apply, ofCoordHom_apply,
    ← GHom.comp_assoc, ← hv, g.homEquiv_comp_toCoordHom]

@[simp, grind =] theorem ofCoordHom_id :
    ofCoordHom (GHom.id (CoordGroup.coeff ι S)) = PolyHom.id ι S :=
  (coordHomEquiv ι S S).injective (by simp)

@[simp, grind =] theorem ofCoordHom_comp (ψ : GHom (CoordGroup.coeff ι T) (CoordGroup.coeff ι S))
    (φ : GHom (CoordGroup.coeff ι R) (CoordGroup.coeff ι T)) :
    ofCoordHom (ψ.comp φ) = (ofCoordHom φ).comp (ofCoordHom ψ) :=
  (coordHomEquiv ι S R).injective (by simp)

end PolyHom

/-! ### Polynomial Isomorphisms and Coordinate-Group `G`-Isomorphisms -/

/-- A *polynomial isomorphism* between algebraic sets `V ι S` and `V ι T` is a bijection whose
forward and inverse maps are both polynomial morphisms. -/
structure PolyEquiv (ι : G →* H) (S : Set (GX G X)) (T : Set (GX G Y)) extends V ι S ≃ V ι T where
  /-- Polynomial representation of the forward bijection. -/
  exists_wordMap' : ∃ w : Y → GX G X, ∀ v : V ι S, (toFun v : Y → H) = wordMap ι w v.1
  /-- Polynomial representation of the inverse bijection. -/
  exists_inv_wordMap' : ∃ u : X → GX G Y, ∀ v : V ι T, (invFun v : X → H) = wordMap ι u v.1

/-- Reinterpret a polynomial isomorphism as an underlying bijection of solution sets. -/
add_decl_doc PolyEquiv.toEquiv

namespace PolyEquiv

variable {ι : G →* H} {S : Set (GX G X)} {T : Set (GX G Y)} {R : Set (GX G Z)}

/-- Polynomial isomorphisms coerce to bijections via `EquivLike`. -/
instance instEquivLike : EquivLike (PolyEquiv ι S T) (V ι S) (V ι T) where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.ext (congrFun h₁)

@[simp, grind =] theorem toEquiv_eq_coe (e : PolyEquiv ι S T) : e.toEquiv = (e : V ι S ≃ V ι T) :=
  (rfl)

/-- Two polynomial isomorphisms with the same underlying map on `V ι S` are equal. -/
@[ext] theorem ext {e₁ e₂ : PolyEquiv ι S T} (h : ∀ v : V ι S, (e₁ v : Y → H) = (e₂ v : Y → H)) :
    e₁ = e₂ := DFunLike.ext e₁ e₂ fun v ↦ Subtype.ext (h v)

/-- Two polynomial isomorphisms are equal if and only if their underlying maps agree on `V ι S`. -/
add_decl_doc PolyEquiv.ext_iff

/-- Underlying forward polynomial morphism of a polynomial isomorphism. -/
def toPolyHom (e : PolyEquiv ι S T) : PolyHom ι S T := ⟨e, e.exists_wordMap'⟩

@[simp, grind =] theorem coe_toPolyHom (e : PolyEquiv ι S T) : ⇑e.toPolyHom = e := (rfl)

/-- Underlying inverse polynomial morphism of a polynomial isomorphism. -/
def symmToPolyHom (e : PolyEquiv ι S T) : PolyHom ι T S := ⟨e.toEquiv.symm, e.exists_inv_wordMap'⟩

/-- Construct a polynomial isomorphism from mutually inverse polynomial morphisms. -/
def ofPolyHom (f : PolyHom ι S T) (g : PolyHom ι T S)
    (hgf : g.comp f = PolyHom.id ι S) (hfg : f.comp g = PolyHom.id ι T) : PolyEquiv ι S T :=
  ⟨⟨f, g, fun v ↦ DFunLike.congr_fun hgf v, fun u ↦ DFunLike.congr_fun hfg u⟩,
    f.exists_wordMap, g.exists_wordMap⟩

@[simp, grind =] theorem coe_ofPolyHom (f : PolyHom ι S T) (g : PolyHom ι T S)
    (hgf : g.comp f = PolyHom.id ι S) (hfg : f.comp g = PolyHom.id ι T) :
    ⇑(ofPolyHom f g hgf hfg) = f := (rfl)

@[simp, grind =] theorem toPolyHom_ofPolyHom (f : PolyHom ι S T) (g : PolyHom ι T S)
    (hgf : g.comp f = PolyHom.id ι S) (hfg : f.comp g = PolyHom.id ι T) :
    (ofPolyHom f g hgf hfg).toPolyHom = f := by ext; rfl

variable (ι S) in
/-- The identity polynomial isomorphism on `V ι S`. -/
protected def refl : PolyEquiv ι S S :=
  ⟨.refl (V ι S), (PolyHom.id ι S).exists_wordMap, (PolyHom.id ι S).exists_wordMap⟩

@[simp, grind =] theorem coe_refl : ⇑(PolyEquiv.refl ι S) = _root_.id := (rfl)

@[simp, grind =] theorem refl_toPolyHom : (PolyEquiv.refl ι S).toPolyHom = PolyHom.id ι S := by
  ext; rfl

/-- Inverse of a polynomial isomorphism. -/
def symm (e : PolyEquiv ι S T) : PolyEquiv ι T S :=
  ⟨e.toEquiv.symm, e.exists_inv_wordMap', e.exists_wordMap'⟩

/-- Coercion of `e.symm` coincides with the inverse of the underlying equivalence. -/
theorem coe_symm (e : PolyEquiv ι S T) : ⇑e.symm = ⇑e.toEquiv.symm := (rfl)

@[simp, grind =] theorem symm_symm (e : PolyEquiv ι S T) : e.symm.symm = e := (rfl)

@[simp, grind =] theorem apply_symm_apply (e : PolyEquiv ι S T) (u : V ι T) : e (e.symm u) = u :=
  e.toEquiv.apply_symm_apply u

@[simp, grind =] theorem symm_apply_apply (e : PolyEquiv ι S T) (v : V ι S) : e.symm (e v) = v :=
  e.toEquiv.symm_apply_apply v

@[simp, grind =] theorem symmToPolyHom_eq_symm_toPolyHom (e : PolyEquiv ι S T) :
    e.symmToPolyHom = e.symm.toPolyHom := by ext; rfl

/-- Composite of two polynomial isomorphisms. -/
def trans (e₁ : PolyEquiv ι S T) (e₂ : PolyEquiv ι T R) : PolyEquiv ι S R :=
  ⟨e₁.toEquiv.trans e₂.toEquiv, (e₂.toPolyHom.comp e₁.toPolyHom).exists_wordMap,
    (e₁.symm.toPolyHom.comp e₂.symm.toPolyHom).exists_wordMap⟩

@[simp, grind =] theorem coe_trans (e₁ : PolyEquiv ι S T) (e₂ : PolyEquiv ι T R) :
    ⇑(e₁.trans e₂) = e₂ ∘ e₁ := (rfl)

@[simp, grind =] theorem trans_toPolyHom (e₁ : PolyEquiv ι S T) (e₂ : PolyEquiv ι T R) :
    (e₁.trans e₂).toPolyHom = e₂.toPolyHom.comp e₁.toPolyHom := by ext; rfl

@[simp, grind =] theorem symm_toPolyHom_comp_toPolyHom (e : PolyEquiv ι S T) :
    e.symm.toPolyHom.comp e.toPolyHom = PolyHom.id ι S := by ext; simp

@[simp, grind =] theorem toPolyHom_comp_symm_toPolyHom (e : PolyEquiv ι S T) :
    e.toPolyHom.comp e.symm.toPolyHom = PolyHom.id ι T := by ext; simp

/-- The contravariant `G`-isomorphism `G_{R(T)} ≃*_G G_{R(S)}` induced by `e : PolyEquiv ι S T`. -/
noncomputable def toCoordGEquiv (e : PolyEquiv ι S T) :
    GEquiv (CoordGroup.coeff ι T) (CoordGroup.coeff ι S) :=
  ⟨⟨⟨e.toPolyHom.toCoordHom, e.symm.toPolyHom.toCoordHom,
      fun q ↦ by
        simpa using (DFunLike.congr_fun
          (PolyHom.toCoordHom_comp e.toPolyHom e.symm.toPolyHom) q).symm,
      fun q ↦ by
        simpa using (DFunLike.congr_fun
          (PolyHom.toCoordHom_comp e.symm.toPolyHom e.toPolyHom) q).symm⟩,
    map_mul e.toPolyHom.toCoordHom⟩, e.toPolyHom.toCoordHom.map_coeff⟩

@[simp, grind =] theorem toCoordGEquiv_toGHom (e : PolyEquiv ι S T) :
    e.toCoordGEquiv.toGHom = e.toPolyHom.toCoordHom := by ext; rfl

@[simp, grind =] theorem toCoordGEquiv_symm (e : PolyEquiv ι S T) :
    e.toCoordGEquiv.symm = e.symm.toCoordGEquiv := by ext; rfl

/-- Construct the polynomial isomorphism `V ι S ≃ V ι T` induced by a `G`-isomorphism of
coordinate groups `φ : GEquiv (CoordGroup.coeff ι T) (CoordGroup.coeff ι S)`. -/
def ofCoordGEquiv (φ : GEquiv (CoordGroup.coeff ι T) (CoordGroup.coeff ι S)) : PolyEquiv ι S T :=
  ofPolyHom (PolyHom.ofCoordHom φ.toGHom) (PolyHom.ofCoordHom φ.symm.toGHom)
    (by rw [← PolyHom.ofCoordHom_comp, φ.toGHom_comp_symm_toGHom, PolyHom.ofCoordHom_id])
    (by rw [← PolyHom.ofCoordHom_comp, φ.symm_toGHom_comp_toGHom, PolyHom.ofCoordHom_id])

@[simp, grind =] theorem ofCoordGEquiv_toPolyHom
    (φ : GEquiv (CoordGroup.coeff ι T) (CoordGroup.coeff ι S)) :
    (ofCoordGEquiv φ).toPolyHom = PolyHom.ofCoordHom φ.toGHom := by ext; rfl

@[simp, grind =] theorem ofCoordGEquiv_symm
    (φ : GEquiv (CoordGroup.coeff ι T) (CoordGroup.coeff ι S)) :
    (ofCoordGEquiv φ).symm = ofCoordGEquiv φ.symm := by ext; rfl

variable (ι S T) in
/-- **Polynomial Isomorphisms Match Coordinate-Group `G`-Isomorphisms**
(Baumslag–Myasnikov–Remeslennikov): polynomial isomorphisms `V ι S ≃ V ι T` correspond bijectively
to `G`-isomorphisms `G_{R(T)} ≃*_G G_{R(S)}`. -/
noncomputable def coordGEquiv :
    PolyEquiv ι S T ≃ GEquiv (CoordGroup.coeff ι T) (CoordGroup.coeff ι S) where
  toFun := toCoordGEquiv
  invFun := ofCoordGEquiv
  left_inv e := by
    ext v : 1; have h : (ofCoordGEquiv e.toCoordGEquiv).toPolyHom = e.toPolyHom := by simp
    exact congrArg Subtype.val (DFunLike.congr_fun h v)
  right_inv φ := by
    ext q; have h : (ofCoordGEquiv φ).toCoordGEquiv.toGHom = φ.toGHom := by simp
    exact DFunLike.congr_fun h q

@[simp, grind =] theorem coordGEquiv_apply (e : PolyEquiv ι S T) :
    coordGEquiv ι S T e = e.toCoordGEquiv := (rfl)

@[simp, grind =] theorem coordGEquiv_symm_apply
    (φ : GEquiv (CoordGroup.coeff ι T) (CoordGroup.coeff ι S)) :
    (coordGEquiv ι S T).symm φ = ofCoordGEquiv φ := (rfl)

/-- Two algebraic sets `V ι S` and `V ι T` are polynomially isomorphic iff their coordinate groups
are `G`-isomorphic. -/
theorem nonempty_polyEquiv_iff_nonempty_gEquiv :
    Nonempty (PolyEquiv ι S T) ↔
      Nonempty (GEquiv (CoordGroup.coeff ι T) (CoordGroup.coeff ι S)) :=
  (coordGEquiv ι S T).nonempty_congr

end PolyEquiv

end PolyHomSection

/-! ### 4. Cartesian Products and Graphs of Algebraic Sets -/

section ProdAndGraph

variable {G H X Y Z : Type*} [Group G] [Group H]

/-- Disjoint-variable embedding `G[X] →* G[X ⊕ Y]` sending each `x : X` to `Sum.inl x`. -/
def inlGX : GX G X →* GX G (X ⊕ Y) := Monoid.Coprod.map (.id G) (FreeGroup.map Sum.inl)

/-- Definitional formula for `inlGX`. -/
theorem inlGX_def :
    (inlGX : GX G X →* GX G (X ⊕ Y)) = Monoid.Coprod.map (.id G) (FreeGroup.map Sum.inl) := (rfl)

/-- Disjoint-variable embedding `G[Y] →* G[X ⊕ Y]` sending each `y : Y` to `Sum.inr y`. -/
def inrGX : GX G Y →* GX G (X ⊕ Y) := Monoid.Coprod.map (.id G) (FreeGroup.map Sum.inr)

/-- Definitional formula for `inrGX`. -/
theorem inrGX_def :
    (inrGX : GX G Y →* GX G (X ⊕ Y)) = Monoid.Coprod.map (.id G) (FreeGroup.map Sum.inr) := (rfl)

@[simp, grind =] theorem inlGX_inl (g : G) : (inlGX (inl g) : GX G (X ⊕ Y)) = inl g := by
  simp [inlGX]

@[simp, grind =] theorem inlGX_inr_of (x : X) :
    (inlGX (inr (FreeGroup.of x)) : GX G (X ⊕ Y)) = inr (FreeGroup.of (.inl x)) := by simp [inlGX]

@[simp, grind =] theorem inrGX_inl (g : G) : (inrGX (inl g) : GX G (X ⊕ Y)) = inl g := by
  simp [inrGX]

@[simp, grind =] theorem inrGX_inr_of (y : Y) :
    (inrGX (inr (FreeGroup.of y)) : GX G (X ⊕ Y)) = inr (FreeGroup.of (.inr y)) := by simp [inrGX]

@[simp, grind =] theorem eval_inlGX (ι : G →* H) (p : X ⊕ Y → H) (s : GX G X) :
    eval ι p (inlGX s) = eval ι (p ∘ Sum.inl) s := by simp [inlGX]

@[simp, grind =] theorem eval_inrGX (ι : G →* H) (p : X ⊕ Y → H) (t : GX G Y) :
    eval ι p (inrGX t) = eval ι (p ∘ Sum.inr) t := by simp [inrGX]

/-- The *product system* `S ⊞ T ⊆ G[X ⊕ Y]` cutting out `V ι S × V ι T` inside `H^{X ⊕ Y}`. -/
def prodSystem (S : Set (GX G X)) (T : Set (GX G Y)) : Set (GX G (X ⊕ Y)) :=
  inlGX '' S ∪ inrGX '' T

/-- Explicit set formula for `prodSystem`. -/
theorem prodSystem_def (S : Set (GX G X)) (T : Set (GX G Y)) :
    prodSystem S T = inlGX '' S ∪ inrGX '' T := (rfl)

variable {ι : G →* H} {S : Set (GX G X)} {T : Set (GX G Y)} {R : Set (GX G Z)}

/-- `p : X ⊕ Y → H` solves `prodSystem S T` iff `p ∘ Sum.inl ∈ V ι S` and `p ∘ Sum.inr ∈ V ι T`. -/
theorem mem_V_prodSystem_iff {p : X ⊕ Y → H} :
    p ∈ V ι (prodSystem S T) ↔ p ∘ Sum.inl ∈ V ι S ∧ p ∘ Sum.inr ∈ V ι T := by
  simp [prodSystem, mem_V]

/-- `Sum.elim u v` solves `prodSystem S T` iff `u ∈ V ι S` and `v ∈ V ι T`. -/
theorem sumElim_mem_V_prodSystem_iff {u : X → H} {v : Y → H} :
    Sum.elim u v ∈ V ι (prodSystem S T) ↔ u ∈ V ι S ∧ v ∈ V ι T := by
  rw [mem_V_prodSystem_iff, Sum.elim_comp_inl, Sum.elim_comp_inr]

variable (ι S T) in
/-- Canonical bijection `V ι S × V ι T ≃ V ι (prodSystem S T)` via `(u, v) ↦ Sum.elim u v`. -/
def prodVEquiv : V ι S × V ι T ≃ V ι (prodSystem S T) :=
  ⟨fun uv ↦ ⟨Sum.elim uv.1.1 uv.2.1, sumElim_mem_V_prodSystem_iff.mpr ⟨uv.1.2, uv.2.2⟩⟩,
    fun p ↦ (⟨p.1 ∘ Sum.inl, (mem_V_prodSystem_iff.mp p.2).1⟩,
      ⟨p.1 ∘ Sum.inr, (mem_V_prodSystem_iff.mp p.2).2⟩),
    fun uv ↦ Prod.ext (Subtype.ext (Sum.elim_comp_inl uv.1.1 uv.2.1))
      (Subtype.ext (Sum.elim_comp_inr uv.1.1 uv.2.1)),
    fun p ↦ Subtype.ext (Sum.elim_comp_inl_inr p.1)⟩

@[simp, grind =] theorem prodVEquiv_apply_coe (uv : V ι S × V ι T) :
    (prodVEquiv ι S T uv : X ⊕ Y → H) = Sum.elim uv.1.1 uv.2.1 := (rfl)

@[simp, grind =] theorem prodVEquiv_symm_fst_coe (p : V ι (prodSystem S T)) :
    (((prodVEquiv ι S T).symm p).1 : X → H) = p.1 ∘ Sum.inl := (rfl)

@[simp, grind =] theorem prodVEquiv_symm_snd_coe (p : V ι (prodSystem S T)) :
    (((prodVEquiv ι S T).symm p).2 : Y → H) = p.1 ∘ Sum.inr := (rfl)

variable (ι S T) in
/-- First coordinate projection `V ι (prodSystem S T) → V ι S` as a polynomial morphism. -/
def fstPolyHom : PolyHom ι (prodSystem S T) S :=
  PolyHom.ofWordMap (fun x ↦ inr (FreeGroup.of (.inl x)))
    (PolyHom.mapsTo_wordMap ι (prodSystem S T) S _ fun p hp ↦ by
      have hp' := (mem_V_prodSystem_iff.mp hp).1
      have hwm : wordMap ι (fun x : X ↦ (inr (FreeGroup.of (.inl x)) : GX G (X ⊕ Y))) p =
          p ∘ Sum.inl := funext fun _ ↦ by simp
      rwa [hwm])

@[simp, grind =] theorem fstPolyHom_apply_coe (p : V ι (prodSystem S T)) :
    (fstPolyHom ι S T p : X → H) = p.1 ∘ Sum.inl := funext fun _ ↦ by simp [fstPolyHom]

variable (ι S T) in
/-- Second coordinate projection `V ι (prodSystem S T) → V ι T` as a polynomial morphism. -/
def sndPolyHom : PolyHom ι (prodSystem S T) T :=
  PolyHom.ofWordMap (fun y ↦ inr (FreeGroup.of (.inr y)))
    (PolyHom.mapsTo_wordMap ι (prodSystem S T) T _ fun p hp ↦ by
      have hp' := (mem_V_prodSystem_iff.mp hp).2
      have hwm : wordMap ι (fun y : Y ↦ (inr (FreeGroup.of (.inr y)) : GX G (X ⊕ Y))) p =
          p ∘ Sum.inr := funext fun _ ↦ by simp
      rwa [hwm])

@[simp, grind =] theorem sndPolyHom_apply_coe (p : V ι (prodSystem S T)) :
    (sndPolyHom ι S T p : Y → H) = p.1 ∘ Sum.inr := funext fun _ ↦ by simp [sndPolyHom]

namespace PolyHom

/-- Universal pairing of `f : PolyHom ι R S` and `g : PolyHom ι R T` into `V ι (prodSystem S T)`. -/
def prodMk (f : PolyHom ι R S) (g : PolyHom ι R T) : PolyHom ι R (prodSystem S T) where
  toFun q := prodVEquiv ι S T (f q, g q)
  exists_wordMap' := by
    obtain ⟨w₁, hw₁⟩ := f.exists_wordMap; obtain ⟨w₂, hw₂⟩ := g.exists_wordMap
    refine ⟨Sum.elim w₁ w₂, fun q ↦ funext fun xy ↦ ?_⟩
    cases xy with
    | inl x => simpa [prodVEquiv] using congrFun (hw₁ q) x
    | inr y => simpa [prodVEquiv] using congrFun (hw₂ q) y

@[simp, grind =] theorem prodMk_apply_coe (f : PolyHom ι R S) (g : PolyHom ι R T) (q : V ι R) :
    (f.prodMk g q : X ⊕ Y → H) = Sum.elim (f q).1 (g q).1 := (rfl)

@[simp, grind =] theorem fstPolyHom_comp_prodMk (f : PolyHom ι R S) (g : PolyHom ι R T) :
    (fstPolyHom ι S T).comp (f.prodMk g) = f := by ext; simp

@[simp, grind =] theorem sndPolyHom_comp_prodMk (f : PolyHom ι R S) (g : PolyHom ι R T) :
    (sndPolyHom ι S T).comp (f.prodMk g) = g := by ext; simp

@[simp, grind =] theorem prodMk_fstPolyHom_sndPolyHom (h : PolyHom ι R (prodSystem S T)) :
    ((fstPolyHom ι S T).comp h).prodMk ((sndPolyHom ι S T).comp h) = h := by ext; simp [comp_apply]

variable (ι S T R) in
/-- **Categorical Product Universal Property**: polynomial morphisms into `V ι (prodSystem S T)`
correspond bijectively to pairs of polynomial morphisms into `V ι S` and `V ι T`. -/
def prodEquiv : PolyHom ι R (prodSystem S T) ≃ PolyHom ι R S × PolyHom ι R T :=
  ⟨fun h ↦ ((fstPolyHom ι S T).comp h, (sndPolyHom ι S T).comp h),
    fun fg ↦ fg.1.prodMk fg.2, prodMk_fstPolyHom_sndPolyHom,
    fun fg ↦ Prod.ext (fstPolyHom_comp_prodMk fg.1 fg.2) (sndPolyHom_comp_prodMk fg.1 fg.2)⟩

@[simp, grind =] theorem prodEquiv_apply (h : PolyHom ι R (prodSystem S T)) :
    prodEquiv ι S T R h = ((fstPolyHom ι S T).comp h, (sndPolyHom ι S T).comp h) := (rfl)

@[simp, grind =] theorem prodEquiv_symm_apply (fg : PolyHom ι R S × PolyHom ι R T) :
    (prodEquiv ι S T R).symm fg = fg.1.prodMk fg.2 := (rfl)

end PolyHom

/-- The *graph system* `Γ_w(S) ⊆ G[X ⊕ Y]` of `w : Y → G[X]` over `S ⊆ G[X]`. -/
def graphSystem (S : Set (GX G X)) (w : Y → GX G X) : Set (GX G (X ⊕ Y)) :=
  inlGX '' S ∪ Set.range fun y ↦ (inr (FreeGroup.of (.inr y)))⁻¹ * inlGX (w y)

/-- Explicit set formula for `graphSystem`. -/
theorem graphSystem_def (S : Set (GX G X)) (w : Y → GX G X) :
    graphSystem S w =
      inlGX '' S ∪ Set.range fun y ↦ (inr (FreeGroup.of (.inr y)))⁻¹ * inlGX (w y) := (rfl)

/-- `p : X ⊕ Y → H` solves `graphSystem S w` iff `p ∘ Sum.inl ∈ V ι S` and
`p ∘ Sum.inr = wordMap ι w (p ∘ Sum.inl)`. -/
theorem mem_V_graphSystem_iff {w : Y → GX G X} {p : X ⊕ Y → H} :
    p ∈ V ι (graphSystem S w) ↔
      p ∘ Sum.inl ∈ V ι S ∧ p ∘ Sum.inr = wordMap ι w (p ∘ Sum.inl) := by
  simp only [graphSystem, V_union, Set.mem_inter_iff, mem_V, Set.forall_mem_image, eval_inlGX,
    Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  refine and_congr_right' ⟨fun h ↦ funext fun y ↦ inv_mul_eq_one.mp (by simpa using h y),
    fun h y ↦ by simpa [inv_mul_eq_one] using congrFun h y⟩

/-- `Sum.elim u v` solves `graphSystem S w` iff `u ∈ V ι S` and `v = wordMap ι w u`. -/
theorem sumElim_mem_V_graphSystem_iff {w : Y → GX G X} {u : X → H} {v : Y → H} :
    Sum.elim u v ∈ V ι (graphSystem S w) ↔ u ∈ V ι S ∧ v = wordMap ι w u := by
  rw [mem_V_graphSystem_iff, Sum.elim_comp_inl, Sum.elim_comp_inr]

variable (ι S) in
/-- First coordinate projection `V ι (graphSystem S w) → V ι S` is a polynomial isomorphism with
explicit polynomial inverse `u ↦ Sum.elim u (wordMap ι w u)`. -/
def graphPolyEquiv (w : Y → GX G X) : PolyEquiv ι (graphSystem S w) S := by
  let hπ := PolyHom.mapsTo_wordMap ι (graphSystem S w) S
    (fun x ↦ inr (FreeGroup.of (.inl x))) fun p hp ↦ by
      have hp' := (mem_V_graphSystem_iff.mp hp).1
      have hwm : wordMap ι (fun x : X ↦ (inr (FreeGroup.of (.inl x)) : GX G (X ⊕ Y))) p =
          p ∘ Sum.inl := funext fun _ ↦ by simp
      rwa [hwm]
  let hsec := PolyHom.mapsTo_wordMap ι S (graphSystem S w)
    (Sum.elim (fun x ↦ inr (FreeGroup.of x)) w) fun u hu ↦ by
      have hwm : wordMap ι (Sum.elim (fun x : X ↦ (inr (FreeGroup.of x) : GX G X)) w) u =
          Sum.elim u (wordMap ι w u) := funext fun xy ↦ by cases xy <;> simp
      exact hwm ▸ sumElim_mem_V_graphSystem_iff.mpr ⟨hu, rfl⟩
  refine PolyEquiv.ofPolyHom (PolyHom.ofWordMap _ hπ) (PolyHom.ofWordMap _ hsec) ?_ (by
    ext u : 1; funext x; simp [PolyHom.comp_apply])
  ext p : 1; obtain ⟨_, hpW⟩ := mem_V_graphSystem_iff.mp p.2; funext xy
  cases xy with
  | inl x => simp [PolyHom.comp_apply]
  | inr y =>
    have hy := congrFun hpW y
    simp only [PolyHom.coe_id, id_eq]
    rw [PolyHom.comp_apply, PolyHom.ofWordMap_apply_coe, wordMap_apply, Sum.elim_inr]
    have hfst : (PolyHom.ofWordMap _ hπ p : X → H) = p.1 ∘ Sum.inl := funext fun _ ↦ by simp
    rw [hfst, ← wordMap_apply]; exact hy.symm

@[simp, grind =] theorem graphPolyEquiv_apply_coe (w : Y → GX G X) (p : V ι (graphSystem S w)) :
    (graphPolyEquiv ι S w p : X → H) = p.1 ∘ Sum.inl := funext fun _ ↦ by simp [graphPolyEquiv]

@[simp, grind =] theorem graphPolyEquiv_symm_apply_coe (w : Y → GX G X) (u : V ι S) :
    ((graphPolyEquiv ι S w).symm u : X ⊕ Y → H) = Sum.elim u.1 (wordMap ι w u.1) := by
  have hl : ((graphPolyEquiv ι S w).symm u : X ⊕ Y → H) ∘ Sum.inl = u.1 := by
    have h := congrArg Subtype.val ((graphPolyEquiv ι S w).apply_symm_apply u)
    rwa [graphPolyEquiv_apply_coe] at h
  have hp := mem_V_graphSystem_iff.mp ((graphPolyEquiv ι S w).symm u).2
  funext xy; cases xy with
  | inl x => exact congrFun hl x
  | inr y => have hr := congrFun hp.2 y; rwa [hl] at hr

variable (ι S) in
/-- Canonical `G`-isomorphism `G_{R(S)} ≃*_G G_{R(Γ_w(S))}` between the coordinate group of `S`
and the coordinate group of any graph `graphSystem S w` over `S`. -/
noncomputable def graphCoordGEquiv (w : Y → GX G X) :
    GEquiv (CoordGroup.coeff ι S) (CoordGroup.coeff ι (graphSystem S w)) :=
  (graphPolyEquiv ι S w).toCoordGEquiv

/-- Definitional formula for `graphCoordGEquiv`. -/
theorem graphCoordGEquiv_def (w : Y → GX G X) :
    graphCoordGEquiv ι S w = (graphPolyEquiv ι S w).toCoordGEquiv := (rfl)

@[simp, grind =] theorem graphCoordGEquiv_toGHom (w : Y → GX G X) :
    (graphCoordGEquiv ι S w).toGHom = (graphPolyEquiv ι S w).toPolyHom.toCoordHom :=
  PolyEquiv.toCoordGEquiv_toGHom (graphPolyEquiv ι S w)

end ProdAndGraph

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- Over `FreeGroup (Fin 2)` with the identity coefficient map, `∅ : Set (Unit → FreeGroup (Fin 2))`
is algebraic. -/
theorem isAlgebraicSet_empty_freeGroup_id :
    IsAlgebraicSet (.id (FreeGroup (Fin 2))) (∅ : Set (Unit → FreeGroup (Fin 2))) :=
  isAlgebraicSet_empty_iff.mpr ⟨FreeGroup.of 0, FreeGroup.of_ne_one 0⟩

/-- Over the trivial coefficient homomorphism `1 : Unit →* FreeGroup (Fin 2)`, the empty locus in
one variable is *not* algebraic. -/
theorem not_isAlgebraicSet_empty_trivial_coeff :
    ¬ IsAlgebraicSet (1 : Unit →* FreeGroup (Fin 2)) (∅ : Set (Unit → FreeGroup (Fin 2))) := by
  rw [isAlgebraicSet_empty_iff]; push Not; intro _; rfl

/-- Word tuple `0 ↦ x₀ * x₁`, `1 ↦ x₁` defining `(x, y) ↦ (x * y, y)` on `H^{Fin 2}`. -/
private def shearWord (G : Type*) [Group G] : Fin 2 → GX G (Fin 2)
  | 0 => inr (FreeGroup.of 0) * inr (FreeGroup.of 1)
  | 1 => inr (FreeGroup.of 1)

/-- Inverse word tuple `0 ↦ x₀ * x₁⁻¹`, `1 ↦ x₁` defining `(x, y) ↦ (x * y⁻¹, y)` on `H^{Fin 2}`. -/
private def shearInvWord (G : Type*) [Group G] : Fin 2 → GX G (Fin 2)
  | 0 => inr (FreeGroup.of 0) * (inr (FreeGroup.of 1))⁻¹
  | 1 => inr (FreeGroup.of 1)

/-- The explicit polynomial shear automorphism `(x, y) ↦ (x * y, y)` on
`V (.id H) (∅ : Set (GX H (Fin 2)))` with polynomial inverse `(x, y) ↦ (x * y⁻¹, y)`. -/
def shearPolyEquiv (H : Type*) [Group H] :
    PolyEquiv (.id H) (∅ : Set (GX H (Fin 2))) (∅ : Set (GX H (Fin 2))) :=
  PolyEquiv.ofPolyHom
    (PolyHom.ofWordMap (shearWord H) (PolyHom.mapsTo_wordMap _ _ _ _ fun _ _ ↦ by simp))
    (PolyHom.ofWordMap (shearInvWord H) (PolyHom.mapsTo_wordMap _ _ _ _ fun _ _ ↦ by simp))
    (by ext v : 1; funext i; fin_cases i <;> simp [PolyHom.comp_apply, shearWord, shearInvWord])
    (by ext v : 1; funext i; fin_cases i <;> simp [PolyHom.comp_apply, shearWord, shearInvWord])

@[simp, grind =] theorem shearPolyEquiv_apply_zero {H : Type*} [Group H]
    (v : V (.id H) (∅ : Set (GX H (Fin 2)))) :
    (shearPolyEquiv H v : Fin 2 → H) 0 = v.1 0 * v.1 1 := by simp [shearPolyEquiv, shearWord]

@[simp, grind =] theorem shearPolyEquiv_apply_one {H : Type*} [Group H]
    (v : V (.id H) (∅ : Set (GX H (Fin 2)))) :
    (shearPolyEquiv H v : Fin 2 → H) 1 = v.1 1 := by simp [shearPolyEquiv, shearWord]

/-- Over any `[Nontrivial H]`, `shearPolyEquiv H` is a non-identity polynomial automorphism. -/
theorem shearPolyEquiv_ne_refl (H : Type*) [Group H] [Nontrivial H] :
    shearPolyEquiv H ≠ PolyEquiv.refl (.id H) (∅ : Set (GX H (Fin 2))) := by
  obtain ⟨y, hy⟩ := exists_ne (1 : H); intro heq
  let v : V (.id H) (∅ : Set (GX H (Fin 2))) := ⟨fun i ↦ if i = 0 then 1 else y, by simp⟩
  have hv := congrFun (congrArg Subtype.val (DFunLike.congr_fun heq v)) 0
  have hv0 : v.1 0 = 1 := rfl
  have hv1 : v.1 1 = y := rfl
  rw [shearPolyEquiv_apply_zero, PolyEquiv.coe_refl, id_eq, hv0, hv1, one_mul] at hv; exact hy hv

end Witnesses

end PaperLib.GroupAlgGeom
