module

public import PaperLib.Algebra.Quandle.Quotient

/-!
# Congruence Generation and Universal Equational Quotients of Racks and Quandles

Building on `PaperLib.Algebra.Quandle.Quotient`, this module develops rack congruence generation
`Rack.congrGen` and the universal equational quotients `Rack.Medialization`,
`Rack.Commutativization`, and `Rack.Trivialization`, including universal factorization,
functoriality, the `Inn(R)`-orbit characterization of trivialization, the canonical surjection
`Medialization R →◃ Trivialization R`, and concrete dihedral, trivial, and conjugation models.

## Main declarations
- `Rack.CongrGenRel`, `Rack.congrGen`, `Rack.instIsCongruenceCongrGen`, `Rack.congrGen_of`,
  `Rack.congrGen_le`, `Rack.congrGen_le_iff`, `Rack.congrGen_mono`, `Rack.congrGen_map`,
  `Rack.congrGen_aut_invariant`, `Rack.congrGen_aut_iff`: congruence generation and invariance.
- `Rack.medialSetoid`, `Rack.Medialization`, `Rack.toMedialization`,
  `Rack.isAbelian_medialization`, `Rack.medializationLift`, `Rack.existsUnique_medializationLift`,
  `Rack.toMedialization_bijective_iff`, `Rack.equivMedializationOfIsAbelian`,
  `Rack.Medialization.map`, `Rack.Medialization.mapEquiv`, `Rack.medialSetoid_map_aut`:
  medialization quotient, universal property, and functoriality.
- `Rack.commSetoid`, `Rack.Commutativization`, `Rack.toCommutativization`,
  `Rack.commutativization_act_comm`, `Rack.commutativizationLift`,
  `Rack.existsUnique_commutativizationLift`, `Rack.toCommutativization_bijective_iff`,
  `Rack.equivCommutativization`, `Rack.Commutativization.map`, `Rack.Commutativization.mapEquiv`,
  `Rack.commSetoid_map_aut`: commutativization quotient, universal property, and functoriality.
- `Rack.trivSetoid`, `Rack.Trivialization`, `Rack.toTrivialization`,
  `Rack.isTrivial_trivialization`, `Rack.trivializationLift`,
  `Rack.existsUnique_trivializationLift`, `Rack.toTrivialization_bijective_iff`,
  `Rack.equivTrivializationOfIsTrivial`, `Rack.Trivialization.map`, `Rack.Trivialization.mapEquiv`,
  `Rack.trivSetoid_map_aut`, `Rack.trivSetoid_iff_orbit`, `Rack.trivializationEquivOrbit`,
  `Rack.medialSetoid_le_trivSetoid`, `Rack.medializationToTrivialization`: trivialization,
  `Inn(R)`-orbit isomorphism, and bridge.
- `Shelf.Trivial.instSubsingletonCommutativization`,
  `Quandle.instSubsingletonCommutativizationConj`, `Quandle.medializationDihedralEquiv`,
  `Quandle.commutativizationDihedralThreeEquiv`,
  `Quandle.instSubsingletonTrivializationDihedralThree`, `Quandle.trivializationDihedralFourEquiv`,
  `Quandle.natCard_trivialization_dihedral_four`: concrete models and `[Nontrivial]` witnesses.
-/

@[expose] public section

open scoped Quandles

/-! ### Rack Congruence Generation -/

namespace Rack
section CongrGen
variable {R R₁ R₂ T : Type*} [Rack R] [Rack R₁] [Rack R₂] [Rack T]

/-- Inductive relation generating the smallest rack congruence on `R` containing `r`. -/
inductive CongrGenRel (r : R → R → Prop) : R → R → Prop
  /-- Every pair related by `r` belongs to `CongrGenRel r`. -/
  | of {x y : R} : r x y → CongrGenRel r x y
  /-- Reflexivity of `CongrGenRel r`. -/
  | refl (x : R) : CongrGenRel r x x
  /-- Symmetry of `CongrGenRel r`. -/
  | symm {x y : R} : CongrGenRel r x y → CongrGenRel r y x
  /-- Transitivity of `CongrGenRel r`. -/
  | trans {x y z : R} : CongrGenRel r x y → CongrGenRel r y z → CongrGenRel r x z
  /-- Compatibility of `CongrGenRel r` with the forward rack action `◃`. -/
  | act {x x' y y' : R} :
      CongrGenRel r x x' → CongrGenRel r y y' → CongrGenRel r (x ◃ y) (x' ◃ y')
  /-- Compatibility of `CongrGenRel r` with the inverse rack action `◃⁻¹`. -/
  | invAct {x x' y y' : R} :
      CongrGenRel r x x' → CongrGenRel r y y' → CongrGenRel r (x ◃⁻¹ y) (x' ◃⁻¹ y')

/-- The smallest rack congruence `Setoid R` containing a binary relation `r : R → R → Prop`. -/
def congrGen (r : R → R → Prop) : Setoid R where
  r := CongrGenRel r
  iseqv := ⟨CongrGenRel.refl, CongrGenRel.symm, CongrGenRel.trans⟩

/-- Definitional unfolding of `Rack.congrGen`. -/
theorem congrGen_def (r : R → R → Prop) : (congrGen r).r = CongrGenRel r := rfl

/-- Explicit relation characterization of `Rack.congrGen r` via `Rack.CongrGenRel r`. -/
theorem congrGen_rel {r : R → R → Prop} {x y : R} : congrGen r x y ↔ CongrGenRel r x y := Iff.rfl

/-- `Rack.congrGen r` is a rack congruence on `R`. -/
instance instIsCongruenceCongrGen (r : R → R → Prop) : IsCongruence (congrGen r) where
  act_rel _ _ _ _ := CongrGenRel.act
  invAct_rel _ _ _ _ := CongrGenRel.invAct

/-- Every generating pair `r x y` is related by `Rack.congrGen r`. -/
theorem congrGen_of {r : R → R → Prop} {x y : R} (h : r x y) : congrGen r x y := CongrGenRel.of h

/-- `Rack.congrGen r` is contained in any rack congruence `c` containing `r`. -/
theorem congrGen_le {r : R → R → Prop} {c : Setoid R} [IsCongruence c]
    (h : ∀ x y, r x y → c x y) : congrGen r ≤ c :=
  fun _ _ hxy ↦ CongrGenRel.rec (fun hr ↦ h _ _ hr) c.refl (fun _ ↦ c.symm) (fun _ _ ↦ c.trans)
    (fun _ _ ih₁ ih₂ ↦ Shelf.IsCongruence.act_rel ih₁ ih₂)
    (fun _ _ ih₁ ih₂ ↦ IsCongruence.invAct_rel ih₁ ih₂) hxy

/-- Galois characterization of `Rack.congrGen r ≤ c` for any rack congruence `c : Setoid R`. -/
@[simp, grind =] theorem congrGen_le_iff {r : R → R → Prop} {c : Setoid R} [IsCongruence c] :
    congrGen r ≤ c ↔ ∀ x y, r x y → c x y :=
  ⟨fun hle _ _ hr ↦ hle (congrGen_of hr), congrGen_le⟩

/-- Monotonicity of `Rack.congrGen` in the generating binary relation. -/
theorem congrGen_mono {r₁ r₂ : R → R → Prop} (h : ∀ x y, r₁ x y → r₂ x y) :
    congrGen r₁ ≤ congrGen r₂ :=
  congrGen_le fun x y hr ↦ congrGen_of (h x y hr)

/-- Generating a rack congruence from an existing rack congruence `c` recovers `c`. -/
@[simp] theorem congrGen_eq_self (c : Setoid R) [IsCongruence c] : congrGen c.r = c :=
  le_antisymm (congrGen_le fun _ _ h ↦ h) fun _ _ h ↦ congrGen_of h

/-- Any shelf homomorphism `f : R →◃ T` into a rack `T` identifying `r`-pairs is constant on
`Rack.congrGen r`-classes. -/
theorem map_eq_of_congrGen {r : R → R → Prop} (f : R →◃ T)
    (hf : ∀ x y, r x y → f x = f y) {x y : R} (hxy : congrGen r x y) : f x = f y :=
  congrGen_le (c := Setoid.ker f) hf hxy

/-- Transport of generated rack congruences along `f : R₁ →◃ R₂` sending `r₁` into `congrGen r₂`. -/
theorem congrGen_map {r₁ : R₁ → R₁ → Prop} {r₂ : R₂ → R₂ → Prop} (f : R₁ →◃ R₂)
    (hf : ∀ x y, r₁ x y → congrGen r₂ (f x) (f y)) {x y : R₁}
    (hxy : congrGen r₁ x y) : congrGen r₂ (f x) (f y) :=
  Quotient.exact <| map_eq_of_congrGen ((Shelf.quotientMk (congrGen r₂)).comp f)
    (fun a b hab ↦ Quotient.sound (hf a b hab)) hxy

/-- Automorphism invariance of `Rack.congrGen`: if `α : R ≃◃ R` preserves `r`, then `α` preserves
`Rack.congrGen r`. -/
theorem congrGen_aut_invariant {r : R → R → Prop} (α : R ≃◃ R)
    (hα : ∀ x y, r x y → r (α x) (α y)) {x y : R}
    (hxy : congrGen r x y) : congrGen r (α x) (α y) :=
  congrGen_map α.toShelfHom (fun a b hab ↦ congrGen_of (hα a b hab)) hxy

/-- Two-sided automorphism invariance of `Rack.congrGen` when both `α` and `α.symm` preserve `r`. -/
theorem congrGen_aut_iff {r : R → R → Prop} (α : R ≃◃ R)
    (hα : ∀ x y, r x y → r (α x) (α y))
    (hα_symm : ∀ x y, r x y → r (α.symm x) (α.symm y)) (x y : R) :
    congrGen r (α x) (α y) ↔ congrGen r x y :=
  ⟨fun h ↦ by
      simpa only [ShelfEquiv.symm_apply_apply] using congrGen_aut_invariant α.symm hα_symm h,
    congrGen_aut_invariant α hα⟩
end CongrGen

/-! ### Medialization of a Rack or Quandle -/

section MedializationExplicit
variable (R : Type*) [Rack R]

/-- The medial rack congruence `θ_med` on `R`, generated by all pairs
`((x ◃ y) ◃ (z ◃ w), (x ◃ z) ◃ (y ◃ w))`. -/
def medialSetoid : Setoid R :=
  congrGen (fun a b ↦ ∃ x y z w : R, a = (x ◃ y) ◃ (z ◃ w) ∧ b = (x ◃ z) ◃ (y ◃ w))

/-- Definitional unfolding of `Rack.medialSetoid`. -/
theorem medialSetoid_def : medialSetoid R =
    congrGen (fun a b ↦ ∃ x y z w : R, a = (x ◃ y) ◃ (z ◃ w) ∧ b = (x ◃ z) ◃ (y ◃ w)) := rfl

/-- `Rack.medialSetoid R` is a rack congruence on `R`. -/
instance instIsCongruenceMedialSetoid : IsCongruence (medialSetoid R) :=
  instIsCongruenceCongrGen _

/-- The medialization `R^med = R / θ_med` of a rack `R`, i.e., its universal medial quotient. -/
def Medialization : Type _ := Quotient (medialSetoid R)

/-- Definitional unfolding of `Rack.Medialization`. -/
theorem medialization_def : Medialization R = Quotient (medialSetoid R) := rfl

/-- Canonical quotient rack structure on `Rack.Medialization R`. -/
instance Medialization.instRack : Rack (Medialization R) := instRackQuotient (medialSetoid R)

/-- `Rack.Medialization R` is nonempty whenever `R` is nonempty. -/
instance Medialization.instNonempty [h : Nonempty R] : Nonempty (Medialization R) :=
  h.map (Quotient.mk (medialSetoid R))

/-- `Rack.Medialization R` is inhabited whenever `R` is inhabited. -/
instance Medialization.instInhabited [Inhabited R] : Inhabited (Medialization R) :=
  ⟨Quotient.mk (medialSetoid R) default⟩

/-- `Rack.Medialization R` is finite whenever `R` is finite. -/
instance Medialization.instFinite [Finite R] : Finite (Medialization R) :=
  Quotient.finite (medialSetoid R)

/-- Canonical surjective rack homomorphism `R →◃ Medialization R`. -/
def toMedialization : R →◃ Medialization R := Shelf.quotientMk (medialSetoid R)

/-- Definitional unfolding of `Rack.toMedialization`. -/
theorem toMedialization_def : toMedialization R = Shelf.quotientMk (medialSetoid R) := rfl

/-- The canonical projection `Rack.toMedialization R` is surjective. -/
theorem surjective_toMedialization : Function.Surjective (toMedialization R) :=
  Quotient.mk_surjective

/-- The kernel congruence of `Rack.toMedialization R` is `Rack.medialSetoid R`. -/
@[simp, grind =] theorem ker_toMedialization : Setoid.ker (toMedialization R) = medialSetoid R :=
  Shelf.ker_quotientMk (medialSetoid R)
end MedializationExplicit

/-- Canonical quotient quandle structure on `Rack.Medialization Q` for a quandle `Q`. -/
instance Medialization.instQuandle (Q : Type*) [Quandle Q] : Quandle (Medialization Q) :=
  Quandle.instQuandleQuotient (medialSetoid Q)

section MedializationAPI
variable {R R₁ R₂ R₃ T : Type*} [Rack R] [Rack R₁] [Rack R₂] [Rack R₃] [Rack T]

/-- Every mediality pair `((x ◃ y) ◃ (z ◃ w), (x ◃ z) ◃ (y ◃ w))` lies in `Rack.medialSetoid R`. -/
theorem medialSetoid_rel_act (x y z w : R) :
    medialSetoid R ((x ◃ y) ◃ (z ◃ w)) ((x ◃ z) ◃ (y ◃ w)) :=
  congrGen_of ⟨x, y, z, w, rfl, rfl⟩

/-- `Rack.medialSetoid R ≤ c` iff `c` identifies all mediality pairs. -/
theorem medialSetoid_le_iff {c : Setoid R} [IsCongruence c] :
    medialSetoid R ≤ c ↔ ∀ x y z w : R, c ((x ◃ y) ◃ (z ◃ w)) ((x ◃ z) ◃ (y ◃ w)) := by
  rw [medialSetoid_def, congrGen_le_iff]
  exact ⟨fun h x y z w ↦ h _ _ ⟨x, y, z, w, rfl, rfl⟩,
    fun h _ _ ⟨x, y, z, w, ha, hb⟩ ↦ ha ▸ hb ▸ h x y z w⟩

/-- `Rack.medialSetoid R` equals `⊥` iff `R` is medial (`Rack.IsAbelian R`). -/
@[simp, grind =] theorem medialSetoid_eq_bot_iff : medialSetoid R = ⊥ ↔ IsAbelian R := by
  rw [← le_bot_iff, medialSetoid_le_iff, isAbelian_iff]; rfl

/-- Every rack automorphism `α : R ≃◃ R` preserves `Rack.medialSetoid R`. -/
@[simp, grind =] theorem medialSetoid_map_aut (α : R ≃◃ R) (x y : R) :
    medialSetoid R (α x) (α y) ↔ medialSetoid R x y :=
  congrGen_aut_iff α
    (fun _ _ ⟨a, b, c, d, ha, hb⟩ ↦ ⟨α a, α b, α c, α d, by simp [ha], by simp [hb]⟩)
    (fun _ _ ⟨a, b, c, d, ha, hb⟩ ↦
      ⟨α.symm a, α.symm b, α.symm c, α.symm d, by simp [ha], by simp [hb]⟩) x y

/-- Equality of images in `Rack.Medialization R` iff `Rack.medialSetoid R` holds. -/
theorem toMedialization_eq_iff {x y : R} :
    toMedialization R x = toMedialization R y ↔ medialSetoid R x y := Quotient.eq

/-- Shelf homomorphisms out of `Rack.Medialization R` are determined on `toMedialization R`. -/
@[ext] theorem Medialization.hom_ext {S : Type*} [Shelf S] {g₁ g₂ : Medialization R →◃ S}
    (h : g₁.comp (toMedialization R) = g₂.comp (toMedialization R)) : g₁ = g₂ :=
  DFunLike.ext _ _ fun q ↦ Quotient.inductionOn q fun x ↦ DFunLike.congr_fun h x

variable (R) in
/-- The medialization `Rack.Medialization R` of every rack `R` is medial (`Rack.IsAbelian`). -/
theorem isAbelian_medialization : IsAbelian (Medialization R) := by
  rw [isAbelian_iff]; intro a b c d
  obtain ⟨x, rfl⟩ := surjective_toMedialization R a
  obtain ⟨y, rfl⟩ := surjective_toMedialization R b
  obtain ⟨z, rfl⟩ := surjective_toMedialization R c
  obtain ⟨w, rfl⟩ := surjective_toMedialization R d
  simp only [← (toMedialization R).map_act]; exact Quotient.sound (medialSetoid_rel_act x y z w)

/-- Universal lift of `f : R →◃ T` into a medial rack `T` across `Rack.toMedialization R`. -/
def medializationLift (f : R →◃ T) (hT : IsAbelian T) : Medialization R →◃ T :=
  Shelf.quotientLift (medialSetoid R) f fun _ _ hxx' ↦
    map_eq_of_congrGen f (fun _ _ ⟨a, b, c, d, ha, hb⟩ ↦
      ha ▸ hb ▸ by simp only [ShelfHom.map_act]; exact isAbelian_iff.mp hT (f a) (f b) (f c) (f d))
      hxx'

/-- Evaluation of `Rack.medializationLift f hT` on `toMedialization R x`. -/
@[simp, grind =] theorem medializationLift_toMedialization (f : R →◃ T) (hT : IsAbelian T)
    (x : R) : medializationLift f hT (toMedialization R x) = f x := rfl

/-- Precomposing `Rack.medializationLift f hT` with `Rack.toMedialization R` recovers `f`. -/
@[simp, grind =] theorem medializationLift_comp (f : R →◃ T) (hT : IsAbelian T) :
    (medializationLift f hT).comp (toMedialization R) = f := DFunLike.ext _ _ fun _ ↦ rfl

/-- Uniqueness of the shelf homomorphism `Medialization R →◃ T` factoring `f`. -/
theorem medializationLift_unique (f : R →◃ T) (hT : IsAbelian T) (g : Medialization R →◃ T)
    (hg : g.comp (toMedialization R) = f) : g = medializationLift f hT :=
  Medialization.hom_ext (hg.trans (medializationLift_comp f hT).symm)

/-- Universal property of `Rack.Medialization R` for homomorphisms into medial racks. -/
theorem existsUnique_medializationLift (f : R →◃ T) (hT : IsAbelian T) :
    ∃! g : Medialization R →◃ T, g.comp (toMedialization R) = f :=
  ⟨medializationLift f hT, medializationLift_comp f hT, medializationLift_unique f hT⟩

variable (R) in
/-- `Rack.toMedialization R` is bijective iff `R` is medial (`Rack.IsAbelian R`). -/
@[simp, grind =] theorem toMedialization_bijective_iff :
    Function.Bijective (toMedialization R) ↔ IsAbelian R :=
  ⟨fun hbij ↦ (isAbelian_congr (ShelfEquiv.ofBijective (toMedialization R) hbij)).mpr
      (isAbelian_medialization R),
    fun hR ↦ ⟨Function.LeftInverse.injective (g := medializationLift (ShelfHom.id R) hR)
        fun _ ↦ rfl, surjective_toMedialization R⟩⟩

/-- Canonical rack isomorphism `R ≃◃ Medialization R` when `R` is already medial. -/
def equivMedializationOfIsAbelian (hR : IsAbelian R) : R ≃◃ Medialization R where
  toFun := toMedialization R
  invFun := medializationLift (ShelfHom.id R) hR
  left_inv _ := rfl
  right_inv q := Quotient.inductionOn q fun _ ↦ rfl
  map_act' := (toMedialization R).map_act

/-- Forward evaluation of `Rack.equivMedializationOfIsAbelian`. -/
@[simp, grind =] theorem equivMedializationOfIsAbelian_apply (hR : IsAbelian R) (x : R) :
    equivMedializationOfIsAbelian hR x = toMedialization R x := rfl

/-- Inverse evaluation of `Rack.equivMedializationOfIsAbelian` on `toMedialization R x`. -/
@[simp, grind =] theorem equivMedializationOfIsAbelian_symm_toMedialization (hR : IsAbelian R)
    (x : R) : (equivMedializationOfIsAbelian hR).symm (toMedialization R x) = x := rfl

namespace Medialization
/-- Functorial action of `Rack.Medialization` on shelf homomorphisms between racks. -/
def map (f : R₁ →◃ R₂) : Medialization R₁ →◃ Medialization R₂ :=
  medializationLift ((toMedialization R₂).comp f) (isAbelian_medialization R₂)

/-- Evaluation of `Rack.Medialization.map f` on `toMedialization R₁ x`. -/
@[simp, grind =] theorem map_toMedialization (f : R₁ →◃ R₂) (x : R₁) :
    map f (toMedialization R₁ x) = toMedialization R₂ (f x) := rfl

/-- Naturality square `(map f).comp (toMedialization R₁) = (toMedialization R₂).comp f`. -/
@[simp] theorem map_comp_toMedialization (f : R₁ →◃ R₂) :
    (map f).comp (toMedialization R₁) = (toMedialization R₂).comp f := rfl

variable (R) in
/-- `Rack.Medialization.map` preserves identity homomorphisms. -/
@[simp] theorem map_id : map (ShelfHom.id R) = ShelfHom.id (Medialization R) := hom_ext rfl

/-- `Rack.Medialization.map` preserves composition of shelf homomorphisms. -/
theorem map_comp (g : R₂ →◃ R₃) (f : R₁ →◃ R₂) : map (g.comp f) = (map g).comp (map f) :=
  hom_ext rfl

/-- Functorial rack isomorphism `Medialization R₁ ≃◃ Medialization R₂` induced by `e : R₁ ≃◃ R₂`. -/
def mapEquiv (e : R₁ ≃◃ R₂) : Medialization R₁ ≃◃ Medialization R₂ where
  toFun := map e.toShelfHom
  invFun := map e.symm.toShelfHom
  left_inv q := Quotient.inductionOn q fun x ↦ congrArg (toMedialization R₁) (e.symm_apply_apply x)
  right_inv q := Quotient.inductionOn q fun y ↦ congrArg (toMedialization R₂) (e.apply_symm_apply y)
  map_act' := (map e.toShelfHom).map_act

/-- Evaluation of `Rack.Medialization.mapEquiv e` on `toMedialization R₁ x`. -/
@[simp, grind =] theorem mapEquiv_toMedialization (e : R₁ ≃◃ R₂) (x : R₁) :
    mapEquiv e (toMedialization R₁ x) = toMedialization R₂ (e x) := rfl

/-- Symmetry of `Rack.Medialization.mapEquiv` commutes with `ShelfEquiv.symm`. -/
@[simp, grind =] theorem mapEquiv_symm (e : R₁ ≃◃ R₂) : (mapEquiv e).symm = mapEquiv e.symm := rfl

variable (R) in
/-- `Rack.Medialization.mapEquiv` preserves `ShelfEquiv.refl`. -/
@[simp] theorem mapEquiv_refl :
    mapEquiv (ShelfEquiv.refl R) = ShelfEquiv.refl (Medialization R) := by
  ext q; exact Quotient.inductionOn q fun _ ↦ rfl

/-- `Rack.Medialization.mapEquiv` preserves `ShelfEquiv.trans`. -/
theorem mapEquiv_trans (e₁ : R₁ ≃◃ R₂) (e₂ : R₂ ≃◃ R₃) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) := by
  ext q; exact Quotient.inductionOn q fun _ ↦ rfl
end Medialization
end MedializationAPI

/-! ### Commutativization of a Rack or Quandle -/

section CommutativizationExplicit
variable (R : Type*) [Rack R]

/-- The commutativity rack congruence `θ_com` on `R`, generated by all pairs `(x ◃ y, y ◃ x)`. -/
def commSetoid : Setoid R := congrGen (fun a b ↦ ∃ x y : R, a = x ◃ y ∧ b = y ◃ x)

/-- Definitional unfolding of `Rack.commSetoid`. -/
theorem commSetoid_def :
    commSetoid R = congrGen (fun a b ↦ ∃ x y : R, a = x ◃ y ∧ b = y ◃ x) := rfl

/-- `Rack.commSetoid R` is a rack congruence on `R`. -/
instance instIsCongruenceCommSetoid : IsCongruence (commSetoid R) := instIsCongruenceCongrGen _

/-- The commutativization `R^com = R / θ_com` of a rack `R`, i.e., its universal commutative
quotient. -/
def Commutativization : Type _ := Quotient (commSetoid R)

/-- Definitional unfolding of `Rack.Commutativization`. -/
theorem commutativization_def : Commutativization R = Quotient (commSetoid R) := rfl

/-- Canonical quotient rack structure on `Rack.Commutativization R`. -/
instance Commutativization.instRack : Rack (Commutativization R) := instRackQuotient (commSetoid R)

/-- `Rack.Commutativization R` is nonempty whenever `R` is nonempty. -/
instance Commutativization.instNonempty [h : Nonempty R] : Nonempty (Commutativization R) :=
  h.map (Quotient.mk (commSetoid R))

/-- `Rack.Commutativization R` is inhabited whenever `R` is inhabited. -/
instance Commutativization.instInhabited [Inhabited R] : Inhabited (Commutativization R) :=
  ⟨Quotient.mk (commSetoid R) default⟩

/-- `Rack.Commutativization R` is finite whenever `R` is finite. -/
instance Commutativization.instFinite [Finite R] : Finite (Commutativization R) :=
  Quotient.finite (commSetoid R)

/-- Canonical surjective rack homomorphism `R →◃ Commutativization R`. -/
def toCommutativization : R →◃ Commutativization R := Shelf.quotientMk (commSetoid R)

/-- Definitional unfolding of `Rack.toCommutativization`. -/
theorem toCommutativization_def : toCommutativization R = Shelf.quotientMk (commSetoid R) := rfl

/-- The canonical projection `Rack.toCommutativization R` is surjective. -/
theorem surjective_toCommutativization : Function.Surjective (toCommutativization R) :=
  Quotient.mk_surjective

/-- The kernel congruence of `Rack.toCommutativization R` is `Rack.commSetoid R`. -/
@[simp, grind =] theorem ker_toCommutativization :
    Setoid.ker (toCommutativization R) = commSetoid R := Shelf.ker_quotientMk (commSetoid R)
end CommutativizationExplicit

/-- Canonical quotient quandle structure on `Rack.Commutativization Q` for a quandle `Q`. -/
instance Commutativization.instQuandle (Q : Type*) [Quandle Q] : Quandle (Commutativization Q) :=
  Quandle.instQuandleQuotient (commSetoid Q)

section CommutativizationAPI
variable {R R₁ R₂ R₃ T : Type*} [Rack R] [Rack R₁] [Rack R₂] [Rack R₃] [Rack T]

/-- Every commutativity pair `(x ◃ y, y ◃ x)` lies in `Rack.commSetoid R`. -/
theorem commSetoid_rel_act (x y : R) : commSetoid R (x ◃ y) (y ◃ x) :=
  congrGen_of ⟨x, y, rfl, rfl⟩

/-- `Rack.commSetoid R ≤ c` iff `c` identifies `x ◃ y` and `y ◃ x` for all `x, y : R`. -/
theorem commSetoid_le_iff {c : Setoid R} [IsCongruence c] :
    commSetoid R ≤ c ↔ ∀ x y : R, c (x ◃ y) (y ◃ x) := by
  rw [commSetoid_def, congrGen_le_iff]
  exact ⟨fun h x y ↦ h _ _ ⟨x, y, rfl, rfl⟩, fun h _ _ ⟨x, y, ha, hb⟩ ↦ ha ▸ hb ▸ h x y⟩

/-- `Rack.commSetoid R` equals `⊥` iff `x ◃ y = y ◃ x` for all `x, y : R`. -/
@[simp, grind =] theorem commSetoid_eq_bot_iff : commSetoid R = ⊥ ↔ ∀ x y : R, x ◃ y = y ◃ x := by
  rw [← le_bot_iff, commSetoid_le_iff]; rfl

/-- Every rack automorphism `α : R ≃◃ R` preserves `Rack.commSetoid R`. -/
@[simp, grind =] theorem commSetoid_map_aut (α : R ≃◃ R) (x y : R) :
    commSetoid R (α x) (α y) ↔ commSetoid R x y :=
  congrGen_aut_iff α
    (fun _ _ ⟨a, b, ha, hb⟩ ↦ ⟨α a, α b, by simp [ha], by simp [hb]⟩)
    (fun _ _ ⟨a, b, ha, hb⟩ ↦ ⟨α.symm a, α.symm b, by simp [ha], by simp [hb]⟩) x y

/-- Equality of images in `Rack.Commutativization R` iff `Rack.commSetoid R` holds. -/
theorem toCommutativization_eq_iff {x y : R} :
    toCommutativization R x = toCommutativization R y ↔ commSetoid R x y := Quotient.eq

/-- Shelf homomorphisms out of `Rack.Commutativization R` are determined on
`toCommutativization R`. -/
@[ext] theorem Commutativization.hom_ext {S : Type*} [Shelf S] {g₁ g₂ : Commutativization R →◃ S}
    (h : g₁.comp (toCommutativization R) = g₂.comp (toCommutativization R)) : g₁ = g₂ :=
  DFunLike.ext _ _ fun q ↦ Quotient.inductionOn q fun x ↦ DFunLike.congr_fun h x

variable (R) in
/-- The rack action on `Rack.Commutativization R` is commutative (`x ◃ y = y ◃ x`). -/
theorem commutativization_act_comm (x y : Commutativization R) : x ◃ y = y ◃ x := by
  obtain ⟨a, rfl⟩ := surjective_toCommutativization R x
  obtain ⟨b, rfl⟩ := surjective_toCommutativization R y
  simp only [← (toCommutativization R).map_act]; exact Quotient.sound (commSetoid_rel_act a b)

/-- Universal lift of `f : R →◃ T` into a commutative rack `T` across
`Rack.toCommutativization R`. -/
def commutativizationLift (f : R →◃ T) (hT : ∀ x y : T, x ◃ y = y ◃ x) :
    Commutativization R →◃ T :=
  Shelf.quotientLift (commSetoid R) f fun _ _ hxx' ↦
    map_eq_of_congrGen f (fun _ _ ⟨a, b, ha, hb⟩ ↦
      ha ▸ hb ▸ by simp only [ShelfHom.map_act]; exact hT (f a) (f b)) hxx'

/-- Evaluation of `Rack.commutativizationLift f hT` on `toCommutativization R x`. -/
@[simp, grind =] theorem commutativizationLift_toCommutativization (f : R →◃ T)
    (hT : ∀ x y : T, x ◃ y = y ◃ x) (x : R) :
    commutativizationLift f hT (toCommutativization R x) = f x := rfl

/-- Precomposing `Rack.commutativizationLift f hT` with `Rack.toCommutativization R` recovers
`f`. -/
@[simp, grind =] theorem commutativizationLift_comp (f : R →◃ T)
    (hT : ∀ x y : T, x ◃ y = y ◃ x) :
    (commutativizationLift f hT).comp (toCommutativization R) = f := DFunLike.ext _ _ fun _ ↦ rfl

/-- Uniqueness of the shelf homomorphism `Commutativization R →◃ T` factoring `f`. -/
theorem commutativizationLift_unique (f : R →◃ T) (hT : ∀ x y : T, x ◃ y = y ◃ x)
    (g : Commutativization R →◃ T) (hg : g.comp (toCommutativization R) = f) :
    g = commutativizationLift f hT :=
  Commutativization.hom_ext (hg.trans (commutativizationLift_comp f hT).symm)

/-- Universal property of `Rack.Commutativization R` for homomorphisms into commutative racks. -/
theorem existsUnique_commutativizationLift (f : R →◃ T) (hT : ∀ x y : T, x ◃ y = y ◃ x) :
    ∃! g : Commutativization R →◃ T, g.comp (toCommutativization R) = f :=
  ⟨commutativizationLift f hT, commutativizationLift_comp f hT,
    commutativizationLift_unique f hT⟩

variable (R) in
/-- `Rack.toCommutativization R` is bijective iff `x ◃ y = y ◃ x` for all `x, y : R`. -/
@[simp, grind =] theorem toCommutativization_bijective_iff :
    Function.Bijective (toCommutativization R) ↔ ∀ x y : R, x ◃ y = y ◃ x :=
  ⟨fun hbij x y ↦ hbij.1 <| by simp only [ShelfHom.map_act, commutativization_act_comm R],
    fun hR ↦ ⟨Function.LeftInverse.injective (g := commutativizationLift (ShelfHom.id R) hR)
        fun _ ↦ rfl, surjective_toCommutativization R⟩⟩

/-- Canonical rack isomorphism `R ≃◃ Commutativization R` when `R` is already commutative. -/
def equivCommutativization (hR : ∀ x y : R, x ◃ y = y ◃ x) : R ≃◃ Commutativization R where
  toFun := toCommutativization R
  invFun := commutativizationLift (ShelfHom.id R) hR
  left_inv _ := rfl
  right_inv q := Quotient.inductionOn q fun _ ↦ rfl
  map_act' := (toCommutativization R).map_act

/-- Forward evaluation of `Rack.equivCommutativization`. -/
@[simp, grind =] theorem equivCommutativization_apply (hR : ∀ x y : R, x ◃ y = y ◃ x) (x : R) :
    equivCommutativization hR x = toCommutativization R x := rfl

/-- Inverse evaluation of `Rack.equivCommutativization` on `toCommutativization R x`. -/
@[simp, grind =] theorem equivCommutativization_symm_toCommutativization
    (hR : ∀ x y : R, x ◃ y = y ◃ x) (x : R) :
    (equivCommutativization hR).symm (toCommutativization R x) = x := rfl

namespace Commutativization
/-- Functorial action of `Rack.Commutativization` on shelf homomorphisms between racks. -/
def map (f : R₁ →◃ R₂) : Commutativization R₁ →◃ Commutativization R₂ :=
  commutativizationLift ((toCommutativization R₂).comp f) (commutativization_act_comm R₂)

/-- Evaluation of `Rack.Commutativization.map f` on `toCommutativization R₁ x`. -/
@[simp, grind =] theorem map_toCommutativization (f : R₁ →◃ R₂) (x : R₁) :
    map f (toCommutativization R₁ x) = toCommutativization R₂ (f x) := rfl

/-- Naturality square `(map f).comp (toCommutativization R₁) = (toCommutativization R₂).comp f`. -/
@[simp] theorem map_comp_toCommutativization (f : R₁ →◃ R₂) :
    (map f).comp (toCommutativization R₁) = (toCommutativization R₂).comp f := rfl

variable (R) in
/-- `Rack.Commutativization.map` preserves identity homomorphisms. -/
@[simp] theorem map_id : map (ShelfHom.id R) = ShelfHom.id (Commutativization R) := hom_ext rfl

/-- `Rack.Commutativization.map` preserves composition of shelf homomorphisms. -/
theorem map_comp (g : R₂ →◃ R₃) (f : R₁ →◃ R₂) : map (g.comp f) = (map g).comp (map f) :=
  hom_ext rfl

/-- Functorial rack isomorphism `Commutativization R₁ ≃◃ Commutativization R₂` induced by
`e : R₁ ≃◃ R₂`. -/
def mapEquiv (e : R₁ ≃◃ R₂) : Commutativization R₁ ≃◃ Commutativization R₂ where
  toFun := map e.toShelfHom
  invFun := map e.symm.toShelfHom
  left_inv q := Quotient.inductionOn q fun x ↦
    congrArg (toCommutativization R₁) (e.symm_apply_apply x)
  right_inv q := Quotient.inductionOn q fun y ↦
    congrArg (toCommutativization R₂) (e.apply_symm_apply y)
  map_act' := (map e.toShelfHom).map_act

/-- Evaluation of `Rack.Commutativization.mapEquiv e` on `toCommutativization R₁ x`. -/
@[simp, grind =] theorem mapEquiv_toCommutativization (e : R₁ ≃◃ R₂) (x : R₁) :
    mapEquiv e (toCommutativization R₁ x) = toCommutativization R₂ (e x) := rfl

/-- Symmetry of `Rack.Commutativization.mapEquiv` commutes with `ShelfEquiv.symm`. -/
@[simp, grind =] theorem mapEquiv_symm (e : R₁ ≃◃ R₂) : (mapEquiv e).symm = mapEquiv e.symm := rfl

variable (R) in
/-- `Rack.Commutativization.mapEquiv` preserves `ShelfEquiv.refl`. -/
@[simp] theorem mapEquiv_refl :
    mapEquiv (ShelfEquiv.refl R) = ShelfEquiv.refl (Commutativization R) := by
  ext q; exact Quotient.inductionOn q fun _ ↦ rfl

/-- `Rack.Commutativization.mapEquiv` preserves `ShelfEquiv.trans`. -/
theorem mapEquiv_trans (e₁ : R₁ ≃◃ R₂) (e₂ : R₂ ≃◃ R₃) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) := by
  ext q; exact Quotient.inductionOn q fun _ ↦ rfl
end Commutativization
end CommutativizationAPI

/-! ### Trivialization, Orbit Characterization, and Medial-to-Trivial Bridge -/

section TrivializationExplicit
variable (R : Type*) [Rack R]
/-- The trivialization rack congruence `θ_tr` on `R`, generated by all pairs `(x ◃ y, y)`. -/
def trivSetoid : Setoid R := congrGen (fun a b ↦ ∃ x y : R, a = x ◃ y ∧ b = y)

/-- Definitional unfolding of `Rack.trivSetoid`. -/
theorem trivSetoid_def : trivSetoid R = congrGen (fun a b ↦ ∃ x y : R, a = x ◃ y ∧ b = y) := rfl

/-- `Rack.trivSetoid R` is a rack congruence on `R`. -/
instance instIsCongruenceTrivSetoid : IsCongruence (trivSetoid R) := instIsCongruenceCongrGen _

/-- The trivialization `R^tr = R / θ_tr` of a rack `R`, i.e., its universal trivial quotient. -/
def Trivialization : Type _ := Quotient (trivSetoid R)

/-- Definitional unfolding of `Rack.Trivialization`. -/
theorem trivialization_def : Trivialization R = Quotient (trivSetoid R) := rfl

/-- Canonical quotient rack structure on `Rack.Trivialization R`. -/
instance Trivialization.instRack : Rack (Trivialization R) := instRackQuotient (trivSetoid R)

/-- `Rack.Trivialization R` is a quandle for every rack `R` (since `[x] ◃ [x] = [x]`). -/
instance Trivialization.instQuandle : Quandle (Trivialization R) :=
  { Trivialization.instRack R with
    fix := fun {q} ↦ Quotient.inductionOn q fun x ↦ Quotient.sound (congrGen_of ⟨x, x, rfl, rfl⟩) }

/-- `Rack.Trivialization R` is nonempty whenever `R` is nonempty. -/
instance Trivialization.instNonempty [h : Nonempty R] : Nonempty (Trivialization R) :=
  h.map (Quotient.mk (trivSetoid R))

/-- `Rack.Trivialization R` is inhabited whenever `R` is inhabited. -/
instance Trivialization.instInhabited [Inhabited R] : Inhabited (Trivialization R) :=
  ⟨Quotient.mk (trivSetoid R) default⟩

/-- `Rack.Trivialization R` is finite whenever `R` is finite. -/
instance Trivialization.instFinite [Finite R] : Finite (Trivialization R) :=
  Quotient.finite (trivSetoid R)

/-- Canonical surjective rack homomorphism `R →◃ Trivialization R`. -/
def toTrivialization : R →◃ Trivialization R := Shelf.quotientMk (trivSetoid R)

/-- Definitional unfolding of `Rack.toTrivialization`. -/
theorem toTrivialization_def : toTrivialization R = Shelf.quotientMk (trivSetoid R) := rfl

/-- The canonical projection `Rack.toTrivialization R` is surjective. -/
theorem surjective_toTrivialization : Function.Surjective (toTrivialization R) :=
  Quotient.mk_surjective

/-- The kernel congruence of `Rack.toTrivialization R` is `Rack.trivSetoid R`. -/
@[simp, grind =] theorem ker_toTrivialization : Setoid.ker (toTrivialization R) = trivSetoid R :=
  Shelf.ker_quotientMk (trivSetoid R)
end TrivializationExplicit

section TrivializationAPI
variable {R R₁ R₂ R₃ : Type*} [Rack R] [Rack R₁] [Rack R₂] [Rack R₃]

/-- Every left-action pair `(x ◃ y, y)` lies in `Rack.trivSetoid R`. -/
theorem trivSetoid_rel_act (x y : R) : trivSetoid R (x ◃ y) y := congrGen_of ⟨x, y, rfl, rfl⟩

/-- `Rack.trivSetoid R ≤ c` iff `c` identifies `x ◃ y` and `y` for all `x, y : R`. -/
theorem trivSetoid_le_iff {c : Setoid R} [IsCongruence c] :
    trivSetoid R ≤ c ↔ ∀ x y : R, c (x ◃ y) y := by
  rw [trivSetoid_def, congrGen_le_iff]
  exact ⟨fun h x y ↦ h _ _ ⟨x, y, rfl, rfl⟩, fun h _ _ ⟨x, y, ha, hb⟩ ↦ ha ▸ hb ▸ h x y⟩

/-- `Rack.trivSetoid R` equals `⊥` iff `R` is a trivial shelf (`Shelf.IsTrivial R`). -/
@[simp, grind =] theorem trivSetoid_eq_bot_iff : trivSetoid R = ⊥ ↔ Shelf.IsTrivial R := by
  rw [← le_bot_iff, trivSetoid_le_iff, Shelf.isTrivial_iff]; rfl

/-- Every rack automorphism `α : R ≃◃ R` preserves `Rack.trivSetoid R`. -/
@[simp, grind =] theorem trivSetoid_map_aut (α : R ≃◃ R) (x y : R) :
    trivSetoid R (α x) (α y) ↔ trivSetoid R x y :=
  congrGen_aut_iff α
    (fun _ _ ⟨a, b, ha, hb⟩ ↦ ⟨α a, α b, by simp [ha], congrArg α hb⟩)
    (fun _ _ ⟨a, b, ha, hb⟩ ↦ ⟨α.symm a, α.symm b, by simp [ha], congrArg α.symm hb⟩) x y

/-- Equality of images in `Rack.Trivialization R` iff `Rack.trivSetoid R` holds. -/
theorem toTrivialization_eq_iff {x y : R} :
    toTrivialization R x = toTrivialization R y ↔ trivSetoid R x y := Quotient.eq

/-- Shelf homomorphisms out of `Rack.Trivialization R` are determined on `toTrivialization R`. -/
@[ext] theorem Trivialization.hom_ext {S : Type*} [Shelf S] {g₁ g₂ : Trivialization R →◃ S}
    (h : g₁.comp (toTrivialization R) = g₂.comp (toTrivialization R)) : g₁ = g₂ :=
  DFunLike.ext _ _ fun q ↦ Quotient.inductionOn q fun x ↦ DFunLike.congr_fun h x

variable (R) in
/-- The trivialization `Rack.Trivialization R` of every rack `R` is a trivial shelf. -/
theorem isTrivial_trivialization : Shelf.IsTrivial (Trivialization R) := by
  rw [Shelf.isTrivial_iff]; intro a b
  obtain ⟨x, rfl⟩ := surjective_toTrivialization R a
  obtain ⟨y, rfl⟩ := surjective_toTrivialization R b
  rw [← (toTrivialization R).map_act]; exact Quotient.sound (trivSetoid_rel_act x y)

/-- Forward action on `Rack.Trivialization R` is right projection `x ◃ y = y`. -/
@[simp, grind =] theorem Trivialization.act_eq (x y : Trivialization R) : x ◃ y = y :=
  Shelf.isTrivial_iff.mp (isTrivial_trivialization R) x y

/-- Inverse action on `Rack.Trivialization R` is right projection `x ◃⁻¹ y = y`. -/
@[simp, grind =] theorem Trivialization.invAct_eq (x y : Trivialization R) : x ◃⁻¹ y = y :=
  (isTrivial_iff_invAct.mp (isTrivial_trivialization R)) x y

private lemma map_eq_of_trivSetoid {S : Type*} [Shelf S] (f : R →◃ S) (hS : Shelf.IsTrivial S)
    {x x' : R} (hxx' : trivSetoid R x x') : f x = f x' := by
  have hact : ∀ u v : R, f (u ◃ v) = f v := fun u v ↦ by
    rw [f.map_act, Shelf.isTrivial_iff.mp hS (f u) (f v)]
  have hinv : ∀ u v : R, f (u ◃⁻¹ v) = f v := fun u v ↦ by
    simpa only [Rack.act_invAct_eq] using (hact u (u ◃⁻¹ v)).symm
  exact CongrGenRel.rec (fun ⟨a, b, ha, hb⟩ ↦ ha ▸ hb ▸ hact a b) (fun _ ↦ rfl)
    (fun _ ih ↦ ih.symm) (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
    (fun _ _ _ ih₂ ↦ (hact _ _).trans (ih₂.trans (hact _ _).symm))
    (fun _ _ _ ih₂ ↦ (hinv _ _).trans (ih₂.trans (hinv _ _).symm)) hxx'

/-- Universal lift of `f : R →◃ S` into a trivial shelf `S` across `Rack.toTrivialization R`. -/
def trivializationLift {S : Type*} [Shelf S] (f : R →◃ S) (hS : Shelf.IsTrivial S) :
    Trivialization R →◃ S :=
  Shelf.quotientLift (trivSetoid R) f (by exact fun _ _ hxx' ↦ map_eq_of_trivSetoid f hS hxx')

/-- Evaluation of `Rack.trivializationLift f hS` on `toTrivialization R x`. -/
@[simp, grind =] theorem trivializationLift_toTrivialization {S : Type*} [Shelf S] (f : R →◃ S)
    (hS : Shelf.IsTrivial S) (x : R) :
    trivializationLift f hS (toTrivialization R x) = f x := rfl

/-- Precomposing `Rack.trivializationLift f hS` with `Rack.toTrivialization R` recovers `f`. -/
@[simp, grind =] theorem trivializationLift_comp {S : Type*} [Shelf S] (f : R →◃ S)
    (hS : Shelf.IsTrivial S) : (trivializationLift f hS).comp (toTrivialization R) = f :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- Uniqueness of the shelf homomorphism `Trivialization R →◃ S` factoring `f`. -/
theorem trivializationLift_unique {S : Type*} [Shelf S] (f : R →◃ S) (hS : Shelf.IsTrivial S)
    (g : Trivialization R →◃ S) (hg : g.comp (toTrivialization R) = f) :
    g = trivializationLift f hS :=
  Trivialization.hom_ext (hg.trans (trivializationLift_comp f hS).symm)

/-- Universal property of `Rack.Trivialization R` for homomorphisms into trivial shelves. -/
theorem existsUnique_trivializationLift {S : Type*} [Shelf S] (f : R →◃ S)
    (hS : Shelf.IsTrivial S) : ∃! g : Trivialization R →◃ S, g.comp (toTrivialization R) = f :=
  ⟨trivializationLift f hS, trivializationLift_comp f hS, trivializationLift_unique f hS⟩

variable (R) in
/-- `Rack.toTrivialization R` is bijective iff `R` is a trivial shelf (`Shelf.IsTrivial R`). -/
@[simp, grind =] theorem toTrivialization_bijective_iff :
    Function.Bijective (toTrivialization R) ↔ Shelf.IsTrivial R :=
  ⟨fun hbij ↦ (Shelf.isTrivial_congr (ShelfEquiv.ofBijective (toTrivialization R) hbij)).mpr
      (isTrivial_trivialization R),
    fun hR ↦ ⟨Function.LeftInverse.injective (g := trivializationLift (ShelfHom.id R) hR)
        fun _ ↦ rfl, surjective_toTrivialization R⟩⟩

/-- Canonical rack isomorphism `R ≃◃ Trivialization R` when `R` is already a trivial shelf. -/
def equivTrivializationOfIsTrivial (hR : Shelf.IsTrivial R) : R ≃◃ Trivialization R where
  toFun := toTrivialization R
  invFun := trivializationLift (ShelfHom.id R) hR
  left_inv _ := rfl
  right_inv q := Quotient.inductionOn q fun _ ↦ rfl
  map_act' := (toTrivialization R).map_act

/-- Forward evaluation of `Rack.equivTrivializationOfIsTrivial`. -/
@[simp, grind =] theorem equivTrivializationOfIsTrivial_apply (hR : Shelf.IsTrivial R) (x : R) :
    equivTrivializationOfIsTrivial hR x = toTrivialization R x := rfl

/-- Inverse evaluation of `Rack.equivTrivializationOfIsTrivial` on `toTrivialization R x`. -/
@[simp, grind =] theorem equivTrivializationOfIsTrivial_symm_toTrivialization
    (hR : Shelf.IsTrivial R) (x : R) :
    (equivTrivializationOfIsTrivial hR).symm (toTrivialization R x) = x := rfl

namespace Trivialization
/-- Functorial action of `Rack.Trivialization` on shelf homomorphisms between racks. -/
def map (f : R₁ →◃ R₂) : Trivialization R₁ →◃ Trivialization R₂ :=
  trivializationLift ((toTrivialization R₂).comp f) (isTrivial_trivialization R₂)

/-- Evaluation of `Rack.Trivialization.map f` on `toTrivialization R₁ x`. -/
@[simp, grind =] theorem map_toTrivialization (f : R₁ →◃ R₂) (x : R₁) :
    map f (toTrivialization R₁ x) = toTrivialization R₂ (f x) := rfl

/-- Naturality square `(map f).comp (toTrivialization R₁) = (toTrivialization R₂).comp f`. -/
@[simp] theorem map_comp_toTrivialization (f : R₁ →◃ R₂) :
    (map f).comp (toTrivialization R₁) = (toTrivialization R₂).comp f := rfl

variable (R) in
/-- `Rack.Trivialization.map` preserves identity homomorphisms. -/
@[simp] theorem map_id : map (ShelfHom.id R) = ShelfHom.id (Trivialization R) := hom_ext rfl

/-- `Rack.Trivialization.map` preserves composition of shelf homomorphisms. -/
theorem map_comp (g : R₂ →◃ R₃) (f : R₁ →◃ R₂) : map (g.comp f) = (map g).comp (map f) :=
  hom_ext rfl

/-- Functorial quandle isomorphism `Trivialization R₁ ≃◃ Trivialization R₂` induced by
`e : R₁ ≃◃ R₂`. -/
def mapEquiv (e : R₁ ≃◃ R₂) : Trivialization R₁ ≃◃ Trivialization R₂ where
  toFun := map e.toShelfHom
  invFun := map e.symm.toShelfHom
  left_inv q := Quotient.inductionOn q fun x ↦
    congrArg (toTrivialization R₁) (e.symm_apply_apply x)
  right_inv q := Quotient.inductionOn q fun y ↦
    congrArg (toTrivialization R₂) (e.apply_symm_apply y)
  map_act' := (map e.toShelfHom).map_act

/-- Evaluation of `Rack.Trivialization.mapEquiv e` on `toTrivialization R₁ x`. -/
@[simp, grind =] theorem mapEquiv_toTrivialization (e : R₁ ≃◃ R₂) (x : R₁) :
    mapEquiv e (toTrivialization R₁ x) = toTrivialization R₂ (e x) := rfl

/-- Symmetry of `Rack.Trivialization.mapEquiv` commutes with `ShelfEquiv.symm`. -/
@[simp, grind =] theorem mapEquiv_symm (e : R₁ ≃◃ R₂) : (mapEquiv e).symm = mapEquiv e.symm := rfl

variable (R) in
/-- `Rack.Trivialization.mapEquiv` preserves `ShelfEquiv.refl`. -/
@[simp] theorem mapEquiv_refl :
    mapEquiv (ShelfEquiv.refl R) = ShelfEquiv.refl (Trivialization R) := by
  ext q; exact Quotient.inductionOn q fun _ ↦ rfl

/-- `Rack.Trivialization.mapEquiv` preserves `ShelfEquiv.trans`. -/
theorem mapEquiv_trans (e₁ : R₁ ≃◃ R₂) (e₂ : R₂ ≃◃ R₃) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) := by
  ext q; exact Quotient.inductionOn q fun _ ↦ rfl
end Trivialization

/-! #### Orbit Characterization of Trivialization and Medial-to-Trivial Bridge -/

private lemma trivSetoid_smul_innerAutSubgroup {g : R ≃◃ R} (hg : g ∈ innerAutSubgroup R) :
    ∀ x : R, trivSetoid R x (g x) := by
  induction hg using Subgroup.closure_induction with
  | mem u hu => obtain ⟨a, rfl⟩ := hu; exact fun x ↦ (trivSetoid R).symm (trivSetoid_rel_act a x)
  | one => exact fun x ↦ (trivSetoid R).refl x
  | mul _ v _ _ ihu ihv => exact fun x ↦ (trivSetoid R).trans (ihv x) (ihu (v x))
  | inv u _ ihu =>
    intro x; have h := (trivSetoid R).symm (ihu (u⁻¹ x)); rwa [ShelfEquiv.apply_inv_self] at h

section OrbitAndBridge
variable (R)

/-- Canonical surjective shelf homomorphism onto the trivial quandle of `Inn(R)`-orbits. -/
def toOrbitTrivial :
    R →◃ Shelf.Trivial (MulAction.orbitRel.Quotient (innerAutSubgroup R) R) where
  toFun x := .ofVal (Quotient.mk (MulAction.orbitRel (innerAutSubgroup R) R) x)
  map_act' := fun {x _} ↦ congrArg Shelf.Trivial.ofVal <|
    Quotient.sound ⟨⟨innerAut x, innerAut_mem_innerAutSubgroup x⟩, rfl⟩

/-- Orbit characterization of `Rack.trivSetoid R`: two elements of `R` are identified in the
trivialization iff they lie in the same orbit under `Rack.innerAutSubgroup R`. -/
theorem trivSetoid_iff_orbit (x y : R) :
    trivSetoid R x y ↔ ∃ g : innerAutSubgroup R, g • x = y := by
  refine ⟨fun hxy ↦ ?_, fun ⟨⟨g, hg⟩, hgx⟩ ↦ hgx ▸ trivSetoid_smul_innerAutSubgroup hg x⟩
  have heq : toOrbitTrivial R x = toOrbitTrivial R y := by
    rw [← trivializationLift_toTrivialization (toOrbitTrivial R) (Shelf.Trivial.isTrivial _) x,
      ← trivializationLift_toTrivialization (toOrbitTrivial R) (Shelf.Trivial.isTrivial _) y,
      toTrivialization_eq_iff.mpr hxy]
  obtain ⟨g, hg⟩ := Quotient.exact (congrArg Shelf.Trivial.val heq)
  exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩

/-- `Rack.trivSetoid R` coincides with `MulAction.orbitRel (innerAutSubgroup R) R`. -/
theorem trivSetoid_eq_orbitRel : trivSetoid R = MulAction.orbitRel (innerAutSubgroup R) R := by
  ext x y; rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact ⟨fun h ↦ (trivSetoid_iff_orbit R y x).mp ((trivSetoid R).symm h),
    fun h ↦ (trivSetoid R).symm ((trivSetoid_iff_orbit R y x).mpr h)⟩

/-- Canonical quandle isomorphism identifying `Rack.Trivialization R` with the trivial quandle on
the `Inn(R)`-orbit space `MulAction.orbitRel.Quotient (Rack.innerAutSubgroup R) R`. -/
def trivializationEquivOrbit :
    Trivialization R ≃◃ Shelf.Trivial (MulAction.orbitRel.Quotient (innerAutSubgroup R) R) where
  toFun := trivializationLift (toOrbitTrivial R) (Shelf.Trivial.isTrivial _)
  invFun u := Quotient.liftOn u.val (toTrivialization R)
    (by exact fun _ _ hxy ↦ toTrivialization_eq_iff.mpr (by rwa [trivSetoid_eq_orbitRel R]))
  left_inv q := Quotient.inductionOn q fun _ ↦ rfl
  right_inv := fun ⟨q⟩ ↦ congrArg Shelf.Trivial.ofVal (Quotient.inductionOn q fun _ ↦ rfl)
  map_act' := (trivializationLift (toOrbitTrivial R) (Shelf.Trivial.isTrivial _)).map_act

/-- Inclusion of congruences `medialSetoid R ≤ trivSetoid R`. -/
theorem medialSetoid_le_trivSetoid : medialSetoid R ≤ trivSetoid R := by
  rw [medialSetoid_le_iff]; intro x y z w; rw [← toTrivialization_eq_iff]
  simp only [ShelfHom.map_act, Trivialization.act_eq]

/-- Canonical surjective rack homomorphism `Medialization R →◃ Trivialization R`. -/
def medializationToTrivialization : Medialization R →◃ Trivialization R :=
  medializationLift (toTrivialization R) (isTrivial_trivialization R).isAbelian

/-- Precomposing `Rack.medializationToTrivialization R` with `Rack.toMedialization R`. -/
@[simp, grind =] theorem medializationToTrivialization_comp_toMedialization :
    (medializationToTrivialization R).comp (toMedialization R) = toTrivialization R := rfl

/-- `Rack.medializationToTrivialization R` is surjective. -/
theorem surjective_medializationToTrivialization :
    Function.Surjective (medializationToTrivialization R) :=
  fun q ↦ let ⟨x, hx⟩ := surjective_toTrivialization R q; ⟨toMedialization R x, hx⟩

/-- On a finite rack `R`, `Nat.card (Trivialization R) ≤ Nat.card (Medialization R)`. -/
theorem natCard_trivialization_le_medialization [Finite R] :
    Nat.card (Trivialization R) ≤ Nat.card (Medialization R) :=
  Nat.card_le_card_of_surjective (medializationToTrivialization R)
    (surjective_medializationToTrivialization R)
end OrbitAndBridge

/-- Evaluation of `Rack.toOrbitTrivial R` at `x : R`. -/
@[simp, grind =] theorem toOrbitTrivial_apply (x : R) :
    toOrbitTrivial R x = .ofVal (Quotient.mk (MulAction.orbitRel (innerAutSubgroup R) R) x) := rfl

/-- Forward evaluation of `Rack.trivializationEquivOrbit` on `toTrivialization R x`. -/
@[simp, grind =] theorem trivializationEquivOrbit_toTrivialization (x : R) :
    trivializationEquivOrbit R (toTrivialization R x) =
      .ofVal (Quotient.mk (MulAction.orbitRel (innerAutSubgroup R) R) x) := rfl

/-- Inverse evaluation of `Rack.trivializationEquivOrbit` on an orbit class. -/
@[simp, grind =] theorem trivializationEquivOrbit_symm_ofVal_mk (x : R) :
    (trivializationEquivOrbit R).symm
        (.ofVal (Quotient.mk (MulAction.orbitRel (innerAutSubgroup R) R) x)) =
      toTrivialization R x := rfl

/-- Evaluation of `Rack.medializationToTrivialization R` on `toMedialization R x`. -/
@[simp, grind =] theorem medializationToTrivialization_toMedialization (x : R) :
    medializationToTrivialization R (toMedialization R x) = toTrivialization R x := rfl

/-- `Rack.IsConnected R` holds iff `R` is nonempty and `Rack.Trivialization R` is a subsingleton. -/
theorem isConnected_iff_nonempty_and_subsingleton_trivialization :
    IsConnected R ↔ Nonempty R ∧ Subsingleton (Trivialization R) := by
  rw [isConnected_def, MulAction.pretransitive_iff_subsingleton_quotient]
  exact and_congr_right fun _ ↦
    ((trivializationEquivOrbit R).toEquiv.trans (Shelf.Trivial.equiv _)).subsingleton_congr.symm

/-- The trivialization of every connected rack is a subsingleton. -/
theorem IsConnected.subsingleton_trivialization (h : IsConnected R) :
    Subsingleton (Trivialization R) :=
  (isConnected_iff_nonempty_and_subsingleton_trivialization.mp h).2
end TrivializationAPI
end Rack

/-! ### Concrete Models and Nontrivial Separation Witnesses -/

namespace Shelf.Trivial
/-- On `Shelf.Trivial X`, `Rack.commSetoid` is `⊤` (`x ◃ y = y` and `y ◃ x = x`). -/
@[simp] theorem commSetoid_eq_top (X : Type*) : Rack.commSetoid (Trivial X) = ⊤ :=
  Setoid.ext fun x y ↦ ⟨fun _ ↦ trivial, fun _ ↦ Rack.commSetoid_rel_act y x⟩

/-- The commutativization of any trivial quandle `Shelf.Trivial X` is a subsingleton. -/
instance instSubsingletonCommutativization (X : Type*) :
    Subsingleton (Rack.Commutativization (Trivial X)) :=
  ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun x y ↦ Quotient.sound (Rack.commSetoid_rel_act y x)⟩
end Shelf.Trivial

namespace Quandle
/-- On `Quandle.Conj G`, `Rack.commSetoid` is `⊤` (`1 ◃ y = y` while `y ◃ 1 = 1`). -/
@[simp] theorem commSetoid_conj_eq_top (G : Type*) [Group G] : Rack.commSetoid (Conj G) = ⊤ := by
  refine Setoid.ext fun x y ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  have h1 : ∀ z : Conj G, Rack.commSetoid (Conj G) z (1 : Conj G) := fun z ↦ by
    simpa only [conj_act_eq_conj, one_mul, inv_one, mul_one, mul_inv_cancel] using
      Rack.commSetoid_rel_act (1 : Conj G) z
  exact (Rack.commSetoid (Conj G)).trans (h1 x) ((Rack.commSetoid (Conj G)).symm (h1 y))

/-- The commutativization of any conjugation quandle `Quandle.Conj G` is a subsingleton. -/
instance instSubsingletonCommutativizationConj (G : Type*) [Group G] :
    Subsingleton (Rack.Commutativization (Conj G)) :=
  ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun _ _ ↦
    Quotient.sound (by rw [commSetoid_conj_eq_top]; trivial)⟩

/-- For every `n : ℕ`, `Rack.Medialization (Quandle.Dihedral n) ≃◃ Quandle.Dihedral n`. -/
def medializationDihedralEquiv (n : ℕ) : Rack.Medialization (Dihedral n) ≃◃ Dihedral n :=
  (Rack.equivMedializationOfIsAbelian (isAbelian_dihedral n)).symm

/-- Evaluation of `Quandle.medializationDihedralEquiv n` on `toMedialization _ x`. -/
@[simp, grind =] theorem medializationDihedralEquiv_toMedialization (n : ℕ) (x : Dihedral n) :
    medializationDihedralEquiv n (Rack.toMedialization (Dihedral n) x) = x := rfl

/-- Inverse of `Quandle.medializationDihedralEquiv n` is `Rack.toMedialization (Dihedral n)`. -/
@[simp, grind =] theorem medializationDihedralEquiv_symm_apply (n : ℕ) (x : Dihedral n) :
    (medializationDihedralEquiv n).symm x = Rack.toMedialization (Dihedral n) x := rfl

/-- The action on `Quandle.Dihedral 3` is commutative (`2 * x - y = 2 * y - x` in `ZMod 3`). -/
theorem dihedral_three_act_comm (x y : Dihedral 3) : x ◃ y = y ◃ x := by
  ext; simp only [Dihedral.toZMod_act]
  generalize Dihedral.toZMod x = a, Dihedral.toZMod y = b; revert a b; decide

/-- Canonical quandle isomorphism `Rack.Commutativization (Dihedral 3) ≃◃ Dihedral 3`. -/
def commutativizationDihedralThreeEquiv : Rack.Commutativization (Dihedral 3) ≃◃ Dihedral 3 :=
  (Rack.equivCommutativization dihedral_three_act_comm).symm

/-- `Rack.Commutativization (Quandle.Dihedral 3)` is nontrivial. -/
instance instNontrivialCommutativizationDihedralThree :
    Nontrivial (Rack.Commutativization (Dihedral 3)) :=
  commutativizationDihedralThreeEquiv.symm.injective.nontrivial

/-- For every odd `n : ℕ`, `Rack.Trivialization (Quandle.Dihedral n)` is a subsingleton. -/
theorem subsingleton_trivialization_dihedral_of_odd {n : ℕ} (hn : Odd n) :
    Subsingleton (Rack.Trivialization (Dihedral n)) :=
  (isConnected_dihedral_of_odd hn).subsingleton_trivialization

/-- `Rack.Trivialization (Quandle.Dihedral 3)` is a subsingleton. -/
instance instSubsingletonTrivializationDihedralThree :
    Subsingleton (Rack.Trivialization (Dihedral 3)) :=
  subsingleton_trivialization_dihedral_of_odd ⟨1, rfl⟩

/-- `Rack.Trivialization (Quandle.Dihedral 3)` has cardinality `1`. -/
theorem natCard_trivialization_dihedral_three :
    Nat.card (Rack.Trivialization (Dihedral 3)) = 1 := Nat.card_unique

private lemma dihedral_four_trivSetoid_of_parity {x y : Dihedral 4}
    (h : ((Dihedral.toZMod x).val : ZMod 2) = ((Dihedral.toZMod y).val : ZMod 2)) :
    Rack.trivSetoid (Dihedral 4) x y := by
  have h20 := Rack.trivSetoid_rel_act (Dihedral.ofZMod (1 : ZMod 4)) (Dihedral.ofZMod 0)
  have h31 := Rack.trivSetoid_rel_act (Dihedral.ofZMod (0 : ZMod 4)) (Dihedral.ofZMod 1)
  have hcases : ∀ a b : ZMod 4, (a.val : ZMod 2) = (b.val : ZMod 2) →
      a = b ∨ (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨ (a = 3 ∧ b = 1) ∨ (a = 1 ∧ b = 3) := by decide
  rw [← Dihedral.ofZMod_toZMod x, ← Dihedral.ofZMod_toZMod y]
  rcases hcases (Dihedral.toZMod x) (Dihedral.toZMod y) h with
    rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (Rack.trivSetoid (Dihedral 4)).refl _
  · exact h20
  · exact (Rack.trivSetoid (Dihedral 4)).symm h20
  · exact h31
  · exact (Rack.trivSetoid (Dihedral 4)).symm h31

/-- Explicit quandle isomorphism
`Rack.Trivialization (Quandle.Dihedral 4) ≃◃ Shelf.Trivial (ZMod 2)` via parity modulo `2`. -/
noncomputable def trivializationDihedralFourEquiv :
    Rack.Trivialization (Dihedral 4) ≃◃ Shelf.Trivial (ZMod 2) :=
  ShelfEquiv.ofBijective
    (Rack.trivializationLift dihedralFourParityHom (Shelf.Trivial.isTrivial (ZMod 2)))
    (by
      exact ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun _ _ hxy ↦
          Quotient.sound (dihedral_four_trivSetoid_of_parity (congrArg Shelf.Trivial.val hxy)),
        fun y ↦ let ⟨x, hx⟩ := surjective_dihedralFourParityHom y
          ⟨Rack.toTrivialization (Dihedral 4) x, hx⟩⟩)

/-- Evaluation of `Quandle.trivializationDihedralFourEquiv` on `toTrivialization _ x`. -/
@[simp, grind =] theorem val_trivializationDihedralFourEquiv_toTrivialization (x : Dihedral 4) :
    (trivializationDihedralFourEquiv (Rack.toTrivialization (Dihedral 4) x)).val =
      ((Dihedral.toZMod x).val : ZMod 2) := rfl

/-- The trivialization `Rack.Trivialization (Quandle.Dihedral 4)` has cardinality `2`. -/
theorem natCard_trivialization_dihedral_four : Nat.card (Rack.Trivialization (Dihedral 4)) = 2 :=
  (Nat.card_congr (trivializationDihedralFourEquiv.toEquiv.trans
    (Shelf.Trivial.equiv (ZMod 2)))).trans (Nat.card_zmod 2)

/-- `Rack.Trivialization (Quandle.Dihedral 4)` is nontrivial. -/
instance instNontrivialTrivializationDihedralFour :
    Nontrivial (Rack.Trivialization (Dihedral 4)) :=
  trivializationDihedralFourEquiv.symm.injective.nontrivial

/-- Nontrivial witness of a quandle (`Conj (Equiv.Perm (Fin 3))`) whose medial congruence is
strictly between `⊥` and `⊤`. -/
theorem exists_nontrivial_medialSetoid_ne_bot_and_ne_top :
    ∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q),
      Rack.medialSetoid Q ≠ ⊥ ∧ Rack.medialSetoid Q ≠ ⊤ := by
  refine ⟨Conj (Equiv.Perm (Fin 3)), inferInstance, inferInstance, ?_, ?_⟩
  · rw [ne_eq, Rack.medialSetoid_eq_bot_iff]; exact not_isAbelian_conj_perm_fin3
  · intro htop
    let f : Conj (Equiv.Perm (Fin 3)) →◃ Shelf.Trivial Bool :=
      ⟨fun σ ↦ .ofVal (decide (σ = 1)), fun {_ _} ↦
        congrArg Shelf.Trivial.ofVal (decide_eq_decide.mpr (by simp))⟩
    have hrel : Rack.medialSetoid (Conj (Equiv.Perm (Fin 3))) 1 (Equiv.swap 0 1) := by
      rw [htop]; trivial
    have hf1 : f 1 = f (Equiv.swap 0 1) := by
      rw [← Rack.medializationLift_toMedialization f (Shelf.Trivial.isTrivial Bool).isAbelian,
        ← Rack.medializationLift_toMedialization f (Shelf.Trivial.isTrivial Bool).isAbelian,
        Rack.toMedialization_eq_iff.mpr hrel]
    exact absurd (congrArg Shelf.Trivial.val hf1) (by decide)

/-- Nontrivial witnesses showing `Rack.Commutativization Q` can be either nontrivial (`Dihedral 3`)
or a subsingleton (`Shelf.Trivial Bool`) on nontrivial quandles `Q`. -/
theorem exists_nontrivial_commutativization_and_subsingleton :
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q), Nontrivial (Rack.Commutativization Q)) ∧
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q), Subsingleton (Rack.Commutativization Q)) :=
  ⟨⟨Dihedral 3, inferInstance, inferInstance, inferInstance⟩,
   ⟨Shelf.Trivial Bool, inferInstance, inferInstance, inferInstance⟩⟩

/-- Nontrivial witnesses showing `Rack.Trivialization Q` can be either nontrivial (`Dihedral 4`) or
a subsingleton (`Dihedral 3`) on nontrivial quandles `Q`. -/
theorem exists_nontrivial_trivialization_and_subsingleton :
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q), Nontrivial (Rack.Trivialization Q)) ∧
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q), Subsingleton (Rack.Trivialization Q)) :=
  have : Fact (1 < 4) := ⟨by decide⟩
  ⟨⟨Dihedral 4, inferInstance, inferInstance, inferInstance⟩,
   ⟨Dihedral 3, inferInstance, inferInstance, inferInstance⟩⟩
end Quandle

end
