module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.RingTheory.Ideal.Span

/-!
# Amalgamated Algebra Along an Ideal and Ring Duplication

Given commutative rings `R₁` and `R₂`, a ring homomorphism `f : R₁ →+* R₂`, and an ideal
`J : Ideal R₂`, the *amalgamated algebra* of `R₁` with `R₂` along `J` with respect to `f`
(introduced by D'Anna, Finocchiaro, and Fontana) is the subring
`R₁ ⋈^f J := {(r₁, r₂) ∈ R₁ × R₂ | r₂ - f r₁ ∈ J}` of the direct product `R₁ × R₂`. When
`R₁ = R₂ = R` and `f = RingHom.id R`, this construction specializes to the *amalgamated
duplication* `R ⋈ J` of `R` along `J`.

## Main definitions

- `PaperLib.Ring.amalgamation`: the amalgamated subring `R₁ ⋈^f J ≤ R₁ × R₂`.
- `PaperLib.Ring.amalgamationMk`: canonical element constructor `(r₁, f r₁ + j)` in `R₁ ⋈^f J`.
- `PaperLib.Ring.amalgamationFstHom`: first-coordinate ring homomorphism `R₁ ⋈^f J →+* R₁`.
- `PaperLib.Ring.imagePlusIdeal`: the target subring `f(R₁) + J ≤ R₂`.
- `PaperLib.Ring.amalgamationSndHom`: second-coordinate ring homomorphism
  `R₁ ⋈^f J →+* f(R₁) + J`.
- `PaperLib.Ring.duplication`, `PaperLib.Ring.imagePlusIdealIdEquiv`: specialization to
  `f = RingHom.id R` and canonical ring isomorphism
  `PaperLib.Ring.imagePlusIdeal (RingHom.id R) J ≃+* R`.
- `PaperLib.Ideal.amalgamationLeft`, `PaperLib.Ideal.amalgamationRight`: pullback ideals along
  the first and second projection homomorphisms of `R₁ ⋈^f J`.
- `PaperLib.Ring.intZModSixAmalgamation`: concrete amalgamation `ℤ ⋈^π (2)` inside `ℤ × ZMod 6`.

## Main results

- `PaperLib.Ring.exists_eq_of_mem_amalgamation`, `PaperLib.Ring.exists_eq_of_mem_imagePlusIdeal`:
  additive decompositions of `R₁ ⋈^f J` and `f(R₁) + J`.
- `PaperLib.Ring.amalgamationFstHom_surjective`, `PaperLib.Ring.ker_amalgamationFstHom`:
  surjectivity of the first projection and kernel `{0} × J`.
- `PaperLib.Ring.amalgamationSndHom_surjective`, `PaperLib.Ring.ker_amalgamationSndHom`:
  surjectivity of the second projection and kernel `f⁻¹(J) × {0}`.
- `PaperLib.Ring.intZModSixAmalgamation_ne_top`,
  `PaperLib.Ring.ker_amalgamationFstHom_intZModSix_ne_bot`,
  `PaperLib.Ring.ker_amalgamationSndHom_intZModSix_ne_bot`,
  `PaperLib.Ring.intSpanThreeDuplication_ne_top`,
  `PaperLib.Ring.imagePlusIdeal_intProdSpanTwo_ne_top`: concrete `ℤ` and `ZMod 6` witnesses of
  non-collapse and nontrivial projection kernels.

## References

- Marco D'Anna, Carmelo Antonio Finocchiaro, and Marco Fontana, *Amalgamated algebras along an
  ideal*, in *Commutative Algebra and its Applications*, De Gruyter, 2009, pp. 155–172,
  DOI: `10.1515/9783110213188.155`.
- Jung Wook Lim and Dong Yeol Oh, *S-Noetherian properties on amalgamated algebras along an
  ideal*, Journal of Pure and Applied Algebra (2013),
  DOI: `10.1016/j.jpaa.2013.11.003`.
-/

public section

namespace PaperLib.Ring

section Amalgamation

variable {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]

/-- The amalgamated algebra `R₁ ⋈^f J` of `R₁` with `R₂` along an ideal `J` of `R₂` with respect to
a ring homomorphism `f : R₁ →+* R₂`, realized as the subring
`{x : R₁ × R₂ | x.2 - f x.1 ∈ J}` of `R₁ × R₂`. -/
@[expose] def amalgamation (f : R₁ →+* R₂) (J : Ideal R₂) : Subring (R₁ × R₂) where
  carrier := {x : R₁ × R₂ | x.2 - f x.1 ∈ J}
  mul_mem' {a b} ha hb := by
    change a.2 * b.2 - f (a.1 * b.1) ∈ J
    have hEq : a.2 * b.2 - f (a.1 * b.1) = (a.2 - f a.1) * b.2 + f a.1 * (b.2 - f b.1) := by
      rw [map_mul]
      ring
    rw [hEq]
    exact J.add_mem (J.mul_mem_right b.2 ha) (J.mul_mem_left (f a.1) hb)
  one_mem' := by
    change (1 : R₂) - f 1 ∈ J
    rw [map_one, sub_self]
    exact J.zero_mem
  add_mem' {a b} ha hb := by
    change (a.2 + b.2) - f (a.1 + b.1) ∈ J
    have hEq : (a.2 + b.2) - f (a.1 + b.1) = (a.2 - f a.1) + (b.2 - f b.1) := by
      rw [map_add]
      ring
    rw [hEq]
    exact J.add_mem ha hb
  zero_mem' := by
    change (0 : R₂) - f 0 ∈ J
    rw [map_zero, sub_self]
    exact J.zero_mem
  neg_mem' {a} ha := by
    change -a.2 - f (-a.1) ∈ J
    have hEq : -a.2 - f (-a.1) = -(a.2 - f a.1) := by
      rw [map_neg]
      ring
    rw [hEq]
    exact J.neg_mem ha

/-- Carrier characterization of `PaperLib.Ring.amalgamation f J` as a subset of `R₁ × R₂`. -/
theorem amalgamation_def (f : R₁ →+* R₂) (J : Ideal R₂) :
    (amalgamation f J : Set (R₁ × R₂)) = {x : R₁ × R₂ | x.2 - f x.1 ∈ J} :=
  rfl

@[simp, grind =]
theorem mem_amalgamation_iff {f : R₁ →+* R₂} {J : Ideal R₂} {x : R₁ × R₂} :
    x ∈ amalgamation f J ↔ x.2 - f x.1 ∈ J :=
  Iff.rfl

/-- A pair `x : R₁ × R₂` belongs to `PaperLib.Ring.amalgamation f J` if and only if it has the form
`(r₁, f r₁ + j)` for some `r₁ : R₁` and `j ∈ J`. -/
theorem exists_eq_of_mem_amalgamation {f : R₁ →+* R₂} {J : Ideal R₂} {x : R₁ × R₂} :
    x ∈ amalgamation f J ↔ ∃ r₁ : R₁, ∃ j ∈ J, x = (r₁, f r₁ + j) := by
  constructor
  · intro hx
    refine ⟨x.1, x.2 - f x.1, hx, ?_⟩
    ext
    · rfl
    · exact (add_sub_cancel (f x.1) x.2).symm
  · rintro ⟨r₁, j, hj, rfl⟩
    rw [mem_amalgamation_iff, add_sub_cancel_left]
    exact hj

/-- Canonical constructor `(r₁, f r₁ + j)` for an element of `PaperLib.Ring.amalgamation f J` from
`r₁ : R₁` and `j ∈ J`. -/
def amalgamationMk (f : R₁ →+* R₂) (J : Ideal R₂) (r₁ : R₁) (j : R₂) (hj : j ∈ J) :
    amalgamation f J :=
  ⟨(r₁, f r₁ + j), by
    rw [mem_amalgamation_iff, add_sub_cancel_left]
    exact hj⟩

/-- Definitional unfolding of `PaperLib.Ring.amalgamationMk`. -/
theorem amalgamationMk_def (f : R₁ →+* R₂) (J : Ideal R₂) (r₁ : R₁) (j : R₂) (hj : j ∈ J) :
    (amalgamationMk f J r₁ j hj : R₁ × R₂) = (r₁, f r₁ + j) := by
  rfl

@[simp, grind =]
theorem coe_amalgamationMk {f : R₁ →+* R₂} {J : Ideal R₂} (r₁ : R₁) (j : R₂) (hj : j ∈ J) :
    (amalgamationMk f J r₁ j hj : R₁ × R₂) = (r₁, f r₁ + j) := by
  rfl

theorem amalgamationMk_fst {f : R₁ →+* R₂} {J : Ideal R₂} (r₁ : R₁) (j : R₂) (hj : j ∈ J) :
    (amalgamationMk f J r₁ j hj).1.1 = r₁ := by
  rfl

theorem amalgamationMk_snd {f : R₁ →+* R₂} {J : Ideal R₂} (r₁ : R₁) (j : R₂) (hj : j ∈ J) :
    (amalgamationMk f J r₁ j hj).1.2 = f r₁ + j := by
  rfl

/-- First-coordinate projection `R₁ ⋈^f J →+* R₁` sending `(r₁, r₂)` to `r₁`. -/
@[expose] def amalgamationFstHom (f : R₁ →+* R₂) (J : Ideal R₂) : amalgamation f J →+* R₁ :=
  (RingHom.fst R₁ R₂).comp (amalgamation f J).subtype

/-- Definitional unfolding of `PaperLib.Ring.amalgamationFstHom`. -/
theorem amalgamationFstHom_def (f : R₁ →+* R₂) (J : Ideal R₂) :
    amalgamationFstHom f J = (RingHom.fst R₁ R₂).comp (amalgamation f J).subtype :=
  rfl

@[simp, grind =]
theorem amalgamationFstHom_apply {f : R₁ →+* R₂} {J : Ideal R₂} (x : amalgamation f J) :
    amalgamationFstHom f J x = x.1.1 :=
  rfl

/-- The first-coordinate ring homomorphism `PaperLib.Ring.amalgamationFstHom f J` is surjective,
with section `r₁ ↦ (r₁, f r₁)`. -/
theorem amalgamationFstHom_surjective (f : R₁ →+* R₂) (J : Ideal R₂) :
    Function.Surjective (amalgamationFstHom f J) :=
  fun r₁ ↦ ⟨amalgamationMk f J r₁ 0 J.zero_mem, by rfl⟩

/-- `RingHomSurjective` instance for `PaperLib.Ring.amalgamationFstHom f J`, enabling pushforward
of submodules along semilinear maps over `PaperLib.Ring.amalgamationFstHom f J`. -/
instance instRingHomSurjectiveAmalgamationFstHom (f : R₁ →+* R₂) (J : Ideal R₂) :
    RingHomSurjective (amalgamationFstHom f J) :=
  ⟨amalgamationFstHom_surjective f J⟩

/-- The kernel of `PaperLib.Ring.amalgamationFstHom f J` is `{0} × J`, realized as the pullback of
`Ideal.prod ⊥ J` along the subring inclusion into `R₁ × R₂`. -/
theorem ker_amalgamationFstHom (f : R₁ →+* R₂) (J : Ideal R₂) :
    RingHom.ker (amalgamationFstHom f J) =
      (Ideal.prod (⊥ : Ideal R₁) J).comap (amalgamation f J).subtype := by
  ext x
  rw [RingHom.mem_ker, amalgamationFstHom_apply, Ideal.mem_comap, Subring.coe_subtype,
    Ideal.mem_prod, Ideal.mem_bot]
  refine ⟨fun hx ↦ ⟨hx, ?_⟩, fun hx ↦ hx.1⟩
  have hmem : x.1.2 - f x.1.1 ∈ J := x.2
  rwa [hx, map_zero, sub_zero] at hmem

/-- Coordinate characterization of membership in
`RingHom.ker (PaperLib.Ring.amalgamationFstHom f J)`. -/
theorem mem_ker_amalgamationFstHom_iff {f : R₁ →+* R₂} {J : Ideal R₂} {x : amalgamation f J} :
    x ∈ RingHom.ker (amalgamationFstHom f J) ↔ x.1.1 = 0 ∧ x.1.2 ∈ J := by
  rw [ker_amalgamationFstHom, Ideal.mem_comap, Subring.coe_subtype, Ideal.mem_prod, Ideal.mem_bot]

/-- The subring `f(R₁) + J` of `R₂`, consisting of all elements `y : R₂` congruent to some `f r₁`
modulo `J`. -/
@[expose] def imagePlusIdeal (f : R₁ →+* R₂) (J : Ideal R₂) : Subring R₂ where
  carrier := {y : R₂ | ∃ r₁ : R₁, y - f r₁ ∈ J}
  mul_mem' := by
    rintro a b ⟨r₁, hr₁⟩ ⟨s₁, hs₁⟩
    refine ⟨r₁ * s₁, ?_⟩
    have hEq : a * b - f (r₁ * s₁) = (a - f r₁) * b + f r₁ * (b - f s₁) := by
      rw [map_mul]
      ring
    rw [hEq]
    exact J.add_mem (J.mul_mem_right b hr₁) (J.mul_mem_left (f r₁) hs₁)
  one_mem' := ⟨1, by rw [map_one, sub_self]; exact J.zero_mem⟩
  add_mem' := by
    rintro a b ⟨r₁, hr₁⟩ ⟨s₁, hs₁⟩
    refine ⟨r₁ + s₁, ?_⟩
    have hEq : (a + b) - f (r₁ + s₁) = (a - f r₁) + (b - f s₁) := by
      rw [map_add]
      ring
    rw [hEq]
    exact J.add_mem hr₁ hs₁
  zero_mem' := ⟨0, by rw [map_zero, sub_self]; exact J.zero_mem⟩
  neg_mem' := by
    rintro a ⟨r₁, hr₁⟩
    refine ⟨-r₁, ?_⟩
    have hEq : -a - f (-r₁) = -(a - f r₁) := by
      rw [map_neg]
      ring
    rw [hEq]
    exact J.neg_mem hr₁

/-- Carrier characterization of `PaperLib.Ring.imagePlusIdeal f J` as a subset of `R₂`. -/
theorem imagePlusIdeal_def (f : R₁ →+* R₂) (J : Ideal R₂) :
    (imagePlusIdeal f J : Set R₂) = {y : R₂ | ∃ r₁ : R₁, y - f r₁ ∈ J} :=
  rfl

@[grind =]
theorem mem_imagePlusIdeal_iff {f : R₁ →+* R₂} {J : Ideal R₂} {y : R₂} :
    y ∈ imagePlusIdeal f J ↔ ∃ r₁ : R₁, y - f r₁ ∈ J :=
  Iff.rfl

/-- An element `y : R₂` belongs to `PaperLib.Ring.imagePlusIdeal f J` if and only if
`y = f r₁ + j` for some `r₁ : R₁` and `j ∈ J`. -/
theorem exists_eq_of_mem_imagePlusIdeal {f : R₁ →+* R₂} {J : Ideal R₂} {y : R₂} :
    y ∈ imagePlusIdeal f J ↔ ∃ r₁ : R₁, ∃ j ∈ J, y = f r₁ + j := by
  constructor
  · rintro ⟨r₁, hj⟩
    exact ⟨r₁, y - f r₁, hj, (add_sub_cancel (f r₁) y).symm⟩
  · rintro ⟨r₁, j, hj, rfl⟩
    exact ⟨r₁, by rwa [add_sub_cancel_left]⟩

/-- Second-coordinate projection `R₁ ⋈^f J →+* f(R₁) + J` sending `(r₁, r₂)` to `r₂`. -/
@[expose] def amalgamationSndHom (f : R₁ →+* R₂) (J : Ideal R₂) :
    amalgamation f J →+* imagePlusIdeal f J :=
  ((RingHom.snd R₁ R₂).comp (amalgamation f J).subtype).codRestrict
    (imagePlusIdeal f J) (fun x ↦ mem_imagePlusIdeal_iff.mpr ⟨x.1.1, x.2⟩)

/-- Definitional unfolding of `PaperLib.Ring.amalgamationSndHom`. -/
theorem amalgamationSndHom_def (f : R₁ →+* R₂) (J : Ideal R₂) :
    amalgamationSndHom f J =
      ((RingHom.snd R₁ R₂).comp (amalgamation f J).subtype).codRestrict
        (imagePlusIdeal f J) (fun x ↦ mem_imagePlusIdeal_iff.mpr ⟨x.1.1, x.2⟩) :=
  rfl

@[simp, grind =]
theorem amalgamationSndHom_apply {f : R₁ →+* R₂} {J : Ideal R₂} (x : amalgamation f J) :
    (amalgamationSndHom f J x : R₂) = x.1.2 :=
  rfl

/-- The second-coordinate ring homomorphism `PaperLib.Ring.amalgamationSndHom f J` onto
`PaperLib.Ring.imagePlusIdeal f J` is surjective. -/
theorem amalgamationSndHom_surjective (f : R₁ →+* R₂) (J : Ideal R₂) :
    Function.Surjective (amalgamationSndHom f J) := by
  rintro ⟨y, hy⟩
  obtain ⟨r₁, j, hj, rfl⟩ := exists_eq_of_mem_imagePlusIdeal.mp hy
  exact ⟨amalgamationMk f J r₁ j hj, Subtype.ext (by rfl)⟩

/-- `RingHomSurjective` instance for `PaperLib.Ring.amalgamationSndHom f J`, enabling pushforward
of submodules along semilinear maps over `PaperLib.Ring.amalgamationSndHom f J`. -/
instance instRingHomSurjectiveAmalgamationSndHom (f : R₁ →+* R₂) (J : Ideal R₂) :
    RingHomSurjective (amalgamationSndHom f J) :=
  ⟨amalgamationSndHom_surjective f J⟩

/-- The kernel of `PaperLib.Ring.amalgamationSndHom f J` is `f⁻¹(J) × {0}`, realized as the
pullback of `Ideal.prod (J.comap f) ⊥` along the subring inclusion into `R₁ × R₂`. -/
theorem ker_amalgamationSndHom (f : R₁ →+* R₂) (J : Ideal R₂) :
    RingHom.ker (amalgamationSndHom f J) =
      (Ideal.prod (J.comap f) (⊥ : Ideal R₂)).comap (amalgamation f J).subtype := by
  ext x
  rw [RingHom.mem_ker, Subtype.ext_iff, amalgamationSndHom_apply, ZeroMemClass.coe_zero,
    Ideal.mem_comap, Subring.coe_subtype, Ideal.mem_prod, Ideal.mem_comap, Ideal.mem_bot]
  refine ⟨fun hx ↦ ⟨?_, hx⟩, fun hx ↦ hx.2⟩
  have hmem : x.1.2 - f x.1.1 ∈ J := x.2
  rw [hx, zero_sub] at hmem
  exact J.neg_mem_iff.mp hmem

/-- Coordinate characterization of membership in
`RingHom.ker (PaperLib.Ring.amalgamationSndHom f J)`. -/
theorem mem_ker_amalgamationSndHom_iff {f : R₁ →+* R₂} {J : Ideal R₂} {x : amalgamation f J} :
    x ∈ RingHom.ker (amalgamationSndHom f J) ↔ x.1.1 ∈ J.comap f ∧ x.1.2 = 0 := by
  rw [ker_amalgamationSndHom, Ideal.mem_comap, Subring.coe_subtype, Ideal.mem_prod, Ideal.mem_bot]

end Amalgamation

section Duplication

/-- The amalgamated duplication `R ⋈ J` of a commutative ring `R` along an ideal `J`, defined as
`PaperLib.Ring.amalgamation (RingHom.id R) J`. -/
@[expose] def duplication (R : Type*) [CommRing R] (J : Ideal R) : Subring (R × R) :=
  amalgamation (RingHom.id R) J

/-- Definitional unfolding of `PaperLib.Ring.duplication R J`. -/
theorem duplication_def (R : Type*) [CommRing R] (J : Ideal R) :
    duplication R J = amalgamation (RingHom.id R) J :=
  rfl

@[simp, grind =]
theorem mem_duplication_iff {R : Type*} [CommRing R] {J : Ideal R} {x : R × R} :
    x ∈ duplication R J ↔ x.2 - x.1 ∈ J :=
  Iff.rfl

/-- For the identity ring homomorphism `RingHom.id R`, the target subring
`PaperLib.Ring.imagePlusIdeal (RingHom.id R) J` is canonically isomorphic to `R`. -/
@[expose] def imagePlusIdealIdEquiv (R : Type*) [CommRing R] (J : Ideal R) :
    imagePlusIdeal (RingHom.id R) J ≃+* R where
  toFun y := y.1
  invFun r := ⟨r, r, by rw [RingHom.id_apply, sub_self]; exact J.zero_mem⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Definitional characterization of the underlying ring homomorphism of
`PaperLib.Ring.imagePlusIdealIdEquiv R J` as the subring inclusion into `R`. -/
theorem imagePlusIdealIdEquiv_def (R : Type*) [CommRing R] (J : Ideal R) :
    (imagePlusIdealIdEquiv R J : imagePlusIdeal (RingHom.id R) J →+* R) =
      (imagePlusIdeal (RingHom.id R) J).subtype :=
  rfl

@[simp, grind =]
theorem imagePlusIdealIdEquiv_apply {R : Type*} [CommRing R] {J : Ideal R}
    (y : imagePlusIdeal (RingHom.id R) J) :
    imagePlusIdealIdEquiv R J y = (y : R) :=
  rfl

@[simp, grind =]
theorem imagePlusIdealIdEquiv_symm_apply {R : Type*} [CommRing R] {J : Ideal R} (r : R) :
    ((imagePlusIdealIdEquiv R J).symm r : R) = r :=
  rfl

/-- `RingHomInvPair` instance for `PaperLib.Ring.imagePlusIdealIdEquiv R J` and its inverse,
enabling semilinear maps and equivalences along `PaperLib.Ring.imagePlusIdealIdEquiv R J`. -/
instance instRingHomInvPairImagePlusIdealIdEquiv (R : Type*) [CommRing R] (J : Ideal R) :
    RingHomInvPair (imagePlusIdealIdEquiv R J : imagePlusIdeal (RingHom.id R) J →+* R)
      ((imagePlusIdealIdEquiv R J).symm : R →+* imagePlusIdeal (RingHom.id R) J) :=
  RingHomInvPair.of_ringEquiv (imagePlusIdealIdEquiv R J)

/-- Symmetric `RingHomInvPair` instance for `(PaperLib.Ring.imagePlusIdealIdEquiv R J).symm` and
`PaperLib.Ring.imagePlusIdealIdEquiv R J`. -/
instance instRingHomInvPairImagePlusIdealIdEquivSymm (R : Type*) [CommRing R] (J : Ideal R) :
    RingHomInvPair ((imagePlusIdealIdEquiv R J).symm : R →+* imagePlusIdeal (RingHom.id R) J)
      (imagePlusIdealIdEquiv R J : imagePlusIdeal (RingHom.id R) J →+* R) :=
  RingHomInvPair.symm (imagePlusIdealIdEquiv R J : imagePlusIdeal (RingHom.id R) J →+* R)
    ((imagePlusIdealIdEquiv R J).symm : R →+* imagePlusIdeal (RingHom.id R) J)

end Duplication

end PaperLib.Ring

namespace PaperLib.Ideal

section AmalgamationIdeals

variable {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]

/-- Left amalgamated ideal `I ⋈^f J` of `PaperLib.Ring.amalgamation f J` associated to an ideal `I`
of `R₁`, defined as the preimage of `I` along `PaperLib.Ring.amalgamationFstHom f J`. -/
def amalgamationLeft (f : R₁ →+* R₂) (J : Ideal R₂) (I : Ideal R₁) :
    Ideal (Ring.amalgamation f J) :=
  I.comap (Ring.amalgamationFstHom f J)

/-- Definitional unfolding of `PaperLib.Ideal.amalgamationLeft`. -/
theorem amalgamationLeft_def (f : R₁ →+* R₂) (J : Ideal R₂) (I : Ideal R₁) :
    amalgamationLeft f J I = I.comap (Ring.amalgamationFstHom f J) := by
  rfl

@[simp, grind =]
theorem mem_amalgamationLeft_iff {f : R₁ →+* R₂} {J : Ideal R₂} {I : Ideal R₁}
    {x : Ring.amalgamation f J} :
    x ∈ amalgamationLeft f J I ↔ x.1.1 ∈ I := by
  rfl

/-- Right amalgamated ideal `K̄^f` of `PaperLib.Ring.amalgamation f J` associated to an ideal `K`
of `PaperLib.Ring.imagePlusIdeal f J`, defined as the preimage of `K` along
`PaperLib.Ring.amalgamationSndHom f J`. -/
def amalgamationRight (f : R₁ →+* R₂) (J : Ideal R₂) (K : Ideal (Ring.imagePlusIdeal f J)) :
    Ideal (Ring.amalgamation f J) :=
  K.comap (Ring.amalgamationSndHom f J)

/-- Definitional unfolding of `PaperLib.Ideal.amalgamationRight`. -/
theorem amalgamationRight_def (f : R₁ →+* R₂) (J : Ideal R₂)
    (K : Ideal (Ring.imagePlusIdeal f J)) :
    amalgamationRight f J K = K.comap (Ring.amalgamationSndHom f J) := by
  rfl

@[simp, grind =]
theorem mem_amalgamationRight_iff {f : R₁ →+* R₂} {J : Ideal R₂}
    {K : Ideal (Ring.imagePlusIdeal f J)} {x : Ring.amalgamation f J} :
    x ∈ amalgamationRight f J K ↔ Ring.amalgamationSndHom f J x ∈ K := by
  rfl

end AmalgamationIdeals

end PaperLib.Ideal

namespace PaperLib.Ring

section ConcreteWitnesses

/-- Concrete amalgamation `ℤ ⋈^π (2)` along the mod-`6` reduction `Int.castRingHom (ZMod 6)` and the
principal ideal `Ideal.span {(2 : ZMod 6)}`. -/
def intZModSixAmalgamation : Subring (ℤ × ZMod 6) :=
  amalgamation (Int.castRingHom (ZMod 6)) (Ideal.span {(2 : ZMod 6)})

/-- Definitional unfolding of `PaperLib.Ring.intZModSixAmalgamation`. -/
theorem intZModSixAmalgamation_def :
    intZModSixAmalgamation =
      amalgamation (Int.castRingHom (ZMod 6)) (Ideal.span {(2 : ZMod 6)}) := by
  rfl

/-- The pair `(1, 0)` does not belong to `ℤ ⋈^π (2) ≤ ℤ × ZMod 6`, so the amalgamated subring is a
strict proper subring of the ambient product `ℤ × ZMod 6`. -/
theorem intZModSixAmalgamation_ne_top :
    amalgamation (Int.castRingHom (ZMod 6)) (Ideal.span {(2 : ZMod 6)}) ≠ ⊤ := by
  intro htop
  have hmem : ((1 : ℤ), (0 : ZMod 6)) ∈
      amalgamation (Int.castRingHom (ZMod 6)) (Ideal.span {(2 : ZMod 6)}) := by
    rw [htop]
    exact Subring.mem_top _
  rw [mem_amalgamation_iff, Ideal.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  revert c hc
  decide

/-- The first-projection kernel `{0} × (2)` of `ℤ ⋈^π (2)` is nonzero, witnessed by `(0, 2)`. -/
theorem ker_amalgamationFstHom_intZModSix_ne_bot :
    RingHom.ker
      (amalgamationFstHom (Int.castRingHom (ZMod 6)) (Ideal.span {(2 : ZMod 6)})) ≠ ⊥ := by
  intro hbot
  let w : amalgamation (Int.castRingHom (ZMod 6)) (Ideal.span {(2 : ZMod 6)}) :=
    amalgamationMk (Int.castRingHom (ZMod 6)) (Ideal.span {(2 : ZMod 6)}) 0 (2 : ZMod 6)
      (Ideal.subset_span rfl)
  have hw_ker : w ∈ RingHom.ker
      (amalgamationFstHom (Int.castRingHom (ZMod 6)) (Ideal.span {(2 : ZMod 6)})) := by
    rw [RingHom.mem_ker, amalgamationFstHom_apply]
    rfl
  rw [hbot, Ideal.mem_bot] at hw_ker
  have hw2 : (2 : ZMod 6) = 0 := congrArg (·.1.2) hw_ker
  exact absurd hw2 (by decide)

/-- The second-projection kernel `π⁻¹(2) × {0}` of `ℤ ⋈^π (2)` is also nonzero, witnessed by
`(2, 0)`. -/
theorem ker_amalgamationSndHom_intZModSix_ne_bot :
    RingHom.ker
      (amalgamationSndHom (Int.castRingHom (ZMod 6)) (Ideal.span {(2 : ZMod 6)})) ≠ ⊥ := by
  intro hbot
  let w : amalgamation (Int.castRingHom (ZMod 6)) (Ideal.span {(2 : ZMod 6)}) :=
    ⟨((2 : ℤ), (0 : ZMod 6)), by
      rw [mem_amalgamation_iff, Ideal.mem_span_singleton]
      exact ⟨-1, by decide⟩⟩
  have hw_ker : w ∈ RingHom.ker
      (amalgamationSndHom (Int.castRingHom (ZMod 6)) (Ideal.span {(2 : ZMod 6)})) := by
    rw [RingHom.mem_ker]
    exact Subtype.ext rfl
  rw [hbot, Ideal.mem_bot] at hw_ker
  have hw1 : (2 : ℤ) = 0 := congrArg (·.1.1) hw_ker
  omega

/-- The duplication `ℤ ⋈ (3)` along `Ideal.span {(3 : ℤ)}` is a proper subring of `ℤ × ℤ` containing
non-diagonal elements such as `(1, 4)` while excluding `(1, 2)`. -/
theorem intSpanThreeDuplication_ne_top :
    duplication ℤ (Ideal.span {(3 : ℤ)}) ≠ ⊤ ∧
      ((1 : ℤ), (4 : ℤ)) ∈ duplication ℤ (Ideal.span {(3 : ℤ)}) := by
  refine ⟨fun htop ↦ ?_, ?_⟩
  · have hmem : ((1 : ℤ), (2 : ℤ)) ∈ duplication ℤ (Ideal.span {(3 : ℤ)}) := by
      rw [htop]
      exact Subring.mem_top _
    rw [mem_duplication_iff, Ideal.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    omega
  · rw [mem_duplication_iff, Ideal.mem_span_singleton]
    exact ⟨1, by ring⟩

/-- Along the diagonal embedding `Int.castRingHom (ℤ × ℤ)` and `J = Ideal.prod ⊥ (Ideal.span {2})`,
the subring `PaperLib.Ring.imagePlusIdeal` is a strict proper subring of `ℤ × ℤ` (excluding
`(0, 1)`), demonstrating that `f(R₁) + J` need not equal `R₂`. -/
theorem imagePlusIdeal_intProdSpanTwo_ne_top :
    imagePlusIdeal (Int.castRingHom (ℤ × ℤ))
      (Ideal.prod (⊥ : Ideal ℤ) (Ideal.span {(2 : ℤ)})) ≠ ⊤ := by
  intro htop
  have hmem : ((0 : ℤ), (1 : ℤ)) ∈ imagePlusIdeal (Int.castRingHom (ℤ × ℤ))
      (Ideal.prod (⊥ : Ideal ℤ) (Ideal.span {(2 : ℤ)})) := by
    rw [htop]
    exact Subring.mem_top _
  rw [mem_imagePlusIdeal_iff] at hmem
  obtain ⟨n, hn⟩ := hmem
  rw [Ideal.mem_prod, Ideal.mem_bot, Ideal.mem_span_singleton] at hn
  rcases hn with ⟨hn1, k, hk⟩
  have hn0 : n = 0 := by
    change (0 : ℤ) - n = 0 at hn1
    omega
  have hk2 : (1 : ℤ) - n = 2 * k := hk
  omega

end ConcreteWitnesses

end PaperLib.Ring
