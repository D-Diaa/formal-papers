module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable

/-!
# Algebraic `K₁`: `1 × 1` Units, Reduced `K₁`, Stabilized Determinant, and `SK₁`

For an associative unital ring `R`, this module develops under standard Lean axioms the
foundational `1 × 1` unit embedding, the reduced `K₁`-group, and the stabilized determinant
homomorphism on `TauCeti.StableGeneralLinearGroup` and `TauCeti.AlgebraicK1`:

* the `1 × 1` unit embedding `PaperLib.Algebra.KTheory.glOfUnits` and the factorization
  `PaperLib.Algebra.KTheory.AlgebraicK1.ofUnits_def` of `TauCeti.AlgebraicK1.ofUnits`, together
  with the reduced group `PaperLib.Algebra.KTheory.ReducedK1 R = K₁(R) / ⟨[-1]⟩`, its universal
  lift `PaperLib.Algebra.KTheory.ReducedK1.lift`, and covariant functoriality
  `PaperLib.Algebra.KTheory.ReducedK1.map`;
* over a commutative ring `C`, stabilization invariance of the determinant
  (`TauCeti.det_stabilizeGL`), the stabilized determinant homomorphisms
  `PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det` and
  `PaperLib.Algebra.KTheory.AlgebraicK1.det`, and the special `K₁`-subgroup
  `PaperLib.Algebra.KTheory.SpecialK1 C = ker(det_C)`.

## Main definitions

* `PaperLib.Algebra.KTheory.glOfUnits`: `1 × 1` matrix unit embedding `Rˣ →* GL (Fin 1) R`.
* `PaperLib.Algebra.KTheory.ReducedK1`, `PaperLib.Algebra.KTheory.instCommGroupReducedK1`,
  `PaperLib.Algebra.KTheory.ReducedK1.mk`, `PaperLib.Algebra.KTheory.ReducedK1.lift`,
  `PaperLib.Algebra.KTheory.ReducedK1.map`: reduced `K₁` quotienting by `[-1]`, with universal
  property and functoriality.
* `PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det`,
  `PaperLib.Algebra.KTheory.AlgebraicK1.det`, `PaperLib.Algebra.KTheory.SpecialK1`: stabilized
  determinant homomorphisms and `SK₁`.

## Main results

* `PaperLib.Algebra.KTheory.glOfUnits_injective`, `PaperLib.Algebra.KTheory.mapMatrix_glOfUnits`,
  `PaperLib.Algebra.KTheory.AlgebraicK1.ofUnits_def`: injectivity, ring-homomorphism naturality,
  and `K₁`-factorization of the `1 × 1` unit embedding.
* `PaperLib.Algebra.KTheory.ReducedK1.mk_surjective`,
  `PaperLib.Algebra.KTheory.ReducedK1.mk_eq_one_iff`,
  `PaperLib.Algebra.KTheory.ReducedK1.hom_ext`, `PaperLib.Algebra.KTheory.ReducedK1.lift_mk`,
  `PaperLib.Algebra.KTheory.ReducedK1.map_mk`, `PaperLib.Algebra.KTheory.ReducedK1.map_id`,
  `PaperLib.Algebra.KTheory.ReducedK1.map_comp`: quotient API, universal property, and
  functoriality of `ReducedK1`.
* `PaperLib.Algebra.KTheory.det_glOfUnits`,
  `PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det_of`,
  `PaperLib.Algebra.KTheory.AlgebraicK1.det_mk`,
  `PaperLib.Algebra.KTheory.AlgebraicK1.det_ofUnits`,
  `PaperLib.Algebra.KTheory.AlgebraicK1.det_map`, `PaperLib.Algebra.KTheory.mem_specialK1_iff`:
  stabilized determinant evaluations, naturality, and kernel characterization of `SK₁`.

## References

* J. Milnor, *Introduction to Algebraic $K$-Theory*, Annals of Mathematics Studies **72**,
  Princeton University Press, 1971, ISBN `978-0-691-08101-4`, DOI `10.1515/9781400881796`,
  §§1–3.
* J. Rosenberg, *Algebraic $K$-Theory and Its Applications*, Graduate Texts in Mathematics **147**,
  Springer-Verlag, New York, 1994, ISBN `978-0-387-94248-3`, DOI `10.1007/978-1-4612-4314-4`,
  Chapter 2.
* C. A. Weibel, *The K-Book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics **145**, American Mathematical Society, 2013, ISBN `978-0-8218-9132-2`,
  Chapter III (§§1–2).
-/

public section

noncomputable section

open Matrix TauCeti

namespace PaperLib.Algebra.KTheory

/-! ## `1 × 1` units and reduced `K₁` -/

section UnitsAndReducedK1

/-- The `1 × 1` matrix embedding of the group of units `Rˣ` into `GL (Fin 1) R`. -/
def glOfUnits (R : Type*) [Ring R] : Rˣ →* GL (Fin 1) R where
  toFun u :=
    { val := Matrix.of fun _ _ ↦ (u : R)
      inv := Matrix.of fun _ _ ↦ (↑u⁻¹ : R)
      val_inv := by
        ext i j; simp [Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim i 0,
          Subsingleton.elim j 0]
      inv_val := by
        ext i j; simp [Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim i 0,
          Subsingleton.elim j 0] }
  map_one' := by ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0]
  map_mul' u v := by ext i j; simp [Matrix.mul_apply, Subsingleton.elim i 0, Subsingleton.elim j 0]

/-- The matrix underlying `glOfUnits R u` has constant entry `u`. -/
theorem coe_glOfUnits (R : Type*) [Ring R] (u : Rˣ) :
    (glOfUnits R u : Matrix (Fin 1) (Fin 1) R) = Matrix.of fun _ _ ↦ (u : R) := by
  rfl

/-- Every entry of `glOfUnits R u` equals `u`. -/
@[simp, grind =]
theorem glOfUnits_apply (R : Type*) [Ring R] (u : Rˣ) (i j : Fin 1) :
    (glOfUnits R u : Matrix (Fin 1) (Fin 1) R) i j = (u : R) := by
  rfl

/-- The `1 × 1` unit embedding `glOfUnits R` is injective. -/
theorem glOfUnits_injective (R : Type*) [Ring R] : Function.Injective (glOfUnits R) := by
  intro u v huv
  exact Units.ext (congrArg (fun g : GL (Fin 1) R ↦ (g : Matrix (Fin 1) (Fin 1) R) 0 0) huv)

/-- Entrywise application of a ring homomorphism commutes with `glOfUnits`. -/
@[simp, grind =]
theorem mapMatrix_glOfUnits {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (u : Rˣ) :
    Units.map (↑(f.mapMatrix (m := Fin 1))) (glOfUnits R u) =
      glOfUnits S (Units.map f.toMonoidHom u) := by
  ext i j
  rfl

/-- `TauCeti.AlgebraicK1.ofUnits R` is the composite of `glOfUnits R` with
`TauCeti.AlgebraicK1.mk R 1`. -/
theorem AlgebraicK1.ofUnits_def (R : Type*) [Ring R] :
    TauCeti.AlgebraicK1.ofUnits R = (TauCeti.AlgebraicK1.mk R 1).comp (glOfUnits R) := by
  ext u
  rw [TauCeti.AlgebraicK1.ofUnits_apply, MonoidHom.comp_apply]
  refine congrArg (TauCeti.AlgebraicK1.mk R 1) (Units.ext (Matrix.ext fun i j ↦ ?_))
  simp [Subsingleton.elim i 0, Subsingleton.elim j 0]

private lemma units_map_neg_one {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    Units.map (f : R →* S) (-1 : Rˣ) = (-1 : Sˣ) := by
  ext
  simp

/-- The **reduced `K₁`-group** `K̃₁(R) = K₁(R) / ⟨[-1]⟩`, defined as the quotient of
`TauCeti.AlgebraicK1 R` by the cyclic subgroup generated by `TauCeti.AlgebraicK1.ofUnits R (-1)`. -/
@[expose]
def ReducedK1 (R : Type*) [Ring R] : Type _ :=
  TauCeti.AlgebraicK1 R ⧸ Subgroup.zpowers (TauCeti.AlgebraicK1.ofUnits R (-1))

/-- The reduced `K₁`-group of a ring is a commutative group. -/
instance instCommGroupReducedK1 (R : Type*) [Ring R] : CommGroup (ReducedK1 R) :=
  QuotientGroup.Quotient.commGroup (Subgroup.zpowers (TauCeti.AlgebraicK1.ofUnits R (-1)))

namespace ReducedK1

/-- The canonical quotient projection `K₁(R) →* K̃₁(R)`. -/
def mk (R : Type*) [Ring R] : TauCeti.AlgebraicK1 R →* ReducedK1 R :=
  QuotientGroup.mk' (Subgroup.zpowers (TauCeti.AlgebraicK1.ofUnits R (-1)))

/-- The quotient projection `ReducedK1.mk R` is surjective. -/
theorem mk_surjective (R : Type*) [Ring R] : Function.Surjective (ReducedK1.mk R) :=
  QuotientGroup.mk'_surjective (Subgroup.zpowers (TauCeti.AlgebraicK1.ofUnits R (-1)))

/-- A class in `K₁(R)` vanishes in `K̃₁(R)` if and only if it lies in the subgroup generated by
`TauCeti.AlgebraicK1.ofUnits R (-1)`. -/
theorem mk_eq_one_iff {R : Type*} [Ring R] {x : TauCeti.AlgebraicK1 R} :
    ReducedK1.mk R x = 1 ↔ x ∈ Subgroup.zpowers (TauCeti.AlgebraicK1.ofUnits R (-1)) :=
  QuotientGroup.eq_one_iff x

/-- The image of the unit `-1` vanishes in `ReducedK1 R`. -/
@[simp]
theorem mk_ofUnits_neg_one (R : Type*) [Ring R] :
    ReducedK1.mk R (TauCeti.AlgebraicK1.ofUnits R (-1)) = 1 :=
  mk_eq_one_iff.mpr (Subgroup.mem_zpowers (TauCeti.AlgebraicK1.ofUnits R (-1)))

/-- Monoid homomorphisms out of `ReducedK1 R` agree when their composites with `ReducedK1.mk R`
agree. -/
@[ext]
theorem hom_ext {R G : Type*} [Ring R] [Monoid G] {f g : ReducedK1 R →* G}
    (h : f.comp (ReducedK1.mk R) = g.comp (ReducedK1.mk R)) : f = g := by
  ext y
  obtain ⟨x, rfl⟩ := mk_surjective R y
  exact DFunLike.congr_fun h x

/-- Universal property of `ReducedK1 R`: any group homomorphism `f : K₁(R) →* G` killing the
class of `-1` descends to `ReducedK1 R →* G`. -/
def lift {R G : Type*} [Ring R] [Group G] (f : TauCeti.AlgebraicK1 R →* G)
    (hf : f (TauCeti.AlgebraicK1.ofUnits R (-1)) = 1) : ReducedK1 R →* G :=
  QuotientGroup.lift (Subgroup.zpowers (TauCeti.AlgebraicK1.ofUnits R (-1))) f <| by
    intro x hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    rw [MonoidHom.mem_ker, map_zpow, hf, _root_.one_zpow]

/-- Evaluating `ReducedK1.lift` on `ReducedK1.mk R x` recovers `f x`. -/
@[simp, grind =]
theorem lift_mk {R G : Type*} [Ring R] [Group G] (f : TauCeti.AlgebraicK1 R →* G)
    (hf : f (TauCeti.AlgebraicK1.ofUnits R (-1)) = 1) (x : TauCeti.AlgebraicK1 R) :
    ReducedK1.lift f hf (ReducedK1.mk R x) = f x := by
  rfl

/-- Covariant functoriality of `ReducedK1` along a ring homomorphism `f : R →+* S`. -/
def map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) : ReducedK1 R →* ReducedK1 S :=
  ReducedK1.lift ((ReducedK1.mk S).comp (TauCeti.AlgebraicK1.map f)) <| by
    rw [MonoidHom.comp_apply, TauCeti.AlgebraicK1.map_ofUnits, units_map_neg_one,
      mk_ofUnits_neg_one]

/-- `ReducedK1.map f` commutes with the quotient projections `ReducedK1.mk`. -/
@[simp, grind =]
theorem map_mk {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x : TauCeti.AlgebraicK1 R) :
    ReducedK1.map f (ReducedK1.mk R x) = ReducedK1.mk S (TauCeti.AlgebraicK1.map f x) := by
  rfl

/-- The identity ring homomorphism induces the identity on `ReducedK1`. -/
@[simp]
theorem map_id {R : Type*} [Ring R] :
    ReducedK1.map (RingHom.id R) = MonoidHom.id (ReducedK1 R) := by
  refine hom_ext (MonoidHom.ext fun x ↦ ?_)
  simp

/-- `ReducedK1.map` preserves composition of ring homomorphisms. -/
theorem map_comp {R S T : Type*} [Ring R] [Ring S] [Ring T] (f : R →+* S) (g : S →+* T) :
    ReducedK1.map (g.comp f) = (ReducedK1.map g).comp (ReducedK1.map f) := by
  refine hom_ext (MonoidHom.ext fun x ↦ ?_)
  simp

/-- Applying `ReducedK1.map f` followed by `ReducedK1.map g` agrees with `ReducedK1.map (g.comp
f)`. -/
@[simp]
theorem map_map {R S T : Type*} [Ring R] [Ring S] [Ring T] (f : R →+* S) (g : S →+* T)
    (x : ReducedK1 R) :
    ReducedK1.map g (ReducedK1.map f x) = ReducedK1.map (g.comp f) x := by
  rw [map_comp, MonoidHom.comp_apply]

end ReducedK1

end UnitsAndReducedK1

/-! ## Stabilized determinant and `SK₁` -/

section Determinant

/-- The determinant of the `1 × 1` matrix `glOfUnits C u` is `u`. -/
@[simp, grind =]
theorem det_glOfUnits (C : Type*) [CommRing C] (u : Cˣ) :
    Matrix.GeneralLinearGroup.det (glOfUnits C u) = u := by
  ext
  simp [Matrix.GeneralLinearGroup.val_det_apply, coe_glOfUnits]

/-- The **stabilized determinant** `GL(C) →* Cˣ` on `TauCeti.StableGeneralLinearGroup C` over a
commutative ring `C`. -/
def StableGeneralLinearGroup.det (C : Type*) [CommRing C] :
    TauCeti.StableGeneralLinearGroup C →* Cˣ :=
  TauCeti.StableGeneralLinearGroup.lift (fun _ ↦ Matrix.GeneralLinearGroup.det)
    fun _ _ h u ↦ TauCeti.det_stabilizeGL h u

/-- `StableGeneralLinearGroup.det C` lifts the finite-size determinant homomorphisms. -/
theorem StableGeneralLinearGroup.det_def (C : Type*) [CommRing C] :
    StableGeneralLinearGroup.det C =
      TauCeti.StableGeneralLinearGroup.lift (fun _ ↦ Matrix.GeneralLinearGroup.det)
        (fun _ _ h u ↦ TauCeti.det_stabilizeGL h u) := by
  rfl

/-- On the image of `u ∈ GL (Fin n) C`, `StableGeneralLinearGroup.det C` agrees with `det u`. -/
@[simp, grind =]
theorem StableGeneralLinearGroup.det_of {C : Type*} [CommRing C] (n : ℕ) (u : GL (Fin n) C) :
    StableGeneralLinearGroup.det C (TauCeti.StableGeneralLinearGroup.of C n u) =
      Matrix.GeneralLinearGroup.det u :=
  TauCeti.StableGeneralLinearGroup.lift_of ..

/-- The **stabilized determinant** `K₁(C) →* Cˣ` on `TauCeti.AlgebraicK1 C` over a commutative ring
`C`. -/
def AlgebraicK1.det (C : Type*) [CommRing C] : TauCeti.AlgebraicK1 C →* Cˣ :=
  TauCeti.AlgebraicK1.lift (fun _ ↦ Matrix.GeneralLinearGroup.det)
    fun _ _ h u ↦ TauCeti.det_stabilizeGL h u

/-- `AlgebraicK1.det C` lifts the finite-size determinant homomorphisms to the abelianization. -/
theorem AlgebraicK1.det_def (C : Type*) [CommRing C] :
    AlgebraicK1.det C =
      TauCeti.AlgebraicK1.lift (fun _ ↦ Matrix.GeneralLinearGroup.det)
        (fun _ _ h u ↦ TauCeti.det_stabilizeGL h u) := by
  rfl

/-- On the class of `u ∈ GL (Fin n) C`, `AlgebraicK1.det C` agrees with `det u`. -/
@[simp, grind =]
theorem AlgebraicK1.det_mk {C : Type*} [CommRing C] (n : ℕ) (u : GL (Fin n) C) :
    AlgebraicK1.det C (TauCeti.AlgebraicK1.mk C n u) = Matrix.GeneralLinearGroup.det u :=
  TauCeti.AlgebraicK1.lift_mk ..

/-- The determinant of the `1 × 1` stabilization of a unit `u ∈ Cˣ` is `u`. -/
@[simp]
theorem AlgebraicK1.det_ofUnits (C : Type*) [CommRing C] (u : Cˣ) :
    AlgebraicK1.det C (TauCeti.AlgebraicK1.ofUnits C u) = u := by
  rw [AlgebraicK1.ofUnits_def, MonoidHom.comp_apply, AlgebraicK1.det_mk, det_glOfUnits]

/-- Naturality of the stabilized determinant on `TauCeti.AlgebraicK1` under ring homomorphisms of
commutative rings. -/
theorem AlgebraicK1.det_map {C C' : Type*} [CommRing C] [CommRing C'] (f : C →+* C')
    (x : TauCeti.AlgebraicK1 C) :
    AlgebraicK1.det C' (TauCeti.AlgebraicK1.map f x) =
      Units.map f.toMonoidHom (AlgebraicK1.det C x) := by
  obtain ⟨n, u, rfl⟩ := TauCeti.AlgebraicK1.exists_mk x
  rw [TauCeti.AlgebraicK1.map_mk, AlgebraicK1.det_mk, AlgebraicK1.det_mk]
  exact Matrix.GeneralLinearGroup.map_det f u

/-- The **special `K₁`-group** `SK₁(C) = ker(det_C)` of a commutative ring `C`, as a subgroup of
`TauCeti.AlgebraicK1 C`. -/
def SpecialK1 (C : Type*) [CommRing C] : Subgroup (TauCeti.AlgebraicK1 C) :=
  (AlgebraicK1.det C).ker

/-- `SpecialK1 C` is the kernel of `AlgebraicK1.det C`. -/
theorem specialK1_def (C : Type*) [CommRing C] : SpecialK1 C = (AlgebraicK1.det C).ker := by
  rfl

/-- A class in `TauCeti.AlgebraicK1 C` belongs to `SpecialK1 C` if and only if its determinant is
`1`. -/
@[simp, grind =]
theorem mem_specialK1_iff {C : Type*} [CommRing C] {x : TauCeti.AlgebraicK1 C} :
    x ∈ SpecialK1 C ↔ AlgebraicK1.det C x = 1 :=
  MonoidHom.mem_ker

end Determinant

end PaperLib.Algebra.KTheory

end
