module

public import PaperLib.AlgebraicTopology.TopologicalKTheory.Basic
public import TauCeti.CategoryTheory.GrothendieckGroup.ObjectCodeMonoid

/-!
# Commutative Rig of Finite-Rank Vector Bundle Isomorphism Classes

This module constructs the commutative semiring (rig) `PaperLib.AlgebraicTopology.VectRig 𝕜 X`
of isomorphism classes of point-indexed finite-rank `𝕜`-vector bundles over a topological space `X`
for any nontrivially normed field `𝕜`, together with the complex specialization
`PaperLib.AlgebraicTopology.ComplexVectRig X = VectRig ℂ X`, the canonical Grothendieck completion
homomorphisms into `TauCeti.SplitK0` and `PaperLib.TopKZero`, the rank augmentation over nonempty
bases, the rank semiring equivalence over one-point spaces, contravariant pullback functoriality
along continuous maps, and empty-space, constant-pullback, and complex projective space witnesses.

## Main declarations

- `PaperLib.AlgebraicTopology.VectRig`, `PaperLib.AlgebraicTopology.ComplexVectRig`: the type of
  isomorphism classes of finite-rank `𝕜`-vector bundles over `X` and its complex specialization
  `VectRig ℂ X`.
- `PaperLib.AlgebraicTopology.VectRig.ofCore`, `PaperLib.AlgebraicTopology.VectRig.ofCore_def`,
  `PaperLib.AlgebraicTopology.VectRig.ofCore_eq_iff`,
  `PaperLib.AlgebraicTopology.VectRig.ofCore_congr`,
  `PaperLib.AlgebraicTopology.VectRig.ofCore_surjective`: quotient map from
  `FiniteRankBundleCore 𝕜 X` to `VectRig 𝕜 X`, isomorphism characterization, and surjectivity.
- `PaperLib.AlgebraicTopology.VectRig.instZero`, `PaperLib.AlgebraicTopology.VectRig.instOne`,
  `PaperLib.AlgebraicTopology.VectRig.instAdd`, `PaperLib.AlgebraicTopology.VectRig.instMul`,
  `PaperLib.AlgebraicTopology.VectRig.instNatCast`, `PaperLib.AlgebraicTopology.VectRig.zero_def`,
  `PaperLib.AlgebraicTopology.VectRig.one_def`,
  `PaperLib.AlgebraicTopology.VectRig.ofCore_biprod`,
  `PaperLib.AlgebraicTopology.VectRig.ofCore_tensorObj`,
  `PaperLib.AlgebraicTopology.VectRig.ofCore_trivial`,
  `PaperLib.AlgebraicTopology.VectRig.instCommSemiring`,
  `PaperLib.AlgebraicTopology.VectRig.ringHom_ext`,
  `PaperLib.AlgebraicTopology.VectRig.instSubsingleton`: commutative semiring (`CommSemiring`)
  structure induced by binary biproducts and tensor products, hom extensionality, and empty-base
  subsingleton instance.
- `PaperLib.AlgebraicTopology.VectRig.toSplitK0`,
  `PaperLib.AlgebraicTopology.VectRig.toSplitK0_def`,
  `PaperLib.AlgebraicTopology.VectRig.toSplitK0_ofCore`,
  `PaperLib.AlgebraicTopology.VectRig.toTopKZero`,
  `PaperLib.AlgebraicTopology.VectRig.toTopKZero_def`,
  `PaperLib.AlgebraicTopology.VectRig.toTopKZero_ofCore`: canonical Grothendieck completion
  semiring homomorphisms into `SplitK0` and `TopKZero`.
- `PaperLib.AlgebraicTopology.VectRig.rankHom`,
  `PaperLib.AlgebraicTopology.VectRig.rankHom_def`,
  `PaperLib.AlgebraicTopology.VectRig.rankHom_ofCore`,
  `PaperLib.AlgebraicTopology.VectRig.instNontrivial`,
  `PaperLib.AlgebraicTopology.VectRig.bundleCoreIsoTrivialOfUnique`,
  `PaperLib.AlgebraicTopology.VectRig.rankEquivOfUnique`: rank semiring homomorphism over nonempty
  bases, nontriviality, triviality over one-point spaces, and the isomorphism `VectRig 𝕜 X ≃+* ℕ`
  for `Unique X`.
- `PaperLib.AlgebraicTopology.VectRig.pullback`,
  `PaperLib.AlgebraicTopology.VectRig.pullback_def`,
  `PaperLib.AlgebraicTopology.VectRig.pullback_ofCore`,
  `PaperLib.AlgebraicTopology.VectRig.pullback_id`,
  `PaperLib.AlgebraicTopology.VectRig.pullback_comp`,
  `PaperLib.AlgebraicTopology.VectRig.rankHom_pullback`,
  `PaperLib.AlgebraicTopology.VectRig.pullbackConstIso`: contravariant pullback semiring
  homomorphisms, functoriality, rank preservation, and triviality of constant-map pullbacks.
- `PaperLib.AlgebraicTopology.VectRig.ofCore_tautologicalLineCore_ne_one`,
  `PaperLib.AlgebraicTopology.VectRig.nontrivial_complexProjectiveSpace`: nontriviality of the
  tautological line bundle class in `ComplexVectRig (ComplexProjectiveSpace n)` for `n ≥ 1` and
  nontriviality of `ComplexVectRig (ComplexProjectiveSpace n)` for all `n`.
-/

public section

noncomputable section

namespace PaperLib.AlgebraicTopology

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TauCeti PaperLib

universe u v w z

/-- The commutative rig $\mathrm{Vect}_{\mathbb{k}}(X)$ of isomorphism classes of finite-rank
$\mathbb{k}$-vector bundles over a topological space $X$. -/
@[ext]
structure VectRig (𝕜 : Type v) [NontriviallyNormedField 𝕜] (X : Type u) [TopologicalSpace X] :
    Type (max u v) where
  /-- Underlying isomorphism-class code in `TauCeti.ObjectCode`. -/
  code : TauCeti.ObjectCode.{max u v} (TauCeti.FiniteRankBundleCore 𝕜 X)

/-- Isomorphism classes $\mathrm{Vect}(X)$ of finite-rank complex vector bundles over $X$. -/
abbrev ComplexVectRig (X : Type u) [TopologicalSpace X] : Type u :=
  VectRig ℂ X

namespace VectRig

section Semiring

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]

/-- The isomorphism class $[E] \in \mathrm{Vect}_{\mathbb{k}}(X)$ of a finite-rank bundle core `E`.
-/
@[expose]
def ofCore (E : FiniteRankBundleCore 𝕜 X) : VectRig 𝕜 X :=
  ⟨objectCode E⟩

/-- Definitional unfolding of `VectRig.ofCore` in terms of `TauCeti.objectCode`. -/
theorem ofCore_def (E : FiniteRankBundleCore 𝕜 X) :
    ofCore E = ⟨objectCode E⟩ :=
  rfl

/-- Two finite-rank bundle cores define the same class in `VectRig 𝕜 X` if and only if they are
isomorphic. -/
@[simp, grind =]
theorem ofCore_eq_iff {E F : FiniteRankBundleCore 𝕜 X} :
    ofCore E = ofCore F ↔ Nonempty (E ≅ F) := by
  rw [VectRig.ext_iff, ofCore_def, ofCore_def, objectCode_eq_objectCode_iff]

/-- Isomorphic finite-rank bundle cores determine equal classes in `VectRig 𝕜 X`. -/
theorem ofCore_congr {E F : FiniteRankBundleCore 𝕜 X} (e : E ≅ F) :
    ofCore E = ofCore F :=
  ofCore_eq_iff.mpr ⟨e⟩

/-- Every element of `VectRig 𝕜 X` is represented by a finite-rank bundle core. -/
theorem ofCore_surjective : Function.Surjective (ofCore (𝕜 := 𝕜) (X := X)) := fun v ↦ by
  obtain ⟨E, hE⟩ := objectCode_surjective v.code
  exact ⟨E, VectRig.ext hE⟩

private def isoRep (E : FiniteRankBundleCore 𝕜 X) :
    E ≅ Function.surjInv objectCode_surjective (ofCore E).code :=
  (ofCore_eq_iff.mp
    (VectRig.ext (Function.surjInv_eq objectCode_surjective (ofCore E).code)).symm).some

/-- Zero element of `VectRig 𝕜 X`, represented by the rank-zero trivial bundle core. -/
instance instZero : Zero (VectRig 𝕜 X) :=
  ⟨ofCore (FiniteRankBundleCore.trivial 𝕜 X 0)⟩

/-- One element of `VectRig 𝕜 X`, represented by the rank-one trivial line bundle core. -/
instance instOne : One (VectRig 𝕜 X) :=
  ⟨ofCore (FiniteRankBundleCore.trivial 𝕜 X 1)⟩

/-- Addition on `VectRig 𝕜 X` induced by binary biproducts (Whitney sums) of bundle cores. -/
instance instAdd : Add (VectRig 𝕜 X) :=
  ⟨fun u v ↦ ⟨u.code + v.code⟩⟩

/-- Multiplication on `VectRig 𝕜 X` induced by tensor products of bundle cores. -/
instance instMul : Mul (VectRig 𝕜 X) where
  mul u v :=
    ofCore (Function.surjInv objectCode_surjective u.code ⊗
      Function.surjInv objectCode_surjective v.code)

/-- Natural-number cast on `VectRig 𝕜 X` sending `r` to the rank-`r` trivial bundle class. -/
instance instNatCast : NatCast (VectRig 𝕜 X) :=
  ⟨fun r ↦ ofCore (FiniteRankBundleCore.trivial 𝕜 X r)⟩

/-- Definitional unfolding of `(0 : VectRig 𝕜 X)` as the rank-zero trivial bundle class. -/
theorem zero_def :
    (0 : VectRig 𝕜 X) = ofCore (FiniteRankBundleCore.trivial 𝕜 X 0) :=
  rfl

/-- Definitional unfolding of `(1 : VectRig 𝕜 X)` as the rank-one trivial bundle class. -/
theorem one_def :
    (1 : VectRig 𝕜 X) = ofCore (FiniteRankBundleCore.trivial 𝕜 X 1) :=
  rfl

/-- Addition in `VectRig 𝕜 X` corresponds to binary biproducts (Whitney sums) of bundle cores. -/
@[simp, grind =]
theorem ofCore_biprod (E F : FiniteRankBundleCore 𝕜 X) :
    ofCore (E ⊞ F) = ofCore E + ofCore F :=
  VectRig.ext (objectCode_biprod E F)

/-- Multiplication in `VectRig 𝕜 X` corresponds to tensor products of bundle cores. -/
@[simp, grind =]
theorem ofCore_tensorObj (E F : FiniteRankBundleCore 𝕜 X) :
    ofCore (E ⊗ F) = ofCore E * ofCore F :=
  ofCore_congr (tensorIso (isoRep E) (isoRep F))

/-- Natural-number casts in `VectRig 𝕜 X` correspond to trivial bundle cores. -/
@[simp, grind =]
theorem ofCore_trivial (r : ℕ) :
    ofCore (FiniteRankBundleCore.trivial 𝕜 X r) = (r : VectRig 𝕜 X) :=
  rfl

/-- Commutative rig (`CommSemiring`) structure on `VectRig 𝕜 X`. -/
instance instCommSemiring : CommSemiring (VectRig 𝕜 X) where
  add := (· + ·)
  zero := 0
  add_assoc a b c := by
    obtain ⟨E, rfl⟩ := ofCore_surjective a
    obtain ⟨F, rfl⟩ := ofCore_surjective b
    obtain ⟨G, rfl⟩ := ofCore_surjective c
    simpa only [← ofCore_biprod] using ofCore_congr (biprod.associator E F G)
  zero_add a := by
    obtain ⟨E, rfl⟩ := ofCore_surjective a
    rw [zero_def, ← ofCore_biprod]
    exact ofCore_congr (isoZeroBiprod FiniteRankBundleCore.isZero_trivial_zero).symm
  add_zero a := by
    obtain ⟨E, rfl⟩ := ofCore_surjective a
    rw [zero_def, ← ofCore_biprod]
    exact ofCore_congr (isoBiprodZero FiniteRankBundleCore.isZero_trivial_zero).symm
  add_comm a b := by
    obtain ⟨E, rfl⟩ := ofCore_surjective a
    obtain ⟨F, rfl⟩ := ofCore_surjective b
    simpa only [← ofCore_biprod] using ofCore_congr (biprod.braiding E F)
  nsmul := nsmulRec
  mul := (· * ·)
  one := 1
  natCast := Nat.cast
  natCast_zero := rfl
  natCast_succ n :=
    (ofCore_congr (FiniteRankBundleCore.trivialAddIso n 1)).trans (ofCore_biprod _ _)
  npow := npowRec
  mul_assoc a b c := by
    obtain ⟨E, rfl⟩ := ofCore_surjective a
    obtain ⟨F, rfl⟩ := ofCore_surjective b
    obtain ⟨G, rfl⟩ := ofCore_surjective c
    simpa only [← ofCore_tensorObj] using ofCore_congr (α_ E F G)
  one_mul a := by
    obtain ⟨E, rfl⟩ := ofCore_surjective a
    rw [one_def, ← ofCore_tensorObj]
    exact ofCore_congr (λ_ E)
  mul_one a := by
    obtain ⟨E, rfl⟩ := ofCore_surjective a
    rw [one_def, ← ofCore_tensorObj]
    exact ofCore_congr (ρ_ E)
  mul_comm a b := by
    obtain ⟨E, rfl⟩ := ofCore_surjective a
    obtain ⟨F, rfl⟩ := ofCore_surjective b
    simpa only [← ofCore_tensorObj] using ofCore_congr (β_ E F)
  zero_mul a := by
    obtain ⟨E, rfl⟩ := ofCore_surjective a
    rw [zero_def, ← ofCore_tensorObj]
    exact ofCore_congr ((FiniteRankBundleCore.isZero_of_rank_eq_zero _
      (Nat.zero_mul E.rank)).iso FiniteRankBundleCore.isZero_trivial_zero)
  mul_zero a := by
    obtain ⟨E, rfl⟩ := ofCore_surjective a
    rw [zero_def, ← ofCore_tensorObj]
    exact ofCore_congr ((FiniteRankBundleCore.isZero_of_rank_eq_zero _
      (Nat.mul_zero E.rank)).iso FiniteRankBundleCore.isZero_trivial_zero)
  left_distrib a b c := by
    obtain ⟨E, rfl⟩ := ofCore_surjective a
    obtain ⟨F, rfl⟩ := ofCore_surjective b
    obtain ⟨G, rfl⟩ := ofCore_surjective c
    have : PreservesBinaryBiproducts (tensorLeft E) :=
      preservesBinaryBiproducts_of_preservesBiproducts _
    rw [← ofCore_biprod, ← ofCore_tensorObj, ← ofCore_tensorObj, ← ofCore_tensorObj,
      ← ofCore_biprod]
    exact ofCore_congr ((tensorLeft E).mapBiprod F G)
  right_distrib a b c := by
    obtain ⟨E, rfl⟩ := ofCore_surjective a
    obtain ⟨F, rfl⟩ := ofCore_surjective b
    obtain ⟨G, rfl⟩ := ofCore_surjective c
    have : PreservesBinaryBiproducts (tensorRight G) :=
      preservesBinaryBiproducts_of_preservesBiproducts _
    rw [← ofCore_biprod, ← ofCore_tensorObj, ← ofCore_tensorObj, ← ofCore_tensorObj,
      ← ofCore_biprod]
    exact ofCore_congr ((tensorRight G).mapBiprod E F)

/-- Two semiring homomorphisms out of `VectRig 𝕜 X` agreeing on all `ofCore E` are equal. -/
@[ext]
theorem ringHom_ext {S : Type*} [NonAssocSemiring S] {f g : VectRig 𝕜 X →+* S}
    (h : ∀ E : FiniteRankBundleCore 𝕜 X, f (ofCore E) = g (ofCore E)) : f = g := by
  ext v
  obtain ⟨E, rfl⟩ := ofCore_surjective v
  exact h E

/-- Over an empty base `X`, `VectRig 𝕜 X` is a subsingleton. -/
instance instSubsingleton [IsEmpty X] : Subsingleton (VectRig 𝕜 X) := by
  refine subsingleton_of_forall_eq 0 fun v ↦ ?_
  obtain ⟨E, rfl⟩ := ofCore_surjective v
  exact ofCore_congr (FiniteRankBundleCore.isoOfIsEmpty E _)

end Semiring

section Grothendieck

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]

/-- Canonical Grothendieck completion semiring homomorphism
`VectRig 𝕜 X →+* SplitK0.{max u v} (FiniteRankBundleCore 𝕜 X)`. -/
def toSplitK0 : VectRig 𝕜 X →+* SplitK0.{max u v} (FiniteRankBundleCore 𝕜 X) where
  toFun v := SplitK0.ofCode v.code
  map_zero' := (SplitK0.ofCode_objectCode _).trans
    (SplitK0.of_eq_zero_of_isZero FiniteRankBundleCore.isZero_trivial_zero)
  map_one' := SplitK0.ofCode_objectCode (𝟙_ (FiniteRankBundleCore 𝕜 X))
  map_add' u v := map_add SplitK0.ofCode u.code v.code
  map_mul' u v := by
    obtain ⟨E, rfl⟩ := ofCore_surjective u
    obtain ⟨F, rfl⟩ := ofCore_surjective v
    have hmul : SplitK0.ofCode (ofCore (E ⊗ F)).code =
        SplitK0.ofCode (ofCore E).code * SplitK0.ofCode (ofCore F).code := by
      simp only [ofCore_def, SplitK0.ofCode_objectCode, SplitK0.of_mul_of]
    exact (congrArg (fun x : VectRig 𝕜 X ↦ SplitK0.ofCode x.code)
      (ofCore_tensorObj E F).symm).trans hmul

/-- Definitional unfolding of `VectRig.toSplitK0`. -/
theorem toSplitK0_def :
    (toSplitK0 : VectRig 𝕜 X →+* SplitK0.{max u v} (FiniteRankBundleCore 𝕜 X)) =
      { toFun := fun v ↦ SplitK0.ofCode v.code
        map_zero' := (SplitK0.ofCode_objectCode _).trans
          (SplitK0.of_eq_zero_of_isZero FiniteRankBundleCore.isZero_trivial_zero)
        map_one' := SplitK0.ofCode_objectCode (𝟙_ (FiniteRankBundleCore 𝕜 X))
        map_add' := fun u v ↦ map_add SplitK0.ofCode u.code v.code
        map_mul' := fun u v ↦ by
          obtain ⟨E, rfl⟩ := ofCore_surjective u
          obtain ⟨F, rfl⟩ := ofCore_surjective v
          have hmul : SplitK0.ofCode (ofCore (E ⊗ F)).code =
              SplitK0.ofCode (ofCore E).code * SplitK0.ofCode (ofCore F).code := by
            simp only [ofCore_def, SplitK0.ofCode_objectCode, SplitK0.of_mul_of]
          exact (congrArg (fun x : VectRig 𝕜 X ↦ SplitK0.ofCode x.code)
            (ofCore_tensorObj E F).symm).trans hmul } := by
  refine ringHom_ext fun E ↦ ?_
  have h : toSplitK0 (ofCore E) = SplitK0.of E := SplitK0.ofCode_objectCode E
  exact h.trans (SplitK0.ofCode_objectCode E).symm

/-- Evaluating `VectRig.toSplitK0` on a bundle class `ofCore E` returns `SplitK0.of E`. -/
@[simp, grind =]
theorem toSplitK0_ofCore (E : FiniteRankBundleCore 𝕜 X) :
    toSplitK0 (ofCore E) = SplitK0.of E :=
  SplitK0.ofCode_objectCode E

end Grothendieck

section ComplexGrothendieck

variable {X : Type u} [TopologicalSpace X]

/-- Canonical Grothendieck completion semiring homomorphism
`ComplexVectRig X →+* TopKZero X`. -/
def toTopKZero : ComplexVectRig X →+* TopKZero X :=
  toSplitK0

/-- Definitional unfolding of `VectRig.toTopKZero` as `VectRig.toSplitK0`. -/
theorem toTopKZero_def :
    (toTopKZero : ComplexVectRig X →+* TopKZero X) = toSplitK0 := by
  refine ringHom_ext fun E ↦ ?_
  have h : toTopKZero (ofCore E) = TopKZero.of E := toSplitK0_ofCore E
  exact h.trans (toSplitK0_ofCore E).symm

/-- Evaluating `VectRig.toTopKZero` on a complex bundle class `ofCore E` returns `TopKZero.of E`.
-/
@[simp, grind =]
theorem toTopKZero_ofCore (E : FiniteRankBundleCore ℂ X) :
    toTopKZero (ofCore E) = TopKZero.of E :=
  toSplitK0_ofCore E

end ComplexGrothendieck

section RankAndPullback

/-- Rank semiring homomorphism $\mathrm{rk} : \mathrm{Vect}_{\mathbb{k}}(X) \to \mathbb{N}$ over a
nonempty base space $X$. -/
def rankHom (𝕜 : Type v) [NontriviallyNormedField 𝕜] (X : Type u) [TopologicalSpace X]
    [Nonempty X] : VectRig 𝕜 X →+* ℕ where
  toFun v := (Function.surjInv objectCode_surjective v.code).rank
  map_zero' := FiniteRankBundleCore.rank_eq_of_iso
    (ofCore_eq_iff.mp (VectRig.ext (Function.surjInv_eq objectCode_surjective
      (ofCore (FiniteRankBundleCore.trivial 𝕜 X 0)).code))).some
  map_one' := FiniteRankBundleCore.rank_eq_of_iso
    (ofCore_eq_iff.mp (VectRig.ext (Function.surjInv_eq objectCode_surjective
      (ofCore (FiniteRankBundleCore.trivial 𝕜 X 1)).code))).some
  map_add' u v := by
    obtain ⟨E, rfl⟩ := ofCore_surjective u
    obtain ⟨F, rfl⟩ := ofCore_surjective v
    have hE : Function.surjInv objectCode_surjective (ofCore E).code ≅ E :=
      (ofCore_eq_iff.mp (VectRig.ext
        (Function.surjInv_eq objectCode_surjective (ofCore E).code))).some
    have hF : Function.surjInv objectCode_surjective (ofCore F).code ≅ F :=
      (ofCore_eq_iff.mp (VectRig.ext
        (Function.surjInv_eq objectCode_surjective (ofCore F).code))).some
    have hEF : Function.surjInv objectCode_surjective (ofCore E + ofCore F).code ≅ E ⊞ F := by
      rw [← ofCore_biprod]
      exact (ofCore_eq_iff.mp (VectRig.ext
        (Function.surjInv_eq objectCode_surjective (ofCore (E ⊞ F)).code))).some
    exact (FiniteRankBundleCore.rank_eq_of_iso hEF).trans
      ((FiniteRankBundleCore.rank_biprod E F).trans
        (congrArg₂ (· + ·) (FiniteRankBundleCore.rank_eq_of_iso hE).symm
          (FiniteRankBundleCore.rank_eq_of_iso hF).symm))
  map_mul' u v := by
    obtain ⟨E, rfl⟩ := ofCore_surjective u
    obtain ⟨F, rfl⟩ := ofCore_surjective v
    have hE : Function.surjInv objectCode_surjective (ofCore E).code ≅ E :=
      (ofCore_eq_iff.mp (VectRig.ext
        (Function.surjInv_eq objectCode_surjective (ofCore E).code))).some
    have hF : Function.surjInv objectCode_surjective (ofCore F).code ≅ F :=
      (ofCore_eq_iff.mp (VectRig.ext
        (Function.surjInv_eq objectCode_surjective (ofCore F).code))).some
    have hEF : Function.surjInv objectCode_surjective (ofCore E * ofCore F).code ≅ E ⊗ F := by
      rw [← ofCore_tensorObj]
      exact (ofCore_eq_iff.mp (VectRig.ext
        (Function.surjInv_eq objectCode_surjective (ofCore (E ⊗ F)).code))).some
    exact (FiniteRankBundleCore.rank_eq_of_iso hEF).trans
      ((FiniteRankBundleCore.rank_tensorObj E F).trans
        (congrArg₂ (· * ·) (FiniteRankBundleCore.rank_eq_of_iso hE).symm
          (FiniteRankBundleCore.rank_eq_of_iso hF).symm))

/-- Definitional unfolding of `VectRig.rankHom`. -/
theorem rankHom_def (𝕜 : Type v) [NontriviallyNormedField 𝕜] (X : Type u)
    [TopologicalSpace X] [Nonempty X] :
    rankHom 𝕜 X =
      { toFun := fun v ↦ (Function.surjInv objectCode_surjective v.code).rank
        map_zero' := FiniteRankBundleCore.rank_eq_of_iso
          (ofCore_eq_iff.mp (VectRig.ext (Function.surjInv_eq objectCode_surjective
            (ofCore (FiniteRankBundleCore.trivial 𝕜 X 0)).code))).some
        map_one' := FiniteRankBundleCore.rank_eq_of_iso
          (ofCore_eq_iff.mp (VectRig.ext (Function.surjInv_eq objectCode_surjective
            (ofCore (FiniteRankBundleCore.trivial 𝕜 X 1)).code))).some
        map_add' := fun u v ↦ by
          obtain ⟨E, rfl⟩ := ofCore_surjective u
          obtain ⟨F, rfl⟩ := ofCore_surjective v
          have hE : Function.surjInv objectCode_surjective (ofCore E).code ≅ E :=
            (ofCore_eq_iff.mp (VectRig.ext
              (Function.surjInv_eq objectCode_surjective (ofCore E).code))).some
          have hF : Function.surjInv objectCode_surjective (ofCore F).code ≅ F :=
            (ofCore_eq_iff.mp (VectRig.ext
              (Function.surjInv_eq objectCode_surjective (ofCore F).code))).some
          have hEF :
              Function.surjInv objectCode_surjective (ofCore E + ofCore F).code ≅ E ⊞ F := by
            rw [← ofCore_biprod]
            exact (ofCore_eq_iff.mp (VectRig.ext
              (Function.surjInv_eq objectCode_surjective (ofCore (E ⊞ F)).code))).some
          exact (FiniteRankBundleCore.rank_eq_of_iso hEF).trans
            ((FiniteRankBundleCore.rank_biprod E F).trans
              (congrArg₂ (· + ·) (FiniteRankBundleCore.rank_eq_of_iso hE).symm
                (FiniteRankBundleCore.rank_eq_of_iso hF).symm))
        map_mul' := fun u v ↦ by
          obtain ⟨E, rfl⟩ := ofCore_surjective u
          obtain ⟨F, rfl⟩ := ofCore_surjective v
          have hE : Function.surjInv objectCode_surjective (ofCore E).code ≅ E :=
            (ofCore_eq_iff.mp (VectRig.ext
              (Function.surjInv_eq objectCode_surjective (ofCore E).code))).some
          have hF : Function.surjInv objectCode_surjective (ofCore F).code ≅ F :=
            (ofCore_eq_iff.mp (VectRig.ext
              (Function.surjInv_eq objectCode_surjective (ofCore F).code))).some
          have hEF :
              Function.surjInv objectCode_surjective (ofCore E * ofCore F).code ≅ E ⊗ F := by
            rw [← ofCore_tensorObj]
            exact (ofCore_eq_iff.mp (VectRig.ext
              (Function.surjInv_eq objectCode_surjective (ofCore (E ⊗ F)).code))).some
          exact (FiniteRankBundleCore.rank_eq_of_iso hEF).trans
            ((FiniteRankBundleCore.rank_tensorObj E F).trans
              (congrArg₂ (· * ·) (FiniteRankBundleCore.rank_eq_of_iso hE).symm
                (FiniteRankBundleCore.rank_eq_of_iso hF).symm)) } := by
  refine ringHom_ext fun E ↦ ?_
  have h : rankHom 𝕜 X (ofCore E) = E.rank :=
    FiniteRankBundleCore.rank_eq_of_iso
      (ofCore_eq_iff.mp
        (VectRig.ext (Function.surjInv_eq objectCode_surjective (ofCore E).code))).some
  exact h.trans (FiniteRankBundleCore.rank_eq_of_iso
    (ofCore_eq_iff.mp
      (VectRig.ext (Function.surjInv_eq objectCode_surjective (ofCore E).code))).some).symm

/-- Evaluating `VectRig.rankHom` on `ofCore E` returns `E.rank`. -/
@[simp, grind =]
theorem rankHom_ofCore {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u}
    [TopologicalSpace X] [Nonempty X] (E : FiniteRankBundleCore 𝕜 X) :
    rankHom 𝕜 X (ofCore E) = E.rank :=
  FiniteRankBundleCore.rank_eq_of_iso
    (ofCore_eq_iff.mp
      (VectRig.ext (Function.surjInv_eq objectCode_surjective (ofCore E).code))).some

/-- Over every nonempty topological space `X`, `VectRig 𝕜 X` is a nontrivial commutative rig. -/
instance instNontrivial (𝕜 : Type v) [NontriviallyNormedField 𝕜] (X : Type u)
    [TopologicalSpace X] [Nonempty X] : Nontrivial (VectRig 𝕜 X) :=
  (rankHom 𝕜 X).domain_nontrivial

/-- Over a one-point space `X`, every finite-rank bundle core is isomorphic to a trivial bundle. -/
def bundleCoreIsoTrivialOfUnique {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u}
    [TopologicalSpace X] [Unique X] (E : FiniteRankBundleCore 𝕜 X) :
    E ≅ FiniteRankBundleCore.trivial 𝕜 X E.rank :=
  FiniteRankBundleCore.constIso
    (fun i ↦ Set.eq_univ_of_forall fun x ↦ by
      rw [Subsingleton.elim x i]
      exact E.mem_baseSet_self i)
    (ContinuousLinearEquiv.refl 𝕜 (Fin E.rank → 𝕜)) fun i j x _ _ ↦ by
      rcases Subsingleton.elim x i with rfl
      rcases Subsingleton.elim x j with rfl
      rw [FiniteRankBundleCore.coordChange_self,
        FiniteRankBundleCore.coordChange_self,
        ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]

/-- Over a one-point space `X`, `VectRig.rankHom` is a semiring isomorphism `VectRig 𝕜 X ≃+* ℕ`.
-/
def rankEquivOfUnique (𝕜 : Type v) [NontriviallyNormedField 𝕜] (X : Type u)
    [TopologicalSpace X] [Unique X] : VectRig 𝕜 X ≃+* ℕ :=
  RingEquiv.ofBijective (rankHom 𝕜 X)
    ⟨fun u v huv ↦ by
      obtain ⟨E, rfl⟩ := ofCore_surjective u
      obtain ⟨F, rfl⟩ := ofCore_surjective v
      rw [rankHom_ofCore, rankHom_ofCore] at huv
      rw [ofCore_congr (bundleCoreIsoTrivialOfUnique E),
        ofCore_congr (bundleCoreIsoTrivialOfUnique F), huv],
     fun r ↦ ⟨(r : VectRig 𝕜 X), by rw [← ofCore_trivial, rankHom_ofCore]; rfl⟩⟩

/-- Contravariant pullback semiring homomorphism $f^* : \mathrm{Vect}_{\mathbb{k}}(Y) \to
\mathrm{Vect}_{\mathbb{k}}(X)$ along a continuous map $f : C(X, Y)$. -/
def pullback {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    VectRig 𝕜 Y →+* VectRig 𝕜 X where
  toFun v := ofCore ((Function.surjInv objectCode_surjective v.code).pullback f)
  map_zero' := ofCore_congr ((FiniteRankBundleCore.pullbackFunctor f).mapIso
    (ofCore_eq_iff.mp (VectRig.ext (Function.surjInv_eq objectCode_surjective
      (ofCore (FiniteRankBundleCore.trivial 𝕜 Y 0)).code))).some)
  map_one' := ofCore_congr ((FiniteRankBundleCore.pullbackFunctor f).mapIso
    (ofCore_eq_iff.mp (VectRig.ext (Function.surjInv_eq objectCode_surjective
      (ofCore (FiniteRankBundleCore.trivial 𝕜 Y 1)).code))).some)
  map_add' u v := by
    obtain ⟨E, rfl⟩ := ofCore_surjective u
    obtain ⟨F, rfl⟩ := ofCore_surjective v
    let Fp := FiniteRankBundleCore.pullbackFunctor (𝕜 := 𝕜) f
    have : PreservesBinaryBiproducts Fp := preservesBinaryBiproducts_of_preservesBiproducts _
    have hE : Function.surjInv objectCode_surjective (ofCore E).code ≅ E :=
      (ofCore_eq_iff.mp (VectRig.ext
        (Function.surjInv_eq objectCode_surjective (ofCore E).code))).some
    have hF : Function.surjInv objectCode_surjective (ofCore F).code ≅ F :=
      (ofCore_eq_iff.mp (VectRig.ext
        (Function.surjInv_eq objectCode_surjective (ofCore F).code))).some
    have hEF : Function.surjInv objectCode_surjective (ofCore E + ofCore F).code ≅ E ⊞ F := by
      rw [← ofCore_biprod]
      exact (ofCore_eq_iff.mp (VectRig.ext
        (Function.surjInv_eq objectCode_surjective (ofCore (E ⊞ F)).code))).some
    exact (ofCore_congr (Fp.mapIso hEF ≪≫ Fp.mapBiprod E F)).trans
      ((ofCore_biprod (E.pullback f) (F.pullback f)).trans
        (congrArg₂ (· + ·) (ofCore_congr (Fp.mapIso hE)).symm
          (ofCore_congr (Fp.mapIso hF)).symm))
  map_mul' u v := by
    obtain ⟨E, rfl⟩ := ofCore_surjective u
    obtain ⟨F, rfl⟩ := ofCore_surjective v
    let Fp := FiniteRankBundleCore.pullbackFunctor (𝕜 := 𝕜) f
    have hE : Function.surjInv objectCode_surjective (ofCore E).code ≅ E :=
      (ofCore_eq_iff.mp (VectRig.ext
        (Function.surjInv_eq objectCode_surjective (ofCore E).code))).some
    have hF : Function.surjInv objectCode_surjective (ofCore F).code ≅ F :=
      (ofCore_eq_iff.mp (VectRig.ext
        (Function.surjInv_eq objectCode_surjective (ofCore F).code))).some
    have hEF : Function.surjInv objectCode_surjective (ofCore E * ofCore F).code ≅ E ⊗ F := by
      rw [← ofCore_tensorObj]
      exact (ofCore_eq_iff.mp (VectRig.ext
        (Function.surjInv_eq objectCode_surjective (ofCore (E ⊗ F)).code))).some
    exact (ofCore_congr (Fp.mapIso hEF)).trans
      ((ofCore_tensorObj (E.pullback f) (F.pullback f)).trans
        (congrArg₂ (· * ·) (ofCore_congr (Fp.mapIso hE)).symm
          (ofCore_congr (Fp.mapIso hF)).symm))

/-- Definitional unfolding of `VectRig.pullback`. -/
theorem pullback_def {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    pullback (𝕜 := 𝕜) f =
      { toFun := fun v ↦ ofCore ((Function.surjInv objectCode_surjective v.code).pullback f)
        map_zero' := ofCore_congr ((FiniteRankBundleCore.pullbackFunctor f).mapIso
          (ofCore_eq_iff.mp (VectRig.ext (Function.surjInv_eq objectCode_surjective
            (ofCore (FiniteRankBundleCore.trivial 𝕜 Y 0)).code))).some)
        map_one' := ofCore_congr ((FiniteRankBundleCore.pullbackFunctor f).mapIso
          (ofCore_eq_iff.mp (VectRig.ext (Function.surjInv_eq objectCode_surjective
            (ofCore (FiniteRankBundleCore.trivial 𝕜 Y 1)).code))).some)
        map_add' := fun u v ↦ by
          obtain ⟨E, rfl⟩ := ofCore_surjective u
          obtain ⟨F, rfl⟩ := ofCore_surjective v
          let Fp := FiniteRankBundleCore.pullbackFunctor (𝕜 := 𝕜) f
          have : PreservesBinaryBiproducts Fp := preservesBinaryBiproducts_of_preservesBiproducts _
          have hE : Function.surjInv objectCode_surjective (ofCore E).code ≅ E :=
            (ofCore_eq_iff.mp (VectRig.ext
              (Function.surjInv_eq objectCode_surjective (ofCore E).code))).some
          have hF : Function.surjInv objectCode_surjective (ofCore F).code ≅ F :=
            (ofCore_eq_iff.mp (VectRig.ext
              (Function.surjInv_eq objectCode_surjective (ofCore F).code))).some
          have hEF :
              Function.surjInv objectCode_surjective (ofCore E + ofCore F).code ≅ E ⊞ F := by
            rw [← ofCore_biprod]
            exact (ofCore_eq_iff.mp (VectRig.ext
              (Function.surjInv_eq objectCode_surjective (ofCore (E ⊞ F)).code))).some
          exact (ofCore_congr (Fp.mapIso hEF ≪≫ Fp.mapBiprod E F)).trans
            ((ofCore_biprod (E.pullback f) (F.pullback f)).trans
              (congrArg₂ (· + ·) (ofCore_congr (Fp.mapIso hE)).symm
                (ofCore_congr (Fp.mapIso hF)).symm))
        map_mul' := fun u v ↦ by
          obtain ⟨E, rfl⟩ := ofCore_surjective u
          obtain ⟨F, rfl⟩ := ofCore_surjective v
          let Fp := FiniteRankBundleCore.pullbackFunctor (𝕜 := 𝕜) f
          have hE : Function.surjInv objectCode_surjective (ofCore E).code ≅ E :=
            (ofCore_eq_iff.mp (VectRig.ext
              (Function.surjInv_eq objectCode_surjective (ofCore E).code))).some
          have hF : Function.surjInv objectCode_surjective (ofCore F).code ≅ F :=
            (ofCore_eq_iff.mp (VectRig.ext
              (Function.surjInv_eq objectCode_surjective (ofCore F).code))).some
          have hEF :
              Function.surjInv objectCode_surjective (ofCore E * ofCore F).code ≅ E ⊗ F := by
            rw [← ofCore_tensorObj]
            exact (ofCore_eq_iff.mp (VectRig.ext
              (Function.surjInv_eq objectCode_surjective (ofCore (E ⊗ F)).code))).some
          exact (ofCore_congr (Fp.mapIso hEF)).trans
            ((ofCore_tensorObj (E.pullback f) (F.pullback f)).trans
              (congrArg₂ (· * ·) (ofCore_congr (Fp.mapIso hE)).symm
                (ofCore_congr (Fp.mapIso hF)).symm)) } := by
  refine ringHom_ext fun E ↦ ?_
  have h : pullback f (ofCore E) = ofCore (E.pullback f) :=
    ofCore_congr ((FiniteRankBundleCore.pullbackFunctor f).mapIso
      (ofCore_eq_iff.mp
        (VectRig.ext (Function.surjInv_eq objectCode_surjective (ofCore E).code))).some)
  exact h.trans (ofCore_congr ((FiniteRankBundleCore.pullbackFunctor f).mapIso
    (ofCore_eq_iff.mp
      (VectRig.ext (Function.surjInv_eq objectCode_surjective (ofCore E).code))).some)).symm

/-- Evaluating `VectRig.pullback f` on `ofCore E` yields `ofCore (E.pullback f)`. -/
@[simp, grind =]
theorem pullback_ofCore {𝕜 : Type v} [NontriviallyNormedField 𝕜]
    {X : Type u} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (E : FiniteRankBundleCore 𝕜 Y) :
    pullback f (ofCore E) = ofCore (E.pullback f) :=
  ofCore_congr ((FiniteRankBundleCore.pullbackFunctor f).mapIso
    (ofCore_eq_iff.mp
      (VectRig.ext (Function.surjInv_eq objectCode_surjective (ofCore E).code))).some)

/-- Pullback along the identity continuous map is the identity semiring homomorphism. -/
@[simp, grind =]
theorem pullback_id (𝕜 : Type v) [NontriviallyNormedField 𝕜] (X : Type u)
    [TopologicalSpace X] :
    pullback (𝕜 := 𝕜) (ContinuousMap.id X) = RingHom.id (VectRig 𝕜 X) := by
  ext E
  simp

/-- Contravariant functoriality `(g.comp f)^* = f^* ∘ g^*` of `VectRig.pullback`. -/
theorem pullback_comp {𝕜 : Type v} [NontriviallyNormedField 𝕜]
    {X : Type u} {Y : Type w} {Z : Type z}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) :
    pullback (𝕜 := 𝕜) (g.comp f) = (pullback f).comp (pullback g) := by
  ext E
  simp [← FiniteRankBundleCore.pullback_comp]

/-- Pullback along a continuous map preserves bundle rank over nonempty spaces. -/
@[simp, grind =]
theorem rankHom_pullback {𝕜 : Type v} [NontriviallyNormedField 𝕜]
    {X : Type u} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] [Nonempty Y] (f : C(X, Y)) (y : VectRig 𝕜 Y) :
    rankHom 𝕜 X (pullback f y) = rankHom 𝕜 Y y := by
  have hhom : (rankHom 𝕜 X).comp (pullback f) = rankHom 𝕜 Y := by
    ext E
    simp
  exact DFunLike.congr_fun hhom y

/-- Pulling back any bundle core `E` along a constant map yields a trivial bundle of rank `E.rank`.
-/
def pullbackConstIso {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] (E : FiniteRankBundleCore 𝕜 Y) (y : Y) :
    E.pullback (ContinuousMap.const X y) ≅ FiniteRankBundleCore.trivial 𝕜 X E.rank :=
  FiniteRankBundleCore.constIso
    (fun _ ↦ Set.eq_univ_of_forall fun _ ↦ E.mem_baseSet_self y)
    (ContinuousLinearEquiv.refl 𝕜 (Fin E.rank → 𝕜))
    fun _ _ _ _ _ ↦ by
      change (ContinuousLinearEquiv.refl 𝕜 (Fin E.rank → 𝕜)).toContinuousLinearMap.comp
          (E.core.coordChange y y y) =
        (ContinuousLinearMap.id 𝕜 (Fin E.rank → 𝕜)).comp
          (ContinuousLinearEquiv.refl 𝕜 (Fin E.rank → 𝕜)).toContinuousLinearMap
      rw [FiniteRankBundleCore.coordChange_self, ContinuousLinearMap.comp_id,
        ContinuousLinearMap.id_comp]

/-- For every $n \ge 1$, the tautological line bundle class over $\mathbb{CP}^n$ is `≠ 1`. -/
theorem ofCore_tautologicalLineCore_ne_one {n : ℕ} (hn : 0 < n) :
    ofCore (ComplexProjectiveSpace.tautologicalLineCore n) ≠
      (1 : ComplexVectRig (ComplexProjectiveSpace n)) := by
  rw [one_def, Ne, ofCore_eq_iff,
    ComplexProjectiveSpace.nonempty_tautologicalLineCore_iso_trivial_iff]
  exact hn.ne'

/-- For every $n \in \mathbb{N}$, `ComplexVectRig (ComplexProjectiveSpace n)` is nontrivial. -/
theorem nontrivial_complexProjectiveSpace (n : ℕ) :
    Nontrivial (ComplexVectRig (ComplexProjectiveSpace n)) := by
  have : Nonempty (ComplexProjectiveSpace n) := ⟨ComplexProjectiveSpace.basePoint n⟩
  exact instNontrivial ℂ (ComplexProjectiveSpace n)

end RankAndPullback

end VectRig

end PaperLib.AlgebraicTopology

end
