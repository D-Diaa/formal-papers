module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.RingTheory.Deformation.ArtinLocalAlg

import Mathlib.LinearAlgebra.Matrix.Swap

/-!
# Framed Galois Liftings, Principal Congruence Kernels, and Deformation Functors

For a commutative ring `Λ`, a residue field `k` over `Λ`, a monoid `G`, a finite index type `n`, and
a residual representation `ρ₀ : G →* GL n k`, this module constructs principal congruence kernels,
Mazur's framed and unframed deformation functors on `TauCeti.Deformation.ArtinLocalAlg Λ k`, and
their unconditional fiber-product properties.

## Main declarations

* `GaloisDeformation.kerAugmentationGL`, `GaloisDeformation.mem_kerAugmentationGL_iff`,
  `GaloisDeformation.isUnit_one_add_of_mem_maximalIdeal`, `GaloisDeformation.oneAddMaximal`,
  `GaloisDeformation.scalarOneAddMaximal`, `GaloisDeformation.eq_oneAddMaximal_sub_one`:
  principal congruence kernel `ker (GL_n(π_A))` and its `1 + M_n(𝔪_A)` parameterization.
* `GaloisDeformation.mapKerAugmentationGL`,
  `GaloisDeformation.maximalIdeal_map_surjective_of_surjective`,
  `GaloisDeformation.mapKerAugmentationGL_surjective_of_surjective`,
  `GaloisDeformation.glPullbackMulEquiv`, `GaloisDeformation.kerAugmentationGLPullbackMulEquiv`:
  functoriality, surjectivity along surjections, and fiber-product group equivalences.
* `GaloisDeformation.FramedLift`, `GaloisDeformation.framedDeformationFunctor`,
  `GaloisDeformation.AreStrictlyEquivalent`, `GaloisDeformation.strictEquivSetoid`,
  `GaloisDeformation.Deformation`, `GaloisDeformation.deformationFunctor`,
  `GaloisDeformation.toDeformationNatTrans`, `GaloisDeformation.restrictFramedNatTrans`,
  `GaloisDeformation.restrictDeformationNatTrans`: framed liftings, strict equivalence, Mazur's
  deformation functors, quotient natural transformation, and restriction along `H →* G`.
* `GaloisDeformation.residueFramedLift`, `GaloisDeformation.residueDeformation`,
  `GaloisDeformation.framedPullbackEquiv`, `GaloisDeformation.framedPullbackBijective`,
  `GaloisDeformation.deformationPullbackSurjective`,
  `GaloisDeformation.deformationResiduePullbackBijective`,
  `GaloisDeformation.deformationDualNumbersPullbackBijective`: singleton residue values `(H_0)` and
  unconditional fiber-product properties `(H_1)` and `(H_2)`.
* `GaloisDeformation.exists_areStrictlyEquivalent_and_ne`,
  `GaloisDeformation.exists_not_areStrictlyEquivalent`: nontrivial positive and negative witnesses
  for strict equivalence of rank-two framed liftings over `k[ε]`.
-/

public section

open CategoryTheory IsLocalRing TauCeti.Deformation

universe uG

namespace GaloisDeformation

/-! ### Principal congruence kernels and fiber-product group equivalences -/

section CongruenceKernel
variable {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]

/-- The principal congruence kernel `ker (GL_n(π_A) : GL_n(A) →* GL_n(k))` of `A`. -/
def kerAugmentationGL (n : Type*) [DecidableEq n] [Fintype n] (A : ArtinLocalAlg Λ k) :
    Subgroup (Matrix.GeneralLinearGroup n A.obj.left) :=
  (Matrix.GeneralLinearGroup.map A.augmentation.toRingHom).ker

/-- Definitional unfolding of `kerAugmentationGL n A` as the kernel of `GL_n(π_A)`. -/
theorem kerAugmentationGL_def (n : Type*) [DecidableEq n] [Fintype n] (A : ArtinLocalAlg Λ k) :
    kerAugmentationGL n A = (Matrix.GeneralLinearGroup.map A.augmentation.toRingHom).ker := (rfl)

/-- The principal congruence kernel is a normal subgroup of `GL_n(A)`. -/
instance instNormalKerAugmentationGL (n : Type*) [DecidableEq n] [Fintype n]
    (A : ArtinLocalAlg Λ k) : (kerAugmentationGL n A).Normal :=
  (Matrix.GeneralLinearGroup.map A.augmentation.toRingHom).normal_ker

/-- Over `residue Λ k`, the principal congruence kernel is trivial. -/
@[simp] theorem kerAugmentationGL_residue_eq_bot (n : Type*) [DecidableEq n] [Fintype n] :
    kerAugmentationGL n (ArtinLocalAlg.residue Λ k) = ⊥ := by
  ext u; rw [kerAugmentationGL_def, MonoidHom.mem_ker, Subgroup.mem_bot,
    ArtinLocalAlg.augmentation_residue]; rfl

/-- Over `residue Λ k`, `1` is the unique element of the principal congruence kernel. -/
instance instUniqueKerAugmentationGLResidue (n : Type*) [DecidableEq n] [Fintype n] :
    Unique (kerAugmentationGL n (ArtinLocalAlg.residue Λ k)) :=
  ⟨⟨1⟩, fun u ↦ Subtype.ext <|
    Subgroup.mem_bot.mp (kerAugmentationGL_residue_eq_bot (Λ := Λ) (k := k) n ▸ u.2)⟩

/-- Surjective morphisms in `ArtinLocalAlg Λ k` induce surjections between maximal ideals. -/
theorem maximalIdeal_map_surjective_of_surjective {A' A : ArtinLocalAlg Λ k} (f : A' ⟶ A)
    (hf : Function.Surjective f.hom.left.hom) :
    ∀ m ∈ maximalIdeal A.obj.left, ∃ m' ∈ maximalIdeal A'.obj.left, f.hom.left.hom m' = m := by
  intro m hm; obtain ⟨m', rfl⟩ := hf m; refine ⟨m', ?_, rfl⟩
  rw [← A'.augmentation_eq_zero_iff, ← ArtinLocalAlg.augmentation_hom_apply f,
    A.augmentation_eq_zero_iff]; exact hm

section ImplicitIndex
variable {n : Type*} [DecidableEq n] [Fintype n] {A B C : ArtinLocalAlg Λ k}

/-- `u ∈ kerAugmentationGL n A` iff `GL_n(A.augmentation) u = 1`. -/
@[simp, grind =] theorem mem_kerAugmentationGL_iff_map
    {u : Matrix.GeneralLinearGroup n A.obj.left} :
    u ∈ kerAugmentationGL n A ↔ Matrix.GeneralLinearGroup.map A.augmentation.toRingHom u = 1 :=
  Iff.rfl

/-- Pushing any element of `kerAugmentationGL n A` forward along `GL_n(A.augmentation)` yields
`1`. -/
@[simp, grind =] theorem map_augmentation_kerAugmentationGL (u : kerAugmentationGL n A) :
    Matrix.GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) u.1 = 1 := u.2

/-- `u ∈ kerAugmentationGL n A` iff every entry of `u - 1` lies in `maximalIdeal A.obj.left`. -/
@[grind =] theorem mem_kerAugmentationGL_iff {u : Matrix.GeneralLinearGroup n A.obj.left} :
    u ∈ kerAugmentationGL n A ↔
      ∀ i j, (u : Matrix n n A.obj.left) i j - (1 : Matrix n n A.obj.left) i j ∈
        maximalIdeal A.obj.left := by
  rw [mem_kerAugmentationGL_iff_map, Matrix.GeneralLinearGroup.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [Matrix.GeneralLinearGroup.map_apply, ← A.augmentation_eq_zero_iff, map_sub, sub_eq_zero]
  simp only [Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply]; split_ifs <;> simp

private theorem isUnit_det_one_add_of_mem_maximalIdeal (A : ArtinLocalAlg Λ k)
    (X : Matrix n n A.obj.left) (hX : ∀ i j, X i j ∈ maximalIdeal A.obj.left) :
    IsUnit (1 + X).det := by
  rw [ArtinLocalAlg.isUnit_iff_augmentation_ne_zero]
  have hmap : A.augmentation.toRingHom.mapMatrix (1 + X) = 1 := by
    ext i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.one_apply, map_add]
    change A.augmentation (if i = j then 1 else 0) + A.augmentation (X i j) = _
    rw [A.augmentation_eq_zero_iff.mpr (hX i j), add_zero]; split_ifs <;> simp
  have hdet : A.augmentation (1 + X).det = 1 := by
    change A.augmentation.toRingHom (1 + X).det = 1; rw [RingHom.map_det, hmap, Matrix.det_one]
  exact hdet ▸ one_ne_zero

/-- For any matrix `X` over `A` whose entries all lie in `𝔪_A`, `1 + X` is a unit in `M_n(A)`. -/
theorem isUnit_one_add_of_mem_maximalIdeal (A : ArtinLocalAlg Λ k) (X : Matrix n n A.obj.left)
    (hX : ∀ i j, X i j ∈ maximalIdeal A.obj.left) : IsUnit (1 + X) :=
  (Matrix.isUnit_iff_isUnit_det (1 + X)).mpr (isUnit_det_one_add_of_mem_maximalIdeal A X hX)

/-- For `X` over `A` with entries in `𝔪_A`, `1 + X` lies in `kerAugmentationGL n A`. -/
noncomputable def oneAddMaximal (A : ArtinLocalAlg Λ k) (X : Matrix n n A.obj.left)
    (hX : ∀ i j, X i j ∈ maximalIdeal A.obj.left) : kerAugmentationGL n A :=
  ⟨Matrix.GeneralLinearGroup.mk'' (1 + X) (isUnit_det_one_add_of_mem_maximalIdeal A X hX), by
    rw [mem_kerAugmentationGL_iff]; intro i j; simpa using hX i j⟩

/-- The underlying matrix of `oneAddMaximal A X hX` is `1 + X`. -/
@[simp, grind =] theorem val_coe_oneAddMaximal (A : ArtinLocalAlg Λ k) (X : Matrix n n A.obj.left)
    (hX : ∀ i j, X i j ∈ maximalIdeal A.obj.left) :
    ((oneAddMaximal A X hX : Matrix.GeneralLinearGroup n A.obj.left) : Matrix n n A.obj.left) =
      1 + X := Matrix.GeneralLinearGroup.val_mk'' _ _

/-- Entrywise formula for `oneAddMaximal A X hX`. -/
@[simp, grind =] theorem oneAddMaximal_apply (A : ArtinLocalAlg Λ k) (X : Matrix n n A.obj.left)
    (hX : ∀ i j, X i j ∈ maximalIdeal A.obj.left) (i j : n) :
    (oneAddMaximal A X hX : Matrix.GeneralLinearGroup n A.obj.left) i j =
      (1 : Matrix n n A.obj.left) i j + X i j := by
  change ((oneAddMaximal A X hX : Matrix.GeneralLinearGroup n A.obj.left) :
    Matrix n n A.obj.left) i j = _; rw [val_coe_oneAddMaximal, Matrix.add_apply]

/-- `oneAddMaximal A 0` is the identity element `1` of `kerAugmentationGL n A`. -/
@[simp] theorem oneAddMaximal_zero (A : ArtinLocalAlg Λ k) :
    oneAddMaximal (n := n) A 0
      (fun _ _ ↦ by simp only [Matrix.zero_apply]; exact zero_mem _) = 1 :=
  Subtype.ext <| Units.ext <| (val_coe_oneAddMaximal A 0 _).trans (add_zero 1)

/-- Injectivity characterization of `oneAddMaximal A`: `1 + X₁ = 1 + X₂` iff `X₁ = X₂`. -/
@[simp] theorem oneAddMaximal_eq_iff (A : ArtinLocalAlg Λ k) {X₁ X₂ : Matrix n n A.obj.left}
    (hX₁ : ∀ i j, X₁ i j ∈ maximalIdeal A.obj.left)
    (hX₂ : ∀ i j, X₂ i j ∈ maximalIdeal A.obj.left) :
    oneAddMaximal A X₁ hX₁ = oneAddMaximal A X₂ hX₂ ↔ X₁ = X₂ := by
  refine ⟨fun h ↦ add_left_cancel (a := (1 : Matrix n n A.obj.left)) ?_, fun h ↦ by subst h; rfl⟩
  simpa only [val_coe_oneAddMaximal] using
    congrArg (fun u : kerAugmentationGL n A ↦ (u.1 : Matrix n n A.obj.left)) h

/-- Every `u : kerAugmentationGL n A` equals `oneAddMaximal A (u - 1) _`. -/
theorem eq_oneAddMaximal_sub_one (u : kerAugmentationGL n A) :
    u = oneAddMaximal A ((u.1 : Matrix n n A.obj.left) - 1)
      ((mem_kerAugmentationGL_iff (u := u.1)).mp u.2) :=
  Subtype.ext <| Units.ext <| (add_sub_cancel 1 (u.1 : Matrix n n A.obj.left)).symm.trans
    (val_coe_oneAddMaximal A _ _).symm

/-- The scalar congruence element `(1 + m) I_n` in `kerAugmentationGL n A` for `m ∈ 𝔪_A`. -/
noncomputable def scalarOneAddMaximal (A : ArtinLocalAlg Λ k) (m : A.obj.left)
    (hm : m ∈ maximalIdeal A.obj.left) : kerAugmentationGL n A :=
  oneAddMaximal A (Matrix.scalar n m) fun i j ↦ by
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs <;> [exact hm; exact zero_mem _]

/-- The underlying matrix of `scalarOneAddMaximal A m hm` is `Matrix.scalar n (1 + m)`. -/
@[simp, grind =] theorem val_coe_scalarOneAddMaximal (A : ArtinLocalAlg Λ k) (m : A.obj.left)
    (hm : m ∈ maximalIdeal A.obj.left) :
    ((scalarOneAddMaximal (n := n) A m hm : Matrix.GeneralLinearGroup n A.obj.left) :
      Matrix n n A.obj.left) = Matrix.scalar n (1 + m) := by
  rw [scalarOneAddMaximal, val_coe_oneAddMaximal, map_add, map_one]

/-- Entrywise formula for `scalarOneAddMaximal A m hm`. -/
@[simp, grind =] theorem scalarOneAddMaximal_apply (A : ArtinLocalAlg Λ k) (m : A.obj.left)
    (hm : m ∈ maximalIdeal A.obj.left) (i j : n) :
    (scalarOneAddMaximal (n := n) A m hm : Matrix.GeneralLinearGroup n A.obj.left) i j =
      Matrix.scalar n (1 + m) i j := by
  change ((scalarOneAddMaximal (n := n) A m hm : Matrix.GeneralLinearGroup n A.obj.left) :
    Matrix n n A.obj.left) i j = _; rw [val_coe_scalarOneAddMaximal]

/-- `scalarOneAddMaximal A 0` is the identity element `1` of `kerAugmentationGL n A`. -/
@[simp] theorem scalarOneAddMaximal_zero (A : ArtinLocalAlg Λ k) :
    scalarOneAddMaximal (n := n) A 0 (zero_mem _) = 1 :=
  Subtype.ext <| Units.ext <| by rw [val_coe_scalarOneAddMaximal, add_zero, map_one]; rfl

/-- On a nonempty index type `n`, `scalarOneAddMaximal A m₁ = scalarOneAddMaximal A m₂` iff
`m₁ = m₂`. -/
@[simp] theorem scalarOneAddMaximal_eq_iff [Nonempty n] (A : ArtinLocalAlg Λ k)
    {m₁ m₂ : A.obj.left} (hm₁ : m₁ ∈ maximalIdeal A.obj.left)
    (hm₂ : m₂ ∈ maximalIdeal A.obj.left) :
    scalarOneAddMaximal (n := n) A m₁ hm₁ = scalarOneAddMaximal (n := n) A m₂ hm₂ ↔ m₁ = m₂ := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  simpa only [scalarOneAddMaximal_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
    add_right_inj] using congrArg
      (fun u : kerAugmentationGL n A ↦ (u : Matrix.GeneralLinearGroup n A.obj.left) i₀ i₀) h

/-- Every scalar congruence matrix `(1 + m) I_n` commutes with all elements of `GL_n(A)`. -/
theorem scalarOneAddMaximal_comm (A : ArtinLocalAlg Λ k) (m : A.obj.left)
    (hm : m ∈ maximalIdeal A.obj.left) (v : Matrix.GeneralLinearGroup n A.obj.left) :
    (scalarOneAddMaximal (n := n) A m hm).1 * v = v * (scalarOneAddMaximal (n := n) A m hm).1 := by
  apply Units.ext; rw [Units.val_mul, Units.val_mul, val_coe_scalarOneAddMaximal]
  exact Matrix.scalar_comm (1 + m) (fun b ↦ mul_comm _ b) (v : Matrix n n A.obj.left)

/-- Induced group homomorphism on principal congruence kernels along `f : A ⟶ B`. -/
def mapKerAugmentationGL (f : A ⟶ B) : kerAugmentationGL n A →* kerAugmentationGL n B where
  toFun u := ⟨Matrix.GeneralLinearGroup.map f.hom.left.hom.toRingHom u.1, by
    rw [mem_kerAugmentationGL_iff_map, ← Matrix.GeneralLinearGroup.map_comp_apply,
      ← Matrix.GeneralLinearGroup.map_comp]
    have hcomp : B.augmentation.toRingHom.comp f.hom.left.hom.toRingHom =
        A.augmentation.toRingHom := congrArg AlgHom.toRingHom (ArtinLocalAlg.augmentation_comp f)
    rw [hcomp, u.2]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- Coercing `mapKerAugmentationGL f u` to `GL_n(B)` applies `Matrix.GeneralLinearGroup.map`. -/
@[simp, grind =] theorem coe_mapKerAugmentationGL_apply (f : A ⟶ B) (u : kerAugmentationGL n A) :
    (mapKerAugmentationGL f u : Matrix.GeneralLinearGroup n B.obj.left) =
      Matrix.GeneralLinearGroup.map f.hom.left.hom.toRingHom u.1 := (rfl)

/-- `mapKerAugmentationGL` sends the identity morphism to the identity group homomorphism. -/
@[simp] theorem mapKerAugmentationGL_id (A : ArtinLocalAlg Λ k) :
    mapKerAugmentationGL (n := n) (𝟙 A) = MonoidHom.id (kerAugmentationGL n A) := by
  ext u : 1; apply Subtype.ext; ext i j; rfl

/-- `mapKerAugmentationGL` respects composition of morphisms in `ArtinLocalAlg Λ k`. -/
@[simp] theorem mapKerAugmentationGL_comp (f : A ⟶ B) (g : B ⟶ C) :
    mapKerAugmentationGL (n := n) (f ≫ g) =
      (mapKerAugmentationGL g).comp (mapKerAugmentationGL f) := by
  ext u : 1; apply Subtype.ext; ext i j; rfl

/-- Applying `mapKerAugmentationGL f` to `oneAddMaximal A X hX` maps `X` entrywise along `f`. -/
@[simp] theorem mapKerAugmentationGL_oneAddMaximal (f : A ⟶ B) (X : Matrix n n A.obj.left)
    (hX : ∀ i j, X i j ∈ maximalIdeal A.obj.left) :
    mapKerAugmentationGL f (oneAddMaximal A X hX) =
      oneAddMaximal B (f.hom.left.hom.toRingHom.mapMatrix X)
        (fun i j ↦ B.augmentation_eq_zero_iff.mp
          ((ArtinLocalAlg.augmentation_hom_apply f _).trans
            (A.augmentation_eq_zero_iff.mpr (hX i j)))) := by
  apply Subtype.ext; ext i j
  simp only [coe_mapKerAugmentationGL_apply, Matrix.GeneralLinearGroup.map_apply,
    oneAddMaximal_apply, map_add, Matrix.one_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  split_ifs <;> simp

/-- Applying `mapKerAugmentationGL f` to `scalarOneAddMaximal A m hm` maps `m` along `f`. -/
@[simp] theorem mapKerAugmentationGL_scalarOneAddMaximal (f : A ⟶ B) (m : A.obj.left)
    (hm : m ∈ maximalIdeal A.obj.left) :
    mapKerAugmentationGL (n := n) f (scalarOneAddMaximal A m hm) =
      scalarOneAddMaximal B (f.hom.left.hom m)
        (B.augmentation_eq_zero_iff.mp
          ((ArtinLocalAlg.augmentation_hom_apply f _).trans
            (A.augmentation_eq_zero_iff.mpr hm))) := by
  apply Subtype.ext; ext i j
  simp only [coe_mapKerAugmentationGL_apply, Matrix.GeneralLinearGroup.map_apply,
    scalarOneAddMaximal_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

/-- Along surjective `f : A' ⟶ A` in `ArtinLocalAlg Λ k`, `mapKerAugmentationGL f` is surjective. -/
theorem mapKerAugmentationGL_surjective_of_surjective {A' A : ArtinLocalAlg Λ k} (f : A' ⟶ A)
    (hf : Function.Surjective f.hom.left.hom) :
    Function.Surjective (mapKerAugmentationGL (n := n) f) := by
  intro u; have hu := (mem_kerAugmentationGL_iff (u := u.1)).mp u.2
  choose X' hX'mem hX'eq using fun i j ↦ maximalIdeal_map_surjective_of_surjective f hf _ (hu i j)
  refine ⟨oneAddMaximal A' (Matrix.of X') (fun i j ↦ by simpa using hX'mem i j), ?_⟩
  apply Subtype.ext; apply Units.ext; ext i j
  change f.hom.left.hom (((oneAddMaximal A' (Matrix.of X') _ :
    Matrix.GeneralLinearGroup n A'.obj.left) : Matrix n n A'.obj.left) i j) =
    (u.1 : Matrix n n A.obj.left) i j
  rw [val_coe_oneAddMaximal, Matrix.add_apply, map_add, Matrix.of_apply, hX'eq]
  have h1 : f.hom.left.hom ((1 : Matrix n n A'.obj.left) i j) =
      (1 : Matrix n n A.obj.left) i j := by simp only [Matrix.one_apply]; split_ifs <;> simp
  rw [h1, add_sub_cancel]
end ImplicitIndex

section PullbackDefs
variable (n : Type*) [DecidableEq n] [Fintype n] {A' A'' A : ArtinLocalAlg Λ k}
  (f : A' ⟶ A) (g : A'' ⟶ A)
/-- The fiber-product subgroup `GL_n(A') ×_{GL_n(A)} GL_n(A'')` inside `GL_n(A') × GL_n(A'')`. -/
def glPullbackSubgroup :
    Subgroup (Matrix.GeneralLinearGroup n A'.obj.left ×
      Matrix.GeneralLinearGroup n A''.obj.left) :=
  ((Matrix.GeneralLinearGroup.map f.hom.left.hom.toRingHom).comp (MonoidHom.fst _ _)).eqLocus
    ((Matrix.GeneralLinearGroup.map g.hom.left.hom.toRingHom).comp (MonoidHom.snd _ _))

/-- Definitional unfolding of `glPullbackSubgroup n f g` as an equalizer subgroup. -/
theorem glPullbackSubgroup_def : glPullbackSubgroup n f g =
    ((Matrix.GeneralLinearGroup.map f.hom.left.hom.toRingHom).comp (MonoidHom.fst _ _)).eqLocus
      ((Matrix.GeneralLinearGroup.map g.hom.left.hom.toRingHom).comp (MonoidHom.snd _ _)) := (rfl)

/-- Fiber-product subgroup of principal congruence kernels inside
`kerAugmentationGL n A' × kerAugmentationGL n A''`. -/
def kerAugmentationGLPullbackSubgroup :
    Subgroup (kerAugmentationGL n A' × kerAugmentationGL n A'') :=
  ((mapKerAugmentationGL f).comp (MonoidHom.fst _ _)).eqLocus
    ((mapKerAugmentationGL g).comp (MonoidHom.snd _ _))

/-- Definitional unfolding of `kerAugmentationGLPullbackSubgroup n f g` as an equalizer
subgroup. -/
theorem kerAugmentationGLPullbackSubgroup_def : kerAugmentationGLPullbackSubgroup n f g =
    ((mapKerAugmentationGL f).comp (MonoidHom.fst _ _)).eqLocus
      ((mapKerAugmentationGL g).comp (MonoidHom.snd _ _)) := (rfl)
end PullbackDefs

section PullbackEquiv
variable {n : Type*} [DecidableEq n] [Fintype n] {A' A'' A : ArtinLocalAlg Λ k}

/-- Membership characterization for `glPullbackSubgroup n f g`. -/
@[simp, grind =] theorem mem_glPullbackSubgroup_iff {f : A' ⟶ A} {g : A'' ⟶ A}
    {p : Matrix.GeneralLinearGroup n A'.obj.left × Matrix.GeneralLinearGroup n A''.obj.left} :
    p ∈ glPullbackSubgroup n f g ↔
      Matrix.GeneralLinearGroup.map f.hom.left.hom.toRingHom p.1 =
        Matrix.GeneralLinearGroup.map g.hom.left.hom.toRingHom p.2 := Iff.rfl

/-- Membership characterization for `kerAugmentationGLPullbackSubgroup n f g`. -/
@[simp, grind =] theorem mem_kerAugmentationGLPullbackSubgroup_iff {f : A' ⟶ A} {g : A'' ⟶ A}
    {p : kerAugmentationGL n A' × kerAugmentationGL n A''} :
    p ∈ kerAugmentationGLPullbackSubgroup n f g ↔
      mapKerAugmentationGL f p.1 = mapKerAugmentationGL g p.2 := Iff.rfl

variable (f : A' ⟶ A) (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom)

private lemma pullback_elem_ext {x y : (ArtinLocalAlg.pullback f g hg).obj.left}
    (hfst : (ArtinLocalAlg.pullbackFst f g hg).hom.left.hom x =
      (ArtinLocalAlg.pullbackFst f g hg).hom.left.hom y)
    (hsnd : (ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom x =
      (ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom y) : x = y := by
  simp only [ArtinLocalAlg.pullbackFst_hom_left_hom_apply,
    ArtinLocalAlg.pullbackSnd_hom_left_hom_apply] at hfst hsnd
  exact Subtype.ext (Prod.ext hfst hsnd)

private def pullbackElem (x' : A'.obj.left) (x'' : A''.obj.left)
    (h : f.hom.left.hom x' = g.hom.left.hom x'') : (ArtinLocalAlg.pullback f g hg).obj.left :=
  ⟨(x', x''), h⟩

private def glPullbackInvMatrix (u' : Matrix n n A'.obj.left) (u'' : Matrix n n A''.obj.left)
    (h : ∀ i j, f.hom.left.hom (u' i j) = g.hom.left.hom (u'' i j)) :
    Matrix n n (ArtinLocalAlg.pullback f g hg).obj.left :=
  fun i j ↦ pullbackElem f g hg (u' i j) (u'' i j) (h i j)

private lemma mapMatrix_pullbackFst_glPullbackInvMatrix (u' : Matrix n n A'.obj.left)
    (u'' : Matrix n n A''.obj.left)
    (h : ∀ i j, f.hom.left.hom (u' i j) = g.hom.left.hom (u'' i j)) :
    (ArtinLocalAlg.pullbackFst f g hg).hom.left.hom.toRingHom.mapMatrix
      (glPullbackInvMatrix f g hg u' u'' h) = u' := by
  ext i j; exact ArtinLocalAlg.pullbackFst_hom_left_hom_apply f g hg _

private lemma mapMatrix_pullbackSnd_glPullbackInvMatrix (u' : Matrix n n A'.obj.left)
    (u'' : Matrix n n A''.obj.left)
    (h : ∀ i j, f.hom.left.hom (u' i j) = g.hom.left.hom (u'' i j)) :
    (ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom.toRingHom.mapMatrix
      (glPullbackInvMatrix f g hg u' u'' h) = u'' := by
  ext i j; exact ArtinLocalAlg.pullbackSnd_hom_left_hom_apply f g hg _

private lemma glPullbackInvMatrix_mul {u₁' u₂' : Matrix n n A'.obj.left}
    {u₁'' u₂'' : Matrix n n A''.obj.left}
    {h₁ : ∀ i j, f.hom.left.hom (u₁' i j) = g.hom.left.hom (u₁'' i j)}
    {h₂ : ∀ i j, f.hom.left.hom (u₂' i j) = g.hom.left.hom (u₂'' i j)}
    (hu' : u₁' * u₂' = 1) (hu'' : u₁'' * u₂'' = 1) :
    glPullbackInvMatrix f g hg u₁' u₁'' h₁ * glPullbackInvMatrix f g hg u₂' u₂'' h₂ = 1 := by
  have hfst : (ArtinLocalAlg.pullbackFst f g hg).hom.left.hom.toRingHom.mapMatrix
      (glPullbackInvMatrix f g hg u₁' u₁'' h₁ * glPullbackInvMatrix f g hg u₂' u₂'' h₂) =
      (ArtinLocalAlg.pullbackFst f g hg).hom.left.hom.toRingHom.mapMatrix 1 := by
    rw [map_mul, map_one, mapMatrix_pullbackFst_glPullbackInvMatrix,
      mapMatrix_pullbackFst_glPullbackInvMatrix, hu']
  have hsnd : (ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom.toRingHom.mapMatrix
      (glPullbackInvMatrix f g hg u₁' u₁'' h₁ * glPullbackInvMatrix f g hg u₂' u₂'' h₂) =
      (ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom.toRingHom.mapMatrix 1 := by
    rw [map_mul, map_one, mapMatrix_pullbackSnd_glPullbackInvMatrix,
      mapMatrix_pullbackSnd_glPullbackInvMatrix, hu'']
  ext i j : 2
  exact pullback_elem_ext f g hg (congrFun (congrFun hfst i) j) (congrFun (congrFun hsnd i) j)

variable (n) in
/-- Group isomorphism identifying `GL_n(A' ×_A A'')` with `glPullbackSubgroup n f g`. -/
def glPullbackMulEquiv :
    Matrix.GeneralLinearGroup n (ArtinLocalAlg.pullback f g hg).obj.left ≃*
      glPullbackSubgroup n f g where
  toFun u :=
    ⟨(Matrix.GeneralLinearGroup.map (ArtinLocalAlg.pullbackFst f g hg).hom.left.hom.toRingHom u,
      Matrix.GeneralLinearGroup.map (ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom.toRingHom u), by
        rw [mem_glPullbackSubgroup_iff, ← Matrix.GeneralLinearGroup.map_comp_apply,
          ← Matrix.GeneralLinearGroup.map_comp_apply, ← Matrix.GeneralLinearGroup.map_comp,
          ← Matrix.GeneralLinearGroup.map_comp]
        exact congrArg (fun φ ↦ Matrix.GeneralLinearGroup.map φ.hom.left.hom.toRingHom u)
          (ArtinLocalAlg.pullback_condition f g hg)⟩
  invFun p :=
    { val := glPullbackInvMatrix f g hg p.1.1.val p.1.2.val fun i j ↦
        congrArg (fun M : Matrix.GeneralLinearGroup n A.obj.left ↦ M.val i j) p.2
      inv := glPullbackInvMatrix f g hg (p.1.1⁻¹).val (p.1.2⁻¹).val fun i j ↦ by
        have hp : Matrix.GeneralLinearGroup.map f.hom.left.hom.toRingHom p.1.1 =
            Matrix.GeneralLinearGroup.map g.hom.left.hom.toRingHom p.1.2 := p.2
        have hinv : Matrix.GeneralLinearGroup.map f.hom.left.hom.toRingHom p.1.1⁻¹ =
            Matrix.GeneralLinearGroup.map g.hom.left.hom.toRingHom p.1.2⁻¹ := by
          rw [map_inv, map_inv, hp]
        exact congrArg (fun M : Matrix.GeneralLinearGroup n A.obj.left ↦ M.val i j) hinv
      val_inv := glPullbackInvMatrix_mul f g hg p.1.1.val_inv p.1.2.val_inv
      inv_val := glPullbackInvMatrix_mul f g hg p.1.1.inv_val p.1.2.inv_val }
  left_inv u := by
    apply Units.ext; ext i j : 2
    exact pullback_elem_ext f g hg
      (ArtinLocalAlg.pullbackFst_hom_left_hom_apply f g hg _)
      (ArtinLocalAlg.pullbackSnd_hom_left_hom_apply f g hg _)
  right_inv p := Subtype.ext <| Prod.ext
    (Units.ext <| mapMatrix_pullbackFst_glPullbackInvMatrix f g hg _ _ _)
    (Units.ext <| mapMatrix_pullbackSnd_glPullbackInvMatrix f g hg _ _ _)
  map_mul' _ _ := by apply Subtype.ext; apply Prod.ext <;> simp

/-- First component of `glPullbackMulEquiv n f g hg u` is the pushforward along `pullbackFst`. -/
@[simp, grind =] theorem glPullbackMulEquiv_apply_fst
    (u : Matrix.GeneralLinearGroup n (ArtinLocalAlg.pullback f g hg).obj.left) :
    (glPullbackMulEquiv n f g hg u).1.1 =
      Matrix.GeneralLinearGroup.map
        (ArtinLocalAlg.pullbackFst f g hg).hom.left.hom.toRingHom u := (rfl)

/-- Second component of `glPullbackMulEquiv n f g hg u` is the pushforward along `pullbackSnd`. -/
@[simp, grind =] theorem glPullbackMulEquiv_apply_snd
    (u : Matrix.GeneralLinearGroup n (ArtinLocalAlg.pullback f g hg).obj.left) :
    (glPullbackMulEquiv n f g hg u).1.2 =
      Matrix.GeneralLinearGroup.map
        (ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom.toRingHom u := (rfl)

/-- Pushing `(glPullbackMulEquiv n f g hg).symm p` along `pullbackFst` recovers `p.1.1`. -/
@[simp] theorem map_pullbackFst_glPullbackMulEquiv_symm (p : glPullbackSubgroup n f g) :
    Matrix.GeneralLinearGroup.map
      ((ArtinLocalAlg.pullbackFst f g hg).hom.left.hom : _ →+* _)
      ((glPullbackMulEquiv n f g hg).symm p) = p.1.1 :=
  congrArg (fun q ↦ q.1.1) ((glPullbackMulEquiv n f g hg).apply_symm_apply p)

/-- Pushing `(glPullbackMulEquiv n f g hg).symm p` along `pullbackSnd` recovers `p.1.2`. -/
@[simp] theorem map_pullbackSnd_glPullbackMulEquiv_symm (p : glPullbackSubgroup n f g) :
    Matrix.GeneralLinearGroup.map
      ((ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom : _ →+* _)
      ((glPullbackMulEquiv n f g hg).symm p) = p.1.2 :=
  congrArg (fun q ↦ q.1.2) ((glPullbackMulEquiv n f g hg).apply_symm_apply p)

/-- Augmentation of `(glPullbackMulEquiv n f g hg).symm p` equals that of `p.1.1`. -/
theorem map_augmentation_glPullbackMulEquiv_symm (p : glPullbackSubgroup n f g) :
    Matrix.GeneralLinearGroup.map (ArtinLocalAlg.pullback f g hg).augmentation.toRingHom
      ((glPullbackMulEquiv n f g hg).symm p) =
      Matrix.GeneralLinearGroup.map A'.augmentation.toRingHom p.1.1 := by
  have hcomp : A'.augmentation.toRingHom.comp
      (ArtinLocalAlg.pullbackFst f g hg).hom.left.hom.toRingHom =
      (ArtinLocalAlg.pullback f g hg).augmentation.toRingHom :=
    congrArg AlgHom.toRingHom (ArtinLocalAlg.augmentation_comp (ArtinLocalAlg.pullbackFst f g hg))
  rw [← hcomp, Matrix.GeneralLinearGroup.map_comp, MonoidHom.comp_apply]
  simp

variable (n) in
/-- Group isomorphism restricting `glPullbackMulEquiv` to principal congruence kernels. -/
def kerAugmentationGLPullbackMulEquiv :
    kerAugmentationGL n (ArtinLocalAlg.pullback f g hg) ≃*
      kerAugmentationGLPullbackSubgroup n f g where
  toFun u :=
    ⟨(mapKerAugmentationGL (ArtinLocalAlg.pullbackFst f g hg) u,
      mapKerAugmentationGL (ArtinLocalAlg.pullbackSnd f g hg) u), by
        rw [mem_kerAugmentationGLPullbackSubgroup_iff, ← MonoidHom.comp_apply,
          ← MonoidHom.comp_apply, ← mapKerAugmentationGL_comp, ← mapKerAugmentationGL_comp,
          ArtinLocalAlg.pullback_condition]⟩
  invFun p :=
    ⟨(glPullbackMulEquiv n f g hg).symm ⟨(p.1.1.1, p.1.2.1),
        congrArg Subtype.val (p.2 : mapKerAugmentationGL f p.1.1 = _)⟩, by
      rw [mem_kerAugmentationGL_iff_map, map_augmentation_glPullbackMulEquiv_symm]; exact p.1.1.2⟩
  left_inv u := Subtype.ext ((glPullbackMulEquiv n f g hg).symm_apply_apply u.1)
  right_inv _ := Subtype.ext <| Prod.ext
    (Subtype.ext <| map_pullbackFst_glPullbackMulEquiv_symm f g hg _)
    (Subtype.ext <| map_pullbackSnd_glPullbackMulEquiv_symm f g hg _)
  map_mul' _ _ := by apply Subtype.ext; apply Prod.ext <;> simp

/-- First component of `kerAugmentationGLPullbackMulEquiv n f g hg u`. -/
@[simp, grind =] theorem kerAugmentationGLPullbackMulEquiv_apply_fst
    (u : kerAugmentationGL n (ArtinLocalAlg.pullback f g hg)) :
    (kerAugmentationGLPullbackMulEquiv n f g hg u).1.1 =
      mapKerAugmentationGL (ArtinLocalAlg.pullbackFst f g hg) u := (rfl)

/-- Second component of `kerAugmentationGLPullbackMulEquiv n f g hg u`. -/
@[simp, grind =] theorem kerAugmentationGLPullbackMulEquiv_apply_snd
    (u : kerAugmentationGL n (ArtinLocalAlg.pullback f g hg)) :
    (kerAugmentationGLPullbackMulEquiv n f g hg u).1.2 =
      mapKerAugmentationGL (ArtinLocalAlg.pullbackSnd f g hg) u := (rfl)

/-- Pushing `(kerAugmentationGLPullbackMulEquiv n f g hg).symm p` along `pullbackFst` recovers
`p.1.1`. -/
@[simp] theorem mapKerAugmentationGL_pullbackFst_symm
    (p : kerAugmentationGLPullbackSubgroup n f g) :
    mapKerAugmentationGL (ArtinLocalAlg.pullbackFst f g hg)
      ((kerAugmentationGLPullbackMulEquiv n f g hg).symm p) = p.1.1 :=
  congrArg (fun q ↦ q.1.1) ((kerAugmentationGLPullbackMulEquiv n f g hg).apply_symm_apply p)

/-- Pushing `(kerAugmentationGLPullbackMulEquiv n f g hg).symm p` along `pullbackSnd` recovers
`p.1.2`. -/
@[simp] theorem mapKerAugmentationGL_pullbackSnd_symm
    (p : kerAugmentationGLPullbackSubgroup n f g) :
    mapKerAugmentationGL (ArtinLocalAlg.pullbackSnd f g hg)
      ((kerAugmentationGLPullbackMulEquiv n f g hg).symm p) = p.1.2 :=
  congrArg (fun q ↦ q.1.2) ((kerAugmentationGLPullbackMulEquiv n f g hg).apply_symm_apply p)
end PullbackEquiv
end CongruenceKernel

/-! ### Framed liftings, strict equivalence, and Mazur's deformation functors -/

section FramedAndDeformations
variable {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
  {G : Type uG} [Monoid G] {n : Type*} [DecidableEq n] [Fintype n]
/-- A framed Galois lifting of `ρ₀ : G →* GL_n(k)` to `A : ArtinLocalAlg Λ k`. -/
@[ext] structure FramedLift (ρ₀ : G →* Matrix.GeneralLinearGroup n k) (A : ArtinLocalAlg Λ k) where
  /-- The underlying monoid homomorphism `G →* GL_n(A)`. -/
  hom : G →* Matrix.GeneralLinearGroup n A.obj.left
  /-- Entrywise application of the augmentation recovers `ρ₀` on every element of `G`. -/
  augmentation_map : ∀ g : G, Matrix.GeneralLinearGroup.map A.augmentation.toRingHom (hom g) = ρ₀ g

section ImplicitRep
variable {ρ₀ : G →* Matrix.GeneralLinearGroup n k} {A B C : ArtinLocalAlg Λ k}

/-- Pushing `ρ.hom g` forward along `GL_n(A.augmentation)` recovers `ρ₀ g`. -/
@[simp, grind =] theorem FramedLift.map_augmentation_hom (ρ : FramedLift ρ₀ A) (g : G) :
    Matrix.GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) (ρ.hom g) = ρ₀ g :=
  ρ.augmentation_map g

/-- Applying `A.augmentation` entrywise to `ρ.hom g` recovers the `(i, j)` entry of `ρ₀ g`. -/
@[simp] theorem FramedLift.augmentation_hom_apply (ρ : FramedLift ρ₀ A) (g : G) (i j : n) :
    A.augmentation ((ρ.hom g : Matrix n n A.obj.left) i j) = (ρ₀ g : Matrix n n k) i j :=
  congrArg (fun M : Matrix.GeneralLinearGroup n k ↦ (M : Matrix n n k) i j) (ρ.augmentation_map g)

/-- Pushforward of a framed lifting along `f : A ⟶ B` in `ArtinLocalAlg Λ k`. -/
def FramedLift.map (f : A ⟶ B) (ρ : FramedLift ρ₀ A) : FramedLift ρ₀ B where
  hom := (Matrix.GeneralLinearGroup.map f.hom.left.hom.toRingHom).comp ρ.hom
  augmentation_map g := by
    rw [MonoidHom.comp_apply, ← Matrix.GeneralLinearGroup.map_comp_apply,
      ← Matrix.GeneralLinearGroup.map_comp]
    have hcomp : B.augmentation.toRingHom.comp f.hom.left.hom.toRingHom =
        A.augmentation.toRingHom := congrArg AlgHom.toRingHom (ArtinLocalAlg.augmentation_comp f)
    rw [hcomp, ρ.augmentation_map]

/-- Definitional unfolding of `(FramedLift.map f ρ).hom`. -/
theorem FramedLift.map_def (f : A ⟶ B) (ρ : FramedLift ρ₀ A) :
    (FramedLift.map f ρ).hom =
      (Matrix.GeneralLinearGroup.map f.hom.left.hom.toRingHom).comp ρ.hom := (rfl)

/-- Evaluating `(FramedLift.map f ρ).hom` at `g` applies `Matrix.GeneralLinearGroup.map` to
`ρ.hom g`. -/
@[simp, grind =] theorem FramedLift.map_hom_apply (f : A ⟶ B) (ρ : FramedLift ρ₀ A) (g : G) :
    (FramedLift.map f ρ).hom g =
      Matrix.GeneralLinearGroup.map f.hom.left.hom.toRingHom (ρ.hom g) := (rfl)

/-- Pushing a framed lifting forward along the identity morphism fixes it. -/
@[simp] theorem FramedLift.map_id (ρ : FramedLift ρ₀ A) : FramedLift.map (𝟙 A) ρ = ρ := by
  apply FramedLift.ext; ext g i j; rfl

/-- Pushing a framed lifting forward respects composition in `ArtinLocalAlg Λ k`. -/
@[simp] theorem FramedLift.map_comp (f : A ⟶ B) (f' : B ⟶ C) (ρ : FramedLift ρ₀ A) :
    FramedLift.map (f ≫ f') ρ = FramedLift.map f' (FramedLift.map f ρ) := by
  apply FramedLift.ext; ext g i j; rfl
end ImplicitRep

/-- Mazur's covariant framed deformation functor `Lift_{ρ₀} : ArtinLocalAlg Λ k ⥤ Type _`. -/
@[expose] def framedDeformationFunctor (ρ₀ : G →* Matrix.GeneralLinearGroup n k) :
    ArtinLocalAlg Λ k ⥤ Type _ :=
  { obj := fun A ↦ FramedLift ρ₀ A, map := fun f ↦ TypeCat.ofHom (FramedLift.map f),
    map_id := fun _ ↦ by ext; simp, map_comp := fun _ _ ↦ by ext; simp }

/-- On objects, `framedDeformationFunctor ρ₀` evaluates at `A` to `FramedLift ρ₀ A`. -/
@[simp, grind =] theorem framedDeformationFunctor_obj (ρ₀ : G →* Matrix.GeneralLinearGroup n k)
    (A : ArtinLocalAlg Λ k) : (framedDeformationFunctor ρ₀).obj A = FramedLift ρ₀ A := (rfl)

/-- Evaluating `(framedDeformationFunctor ρ₀).map f` on `ρ` equals `FramedLift.map f ρ`. -/
@[simp, grind =] theorem framedDeformationFunctor_map_apply
    (ρ₀ : G →* Matrix.GeneralLinearGroup n k) {A B : ArtinLocalAlg Λ k} (f : A ⟶ B)
    (ρ : FramedLift ρ₀ A) : (framedDeformationFunctor ρ₀).map f ρ = FramedLift.map f ρ := (rfl)

/-- Conjugation action `(u • ρ)(g) = u ρ(g) u⁻¹` of `kerAugmentationGL n A` on `FramedLift ρ₀ A`. -/
instance instMulActionKerAugmentationGLFramedLift (ρ₀ : G →* Matrix.GeneralLinearGroup n k)
    (A : ArtinLocalAlg Λ k) : MulAction (kerAugmentationGL n A) (FramedLift ρ₀ A) where
  smul u ρ :=
    { hom := { toFun := fun g ↦ u.1 * ρ.hom g * u.1⁻¹, map_one' := by simp,
               map_mul' := fun _ _ ↦ by simp [mul_assoc] }
      augmentation_map g := by
        change Matrix.GeneralLinearGroup.map A.augmentation.toRingHom
          (u.1 * ρ.hom g * u.1⁻¹) = ρ₀ g
        rw [map_mul, map_mul, map_inv, u.2, ρ.augmentation_map g]; simp }
  one_smul ρ := FramedLift.ext <| MonoidHom.ext fun g ↦ by
    change (1 : kerAugmentationGL n A).1 * ρ.hom g * (1 : kerAugmentationGL n A).1⁻¹ = ρ.hom g; simp
  mul_smul u v ρ := FramedLift.ext <| MonoidHom.ext fun g ↦ by
    change (u * v).1 * ρ.hom g * (u * v).1⁻¹ = u.1 * (v.1 * ρ.hom g * v.1⁻¹) * u.1⁻¹
    simp [mul_assoc]

section StrictEquivalence
variable {ρ₀ : G →* Matrix.GeneralLinearGroup n k} {A B : ArtinLocalAlg Λ k}

/-- Evaluating `(u • ρ).hom` at `g` conjugates `ρ.hom g` by `u.1`. -/
@[simp, grind =] theorem FramedLift.smul_hom_apply (u : kerAugmentationGL n A)
    (ρ : FramedLift ρ₀ A) (g : G) : (u • ρ).hom g = u.1 * ρ.hom g * u.1⁻¹ := (rfl)

/-- Pushforward along `f : A ⟶ B` is equivariant with respect to `mapKerAugmentationGL f`. -/
@[simp, grind =] theorem FramedLift.map_smul (f : A ⟶ B) (u : kerAugmentationGL n A)
    (ρ : FramedLift ρ₀ A) :
    FramedLift.map f (u • ρ) = mapKerAugmentationGL f u • FramedLift.map f ρ := by
  apply FramedLift.ext; apply MonoidHom.ext; intro g; simp

/-- Scalar congruence elements `(1 + m) I_n` act trivially on every framed lifting. -/
@[simp] theorem FramedLift.scalarOneAddMaximal_smul (m : A.obj.left)
    (hm : m ∈ maximalIdeal A.obj.left) (ρ : FramedLift ρ₀ A) :
    scalarOneAddMaximal (n := n) A m hm • ρ = ρ := by
  apply FramedLift.ext; apply MonoidHom.ext; intro g
  rw [FramedLift.smul_hom_apply, scalarOneAddMaximal_comm, mul_inv_cancel_right]

/-- Strict equivalence of framed liftings under conjugation by `kerAugmentationGL n A`. -/
def AreStrictlyEquivalent (ρ₁ ρ₂ : FramedLift ρ₀ A) : Prop :=
  ∃ u : kerAugmentationGL n A, u • ρ₁ = ρ₂

/-- Unfolding characterization of `GaloisDeformation.AreStrictlyEquivalent`. -/
@[simp, grind =] theorem areStrictlyEquivalent_iff {ρ₁ ρ₂ : FramedLift ρ₀ A} :
    AreStrictlyEquivalent ρ₁ ρ₂ ↔ ∃ u : kerAugmentationGL n A, u • ρ₁ = ρ₂ := Iff.rfl

/-- Strict equivalence of framed liftings is reflexive. -/
theorem AreStrictlyEquivalent.refl (ρ : FramedLift ρ₀ A) : AreStrictlyEquivalent ρ ρ :=
  ⟨1, one_smul _ ρ⟩

/-- Strict equivalence of framed liftings is symmetric. -/
theorem AreStrictlyEquivalent.symm {ρ₁ ρ₂ : FramedLift ρ₀ A} (h : AreStrictlyEquivalent ρ₁ ρ₂) :
    AreStrictlyEquivalent ρ₂ ρ₁ := let ⟨u, hu⟩ := h; ⟨u⁻¹, by rw [← hu, inv_smul_smul]⟩

/-- Strict equivalence of framed liftings is transitive. -/
theorem AreStrictlyEquivalent.trans {ρ₁ ρ₂ ρ₃ : FramedLift ρ₀ A}
    (h₁₂ : AreStrictlyEquivalent ρ₁ ρ₂) (h₂₃ : AreStrictlyEquivalent ρ₂ ρ₃) :
    AreStrictlyEquivalent ρ₁ ρ₃ :=
  let ⟨u, hu⟩ := h₁₂; let ⟨v, hv⟩ := h₂₃; ⟨v * u, by rw [mul_smul, hu, hv]⟩

/-- Morphisms in `ArtinLocalAlg Λ k` preserve strict equivalence of framed liftings. -/
theorem AreStrictlyEquivalent.map (f : A ⟶ B) {ρ₁ ρ₂ : FramedLift ρ₀ A}
    (h : AreStrictlyEquivalent ρ₁ ρ₂) :
    AreStrictlyEquivalent (FramedLift.map f ρ₁) (FramedLift.map f ρ₂) :=
  let ⟨u, hu⟩ := h; ⟨mapKerAugmentationGL f u, by rw [← hu, FramedLift.map_smul]⟩
end StrictEquivalence

/-- Strict equivalence of framed liftings forms a `Setoid` on `FramedLift ρ₀ A`. -/
def strictEquivSetoid (ρ₀ : G →* Matrix.GeneralLinearGroup n k) (A : ArtinLocalAlg Λ k) :
    Setoid (FramedLift ρ₀ A) :=
  { r := AreStrictlyEquivalent
    iseqv := ⟨AreStrictlyEquivalent.refl, AreStrictlyEquivalent.symm, AreStrictlyEquivalent.trans⟩ }

/-- The underlying relation of `strictEquivSetoid ρ₀ A` is `AreStrictlyEquivalent`. -/
@[simp] theorem strictEquivSetoid_rel {ρ₀ : G →* Matrix.GeneralLinearGroup n k}
    {A : ArtinLocalAlg Λ k} {ρ₁ ρ₂ : FramedLift ρ₀ A} :
    strictEquivSetoid ρ₀ A ρ₁ ρ₂ ↔ AreStrictlyEquivalent ρ₁ ρ₂ := Iff.rfl

/-- Deformations `Def_{ρ₀}(A)`: framed liftings modulo strict equivalence. -/
@[expose] def Deformation (ρ₀ : G →* Matrix.GeneralLinearGroup n k) (A : ArtinLocalAlg Λ k) :
    Type _ := Quotient (strictEquivSetoid ρ₀ A)

section DeformationAPI
variable {ρ₀ : G →* Matrix.GeneralLinearGroup n k} {A B C : ArtinLocalAlg Λ k}

/-- The strict equivalence class of a framed lifting in `Deformation ρ₀ A`. -/
def Deformation.mk (ρ : FramedLift ρ₀ A) : Deformation ρ₀ A :=
  Quotient.mk (strictEquivSetoid ρ₀ A) ρ

/-- Definitional unfolding of `Deformation.mk`. -/
theorem Deformation.mk_def (ρ : FramedLift ρ₀ A) :
    Deformation.mk ρ = Quotient.mk (strictEquivSetoid ρ₀ A) ρ := (rfl)

/-- Every deformation is represented by a framed lifting. -/
theorem Deformation.mk_surjective :
    Function.Surjective (Deformation.mk (ρ₀ := ρ₀) (A := A)) := Quotient.mk_surjective

/-- Quotient induction principle for `Deformation ρ₀ A`. -/
@[elab_as_elim] theorem Deformation.ind {motive : Deformation ρ₀ A → Prop}
    (mk : ∀ ρ : FramedLift ρ₀ A, motive (Deformation.mk ρ)) (x : Deformation ρ₀ A) :
    motive x := Quotient.ind mk x

/-- Two framed liftings define the same deformation iff they are strictly equivalent. -/
@[simp, grind =] theorem Deformation.mk_eq_mk_iff {ρ₁ ρ₂ : FramedLift ρ₀ A} :
    Deformation.mk ρ₁ = Deformation.mk ρ₂ ↔ AreStrictlyEquivalent ρ₁ ρ₂ := Quotient.eq

/-- Conjugating a framed lifting by `kerAugmentationGL n A` preserves its deformation class. -/
@[simp, grind =] theorem Deformation.mk_smul (u : kerAugmentationGL n A) (ρ : FramedLift ρ₀ A) :
    Deformation.mk (u • ρ) = Deformation.mk ρ :=
  Deformation.mk_eq_mk_iff.mpr ⟨u⁻¹, inv_smul_smul u ρ⟩

/-- Functorial pushforward of deformations along `f : A ⟶ B` in `ArtinLocalAlg Λ k`. -/
def Deformation.map (f : A ⟶ B) : Deformation ρ₀ A → Deformation ρ₀ B :=
  Quotient.map (FramedLift.map f) fun _ _ h ↦ h.map f

/-- Pushing the class `Deformation.mk ρ` along `f` equals `Deformation.mk (FramedLift.map f ρ)`. -/
@[simp, grind =] theorem Deformation.map_mk (f : A ⟶ B) (ρ : FramedLift ρ₀ A) :
    Deformation.map f (Deformation.mk ρ) = Deformation.mk (FramedLift.map f ρ) := (rfl)

/-- Pushing a deformation forward along the identity morphism fixes it. -/
@[simp] theorem Deformation.map_id (x : Deformation ρ₀ A) : Deformation.map (𝟙 A) x = x := by
  obtain ⟨ρ, rfl⟩ := Deformation.mk_surjective x; simp

/-- Pushing a deformation forward respects composition in `ArtinLocalAlg Λ k`. -/
@[simp] theorem Deformation.map_comp (f : A ⟶ B) (f' : B ⟶ C) (x : Deformation ρ₀ A) :
    Deformation.map (f ≫ f') x = Deformation.map f' (Deformation.map f x) := by
  obtain ⟨ρ, rfl⟩ := Deformation.mk_surjective x; simp
end DeformationAPI

/-- Mazur's covariant unframed deformation functor `Def_{ρ₀} : ArtinLocalAlg Λ k ⥤ Type _`. -/
@[expose] def deformationFunctor (ρ₀ : G →* Matrix.GeneralLinearGroup n k) :
    ArtinLocalAlg Λ k ⥤ Type _ :=
  { obj := fun A ↦ Deformation ρ₀ A, map := fun f ↦ TypeCat.ofHom (Deformation.map f),
    map_id := fun _ ↦ by ext; simp, map_comp := fun _ _ ↦ by ext; simp }

/-- On objects, `deformationFunctor ρ₀` evaluates at `A` to `Deformation ρ₀ A`. -/
@[simp, grind =] theorem deformationFunctor_obj (ρ₀ : G →* Matrix.GeneralLinearGroup n k)
    (A : ArtinLocalAlg Λ k) : (deformationFunctor ρ₀).obj A = Deformation ρ₀ A := (rfl)

/-- Evaluating `(deformationFunctor ρ₀).map f` on `x` equals `Deformation.map f x`. -/
@[simp, grind =] theorem deformationFunctor_map_apply (ρ₀ : G →* Matrix.GeneralLinearGroup n k)
    {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) (x : Deformation ρ₀ A) :
    (deformationFunctor ρ₀).map f x = Deformation.map f x := (rfl)

/-- Quotient natural transformation `Lift_{ρ₀} ⟶ Def_{ρ₀}`. -/
def toDeformationNatTrans (ρ₀ : G →* Matrix.GeneralLinearGroup n k) :
    framedDeformationFunctor (Λ := Λ) ρ₀ ⟶ deformationFunctor (Λ := Λ) ρ₀ :=
  { app := fun _ ↦ TypeCat.ofHom Deformation.mk }

/-- Evaluating `toDeformationNatTrans ρ₀` at `A` sends `ρ` to `Deformation.mk ρ`. -/
@[simp, grind =] theorem toDeformationNatTrans_app_apply (ρ₀ : G →* Matrix.GeneralLinearGroup n k)
    (A : ArtinLocalAlg Λ k) (ρ : FramedLift ρ₀ A) :
    (toDeformationNatTrans (Λ := Λ) ρ₀).app A ρ = Deformation.mk ρ := (rfl)

/-- Every component of `toDeformationNatTrans ρ₀` is surjective. -/
theorem toDeformationNatTrans_app_surjective (ρ₀ : G →* Matrix.GeneralLinearGroup n k)
    (A : ArtinLocalAlg Λ k) :
    Function.Surjective ((toDeformationNatTrans (Λ := Λ) ρ₀).app A) := Deformation.mk_surjective

section Restriction
variable {H : Type uG} [Monoid H] {A B : ArtinLocalAlg Λ k}

/-- Restriction of a framed lifting along `ι : H →* G`. -/
def FramedLift.restrict {ρ₀ : G →* Matrix.GeneralLinearGroup n k} (ι : H →* G)
    (ρ : FramedLift ρ₀ A) : FramedLift (ρ₀.comp ι) A :=
  ⟨ρ.hom.comp ι, fun h ↦ ρ.augmentation_map (ι h)⟩

/-- Definitional unfolding of `(FramedLift.restrict ι ρ).hom`. -/
theorem FramedLift.restrict_def {ρ₀ : G →* Matrix.GeneralLinearGroup n k} (ι : H →* G)
    (ρ : FramedLift ρ₀ A) : (FramedLift.restrict ι ρ).hom = ρ.hom.comp ι := (rfl)

/-- Evaluating `(FramedLift.restrict ι ρ).hom` at `h : H` returns `ρ.hom (ι h)`. -/
@[simp, grind =] theorem FramedLift.restrict_hom_apply {ρ₀ : G →* Matrix.GeneralLinearGroup n k}
    (ι : H →* G) (ρ : FramedLift ρ₀ A) (h : H) :
    (FramedLift.restrict ι ρ).hom h = ρ.hom (ι h) := (rfl)

/-- Pushforward along `f : A ⟶ B` commutes with restriction along `ι : H →* G` on framed
liftings. -/
@[simp] theorem FramedLift.map_restrict {ρ₀ : G →* Matrix.GeneralLinearGroup n k} (f : A ⟶ B)
    (ι : H →* G) (ρ : FramedLift ρ₀ A) :
    FramedLift.map f (FramedLift.restrict ι ρ) = FramedLift.restrict ι (FramedLift.map f ρ) := (rfl)

/-- Restriction along `ι : H →* G` is equivariant for the `kerAugmentationGL n A` conjugation
action. -/
@[simp] theorem FramedLift.restrict_smul {ρ₀ : G →* Matrix.GeneralLinearGroup n k} (ι : H →* G)
    (u : kerAugmentationGL n A) (ρ : FramedLift ρ₀ A) :
    FramedLift.restrict ι (u • ρ) = u • FramedLift.restrict ι ρ := (rfl)

/-- Restriction of a deformation along `ι : H →* G`. -/
def Deformation.restrict {ρ₀ : G →* Matrix.GeneralLinearGroup n k} (ι : H →* G) :
    Deformation ρ₀ A → Deformation (ρ₀.comp ι) A :=
  Quotient.map (FramedLift.restrict ι) fun _ _ ⟨u, hu⟩ ↦ ⟨u, by rw [← hu, FramedLift.restrict_smul]⟩

/-- Restricting `Deformation.mk ρ` along `ι` equals `Deformation.mk (FramedLift.restrict ι ρ)`. -/
@[simp, grind =] theorem Deformation.restrict_mk {ρ₀ : G →* Matrix.GeneralLinearGroup n k}
    (ι : H →* G) (ρ : FramedLift ρ₀ A) :
    Deformation.restrict ι (Deformation.mk ρ) = Deformation.mk (FramedLift.restrict ι ρ) := (rfl)

/-- Pushforward along `f : A ⟶ B` commutes with restriction along `ι : H →* G` on
deformations. -/
@[simp] theorem Deformation.map_restrict {ρ₀ : G →* Matrix.GeneralLinearGroup n k} (f : A ⟶ B)
    (ι : H →* G) (x : Deformation ρ₀ A) :
    Deformation.map f (Deformation.restrict ι x) = Deformation.restrict ι (Deformation.map f x) :=
  by obtain ⟨ρ, rfl⟩ := Deformation.mk_surjective x; simp

/-- Natural transformation restricting framed liftings along `ι : H →* G`. -/
def restrictFramedNatTrans (ρ₀ : G →* Matrix.GeneralLinearGroup n k) (ι : H →* G) :
    framedDeformationFunctor (Λ := Λ) ρ₀ ⟶ framedDeformationFunctor (Λ := Λ) (ρ₀.comp ι) :=
  { app := fun _ ↦ TypeCat.ofHom (FramedLift.restrict ι)
    naturality := fun _ _ f ↦ by ext x; exact (FramedLift.map_restrict f ι x).symm }

/-- Evaluating `restrictFramedNatTrans ρ₀ ι` at `A` applies `FramedLift.restrict ι`. -/
@[simp, grind =] theorem restrictFramedNatTrans_app_apply (ρ₀ : G →* Matrix.GeneralLinearGroup n k)
    (ι : H →* G) (A : ArtinLocalAlg Λ k) (ρ : FramedLift ρ₀ A) :
    (restrictFramedNatTrans (Λ := Λ) ρ₀ ι).app A ρ = FramedLift.restrict ι ρ := (rfl)

/-- Natural transformation restricting deformations along `ι : H →* G`. -/
def restrictDeformationNatTrans (ρ₀ : G →* Matrix.GeneralLinearGroup n k) (ι : H →* G) :
    deformationFunctor (Λ := Λ) ρ₀ ⟶ deformationFunctor (Λ := Λ) (ρ₀.comp ι) :=
  { app := fun _ ↦ TypeCat.ofHom (Deformation.restrict ι)
    naturality := fun _ _ f ↦ by ext x; exact (Deformation.map_restrict f ι x).symm }

/-- Evaluating `restrictDeformationNatTrans ρ₀ ι` at `A` applies `Deformation.restrict ι`. -/
@[simp, grind =] theorem restrictDeformationNatTrans_app_apply
    (ρ₀ : G →* Matrix.GeneralLinearGroup n k) (ι : H →* G) (A : ArtinLocalAlg Λ k)
    (x : Deformation ρ₀ A) :
    (restrictDeformationNatTrans (Λ := Λ) ρ₀ ι).app A x = Deformation.restrict ι x := (rfl)

/-- Quotienting by strict equivalence commutes with restriction along `ι : H →* G` as natural
transformations. -/
@[simp] theorem toDeformationNatTrans_comp_restrictDeformationNatTrans
    (ρ₀ : G →* Matrix.GeneralLinearGroup n k) (ι : H →* G) :
    toDeformationNatTrans (Λ := Λ) ρ₀ ≫ restrictDeformationNatTrans (Λ := Λ) ρ₀ ι =
      restrictFramedNatTrans (Λ := Λ) ρ₀ ι ≫ toDeformationNatTrans (Λ := Λ) (ρ₀.comp ι) := by
  ext; rfl
end Restriction
end FramedAndDeformations

/-! ### Unconditional residue singletons and fiber-product theorems -/

section UnconditionalFiberProducts
variable {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
  {G : Type uG} [Monoid G] {n : Type*} [DecidableEq n] [Fintype n]
  (ρ₀ : G →* Matrix.GeneralLinearGroup n k)

/-- The canonical framed lifting of `ρ₀` over `residue Λ k`. -/
def residueFramedLift : FramedLift ρ₀ (ArtinLocalAlg.residue Λ k) :=
  ⟨ρ₀, fun _ ↦ by rw [ArtinLocalAlg.augmentation_residue]; rfl⟩

/-- Definitional unfolding of `(residueFramedLift ρ₀).hom`. -/
theorem residueFramedLift_def : (residueFramedLift (Λ := Λ) ρ₀).hom = ρ₀ := (rfl)

/-- Evaluating `(residueFramedLift ρ₀).hom` at `g` returns `ρ₀ g`. -/
@[simp, grind =] theorem residueFramedLift_hom_apply (g : G) :
    (residueFramedLift (Λ := Λ) ρ₀).hom g = ρ₀ g := (rfl)

/-- `FramedLift ρ₀ (residue Λ k)` is nonempty. -/
instance instNonemptyResidueFramedLift :
    Nonempty (FramedLift ρ₀ (ArtinLocalAlg.residue Λ k)) := ⟨residueFramedLift ρ₀⟩

/-- `FramedLift ρ₀ (residue Λ k)` has at most one element. -/
instance instSubsingletonResidueFramedLift :
    Subsingleton (FramedLift ρ₀ (ArtinLocalAlg.residue Λ k)) := ⟨fun ρ₁ ρ₂ ↦
  FramedLift.ext <| MonoidHom.ext fun g ↦ by
    have h₁ := ρ₁.augmentation_map g; have h₂ := ρ₂.augmentation_map g
    rw [ArtinLocalAlg.augmentation_residue] at h₁ h₂; exact h₁.trans h₂.symm⟩

/-- `residueFramedLift ρ₀` is the unique element of `FramedLift ρ₀ (residue Λ k)`. -/
instance instUniqueResidueFramedLift : Unique (FramedLift ρ₀ (ArtinLocalAlg.residue Λ k)) :=
  ⟨⟨residueFramedLift ρ₀⟩, fun _ ↦ Subsingleton.elim _ _⟩

/-- Every framed lifting over `residue Λ k` equals `residueFramedLift ρ₀`. -/
theorem eq_residueFramedLift {ρ₀ : G →* Matrix.GeneralLinearGroup n k}
    (ρ : FramedLift ρ₀ (ArtinLocalAlg.residue Λ k)) : ρ = residueFramedLift ρ₀ :=
  Subsingleton.elim _ _

/-- Pushing any framed lifting forward along `ArtinLocalAlg.toResidue A` gives
`residueFramedLift ρ₀`. -/
@[simp] theorem FramedLift.map_toResidue {ρ₀ : G →* Matrix.GeneralLinearGroup n k}
    {A : ArtinLocalAlg Λ k} (ρ : FramedLift ρ₀ A) :
    FramedLift.map (ArtinLocalAlg.toResidue A) ρ = residueFramedLift ρ₀ := eq_residueFramedLift _

/-- The canonical deformation of `ρ₀` over `residue Λ k`. -/
def residueDeformation : Deformation ρ₀ (ArtinLocalAlg.residue Λ k) :=
  Deformation.mk (residueFramedLift ρ₀)

/-- Definitional unfolding of `residueDeformation ρ₀`. -/
theorem residueDeformation_def :
    residueDeformation (Λ := Λ) ρ₀ = Deformation.mk (residueFramedLift ρ₀) := (rfl)

/-- `Deformation ρ₀ (residue Λ k)` is nonempty. -/
instance instNonemptyResidueDeformation :
    Nonempty (Deformation ρ₀ (ArtinLocalAlg.residue Λ k)) := ⟨residueDeformation ρ₀⟩

/-- `Deformation ρ₀ (residue Λ k)` has at most one element. -/
instance instSubsingletonResidueDeformation :
    Subsingleton (Deformation ρ₀ (ArtinLocalAlg.residue Λ k)) := ⟨fun x₁ x₂ ↦ by
  obtain ⟨ρ₁, rfl⟩ := Deformation.mk_surjective x₁; obtain ⟨ρ₂, rfl⟩ := Deformation.mk_surjective x₂
  rw [Subsingleton.elim ρ₁ ρ₂]⟩

/-- `residueDeformation ρ₀` is the unique element of `Deformation ρ₀ (residue Λ k)`. -/
instance instUniqueResidueDeformation : Unique (Deformation ρ₀ (ArtinLocalAlg.residue Λ k)) :=
  ⟨⟨residueDeformation ρ₀⟩, fun _ ↦ Subsingleton.elim _ _⟩

/-- Every deformation over `residue Λ k` equals `residueDeformation ρ₀`. -/
theorem eq_residueDeformation {ρ₀ : G →* Matrix.GeneralLinearGroup n k}
    (x : Deformation ρ₀ (ArtinLocalAlg.residue Λ k)) : x = residueDeformation ρ₀ :=
  Subsingleton.elim _ _

/-- Pushing any deformation forward along `ArtinLocalAlg.toResidue A` gives
`residueDeformation ρ₀`. -/
@[simp] theorem Deformation.map_toResidue {ρ₀ : G →* Matrix.GeneralLinearGroup n k}
    {A : ArtinLocalAlg Λ k} (x : Deformation ρ₀ A) :
    Deformation.map (ArtinLocalAlg.toResidue A) x = residueDeformation ρ₀ := eq_residueDeformation _

section ComparisonMaps
variable {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
  (hg : Function.Surjective g.hom.left.hom)

/-- The Schlessinger fiber-product comparison map on `FramedLift ρ₀`. -/
@[expose] def framedPullbackComparison (z : FramedLift ρ₀ (ArtinLocalAlg.pullback f g hg)) :
    { p : FramedLift ρ₀ A' × FramedLift ρ₀ A'' // FramedLift.map f p.1 = FramedLift.map g p.2 } :=
  ⟨(FramedLift.map (ArtinLocalAlg.pullbackFst f g hg) z,
    FramedLift.map (ArtinLocalAlg.pullbackSnd f g hg) z), by
      rw [← FramedLift.map_comp, ← FramedLift.map_comp, ArtinLocalAlg.pullback_condition]⟩

/-- Definitional unfolding of the pair underlying `framedPullbackComparison ρ₀ f g hg z`. -/
theorem framedPullbackComparison_def (z : FramedLift ρ₀ (ArtinLocalAlg.pullback f g hg)) :
    (framedPullbackComparison ρ₀ f g hg z).1 =
      (FramedLift.map (ArtinLocalAlg.pullbackFst f g hg) z,
        FramedLift.map (ArtinLocalAlg.pullbackSnd f g hg) z) := (rfl)

/-- First component of `framedPullbackComparison ρ₀ f g hg z`. -/
@[simp, grind =] theorem framedPullbackComparison_fst
    (z : FramedLift ρ₀ (ArtinLocalAlg.pullback f g hg)) :
    (framedPullbackComparison ρ₀ f g hg z).1.1 =
      FramedLift.map (ArtinLocalAlg.pullbackFst f g hg) z := (rfl)

/-- Second component of `framedPullbackComparison ρ₀ f g hg z`. -/
@[simp, grind =] theorem framedPullbackComparison_snd
    (z : FramedLift ρ₀ (ArtinLocalAlg.pullback f g hg)) :
    (framedPullbackComparison ρ₀ f g hg z).1.2 =
      FramedLift.map (ArtinLocalAlg.pullbackSnd f g hg) z := (rfl)

/-- Equivalence between framed liftings over `A' ×_A A''` and compatible pairs. -/
def framedPullbackEquiv :
    FramedLift ρ₀ (ArtinLocalAlg.pullback f g hg) ≃
      { p : FramedLift ρ₀ A' × FramedLift ρ₀ A'' //
        FramedLift.map f p.1 = FramedLift.map g p.2 } where
  toFun := framedPullbackComparison ρ₀ f g hg
  invFun p :=
    { hom := (glPullbackMulEquiv n f g hg).symm.toMonoidHom.comp
        ((p.1.1.hom.prod p.1.2.hom).codRestrict (glPullbackSubgroup n f g) fun γ ↦
          congrArg (fun ρ : FramedLift ρ₀ A ↦ ρ.hom γ) p.2)
      augmentation_map γ := by
        rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          map_augmentation_glPullbackMulEquiv_symm]; exact p.1.1.augmentation_map γ }
  left_inv z := FramedLift.ext <| MonoidHom.ext fun γ ↦
    (glPullbackMulEquiv n f g hg).symm_apply_apply (z.hom γ)
  right_inv _ := Subtype.ext <| Prod.ext
    (FramedLift.ext <| MonoidHom.ext fun _ ↦ map_pullbackFst_glPullbackMulEquiv_symm f g hg _)
    (FramedLift.ext <| MonoidHom.ext fun _ ↦ map_pullbackSnd_glPullbackMulEquiv_symm f g hg _)

/-- Applying `framedPullbackEquiv` agrees with `framedPullbackComparison`. -/
@[simp] theorem framedPullbackEquiv_apply (z : FramedLift ρ₀ (ArtinLocalAlg.pullback f g hg)) :
    framedPullbackEquiv ρ₀ f g hg z = framedPullbackComparison ρ₀ f g hg z := (rfl)

/-- Pushing `(framedPullbackEquiv ρ₀ f g hg).symm p` along `pullbackFst` recovers `p.1.1`. -/
@[simp] theorem framedPullbackEquiv_symm_fst
    (p : { p : FramedLift ρ₀ A' × FramedLift ρ₀ A'' //
      FramedLift.map f p.1 = FramedLift.map g p.2 }) :
    FramedLift.map (ArtinLocalAlg.pullbackFst f g hg) ((framedPullbackEquiv ρ₀ f g hg).symm p) =
      p.1.1 := congrArg (fun q ↦ q.1.1) ((framedPullbackEquiv ρ₀ f g hg).apply_symm_apply p)

/-- Pushing `(framedPullbackEquiv ρ₀ f g hg).symm p` along `pullbackSnd` recovers `p.1.2`. -/
@[simp] theorem framedPullbackEquiv_symm_snd
    (p : { p : FramedLift ρ₀ A' × FramedLift ρ₀ A'' //
      FramedLift.map f p.1 = FramedLift.map g p.2 }) :
    FramedLift.map (ArtinLocalAlg.pullbackSnd f g hg) ((framedPullbackEquiv ρ₀ f g hg).symm p) =
      p.1.2 := congrArg (fun q ↦ q.1.2) ((framedPullbackEquiv ρ₀ f g hg).apply_symm_apply p)

/-- Strong surjective pullback property for `FramedLift ρ₀`. -/
theorem framedPullbackBijective : Function.Bijective (framedPullbackComparison ρ₀ f g hg) :=
  (framedPullbackEquiv ρ₀ f g hg).bijective

/-- The Schlessinger fiber-product comparison map on `Deformation ρ₀`. -/
@[expose] def deformationPullbackComparison (x : Deformation ρ₀ (ArtinLocalAlg.pullback f g hg)) :
    { p : Deformation ρ₀ A' × Deformation ρ₀ A'' //
      Deformation.map f p.1 = Deformation.map g p.2 } :=
  ⟨(Deformation.map (ArtinLocalAlg.pullbackFst f g hg) x,
    Deformation.map (ArtinLocalAlg.pullbackSnd f g hg) x), by
      rw [← Deformation.map_comp, ← Deformation.map_comp, ArtinLocalAlg.pullback_condition]⟩

/-- Definitional unfolding of the pair underlying `deformationPullbackComparison ρ₀ f g hg x`. -/
theorem deformationPullbackComparison_def (x : Deformation ρ₀ (ArtinLocalAlg.pullback f g hg)) :
    (deformationPullbackComparison ρ₀ f g hg x).1 =
      (Deformation.map (ArtinLocalAlg.pullbackFst f g hg) x,
        Deformation.map (ArtinLocalAlg.pullbackSnd f g hg) x) := (rfl)

/-- First component of `deformationPullbackComparison ρ₀ f g hg x`. -/
@[simp, grind =] theorem deformationPullbackComparison_fst
    (x : Deformation ρ₀ (ArtinLocalAlg.pullback f g hg)) :
    (deformationPullbackComparison ρ₀ f g hg x).1.1 =
      Deformation.map (ArtinLocalAlg.pullbackFst f g hg) x := (rfl)

/-- Second component of `deformationPullbackComparison ρ₀ f g hg x`. -/
@[simp, grind =] theorem deformationPullbackComparison_snd
    (x : Deformation ρ₀ (ArtinLocalAlg.pullback f g hg)) :
    (deformationPullbackComparison ρ₀ f g hg x).1.2 =
      Deformation.map (ArtinLocalAlg.pullbackSnd f g hg) x := (rfl)

/-- Unconditional surjective lifting property `(H_1)` for `Deformation ρ₀`. -/
theorem deformationPullbackSurjective :
    Function.Surjective (deformationPullbackComparison ρ₀ f g hg) := by
  rintro ⟨⟨x', x''⟩, hp⟩
  obtain ⟨ρ', rfl⟩ := Deformation.mk_surjective x'
  obtain ⟨ρ'', rfl⟩ := Deformation.mk_surjective x''
  simp only [Deformation.map_mk, Deformation.mk_eq_mk_iff, areStrictlyEquivalent_iff] at hp
  obtain ⟨u, hu⟩ := hp
  obtain ⟨u'', hu''⟩ := mapKerAugmentationGL_surjective_of_surjective (n := n) g hg u⁻¹
  have hglue : FramedLift.map f ρ' = FramedLift.map g (u'' • ρ'') := by
    rw [FramedLift.map_smul, hu'', ← hu, inv_smul_smul]
  let z := (framedPullbackEquiv ρ₀ f g hg).symm ⟨(ρ', u'' • ρ''), hglue⟩
  exact ⟨Deformation.mk z, Subtype.ext (Prod.ext (by simp [z]) (by simp [z]))⟩

/-- Centralizer-lifting criterion for bijectivity of `deformationPullbackComparison`. -/
theorem deformationPullbackBijective_of_centralizer_surj
    (hsurj : ∀ (ρ'' : FramedLift ρ₀ A'') (w : kerAugmentationGL n A),
      w • FramedLift.map g ρ'' = FramedLift.map g ρ'' →
        ∃ v'' : kerAugmentationGL n A'', v'' • ρ'' = ρ'' ∧ mapKerAugmentationGL g v'' = w) :
    Function.Bijective (deformationPullbackComparison ρ₀ f g hg) := by
  refine ⟨fun x₁ x₂ hx ↦ ?_, deformationPullbackSurjective ρ₀ f g hg⟩
  obtain ⟨z₁, rfl⟩ := Deformation.mk_surjective x₁
  obtain ⟨z₂, rfl⟩ := Deformation.mk_surjective x₂
  obtain ⟨u', hu'⟩ := Deformation.mk_eq_mk_iff.mp (congrArg (fun q ↦ q.1.1) hx)
  obtain ⟨u'', hu''⟩ := Deformation.mk_eq_mk_iff.mp (congrArg (fun q ↦ q.1.2) hx)
  set ρ'₁ := FramedLift.map (ArtinLocalAlg.pullbackFst f g hg) z₁
  set ρ''₁ := FramedLift.map (ArtinLocalAlg.pullbackSnd f g hg) z₁
  have hbase₁ : FramedLift.map f ρ'₁ = FramedLift.map g ρ''₁ :=
    (framedPullbackComparison ρ₀ f g hg z₁).2
  have hbase₂ : FramedLift.map f (u' • ρ'₁) = FramedLift.map g (u'' • ρ''₁) := by
    rw [hu', hu'']; exact (framedPullbackComparison ρ₀ f g hg z₂).2
  obtain ⟨v'', hv''fix, hv''map⟩ := hsurj ρ''₁
    ((mapKerAugmentationGL f u')⁻¹ * mapKerAugmentationGL g u'')
    (by rw [mul_smul, ← FramedLift.map_smul g, ← hbase₂, FramedLift.map_smul f, hbase₁,
          inv_smul_smul])
  let u''tilde : kerAugmentationGL n A'' := u'' * v''⁻¹
  have hu''tilde : u''tilde • ρ''₁ = FramedLift.map (ArtinLocalAlg.pullbackSnd f g hg) z₂ := by
    have hv''inv : v''⁻¹ • ρ''₁ = ρ''₁ := by nth_rw 1 [← hv''fix]; exact inv_smul_smul v'' ρ''₁
    rw [mul_smul, hv''inv, hu'']
  have hcompat : mapKerAugmentationGL f u' = mapKerAugmentationGL g u''tilde := by
    rw [map_mul, map_inv, hv''map, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  let u := (kerAugmentationGLPullbackMulEquiv n f g hg).symm ⟨(u', u''tilde), hcompat⟩
  exact Deformation.mk_eq_mk_iff.mpr ⟨u, (framedPullbackBijective ρ₀ f g hg).1 <|
    Subtype.ext <| Prod.ext (by simp [u, ρ'₁, hu']) (by simp [u, ρ''₁, hu''tilde])⟩
end ComparisonMaps

/-- Over `residue Λ k`, `deformationPullbackComparison` is unconditionally bijective. -/
theorem deformationResiduePullbackBijective (A' A'' : ArtinLocalAlg Λ k) :
    Function.Bijective (deformationPullbackComparison ρ₀ (ArtinLocalAlg.toResidue A')
      (ArtinLocalAlg.toResidue A'') (ArtinLocalAlg.toResidue_surjective A'')) :=
  deformationPullbackBijective_of_centralizer_surj ρ₀
    (ArtinLocalAlg.toResidue A') (ArtinLocalAlg.toResidue A'')
    (ArtinLocalAlg.toResidue_surjective A'') fun ρ'' w _ ↦
      ⟨(1 : kerAugmentationGL n A''), one_smul _ ρ'', Subsingleton.elim
        (mapKerAugmentationGL (n := n) (ArtinLocalAlg.toResidue A'')
          (1 : kerAugmentationGL n A'')) w⟩

/-- Unconditional Schlessinger `(H_2)` bijectivity for `Deformation ρ₀` along `A' ⟶ k ← k[ε]`. -/
theorem deformationDualNumbersPullbackBijective (A' : ArtinLocalAlg Λ k) :
    Function.Bijective (deformationPullbackComparison ρ₀ (ArtinLocalAlg.toResidue A')
      (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers Λ k))
      (ArtinLocalAlg.toResidue_surjective (ArtinLocalAlg.dualNumbers Λ k))) :=
  deformationResiduePullbackBijective ρ₀ A' (ArtinLocalAlg.dualNumbers Λ k)
end UnconditionalFiberProducts
/-! ### Nontrivial witnesses for strict equivalence over dual numbers -/

section StrictEquivalenceWitnesses
private lemma eps_mem_maximalIdeal_dualNumbers (k : Type*) [Field k] :
    (DualNumber.eps : (ArtinLocalAlg.dualNumbers k k).obj.left) ∈
      maximalIdeal (ArtinLocalAlg.dualNumbers k k).obj.left :=
  (DualNumber.maximalIdeal_eq_span_singleton_eps (K := k)).symm ▸
    Ideal.mem_span_singleton_self DualNumber.eps

/-- Over any field `k`, there exist a residual representation of `Multiplicative ℤ` on `Fin 2` and
two distinct framed liftings to `dualNumbers k k` that are strictly equivalent. -/
theorem exists_areStrictlyEquivalent_and_ne (k : Type*) [Field k] :
    ∃ (ρ₀ : Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin 2) k)
      (ρ₁ ρ₂ : FramedLift ρ₀ (ArtinLocalAlg.dualNumbers k k)),
      AreStrictlyEquivalent ρ₁ ρ₂ ∧ ρ₁ ≠ ρ₂ := by
  let D := ArtinLocalAlg.dualNumbers k k
  let epsD : D.obj.left := DualNumber.eps
  let ρ₀ : Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin 2) k :=
    zpowersHom _ (Matrix.GeneralLinearGroup.swap k (0 : Fin 2) 1)
  let ρ₁ : FramedLift ρ₀ D :=
    { hom := zpowersHom _ (Matrix.GeneralLinearGroup.swap D.obj.left (0 : Fin 2) 1)
      augmentation_map γ := by
        simp [ρ₀, zpowersHom_apply, Matrix.GeneralLinearGroup.map_swap] }
  let E₀₀ : Matrix (Fin 2) (Fin 2) D.obj.left :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then epsD else 0
  let u : kerAugmentationGL (Fin 2) D := oneAddMaximal D E₀₀ fun i j ↦ by
    simp only [E₀₀, Matrix.of_apply]
    split_ifs <;> [exact eps_mem_maximalIdeal_dualNumbers k; exact Ideal.zero_mem _]
  refine ⟨ρ₀, ρ₁, u • ρ₁, ⟨u, rfl⟩, fun h ↦ ?_⟩
  have h1 : u.1 * Matrix.GeneralLinearGroup.swap D.obj.left (0 : Fin 2) 1 * u.1⁻¹ =
      Matrix.GeneralLinearGroup.swap D.obj.left (0 : Fin 2) 1 := by
    simpa only [FramedLift.smul_hom_apply, ρ₁, zpowersHom_apply, toAdd_ofAdd, zpow_one] using
      congrArg (fun ρ ↦ ρ.hom (Multiplicative.ofAdd 1)) h.symm
  have hmul : (u.1 : Matrix (Fin 2) (Fin 2) D.obj.left) * Matrix.swap D.obj.left (0 : Fin 2) 1 =
      Matrix.swap D.obj.left (0 : Fin 2) 1 * (u.1 : Matrix (Fin 2) (Fin 2) D.obj.left) := by
    simpa [Matrix.GeneralLinearGroup.val_swap] using
      congrArg Units.val (mul_inv_eq_iff_eq_mul.mp h1)
  have h01 := congrFun (congrFun hmul 0) 1
  simp only [Matrix.mul_swap_apply_right, Matrix.swap_mul_apply_left, u, val_coe_oneAddMaximal,
    E₀₀, Matrix.add_apply, Matrix.one_apply_eq, Matrix.of_apply, and_self, ↓reduceIte, one_ne_zero,
    add_zero] at h01
  exact DualNumber.eps_ne_zero (add_eq_left.mp (h01 : (1 : DualNumber k) + DualNumber.eps = 1))

/-- Over any field `k`, the trivial two-dimensional residual representation of `Multiplicative ℤ`
admits two framed liftings to `dualNumbers k k` that are not strictly equivalent. -/
theorem exists_not_areStrictlyEquivalent (k : Type*) [Field k] :
    ∃ ρ₁ ρ₂ : FramedLift (1 : Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin 2) k)
      (ArtinLocalAlg.dualNumbers k k), ¬ AreStrictlyEquivalent ρ₁ ρ₂ := by
  let D := ArtinLocalAlg.dualNumbers k k
  let epsD : D.obj.left := DualNumber.eps
  let ρ₁ : FramedLift (1 : Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin 2) k) D :=
    ⟨1, fun _ ↦ by simp⟩
  let s := scalarOneAddMaximal (n := Fin 2) D epsD (eps_mem_maximalIdeal_dualNumbers k)
  let ρ₂ : FramedLift (1 : Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin 2) k) D :=
    { hom := zpowersHom _ s.1
      augmentation_map γ := by rw [zpowersHom_apply, map_zpow, s.2, one_zpow, MonoidHom.one_apply] }
  refine ⟨ρ₁, ρ₂, fun ⟨u, hu⟩ ↦ ?_⟩
  have h1 : (1 : Matrix.GeneralLinearGroup (Fin 2) D.obj.left) = s.1 := by
    simpa [ρ₁, ρ₂] using congrArg (fun ρ ↦ ρ.hom (Multiplicative.ofAdd 1)) hu
  have h00 := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) D.obj.left ↦ M 0 0) h1
  simp only [Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply_eq, s,
    scalarOneAddMaximal_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq] at h00
  have heps : (1 : DualNumber k) + DualNumber.eps = 1 := (h00 : (1 : DualNumber k) = _).symm
  exact DualNumber.eps_ne_zero (add_eq_left.mp heps)
end StrictEquivalenceWitnesses
end GaloisDeformation
