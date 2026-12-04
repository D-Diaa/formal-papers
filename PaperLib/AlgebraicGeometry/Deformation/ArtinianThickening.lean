module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import Mathlib.RingTheory.WittVector.Teichmuller
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
public import TauCeti.RingTheory.Deformation.ArtinLocalAlg
public import TauCeti.RingTheory.Polynomial.Truncated.Basic

import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.RingTheory.AdicCompletion.Nilpotent
import TauCeti.RingTheory.Henselian.Basic

/-!
# Artinian Coefficient Algebras, Square-Zero Extensions, and Affine Infinitesimal Thickenings

This module develops the algebraic, topological, and affine scheme-theoretic foundations of
infinitesimal deformation theory over the Artinian coefficient category
`TauCeti.Deformation.ArtinLocalAlg W k` and scheme thickenings
`TauCeti.AlgebraicGeometry.IsThickening` / `TauCeti.AlgebraicGeometry.IsFirstOrderThickening`:

1. **Local-ring jet quotients and $p$-typical Witt vector residue algebras**
   (`IsLocalRing`, `WittVector`): locality of `W ⧸ maximalIdeal W ^ (n + 1)` for every commutative
   local ring `W` (`instIsLocalRingQuotientMaximalIdealPow`), Artinianity when `W` is Noetherian
   (`instIsArtinianRingQuotientMaximalIdealPow`), the `(WittVector p R)`-algebra structure on `R`
   via the zeroth Witt coordinate (`instAlgebraConstantCoeff`, in scope
   `WittVector.ConstantCoeff`), and equality of `RingHom.ker WittVector.constantCoeff` with
   `maximalIdeal (WittVector p k)` over a perfect field `k` of characteristic `p`
   (`ker_constantCoeff_eq_maximalIdeal`).
2. **Nilpotency, adic completeness, Henselianity, square-zero extensions, and jet towers**
   (`TauCeti.Deformation.ArtinLocalAlg`): nilpotency of the maximal and augmentation ideals,
   maximal-adic completeness (`instIsAdicCompleteMaximalIdeal`) and Henselianity
   (`instHenselianLocalRing`), the residue-field `W`-algebra isomorphism (`residueFieldAlgEquiv`),
   nilpotency of morphism kernels (`ker_hom_le_maximalIdeal`, `isNilpotent_ker_hom`), square-zero
   extensions (`IsSquareZeroHom`) and their implication from `IsSmallExtension`, positive
   (`dualNumbers`) and negative (`cubeAlg`) `[Nontrivial]` witnesses, local-ring jet quotients
   (`jetQuotient`, `jetTransition`), and mixed-characteristic $p$-typical Witt vector jet quotients
   (`wittJet`, `wittJetTransition`).
3. **Contravariant affine scheme thickenings** (`specAug`, `specMap`, `specStruct`):
   the canonical special-fiber thickening `Spec k ⟶ Spec A` (`instIsThickeningSpecAug`),
   functoriality and structural compatibility over `Spec W`, the exact characterizations
   `IsThickening (specMap f) ↔ Function.Surjective f.hom.left.hom` and
   `IsFirstOrderThickening (specMap f) ↔ IsSquareZeroHom f`, and `[Nontrivial]` first-order
   thickening witnesses on `dualNumbers` and `cubeAlg`.

## Main declarations

- `IsLocalRing.instIsLocalRingQuotientMaximalIdealPow`,
  `IsLocalRing.instIsArtinianRingQuotientMaximalIdealPow`,
  `WittVector.instAlgebraConstantCoeff`,
  `WittVector.algebraMap_eq_constantCoeff`,
  `WittVector.algebraMap_apply`,
  `WittVector.ker_constantCoeff_eq_maximalIdeal`.
- `TauCeti.Deformation.ArtinLocalAlg.isNilpotent_maximalIdeal`,
  `TauCeti.Deformation.ArtinLocalAlg.isNilpotent_ker_augmentation`,
  `TauCeti.Deformation.ArtinLocalAlg.isNilpotent_of_mem_maximalIdeal`,
  `TauCeti.Deformation.ArtinLocalAlg.instIsAdicCompleteMaximalIdeal`,
  `TauCeti.Deformation.ArtinLocalAlg.instHenselianLocalRing`,
  `TauCeti.Deformation.ArtinLocalAlg.residueFieldAlgEquiv`,
  `TauCeti.Deformation.ArtinLocalAlg.ker_hom_le_maximalIdeal`,
  `TauCeti.Deformation.ArtinLocalAlg.isNilpotent_ker_hom`.
- `TauCeti.Deformation.ArtinLocalAlg.IsSquareZeroHom`,
  `TauCeti.Deformation.ArtinLocalAlg.isSquareZeroHom_iff`,
  `TauCeti.Deformation.ArtinLocalAlg.IsSmallExtension.isSquareZeroHom`,
  `TauCeti.Deformation.ArtinLocalAlg.instIsSquareZeroHomId`,
  `TauCeti.Deformation.ArtinLocalAlg.instIsSquareZeroHomToResidueDualNumbers`,
  `TauCeti.Deformation.ArtinLocalAlg.ker_toResidue_dualNumbers_ne_bot`,
  `TauCeti.Deformation.ArtinLocalAlg.cubeAlg`,
  `TauCeti.Deformation.ArtinLocalAlg.not_isSquareZeroHom_toResidue_cubeAlg`.
- `TauCeti.Deformation.ArtinLocalAlg.jetQuotient`,
  `TauCeti.Deformation.ArtinLocalAlg.jetTransition`,
  `TauCeti.Deformation.ArtinLocalAlg.instIsSquareZeroHomJetTransition`,
  `TauCeti.Deformation.ArtinLocalAlg.wittJet`,
  `TauCeti.Deformation.ArtinLocalAlg.wittJetTransition`,
  `TauCeti.Deformation.ArtinLocalAlg.instIsSquareZeroHomWittJetTransition`.
- `TauCeti.Deformation.ArtinLocalAlg.specAug`,
  `TauCeti.Deformation.ArtinLocalAlg.specMap`,
  `TauCeti.Deformation.ArtinLocalAlg.specStruct`,
  `TauCeti.Deformation.ArtinLocalAlg.instIsThickeningSpecAug`,
  `TauCeti.Deformation.ArtinLocalAlg.isThickening_specMap_of_surjective`,
  `TauCeti.Deformation.ArtinLocalAlg.isThickening_specMap_iff`,
  `TauCeti.Deformation.ArtinLocalAlg.instIsFirstOrderThickeningSpecMap`,
  `TauCeti.Deformation.ArtinLocalAlg.isFirstOrderThickening_specMap_iff`,
  `TauCeti.Deformation.ArtinLocalAlg.instIsFirstOrderThickeningSpecAugDualNumbers`,
  `TauCeti.Deformation.ArtinLocalAlg.not_isFirstOrderThickening_specAug_cubeAlg`.
-/

@[expose] public section

open CategoryTheory Limits IsLocalRing AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Polynomial

universe u v

/-! ### Local-ring jet quotients and Witt vector residue algebra structure -/

namespace IsLocalRing

/-- For any commutative local ring `W` and `n : ℕ`, the quotient `W ⧸ maximalIdeal W ^ (n + 1)` by
a positive power of the maximal ideal is again a local ring. -/
instance instIsLocalRingQuotientMaximalIdealPow (W : Type u) [CommRing W] [IsLocalRing W]
    (n : ℕ) : IsLocalRing (W ⧸ maximalIdeal W ^ (n + 1)) := by
  let I : Ideal W := maximalIdeal W ^ (n + 1)
  have hI_le : I ≤ maximalIdeal W := Ideal.pow_le_self (Nat.succ_ne_zero n)
  have hI_ne : I ≠ ⊤ := fun htop ↦
    (maximalIdeal.isMaximal W).ne_top (top_unique (htop ▸ hI_le))
  have : Nontrivial (W ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

/-- For any Noetherian commutative local ring `W` and `n : ℕ`, the infinitesimal jet quotient
`W ⧸ maximalIdeal W ^ (n + 1)` is an Artinian ring. -/
instance instIsArtinianRingQuotientMaximalIdealPow (W : Type u) [CommRing W] [IsLocalRing W]
    [IsNoetherianRing W] (n : ℕ) : IsArtinianRing (W ⧸ maximalIdeal W ^ (n + 1)) := by
  let I : Ideal W := maximalIdeal W ^ (n + 1)
  have : IsLocalHom (Ideal.Quotient.mk I) :=
    IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hmax : (maximalIdeal W).map (Ideal.Quotient.mk I) = maximalIdeal (W ⧸ I) :=
    map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  rw [isArtinianRing_iff_isNilpotent_maximalIdeal (W ⧸ I)]
  refine ⟨n + 1, ?_⟩
  rw [← hmax, ← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]

end IsLocalRing

namespace WittVector

/-- `(WittVector p R)`-algebra structure on a commutative ring `R` via the zeroth
Witt-coordinate homomorphism `WittVector.constantCoeff`. Enable with
`open scoped WittVector.ConstantCoeff`. -/
@[instance_reducible]
noncomputable def instAlgebraConstantCoeff {p : ℕ} [Fact p.Prime] (R : Type u) [CommRing R] :
    Algebra (WittVector p R) R :=
  (WittVector.constantCoeff (p := p) (R := R)).toAlgebra

scoped[WittVector.ConstantCoeff] attribute [instance] WittVector.instAlgebraConstantCoeff

open scoped WittVector.ConstantCoeff

/-- The structural ring map `algebraMap (WittVector p R) R` is `WittVector.constantCoeff`. -/
@[simp, grind =]
theorem algebraMap_eq_constantCoeff {p : ℕ} [Fact p.Prime] (R : Type u) [CommRing R] :
    algebraMap (WittVector p R) R = WittVector.constantCoeff :=
  rfl

/-- Applying `algebraMap (WittVector p R) R` extracts the zeroth Witt coordinate `x.coeff 0`. -/
@[grind =]
theorem algebraMap_apply {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (x : WittVector p R) :
    algebraMap (WittVector p R) R x = x.coeff 0 :=
  rfl

/-- Over a perfect field `k` of prime characteristic `p`, the kernel of `WittVector.constantCoeff`
equals the maximal ideal of the discrete valuation ring `WittVector p k`. -/
theorem ker_constantCoeff_eq_maximalIdeal (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] [PerfectRing k p] :
    RingHom.ker (WittVector.constantCoeff : WittVector p k →+* k) =
      maximalIdeal (WittVector p k) :=
  IsLocalRing.ker_eq_maximalIdeal (WittVector.constantCoeff (p := p) (R := k)) fun c ↦
    ⟨WittVector.teichmuller p c, WittVector.teichmuller_coeff_zero p c⟩

end WittVector

/-! ### Algebraic, adic, square-zero, and jet-tower properties of `ArtinLocalAlg` -/

namespace TauCeti.Deformation.ArtinLocalAlg

section AlgebraicProperties

variable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]

/-- The maximal ideal of any object `A` in `ArtinLocalAlg W k` is nilpotent. -/
theorem isNilpotent_maximalIdeal (A : ArtinLocalAlg W k) :
    IsNilpotent (maximalIdeal A.obj.left) := by
  rw [← ringJacobson_eq_maximalIdeal]
  exact IsArtinianRing.isNilpotent_jacobson A.obj.left

/-- The kernel of the augmentation `A → k` of any object `A` in `ArtinLocalAlg W k` is nilpotent. -/
theorem isNilpotent_ker_augmentation (A : ArtinLocalAlg W k) :
    IsNilpotent (RingHom.ker A.augmentation) :=
  A.ker_augmentation.symm ▸ A.isNilpotent_maximalIdeal

/-- Every element in the maximal ideal of `A : ArtinLocalAlg W k` is nilpotent. -/
theorem isNilpotent_of_mem_maximalIdeal (A : ArtinLocalAlg W k) {a : A.obj.left}
    (ha : a ∈ maximalIdeal A.obj.left) : IsNilpotent a := by
  obtain ⟨n, hn⟩ := A.isNilpotent_maximalIdeal
  refine ⟨n, ?_⟩
  have hmem : a ^ n ∈ maximalIdeal A.obj.left ^ n := Ideal.pow_mem_pow ha n
  rwa [hn, Ideal.zero_eq_bot, Submodule.mem_bot] at hmem

/-- Every Artinian local augmented algebra `A : ArtinLocalAlg W k` is complete with respect to its
maximal ideal, as its maximal-adic filtration terminates. -/
instance instIsAdicCompleteMaximalIdeal (A : ArtinLocalAlg W k) :
    IsAdicComplete (maximalIdeal A.obj.left) A.obj.left := by
  obtain ⟨n, hn⟩ := A.isNilpotent_maximalIdeal
  refine TauCeti.isAdicComplete_of_pow_smul_eq_bot (k := n) ?_
  rw [Ideal.smul_eq_mul, Ideal.mul_top, hn, Ideal.zero_eq_bot]

/-- Every Artinian local augmented algebra `A : ArtinLocalAlg W k` is a Henselian local ring. -/
instance instHenselianLocalRing (A : ArtinLocalAlg W k) : HenselianLocalRing A.obj.left :=
  TauCeti.IsAdicComplete.henselianLocalRing A.obj.left

/-- Canonical `W`-algebra isomorphism identifying the residue field of `A : ArtinLocalAlg W k`
with `k` via `A.augmentation`. -/
noncomputable def residueFieldAlgEquiv (A : ArtinLocalAlg W k) :
    ResidueField A.obj.left ≃ₐ[W] k :=
  (Ideal.quotientEquivAlgOfEq W A.ker_augmentation.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective A.augmentation_surjective)

/-- Explicit formula for `residueFieldAlgEquiv`. -/
theorem residueFieldAlgEquiv_def (A : ArtinLocalAlg W k) :
    A.residueFieldAlgEquiv =
      (Ideal.quotientEquivAlgOfEq W A.ker_augmentation.symm).trans
        (Ideal.quotientKerAlgEquivOfSurjective A.augmentation_surjective) :=
  rfl

/-- Evaluating `residueFieldAlgEquiv` on the residue class of `a` computes `A.augmentation a`. -/
@[simp, grind =]
theorem residueFieldAlgEquiv_residue (A : ArtinLocalAlg W k) (a : A.obj.left) :
    A.residueFieldAlgEquiv (IsLocalRing.residue A.obj.left a) = A.augmentation a :=
  Ideal.quotientKerAlgEquivOfSurjective_mk A.augmentation_surjective a

/-- Evaluating `residueFieldAlgEquiv.symm` on `A.augmentation a` recovers the residue class of
`a`. -/
@[simp, grind =]
theorem residueFieldAlgEquiv_symm_augmentation (A : ArtinLocalAlg W k) (a : A.obj.left) :
    A.residueFieldAlgEquiv.symm (A.augmentation a) = IsLocalRing.residue A.obj.left a := by
  apply A.residueFieldAlgEquiv.injective
  rw [AlgEquiv.apply_symm_apply, residueFieldAlgEquiv_residue]

/-- The kernel of any morphism `f : A ⟶ B` in `ArtinLocalAlg W k` lies inside the maximal ideal of
`A`. -/
theorem ker_hom_le_maximalIdeal {A B : ArtinLocalAlg W k} (f : A ⟶ B) :
    RingHom.ker f.hom.left.hom ≤ maximalIdeal A.obj.left := by
  intro a ha
  rw [← augmentation_eq_zero_iff, ← augmentation_hom_apply f]
  have ha0 : f.hom.left.hom a = 0 := ha
  rw [ha0, map_zero]

/-- The kernel of any morphism `f : A ⟶ B` in `ArtinLocalAlg W k` is a nilpotent ideal. -/
theorem isNilpotent_ker_hom {A B : ArtinLocalAlg W k} (f : A ⟶ B) :
    IsNilpotent (RingHom.ker f.hom.left.hom) := by
  obtain ⟨n, hn⟩ := A.isNilpotent_maximalIdeal
  refine ⟨n, ?_⟩
  rw [Ideal.zero_eq_bot, eq_bot_iff]
  exact (Ideal.pow_right_mono (ker_hom_le_maximalIdeal f) n).trans_eq (hn.trans Ideal.zero_eq_bot)

end AlgebraicProperties

section SquareZeroHom

variable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]

/-- A morphism `f : A ⟶ B` in `ArtinLocalAlg W k` is a *square-zero extension* if its underlying
`W`-algebra homomorphism is surjective and its kernel ideal has square zero. -/
class IsSquareZeroHom {A B : ArtinLocalAlg W k} (f : A ⟶ B) : Prop where
  /-- Surjectivity of the underlying homomorphism `A → B`. -/
  surjective : Function.Surjective f.hom.left.hom
  /-- Square-zero vanishing `(ker f) ^ 2 = ⊥` of the kernel ideal. -/
  ker_sq_eq_bot : RingHom.ker f.hom.left.hom ^ 2 = ⊥

/-- Characterization of square-zero extensions in `ArtinLocalAlg W k` by surjectivity and vanishing
of `(ker f) ^ 2`. -/
@[grind =]
theorem isSquareZeroHom_iff {A B : ArtinLocalAlg W k} (f : A ⟶ B) :
    IsSquareZeroHom f ↔
      Function.Surjective f.hom.left.hom ∧ RingHom.ker f.hom.left.hom ^ 2 = ⊥ :=
  ⟨fun h ↦ ⟨h.surjective, h.ker_sq_eq_bot⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Every small extension in `ArtinLocalAlg W k` is a square-zero extension, since its kernel lies
in the maximal ideal of the source and is annihilated by that maximal ideal. -/
theorem IsSmallExtension.isSquareZeroHom {A B : ArtinLocalAlg W k} {f : A ⟶ B}
    (hf : IsSmallExtension f) : IsSquareZeroHom f where
  surjective := hf.surjective
  ker_sq_eq_bot := by
    rw [pow_two, eq_bot_iff]
    exact (Ideal.mul_mono_left (ker_hom_le_maximalIdeal f)).trans_eq hf.maximalIdeal_mul_ker

/-- Identity morphisms in `ArtinLocalAlg W k` are trivial square-zero extensions. -/
instance instIsSquareZeroHomId (A : ArtinLocalAlg W k) : IsSquareZeroHom (𝟙 A) where
  surjective := Function.surjective_id
  ker_sq_eq_bot := by
    have hker : RingHom.ker (𝟙 A : A ⟶ A).hom.left.hom = ⊥ := by
      ext x
      exact Iff.rfl
    rw [hker, pow_two, Ideal.bot_mul]

/-- The augmentation `toResidue (dualNumbers W k) : k[ε] ⟶ k` is a square-zero extension. -/
instance instIsSquareZeroHomToResidueDualNumbers :
    IsSquareZeroHom (toResidue (dualNumbers W k)) :=
  isSmallExtension_toResidue_dualNumbers.isSquareZeroHom

/-- Positive `[Nontrivial]` witness for `IsSquareZeroHom`: the augmentation
`toResidue (dualNumbers W k)` is a square-zero extension with nonzero kernel on a nontrivial
Artinian local algebra. -/
theorem ker_toResidue_dualNumbers_ne_bot :
    RingHom.ker (toResidue (dualNumbers W k)).hom.left.hom ≠ ⊥ :=
  isSmallExtension_toResidue_dualNumbers.ker_ne_bot

variable (k) in
/-- Over a field `k`, the truncated polynomial algebra `k[X] ⧸ (X ^ (n + 1))` is Artinian. -/
instance instIsArtinianRingAdjoinRootXPowSucc (n : ℕ) :
    IsArtinianRing (AdjoinRoot ((Polynomial.X : k[X]) ^ (n + 1))) :=
  have := (Polynomial.monic_X_pow (R := k) (n + 1)).finite_adjoinRoot
  IsArtinianRing.of_finite k _

variable (W k) in
/-- The truncated polynomial algebra `k[X] ⧸ (X ^ 3)`, augmented to `k` by `X ↦ 0`, as an object of
`ArtinLocalAlg W k`. -/
noncomputable def cubeAlg : ArtinLocalAlg W k :=
  mk' (AdjoinRoot ((Polynomial.X : k[X]) ^ 3))
    ((AdjoinRoot.liftAlgHom ((Polynomial.X : k[X]) ^ 3) (AlgHom.id k k) 0 (by simp)).restrictScalars
      W)
    fun c ↦ ⟨AdjoinRoot.of _ c, by simp⟩

variable (W k) in
/-- Explicit definition of `cubeAlg W k`. -/
theorem cubeAlg_def :
    cubeAlg W k =
      mk' (AdjoinRoot ((Polynomial.X : k[X]) ^ 3))
        ((AdjoinRoot.liftAlgHom ((Polynomial.X : k[X]) ^ 3) (AlgHom.id k k) 0
          (by simp)).restrictScalars W)
        fun c ↦ ⟨AdjoinRoot.of _ c, by simp⟩ :=
  rfl

variable (W k) in
/-- Evaluating the augmentation of `cubeAlg W k` at the generator `X` yields `0`. -/
@[simp, grind =]
theorem augmentation_cubeAlg_root :
    (cubeAlg W k).augmentation (AdjoinRoot.root ((Polynomial.X : k[X]) ^ 3)) = 0 :=
  (DFunLike.congr_fun (augmentation_mk' (AdjoinRoot ((Polynomial.X : k[X]) ^ 3)) _ _)
    (AdjoinRoot.root ((Polynomial.X : k[X]) ^ 3))).trans
    (AdjoinRoot.liftAlgHom_root _ _ _ (by simp))

variable (W) in
/-- Evaluating the augmentation of `cubeAlg W k` on a constant `c : k` recovers `c`. -/
@[simp, grind =]
theorem augmentation_cubeAlg_of (c : k) :
    (cubeAlg W k).augmentation (AdjoinRoot.of ((Polynomial.X : k[X]) ^ 3) c) = c :=
  (DFunLike.congr_fun (augmentation_mk' (AdjoinRoot ((Polynomial.X : k[X]) ^ 3)) _ _)
    (AdjoinRoot.of ((Polynomial.X : k[X]) ^ 3) c)).trans
    (AdjoinRoot.liftAlgHom_of _ _ _ (by simp) c)

/-- Negative `[Nontrivial]` witness for `IsSquareZeroHom`: the surjective augmentation
`k[X] ⧸ (X ^ 3) → k` of `cubeAlg W k` is not a square-zero extension because `X ^ 2 ≠ 0`. -/
theorem not_isSquareZeroHom_toResidue_cubeAlg :
    ¬ IsSquareZeroHom (toResidue (cubeAlg W k)) := by
  intro h
  have hsq :
      AdjoinRoot.root ((Polynomial.X : k[X]) ^ 3) *
        AdjoinRoot.root ((Polynomial.X : k[X]) ^ 3) ≠ 0 := by
    rw [← pow_two, ← AdjoinRoot.mk_X, ← map_pow, Ne, AdjoinRoot.mk_eq_zero]
    intro hdvd
    simpa using Polynomial.natDegree_le_of_dvd hdvd (pow_ne_zero 2 Polynomial.X_ne_zero)
  let x : (cubeAlg W k).obj.left := AdjoinRoot.root ((Polynomial.X : k[X]) ^ 3)
  have hker : x ∈ RingHom.ker (toResidue (cubeAlg W k)).hom.left.hom := by
    rw [RingHom.mem_ker, toResidue_hom_left_hom]
    exact augmentation_cubeAlg_root W k
  have hbot : x * x ∈ (⊥ : Ideal (cubeAlg W k).obj.left) := by
    rw [← h.ker_sq_eq_bot, pow_two]
    exact Ideal.mul_mem_mul hker hker
  exact hsq (Ideal.mem_bot.mp hbot)

end SquareZeroHom

section JetTowers

/-- The `n`-th infinitesimal jet quotient `W ⧸ maximalIdeal W ^ (n + 1)` of a commutative local ring
`W` (whenever Artinian, e.g. for any Noetherian local ring `W`) as an object of
`ArtinLocalAlg W (ResidueField W)`. -/
noncomputable def jetQuotient (W : Type u) [CommRing W] [IsLocalRing W] (n : ℕ)
    [IsArtinianRing (W ⧸ maximalIdeal W ^ (n + 1))] :
    ArtinLocalAlg W (ResidueField W) :=
  mk' (W ⧸ maximalIdeal W ^ (n + 1))
    (Ideal.Quotient.factorₐ W (Ideal.pow_le_self (Nat.succ_ne_zero n)))
    (Ideal.Quotient.factor_surjective (Ideal.pow_le_self (Nat.succ_ne_zero n)))

/-- Explicit definition of `jetQuotient W n`. -/
theorem jetQuotient_def (W : Type u) [CommRing W] [IsLocalRing W] (n : ℕ)
    [IsArtinianRing (W ⧸ maximalIdeal W ^ (n + 1))] :
    jetQuotient W n =
      mk' (W ⧸ maximalIdeal W ^ (n + 1))
        (Ideal.Quotient.factorₐ W (Ideal.pow_le_self (Nat.succ_ne_zero n)))
        (Ideal.Quotient.factor_surjective (Ideal.pow_le_self (Nat.succ_ne_zero n))) :=
  rfl

/-- Evaluating the augmentation of `jetQuotient W n` on the class of `w : W` yields its residue. -/
@[simp, grind =]
theorem augmentation_jetQuotient_mk (W : Type u) [CommRing W] [IsLocalRing W] (n : ℕ)
    [IsArtinianRing (W ⧸ maximalIdeal W ^ (n + 1))] (w : W) :
    (jetQuotient W n).augmentation (Ideal.Quotient.mk (maximalIdeal W ^ (n + 1)) w) =
      IsLocalRing.residue W w :=
  DFunLike.congr_fun (augmentation_mk' (W ⧸ maximalIdeal W ^ (n + 1)) _ _)
    (Ideal.Quotient.mk (maximalIdeal W ^ (n + 1)) w)

/-- Single-step jet transition morphism `jetQuotient W (n + 1) ⟶ jetQuotient W n` induced by
`W ⧸ maximalIdeal W ^ (n + 2) → W ⧸ maximalIdeal W ^ (n + 1)`. -/
noncomputable def jetTransition (W : Type u) [CommRing W] [IsLocalRing W] (n : ℕ)
    [IsArtinianRing (W ⧸ maximalIdeal W ^ (n + 2))]
    [IsArtinianRing (W ⧸ maximalIdeal W ^ (n + 1))] :
    jetQuotient W (n + 1) ⟶ jetQuotient W n :=
  homMk' (Ideal.Quotient.factorₐ W (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))))
    (AlgHom.ext (Quot.ind fun w ↦
      (augmentation_jetQuotient_mk W n w).trans (augmentation_jetQuotient_mk W (n + 1) w).symm))

/-- Explicit definition of `jetTransition W n`. -/
theorem jetTransition_def (W : Type u) [CommRing W] [IsLocalRing W] (n : ℕ)
    [IsArtinianRing (W ⧸ maximalIdeal W ^ (n + 2))]
    [IsArtinianRing (W ⧸ maximalIdeal W ^ (n + 1))] :
    jetTransition W n =
      homMk' (Ideal.Quotient.factorₐ W (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))))
        (AlgHom.ext (Quot.ind fun w ↦
          (augmentation_jetQuotient_mk W n w).trans
            (augmentation_jetQuotient_mk W (n + 1) w).symm)) :=
  rfl

/-- Evaluating `jetTransition W n` on the class of `w : W` projects modulo
`maximalIdeal W ^ (n + 1)`. -/
@[simp, grind =]
theorem jetTransition_hom_left_hom_mk (W : Type u) [CommRing W] [IsLocalRing W] (n : ℕ)
    [IsArtinianRing (W ⧸ maximalIdeal W ^ (n + 2))]
    [IsArtinianRing (W ⧸ maximalIdeal W ^ (n + 1))] (w : W) :
    (jetTransition W n).hom.left.hom (Ideal.Quotient.mk (maximalIdeal W ^ (n + 2)) w) =
      Ideal.Quotient.mk (maximalIdeal W ^ (n + 1)) w :=
  DFunLike.congr_fun (homMk'_hom_left_hom _ _)
    (Ideal.Quotient.mk (maximalIdeal W ^ (n + 2)) w)

private theorem factor_pow_succ_ker_sq_eq_bot {R : Type u} [CommRing R] (I : Ideal R) (n : ℕ) :
    RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I) (Nat.le_succ (n + 1)))) ^
      2 = ⊥ := by
  rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, ← pow_mul, Ideal.map_eq_bot_iff_le_ker,
    Ideal.mk_ker]
  exact Ideal.pow_le_pow_right (by omega)

/-- Every single-step jet transition `jetTransition W n` is a square-zero extension. -/
instance instIsSquareZeroHomJetTransition (W : Type u) [CommRing W] [IsLocalRing W] (n : ℕ)
    [IsArtinianRing (W ⧸ maximalIdeal W ^ (n + 2))]
    [IsArtinianRing (W ⧸ maximalIdeal W ^ (n + 1))] :
    IsSquareZeroHom (jetTransition W n) where
  surjective := by
    have heq : (jetTransition W n).hom.left.hom =
        Ideal.Quotient.factorₐ W (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))) :=
      homMk'_hom_left_hom _ _
    rw [heq]
    exact Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))
  ker_sq_eq_bot := by
    have heq : (jetTransition W n).hom.left.hom =
        Ideal.Quotient.factorₐ W (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))) :=
      homMk'_hom_left_hom _ _
    rw [heq]
    exact factor_pow_succ_ker_sq_eq_bot (maximalIdeal W) n

open scoped WittVector.ConstantCoeff

/-- The `n`-th $p$-typical Witt vector jet quotient `𝕎 k ⧸ maximalIdeal (𝕎 k) ^ (n + 1)` over a
perfect field `k` of characteristic `p`, augmented to `k` via the zeroth Witt coordinate, as an
object of `ArtinLocalAlg (WittVector p k) k`. -/
noncomputable def wittJet (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] (n : ℕ) : ArtinLocalAlg (WittVector p k) k :=
  mk' (WittVector p k ⧸ maximalIdeal (WittVector p k) ^ (n + 1))
    (Ideal.Quotient.liftₐ (maximalIdeal (WittVector p k) ^ (n + 1))
      (Algebra.ofId (WittVector p k) k) fun w hw ↦ by
        have hmem : w ∈ RingHom.ker (WittVector.constantCoeff : WittVector p k →+* k) := by
          rw [WittVector.ker_constantCoeff_eq_maximalIdeal]
          exact Ideal.pow_le_self (Nat.succ_ne_zero n) hw
        exact hmem)
    fun c ↦ ⟨Ideal.Quotient.mk _ (WittVector.teichmuller p c),
      WittVector.teichmuller_coeff_zero p c⟩

/-- Explicit definition of `wittJet k p n`. -/
theorem wittJet_def (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (n : ℕ) :
    wittJet k p n =
      mk' (WittVector p k ⧸ maximalIdeal (WittVector p k) ^ (n + 1))
        (Ideal.Quotient.liftₐ (maximalIdeal (WittVector p k) ^ (n + 1))
          (Algebra.ofId (WittVector p k) k) fun w hw ↦ by
            have hmem : w ∈ RingHom.ker (WittVector.constantCoeff : WittVector p k →+* k) := by
              rw [WittVector.ker_constantCoeff_eq_maximalIdeal]
              exact Ideal.pow_le_self (Nat.succ_ne_zero n) hw
            exact hmem)
        fun c ↦ ⟨Ideal.Quotient.mk _ (WittVector.teichmuller p c),
          WittVector.teichmuller_coeff_zero p c⟩ :=
  rfl

/-- Evaluating the augmentation of `wittJet k p n` on the class of `w` extracts `w.coeff 0`. -/
@[simp, grind =]
theorem augmentation_wittJet_mk (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] (n : ℕ) (w : WittVector p k) :
    (wittJet k p n).augmentation
        (Ideal.Quotient.mk (maximalIdeal (WittVector p k) ^ (n + 1)) w) =
      w.coeff 0 :=
  DFunLike.congr_fun (augmentation_mk' _ _ _)
    (Ideal.Quotient.mk (maximalIdeal (WittVector p k) ^ (n + 1)) w)

/-- Single-step square-zero transition morphism `wittJet k p (n + 1) ⟶ wittJet k p n` in the
$p$-typical Witt jet tower. -/
noncomputable def wittJetTransition (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] (n : ℕ) :
    wittJet k p (n + 1) ⟶ wittJet k p n :=
  homMk' (Ideal.Quotient.factorₐ (WittVector p k) (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))))
    (AlgHom.ext (Quot.ind fun w ↦
      (augmentation_wittJet_mk k p n w).trans (augmentation_wittJet_mk k p (n + 1) w).symm))

/-- Explicit definition of `wittJetTransition k p n`. -/
theorem wittJetTransition_def (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] (n : ℕ) :
    wittJetTransition k p n =
      homMk' (Ideal.Quotient.factorₐ (WittVector p k)
        (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))))
        (AlgHom.ext (Quot.ind fun w ↦
          (augmentation_wittJet_mk k p n w).trans
            (augmentation_wittJet_mk k p (n + 1) w).symm)) :=
  rfl

/-- Evaluating `wittJetTransition k p n` on the class of `w` reduces modulo
`maximalIdeal (WittVector p k) ^ (n + 1)`. -/
@[simp, grind =]
theorem wittJetTransition_hom_left_hom_mk (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] [PerfectRing k p] (n : ℕ) (w : WittVector p k) :
    (wittJetTransition k p n).hom.left.hom
        (Ideal.Quotient.mk (maximalIdeal (WittVector p k) ^ (n + 2)) w) =
      Ideal.Quotient.mk (maximalIdeal (WittVector p k) ^ (n + 1)) w :=
  DFunLike.congr_fun (homMk'_hom_left_hom _ _)
    (Ideal.Quotient.mk (maximalIdeal (WittVector p k) ^ (n + 2)) w)

/-- Every Witt vector jet transition `wittJetTransition k p n` is a square-zero extension. -/
instance instIsSquareZeroHomWittJetTransition (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] [PerfectRing k p] (n : ℕ) :
    IsSquareZeroHom (wittJetTransition k p n) where
  surjective := by
    have heq : (wittJetTransition k p n).hom.left.hom =
        Ideal.Quotient.factorₐ (WittVector p k) (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))) :=
      homMk'_hom_left_hom _ _
    rw [heq]
    exact Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))
  ker_sq_eq_bot := by
    have heq : (wittJetTransition k p n).hom.left.hom =
        Ideal.Quotient.factorₐ (WittVector p k) (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))) :=
      homMk'_hom_left_hom _ _
    rw [heq]
    exact factor_pow_succ_ker_sq_eq_bot (maximalIdeal (WittVector p k)) n

end JetTowers

/-! ### Contravariant affine scheme thickenings -/

section AffineThickenings

variable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]

/-- The special-fiber affine closed immersion `Spec k ⟶ Spec A` induced by the augmentation of
`A : ArtinLocalAlg W k`. -/
noncomputable def specAug (A : ArtinLocalAlg W k) :
    Spec (.of k) ⟶ Spec (.of A.obj.left) :=
  Spec.map (CommRingCat.ofHom A.augmentation.toRingHom)

/-- Explicit formula for `specAug A`. -/
theorem specAug_def (A : ArtinLocalAlg W k) :
    A.specAug = Spec.map (CommRingCat.ofHom A.augmentation.toRingHom) :=
  rfl

variable (W k) in
/-- The special-fiber immersion of `residue W k` is the identity on `Spec k`. -/
@[simp, grind =]
theorem specAug_residue :
    (residue W k).specAug = 𝟙 (Spec (.of k)) := by
  rw [specAug_def, augmentation_residue]
  exact Spec.map_id (CommRingCat.of k)

/-- For every `A : ArtinLocalAlg W k`, `A.specAug : Spec k ⟶ Spec A` is a thickening of schemes. -/
instance instIsThickeningSpecAug (A : ArtinLocalAlg W k) : IsThickening A.specAug := by
  rw [specAug_def, IsThickening.SpecMap_iff _ A.augmentation_surjective]
  intro a ha
  rw [mem_nilradical]
  exact A.isNilpotent_of_mem_maximalIdeal (augmentation_eq_zero_iff.mp ha)

/-- Contravariant affine scheme morphism `Spec B ⟶ Spec A` associated to a morphism `f : A ⟶ B` in
`ArtinLocalAlg W k`. -/
noncomputable def specMap {A B : ArtinLocalAlg W k} (f : A ⟶ B) :
    Spec (.of B.obj.left) ⟶ Spec (.of A.obj.left) :=
  Spec.map (CommRingCat.ofHom f.hom.left.hom.toRingHom)

/-- Explicit formula for `specMap f`. -/
theorem specMap_def {A B : ArtinLocalAlg W k} (f : A ⟶ B) :
    specMap f = Spec.map (CommRingCat.ofHom f.hom.left.hom.toRingHom) :=
  rfl

/-- `specMap` sends identity morphisms in `ArtinLocalAlg W k` to identity scheme morphisms. -/
@[simp, grind =]
theorem specMap_id (A : ArtinLocalAlg W k) :
    specMap (𝟙 A) = 𝟙 (Spec (.of A.obj.left)) :=
  Spec.map_id (CommRingCat.of A.obj.left)

/-- `specMap` reverses composition of morphisms in `ArtinLocalAlg W k`. -/
@[simp, grind =]
theorem specMap_comp {A B C : ArtinLocalAlg W k} (f : A ⟶ B) (g : B ⟶ C) :
    specMap (f ≫ g) = specMap g ≫ specMap f := by
  rw [specMap_def, specMap_def, specMap_def, ← Spec.map_comp]
  rfl

/-- Precomposing `specMap f` with `B.specAug` recovers `A.specAug`. -/
@[simp, grind =]
theorem specAug_comp_specMap {A B : ArtinLocalAlg W k} (f : A ⟶ B) :
    B.specAug ≫ specMap f = A.specAug := by
  rw [specAug_def, specAug_def, specMap_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun ψ ↦ Spec.map (CommRingCat.ofHom ψ))
    (congrArg AlgHom.toRingHom (augmentation_comp f))

/-- Applying `specMap` to `toResidue A` yields `A.specAug`. -/
@[simp, grind =]
theorem specMap_toResidue (A : ArtinLocalAlg W k) :
    specMap (toResidue A) = A.specAug := by
  rw [specMap_def, toResidue_hom_left_hom]
  rfl

private theorem surjective_of_isClosedImmersion_specMap {R S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) [IsClosedImmersion (Spec.map (CommRingCat.ofHom φ))] :
    Function.Surjective φ := by
  have htop := (IsClosedImmersion.isAffine_surjective_of_isAffine
    (Spec.map (CommRingCat.ofHom φ))).2
  intro s
  let eR := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  let eS := (Scheme.ΓSpecIso (.of S)).commRingCatIsoToRingEquiv
  obtain ⟨x, hx⟩ := htop (eS.symm s)
  refine ⟨eR x, ?_⟩
  have hnat : eS ((Spec.map (CommRingCat.ofHom φ)).appTop x) = φ (eR x) :=
    congr($(Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ)) x)
  rw [← hnat, hx, RingEquiv.apply_symm_apply]

/-- Every surjective morphism `f : A ⟶ B` in `ArtinLocalAlg W k` induces a scheme thickening
`specMap f : Spec B ⟶ Spec A`. -/
theorem isThickening_specMap_of_surjective {A B : ArtinLocalAlg W k} {f : A ⟶ B}
    (hf : Function.Surjective f.hom.left.hom) : IsThickening (specMap f) := by
  rw [specMap_def, IsThickening.SpecMap_iff _ hf]
  intro a ha
  rw [mem_nilradical]
  exact A.isNilpotent_of_mem_maximalIdeal (ker_hom_le_maximalIdeal f ha)

/-- For any morphism `f : A ⟶ B` in `ArtinLocalAlg W k`, `specMap f` is a thickening of schemes if
and only if the underlying homomorphism `f.hom.left.hom` is surjective. -/
@[simp, grind =]
theorem isThickening_specMap_iff {A B : ArtinLocalAlg W k} (f : A ⟶ B) :
    IsThickening (specMap f) ↔ Function.Surjective f.hom.left.hom :=
  ⟨fun h ↦ by
    have : IsClosedImmersion (Spec.map (CommRingCat.ofHom f.hom.left.hom.toRingHom)) :=
      h.toIsClosedImmersion
    exact surjective_of_isClosedImmersion_specMap f.hom.left.hom.toRingHom,
    isThickening_specMap_of_surjective⟩

/-- Every square-zero extension `f : A ⟶ B` in `ArtinLocalAlg W k` induces a first-order thickening
`specMap f : Spec B ⟶ Spec A`. -/
instance instIsFirstOrderThickeningSpecMap {A B : ArtinLocalAlg W k} (f : A ⟶ B)
    [hf : IsSquareZeroHom f] : IsFirstOrderThickening (specMap f) := by
  rw [specMap_def, IsFirstOrderThickening.SpecMap_iff _ hf.surjective]
  exact (pow_two _).symm.trans hf.ker_sq_eq_bot

/-- For any morphism `f : A ⟶ B` in `ArtinLocalAlg W k`, `specMap f` is a first-order thickening of
schemes if and only if `f` is a square-zero extension. -/
@[simp, grind =]
theorem isFirstOrderThickening_specMap_iff {A B : ArtinLocalAlg W k} (f : A ⟶ B) :
    IsFirstOrderThickening (specMap f) ↔ IsSquareZeroHom f := by
  refine ⟨fun h ↦ ?_, fun h ↦ @instIsFirstOrderThickeningSpecMap _ _ _ _ _ _ _ f h⟩
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom f.hom.left.hom.toRingHom)) :=
    h.toIsClosedImmersion
  have hsurj := surjective_of_isClosedImmersion_specMap f.hom.left.hom.toRingHom
  refine ⟨hsurj, ?_⟩
  rw [pow_two]
  exact (IsFirstOrderThickening.SpecMap_iff (CommRingCat.ofHom f.hom.left.hom.toRingHom)
    hsurj).mp h

/-- The augmentation thickening `Spec k ⟶ Spec k[ε]` of `dualNumbers W k` is first-order. -/
instance instIsFirstOrderThickeningSpecAugDualNumbers :
    IsFirstOrderThickening (dualNumbers W k).specAug := by
  rw [specAug_def, IsFirstOrderThickening.SpecMap_iff _ (dualNumbers W k).augmentation_surjective,
    ← pow_two, ← toResidue_hom_left_hom]
  exact IsSquareZeroHom.ker_sq_eq_bot (f := toResidue (dualNumbers W k))

/-- The thickening `Spec k ⟶ Spec (k[X] ⧸ (X ^ 3))` of `cubeAlg W k` is not first-order. -/
theorem not_isFirstOrderThickening_specAug_cubeAlg :
    ¬ IsFirstOrderThickening (cubeAlg W k).specAug := by
  intro h
  have hsq : RingHom.ker (toResidue (cubeAlg W k)).hom.left.hom ^ 2 = ⊥ := by
    rw [toResidue_hom_left_hom, pow_two]
    exact (IsFirstOrderThickening.SpecMap_iff
      (CommRingCat.ofHom (cubeAlg W k).augmentation.toRingHom)
      (cubeAlg W k).augmentation_surjective).mp h
  exact not_isSquareZeroHom_toResidue_cubeAlg ⟨(cubeAlg W k).toResidue_surjective, hsq⟩

end AffineThickenings

section SpecStruct

variable {W k : Type u} [CommRing W] [Field k] [Algebra W k]

/-- Structural `W`-scheme projection `Spec A ⟶ Spec W` of an object `A : ArtinLocalAlg W k`. -/
noncomputable def specStruct (A : ArtinLocalAlg W k) :
    Spec (.of A.obj.left) ⟶ Spec (.of W) :=
  Spec.map (CommRingCat.ofHom (algebraMap W A.obj.left))

/-- Explicit formula for `specStruct A`. -/
theorem specStruct_def (A : ArtinLocalAlg W k) :
    A.specStruct = Spec.map (CommRingCat.ofHom (algebraMap W A.obj.left)) :=
  rfl

/-- Compatibility of `specAug` and `specStruct` with the base morphism `Spec k ⟶ Spec W`. -/
@[simp, grind =]
theorem specAug_comp_specStruct (A : ArtinLocalAlg W k) :
    A.specAug ≫ A.specStruct = Spec.map (CommRingCat.ofHom (algebraMap W k)) := by
  rw [specAug_def, specStruct_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun ψ ↦ Spec.map (CommRingCat.ofHom ψ)) (RingHom.ext A.augmentation.commutes)

/-- Functoriality of `specMap` over the structural base `Spec W`. -/
@[simp, grind =]
theorem specMap_comp_specStruct {A B : ArtinLocalAlg W k} (f : A ⟶ B) :
    specMap f ≫ A.specStruct = B.specStruct := by
  rw [specMap_def, specStruct_def, specStruct_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun ψ ↦ Spec.map (CommRingCat.ofHom ψ)) (RingHom.ext f.hom.left.hom.commutes)

end SpecStruct

end TauCeti.Deformation.ArtinLocalAlg
