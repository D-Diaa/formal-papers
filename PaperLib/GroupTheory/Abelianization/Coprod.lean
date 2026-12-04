/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.HNNExtension
public import Mathlib.GroupTheory.IsPerfect
public import TauCeti.GroupTheory.Abelianization.Basic

/-!
# Abelianization of Free Products and Higman–Neumann–Neumann Extensions

Because the abelianization functor is left adjoint to the forgetful inclusion of commutative groups
into groups, it preserves binary and arbitrary indexed coproducts as well as coequalizers and HNN
pushout presentations. Under standard Lean axioms, this module establishes the explicit group
isomorphisms describing the abelianization of binary free products `G ∗ H`, arbitrary indexed free
products `Monoid.CoprodI G`, and Higman–Neumann–Neumann extensions `HNNExtension G A B φ`, together
with their commutator preimages, perfectness criteria, universal stable-letter exponent
homomorphisms, identity-automorphism splittings, and Baumslag–Solitar doubling computations.

## Main definitions

* `PaperLib.Monoid.Coprod.abelianizationMulEquiv`: canonical isomorphism
  `Abelianization (G ∗ H) ≃* Abelianization G × Abelianization H`.
* `PaperLib.Monoid.Coprod.mapToProdMulEquiv`: canonical isomorphism
  `Abelianization (G ∗ H) ≃* Abelianization (G × H)` induced by `Monoid.Coprod.toProd`.
* `PaperLib.Monoid.Coprod.abelianizationMulEquivProdOfComm`: specialization
  `Abelianization (G ∗ H) ≃* G × H` for commutative factors `G` and `H`.
* `PaperLib.Monoid.CoprodI.abelianizationDirectSumAddEquiv`: canonical additive isomorphism
  `Additive (Abelianization (Monoid.CoprodI G)) ≃+ ⨁ i, Additive (Abelianization (G i))`
  without `[DecidableEq ι]`.
* `PaperLib.Monoid.CoprodI.abelianizationPiMulEquiv`: finite-index product isomorphism
  `Abelianization (Monoid.CoprodI G) ≃* ∀ i, Abelianization (G i)`.
* `PaperLib.HNNExtension.abelianizationRelSubgroup`: the `φ`-coinvariant relation subgroup
  `R_φ ≤ Abelianization G` associated to a partial isomorphism `φ : A ≃* B`.
* `PaperLib.HNNExtension.exponentHom`: universal stable-letter exponent homomorphism
  `HNNExtension G A B φ →* Multiplicative ℤ`.
* `PaperLib.HNNExtension.abelianizationMulEquiv`: canonical HNN abelianization isomorphism
  `Abelianization (HNNExtension G A B φ) ≃*
    (Abelianization G ⧸ abelianizationRelSubgroup A B φ) × Multiplicative ℤ`.
* `PaperLib.HNNExtension.abelianizationMulEquivOfRefl`: identity-automorphism specialization
  `Abelianization (HNNExtension G A A (MulEquiv.refl A)) ≃* Abelianization G × Multiplicative ℤ`.
* `PaperLib.HNNExtension.sqSubgroup`, `PaperLib.HNNExtension.topEquivSqSubgroup`,
  `PaperLib.HNNExtension.abelianizationBaumslagSolitarTwoMulEquiv`: the doubling subgroup
  `2ℤ ≤ ℤ` and abelianization isomorphism `BS(1, 2)ᵃᵇ ≃* Multiplicative ℤ`.

## Main results

* `PaperLib.Monoid.Coprod.bijective_map_toProd`,
  `PaperLib.Monoid.Coprod.comap_toProd_commutator`,
  `PaperLib.Monoid.Coprod.ker_toProd_eq_commutator`, `PaperLib.Monoid.Coprod.isPerfect_iff`:
  bijectivity of `Abelianization.map toProd`, commutator preimage and kernel formulas, and
  binary free product perfectness characterization.
* `PaperLib.Monoid.CoprodI.isPerfect_iff`: arbitrary-index free product perfectness criterion.
* `PaperLib.HNNExtension.abelianizationRelSubgroup_le_ker_iff`,
  `PaperLib.HNNExtension.exponentHom_surjective`, `PaperLib.HNNExtension.not_isPerfect`,
  `PaperLib.HNNExtension.abelianizationRelSubgroup_refl`,
  `PaperLib.HNNExtension.abelianizationRelSubgroup_top_sqSubgroup`: universal kernel criterion for
  `R_φ`, surjectivity of the stable-letter exponent homomorphism, unconditional non-perfectness
  and infinitude of HNN abelianizations, triviality of `R_{id}`, and full collapse of the base
  coinvariant quotient for `BS(1, 2)`.

## References

* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory* (2001, reprint of 1977 ed.),
  Classics in Mathematics, Springer-Verlag, Berlin, doi:10.1007/978-3-642-61896-3.
* J.-P. Serre, *Trees* (1980), Springer-Verlag, Berlin, doi:10.1007/978-3-642-61856-7.
* J. J. Rotman, *An Introduction to the Theory of Groups* (1995), 4th ed., Graduate Texts in
  Mathematics 148, Springer-Verlag, New York, doi:10.1007/978-1-4612-4176-8.

## Tags

free product, indexed free product, HNN extension, abelianization, commutator subgroup,
perfect group, Baumslag-Solitar group
-/

public section

/-! ### Binary free products -/

namespace PaperLib.Monoid.Coprod

open _root_.Monoid.Coprod (inl inr lift hom_ext toProd)
open scoped _root_.Monoid.Coprod

section GroupExplicit

variable (G H : Type*) [Group G] [Group H]

/-- Canonical multiplicative isomorphism from the abelianization of a binary free product `G ∗ H`
to the direct product `Abelianization G × Abelianization H`. -/
def abelianizationMulEquiv :
    Group.Abelianization (G ∗ H) ≃* Group.Abelianization G × Group.Abelianization H :=
  MonoidHom.toMulEquiv
    (Group.Abelianization.lift (lift
      ((MonoidHom.inl (Group.Abelianization G)
        (Group.Abelianization H)).comp Group.Abelianization.of)
      ((MonoidHom.inr (Group.Abelianization G)
        (Group.Abelianization H)).comp Group.Abelianization.of)))
    ((Group.Abelianization.map (inl : G →* G ∗ H)).coprod
      (Group.Abelianization.map (inr : H →* G ∗ H)))
    (Group.Abelianization.hom_ext _ _
      (hom_ext (MonoidHom.ext fun g ↦ by simp) (MonoidHom.ext fun h ↦ by simp)))
    (MonoidHom.ext fun ⟨u, v⟩ ↦ by
      obtain ⟨g, rfl⟩ := Group.Abelianization.surjective_of _ u
      obtain ⟨h, rfl⟩ := Group.Abelianization.surjective_of _ v
      simp)

/-- Underlying homomorphism characterization of `PaperLib.Monoid.Coprod.abelianizationMulEquiv`. -/
theorem abelianizationMulEquiv_def :
    (abelianizationMulEquiv G H).toMonoidHom =
      Group.Abelianization.lift (lift
        ((MonoidHom.inl (Group.Abelianization G)
          (Group.Abelianization H)).comp Group.Abelianization.of)
        ((MonoidHom.inr (Group.Abelianization G)
          (Group.Abelianization H)).comp Group.Abelianization.of)) := by
  rfl

end GroupExplicit

section GroupImplicit

variable {G H : Type*} [Group G] [Group H]

/-- Evaluating `PaperLib.Monoid.Coprod.abelianizationMulEquiv G H` on `Abelianization.of (inl g)`
gives `(Abelianization.of g, 1)`. -/
@[simp, grind =]
theorem abelianizationMulEquiv_of_inl (g : G) :
    abelianizationMulEquiv G H (Group.Abelianization.of (inl g)) =
      (Group.Abelianization.of g, 1) := by
  rfl

/-- Evaluating `PaperLib.Monoid.Coprod.abelianizationMulEquiv G H` on `Abelianization.of (inr h)`
gives `(1, Abelianization.of h)`. -/
@[simp, grind =]
theorem abelianizationMulEquiv_of_inr (h : H) :
    abelianizationMulEquiv G H (Group.Abelianization.of (inr h)) =
      (1, Group.Abelianization.of h) := by
  rfl

/-- Pointwise evaluation of `(PaperLib.Monoid.Coprod.abelianizationMulEquiv G H).symm` on a pair
`x`. -/
@[simp, grind =]
theorem abelianizationMulEquiv_symm_apply (x : Group.Abelianization G × Group.Abelianization H) :
    (abelianizationMulEquiv G H).symm x =
      Group.Abelianization.map inl x.1 * Group.Abelianization.map inr x.2 := by
  rfl

/-- Composing `Abelianization.prodMulEquiv` with the abelianized projection
`Abelianization.map toProd` recovers `PaperLib.Monoid.Coprod.abelianizationMulEquiv G H`. -/
theorem prodMulEquiv_comp_map_toProd :
    (Group.Abelianization.prodMulEquiv (G := G) (H := H)).toMonoidHom.comp
        (Group.Abelianization.map (toProd : G ∗ H →* G × H)) =
      (abelianizationMulEquiv G H).toMonoidHom :=
  Group.Abelianization.hom_ext _ _
    (hom_ext (MonoidHom.ext fun g ↦ by simp) (MonoidHom.ext fun h ↦ by simp))

/-- Pointwise compatibility of `Abelianization.prodMulEquiv`, `Abelianization.map toProd`, and
`PaperLib.Monoid.Coprod.abelianizationMulEquiv G H`. -/
theorem prodMulEquiv_map_toProd_apply (x : Group.Abelianization (G ∗ H)) :
    Group.Abelianization.prodMulEquiv (Group.Abelianization.map (toProd : G ∗ H →* G × H) x) =
      abelianizationMulEquiv G H x :=
  DFunLike.congr_fun prodMulEquiv_comp_map_toProd x

end GroupImplicit

section MapToProdExplicit

variable (G H : Type*) [Group G] [Group H]

/-- Canonical multiplicative isomorphism `Abelianization (G ∗ H) ≃* Abelianization (G × H)` induced
by the natural projection `Monoid.Coprod.toProd : G ∗ H →* G × H`. -/
def mapToProdMulEquiv :
    Group.Abelianization (G ∗ H) ≃* Group.Abelianization (G × H) :=
  (abelianizationMulEquiv G H).trans Group.Abelianization.prodMulEquiv.symm

/-- The underlying homomorphism of `PaperLib.Monoid.Coprod.mapToProdMulEquiv G H` is
`Abelianization.map toProd`. -/
theorem mapToProdMulEquiv_def :
    (mapToProdMulEquiv G H).toMonoidHom = Group.Abelianization.map (toProd : G ∗ H →* G × H) := by
  apply MonoidHom.ext fun x ↦ Group.Abelianization.prodMulEquiv.injective ?_
  change Group.Abelianization.prodMulEquiv (mapToProdMulEquiv G H x) =
    Group.Abelianization.prodMulEquiv (Group.Abelianization.map (toProd : G ∗ H →* G × H) x)
  rw [mapToProdMulEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply,
    prodMulEquiv_map_toProd_apply]

end MapToProdExplicit

section MapToProdImplicit

variable {G H : Type*} [Group G] [Group H]

/-- Pointwise evaluation of `PaperLib.Monoid.Coprod.mapToProdMulEquiv G H` coincides with
`Abelianization.map toProd`. -/
@[simp, grind =]
theorem mapToProdMulEquiv_apply (x : Group.Abelianization (G ∗ H)) :
    mapToProdMulEquiv G H x = Group.Abelianization.map (toProd : G ∗ H →* G × H) x :=
  DFunLike.congr_fun (mapToProdMulEquiv_def G H) x

/-- The abelianization map induced by `Monoid.Coprod.toProd : G ∗ H →* G × H` is bijective. -/
theorem bijective_map_toProd :
    Function.Bijective (Group.Abelianization.map (toProd : G ∗ H →* G × H)) := by
  have heq : (Group.Abelianization.map (toProd : G ∗ H →* G × H) :
      Group.Abelianization (G ∗ H) → Group.Abelianization (G × H)) = mapToProdMulEquiv G H :=
    funext fun x ↦ (mapToProdMulEquiv_apply x).symm
  rw [heq]
  exact (mapToProdMulEquiv G H).bijective

/-- Pulling back the commutator subgroup of `G × H` along `Monoid.Coprod.toProd` yields the
commutator subgroup of `G ∗ H`. -/
@[scoped simp, scoped grind =]
theorem comap_toProd_commutator :
    (commutator (G × H)).comap (toProd : G ∗ H →* G × H) = commutator (G ∗ H) := by
  ext w
  rw [Subgroup.mem_comap, ← Group.Abelianization.of_eq_one_iff,
    ← Group.Abelianization.of_eq_one_iff,
    ← Group.Abelianization.map_of, ← mapToProdMulEquiv_apply,
    map_eq_one_iff _ (mapToProdMulEquiv G H).injective]

/-- A binary free product `G ∗ H` is perfect if and only if both factors `G` and `H` are
perfect. -/
theorem isPerfect_iff :
    Group.IsPerfect (G ∗ H) ↔ Group.IsPerfect G ∧ Group.IsPerfect H := by
  rw [← Group.subsingleton_abelianization_iff_isPerfect,
    ← Group.subsingleton_abelianization_iff_isPerfect,
    ← Group.subsingleton_abelianization_iff_isPerfect,
    (abelianizationMulEquiv G H).subsingleton_congr]
  constructor
  · intro h
    exact ⟨⟨fun a b ↦ (Prod.ext_iff.mp
      (@Subsingleton.elim _ h (a, (1 : Group.Abelianization H)) (b, 1))).1⟩,
      ⟨fun a b ↦ (Prod.ext_iff.mp
        (@Subsingleton.elim _ h ((1 : Group.Abelianization G), a) (1, b))).2⟩⟩
  · rintro ⟨_, _⟩
    infer_instance

end MapToProdImplicit

section CommGroupExplicit

variable (G H : Type*) [CommGroup G] [CommGroup H]

/-- Canonical multiplicative isomorphism `Abelianization (G ∗ H) ≃* G × H` when `G` and `H` are
commutative groups. -/
def abelianizationMulEquivProdOfComm :
    Group.Abelianization (G ∗ H) ≃* G × H :=
  (mapToProdMulEquiv G H).trans Group.Abelianization.equivOfComm.symm

/-- Underlying homomorphism characterization of
`PaperLib.Monoid.Coprod.abelianizationMulEquivProdOfComm`. -/
theorem abelianizationMulEquivProdOfComm_def :
    (abelianizationMulEquivProdOfComm G H).toMonoidHom =
      Group.Abelianization.lift (toProd : G ∗ H →* G × H) := by
  apply Group.Abelianization.hom_ext
  ext g <;> simp [abelianizationMulEquivProdOfComm]

end CommGroupExplicit

section CommGroupImplicit

variable {G H : Type*} [CommGroup G] [CommGroup H]

/-- When `G` and `H` are commutative groups, the kernel of `Monoid.Coprod.toProd : G ∗ H →* G × H`
equals the commutator subgroup `commutator (G ∗ H)`. -/
@[scoped simp, scoped grind =]
theorem ker_toProd_eq_commutator :
    (toProd : G ∗ H →* G × H).ker = commutator (G ∗ H) := by
  rw [← comap_toProd_commutator, commutator_eq_bot]
  rfl

/-- Evaluating `PaperLib.Monoid.Coprod.abelianizationMulEquivProdOfComm G H` on
`Abelianization.of w` gives `toProd w`. -/
@[simp, grind =]
theorem abelianizationMulEquivProdOfComm_of (w : G ∗ H) :
    abelianizationMulEquivProdOfComm G H (Group.Abelianization.of w) = toProd w := by
  change (abelianizationMulEquivProdOfComm G H).toMonoidHom (Group.Abelianization.of w) = _
  rw [abelianizationMulEquivProdOfComm_def, Group.Abelianization.lift_apply_of]

/-- Evaluating `(PaperLib.Monoid.Coprod.abelianizationMulEquivProdOfComm G H).symm` on `p : G × H`
gives `Abelianization.of (inl p.1 * inr p.2)`. -/
@[simp, grind =]
theorem abelianizationMulEquivProdOfComm_symm_apply (p : G × H) :
    (abelianizationMulEquivProdOfComm G H).symm p =
      Group.Abelianization.of (inl p.1 * inr p.2) := by
  apply (abelianizationMulEquivProdOfComm G H).injective
  simp

end CommGroupImplicit

end PaperLib.Monoid.Coprod

/-! ### Indexed free products -/

namespace PaperLib.Monoid.CoprodI

open _root_.Monoid (CoprodI)
open _root_.Monoid.CoprodI (of lift)
open DirectSum

/-- Canonical additive isomorphism from the additive abelianization of an indexed free product
`Monoid.CoprodI G` to the direct sum `⨁ i, Additive (Abelianization (G i))`, defined without any
decidable-equality assumption on the index type `ι`. -/
noncomputable def abelianizationDirectSumAddEquiv {ι : Type*} (G : ι → Type*)
    [∀ i, Group (G i)] :
    Additive (Group.Abelianization (CoprodI G)) ≃+ ⨁ i, Additive (Group.Abelianization (G i)) := by
  classical
  exact AddMonoidHom.toAddEquiv
    (MonoidHom.toAdditiveLeft (Group.Abelianization.lift (lift fun i ↦
      (AddMonoidHom.toMultiplicativeRight
        (DirectSum.of (fun j ↦ Additive (Group.Abelianization (G j))) i)).comp
        Group.Abelianization.of)))
    (DirectSum.toAddMonoid fun i ↦
      MonoidHom.toAdditive (Group.Abelianization.map (of : G i →* CoprodI G)))
    (by
      apply MonoidHom.toAdditiveLeft.symm.injective
      apply Group.Abelianization.hom_ext
      ext i g
      simp)
    (DirectSum.addHom_ext fun i x ↦ by
      obtain ⟨g, rfl⟩ := Group.Abelianization.exists_eq_ofMul_of x
      simp)

/-- Explicit homomorphism characterization of
`PaperLib.Monoid.CoprodI.abelianizationDirectSumAddEquiv` in terms of `DirectSum.of` when
`[DecidableEq ι]` is available. -/
theorem abelianizationDirectSumAddEquiv_def {ι : Type*} (G : ι → Type*)
    [∀ i, Group (G i)] [DecidableEq ι] :
    (abelianizationDirectSumAddEquiv G).toAddMonoidHom =
      MonoidHom.toAdditiveLeft (Group.Abelianization.lift (lift fun i ↦
        (AddMonoidHom.toMultiplicativeRight
          (DirectSum.of (fun j ↦ Additive (Group.Abelianization (G j))) i)).comp
          Group.Abelianization.of)) := by
  have hd : ∀ (d₁ d₂ : DecidableEq ι) (i : ι) (x : Additive (Group.Abelianization (G i))) (j : ι),
      (@DirectSum.of ι (fun k ↦ Additive (Group.Abelianization (G k))) _ d₁ i x) j =
      (@DirectSum.of ι (fun k ↦ Additive (Group.Abelianization (G k))) _ d₂ i x) j := by
    intro d₁ d₂ i x j
    by_cases h : j = i
    · subst h; rw [@DirectSum.of_eq_same _ _ _ d₁, @DirectSum.of_eq_same _ _ _ d₂]
    · rw [@DirectSum.of_eq_of_ne _ _ _ d₁ _ _ _ h, @DirectSum.of_eq_of_ne _ _ _ d₂ _ _ _ h]
  apply AddMonoidHom.ext fun x ↦ DirectSum.ext fun j ↦ ?_
  obtain ⟨w, rfl⟩ := Group.Abelianization.exists_eq_ofMul_of x
  induction w using CoprodI.induction_on with
  | one => simp [abelianizationDirectSumAddEquiv]
  | of i g =>
    simpa [abelianizationDirectSumAddEquiv] using
      hd (Classical.decEq ι) ‹DecidableEq ι› i (Additive.ofMul (Group.Abelianization.of g)) j
  | mul u v hu hv =>
    rw [map_mul, ofMul_mul, map_add, map_add, DirectSum.add_apply, DirectSum.add_apply, hu, hv]

/-- Evaluating `PaperLib.Monoid.CoprodI.abelianizationDirectSumAddEquiv G` on the `i`-th factor
generator gives the corresponding `DirectSum.of` summand. -/
@[simp, grind =]
theorem abelianizationDirectSumAddEquiv_of {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] [DecidableEq ι] {i : ι} (g : G i) :
    abelianizationDirectSumAddEquiv G (Additive.ofMul (Group.Abelianization.of (of g))) =
      DirectSum.of (fun j ↦ Additive (Group.Abelianization (G j))) i
        (Additive.ofMul (Group.Abelianization.of g)) := by
  change (abelianizationDirectSumAddEquiv G).toAddMonoidHom
    (Additive.ofMul (Group.Abelianization.of (of g))) = _
  rw [abelianizationDirectSumAddEquiv_def]
  simp

/-- The `i`-th coordinate of `PaperLib.Monoid.CoprodI.abelianizationDirectSumAddEquiv G` applied to
an `i`-th factor generator `g : G i` is `Additive.ofMul (Abelianization.of g)`. -/
@[simp, grind =]
theorem abelianizationDirectSumAddEquiv_of_apply_same {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] {i : ι} (g : G i) :
    abelianizationDirectSumAddEquiv G (Additive.ofMul (Group.Abelianization.of (of g))) i =
      Additive.ofMul (Group.Abelianization.of g) := by
  classical
  simp

/-- The `j`-th coordinate of `PaperLib.Monoid.CoprodI.abelianizationDirectSumAddEquiv G` applied to
an `i`-th factor generator vanishes whenever `j ≠ i`. -/
@[simp, grind =]
theorem abelianizationDirectSumAddEquiv_of_apply_of_ne {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] {i j : ι} (g : G i) (h : j ≠ i) :
    abelianizationDirectSumAddEquiv G (Additive.ofMul (Group.Abelianization.of (of g))) j = 0 := by
  classical
  rw [abelianizationDirectSumAddEquiv_of, DirectSum.of_eq_of_ne _ _ _ h]

/-- Evaluating `(PaperLib.Monoid.CoprodI.abelianizationDirectSumAddEquiv G).symm` on
`DirectSum.of _ i x` recovers the image of `x` along the `i`-th factor inclusion. -/
@[simp, grind =]
theorem abelianizationDirectSumAddEquiv_symm_of {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] [DecidableEq ι] (i : ι) (x : Additive (Group.Abelianization (G i))) :
    (abelianizationDirectSumAddEquiv G).symm
        (DirectSum.of (fun j ↦ Additive (Group.Abelianization (G j))) i x) =
      Additive.ofMul (Group.Abelianization.map (of : G i →* CoprodI G) (Additive.toMul x)) := by
  apply (abelianizationDirectSumAddEquiv G).injective
  obtain ⟨g, rfl⟩ := Group.Abelianization.exists_eq_ofMul_of x
  simp

/-- Canonical multiplicative isomorphism from the abelianization of a finite indexed free product
`Monoid.CoprodI G` to the direct product `∀ i, Abelianization (G i)`. -/
noncomputable def abelianizationPiMulEquiv {ι : Type*} (G : ι → Type*) [Finite ι]
    [∀ i, Group (G i)] :
    Group.Abelianization (CoprodI G) ≃* ∀ i, Group.Abelianization (G i) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  exact
    { toFun := fun x i ↦ Additive.toMul (abelianizationDirectSumAddEquiv G (Additive.ofMul x) i)
      invFun := fun f ↦ Additive.toMul ((abelianizationDirectSumAddEquiv G).symm
        ((DirectSum.addEquivProd fun i ↦ Additive (Group.Abelianization (G i))).symm
          (fun i ↦ Additive.ofMul (f i))))
      left_inv := fun x ↦ by
        have hd : (DirectSum.addEquivProd fun i ↦ Additive (Group.Abelianization (G i))).symm
            (fun i ↦ abelianizationDirectSumAddEquiv G (Additive.ofMul x) i) =
            abelianizationDirectSumAddEquiv G (Additive.ofMul x) :=
          (DirectSum.addEquivProd _).symm_apply_apply _
        simp [hd]
      right_inv := fun f ↦ by
        ext i
        have hd : abelianizationDirectSumAddEquiv G
            ((abelianizationDirectSumAddEquiv G).symm
              ((DirectSum.addEquivProd fun j ↦ Additive (Group.Abelianization (G j))).symm
                (fun j ↦ Additive.ofMul (f j)))) i = Additive.ofMul (f i) := by
          rw [AddEquiv.apply_symm_apply]
          exact congr_fun
            ((DirectSum.addEquivProd fun j ↦ Additive (Group.Abelianization (G j))).apply_symm_apply
              (fun j ↦ Additive.ofMul (f j))) i
        simpa using congrArg Additive.toMul hd
      map_mul' := fun x y ↦ by
        ext i
        simp [ofMul_mul, toMul_add] }

/-- Coordinatewise characterization of `PaperLib.Monoid.CoprodI.abelianizationPiMulEquiv`. -/
theorem abelianizationPiMulEquiv_def {ι : Type*} (G : ι → Type*) [Finite ι]
    [∀ i, Group (G i)] (x : Group.Abelianization (CoprodI G)) (i : ι) :
    abelianizationPiMulEquiv G x i =
      Additive.toMul (abelianizationDirectSumAddEquiv G (Additive.ofMul x) i) := by
  rfl

/-- The `i`-th coordinate of `PaperLib.Monoid.CoprodI.abelianizationPiMulEquiv G` on an `i`-th
factor generator `g : G i` is `Abelianization.of g`. -/
@[simp, grind =]
theorem abelianizationPiMulEquiv_of_apply_same {ι : Type*} {G : ι → Type*} [Finite ι]
    [∀ i, Group (G i)] {i : ι} (g : G i) :
    abelianizationPiMulEquiv G (Group.Abelianization.of (of g)) i = Group.Abelianization.of g := by
  rw [abelianizationPiMulEquiv_def, abelianizationDirectSumAddEquiv_of_apply_same, toMul_ofMul]

/-- The `j`-th coordinate of `PaperLib.Monoid.CoprodI.abelianizationPiMulEquiv G` on an `i`-th
factor generator is `1` whenever `j ≠ i`. -/
@[simp, grind =]
theorem abelianizationPiMulEquiv_of_apply_of_ne {ι : Type*} {G : ι → Type*} [Finite ι]
    [∀ i, Group (G i)] {i j : ι} (g : G i) (h : j ≠ i) :
    abelianizationPiMulEquiv G (Group.Abelianization.of (of g)) j = 1 := by
  rw [abelianizationPiMulEquiv_def, abelianizationDirectSumAddEquiv_of_apply_of_ne g h, toMul_zero]

/-- An indexed free product `Monoid.CoprodI G` over an arbitrary index type `ι` is perfect if and
only if every factor `G i` is perfect. -/
theorem isPerfect_iff {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] :
    Group.IsPerfect (CoprodI G) ↔ ∀ i, Group.IsPerfect (G i) := by
  classical
  simp_rw [← Group.subsingleton_abelianization_iff_isPerfect]
  have h1 : Subsingleton (Group.Abelianization (CoprodI G)) ↔
      Subsingleton (⨁ i, Additive (Group.Abelianization (G i))) :=
    Additive.ofMul.subsingleton_congr.symm.trans
      (abelianizationDirectSumAddEquiv G).subsingleton_congr
  rw [h1]
  constructor
  · intro h i
    refine ⟨fun a b ↦ Additive.ofMul.injective ?_⟩
    exact DirectSum.of_injective (β := fun j ↦ Additive (Group.Abelianization (G j))) i
      (@Subsingleton.elim _ h _ _)
  · intro h
    have : ∀ i, Subsingleton (Additive (Group.Abelianization (G i))) := fun i ↦
      Additive.ofMul.subsingleton_congr.mp (h i)
    infer_instance

end PaperLib.Monoid.CoprodI

/-! ### Higman–Neumann–Neumann extensions -/

namespace PaperLib.HNNExtension

open _root_.HNNExtension (of t lift hom_ext lift_of lift_t equiv_eq_conj)

section RelSubgroup

variable {G : Type*} [Group G]

/-- The `φ`-coinvariant relation subgroup of `Abelianization G` associated to a partial isomorphism
`φ : A ≃* B` between subgroups `A, B ≤ G`, generated by `Abelianization.of (φ a) *
(Abelianization.of a)⁻¹` for `a : A`. -/
def abelianizationRelSubgroup (A B : Subgroup G) (φ : A ≃* B) :
    Subgroup (Group.Abelianization G) :=
  Subgroup.closure
    (Set.range fun a : A ↦ Group.Abelianization.of (φ a : G) * (Group.Abelianization.of (a : G))⁻¹)

/-- Definitional characterization of `PaperLib.HNNExtension.abelianizationRelSubgroup`. -/
theorem abelianizationRelSubgroup_def (A B : Subgroup G) (φ : A ≃* B) :
    abelianizationRelSubgroup A B φ =
      Subgroup.closure
        (Set.range fun a : A ↦ Group.Abelianization.of (φ a : G)
          * (Group.Abelianization.of (a : G))⁻¹) := by
  rfl

/-- `PaperLib.HNNExtension.abelianizationRelSubgroup A B φ` is normal in the commutative group
`Abelianization G`. -/
instance instNormalAbelianizationRelSubgroup (A B : Subgroup G) (φ : A ≃* B) :
    (abelianizationRelSubgroup A B φ).Normal :=
  inferInstance

/-- For every `a : A`, the ratio `Abelianization.of (φ a) * (Abelianization.of a)⁻¹` belongs to
`PaperLib.HNNExtension.abelianizationRelSubgroup A B φ`. -/
theorem mul_inv_mem_abelianizationRelSubgroup {A B : Subgroup G} (φ : A ≃* B) (a : A) :
    Group.Abelianization.of (φ a : G) * (Group.Abelianization.of (a : G))⁻¹ ∈
      abelianizationRelSubgroup A B φ :=
  Subgroup.subset_closure (Set.mem_range_self a)

/-- A group homomorphism `f : Abelianization G →* M` annihilates
`PaperLib.HNNExtension.abelianizationRelSubgroup A B φ` if and only if `f` equalizes the classes of
`φ a` and `a` for every `a : A`. -/
@[grind =]
theorem abelianizationRelSubgroup_le_ker_iff {M : Type*} [Group M]
    {A B : Subgroup G} {φ : A ≃* B} {f : Group.Abelianization G →* M} :
    abelianizationRelSubgroup A B φ ≤ f.ker ↔
      ∀ a : A, f (Group.Abelianization.of (φ a : G)) = f (Group.Abelianization.of (a : G)) := by
  simp [abelianizationRelSubgroup_def, Subgroup.closure_le, Set.range_subset_iff, mul_inv_eq_one]

/-- For the identity partial automorphism `MulEquiv.refl A` on `A ≤ G`, the HNN relation subgroup
`PaperLib.HNNExtension.abelianizationRelSubgroup A A (MulEquiv.refl A)` is trivial. -/
@[simp, grind =]
theorem abelianizationRelSubgroup_refl (A : Subgroup G) :
    abelianizationRelSubgroup A A (MulEquiv.refl A) = ⊥ := by
  rw [eq_bot_iff, abelianizationRelSubgroup_def, Subgroup.closure_le]
  rintro _ ⟨a, rfl⟩
  simp

end RelSubgroup

private theorem abelianizationMulEquiv_rel_compat {G : Type*} [Group G] {A B : Subgroup G}
    (φ : A ≃* B) (a : A) :
    (1, Multiplicative.ofAdd (1 : ℤ)) *
        ((MonoidHom.inl (Group.Abelianization G ⧸ abelianizationRelSubgroup A B φ)
          (Multiplicative ℤ)).comp
          ((QuotientGroup.mk' (abelianizationRelSubgroup A B φ)).comp Group.Abelianization.of))
          (a : G) =
      ((MonoidHom.inl (Group.Abelianization G ⧸ abelianizationRelSubgroup A B φ)
        (Multiplicative ℤ)).comp
        ((QuotientGroup.mk' (abelianizationRelSubgroup A B φ)).comp Group.Abelianization.of))
        (φ a : G) * (1, Multiplicative.ofAdd (1 : ℤ)) := by
  ext
  · simp only [MonoidHom.comp_apply, MonoidHom.inl_apply, Prod.fst_mul, one_mul, mul_one,
      QuotientGroup.mk'_apply]
    exact (QuotientGroup.eq.mpr (by
      have hmem := mul_inv_mem_abelianizationRelSubgroup φ a
      simpa [mul_comm] using (abelianizationRelSubgroup A B φ).inv_mem hmem)).symm
  · simp

section GeneralExplicit

variable (G : Type*) [Group G] (A B : Subgroup G) (φ : A ≃* B)

/-- The canonical stable-letter exponent homomorphism `HNNExtension G A B φ →* Multiplicative ℤ`
sending `of g ↦ 1` for `g : G` and `t ↦ Multiplicative.ofAdd 1`. -/
def exponentHom : _root_.HNNExtension G A B φ →* Multiplicative ℤ :=
  lift 1 (Multiplicative.ofAdd 1) (fun _ ↦ by simp)

/-- Definitional characterization of `PaperLib.HNNExtension.exponentHom` via
`HNNExtension.lift`. -/
theorem exponentHom_def :
    exponentHom G A B φ = lift 1 (Multiplicative.ofAdd 1) (fun _ ↦ by simp) := by
  rfl

/-- Canonical multiplicative isomorphism from the abelianization of `HNNExtension G A B φ` to the
product `(Abelianization G ⧸ abelianizationRelSubgroup A B φ) × Multiplicative ℤ`. -/
def abelianizationMulEquiv :
    Group.Abelianization (_root_.HNNExtension G A B φ) ≃*
      (Group.Abelianization G ⧸ abelianizationRelSubgroup A B φ) × Multiplicative ℤ :=
  MonoidHom.toMulEquiv
    (Group.Abelianization.lift (lift
      ((MonoidHom.inl (Group.Abelianization G ⧸ abelianizationRelSubgroup A B φ)
        (Multiplicative ℤ)).comp
        ((QuotientGroup.mk' (abelianizationRelSubgroup A B φ)).comp Group.Abelianization.of))
      (1, Multiplicative.ofAdd 1)
      (abelianizationMulEquiv_rel_compat φ)))
    ((QuotientGroup.lift (abelianizationRelSubgroup A B φ)
        (Group.Abelianization.map (of : G →* _root_.HNNExtension G A B φ))
        (abelianizationRelSubgroup_le_ker_iff.mpr fun a ↦ by
          simp [equiv_eq_conj, mul_assoc])).coprod
      (zpowersHom (Group.Abelianization (_root_.HNNExtension G A B φ))
        (Group.Abelianization.of t)))
    (Group.Abelianization.hom_ext _ _ (hom_ext
      (by ext g; simp [lift_of])
      (by simp [lift_t])))
    (MonoidHom.ext fun ⟨q, m⟩ ↦ by
      induction q using QuotientGroup.induction_on with | _ u =>
      obtain ⟨g, rfl⟩ := Group.Abelianization.surjective_of _ u
      obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective m
      ext
      · simp [lift_t]
      · simp [lift_t, ← ofAdd_zsmul])

/-- Underlying homomorphism characterization of `PaperLib.HNNExtension.abelianizationMulEquiv`. -/
theorem abelianizationMulEquiv_def :
    (abelianizationMulEquiv G A B φ).toMonoidHom =
      Group.Abelianization.lift (lift
        ((MonoidHom.inl (Group.Abelianization G ⧸ abelianizationRelSubgroup A B φ)
          (Multiplicative ℤ)).comp
          ((QuotientGroup.mk' (abelianizationRelSubgroup A B φ)).comp Group.Abelianization.of))
        (1, Multiplicative.ofAdd 1)
        (fun a ↦ by
          ext
          · simp only [MonoidHom.comp_apply, MonoidHom.inl_apply, Prod.fst_mul, one_mul, mul_one,
              QuotientGroup.mk'_apply]
            exact (QuotientGroup.eq.mpr (by
              have hmem := mul_inv_mem_abelianizationRelSubgroup φ a
              simpa [mul_comm] using (abelianizationRelSubgroup A B φ).inv_mem hmem)).symm
          · simp)) := by
  rfl

end GeneralExplicit

section GeneralImplicit

variable {G : Type*} [Group G] {A B : Subgroup G} {φ : A ≃* B}

/-- `PaperLib.HNNExtension.exponentHom G A B φ` vanishes on every base element `of g`. -/
@[simp, grind =]
theorem exponentHom_of (g : G) :
    exponentHom G A B φ (of g) = 1 := by
  rw [exponentHom_def, lift_of, MonoidHom.one_apply]

/-- `PaperLib.HNNExtension.exponentHom G A B φ` sends the stable letter `t` to
`Multiplicative.ofAdd 1`. -/
@[simp, grind =]
theorem exponentHom_t :
    exponentHom G A B φ t = Multiplicative.ofAdd 1 := by
  rw [exponentHom_def, lift_t]

/-- `PaperLib.HNNExtension.exponentHom G A B φ` sends `t ^ n` to `Multiplicative.ofAdd n`. -/
@[simp, grind =]
theorem exponentHom_t_zpow (n : ℤ) :
    exponentHom G A B φ (t ^ n) = Multiplicative.ofAdd n := by
  rw [map_zpow, exponentHom_t, ← ofAdd_zsmul, smul_eq_mul, mul_one]

/-- Evaluating `PaperLib.HNNExtension.abelianizationMulEquiv G A B φ` on
`Abelianization.of (of g)` gives `(QuotientGroup.mk (Abelianization.of g), 1)`. -/
@[simp, grind =]
theorem abelianizationMulEquiv_of_of (g : G) :
    abelianizationMulEquiv G A B φ (Group.Abelianization.of (of g)) =
      (QuotientGroup.mk (Group.Abelianization.of g), 1) := by
  change (abelianizationMulEquiv G A B φ).toMonoidHom (Group.Abelianization.of (of g)) = _
  rw [abelianizationMulEquiv_def, Group.Abelianization.lift_apply_of, lift_of]
  rfl

/-- Evaluating `PaperLib.HNNExtension.abelianizationMulEquiv G A B φ` on `Abelianization.of t`
gives `(1, Multiplicative.ofAdd 1)`. -/
@[simp, grind =]
theorem abelianizationMulEquiv_of_t :
    abelianizationMulEquiv G A B φ (Group.Abelianization.of t) = (1, Multiplicative.ofAdd 1) := by
  change (abelianizationMulEquiv G A B φ).toMonoidHom (Group.Abelianization.of t) = _
  rw [abelianizationMulEquiv_def, Group.Abelianization.lift_apply_of, lift_t]

/-- Evaluating `(PaperLib.HNNExtension.abelianizationMulEquiv G A B φ).symm` on
`(QuotientGroup.mk (Abelianization.of g), Multiplicative.ofAdd n)`. -/
@[simp, grind =]
theorem abelianizationMulEquiv_symm_mk_ofAdd (g : G) (n : ℤ) :
    (abelianizationMulEquiv G A B φ).symm
        (QuotientGroup.mk (Group.Abelianization.of g), Multiplicative.ofAdd n) =
      Group.Abelianization.of (of g) * Group.Abelianization.of t ^ n := by
  rfl

/-- Every HNN extension has infinite abelianization. -/
scoped instance instInfiniteAbelianization :
    Infinite (Group.Abelianization (_root_.HNNExtension G A B φ)) :=
  Infinite.of_surjective
    ((MonoidHom.snd _ _).comp (abelianizationMulEquiv G A B φ).toMonoidHom)
    (Prod.snd_surjective.comp (abelianizationMulEquiv G A B φ).surjective)

/-- Every HNN extension has nontrivial abelianization. -/
scoped instance instNontrivialAbelianization :
    Nontrivial (Group.Abelianization (_root_.HNNExtension G A B φ)) :=
  inferInstance

end GeneralImplicit

section GeneralSurjectiveAndPerfect

variable (G : Type*) [Group G] (A B : Subgroup G) (φ : A ≃* B)

/-- The stable-letter exponent homomorphism `PaperLib.HNNExtension.exponentHom G A B φ` is
surjective. -/
theorem exponentHom_surjective :
    Function.Surjective (exponentHom G A B φ) := fun m ↦
  ⟨t ^ Multiplicative.toAdd m, by simp⟩

/-- No HNN extension is a perfect group. -/
theorem not_isPerfect :
    ¬ Group.IsPerfect (_root_.HNNExtension G A B φ) := by
  rw [← Group.subsingleton_abelianization_iff_isPerfect]
  exact not_subsingleton (Group.Abelianization (_root_.HNNExtension G A B φ))

end GeneralSurjectiveAndPerfect

section ReflExplicit

variable (G : Type*) [Group G] (A : Subgroup G)

/-- Canonical multiplicative isomorphism `Abelianization (HNNExtension G A A (MulEquiv.refl A)) ≃*
Abelianization G × Multiplicative ℤ` for an HNN extension along the identity of `A ≤ G`. -/
def abelianizationMulEquivOfRefl :
    Group.Abelianization (_root_.HNNExtension G A A (MulEquiv.refl A)) ≃*
      Group.Abelianization G × Multiplicative ℤ :=
  MonoidHom.toMulEquiv
    (Group.Abelianization.lift (lift
      ((MonoidHom.inl (Group.Abelianization G) (Multiplicative ℤ)).comp Group.Abelianization.of)
      (1, Multiplicative.ofAdd 1)
      (fun _ ↦ by simp)))
    ((Group.Abelianization.map (of : G →* _root_.HNNExtension G A A (MulEquiv.refl A))).coprod
      (zpowersHom (Group.Abelianization (_root_.HNNExtension G A A (MulEquiv.refl A)))
        (Group.Abelianization.of t)))
    (Group.Abelianization.hom_ext _ _ (hom_ext
      (by ext g; simp [lift_of])
      (by simp [lift_t])))
    (MonoidHom.ext fun ⟨u, m⟩ ↦ by
      obtain ⟨g, rfl⟩ := Group.Abelianization.surjective_of _ u
      obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective m
      ext
      · simp [lift_t]
      · simp [lift_t, ← ofAdd_zsmul])

/-- Underlying homomorphism characterization of
`PaperLib.HNNExtension.abelianizationMulEquivOfRefl`. -/
theorem abelianizationMulEquivOfRefl_def :
    (abelianizationMulEquivOfRefl G A).toMonoidHom =
      Group.Abelianization.lift (lift
        ((MonoidHom.inl (Group.Abelianization G) (Multiplicative ℤ)).comp Group.Abelianization.of)
        (1, Multiplicative.ofAdd 1)
        (fun _ ↦ by simp)) := by
  rfl

end ReflExplicit

section ReflImplicit

variable {G : Type*} [Group G] {A : Subgroup G}

/-- Evaluating `PaperLib.HNNExtension.abelianizationMulEquivOfRefl G A` on
`Abelianization.of (of g)` gives `(Abelianization.of g, 1)`. -/
@[simp, grind =]
theorem abelianizationMulEquivOfRefl_of_of (g : G) :
    abelianizationMulEquivOfRefl G A (Group.Abelianization.of (of g)) =
      (Group.Abelianization.of g, 1) := by
  change (abelianizationMulEquivOfRefl G A).toMonoidHom (Group.Abelianization.of (of g)) = _
  rw [abelianizationMulEquivOfRefl_def, Group.Abelianization.lift_apply_of, lift_of]
  rfl

/-- Evaluating `PaperLib.HNNExtension.abelianizationMulEquivOfRefl G A` on `Abelianization.of t`
gives `(1, Multiplicative.ofAdd 1)`. -/
@[simp, grind =]
theorem abelianizationMulEquivOfRefl_of_t :
    abelianizationMulEquivOfRefl G A (Group.Abelianization.of t) =
      (1, Multiplicative.ofAdd 1) := by
  change (abelianizationMulEquivOfRefl G A).toMonoidHom (Group.Abelianization.of t) = _
  rw [abelianizationMulEquivOfRefl_def, Group.Abelianization.lift_apply_of, lift_t]

/-- Evaluating `(PaperLib.HNNExtension.abelianizationMulEquivOfRefl G A).symm` on
`(u, Multiplicative.ofAdd n)` gives `Abelianization.map of u * Abelianization.of t ^ n`. -/
@[simp, grind =]
theorem abelianizationMulEquivOfRefl_symm_apply
    (u : Group.Abelianization G) (n : ℤ) :
    (abelianizationMulEquivOfRefl G A).symm (u, Multiplicative.ofAdd n) =
      Group.Abelianization.map of u * Group.Abelianization.of t ^ n := by
  rfl

end ReflImplicit

section BaumslagSolitarDoubling

/-- The subgroup of squares in `Multiplicative ℤ`, corresponding to `2ℤ ≤ ℤ`. -/
def sqSubgroup : Subgroup (Multiplicative ℤ) :=
  (powMonoidHom 2 : Multiplicative ℤ →* Multiplicative ℤ).range

/-- Definitional characterization of `PaperLib.HNNExtension.sqSubgroup`. -/
theorem sqSubgroup_def :
    sqSubgroup = (powMonoidHom 2 : Multiplicative ℤ →* Multiplicative ℤ).range := by
  rfl

/-- Membership criterion for `PaperLib.HNNExtension.sqSubgroup`: `x` lies in `sqSubgroup` if and
only if `x = y ^ 2` for some `y : Multiplicative ℤ`. -/
@[grind =]
theorem mem_sqSubgroup_iff {x : Multiplicative ℤ} :
    x ∈ sqSubgroup ↔ ∃ y : Multiplicative ℤ, y ^ 2 = x :=
  Iff.rfl

/-- The doubling isomorphism `(⊤ : Subgroup (Multiplicative ℤ)) ≃* sqSubgroup` sending `x ↦ x ^ 2`
(additively `k ↦ 2k` from `ℤ` onto `2ℤ`). -/
def topEquivSqSubgroup : (⊤ : Subgroup (Multiplicative ℤ)) ≃* sqSubgroup where
  toFun a := ⟨(a : Multiplicative ℤ) ^ 2, ⟨a, rfl⟩⟩
  invFun b := ⟨Multiplicative.ofAdd (Multiplicative.toAdd (b : Multiplicative ℤ) / 2), trivial⟩
  left_inv a := by
    ext
    apply Multiplicative.toAdd.injective
    simp
  right_inv b := by
    rcases b with ⟨_, ⟨x, rfl⟩⟩
    ext
    apply Multiplicative.toAdd.injective
    simp
  map_mul' a₁ a₂ := by
    ext
    simp [mul_pow]

/-- Underlying value in `Multiplicative ℤ` of `PaperLib.HNNExtension.topEquivSqSubgroup a` is
`a ^ 2`. -/
@[simp, grind =]
theorem topEquivSqSubgroup_apply_coe (a : (⊤ : Subgroup (Multiplicative ℤ))) :
    (topEquivSqSubgroup a : Multiplicative ℤ) = (a : Multiplicative ℤ) ^ 2 := by
  rfl

/-- For the Baumslag–Solitar doubling partial isomorphism `topEquivSqSubgroup` on
`Multiplicative ℤ`, the relation subgroup `abelianizationRelSubgroup ⊤ sqSubgroup
topEquivSqSubgroup` is the whole abelianization. -/
@[simp, grind =]
theorem abelianizationRelSubgroup_top_sqSubgroup :
    abelianizationRelSubgroup (⊤ : Subgroup (Multiplicative ℤ)) sqSubgroup
      topEquivSqSubgroup = ⊤ := by
  rw [eq_top_iff]
  intro u _
  obtain ⟨g, rfl⟩ := Group.Abelianization.surjective_of _ u
  have hgen : Group.Abelianization.of (Multiplicative.ofAdd (1 : ℤ)) ∈
      abelianizationRelSubgroup (⊤ : Subgroup (Multiplicative ℤ)) sqSubgroup
        topEquivSqSubgroup := by
    have hm := mul_inv_mem_abelianizationRelSubgroup topEquivSqSubgroup
      ⟨Multiplicative.ofAdd 1, trivial⟩
    simpa [topEquivSqSubgroup_apply_coe, sq] using hm
  have hg : g = Multiplicative.ofAdd 1 ^ Multiplicative.toAdd g := by
    apply Multiplicative.toAdd.injective
    simp [← ofAdd_zsmul]
  rw [hg, map_zpow]
  exact Subgroup.zpow_mem _ hgen _

/-- In the Baumslag–Solitar doubling HNN extension `BS(1, 2)` on `Multiplicative ℤ`, the base
coinvariant quotient `Abelianization (Multiplicative ℤ) ⧸ abelianizationRelSubgroup ⊤ sqSubgroup
topEquivSqSubgroup` is trivial. -/
instance instSubsingletonQuotientTopSqSubgroup :
    Subsingleton
      (Group.Abelianization (Multiplicative ℤ) ⧸
        abelianizationRelSubgroup (⊤ : Subgroup (Multiplicative ℤ)) sqSubgroup
          topEquivSqSubgroup) := by
  refine ⟨fun x y ↦ ?_⟩
  induction x using QuotientGroup.induction_on with | _ _ =>
  induction y using QuotientGroup.induction_on with | _ _ =>
  apply QuotientGroup.eq.mpr
  rw [abelianizationRelSubgroup_top_sqSubgroup]
  trivial

/-- Canonical multiplicative isomorphism identifying the abelianization of the Baumslag–Solitar
doubling HNN extension `HNNExtension (Multiplicative ℤ) ⊤ sqSubgroup topEquivSqSubgroup` with
`Multiplicative ℤ` via the stable-letter exponent. -/
def abelianizationBaumslagSolitarTwoMulEquiv :
    Group.Abelianization
        (_root_.HNNExtension (Multiplicative ℤ) ⊤ sqSubgroup topEquivSqSubgroup) ≃*
      Multiplicative ℤ :=
  (abelianizationMulEquiv (Multiplicative ℤ) ⊤ sqSubgroup topEquivSqSubgroup).trans
    { toFun := Prod.snd
      invFun := fun m ↦ (1, m)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }

/-- The underlying homomorphism of `PaperLib.HNNExtension.abelianizationBaumslagSolitarTwoMulEquiv`
equals `Abelianization.lift (exponentHom (Multiplicative ℤ) ⊤ sqSubgroup topEquivSqSubgroup)`. -/
theorem abelianizationBaumslagSolitarTwoMulEquiv_def :
    abelianizationBaumslagSolitarTwoMulEquiv.toMonoidHom =
      Group.Abelianization.lift
        (exponentHom (Multiplicative ℤ) ⊤ sqSubgroup topEquivSqSubgroup) :=
  Group.Abelianization.hom_ext _ _ (hom_ext
    (MonoidHom.ext fun g ↦ by simp [abelianizationBaumslagSolitarTwoMulEquiv])
    (by simp [abelianizationBaumslagSolitarTwoMulEquiv]))

/-- `PaperLib.HNNExtension.abelianizationBaumslagSolitarTwoMulEquiv` annihilates every base class
`Abelianization.of (of g)`. -/
@[simp, grind =]
theorem abelianizationBaumslagSolitarTwoMulEquiv_of_of (g : Multiplicative ℤ) :
    abelianizationBaumslagSolitarTwoMulEquiv (Group.Abelianization.of (of g)) = 1 := by
  simp [abelianizationBaumslagSolitarTwoMulEquiv]

/-- `PaperLib.HNNExtension.abelianizationBaumslagSolitarTwoMulEquiv` sends the stable-letter class
`Abelianization.of t` to `Multiplicative.ofAdd 1`. -/
@[simp, grind =]
theorem abelianizationBaumslagSolitarTwoMulEquiv_of_t :
    abelianizationBaumslagSolitarTwoMulEquiv (Group.Abelianization.of t) =
      Multiplicative.ofAdd 1 := by
  simp [abelianizationBaumslagSolitarTwoMulEquiv]

/-- `PaperLib.HNNExtension.abelianizationBaumslagSolitarTwoMulEquiv.symm` sends
`Multiplicative.ofAdd n` to `Abelianization.of t ^ n`. -/
@[simp, grind =]
theorem abelianizationBaumslagSolitarTwoMulEquiv_symm_ofAdd (n : ℤ) :
    abelianizationBaumslagSolitarTwoMulEquiv.symm (Multiplicative.ofAdd n) =
      Group.Abelianization.of t ^ n := by
  apply abelianizationBaumslagSolitarTwoMulEquiv.injective
  simp [← ofAdd_zsmul]

end BaumslagSolitarDoubling

end PaperLib.HNNExtension
