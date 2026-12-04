/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import PaperLib.LinearAlgebra.End.Projective
public import PaperLib.RepresentationTheory.Maschke.SemisimpleIsotypic.MaschkeIsotypicProjectors
public import PaperLib.RepresentationTheory.Rep.CoinvariantSplitting
public import TauCeti.Algebra.MonoidAlgebra.Augmentation

/-!
# Maschke Section Averaging and Invariant Splitting over Commutative Rings

Let $R$ be a commutative ring, let $G$ be a finite group with $|G| \in R^\times$, and let
$\rho : G \to \mathrm{Aut}_R(V)$ and $\sigma : G \to \mathrm{Aut}_R(W)$ be $R$-linear
representations of $G$. Whenever a $G$-equivariant $R$-linear map $f : V \to_{R[G]} W$ admits an
$R$-linear (not necessarily $G$-equivariant) right inverse $s_0 : W \to_R V$, Maschke averaging
produces a $G$-equivariant right inverse $\overline{s}_0 : W \to_{R[G]} V$. Restricting to
$G$-invariant submodules $V^G$ and $W^G$ yields an $R$-linear split surjection
$f^G : V^G \to_R W^G$, direct-sum splitting $W^G \times \ker(f^G) \simeq_R V^G$, finite
cardinality factorization, and base-change preservation under $A \otimes_R (-)$. All results
compile `sorry`-free under standard Lean axioms.

## Main definitions

* `PaperLib.RepresentationTheory.invariantsHom`: functorial restriction of a $G$-equivariant
  intertwining map to $G$-invariant submodules $\rho.\mathrm{invariants} \to_R
  \sigma.\mathrm{invariants}$.
* `PaperLib.RepresentationTheory.equivProdKerOfLinearSection`: $G$-equivariant direct-sum
  equivalence $(\ker f) \times \sigma \simeq_G \rho$ induced by Maschke averaging an $R$-linear
  section.
* `PaperLib.RepresentationTheory.invariantsSplitEquiv`: canonical $R$-linear direct-sum splitting
  $\sigma.\mathrm{invariants} \times \ker(f^G) \simeq_R \rho.\mathrm{invariants}$.
* `PaperLib.RepresentationTheory.leftRegularAugmentation`: $G$-equivariant augmentation map from
  the left regular representation to the trivial representation on $R$.

## Main results

* `PaperLib.RepresentationTheory.comp_maschkeAverage_eq_id`,
  `PaperLib.RepresentationTheory.maschkeAverage_comp_eq_id`,
  `PaperLib.RepresentationTheory.exists_equivariant_section_of_linear_section`,
  `PaperLib.RepresentationTheory.exists_equivariant_retraction_of_linear_retraction`: Maschke
  averaging of arbitrary $R$-linear right and left inverses into $G$-equivariant ones.
* `PaperLib.RepresentationTheory.invariantsHom_comp_maschkeAverage_eq_id`,
  `PaperLib.RepresentationTheory.surjective_invariantsHom_of_linear_section`,
  `PaperLib.RepresentationTheory.ker_invariantsHom_eq_bot_iff`,
  `PaperLib.RepresentationTheory.natCard_invariants_eq_mul_ker`,
  `PaperLib.RepresentationTheory.baseChange_invariantsHom_splitting`: descent of split
  surjections onto $G$-invariants, kernel-triviality characterization, finite-module cardinality
  factorization, and base-change stability.
* `PaperLib.RepresentationTheory.split_zmodThree_leftRegular_prod_trivial`,
  `PaperLib.RepresentationTheory.invariantsHom_leftRegularAugmentation_zmodTwo`,
  `PaperLib.RepresentationTheory.not_surjective_invariantsHom_leftRegularAugmentation_zmodTwo`,
  `PaperLib.RepresentationTheory.not_exists_equivariant_section_leftRegularAugmentation_zmodTwo`:
  non-modular splitting realization over $\mathbb{Z}/3\mathbb{Z}$ and modular sharpness failure over
  $\mathbb{Z}/2\mathbb{Z}$.

## References

* Jean-Pierre Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics,
  vol. 42, Springer-Verlag, 1977, DOI `10.1007/978-1-4684-9458-7`.
* Charles W. Curtis and Irving Reiner, *Methods of Representation Theory, with Applications to
  Finite Groups and Orders, Vol. I*, John Wiley & Sons, 1981, ISBN `0471189944`.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics, vol. 189,
  Springer, 1999, DOI `10.1007/978-1-4612-0525-8`.
-/

public section

open scoped TensorProduct
open RepresentationTheory.InvariantMaschke

namespace PaperLib.RepresentationTheory

/-! ### 1. Functoriality of Invariants under Equivariant Linear Maps -/

section InvariantsHom

variable {R G V W U : Type*} [CommRing R] [Group G]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U]

/-- Restriction of a $G$-equivariant $R$-linear map $f : \rho \to_G \sigma$ to an $R$-linear
homomorphism $f^G : V^G \to_R W^G$ between $G$-invariant submodules. -/
@[expose]
noncomputable def invariantsHom {ρ : Representation R G V} {σ : Representation R G W}
    (f : ρ.IntertwiningMap σ) : ρ.invariants →ₗ[R] σ.invariants :=
  f.toLinearMap.restrict fun _ hv ↦ f.apply_mem_invariants hv

/-- Definitional expansion of `PaperLib.RepresentationTheory.invariantsHom`. -/
theorem invariantsHom_def {ρ : Representation R G V} {σ : Representation R G W}
    (f : ρ.IntertwiningMap σ) :
    invariantsHom f = f.toLinearMap.restrict fun _ hv ↦ f.apply_mem_invariants hv :=
  rfl

/-- Coerced evaluation of `PaperLib.RepresentationTheory.invariantsHom` on an invariant vector. -/
@[simp, grind =]
theorem coe_invariantsHom_apply {ρ : Representation R G V} {σ : Representation R G W}
    (f : ρ.IntertwiningMap σ) (v : ρ.invariants) :
    (invariantsHom f v : W) = f v.1 :=
  rfl

/-- `invariantsHom` maps the identity intertwining map to `LinearMap.id`. -/
@[simp]
theorem invariantsHom_id (ρ : Representation R G V) :
    invariantsHom (Representation.IntertwiningMap.id ρ) = LinearMap.id := by
  ext v
  rfl

/-- Functoriality of `invariantsHom` under composition of intertwining maps. -/
@[simp]
theorem invariantsHom_comp {ρ : Representation R G V} {σ : Representation R G W}
    {τ : Representation R G U} (g : σ.IntertwiningMap τ) (f : ρ.IntertwiningMap σ) :
    invariantsHom (g.comp f) = (invariantsHom g).comp (invariantsHom f) := by
  ext v
  rfl

end InvariantsHom

/-! ### 2. Maschke Averaging of Linear Sections and Retractions -/

section MaschkeSectionAveraging

variable {R G V W : Type*} [CommRing R] [Group G] [Fintype G]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- If $f : \rho \to_G \sigma$ is $G$-equivariant, $|G| \in R^\times$, and $s_0 : W \to_R V$ is an
$R$-linear right inverse ($f \circ s_0 = \mathrm{id}_W$), then the Maschke average of $s_0$ is a
$G$-equivariant right inverse of $f$. -/
theorem comp_maschkeAverage_eq_id (hG : IsUnit (Fintype.card G : R))
    {ρ : Representation R G V} {σ : Representation R G W}
    (f : ρ.IntertwiningMap σ) (s₀ : W →ₗ[R] V) (hsplit : f.toLinearMap ∘ₗ s₀ = LinearMap.id) :
    f.comp (maschkeAverage hG σ ρ s₀) = Representation.IntertwiningMap.id σ := by
  rw [← maschkeAverage_comp_left hG f s₀, hsplit, maschkeAverage_id]

/-- Dual retraction averaging: if $i : \rho \to_G \sigma$ is $G$-equivariant, $|G| \in R^\times$,
and $r_0 : W \to_R V$ is an $R$-linear left inverse ($r_0 \circ i = \mathrm{id}_V$), then the
Maschke average of $r_0$ is a $G$-equivariant left inverse of $i$. -/
theorem maschkeAverage_comp_eq_id (hG : IsUnit (Fintype.card G : R))
    {ρ : Representation R G V} {σ : Representation R G W}
    (i : ρ.IntertwiningMap σ) (r₀ : W →ₗ[R] V) (hret : r₀ ∘ₗ i.toLinearMap = LinearMap.id) :
    (maschkeAverage hG σ ρ r₀).comp i = Representation.IntertwiningMap.id ρ := by
  rw [← maschkeAverage_comp_right hG r₀ i, hret, maschkeAverage_id]

/-- Whenever $|G| \in R^\times$, any $G$-equivariant $R$-linear map admitting an $R$-linear right
inverse admits a $G$-equivariant right inverse. -/
theorem exists_equivariant_section_of_linear_section (hG : IsUnit (Fintype.card G : R))
    {ρ : Representation R G V} {σ : Representation R G W} (f : ρ.IntertwiningMap σ)
    (hsec : ∃ s₀ : W →ₗ[R] V, f.toLinearMap ∘ₗ s₀ = LinearMap.id) :
    ∃ s : σ.IntertwiningMap ρ, f.comp s = Representation.IntertwiningMap.id σ :=
  let ⟨s₀, hs₀⟩ := hsec
  ⟨maschkeAverage hG σ ρ s₀, comp_maschkeAverage_eq_id hG f s₀ hs₀⟩

/-- Whenever $|G| \in R^\times$, any $G$-equivariant $R$-linear map admitting an $R$-linear left
inverse admits a $G$-equivariant left inverse. -/
theorem exists_equivariant_retraction_of_linear_retraction (hG : IsUnit (Fintype.card G : R))
    {ρ : Representation R G V} {σ : Representation R G W} (i : ρ.IntertwiningMap σ)
    (hret : ∃ r₀ : W →ₗ[R] V, r₀ ∘ₗ i.toLinearMap = LinearMap.id) :
    ∃ r : σ.IntertwiningMap ρ, r.comp i = Representation.IntertwiningMap.id ρ :=
  let ⟨r₀, hr₀⟩ := hret
  ⟨maschkeAverage hG σ ρ r₀, maschkeAverage_comp_eq_id hG i r₀ hr₀⟩

/-- Equivariant direct-sum equivalence $(\ker f) \times \sigma \simeq_G \rho$ induced by Maschke
averaging an $R$-linear right inverse $s_0$ of $f : \rho \to_G \sigma$ when $|G| \in R^\times$. -/
@[expose]
noncomputable def equivProdKerOfLinearSection (hG : IsUnit (Fintype.card G : R))
    {ρ : Representation R G V} {σ : Representation R G W}
    (f : ρ.IntertwiningMap σ) (s₀ : W →ₗ[R] V) (hsplit : f.toLinearMap ∘ₗ s₀ = LinearMap.id) :
    (f.ker.toRepresentation.prod σ).Equiv ρ :=
  Representation.splitExactEquivProd ⟨f.ker.toSubmodule.subtype, fun _ ↦ rfl⟩ f
    (maschkeAverage hG σ ρ s₀) (comp_maschkeAverage_eq_id hG f s₀ hsplit) Subtype.val_injective
    (Submodule.range_subtype f.ker.toSubmodule)

/-- Pointwise evaluation of `equivProdKerOfLinearSection`. -/
@[simp, grind =]
theorem equivProdKerOfLinearSection_apply (hG : IsUnit (Fintype.card G : R))
    {ρ : Representation R G V} {σ : Representation R G W}
    (f : ρ.IntertwiningMap σ) (s₀ : W →ₗ[R] V) (hsplit : f.toLinearMap ∘ₗ s₀ = LinearMap.id)
    (p : f.ker × W) :
    equivProdKerOfLinearSection hG f s₀ hsplit p = (p.1 : V) + maschkeAverage hG σ ρ s₀ p.2 :=
  Representation.splitExactEquivProd_apply ⟨f.ker.toSubmodule.subtype, fun _ ↦ rfl⟩ f
    (maschkeAverage hG σ ρ s₀) (comp_maschkeAverage_eq_id hG f s₀ hsplit) Subtype.val_injective
    (Submodule.range_subtype f.ker.toSubmodule) p

/-- Second coordinate of the inverse of `equivProdKerOfLinearSection`. -/
@[simp, grind =]
theorem snd_equivProdKerOfLinearSection_symm_apply (hG : IsUnit (Fintype.card G : R))
    {ρ : Representation R G V} {σ : Representation R G W}
    (f : ρ.IntertwiningMap σ) (s₀ : W →ₗ[R] V) (hsplit : f.toLinearMap ∘ₗ s₀ = LinearMap.id)
    (v : V) :
    ((equivProdKerOfLinearSection hG f s₀ hsplit).symm v).2 = f v :=
  Representation.snd_splitExactEquivProd_symm_apply ⟨f.ker.toSubmodule.subtype, fun _ ↦ rfl⟩ f
    (maschkeAverage hG σ ρ s₀) (comp_maschkeAverage_eq_id hG f s₀ hsplit) Subtype.val_injective
    (Submodule.range_subtype f.ker.toSubmodule) v

end MaschkeSectionAveraging

/-! ### 3. Descent to $G$-Invariants and Base-Change Preservation -/

section InvariantDescent

variable {R G V W : Type*} [CommRing R] [Group G] [Fintype G]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Restricting `maschkeAverage hG σ ρ s₀` to $G$-invariants gives an $R$-linear right inverse of
`invariantsHom f` on $W^G \to_R V^G$, whenever $f \circ s_0 = \mathrm{id}_W$ and
$|G| \in R^\times$. -/
theorem invariantsHom_comp_maschkeAverage_eq_id (hG : IsUnit (Fintype.card G : R))
    {ρ : Representation R G V} {σ : Representation R G W}
    (f : ρ.IntertwiningMap σ) (s₀ : W →ₗ[R] V) (hsplit : f.toLinearMap ∘ₗ s₀ = LinearMap.id) :
    (invariantsHom f).comp (invariantsHom (maschkeAverage hG σ ρ s₀)) = LinearMap.id := by
  rw [← invariantsHom_comp, comp_maschkeAverage_eq_id hG f s₀ hsplit, invariantsHom_id]

/-- Whenever $|G| \in R^\times$ and $f : \rho \to_G \sigma$ admits an $R$-linear right inverse, the
induced map `invariantsHom f : ρ.invariants →ₗ[R] σ.invariants` is surjective. -/
theorem surjective_invariantsHom_of_linear_section (hG : IsUnit (Fintype.card G : R))
    {ρ : Representation R G V} {σ : Representation R G W}
    (f : ρ.IntertwiningMap σ) (s₀ : W →ₗ[R] V) (hsplit : f.toLinearMap ∘ₗ s₀ = LinearMap.id) :
    Function.Surjective (invariantsHom f) :=
  Function.HasRightInverse.surjective
    ⟨invariantsHom (maschkeAverage hG σ ρ s₀),
      LinearMap.congr_fun (invariantsHom_comp_maschkeAverage_eq_id hG f s₀ hsplit)⟩

/-- Canonical $R$-linear direct-sum splitting
$\sigma.\mathrm{invariants} \times \ker(f^G) \simeq_R \rho.\mathrm{invariants}$ induced by Maschke
averaging a linear section $s_0$ of $f : \rho \to_G \sigma$ when $|G| \in R^\times$. -/
@[expose]
noncomputable def invariantsSplitEquiv (hG : IsUnit (Fintype.card G : R))
    {ρ : Representation R G V} {σ : Representation R G W}
    (f : ρ.IntertwiningMap σ) (s₀ : W →ₗ[R] V) (hsplit : f.toLinearMap ∘ₗ s₀ = LinearMap.id) :
    (σ.invariants × LinearMap.ker (invariantsHom f)) ≃ₗ[R] ρ.invariants :=
  LinearMap.splitProdKerEquiv (invariantsHom f) (invariantsHom (maschkeAverage hG σ ρ s₀))
    (invariantsHom_comp_maschkeAverage_eq_id hG f s₀ hsplit)

/-- Pointwise evaluation of `invariantsSplitEquiv`. -/
@[simp, grind =]
theorem invariantsSplitEquiv_apply (hG : IsUnit (Fintype.card G : R))
    {ρ : Representation R G V} {σ : Representation R G W}
    (f : ρ.IntertwiningMap σ) (s₀ : W →ₗ[R] V) (hsplit : f.toLinearMap ∘ₗ s₀ = LinearMap.id)
    (p : σ.invariants × LinearMap.ker (invariantsHom f)) :
    invariantsSplitEquiv hG f s₀ hsplit p =
      invariantsHom (maschkeAverage hG σ ρ s₀) p.1 + (p.2 : ρ.invariants) :=
  LinearMap.splitProdKerEquiv_apply (invariantsHom f) (invariantsHom (maschkeAverage hG σ ρ s₀))
    (invariantsHom_comp_maschkeAverage_eq_id hG f s₀ hsplit) p

/-- First coordinate of the inverse of `invariantsSplitEquiv`. -/
@[simp, grind =]
theorem fst_invariantsSplitEquiv_symm_apply (hG : IsUnit (Fintype.card G : R))
    {ρ : Representation R G V} {σ : Representation R G W}
    (f : ρ.IntertwiningMap σ) (s₀ : W →ₗ[R] V) (hsplit : f.toLinearMap ∘ₗ s₀ = LinearMap.id)
    (v : ρ.invariants) :
    ((invariantsSplitEquiv hG f s₀ hsplit).symm v).1 = invariantsHom f v :=
  LinearMap.fst_splitProdKerEquiv_symm_apply (invariantsHom f)
    (invariantsHom (maschkeAverage hG σ ρ s₀))
    (invariantsHom_comp_maschkeAverage_eq_id hG f s₀ hsplit) v

/-- Coerced second coordinate of the inverse of `invariantsSplitEquiv`. -/
@[simp, grind =]
theorem coe_snd_invariantsSplitEquiv_symm_apply (hG : IsUnit (Fintype.card G : R))
    {ρ : Representation R G V} {σ : Representation R G W}
    (f : ρ.IntertwiningMap σ) (s₀ : W →ₗ[R] V) (hsplit : f.toLinearMap ∘ₗ s₀ = LinearMap.id)
    (v : ρ.invariants) :
    (((invariantsSplitEquiv hG f s₀ hsplit).symm v).2 : ρ.invariants) =
      v - invariantsHom (maschkeAverage hG σ ρ s₀) (invariantsHom f v) :=
  LinearMap.coe_snd_splitProdKerEquiv_symm_apply (invariantsHom f)
    (invariantsHom (maschkeAverage hG σ ρ s₀))
    (invariantsHom_comp_maschkeAverage_eq_id hG f s₀ hsplit) v

/-- Kernel-triviality characterization on $G$-invariants: $\ker(f^G) = \bot$ if and only if
$s^G \circ f^G = \mathrm{id}_{V^G}$ (equivalently, $f^G$ is bijective). -/
theorem ker_invariantsHom_eq_bot_iff (hG : IsUnit (Fintype.card G : R))
    {ρ : Representation R G V} {σ : Representation R G W}
    (f : ρ.IntertwiningMap σ) (s₀ : W →ₗ[R] V) (hsplit : f.toLinearMap ∘ₗ s₀ = LinearMap.id) :
    LinearMap.ker (invariantsHom f) = ⊥ ↔
      (invariantsHom (maschkeAverage hG σ ρ s₀)).comp (invariantsHom f) = LinearMap.id := by
  have hcomp := invariantsHom_comp_maschkeAverage_eq_id hG f s₀ hsplit
  constructor
  · intro hker
    ext v
    have hmem :
        v - invariantsHom (maschkeAverage hG σ ρ s₀) (invariantsHom f v) ∈
          LinearMap.ker (invariantsHom f) := by
      rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hcomp, LinearMap.id_apply, sub_self]
    rw [hker, Submodule.mem_bot, sub_eq_zero] at hmem
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    exact congrArg Subtype.val hmem.symm
  · intro hid
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    have hv0 : invariantsHom f v = 0 := hv
    have hvid := LinearMap.congr_fun hid v
    rw [LinearMap.comp_apply, LinearMap.id_apply, hv0, map_zero] at hvid
    exact hvid.symm

/-- Finite-module invariant cardinality factorization: whenever `ρ.invariants` is finite,
$|V^G| > 0$, $|V^G| = |W^G| \cdot |\ker(f^G)|$, and $|W^G| \mid |V^G|$. -/
theorem natCard_invariants_eq_mul_ker (hG : IsUnit (Fintype.card G : R))
    {ρ : Representation R G V} {σ : Representation R G W}
    (f : ρ.IntertwiningMap σ) (s₀ : W →ₗ[R] V) (hsplit : f.toLinearMap ∘ₗ s₀ = LinearMap.id)
    [Finite ρ.invariants] :
    0 < Nat.card ρ.invariants ∧
      Nat.card ρ.invariants =
        Nat.card σ.invariants * Nat.card (LinearMap.ker (invariantsHom f)) ∧
      Nat.card σ.invariants ∣ Nat.card ρ.invariants := by
  have hcard :
      Nat.card ρ.invariants =
        Nat.card σ.invariants * Nat.card (LinearMap.ker (invariantsHom f)) := by
    rw [← Nat.card_congr (invariantsSplitEquiv hG f s₀ hsplit).toEquiv, Nat.card_prod]
  exact ⟨Nat.card_pos, hcard, ⟨_, hcard⟩⟩

/-- Base-change preservation of the invariant splitting along any commutative $R$-algebra $A$. -/
theorem baseChange_invariantsHom_splitting (hG : IsUnit (Fintype.card G : R))
    {ρ : Representation R G V} {σ : Representation R G W}
    (f : ρ.IntertwiningMap σ) (s₀ : W →ₗ[R] V) (hsplit : f.toLinearMap ∘ₗ s₀ = LinearMap.id)
    (A : Type*) [CommRing A] [Algebra R A] :
    (LinearMap.baseChange A (invariantsHom f)).comp
        (LinearMap.baseChange A (invariantsHom (maschkeAverage hG σ ρ s₀))) = LinearMap.id ∧
      Function.Surjective (LinearMap.baseChange A (invariantsHom f)) := by
  have hcomp :
      (LinearMap.baseChange A (invariantsHom f)).comp
        (LinearMap.baseChange A (invariantsHom (maschkeAverage hG σ ρ s₀))) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, invariantsHom_comp_maschkeAverage_eq_id hG f s₀ hsplit,
      LinearMap.baseChange_id]
  exact ⟨hcomp, Function.HasRightInverse.surjective ⟨_, LinearMap.congr_fun hcomp⟩⟩

end InvariantDescent

/-! ### 4. Non-Modular Realization and Modular Sharpness Counterexample -/

section RealizationsAndSharpness

/-- The $G$-equivariant augmentation map $R[G] \to_{R[G]} R$ from the left regular representation
to the trivial representation on $R$. -/
@[expose]
noncomputable def leftRegularAugmentation (R G : Type*) [CommRing R] [Monoid G] :
    (Representation.leftRegular R G).IntertwiningMap (Representation.trivial R G R) where
  toLinearMap := MonoidAlgebra.augmentationLinearMap R G
  isIntertwining' _ :=
    MonoidAlgebra.lhom_ext' fun _ ↦ LinearMap.ext fun _ ↦ by
      simp [MonoidAlgebra.augmentationLinearMap_apply]

/-- Evaluation of `leftRegularAugmentation` as `MonoidAlgebra.augmentation`. -/
@[simp, grind =]
theorem leftRegularAugmentation_apply (R G : Type*) [CommRing R] [Monoid G]
    (x : MonoidAlgebra R G) :
    leftRegularAugmentation R G x = MonoidAlgebra.augmentation R G x :=
  MonoidAlgebra.augmentationLinearMap_apply R G x

/-- Over every commutative ring $R$ and monoid $G$, `MonoidAlgebra.lsingle 1` is an $R$-linear
right inverse to `leftRegularAugmentation R G`. -/
theorem leftRegularAugmentation_comp_lsingle_one (R G : Type*) [CommRing R] [Monoid G] :
    (leftRegularAugmentation R G).toLinearMap ∘ₗ MonoidAlgebra.lsingle (R := R) (1 : G) =
      LinearMap.id := by
  apply LinearMap.ext
  intro c
  simp

/-- Over $R = \mathbb{Z}/2\mathbb{Z}$ and $G = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$, the
linear right inverse `MonoidAlgebra.lsingle 1` fails to commute with the generator of $G$. -/
theorem not_comm_lsingle_one_zmodTwo :
    ∃ g : Multiplicative (ZMod 2),
      Representation.leftRegular (ZMod 2) (Multiplicative (ZMod 2)) g
          (MonoidAlgebra.lsingle (R := ZMod 2) (1 : Multiplicative (ZMod 2)) 1) ≠
        MonoidAlgebra.lsingle (R := ZMod 2) (1 : Multiplicative (ZMod 2))
          (Representation.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2) g 1) := by
  let σ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  refine ⟨σ, ?_⟩
  intro heq
  have hc := congrArg (fun z : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)) ↦ z.coeff 1) heq
  have hne : σ ≠ (1 : Multiplicative (ZMod 2)) := by decide
  simp [σ, hne] at hc

private noncomputable def prodInvariantsEquiv {R G V₁ V₂ : Type*} [CommRing R] [Group G]
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    (ρ₁ : Representation R G V₁) (ρ₂ : Representation R G V₂) :
    (ρ₁.prod ρ₂).invariants ≃ₗ[R] (ρ₁.invariants × ρ₂.invariants) where
  toFun x := (⟨x.1.1, fun g ↦ congrArg Prod.fst (x.2 g)⟩,
    ⟨x.1.2, fun g ↦ congrArg Prod.snd (x.2 g)⟩)
  invFun p := ⟨(p.1.1, p.2.1), fun g ↦ Prod.ext (p.1.2 g) (p.2.2 g)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_trivial_invariants {R G M : Type*} [CommRing R] [Group G]
    [AddCommGroup M] [Module R M] :
    Nat.card (Representation.trivial R G M).invariants = Nat.card M := by
  have heq : (Representation.trivial R G M).invariants = ⊤ := by
    ext v
    simp
  rw [heq]
  exact Nat.card_congr (Submodule.topEquiv (R := R) (M := M)).toEquiv

/-- Positive non-modular realization over $R = \mathbb{Z}/3\mathbb{Z}$ and
$G = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$: the equivariant projection-augmentation
map $(\mathrm{reg} \times \mathrm{triv}) \to_G \mathrm{triv}$ admits a non-equivariant linear
section, splits on $G$-invariants via Maschke averaging, has nontrivial kernel of size $3$, and
realizes $|V^G| = 9 = 3 \cdot 3 = |W^G| \cdot |\ker(f^G)|$. -/
theorem split_zmodThree_leftRegular_prod_trivial :
    let G := Multiplicative (ZMod 2)
    let ρ :=
      (Representation.leftRegular (ZMod 3) G).prod (Representation.trivial (ZMod 3) G (ZMod 3))
    let σ := Representation.trivial (ZMod 3) G (ZMod 3)
    let f : ρ.IntertwiningMap σ :=
      (leftRegularAugmentation (ZMod 3) G).comp (Representation.IntertwiningMap.fst (ZMod 3) _ _)
    let s₀ : ZMod 3 →ₗ[ZMod 3] (MonoidAlgebra (ZMod 3) G × ZMod 3) :=
      (LinearMap.inl (ZMod 3) _ _).comp (MonoidAlgebra.lsingle (R := ZMod 3) (1 : G))
    (hG : IsUnit (Fintype.card G : ZMod 3)) →
      (invariantsHom f).comp (invariantsHom (maschkeAverage hG σ ρ s₀)) = LinearMap.id ∧
        Function.Surjective (invariantsHom f) ∧
        LinearMap.ker (invariantsHom f) ≠ ⊥ ∧
        Nat.card ρ.invariants = 9 ∧
        Nat.card σ.invariants = 3 ∧
        Nat.card (LinearMap.ker (invariantsHom f)) = 3 := by
  intro G ρ σ f s₀ hG
  have hsplit : f.toLinearMap ∘ₗ s₀ = LinearMap.id := by
    apply LinearMap.ext
    intro c
    simp only [f, s₀, LinearMap.comp_apply, LinearMap.id_apply,
      Representation.IntertwiningMap.coe_toLinearMap,
      Representation.IntertwiningMap.comp_apply, LinearMap.inl_apply, MonoidAlgebra.lsingle_apply]
    rw [Representation.IntertwiningMap.fst_apply]
    simp
  have hcomp := invariantsHom_comp_maschkeAverage_eq_id hG f s₀ hsplit
  have hsurj := surjective_invariantsHom_of_linear_section hG f s₀ hsplit
  have hker_ne : LinearMap.ker (invariantsHom f) ≠ ⊥ := by
    intro hbot
    let z : ρ.invariants := ⟨(0, 1), fun g ↦ Prod.ext (by simp [ρ]) rfl⟩
    have hz_ker : z ∈ LinearMap.ker (invariantsHom f) := by
      rw [LinearMap.mem_ker]
      ext
      simp only [coe_invariantsHom_apply, ZeroMemClass.coe_zero, f, z,
        Representation.IntertwiningMap.comp_apply]
      rw [Representation.IntertwiningMap.fst_apply]
      simp
    rw [hbot, Submodule.mem_bot] at hz_ker
    have h1 : (1 : ZMod 3) = 0 := congrArg (fun v : ρ.invariants ↦ v.1.2) hz_ker
    exact one_ne_zero h1
  have hcard_sigma : Nat.card σ.invariants = 3 := by
    rw [card_trivial_invariants, Nat.card_zmod]
  have eProd := prodInvariantsEquiv (Representation.leftRegular (ZMod 3) G)
    (Representation.trivial (ZMod 3) G (ZMod 3))
  have : Finite (Representation.leftRegular (ZMod 3) G).invariants :=
    Finite.of_equiv _ (Representation.invariantsLeftRegularEquiv (ZMod 3) G).symm.toEquiv
  have : Finite (Representation.trivial (ZMod 3) G (ZMod 3)).invariants := Subtype.finite
  have : Finite ρ.invariants := Finite.of_equiv _ eProd.symm.toEquiv
  have hcard_rho : Nat.card ρ.invariants = 9 := by
    rw [Nat.card_congr eProd.toEquiv, Nat.card_prod,
      Nat.card_congr (Representation.invariantsLeftRegularEquiv (ZMod 3) G).toEquiv,
      card_trivial_invariants, Nat.card_zmod]
  have hmul := (natCard_invariants_eq_mul_ker hG f s₀ hsplit).2.1
  rw [hcard_rho, hcard_sigma] at hmul
  have hcard_ker : Nat.card (LinearMap.ker (invariantsHom f)) = 3 := by
    omega
  exact ⟨hcomp, hsurj, hker_ne, hcard_rho, hcard_sigma, hcard_ker⟩

/-- Over $R = \mathbb{Z}/2\mathbb{Z}$ and $G = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$,
`invariantsHom (leftRegularAugmentation (ZMod 2) G)` vanishes identically. -/
theorem invariantsHom_leftRegularAugmentation_zmodTwo :
    invariantsHom (leftRegularAugmentation (ZMod 2) (Multiplicative (ZMod 2))) = 0 := by
  ext v
  simp only [LinearMap.zero_apply, ZeroMemClass.coe_zero, coe_invariantsHom_apply,
    leftRegularAugmentation_apply]
  have hcard := Representation.coinvariantsLeftRegularEquiv_invariantsToCoinvariants
    (k := ZMod 2) (G := Multiplicative (ZMod 2)) v
  simp only [Representation.coinvariantsLeftRegularEquiv_mk,
    Representation.invariantsToCoinvariants_apply,
    Representation.invariantsLeftRegularEquiv_apply,
    Fintype.card_multiplicative, ZMod.card] at hcard
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [hcard, h2, zero_mul]

/-- Modular sharpness: over $\mathbb{Z}/2\mathbb{Z}$, `invariantsHom (leftRegularAugmentation)` is
NOT surjective onto $(\mathrm{trivial})^{C_2}$, despite `leftRegularAugmentation` admitting a
$\mathbb{Z}/2\mathbb{Z}$-linear right inverse. -/
theorem not_surjective_invariantsHom_leftRegularAugmentation_zmodTwo :
    ¬ Function.Surjective
        (invariantsHom (leftRegularAugmentation (ZMod 2) (Multiplicative (ZMod 2)))) := by
  intro hsurj
  let y : (Representation.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)).invariants :=
    ⟨1, fun _ ↦ rfl⟩
  obtain ⟨v, hv⟩ := hsurj y
  rw [invariantsHom_leftRegularAugmentation_zmodTwo, LinearMap.zero_apply] at hv
  have h1 : (0 : ZMod 2) = 1 := congrArg Subtype.val hv
  exact zero_ne_one h1

/-- Modular sharpness: over $\mathbb{Z}/2\mathbb{Z}$, `leftRegularAugmentation` admits NO
$C_2$-equivariant right inverse, proving necessity of `IsUnit (Fintype.card G : R)`. -/
theorem not_exists_equivariant_section_leftRegularAugmentation_zmodTwo :
    ¬ ∃ s :
        (Representation.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)).IntertwiningMap
          (Representation.leftRegular (ZMod 2) (Multiplicative (ZMod 2))),
        (leftRegularAugmentation (ZMod 2) (Multiplicative (ZMod 2))).comp s =
          Representation.IntertwiningMap.id _ := by
  rintro ⟨s, hs⟩
  apply not_surjective_invariantsHom_leftRegularAugmentation_zmodTwo
  have hcomp :
      (invariantsHom (leftRegularAugmentation (ZMod 2) (Multiplicative (ZMod 2)))).comp
          (invariantsHom s) = LinearMap.id := by
    rw [← invariantsHom_comp, hs, invariantsHom_id]
  exact Function.HasRightInverse.surjective ⟨invariantsHom s, LinearMap.congr_fun hcomp⟩

end RealizationsAndSharpness

end PaperLib.RepresentationTheory
