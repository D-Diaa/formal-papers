module

/-
Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.NumberTheory.GaloisDeformation.CentralizerRigidity
public import PaperLib.NumberTheory.ModularityLifting.MazurGaloisDeformation.ContinuousFramedLift
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free

import PaperLib.NumberTheory.ModularityLifting.MazurGaloisDeformation.NumberFieldGalois

/-!
# Scalar Centralizer Rigidity, Schur's Criterion, and Condition $(\mathrm{H}_4)$

Under standard Lean axioms, this module formalizes Mazur's centralizer criterion for Schlessinger's
condition $(\mathrm{H}_4)$ on `MazurDeformation.contDeformationFunctor`, connects scalar
centralizers to the $G$-equivariant endomorphism algebra via Burnside spanning and Schur's lemma,
and proves sharpness counterexamples along $k[X]/(X^3) \to k[\varepsilon]$:

1. **Equivariant endomorphism subalgebra**: defines `centralizerSubalgebra` and
   `centralizerSubmodule`, proves `HasScalarCentralizer ρ₀.hom ↔ centralizerSubalgebra ρ₀ = ⊥` and
   (for `Nonempty n`) `HasScalarCentralizer ρ₀.hom ↔ finrank k (centralizerSubalgebra ρ₀) = 1`.
2. **Burnside–Schur criteria and instances**: bridges matrix spanning to `HasScalarCentralizer`,
   formalizes `IsIrreducibleResidualRep` with Schur's lemma, and proves scalar centralizers for
   `Fin 1` characters and surjective $\mathrm{GL}_2(k)$ representations.
3. **Stabilizer rigidity and $(\mathrm{H}_4)$**: under `HasScalarCentralizer ρ₀.hom`, proves
   congruence stabilizer rigidity (`scalarKerSubgroup n A`), stabilizer surjectivity, pullback
   bijectivity, `PreservesSchlessingerPullbacks`, and `HasSchlessingerH4` (unconditionally for
   `n = Fin 1`).
4. **Sharpness counterexamples**: refutes pullback injectivity and `HasSchlessingerH4` for
   `trivialResidualRep G (Fin 2) k` along `cubeAlgToDualNumbers O k` whenever $G$ admits a nonzero
   homomorphism into `(k, +)` with open kernel (`Multiplicative ℤ`, `Multiplicative (ZMod p)`, and
   non-discrete profinite `Multiplicative ℤ_[p]`).

## Main declarations

* `centralizerSubalgebra`, `hasScalarCentralizer_iff_centralizerSubalgebra_eq_bot`,
  `centralizerAlgEquivOfHasScalarCentralizer`,
  `hasScalarCentralizer_iff_finrank_centralizerSubalgebra_eq_one`.
* `hasScalarCentralizer_residual_of_span_eq_top`, `IsIrreducibleResidualRep`,
  `isUnit_of_mem_centralizerSubalgebra_of_irreducible`,
  `hasScalarCentralizer_of_isIrreducibleResidualRep`,
  `hasScalarCentralizer_residual_fin_one`, `hasScalarCentralizer_residual_of_surjective_gl2`.
* `scalarKerSubgroup`, `smul_contFramedLift_eq_self_iff`,
  `stabilizer_contFramedLift_eq_scalarKerSubgroup`,
  `exists_smul_contFramedLift_eq_self_of_surjective`,
  `bijective_schlessingerPullbackMap_contDeformationFunctor_of_hasScalarCentralizer`,
  `preservesSchlessingerPullbacks_contDeformationFunctor_of_hasScalarCentralizer`,
  `hasSchlessingerH4_contDeformationFunctor_of_hasScalarCentralizer`,
  `hasSchlessingerH4_contDeformationFunctor_fin_one`.
* `not_injective_schlessingerPullbackMap_trivialResidualRep_of_open_ker`,
  `not_hasSchlessingerH4_contDeformationFunctor_trivial_of_open_ker`,
  `not_hasSchlessingerH4_contDeformationFunctor_trivial_of_addHom`,
  `sharpness_trivialResidualRep_multiplicative_int`,
  `not_hasSchlessingerH4_contDeformationFunctor_trivial_zmod`,
  `sharpness_trivialResidualRep_padicInt`.

## References

* B. Mazur, *Deforming Galois representations*, in *Galois Groups over $\mathbb{Q}$*, MSRI Publ.
  16, Springer, 1989, pp. 385–437 (Section 1.2, Proposition 1).
* G. Böckle, *Deformations of Galois representations*, in *Elliptic Curves, Hilbert Modular Forms
  and Galois Deformations*, Birkhäuser, 2013, pp. 107–146 (Lemma 1.2 and Proposition 1.3).
-/

@[expose] public section

open CategoryTheory IsLocalRing Polynomial TauCeti.Deformation
open scoped Topology DualNumber

universe u v uG un

namespace MazurDeformation

/-! ### 1. Equivariant endomorphism subalgebra and scalar centralizer characterizations -/

section CentralizerSubalgebra
variable {G : Type uG} [Group G] [TopologicalSpace G]
  {n : Type un} [Fintype n] [DecidableEq n] {k : Type v} [Field k]

/-- The $k$-subalgebra $\mathrm{End}_{k[G]}(\bar{\rho}) \subseteq M_n(k)$ of matrices commuting
with `(ρ₀.hom g : Matrix n n k)` for all `g : G`. -/
def centralizerSubalgebra (ρ₀ : ContinuousResidualRep G n k) : Subalgebra k (Matrix n n k) where
  carrier := {X : Matrix n n k |
    ∀ g : G, X * (ρ₀.hom g : Matrix n n k) = (ρ₀.hom g : Matrix n n k) * X}
  mul_mem' {X Y} hX hY g := by
    rw [Matrix.mul_assoc, hY g, ← Matrix.mul_assoc, hX g, Matrix.mul_assoc]
  one_mem' g := by rw [Matrix.one_mul, Matrix.mul_one]
  add_mem' {X Y} hX hY g := by rw [Matrix.add_mul, hX g, hY g, Matrix.mul_add]
  zero_mem' g := by rw [Matrix.zero_mul, Matrix.mul_zero]
  algebraMap_mem' c g := Algebra.commutes c (ρ₀.hom g : Matrix n n k)

/-- Membership in `centralizerSubalgebra ρ₀` unfolds to `X * ρ₀(g) = ρ₀(g) * X` for all `g : G`. -/
@[scoped simp] theorem mem_centralizerSubalgebra_iff {ρ₀ : ContinuousResidualRep G n k}
    {X : Matrix n n k} : X ∈ centralizerSubalgebra ρ₀ ↔
      ∀ g : G, X * (ρ₀.hom g : Matrix n n k) = (ρ₀.hom g : Matrix n n k) * X := Iff.rfl

/-- Symmetric commutation characterization `ρ₀(g) * X = X * ρ₀(g)` for `centralizerSubalgebra`. -/
theorem mem_centralizerSubalgebra_iff_comm {ρ₀ : ContinuousResidualRep G n k} {X : Matrix n n k} :
    X ∈ centralizerSubalgebra ρ₀ ↔
      ∀ g : G, (ρ₀.hom g : Matrix n n k) * X = X * (ρ₀.hom g : Matrix n n k) :=
  (mem_centralizerSubalgebra_iff (ρ₀ := ρ₀)).trans (forall_congr' fun _ ↦ eq_comm)

/-- Conjugation-invariance characterization `ρ₀(g) * X * ρ₀(g)⁻¹ = X` for
`centralizerSubalgebra ρ₀`. -/
theorem mem_centralizerSubalgebra_iff_conj {ρ₀ : ContinuousResidualRep G n k} {X : Matrix n n k} :
    X ∈ centralizerSubalgebra ρ₀ ↔
      ∀ g : G, (ρ₀.hom g : Matrix n n k) * X * (↑(ρ₀.hom g)⁻¹ : Matrix n n k) = X := by
  rw [mem_centralizerSubalgebra_iff_comm]
  refine forall_congr' fun g ↦ ⟨fun hg ↦ by rw [hg, Matrix.mul_assoc, Units.mul_inv,
    Matrix.mul_one], fun hg ↦ ?_⟩
  nth_rw 2 [← hg]
  rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

/-- The underlying $k$-submodule of $G$-equivariant endomorphisms of `ρ₀`. -/
def centralizerSubmodule (ρ₀ : ContinuousResidualRep G n k) : Submodule k (Matrix n n k) :=
  (centralizerSubalgebra ρ₀).toSubmodule

/-- Membership in `centralizerSubmodule ρ₀` agrees with membership in `centralizerSubalgebra ρ₀`. -/
@[scoped simp] theorem mem_centralizerSubmodule_iff {ρ₀ : ContinuousResidualRep G n k}
    {X : Matrix n n k} : X ∈ centralizerSubmodule ρ₀ ↔ X ∈ centralizerSubalgebra ρ₀ := Iff.rfl

private lemma matrix_scalar_eq_algebraMap (c : k) :
    Matrix.scalar n c = algebraMap k (Matrix n n k) c := by
  ext i j
  rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs
  · exact (mul_one c).symm
  · exact (mul_zero c).symm

/-- Every scalar matrix `Matrix.scalar n c` belongs to `centralizerSubalgebra ρ₀`. -/
theorem scalar_mem_centralizerSubalgebra (ρ₀ : ContinuousResidualRep G n k) (c : k) :
    Matrix.scalar n c ∈ centralizerSubalgebra ρ₀ :=
  matrix_scalar_eq_algebraMap (n := n) c ▸ (centralizerSubalgebra ρ₀).algebraMap_mem c

/-- If `u : (Matrix n n k)ˣ` lies in `centralizerSubalgebra ρ₀`, so does `(↑u⁻¹ : Matrix n n k)`. -/
theorem inv_mem_centralizerSubalgebra (ρ₀ : ContinuousResidualRep G n k) (u : (Matrix n n k)ˣ)
    (hu : (u : Matrix n n k) ∈ centralizerSubalgebra ρ₀) :
    (↑u⁻¹ : Matrix n n k) ∈ centralizerSubalgebra ρ₀ := by
  rw [mem_centralizerSubalgebra_iff] at hu ⊢
  intro g
  have h1 : (↑u⁻¹ : Matrix n n k) * ((u : Matrix n n k) * (ρ₀.hom g : Matrix n n k)) *
      (↑u⁻¹ : Matrix n n k) =
      (↑u⁻¹ : Matrix n n k) * ((ρ₀.hom g : Matrix n n k) * (u : Matrix n n k)) *
        (↑u⁻¹ : Matrix n n k) := by rw [hu g]
  rw [← Matrix.mul_assoc (↑u⁻¹ : Matrix n n k) (u : Matrix n n k), Units.inv_mul, Matrix.one_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at h1
  exact h1.symm

/-- Restricting `ρ₀` along a continuous homomorphism `ι : H →* G` satisfies
`centralizerSubalgebra ρ₀ ≤ centralizerSubalgebra (ρ₀.restrict hι)`. -/
theorem centralizerSubalgebra_le_restrict {H : Type uG} [Group H] [TopologicalSpace H]
    {ι : H →* G} (hι : Continuous ι) (ρ₀ : ContinuousResidualRep G n k) :
    centralizerSubalgebra ρ₀ ≤ centralizerSubalgebra (ρ₀.restrict hι) := fun _ hX h ↦ by
  rw [ContinuousResidualRep.restrict_hom, MonoidHom.comp_apply]
  exact hX (ι h)

/-- Restricting `ρ₀` along a surjective continuous homomorphism `ι : H →* G` preserves
`centralizerSubalgebra` identically. -/
theorem centralizerSubalgebra_restrict_of_surjective {H : Type uG} [Group H] [TopologicalSpace H]
    {ι : H →* G} (hι : Continuous ι) (hsurj : Function.Surjective ι)
    (ρ₀ : ContinuousResidualRep G n k) :
    centralizerSubalgebra (ρ₀.restrict hι) = centralizerSubalgebra ρ₀ :=
  le_antisymm (fun _ hX g ↦ let ⟨h, hg⟩ := hsurj g
    hg ▸ hX h) (centralizerSubalgebra_le_restrict hι ρ₀)

/-- **Subalgebra characterization of scalar centralizers**: `ρ₀` satisfies
`GaloisDeformation.HasScalarCentralizer ρ₀.hom` iff `centralizerSubalgebra ρ₀ = ⊥`. -/
theorem hasScalarCentralizer_iff_centralizerSubalgebra_eq_bot (ρ₀ : ContinuousResidualRep G n k) :
    GaloisDeformation.HasScalarCentralizer ρ₀.hom ↔ centralizerSubalgebra ρ₀ = ⊥ := by
  rw [GaloisDeformation.hasScalarCentralizer_iff, eq_bot_iff]
  refine ⟨fun hcent X hX ↦ ?_, fun hbot X hX ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := hcent X (mem_centralizerSubalgebra_iff_comm.mp hX)
    exact matrix_scalar_eq_algebraMap (n := n) c ▸ Algebra.mem_bot.mpr ⟨c, rfl⟩
  · obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (hbot (mem_centralizerSubalgebra_iff_comm.mpr hX))
    exact ⟨c, hc.symm.trans (matrix_scalar_eq_algebraMap c).symm⟩

/-- On a nonempty finite index type `n`, `algebraMap k (Matrix n n k)` is injective. -/
theorem algebraMap_matrix_injective [Nonempty n] :
    Function.Injective (algebraMap k (Matrix n n k)) := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  intro c₁ c₂ hc
  have hdiag := congrFun (congrFun hc i₀) i₀
  rwa [← matrix_scalar_eq_algebraMap, ← matrix_scalar_eq_algebraMap, Matrix.scalar_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at hdiag

/-- On a nonempty finite index type `n`, `(⊥ : Subalgebra k (Matrix n n k))` has dimension `1`. -/
theorem finrank_bot_subalgebra_matrix [Nonempty n] :
    Module.finrank k (⊥ : Subalgebra k (Matrix n n k)) = 1 := by
  let e : k ≃ₗ[k] (⊥ : Subalgebra k (Matrix n n k)) :=
    LinearEquiv.ofBijective
      { toFun := fun c ↦ ⟨algebraMap k (Matrix n n k) c, Algebra.mem_bot.mpr ⟨c, rfl⟩⟩
        map_add' := fun a b ↦ Subtype.ext (map_add (algebraMap k (Matrix n n k)) a b)
        map_smul' := fun a b ↦ Subtype.ext <| by
          change algebraMap k (Matrix n n k) (a * b) = a • algebraMap k (Matrix n n k) b
          rw [map_mul, Algebra.smul_def] }
      ⟨fun _ _ hab ↦ algebraMap_matrix_injective (congrArg Subtype.val hab),
       fun y ↦ let ⟨c, hc⟩ := Algebra.mem_bot.mp y.2
         ⟨c, Subtype.ext hc⟩⟩
  exact e.symm.finrank_eq.trans (Module.finrank_self k)

/-- Under `HasScalarCentralizer ρ₀.hom` on a nonempty index type `n`, `Algebra.ofId` induces a
canonical $k$-algebra isomorphism `k ≃ₐ[k] centralizerSubalgebra ρ₀`. -/
noncomputable def centralizerAlgEquivOfHasScalarCentralizer [Nonempty n]
    {ρ₀ : ContinuousResidualRep G n k} (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom) :
    k ≃ₐ[k] centralizerSubalgebra ρ₀ :=
  AlgEquiv.ofBijective (Algebra.ofId k (centralizerSubalgebra ρ₀))
    ⟨fun _ _ hc ↦ algebraMap_matrix_injective (congrArg Subtype.val hc), fun X ↦ by
      have hbot := (hasScalarCentralizer_iff_centralizerSubalgebra_eq_bot ρ₀).mp hcent
      let Xmat : Matrix n n k := X.1
      have hmem : Xmat ∈ centralizerSubalgebra ρ₀ := X.2
      rw [hbot] at hmem
      obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hmem
      exact ⟨c, Subtype.ext hc⟩⟩

/-- Forward evaluation of `centralizerAlgEquivOfHasScalarCentralizer` sends `c` to
`Matrix.scalar n c`. -/
@[scoped simp] theorem centralizerAlgEquivOfHasScalarCentralizer_apply_coe [Nonempty n]
    {ρ₀ : ContinuousResidualRep G n k} (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom)
    (c : k) : ((centralizerAlgEquivOfHasScalarCentralizer hcent c : centralizerSubalgebra ρ₀) :
      Matrix n n k) = Matrix.scalar n c :=
  (matrix_scalar_eq_algebraMap c).symm

/-- When `Nonempty n` and `HasScalarCentralizer ρ₀.hom`, `centralizerSubalgebra ρ₀` has
$k$-dimension `1`. -/
theorem finrank_centralizerSubalgebra_of_hasScalarCentralizer [Nonempty n]
    {ρ₀ : ContinuousResidualRep G n k} (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom) :
    Module.finrank k (centralizerSubalgebra ρ₀) = 1 :=
  (centralizerAlgEquivOfHasScalarCentralizer hcent).toLinearEquiv.symm.finrank_eq.trans
    (Module.finrank_self k)

/-- On any nonempty finite index type `n`, `1 ≤ Module.finrank k (centralizerSubalgebra ρ₀)`. -/
theorem one_le_finrank_centralizerSubalgebra [Nonempty n] (ρ₀ : ContinuousResidualRep G n k) :
    1 ≤ Module.finrank k (centralizerSubalgebra ρ₀) := by
  have hfin := Submodule.finrank_mono (Subalgebra.toSubmodule.monotone
    (bot_le : (⊥ : Subalgebra k (Matrix n n k)) ≤ centralizerSubalgebra ρ₀))
  rwa [show Module.finrank k (⊥ : Subalgebra k (Matrix n n k)).toSubmodule = 1 from
    finrank_bot_subalgebra_matrix] at hfin

/-- **Dimension characterization of scalar centralizers**: for nonempty `n`,
`HasScalarCentralizer ρ₀.hom` holds iff `Module.finrank k (centralizerSubalgebra ρ₀) = 1`. -/
theorem hasScalarCentralizer_iff_finrank_centralizerSubalgebra_eq_one [Nonempty n]
    (ρ₀ : ContinuousResidualRep G n k) : GaloisDeformation.HasScalarCentralizer ρ₀.hom ↔
      Module.finrank k (centralizerSubalgebra ρ₀) = 1 := by
  refine ⟨finrank_centralizerSubalgebra_of_hasScalarCentralizer, fun hdim ↦ ?_⟩
  rw [hasScalarCentralizer_iff_centralizerSubalgebra_eq_bot]
  have hle := Subalgebra.toSubmodule.monotone
    (bot_le : (⊥ : Subalgebra k (Matrix n n k)) ≤ centralizerSubalgebra ρ₀)
  have heq_dim : Module.finrank k (⊥ : Subalgebra k (Matrix n n k)).toSubmodule =
      Module.finrank k (centralizerSubalgebra ρ₀).toSubmodule :=
    finrank_bot_subalgebra_matrix.trans hdim.symm
  exact Subalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq hle heq_dim).symm

/-- For `trivialResidualRep G n k`, `centralizerSubalgebra (trivialResidualRep G n k) = ⊤`. -/
@[simp] theorem centralizerSubalgebra_trivialResidualRep :
    centralizerSubalgebra (trivialResidualRep G n k) = ⊤ := by
  rw [eq_top_iff]
  intro X _ g
  rw [trivialResidualRep_hom, MonoidHom.one_apply, Units.val_one, Matrix.mul_one, Matrix.one_mul]

/-- The endomorphism algebra of `trivialResidualRep G n k` has $k$-dimension `|n| * |n|`. -/
theorem finrank_centralizerSubalgebra_trivialResidualRep :
    Module.finrank k (centralizerSubalgebra (trivialResidualRep G n k)) =
      Fintype.card n * Fintype.card n := by
  rw [centralizerSubalgebra_trivialResidualRep, Subalgebra.topEquiv.toLinearEquiv.finrank_eq,
    Module.finrank_matrix, Module.finrank_self, mul_one]

/-- Whenever `Nontrivial n`, `centralizerSubalgebra (trivialResidualRep G n k) ≠ ⊥`. -/
theorem centralizerSubalgebra_trivialResidualRep_ne_bot [Nontrivial n] :
    centralizerSubalgebra (trivialResidualRep G n k) ≠ ⊥ := by
  obtain ⟨i₀, j₀, hij⟩ := exists_pair_ne n
  intro hbot
  have htop : Matrix.single i₀ j₀ (1 : k) ∈ centralizerSubalgebra (trivialResidualRep G n k) := by
    rw [centralizerSubalgebra_trivialResidualRep]
    exact Algebra.mem_top
  rw [hbot, Algebra.mem_bot] at htop
  obtain ⟨c, hc⟩ := htop
  rw [← matrix_scalar_eq_algebraMap] at hc
  have hdiag := congrFun (congrFun hc i₀) i₀
  simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.single_apply, hij.symm,
    and_false, ↓reduceIte] at hdiag
  have hoff := congrFun (congrFun hc i₀) j₀
  simp only [hdiag, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij, Matrix.single_apply,
    and_self, ↓reduceIte] at hoff
  exact zero_ne_one hoff

/-- Whenever `Nontrivial n`, `trivialResidualRep G n k` fails `HasScalarCentralizer`. -/
theorem not_hasScalarCentralizer_trivialResidualRep_of_nontrivial [Nontrivial n] :
    ¬ GaloisDeformation.HasScalarCentralizer (trivialResidualRep G n k).hom :=
  (hasScalarCentralizer_iff_centralizerSubalgebra_eq_bot (trivialResidualRep G n k)).not.mpr
    centralizerSubalgebra_trivialResidualRep_ne_bot

/-- Over every topological group `G` and field `k`, `trivialResidualRep G (Fin 2) k` fails
`GaloisDeformation.HasScalarCentralizer`. -/
theorem not_hasScalarCentralizer_trivialResidualRep_fin_two :
    ¬ GaloisDeformation.HasScalarCentralizer (trivialResidualRep G (Fin 2) k).hom :=
  not_hasScalarCentralizer_trivialResidualRep_of_nontrivial
end CentralizerSubalgebra

/-! ### 2. Burnside spanning, Schur's lemma, and $\mathrm{GL}_1$ / $\mathrm{GL}_2$ criteria -/

section BurnsideSchur
variable {G : Type uG} [Group G] [TopologicalSpace G]
  {n : Type un} [Fintype n] [DecidableEq n] {k : Type v} [Field k]

/-- **Burnside Matrix-Spanning Criterion**: if the $k$-span of `ρ₀.hom(G)` in `Matrix n n k` equals
`⊤`, then `ρ₀.hom` satisfies `GaloisDeformation.HasScalarCentralizer`. -/
theorem hasScalarCentralizer_residual_of_span_eq_top {ρ₀ : ContinuousResidualRep G n k}
    (hspan : Submodule.span k (Set.range fun g : G ↦ (ρ₀.hom g : Matrix n n k)) = ⊤) :
    GaloisDeformation.HasScalarCentralizer ρ₀.hom :=
  hasScalarCentralizer_of_span_eq_top hspan

/-- If the $k$-span of `ρ₀.hom(G)` equals `⊤`, then `centralizerSubalgebra ρ₀ = ⊥`. -/
theorem centralizerSubalgebra_eq_bot_of_span_eq_top {ρ₀ : ContinuousResidualRep G n k}
    (hspan : Submodule.span k (Set.range fun g : G ↦ (ρ₀.hom g : Matrix n n k)) = ⊤) :
    centralizerSubalgebra ρ₀ = ⊥ :=
  (hasScalarCentralizer_iff_centralizerSubalgebra_eq_bot ρ₀).mp
    (hasScalarCentralizer_residual_of_span_eq_top hspan)

/-- When `Nonempty n` and the $k$-span of `ρ₀.hom(G)` equals `⊤`, `centralizerSubalgebra ρ₀` has
$k$-dimension `1`. -/
theorem finrank_centralizerSubalgebra_of_span_eq_top [Nonempty n] {ρ₀ : ContinuousResidualRep G n k}
    (hspan : Submodule.span k (Set.range fun g : G ↦ (ρ₀.hom g : Matrix n n k)) = ⊤) :
    Module.finrank k (centralizerSubalgebra ρ₀) = 1 :=
  finrank_centralizerSubalgebra_of_hasScalarCentralizer
    (hasScalarCentralizer_residual_of_span_eq_top hspan)

/-- Subspace irreducibility of `ρ₀ : ContinuousResidualRep G n k`: `Nonempty n` and every
$G$-invariant $k$-subspace of `n → k` is `⊥` or `⊤`. -/
def IsIrreducibleResidualRep (ρ₀ : ContinuousResidualRep G n k) : Prop :=
  Nonempty n ∧ ∀ W : Submodule k (n → k),
    (∀ g : G, ∀ v ∈ W, Matrix.mulVecLin (ρ₀.hom g : Matrix n n k) v ∈ W) → W = ⊥ ∨ W = ⊤

/-- Unfolding characterization of `IsIrreducibleResidualRep`. -/
@[simp, grind =] theorem isIrreducibleResidualRep_iff {ρ₀ : ContinuousResidualRep G n k} :
    IsIrreducibleResidualRep ρ₀ ↔ Nonempty n ∧ ∀ W : Submodule k (n → k),
      (∀ g : G, ∀ v ∈ W, Matrix.mulVecLin (ρ₀.hom g : Matrix n n k) v ∈ W) → W = ⊥ ∨ W = ⊤ :=
  Iff.rfl

/-- **Matrix-spanning implies irreducibility**: if `Nonempty n` and the $k$-span of `ρ₀.hom(G)`
equals `⊤`, then `ρ₀` satisfies `IsIrreducibleResidualRep`. -/
theorem isIrreducibleResidualRep_of_span_eq_top [Nonempty n] {ρ₀ : ContinuousResidualRep G n k}
    (hspan : Submodule.span k (Set.range fun g : G ↦ (ρ₀.hom g : Matrix n n k)) = ⊤) :
    IsIrreducibleResidualRep ρ₀ := by
  refine ⟨‹Nonempty n›, fun W hW ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · refine Or.inr (eq_top_iff.mpr fun w _ ↦ ?_)
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hj : ∃ j₀ : n, v j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv0 (funext hall)
    obtain ⟨j₀, hvj⟩ := hj
    have hallM : ∀ M : Matrix n n k, Matrix.mulVecLin M v ∈ W := fun M ↦ by
      have hmem : M ∈ Submodule.span k (Set.range fun g : G ↦ (ρ₀.hom g : Matrix n n k)) :=
        hspan ▸ Submodule.mem_top
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨g, rfl⟩
        exact hW g v hvW
      · rw [Matrix.mulVecLin_apply, Matrix.zero_mulVec]
        exact W.zero_mem
      · intro A B _ _ hA hB
        rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
        exact W.add_mem hA hB
      · intro c A _ hA
        rw [Matrix.mulVecLin_apply, Matrix.smul_mulVec]
        exact W.smul_mem c hA
    let M₀ : Matrix n n k := Matrix.of fun i j ↦ if j = j₀ then w i * (v j₀)⁻¹ else 0
    have hMv : Matrix.mulVecLin M₀ v = w := by
      ext i
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single j₀]
      · simp only [M₀, Matrix.of_apply, ↓reduceIte, mul_assoc, inv_mul_cancel₀ hvj, mul_one]
      · intro j _ hjne
        simp only [M₀, Matrix.of_apply, hjne, ↓reduceIte, zero_mul]
      · exact fun hjmem ↦ False.elim (hjmem (Finset.mem_univ j₀))
    exact hMv ▸ hallM M₀

/-- **Schur's division-algebra lemma**: over any field `k`, if `IsIrreducibleResidualRep ρ₀`, every
nonzero matrix `X ∈ centralizerSubalgebra ρ₀` is invertible (`IsUnit X` in `Matrix n n k`). -/
theorem isUnit_of_mem_centralizerSubalgebra_of_irreducible {ρ₀ : ContinuousResidualRep G n k}
    (hirr : IsIrreducibleResidualRep ρ₀) {X : Matrix n n k}
    (hX : X ∈ centralizerSubalgebra ρ₀) (hX0 : X ≠ 0) : IsUnit X := by
  have hker_inv : ∀ g : G, ∀ v ∈ LinearMap.ker (Matrix.mulVecLin X),
      Matrix.mulVecLin (ρ₀.hom g : Matrix n n k) v ∈ LinearMap.ker (Matrix.mulVecLin X) := by
    intro g v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      hX g, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hrange_inv : ∀ g : G, ∀ v ∈ LinearMap.range (Matrix.mulVecLin X),
      Matrix.mulVecLin (ρ₀.hom g : Matrix n n k) v ∈ LinearMap.range (Matrix.mulVecLin X) := by
    rintro g _ ⟨u, rfl⟩
    refine ⟨Matrix.mulVecLin (ρ₀.hom g : Matrix n n k) u, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hX g, ← Matrix.mulVec_mulVec]
  have hker_ne_top : LinearMap.ker (Matrix.mulVecLin X) ≠ ⊤ := fun htop ↦
    hX0 (Matrix.toLinAlgEquiv'.injective ((LinearMap.ker_eq_top.mp htop).trans (map_zero _).symm))
  have hrange_ne_bot : LinearMap.range (Matrix.mulVecLin X) ≠ ⊥ := fun hbot ↦
    hX0 (Matrix.toLinAlgEquiv'.injective ((LinearMap.range_eq_bot.mp hbot).trans (map_zero _).symm))
  have hbij : Function.Bijective (Matrix.mulVecLin X) :=
    ⟨LinearMap.ker_eq_bot.mp ((hirr.2 _ hker_inv).resolve_right hker_ne_top),
     LinearMap.range_eq_top.mp ((hirr.2 _ hrange_inv).resolve_left hrange_ne_bot)⟩
  let e : (n → k) ≃ₗ[k] (n → k) := LinearEquiv.ofBijective (Matrix.mulVecLin X) hbij
  let Y : Matrix n n k := Matrix.toLinAlgEquiv'.symm e.symm.toLinearMap
  have hXY : X * Y = 1 := Matrix.toLinAlgEquiv'.injective <| by
    rw [map_mul, map_one, AlgEquiv.apply_symm_apply]
    exact LinearMap.ext e.apply_symm_apply
  have hYX : Y * X = 1 := Matrix.toLinAlgEquiv'.injective <| by
    rw [map_mul, map_one, AlgEquiv.apply_symm_apply]
    exact LinearMap.ext e.symm_apply_apply
  exact ⟨⟨X, Y, hXY, hYX⟩, rfl⟩

private lemma exists_eq_scalar_of_aeval_eq_zero [IsAlgClosed k] [Nonempty n]
    {ρ₀ : ContinuousResidualRep G n k} (hirr : IsIrreducibleResidualRep ρ₀)
    {X : Matrix n n k} (hX : X ∈ centralizerSubalgebra ρ₀) :
    ∀ (d : ℕ) {P : k[X]}, P.natDegree = d → P ≠ 0 → Polynomial.aeval X P = 0 →
      ∃ c : k, X = Matrix.scalar n c
  | 0, P, hd, hP0, haeval => by
      have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
      have hc0 : P.coeff 0 ≠ 0 := fun h0 ↦ hP0 (hC.trans (by rw [h0, map_zero]))
      rw [hC, Polynomial.aeval_C] at haeval
      exact False.elim (hc0 (algebraMap_matrix_injective (haeval.trans (map_zero _).symm)))
  | d + 1, P, hd, hP0, haeval => by
      have hdeg_ne : P.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hP0, hd]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_root P hdeg_ne
      obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr hc
      have hlin_ne : (Polynomial.X - Polynomial.C c : k[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero c
      have hQ0 : Q ≠ 0 := fun h0 ↦ hP0 (hPQ.trans (by rw [h0, mul_zero]))
      have hdQ : Q.natDegree = d := Nat.succ.inj <|
        (by rw [hPQ, Polynomial.natDegree_mul hlin_ne hQ0, Polynomial.natDegree_X_sub_C,
              add_comm] : P.natDegree = Q.natDegree + 1).symm.trans hd
      have hprod : (X - algebraMap k (Matrix n n k) c) * Polynomial.aeval X Q = 0 := by
        have h1 := haeval
        rwa [hPQ, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at h1
      by_cases hXc : X - algebraMap k (Matrix n n k) c = 0
      · exact ⟨c, (sub_eq_zero.mp hXc).trans (matrix_scalar_eq_algebraMap c).symm⟩
      · have hmem : X - algebraMap k (Matrix n n k) c ∈ centralizerSubalgebra ρ₀ :=
          (centralizerSubalgebra ρ₀).sub_mem hX ((centralizerSubalgebra ρ₀).algebraMap_mem c)
        obtain ⟨u, hu⟩ := isUnit_of_mem_centralizerSubalgebra_of_irreducible hirr hmem hXc
        have hQeval : Polynomial.aeval X Q = 0 := by
          rw [← hu] at hprod
          calc
            Polynomial.aeval X Q =
                (↑u⁻¹ : Matrix n n k) * ((u : Matrix n n k) * Polynomial.aeval X Q) := by
              rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
            _ = 0 := by rw [hprod, Matrix.mul_zero]
        exact exists_eq_scalar_of_aeval_eq_zero hirr hX d hdQ hQ0 hQeval

/-- **Schur's scalar centralizer theorem**: over an algebraically closed field `k`, every
irreducible continuous residual representation `ρ₀` satisfies `HasScalarCentralizer ρ₀.hom`. -/
theorem hasScalarCentralizer_of_isIrreducibleResidualRep [IsAlgClosed k]
    {ρ₀ : ContinuousResidualRep G n k} (hirr : IsIrreducibleResidualRep ρ₀) :
    GaloisDeformation.HasScalarCentralizer ρ₀.hom := by
  have _ : Nonempty n := hirr.1
  rw [GaloisDeformation.hasScalarCentralizer_iff]
  intro X hX
  exact exists_eq_scalar_of_aeval_eq_zero hirr (mem_centralizerSubalgebra_iff_comm.mpr hX)
    X.charpoly.natDegree rfl (Matrix.charpoly_monic X).ne_zero (Matrix.aeval_self_charpoly X)

/-- Over an algebraically closed field `k`, `IsIrreducibleResidualRep ρ₀` implies
`centralizerSubalgebra ρ₀ = ⊥`. -/
theorem centralizerSubalgebra_eq_bot_of_isIrreducibleResidualRep [IsAlgClosed k]
    {ρ₀ : ContinuousResidualRep G n k} (hirr : IsIrreducibleResidualRep ρ₀) :
    centralizerSubalgebra ρ₀ = ⊥ :=
  (hasScalarCentralizer_iff_centralizerSubalgebra_eq_bot ρ₀).mp
    (hasScalarCentralizer_of_isIrreducibleResidualRep hirr)

/-- Every continuous character `ρ₀ : ContinuousResidualRep G (Fin 1) k` spans
`Matrix (Fin 1) (Fin 1) k` over `k`. -/
theorem span_range_residual_fin_one_eq_top (ρ₀ : ContinuousResidualRep G (Fin 1) k) :
    Submodule.span k (Set.range fun g : G ↦ (ρ₀.hom g : Matrix (Fin 1) (Fin 1) k)) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro M
  have h1 : (1 : Matrix (Fin 1) (Fin 1) k) ∈
      Submodule.span k (Set.range fun g : G ↦ (ρ₀.hom g : Matrix (Fin 1) (Fin 1) k)) :=
    Submodule.subset_span ⟨1, by simp⟩
  have hM : M = M 0 0 • (1 : Matrix (Fin 1) (Fin 1) k) := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
  exact hM ▸ Submodule.smul_mem _ (M 0 0) h1

/-- Every continuous character `ρ₀ : ContinuousResidualRep G (Fin 1) k` is irreducible. -/
theorem isIrreducibleResidualRep_fin_one (ρ₀ : ContinuousResidualRep G (Fin 1) k) :
    IsIrreducibleResidualRep ρ₀ :=
  isIrreducibleResidualRep_of_span_eq_top (span_range_residual_fin_one_eq_top ρ₀)

/-- Every continuous character `ρ₀ : ContinuousResidualRep G (Fin 1) k` unconditionally satisfies
`GaloisDeformation.HasScalarCentralizer ρ₀.hom`. -/
theorem hasScalarCentralizer_residual_fin_one (ρ₀ : ContinuousResidualRep G (Fin 1) k) :
    GaloisDeformation.HasScalarCentralizer ρ₀.hom :=
  hasScalarCentralizer_fin_one ρ₀.hom

/-- For every `ρ₀ : ContinuousResidualRep G (Fin 1) k`, `centralizerSubalgebra ρ₀ = ⊥`. -/
@[simp] theorem centralizerSubalgebra_fin_one (ρ₀ : ContinuousResidualRep G (Fin 1) k) :
    centralizerSubalgebra ρ₀ = ⊥ :=
  (hasScalarCentralizer_iff_centralizerSubalgebra_eq_bot ρ₀).mp
    (hasScalarCentralizer_residual_fin_one ρ₀)

/-- Every surjective `ρ₀ : ContinuousResidualRep G (Fin 2) k` spans `Matrix (Fin 2) (Fin 2) k` over
`k` (characteristic-free, including `char(k) = 2`). -/
theorem span_range_residual_of_surjective_gl2 {ρ₀ : ContinuousResidualRep G (Fin 2) k}
    (hsurj : Function.Surjective ρ₀.hom) :
    Submodule.span k (Set.range fun g : G ↦ (ρ₀.hom g : Matrix (Fin 2) (Fin 2) k)) = ⊤ := by
  have hrange : (Set.range fun g : G ↦ (ρ₀.hom g : Matrix (Fin 2) (Fin 2) k)) =
      Set.range fun M : Matrix.GeneralLinearGroup (Fin 2) k ↦ (M : Matrix (Fin 2) (Fin 2) k) :=
    Set.ext fun _ ↦ ⟨fun ⟨g, hg⟩ ↦ ⟨ρ₀.hom g, hg⟩, fun ⟨M, hM⟩ ↦ let ⟨g, hg⟩ := hsurj M
      ⟨g, (congrArg (fun N : Matrix.GeneralLinearGroup (Fin 2) k ↦
        (N : Matrix (Fin 2) (Fin 2) k)) hg).trans hM⟩⟩
  exact hrange ▸ span_range_gl2_eq_top k

/-- Every surjective `ρ₀ : ContinuousResidualRep G (Fin 2) k` is irreducible. -/
theorem isIrreducibleResidualRep_of_surjective_gl2 {ρ₀ : ContinuousResidualRep G (Fin 2) k}
    (hsurj : Function.Surjective ρ₀.hom) : IsIrreducibleResidualRep ρ₀ :=
  isIrreducibleResidualRep_of_span_eq_top (span_range_residual_of_surjective_gl2 hsurj)

/-- Every surjective `ρ₀ : ContinuousResidualRep G (Fin 2) k` satisfies
`GaloisDeformation.HasScalarCentralizer ρ₀.hom`. -/
theorem hasScalarCentralizer_residual_of_surjective_gl2 {ρ₀ : ContinuousResidualRep G (Fin 2) k}
    (hsurj : Function.Surjective ρ₀.hom) : GaloisDeformation.HasScalarCentralizer ρ₀.hom :=
  hasScalarCentralizer_of_surjective_gl2 hsurj

/-- Every surjective `ρ₀ : ContinuousResidualRep G (Fin 2) k` has `centralizerSubalgebra ρ₀ = ⊥`. -/
theorem centralizerSubalgebra_eq_bot_of_surjective_gl2 {ρ₀ : ContinuousResidualRep G (Fin 2) k}
    (hsurj : Function.Surjective ρ₀.hom) : centralizerSubalgebra ρ₀ = ⊥ :=
  (hasScalarCentralizer_iff_centralizerSubalgebra_eq_bot ρ₀).mp
    (hasScalarCentralizer_residual_of_surjective_gl2 hsurj)

/-- Negative witness: `trivialResidualRep G (Fin 2) k` is not irreducible. -/
theorem not_isIrreducibleResidualRep_trivialResidualRep_fin_two :
    ¬ IsIrreducibleResidualRep (trivialResidualRep G (Fin 2) k) := by
  intro hirr
  let e₀ : Fin 2 → k := ![1, 0]
  let W : Submodule k (Fin 2 → k) := Submodule.span k {e₀}
  have hinv : ∀ g : G, ∀ v ∈ W,
      Matrix.mulVecLin ((trivialResidualRep G (Fin 2) k).hom g : Matrix (Fin 2) (Fin 2) k) v ∈
        W := fun g v hv ↦ by
    rwa [trivialResidualRep_hom, MonoidHom.one_apply, Units.val_one, Matrix.mulVecLin_one,
      LinearMap.id_apply]
  rcases hirr.2 W hinv with hbot | htop
  · have he₀ : e₀ ∈ W := Submodule.subset_span rfl
    rw [hbot, Submodule.mem_bot] at he₀
    exact one_ne_zero (congrFun he₀ 0)
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top : ![0, 1] ∈ W)
    have h0 : c = 0 := by simpa [e₀] using congrFun hc 0
    have h1 := congrFun hc 1
    rw [h0, zero_smul] at h1
    exact zero_ne_one h1
end BurnsideSchur

/-! ### 3. Stabilizer rigidity, pullback bijectivity, and Schlessinger $(\mathrm{H}_4)$ -/

section StabilizerRigidity
variable {O : Type u} [CommRing O] {k : Type v} [Field k] [Algebra O k]
  {G : Type uG} [Group G] [TopologicalSpace G] {n : Type un} [Fintype n] [DecidableEq n]

variable (n) in
/-- The scalar congruence subgroup $(1 + \mathfrak{m}_A) \cdot I_n$ inside
`GaloisDeformation.kerAugmentationGL n A`. -/
def scalarKerSubgroup (A : ArtinLocalAlg O k) :
    Subgroup (GaloisDeformation.kerAugmentationGL n A) where
  carrier := {u : GaloisDeformation.kerAugmentationGL n A |
    ∃ m : A.obj.left, ∃ hm : m ∈ maximalIdeal A.obj.left,
      u = GaloisDeformation.scalarOneAddMaximal A m hm}
  one_mem' := ⟨0, Ideal.zero_mem _, (GaloisDeformation.scalarOneAddMaximal_zero A).symm⟩
  mul_mem' := by
    rintro _ _ ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, rfl⟩
    have hm : m₁ + m₂ + m₁ * m₂ ∈ maximalIdeal A.obj.left :=
      Ideal.add_mem _ (Ideal.add_mem _ hm₁ hm₂) (Ideal.mul_mem_left _ m₁ hm₂)
    refine ⟨m₁ + m₂ + m₁ * m₂, hm, Subtype.ext <| Units.ext ?_⟩
    rw [Subgroup.coe_mul, Units.val_mul, GaloisDeformation.val_coe_scalarOneAddMaximal,
      GaloisDeformation.val_coe_scalarOneAddMaximal,
      GaloisDeformation.val_coe_scalarOneAddMaximal, ← map_mul]
    congr 1
    ring
  inv_mem' := by
    rintro _ ⟨m, hm, rfl⟩
    have hu : IsUnit (1 + m) := by
      rw [ArtinLocalAlg.isUnit_iff_augmentation_ne_zero, map_add, map_one,
        A.augmentation_eq_zero_iff.mpr hm, add_zero]
      exact one_ne_zero
    obtain ⟨v, hv⟩ := hu
    have hinv_mem : (↑v⁻¹ : A.obj.left) - 1 ∈ maximalIdeal A.obj.left := by
      rw [← A.augmentation_eq_zero_iff, map_sub, map_one]
      have hmul : A.augmentation ((v : A.obj.left) * (↑v⁻¹ : A.obj.left)) = 1 := by
        rw [Units.mul_inv, map_one]
      rw [map_mul, hv, map_add, map_one, A.augmentation_eq_zero_iff.mpr hm, add_zero,
        one_mul] at hmul
      rw [hmul, sub_self]
    refine ⟨(↑v⁻¹ : A.obj.left) - 1, hinv_mem, inv_eq_of_mul_eq_one_right ?_⟩
    apply Subtype.ext
    apply Units.ext
    rw [Subgroup.coe_mul, Units.val_mul, Subgroup.coe_one, Units.val_one,
      GaloisDeformation.val_coe_scalarOneAddMaximal,
      GaloisDeformation.val_coe_scalarOneAddMaximal, ← map_mul, add_sub_cancel, ← hv,
      Units.mul_inv, map_one]

/-- Membership characterization for `scalarKerSubgroup n A`. -/
@[scoped simp] theorem mem_scalarKerSubgroup_iff {A : ArtinLocalAlg O k}
    {u : GaloisDeformation.kerAugmentationGL n A} : u ∈ scalarKerSubgroup n A ↔
      ∃ m : A.obj.left, ∃ hm : m ∈ maximalIdeal A.obj.left,
        u = GaloisDeformation.scalarOneAddMaximal A m hm := Iff.rfl

/-- Every `scalarOneAddMaximal A m hm` belongs to `scalarKerSubgroup n A`. -/
theorem scalarOneAddMaximal_mem_scalarKerSubgroup (A : ArtinLocalAlg O k) (m : A.obj.left)
    (hm : m ∈ maximalIdeal A.obj.left) :
    GaloisDeformation.scalarOneAddMaximal (n := n) A m hm ∈ scalarKerSubgroup n A := ⟨m, hm, rfl⟩

/-- Along any surjective morphism `g : A'' ⟶ A` in `ArtinLocalAlg O k`, `mapKerAugmentationGL g`
maps `scalarKerSubgroup n A''` surjectively onto `scalarKerSubgroup n A`. -/
theorem scalarKerSubgroup_map_of_surjective {A'' A : ArtinLocalAlg O k} (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom) :
    (scalarKerSubgroup n A'').map (GaloisDeformation.mapKerAugmentationGL g) =
      scalarKerSubgroup n A := by
  ext u
  rw [Subgroup.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨m'', hm'', rfl⟩, rfl⟩
    rw [GaloisDeformation.mapKerAugmentationGL_scalarOneAddMaximal]
    exact scalarOneAddMaximal_mem_scalarKerSubgroup A (g.hom.left.hom m'') _
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨m'', hm'', rfl⟩ := GaloisDeformation.maximalIdeal_map_surjective_of_surjective g hg m hm
    exact ⟨GaloisDeformation.scalarOneAddMaximal A'' m'' hm'',
      scalarOneAddMaximal_mem_scalarKerSubgroup A'' m'' hm'',
      GaloisDeformation.mapKerAugmentationGL_scalarOneAddMaximal g m'' hm''⟩

/-- **Continuous Artinian commutant rigidity**: under `HasScalarCentralizer ρ₀.hom`, every matrix
over `A` commuting with all `ρ.hom g` of `ρ : ContFramedLift ρ₀ A` is scalar. -/
theorem commutant_contFramedLift_eq_scalar {ρ₀ : ContinuousResidualRep G n k}
    (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom) (A : ArtinLocalAlg O k)
    (ρ : ContFramedLift ρ₀ A) (M : Matrix n n A.obj.left)
    (hM : ∀ g : G, (ρ.hom g : Matrix n n A.obj.left) * M =
      M * (ρ.hom g : Matrix n n A.obj.left)) : ∃ a : A.obj.left, M = Matrix.scalar n a :=
  GaloisDeformation.commutant_framedLift_eq_scalar hcent A ρ.toFramedLift M hM

/-- **Pointwise stabilizer characterization on `ContFramedLift`**: under
`HasScalarCentralizer ρ₀.hom`, `u : kerAugmentationGL n A` fixes `ρ : ContFramedLift ρ₀ A` iff
`u = scalarOneAddMaximal A m hm` for some `m ∈ maximalIdeal A.obj.left`. -/
theorem smul_contFramedLift_eq_self_iff {ρ₀ : ContinuousResidualRep G n k}
    (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom) {A : ArtinLocalAlg O k}
    {ρ : ContFramedLift ρ₀ A} {u : GaloisDeformation.kerAugmentationGL n A} :
    u • ρ = ρ ↔ ∃ m : A.obj.left, ∃ hm : m ∈ maximalIdeal A.obj.left,
      u = GaloisDeformation.scalarOneAddMaximal A m hm := by
  rw [← ContFramedLift.toFramedLift_eq_iff, ContFramedLift.toFramedLift_smul]
  exact GaloisDeformation.smul_framedLift_eq_self_iff hcent

/-- Set-level stabilizer equality `{u : kerAugmentationGL n A | u • ρ = ρ} = (1 + 𝔪_A) · I_n` under
`HasScalarCentralizer ρ₀.hom`. -/
theorem setOf_smul_contFramedLift_eq_self {ρ₀ : ContinuousResidualRep G n k}
    (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom) (A : ArtinLocalAlg O k)
    (ρ : ContFramedLift ρ₀ A) : {u : GaloisDeformation.kerAugmentationGL n A | u • ρ = ρ} =
      {u : GaloisDeformation.kerAugmentationGL n A |
        ∃ m : A.obj.left, ∃ hm : m ∈ maximalIdeal A.obj.left,
          u = GaloisDeformation.scalarOneAddMaximal A m hm} :=
  Set.ext fun _ ↦ smul_contFramedLift_eq_self_iff hcent

/-- **Subgroup stabilizer rigidity on `ContFramedLift`**: under `HasScalarCentralizer ρ₀.hom`, the
stabilizer of any `ρ : ContFramedLift ρ₀ A` equals `scalarKerSubgroup n A`. -/
theorem stabilizer_contFramedLift_eq_scalarKerSubgroup {ρ₀ : ContinuousResidualRep G n k}
    (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom) (A : ArtinLocalAlg O k)
    (ρ : ContFramedLift ρ₀ A) :
    MulAction.stabilizer (GaloisDeformation.kerAugmentationGL n A) ρ = scalarKerSubgroup n A := by
  ext u
  rw [MulAction.mem_stabilizer_iff, mem_scalarKerSubgroup_iff]
  exact smul_contFramedLift_eq_self_iff hcent

/-- **Stabilizer surjectivity along Artinian surjections**: under `[IsTopologicalGroup G]` and
`HasScalarCentralizer ρ₀.hom`, along any surjective `g : A'' ⟶ A`, every element stabilizing
`ContFramedLift.map g ρ''` lifts along `mapKerAugmentationGL g` to an element stabilizing `ρ''`. -/
theorem exists_smul_contFramedLift_eq_self_of_surjective [IsTopologicalGroup G]
    {ρ₀ : ContinuousResidualRep G n k} (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom)
    {A'' A : ArtinLocalAlg O k} (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom)
    (ρ'' : ContFramedLift ρ₀ A'') {u : GaloisDeformation.kerAugmentationGL n A}
    (hu : u • ContFramedLift.map g ρ'' = ContFramedLift.map g ρ'') :
    ∃ u'' : GaloisDeformation.kerAugmentationGL n A'',
      u'' • ρ'' = ρ'' ∧ GaloisDeformation.mapKerAugmentationGL g u'' = u := by
  have hu' : u • GaloisDeformation.FramedLift.map g ρ''.toFramedLift =
      GaloisDeformation.FramedLift.map g ρ''.toFramedLift := by
    rw [← ContFramedLift.toFramedLift_map, ← ContFramedLift.toFramedLift_smul]
    exact congrArg ContFramedLift.toFramedLift hu
  obtain ⟨u'', hu''fix, hu''map⟩ :=
    GaloisDeformation.exists_smul_eq_self_mapKerAugmentationGL_of_surjective hcent g hg
      ρ''.toFramedLift hu'
  exact ⟨u'', ContFramedLift.toFramedLift_injective hu''fix, hu''map⟩

/-- Subgroup-image form of stabilizer surjectivity along any surjective morphism `g : A'' ⟶ A` in
`ArtinLocalAlg O k` under `HasScalarCentralizer ρ₀.hom`. -/
theorem stabilizer_contFramedLift_map_of_surjective [IsTopologicalGroup G]
    {ρ₀ : ContinuousResidualRep G n k} (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom)
    {A'' A : ArtinLocalAlg O k} (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom)
    (ρ'' : ContFramedLift ρ₀ A'') :
    (MulAction.stabilizer (GaloisDeformation.kerAugmentationGL n A'') ρ'').map
        (GaloisDeformation.mapKerAugmentationGL g) =
      MulAction.stabilizer (GaloisDeformation.kerAugmentationGL n A)
        (ContFramedLift.map g ρ'') := by
  rw [stabilizer_contFramedLift_eq_scalarKerSubgroup hcent A'' ρ'',
    stabilizer_contFramedLift_eq_scalarKerSubgroup hcent A (ContFramedLift.map g ρ'')]
  exact scalarKerSubgroup_map_of_surjective g hg

/-- **Strong surjective pullback bijectivity for `contDeformationFunctor`**: under
`HasScalarCentralizer ρ₀.hom`, `schlessingerPullbackMap (contDeformationFunctor O ρ₀) f g hg` is
bijective for every `f : A' ⟶ A` and surjective `g : A'' ⟶ A` in `ArtinLocalAlg O k`. -/
theorem bijective_schlessingerPullbackMap_contDeformationFunctor_of_hasScalarCentralizer
    [IsTopologicalGroup G] {ρ₀ : ContinuousResidualRep G n k}
    (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom) {A' A'' A : ArtinLocalAlg O k}
    (f : A' ⟶ A) (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom) :
    Function.Bijective (schlessingerPullbackMap (contDeformationFunctor O ρ₀) f g hg) :=
  bijective_schlessingerPullbackMap_contDeformationFunctor_of_centralizer_surj ρ₀ f g hg
    fun ρ'' _ hw ↦ exists_smul_contFramedLift_eq_self_of_surjective hcent g hg ρ'' hw

/-- Bundled pullback bijection `ContDeformation ρ₀ (A' ×_A A'') ≃` fiber product of deformations
under `HasScalarCentralizer ρ₀.hom` along any surjective `g : A'' ⟶ A`. -/
noncomputable def contDeformationPullbackEquivOfHasScalarCentralizer [IsTopologicalGroup G]
    {ρ₀ : ContinuousResidualRep G n k} (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom)
    {A' A'' A : ArtinLocalAlg O k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom) :
    ContDeformation ρ₀ (ArtinLocalAlg.pullback f g hg) ≃
      {p : ContDeformation ρ₀ A' × ContDeformation ρ₀ A'' //
        ContDeformation.map f p.1 = ContDeformation.map g p.2} :=
  Equiv.ofBijective (schlessingerPullbackMap (contDeformationFunctor O ρ₀) f g hg)
    (bijective_schlessingerPullbackMap_contDeformationFunctor_of_hasScalarCentralizer hcent f g hg)

/-- Applying `contDeformationPullbackEquivOfHasScalarCentralizer` agrees with
`schlessingerPullbackMap`. -/
@[simp] theorem contDeformationPullbackEquivOfHasScalarCentralizer_apply [IsTopologicalGroup G]
    {ρ₀ : ContinuousResidualRep G n k} (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom)
    {A' A'' A : ArtinLocalAlg O k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom)
    (x : ContDeformation ρ₀ (ArtinLocalAlg.pullback f g hg)) :
    contDeformationPullbackEquivOfHasScalarCentralizer hcent f g hg x =
      schlessingerPullbackMap (contDeformationFunctor O ρ₀) f g hg x := rfl

/-- **Mazur's surjective-pullback preservation theorem**: under `HasScalarCentralizer ρ₀.hom`,
`contDeformationFunctor O ρ₀` satisfies `TauCeti.Deformation.PreservesSchlessingerPullbacks`. -/
theorem preservesSchlessingerPullbacks_contDeformationFunctor_of_hasScalarCentralizer
    [IsTopologicalGroup G] {ρ₀ : ContinuousResidualRep G n k}
    (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom) :
    PreservesSchlessingerPullbacks (contDeformationFunctor O ρ₀) :=
  ⟨fun f g hg ↦
    bijective_schlessingerPullbackMap_contDeformationFunctor_of_hasScalarCentralizer hcent f g hg⟩

/-- **Mazur's $(\mathrm{H}_4)$ theorem for continuous Galois deformations**: under
`HasScalarCentralizer ρ₀.hom`, `contDeformationFunctor O ρ₀` satisfies `HasSchlessingerH4`. -/
theorem hasSchlessingerH4_contDeformationFunctor_of_hasScalarCentralizer [IsTopologicalGroup G]
    {ρ₀ : ContinuousResidualRep G n k} (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom) :
    HasSchlessingerH4 (contDeformationFunctor O ρ₀) where
  bijective_pullback_self_of_isSmallExtension f hf :=
    bijective_schlessingerPullbackMap_contDeformationFunctor_of_hasScalarCentralizer
      hcent f f hf.surjective

/-- Bridge to `TauCeti.Deformation.PreservesSurjectivePullbacks` and `SatisfiesH4` for
`contDeformationFunctor O ρ₀` under `HasScalarCentralizer ρ₀.hom`. -/
theorem preservesSurjectivePullbacks_contDeformationFunctor_of_hasScalarCentralizer
    [IsTopologicalGroup G] {ρ₀ : ContinuousResidualRep G n k}
    (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom) :
    PreservesSurjectivePullbacks (contDeformationFunctor O ρ₀) ∧
      SatisfiesH4 (contDeformationFunctor O ρ₀) :=
  ⟨⟨fun f g hg ↦
    bijective_schlessingerPullbackMap_contDeformationFunctor_of_hasScalarCentralizer hcent f g hg⟩,
   ⟨fun f hf ↦
    bijective_schlessingerPullbackMap_contDeformationFunctor_of_hasScalarCentralizer
      hcent f f hf.surjective⟩⟩

/-- Burnside matrix-spanning specialization: if `ρ₀` spans `Matrix n n k` over `k`, then
`contDeformationFunctor O ρ₀` preserves all surjective pullbacks. -/
theorem preservesSchlessingerPullbacks_contDeformationFunctor_of_span_eq_top [IsTopologicalGroup G]
    {ρ₀ : ContinuousResidualRep G n k}
    (hspan : Submodule.span k (Set.range fun g : G ↦ (ρ₀.hom g : Matrix n n k)) = ⊤) :
    PreservesSchlessingerPullbacks (contDeformationFunctor O ρ₀) :=
  preservesSchlessingerPullbacks_contDeformationFunctor_of_hasScalarCentralizer
    (hasScalarCentralizer_residual_of_span_eq_top hspan)

/-- Burnside matrix-spanning specialization: if `ρ₀` spans `Matrix n n k` over `k`, then
`contDeformationFunctor O ρ₀` satisfies `HasSchlessingerH4`. -/
theorem hasSchlessingerH4_contDeformationFunctor_of_span_eq_top [IsTopologicalGroup G]
    {ρ₀ : ContinuousResidualRep G n k}
    (hspan : Submodule.span k (Set.range fun g : G ↦ (ρ₀.hom g : Matrix n n k)) = ⊤) :
    HasSchlessingerH4 (contDeformationFunctor O ρ₀) :=
  hasSchlessingerH4_contDeformationFunctor_of_hasScalarCentralizer
    (hasScalarCentralizer_residual_of_span_eq_top hspan)

/-- Schur specialization: over an algebraically closed residue field `k`, every irreducible
`ρ₀ : ContinuousResidualRep G n k` satisfies `HasSchlessingerH4 (contDeformationFunctor O ρ₀)`. -/
theorem hasSchlessingerH4_contDeformationFunctor_of_isIrreducibleResidualRep [IsTopologicalGroup G]
    [IsAlgClosed k] {ρ₀ : ContinuousResidualRep G n k} (hirr : IsIrreducibleResidualRep ρ₀) :
    HasSchlessingerH4 (contDeformationFunctor O ρ₀) :=
  hasSchlessingerH4_contDeformationFunctor_of_hasScalarCentralizer
    (hasScalarCentralizer_of_isIrreducibleResidualRep hirr)

/-- Every surjective `ρ₀ : ContinuousResidualRep G (Fin 2) k` satisfies
`HasSchlessingerH4 (contDeformationFunctor O ρ₀)`. -/
theorem hasSchlessingerH4_contDeformationFunctor_of_surjective_gl2 [IsTopologicalGroup G]
    {ρ₀ : ContinuousResidualRep G (Fin 2) k} (hsurj : Function.Surjective ρ₀.hom) :
    HasSchlessingerH4 (contDeformationFunctor O ρ₀) :=
  hasSchlessingerH4_contDeformationFunctor_of_hasScalarCentralizer
    (hasScalarCentralizer_residual_of_surjective_gl2 hsurj)

/-- **Unconditional surjective-pullback preservation in dimension one**: every continuous character
`ρ₀ : ContinuousResidualRep G (Fin 1) k` unconditionally satisfies
`PreservesSchlessingerPullbacks (contDeformationFunctor O ρ₀)`. -/
theorem preservesSchlessingerPullbacks_contDeformationFunctor_fin_one [IsTopologicalGroup G]
    (ρ₀ : ContinuousResidualRep G (Fin 1) k) :
    PreservesSchlessingerPullbacks (contDeformationFunctor O ρ₀) :=
  preservesSchlessingerPullbacks_contDeformationFunctor_of_hasScalarCentralizer
    (hasScalarCentralizer_residual_fin_one ρ₀)

/-- **Unconditional $(\mathrm{H}_4)$ in dimension one**: every continuous character
`ρ₀ : ContinuousResidualRep G (Fin 1) k` unconditionally satisfies
`HasSchlessingerH4 (contDeformationFunctor O ρ₀)`. -/
theorem hasSchlessingerH4_contDeformationFunctor_fin_one [IsTopologicalGroup G]
    (ρ₀ : ContinuousResidualRep G (Fin 1) k) : HasSchlessingerH4 (contDeformationFunctor O ρ₀) :=
  hasSchlessingerH4_contDeformationFunctor_of_hasScalarCentralizer
    (hasScalarCentralizer_residual_fin_one ρ₀)
end StabilizerRigidity

/-! ### 4. Hypothesis-sharpness counterexamples along $k[X]/(X^3) \to k[\varepsilon]$ -/

section SharpnessCounterexamples

/-- Underlying matrix of `unipotentUpperGL2 a` is `![![1, a], ![0, 1]]`. -/
@[scoped simp] theorem coe_unipotentUpperGL2 {R : Type*} [CommRing R] (a : R) :
    (unipotentUpperGL2 a : Matrix (Fin 2) (Fin 2) R) = Matrix.of ![![1, a], ![0, 1]] := rfl

/-- Entry evaluation of `unipotentUpperGL2 a` at `(i, j)`. -/
@[scoped simp] theorem unipotentUpperGL2_apply {R : Type*} [CommRing R] (a : R) (i j : Fin 2) :
    unipotentUpperGL2 a i j = Matrix.of ![![1, a], ![0, 1]] i j := rfl

/-- Evaluation of `padicToZModMulHom p` at `g : Multiplicative ℤ_[p]`. -/
@[simp] theorem padicToZModMulHom_apply (p : ℕ) [Fact p.Prime] (g : Multiplicative ℤ_[p]) :
    padicToZModMulHom p g =
      Multiplicative.ofAdd (PadicInt.toZMod (Multiplicative.toAdd g)) := rfl

section GeneralOpenKerCounterexample
variable {O : Type u} [CommRing O] {k : Type v} [Field k] [Algebra O k]
  {G : Type uG} [Group G] [TopologicalSpace G]

private noncomputable def cubeAlgEquivAdjoin :
    (ArtinLocalAlg.cubeAlg O k).obj.left ≃+* AdjoinRoot ((X : k[X]) ^ 3) := RingEquiv.refl _

private noncomputable def dualAlgEquiv :
    (ArtinLocalAlg.dualNumbers O k).obj.left ≃+* k[ε] := RingEquiv.refl _

private noncomputable def cubeAlgConst : k →+* (ArtinLocalAlg.cubeAlg O k).obj.left :=
  (cubeAlgEquivAdjoin (O := O) (k := k)).symm.toRingHom.comp (AdjoinRoot.of ((X : k[X]) ^ 3))

private noncomputable def cubeAlgGen : (ArtinLocalAlg.cubeAlg O k).obj.left :=
  (cubeAlgEquivAdjoin (O := O) (k := k)).symm (AdjoinRoot.root ((X : k[X]) ^ 3))

private lemma cubeAlgEquivAdjoin_gen :
    cubeAlgEquivAdjoin (O := O) (k := k) cubeAlgGen = AdjoinRoot.root ((X : k[X]) ^ 3) := rfl

private lemma cubeAlgGen_mem_maximalIdeal :
    cubeAlgGen (O := O) (k := k) ∈ maximalIdeal (ArtinLocalAlg.cubeAlg O k).obj.left :=
  (ArtinLocalAlg.cubeAlg O k).augmentation_eq_zero_iff.mp
    (ArtinLocalAlg.augmentation_cubeAlg_root O k)

private lemma cubeAlgGen_sq_ne_zero : cubeAlgGen (O := O) (k := k) ^ 2 ≠ 0 := fun h ↦
  ArtinLocalAlg.adjoinRoot_X_cube_root_sq_ne_zero k <| by
    have hm := congrArg (cubeAlgEquivAdjoin (O := O) (k := k)) h
    rwa [map_pow, cubeAlgEquivAdjoin_gen, map_zero] at hm

private lemma cubeAlgToDualNumbers_apply_eq (x : (ArtinLocalAlg.cubeAlg O k).obj.left) :
    dualAlgEquiv (O := O) (k := k) ((ArtinLocalAlg.cubeAlgToDualNumbers O k).hom.left.hom x) =
      ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom k (cubeAlgEquivAdjoin x) := by
  let φk : AdjoinRoot ((X : k[X]) ^ 3) →ₐ[k] k[ε] :=
    AdjoinRoot.liftAlgHom ((X : k[X]) ^ 3) (Algebra.ofId k k[ε]) DualNumber.eps
      (by rw [eval₂_pow, eval₂_X, pow_succ, pow_two, DualNumber.eps_mul_eps, zero_mul])
  have hφ : φk = ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom k :=
    AdjoinRoot.algHom_ext <| (AdjoinRoot.liftAlgHom_root _ _ _ _).trans
      (ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom_root k).symm
  have h1 : dualAlgEquiv ((ArtinLocalAlg.cubeAlgToDualNumbers O k).hom.left.hom x) =
      φk (cubeAlgEquivAdjoin x) := DFunLike.congr_fun (ArtinLocalAlg.cubeAlgToDualNumbers_def O k) x
  exact h1.trans (DFunLike.congr_fun hφ (cubeAlgEquivAdjoin x))

private lemma cubeAlg_aug_zero_mul_gen_sq {m : (ArtinLocalAlg.cubeAlg O k).obj.left}
    (hm : m ∈ maximalIdeal (ArtinLocalAlg.cubeAlg O k).obj.left) :
    m * cubeAlgGen (O := O) (k := k) ^ 2 = 0 := by
  have heq : (ArtinLocalAlg.cubeAlg O k).augmentation.toRingHom.comp
      (cubeAlgEquivAdjoin (O := O) (k := k)).symm.toRingHom =
      (ArtinLocalAlg.truncatedPoly k 3).augmentation.toRingHom := by
    apply AdjoinRoot.ringHom_ext
    · ext c : 1
      exact (ArtinLocalAlg.augmentation_cubeAlg_of O c).trans
        (ArtinLocalAlg.truncatedPoly_augmentation_of 3 c).symm
    · exact (ArtinLocalAlg.augmentation_cubeAlg_root O k).trans
        (ArtinLocalAlg.truncatedPoly_augmentation_root 3).symm
  have haugk : (ArtinLocalAlg.truncatedPoly k 3).augmentation (cubeAlgEquivAdjoin m) = 0 :=
    (DFunLike.congr_fun heq (cubeAlgEquivAdjoin m)).symm.trans
      ((ArtinLocalAlg.cubeAlg O k).augmentation_eq_zero_iff.mpr hm)
  apply (cubeAlgEquivAdjoin (O := O) (k := k)).injective
  rw [map_mul, map_pow, cubeAlgEquivAdjoin_gen, map_zero]
  exact ArtinLocalAlg.adjoinRoot_X_cube_aug_zero_mul_root_sq haugk

private noncomputable def cubeUnipotentContFramedLift [IsTopologicalGroup G]
    (χ : G →* Multiplicative k) (hopen : IsOpen (χ.ker : Set G))
    (m : (ArtinLocalAlg.cubeAlg O k).obj.left)
    (hm : m ∈ maximalIdeal (ArtinLocalAlg.cubeAlg O k).obj.left) :
    ContFramedLift (trivialResidualRep G (Fin 2) k) (ArtinLocalAlg.cubeAlg O k) where
  hom :=
    { toFun := fun g ↦ unipotentUpperGL2 (cubeAlgConst (Multiplicative.toAdd (χ g)) * m)
      map_one' := by rw [map_one, toAdd_one, map_zero, zero_mul, unipotentUpperGL2_zero]
      map_mul' := fun g h ↦ by rw [map_mul, toAdd_mul, map_add, add_mul, unipotentUpperGL2_add] }
  augmentation_map g := by
    ext i j
    rw [Matrix.GeneralLinearGroup.map_apply, MonoidHom.coe_mk, OneHom.coe_mk,
      unipotentUpperGL2_apply, trivialResidualRep_hom, MonoidHom.one_apply]
    have haug0 : (ArtinLocalAlg.cubeAlg O k).augmentation
        (cubeAlgConst (Multiplicative.toAdd (χ g)) * m) = 0 := by
      rw [map_mul, (ArtinLocalAlg.cubeAlg O k).augmentation_eq_zero_iff.mpr hm, mul_zero]
    revert i j
    rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
    exact ⟨⟨map_one (ArtinLocalAlg.cubeAlg O k).augmentation.toRingHom, haug0⟩,
      ⟨map_zero (ArtinLocalAlg.cubeAlg O k).augmentation.toRingHom,
       map_one (ArtinLocalAlg.cubeAlg O k).augmentation.toRingHom⟩⟩
  isOpen_ker := isOpen_subgroup_of_le_isOpen hopen fun g hg ↦ by
    have hg0 : Multiplicative.toAdd (χ g) = 0 := by rw [MonoidHom.mem_ker.mp hg, toAdd_one]
    change unipotentUpperGL2 (cubeAlgConst (Multiplicative.toAdd (χ g)) * m) = 1
    rw [hg0, map_zero, zero_mul, unipotentUpperGL2_zero]

private lemma cubeUnipotentContFramedLift_hom_apply [IsTopologicalGroup G]
    (χ : G →* Multiplicative k) (hopen : IsOpen (χ.ker : Set G))
    (m : (ArtinLocalAlg.cubeAlg O k).obj.left)
    (hm : m ∈ maximalIdeal (ArtinLocalAlg.cubeAlg O k).obj.left) (g : G) :
    (cubeUnipotentContFramedLift (O := O) χ hopen m hm).hom g =
      unipotentUpperGL2 (cubeAlgConst (Multiplicative.toAdd (χ g)) * m) := rfl

/-- **Sharpness counterexample on `cubeAlg O k ⟶ dualNumbers O k` (open-kernel character form)**:
for any topological group `G` admitting `χ : G →* Multiplicative k` with `χ ≠ 1` and
`IsOpen (χ.ker : Set G)`, the Schlessinger self-pullback map of
`contDeformationFunctor O (trivialResidualRep G (Fin 2) k)` along
`ArtinLocalAlg.cubeAlgToDualNumbers O k` ($k[X]/(X^3) \to k[\varepsilon]$) is NOT injective. -/
theorem not_injective_schlessingerPullbackMap_trivialResidualRep_of_open_ker [IsTopologicalGroup G]
    {χ : G →* Multiplicative k} (hχ : χ ≠ 1) (hopen : IsOpen (χ.ker : Set G)) :
    ¬ Function.Injective (schlessingerPullbackMap
      (contDeformationFunctor O (trivialResidualRep G (Fin 2) k))
      (ArtinLocalAlg.cubeAlgToDualNumbers O k) (ArtinLocalAlg.cubeAlgToDualNumbers O k)
      ArtinLocalAlg.cubeAlgToDualNumbers_surjective) := by
  intro hinj
  have hg₀_ex : ∃ g₀ : G, Multiplicative.toAdd (χ g₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hχ (MonoidHom.ext fun g ↦ Multiplicative.toAdd.injective ((hall g).trans toAdd_one.symm))
  obtain ⟨g₀, hc₀⟩ := hg₀_ex
  set c₀ : k := Multiplicative.toAdd (χ g₀)
  let C := ArtinLocalAlg.cubeAlg O k
  let p := ArtinLocalAlg.cubeAlgToDualNumbers O k
  let hp := ArtinLocalAlg.cubeAlgToDualNumbers_surjective (Λ := O) (k := k)
  let ρtriv := trivialResidualRep G (Fin 2) k
  let t : C.obj.left := cubeAlgGen
  have ht : t ∈ maximalIdeal C.obj.left := cubeAlgGen_mem_maximalIdeal
  have ht2 : t ^ 2 ∈ maximalIdeal C.obj.left := pow_two t ▸ Ideal.mul_mem_left _ t ht
  have htt2 : t + t ^ 2 ∈ maximalIdeal C.obj.left := Ideal.add_mem _ ht ht2
  let ρ₁ : ContFramedLift ρtriv C := cubeUnipotentContFramedLift χ hopen t ht
  let ρ₂ : ContFramedLift ρtriv C := cubeUnipotentContFramedLift χ hopen (t + t ^ 2) htt2
  have hpt2 : p.hom.left.hom (t ^ 2) = 0 := (dualAlgEquiv (O := O) (k := k)).injective <| by
    rw [map_zero, cubeAlgToDualNumbers_apply_eq, map_pow, cubeAlgEquivAdjoin_gen]
    exact ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom_root_sq k
  have hmap_eq : ContFramedLift.map p ρ₁ = ContFramedLift.map p ρ₂ := by
    apply ContFramedLift.ext
    apply MonoidHom.ext
    intro g
    rw [ContFramedLift.map_hom_apply, ContFramedLift.map_hom_apply]
    ext i j
    rw [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.map_apply,
      cubeUnipotentContFramedLift_hom_apply, cubeUnipotentContFramedLift_hom_apply,
      unipotentUpperGL2_apply, unipotentUpperGL2_apply]
    revert i j
    rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
    refine ⟨⟨rfl, ?_⟩, ⟨rfl, rfl⟩⟩
    change p.hom.left.hom (cubeAlgConst (Multiplicative.toAdd (χ g)) * t) =
      p.hom.left.hom (cubeAlgConst (Multiplicative.toAdd (χ g)) * (t + t ^ 2))
    rw [mul_add, map_add, map_mul (p.hom.left.hom) _ (t ^ 2), hpt2, mul_zero, add_zero]
  let E₀₀ : Matrix (Fin 2) (Fin 2) C.obj.left :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then t else 0
  let u' : GaloisDeformation.kerAugmentationGL (Fin 2) C :=
    GaloisDeformation.oneAddMaximal C E₀₀ fun i j ↦ by
      simp only [E₀₀, Matrix.of_apply]
      split_ifs
      · exact ht
      · exact Ideal.zero_mem _
  have hu'conj : u' • ρ₁ = ρ₂ := by
    apply ContFramedLift.ext
    apply MonoidHom.ext
    intro g
    rw [ContFramedLift.smul_hom_apply]
    apply mul_inv_eq_of_eq_mul
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, GaloisDeformation.val_coe_oneAddMaximal,
      cubeUnipotentContFramedLift_hom_apply, cubeUnipotentContFramedLift_hom_apply,
      coe_unipotentUpperGL2, coe_unipotentUpperGL2]
    ext i j
    revert i j
    rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
    refine ⟨⟨by simp [E₀₀, Matrix.mul_apply, Fin.sum_univ_two], ?_⟩,
      ⟨by simp [E₀₀, Matrix.mul_apply, Fin.sum_univ_two],
       by simp [E₀₀, Matrix.mul_apply, Fin.sum_univ_two]⟩⟩
    simp only [E₀₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply,
      Matrix.of_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, and_self, and_false,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, add_zero, zero_add]
    ring
  let z₁ := (contFramedPullbackEquiv ρtriv p p hp).symm ⟨(ρ₁, ρ₁), rfl⟩
  let z₂ := (contFramedPullbackEquiv ρtriv p p hp).symm ⟨(ρ₁, ρ₂), hmap_eq⟩
  have hz₁_fst := contFramedPullbackEquiv_symm_fst ρtriv p p hp ⟨(ρ₁, ρ₁), rfl⟩
  have hz₁_snd := contFramedPullbackEquiv_symm_snd ρtriv p p hp ⟨(ρ₁, ρ₁), rfl⟩
  have hz₂_fst := contFramedPullbackEquiv_symm_fst ρtriv p p hp ⟨(ρ₁, ρ₂), hmap_eq⟩
  have hz₂_snd := contFramedPullbackEquiv_symm_snd ρtriv p p hp ⟨(ρ₁, ρ₂), hmap_eq⟩
  have hcomp_eq :
      schlessingerPullbackMap (contDeformationFunctor O ρtriv) p p hp (ContDeformation.mk z₁) =
        schlessingerPullbackMap (contDeformationFunctor O ρtriv) p p hp
          (ContDeformation.mk z₂) := by
    refine Subtype.ext <| Prod.ext ?_ ?_
    · change ContDeformation.map (ArtinLocalAlg.pullbackFst p p hp) (ContDeformation.mk z₁) =
        ContDeformation.map (ArtinLocalAlg.pullbackFst p p hp) (ContDeformation.mk z₂)
      rw [ContDeformation.map_mk, ContDeformation.map_mk, hz₁_fst, hz₂_fst]
    · change ContDeformation.map (ArtinLocalAlg.pullbackSnd p p hp) (ContDeformation.mk z₁) =
        ContDeformation.map (ArtinLocalAlg.pullbackSnd p p hp) (ContDeformation.mk z₂)
      rw [ContDeformation.map_mk, ContDeformation.map_mk, hz₁_snd, hz₂_snd]
      exact ContDeformation.mk_eq_mk_iff.mpr (areContStrictlyEquivalent_iff.mpr ⟨u', hu'conj⟩)
  obtain ⟨u, hu⟩ :=
    areContStrictlyEquivalent_iff.mp (ContDeformation.mk_eq_mk_iff.mp (hinj hcomp_eq))
  let u₁ := GaloisDeformation.mapKerAugmentationGL (ArtinLocalAlg.pullbackFst p p hp) u
  let u₂ := GaloisDeformation.mapKerAugmentationGL (ArtinLocalAlg.pullbackSnd p p hp) u
  have hu₁ : u₁ • ρ₁ = ρ₁ := by
    have h := congrArg (ContFramedLift.map (ArtinLocalAlg.pullbackFst p p hp)) hu
    rwa [ContFramedLift.map_smul, hz₁_fst, hz₂_fst] at h
  have hu₂ : u₂ • ρ₁ = ρ₂ := by
    have h := congrArg (ContFramedLift.map (ArtinLocalAlg.pullbackSnd p p hp)) hu
    rwa [ContFramedLift.map_smul, hz₁_snd, hz₂_snd] at h
  let U₁ : Matrix (Fin 2) (Fin 2) C.obj.left := (u₁.1 : Matrix (Fin 2) (Fin 2) C.obj.left)
  let U₂ : Matrix (Fin 2) (Fin 2) C.obj.left := (u₂.1 : Matrix (Fin 2) (Fin 2) C.obj.left)
  let κc₀ : C.obj.left := cubeAlgConst c₀
  let κinv : C.obj.left := cubeAlgConst c₀⁻¹
  have hκ_mul : κinv * κc₀ = 1 := by
    dsimp only [κinv, κc₀]
    rw [← map_mul, inv_mul_cancel₀ hc₀, map_one]
  have htU₁ : t * (U₁ 0 0 - U₁ 1 1) = 0 := by
    have hg₀ := congrArg (fun ρ ↦ ρ.hom g₀) hu₁
    rw [ContFramedLift.smul_hom_apply] at hg₀
    have hmat := congrArg Units.val (mul_inv_eq_iff_eq_mul.mp hg₀)
    rw [Units.val_mul, Units.val_mul, cubeUnipotentContFramedLift_hom_apply,
      coe_unipotentUpperGL2] at hmat
    have h01 := congrFun (congrFun hmat 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one] at h01
    have hdiff : κc₀ * (t * (U₁ 0 0 - U₁ 1 1)) = 0 := by
      change cubeAlgConst c₀ * (t * (U₁ 0 0 - U₁ 1 1)) = 0
      linear_combination h01
    linear_combination κinv * hdiff - (t * (U₁ 0 0 - U₁ 1 1)) * hκ_mul
  have hpU₂_diff :
      ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom k
        (cubeAlgEquivAdjoin (U₂ 0 0 - U₂ 1 1)) = 0 := by
    have hpull : GaloisDeformation.mapKerAugmentationGL p u₁ =
        GaloisDeformation.mapKerAugmentationGL p u₂ := by
      simp only [u₁, u₂, ← MonoidHom.comp_apply, ← GaloisDeformation.mapKerAugmentationGL_comp,
        ArtinLocalAlg.pullback_condition]
    have h00 := congrArg (fun w : GaloisDeformation.kerAugmentationGL (Fin 2) _ ↦ w.1 0 0) hpull
    have h11 := congrArg (fun w : GaloisDeformation.kerAugmentationGL (Fin 2) _ ↦ w.1 1 1) hpull
    simp only [GaloisDeformation.coe_mapKerAugmentationGL_apply,
      Matrix.GeneralLinearGroup.map_apply] at h00 h11
    have h00' : p.hom.left.hom (U₁ 0 0) = p.hom.left.hom (U₂ 0 0) := h00
    have h11' : p.hom.left.hom (U₁ 1 1) = p.hom.left.hom (U₂ 1 1) := h11
    have hp_sub : p.hom.left.hom (U₂ 0 0 - U₂ 1 1) = p.hom.left.hom (U₁ 0 0 - U₁ 1 1) := by
      rw [map_sub, map_sub, h00', h11']
    rw [← cubeAlgToDualNumbers_apply_eq, hp_sub, cubeAlgToDualNumbers_apply_eq]
    apply ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom_eq_zero_of_root_mul_eq_zero
    have heq0 := congrArg (cubeAlgEquivAdjoin (O := O) (k := k)) htU₁
    rwa [map_mul, cubeAlgEquivAdjoin_gen, map_zero] at heq0
  obtain ⟨d, hd⟩ := (ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom_eq_zero_iff
    (x := cubeAlgEquivAdjoin (U₂ 0 0 - U₂ 1 1))).mp hpU₂_diff
  have htU₂ : t * (U₂ 0 0 - U₂ 1 1) = 0 := by
    apply (cubeAlgEquivAdjoin (O := O) (k := k)).injective
    rw [map_mul, cubeAlgEquivAdjoin_gen, hd, map_zero]
    have hring : AdjoinRoot.root ((X : k[X]) ^ 3) *
        (AdjoinRoot.of _ d * AdjoinRoot.root ((X : k[X]) ^ 3) ^ 2) =
        AdjoinRoot.of _ d * AdjoinRoot.root ((X : k[X]) ^ 3) ^ 3 := by ring
    rw [hring, ArtinLocalAlg.adjoinRoot_X_cube_root_pow_three k, mul_zero]
  have ht2U₂ : U₂ 1 1 * t ^ 2 = 0 := by
    have hg₀ := congrArg (fun ρ ↦ ρ.hom g₀) hu₂
    rw [ContFramedLift.smul_hom_apply] at hg₀
    have hmat := congrArg Units.val (mul_inv_eq_iff_eq_mul.mp hg₀)
    rw [Units.val_mul, Units.val_mul, cubeUnipotentContFramedLift_hom_apply,
      cubeUnipotentContFramedLift_hom_apply, coe_unipotentUpperGL2, coe_unipotentUpperGL2] at hmat
    have h01 := congrFun (congrFun hmat 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one] at h01
    have hrel : κc₀ * (U₂ 1 1 * t ^ 2 - t * (U₂ 0 0 - U₂ 1 1)) = 0 := by
      change cubeAlgConst c₀ * (U₂ 1 1 * t ^ 2 - t * (U₂ 0 0 - U₂ 1 1)) = 0
      linear_combination -h01
    linear_combination κinv * hrel - (U₂ 1 1 * t ^ 2 - t * (U₂ 0 0 - U₂ 1 1)) * hκ_mul + htU₂
  have hm₂ : U₂ 1 1 - 1 ∈ maximalIdeal C.obj.left := by
    have h := (GaloisDeformation.mem_kerAugmentationGL_iff (u := u₂.1)).mp u₂.2 1 1
    rwa [Matrix.one_apply_eq] at h
  have hkill : (U₂ 1 1 - 1) * t ^ 2 = 0 := cubeAlg_aug_zero_mul_gen_sq hm₂
  have htsq0 : t ^ 2 = 0 := by linear_combination ht2U₂ - hkill
  exact cubeAlgGen_sq_ne_zero htsq0

/-- **Failure of Schlessinger's $(\mathrm{H}_4)$ for `trivialResidualRep G (Fin 2) k` (open-kernel
character form)**: if `G` admits `χ : G →* Multiplicative k` with `χ ≠ 1` and open kernel, then
`contDeformationFunctor O (trivialResidualRep G (Fin 2) k)` fails `HasSchlessingerH4`. -/
theorem not_hasSchlessingerH4_contDeformationFunctor_trivial_of_open_ker [IsTopologicalGroup G]
    {χ : G →* Multiplicative k} (hχ : χ ≠ 1) (hopen : IsOpen (χ.ker : Set G)) :
    ¬ HasSchlessingerH4 (contDeformationFunctor O (trivialResidualRep G (Fin 2) k)) := fun hH4 ↦
  not_injective_schlessingerPullbackMap_trivialResidualRep_of_open_ker (O := O) hχ hopen
    (hH4.bijective_pullback_self_of_isSmallExtension (ArtinLocalAlg.cubeAlgToDualNumbers O k)
      ArtinLocalAlg.isSmallExtension_cubeAlgToDualNumbers).1

/-- Under the same open-kernel character hypothesis, the continuous deformation functor of
`trivialResidualRep G (Fin 2) k` fails `PreservesSchlessingerPullbacks`. -/
theorem not_preservesSchlessingerPullbacks_contDeformationFunctor_trivial_of_open_ker
    [IsTopologicalGroup G] {χ : G →* Multiplicative k} (hχ : χ ≠ 1)
    (hopen : IsOpen (χ.ker : Set G)) : ¬ PreservesSchlessingerPullbacks
      (contDeformationFunctor O (trivialResidualRep G (Fin 2) k)) := fun hP ↦
  not_hasSchlessingerH4_contDeformationFunctor_trivial_of_open_ker (O := O) hχ hopen
    (@PreservesSchlessingerPullbacks.toHasSchlessingerH4 _ _ _ _ _ _ hP)

/-- **Additive-homomorphism form (`ψ : Additive G →+ k`) of pullback non-injectivity**: if `G`
admits a nonzero `ψ : Additive G →+ k` whose kernel `{g : G | ψ (ofMul g) = 0}` is open in `G`,
then `schlessingerPullbackMap` for `trivialResidualRep G (Fin 2) k` along
`ArtinLocalAlg.cubeAlgToDualNumbers O k` is NOT injective. -/
theorem not_injective_schlessingerPullbackMap_trivialResidualRep_of_addHom [IsTopologicalGroup G]
    {ψ : Additive G →+ k} (hψ : ψ ≠ 0) (hopen : IsOpen {g : G | ψ (Additive.ofMul g) = 0}) :
    ¬ Function.Injective (schlessingerPullbackMap
      (contDeformationFunctor O (trivialResidualRep G (Fin 2) k))
      (ArtinLocalAlg.cubeAlgToDualNumbers O k) (ArtinLocalAlg.cubeAlgToDualNumbers O k)
      ArtinLocalAlg.cubeAlgToDualNumbers_surjective) := by
  let χ : G →* Multiplicative k :=
    { toFun := fun g ↦ Multiplicative.ofAdd (ψ (Additive.ofMul g))
      map_one' := by rw [ofMul_one, map_zero, ofAdd_zero]
      map_mul' := fun g h ↦ by rw [ofMul_mul, map_add, ofAdd_add] }
  have hχ : χ ≠ 1 := fun h1 ↦ hψ <| AddMonoidHom.ext fun x ↦ by
    have hx := congrArg Multiplicative.toAdd (DFunLike.congr_fun h1 (Additive.toMul x))
    simpa [χ] using hx
  have hker : (χ.ker : Set G) = {g : G | ψ (Additive.ofMul g) = 0} := by
    ext g
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_ofPred_eq, χ, MonoidHom.coe_mk,
      OneHom.coe_mk]
    exact ⟨fun hg ↦ congrArg Multiplicative.toAdd hg, fun hg ↦ by rw [hg, ofAdd_zero]⟩
  exact not_injective_schlessingerPullbackMap_trivialResidualRep_of_open_ker hχ (hker ▸ hopen)

/-- **Additive-homomorphism form (`ψ : Additive G →+ k`) of failure of $(\mathrm{H}_4)$**: if `G`
admits `ψ : Additive G →+ k` with `ψ ≠ 0` and open kernel `{g : G | ψ (ofMul g) = 0}`, then
`contDeformationFunctor O (trivialResidualRep G (Fin 2) k)` fails `HasSchlessingerH4`. -/
theorem not_hasSchlessingerH4_contDeformationFunctor_trivial_of_addHom [IsTopologicalGroup G]
    {ψ : Additive G →+ k} (hψ : ψ ≠ 0) (hopen : IsOpen {g : G | ψ (Additive.ofMul g) = 0}) :
    ¬ HasSchlessingerH4 (contDeformationFunctor O (trivialResidualRep G (Fin 2) k)) := fun hH4 ↦
  not_injective_schlessingerPullbackMap_trivialResidualRep_of_addHom (O := O) hψ hopen
    (hH4.bijective_pullback_self_of_isSmallExtension (ArtinLocalAlg.cubeAlgToDualNumbers O k)
      ArtinLocalAlg.isSmallExtension_cubeAlgToDualNumbers).1

/-- Continuous additive-homomorphism form into discrete `k`: if `ψ : Additive G →+ k` is nonzero
and `g ↦ ψ (Additive.ofMul g)` is continuous for `[DiscreteTopology k]`, then
`contDeformationFunctor O (trivialResidualRep G (Fin 2) k)` fails `HasSchlessingerH4`. -/
theorem not_hasSchlessingerH4_contDeformationFunctor_trivial_of_continuous_addHom
    [IsTopologicalGroup G] [TopologicalSpace k] [DiscreteTopology k] {ψ : Additive G →+ k}
    (hψ : ψ ≠ 0) (hcont : Continuous (fun g : G ↦ ψ (Additive.ofMul g))) :
    ¬ HasSchlessingerH4 (contDeformationFunctor O (trivialResidualRep G (Fin 2) k)) :=
  not_hasSchlessingerH4_contDeformationFunctor_trivial_of_addHom hψ
    ((isOpen_discrete ({(0 : k)} : Set k)).preimage hcont)
end GeneralOpenKerCounterexample

section ConcreteGroupCounterexamples

/-- Canonical integer-cast character `Multiplicative ℤ →* Multiplicative k` (`n ↦ n · 1_k`). -/
def intCastMulHom (k : Type v) [Field k] : Multiplicative ℤ →* Multiplicative k where
  toFun g := Multiplicative.ofAdd ((Multiplicative.toAdd g : ℤ) : k)
  map_one' := by rw [toAdd_one, Int.cast_zero, ofAdd_zero]
  map_mul' g h := by rw [toAdd_mul, Int.cast_add, ofAdd_add]

/-- Evaluation of `intCastMulHom k` at `g : Multiplicative ℤ`. -/
@[simp] theorem intCastMulHom_apply (k : Type v) [Field k] (g : Multiplicative ℤ) :
    intCastMulHom k g = Multiplicative.ofAdd ((Multiplicative.toAdd g : ℤ) : k) := rfl

/-- Over every field `k` (of arbitrary characteristic), `intCastMulHom k` is nontrivial. -/
theorem intCastMulHom_ne_one (k : Type v) [Field k] : intCastMulHom k ≠ 1 := fun h ↦ by
  have h1 := congrArg Multiplicative.toAdd (DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ℤ)))
  rw [intCastMulHom_apply, toAdd_ofAdd, toAdd_ofAdd, Int.cast_one, MonoidHom.one_apply,
    toAdd_one] at h1
  exact one_ne_zero h1

/-- **Discrete `Multiplicative ℤ` non-injectivity counterexample**: over every `(O, k)`, the
self-pullback map of `contDeformationFunctor O (trivialResidualRep (Multiplicative ℤ) (Fin 2) k)`
along `ArtinLocalAlg.cubeAlgToDualNumbers O k` is NOT injective. -/
theorem not_injective_schlessingerPullbackMap_trivial_multiplicative_int (O : Type u) [CommRing O]
    (k : Type v) [Field k] [Algebra O k] : ¬ Function.Injective (schlessingerPullbackMap
      (contDeformationFunctor O (trivialResidualRep (Multiplicative ℤ) (Fin 2) k))
      (ArtinLocalAlg.cubeAlgToDualNumbers O k) (ArtinLocalAlg.cubeAlgToDualNumbers O k)
      ArtinLocalAlg.cubeAlgToDualNumbers_surjective) :=
  not_injective_schlessingerPullbackMap_trivialResidualRep_of_open_ker
    (intCastMulHom_ne_one k) (isOpen_discrete _)

/-- **Discrete `Multiplicative ℤ` failure of $(\mathrm{H}_4)$**: over every `(O, k)`,
`contDeformationFunctor O (trivialResidualRep (Multiplicative ℤ) (Fin 2) k)` fails
`HasSchlessingerH4`. -/
theorem not_hasSchlessingerH4_contDeformationFunctor_trivial_multiplicative_int (O : Type u)
    [CommRing O] (k : Type v) [Field k] [Algebra O k] : ¬ HasSchlessingerH4
      (contDeformationFunctor O (trivialResidualRep (Multiplicative ℤ) (Fin 2) k)) :=
  not_hasSchlessingerH4_contDeformationFunctor_trivial_of_open_ker
    (intCastMulHom_ne_one k) (isOpen_discrete _)

/-- Complete sharpness summary on discrete `G = Multiplicative ℤ` over arbitrary `(O, k)`. -/
theorem sharpness_trivialResidualRep_multiplicative_int (O : Type u) [CommRing O] (k : Type v)
    [Field k] [Algebra O k] : ¬ GaloisDeformation.HasScalarCentralizer
        (trivialResidualRep (Multiplicative ℤ) (Fin 2) k).hom ∧
      ¬ Function.Injective (schlessingerPullbackMap
          (contDeformationFunctor O (trivialResidualRep (Multiplicative ℤ) (Fin 2) k))
          (ArtinLocalAlg.cubeAlgToDualNumbers O k) (ArtinLocalAlg.cubeAlgToDualNumbers O k)
          ArtinLocalAlg.cubeAlgToDualNumbers_surjective) ∧
      ¬ HasSchlessingerH4
          (contDeformationFunctor O (trivialResidualRep (Multiplicative ℤ) (Fin 2) k)) :=
  ⟨not_hasScalarCentralizer_trivialResidualRep_fin_two,
   not_injective_schlessingerPullbackMap_trivial_multiplicative_int O k,
   not_hasSchlessingerH4_contDeformationFunctor_trivial_multiplicative_int O k⟩

/-- **Finite `Multiplicative (ZMod p)` failure of $(\mathrm{H}_4)$ in characteristic $p$**: over any
field `k` of characteristic `p`, `trivialResidualRep (Multiplicative (ZMod p)) (Fin 2) k` fails
`HasSchlessingerH4`. -/
theorem not_hasSchlessingerH4_contDeformationFunctor_trivial_zmod (O : Type u) [CommRing O]
    (p : ℕ) [Fact p.Prime] (k : Type v) [Field k] [CharP k p] [Algebra O k] : ¬ HasSchlessingerH4
      (contDeformationFunctor O (trivialResidualRep (Multiplicative (ZMod p)) (Fin 2) k)) := by
  let χ : Multiplicative (ZMod p) →* Multiplicative k :=
    { toFun := fun g ↦ Multiplicative.ofAdd (ZMod.castHom (dvd_refl p) k (Multiplicative.toAdd g))
      map_one' := by rw [toAdd_one, map_zero, ofAdd_zero]
      map_mul' := fun g h ↦ by rw [toAdd_mul, map_add, ofAdd_add] }
  have hχ : χ ≠ 1 := fun h1 ↦ by
    have hval := congrArg Multiplicative.toAdd
      (DFunLike.congr_fun h1 (Multiplicative.ofAdd (1 : ZMod p)))
    change ZMod.castHom (dvd_refl p) k 1 = 0 at hval
    rw [map_one] at hval
    exact one_ne_zero hval
  exact not_hasSchlessingerH4_contDeformationFunctor_trivial_of_open_ker hχ (isOpen_discrete _)

/-- For every prime `p`, `padicToZModMulHom p` on `Multiplicative ℤ_[p]` satisfies `≠ 1`. -/
theorem padicToZModMulHom_ne_one (p : ℕ) [Fact p.Prime] : padicToZModMulHom p ≠ 1 := fun h ↦ by
  have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h1 := congrArg Multiplicative.toAdd (DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ℤ_[p])))
  rw [padicToZModMulHom_apply, toAdd_ofAdd, toAdd_ofAdd, map_one, MonoidHom.one_apply,
    toAdd_one] at h1
  exact one_ne_zero h1

/-- **Profinite `Multiplicative ℤ_[p]` non-injectivity counterexample**: for prime `p` and `[Algebra
O (ZMod p)]`, `schlessingerPullbackMap` for `trivialResidualRep (Multiplicative ℤ_[p]) (Fin 2)`
along `cubeAlgToDualNumbers O (ZMod p)` is NOT injective. -/
theorem not_injective_schlessingerPullbackMap_trivial_padicInt (O : Type u) [CommRing O] (p : ℕ)
    [Fact p.Prime] [Algebra O (ZMod p)] : ¬ Function.Injective (schlessingerPullbackMap
      (contDeformationFunctor O (trivialResidualRep (Multiplicative ℤ_[p]) (Fin 2) (ZMod p)))
      (ArtinLocalAlg.cubeAlgToDualNumbers O (ZMod p))
      (ArtinLocalAlg.cubeAlgToDualNumbers O (ZMod p))
      ArtinLocalAlg.cubeAlgToDualNumbers_surjective) :=
  not_injective_schlessingerPullbackMap_trivialResidualRep_of_open_ker
    (padicToZModMulHom_ne_one p) (isOpen_ker_padicToZModMulHom p)

/-- **Profinite `Multiplicative ℤ_[p]` failure of $(\mathrm{H}_4)$**: for prime `p` and `[Algebra O
(ZMod p)]`, `trivialResidualRep (Multiplicative ℤ_[p]) (Fin 2) (ZMod p)` fails
`HasSchlessingerH4`. -/
theorem not_hasSchlessingerH4_contDeformationFunctor_trivial_padicInt (O : Type u) [CommRing O]
    (p : ℕ) [Fact p.Prime] [Algebra O (ZMod p)] : ¬ HasSchlessingerH4
      (contDeformationFunctor O (trivialResidualRep (Multiplicative ℤ_[p]) (Fin 2) (ZMod p))) :=
  not_hasSchlessingerH4_contDeformationFunctor_trivial_of_open_ker
    (padicToZModMulHom_ne_one p) (isOpen_ker_padicToZModMulHom p)

/-- **Complete non-discrete profinite sharpness theorem on `Multiplicative ℤ_[p]`**: for every prime
`p` and commutative ring `O` with `[Algebra O (ZMod p)]`, `Multiplicative ℤ_[p]` is non-discrete,
`trivialResidualRep (Multiplicative ℤ_[p]) (Fin 2) (ZMod p)` fails `HasScalarCentralizer`, its
self-pullback comparison along `cubeAlgToDualNumbers O (ZMod p)` is non-injective, and
`contDeformationFunctor O` fails `HasSchlessingerH4`. -/
theorem sharpness_trivialResidualRep_padicInt
    (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Algebra O (ZMod p)] :
    ¬ DiscreteTopology (Multiplicative ℤ_[p]) ∧
      ¬ GaloisDeformation.HasScalarCentralizer
          (trivialResidualRep (Multiplicative ℤ_[p]) (Fin 2) (ZMod p)).hom ∧
      ¬ Function.Injective (schlessingerPullbackMap
          (contDeformationFunctor O (trivialResidualRep (Multiplicative ℤ_[p]) (Fin 2) (ZMod p)))
          (ArtinLocalAlg.cubeAlgToDualNumbers O (ZMod p))
          (ArtinLocalAlg.cubeAlgToDualNumbers O (ZMod p))
          ArtinLocalAlg.cubeAlgToDualNumbers_surjective) ∧
      ¬ HasSchlessingerH4
          (contDeformationFunctor O (trivialResidualRep (Multiplicative ℤ_[p]) (Fin 2) (ZMod p))) :=
  ⟨not_discreteTopology_multiplicative_padicInt p,
   not_hasScalarCentralizer_trivialResidualRep_fin_two,
   not_injective_schlessingerPullbackMap_trivial_padicInt O p,
   not_hasSchlessingerH4_contDeformationFunctor_trivial_padicInt O p⟩

end ConcreteGroupCounterexamples
end SharpnessCounterexamples
end MazurDeformation
