/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.SimpleRing.Primitive
public import Mathlib.Algebra.DirectSum.Idempotents

import PaperLib.RepresentationTheory.Algebra.Burnside
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.RingTheory.Semisimple.DoubleCentralizer
import TauCeti.RingTheory.Semisimple.Wedderburn.Presentation

/-!
# Jacobson Density for Subspaces, Left Primitive Bridges, and Maschke–Frobenius Decomposition

This module develops structural results in noncommutative representation theory and semisimple
rings on canonical Mathlib, TauCeti, and PaperLib carriers, proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), directly reusing Mathlib's
`jacobson_density` and `Module.Finite.toModuleEnd_moduleEnd_surjective` as well as TauCeti's
`LinearIndependent.exists_smul_eq`, `TauCeti.toModuleEnd_moduleEnd_bijective`, and
`IsSemisimpleRing.wedderburnPresentation`:

1. **Jacobson Density for Finitely Generated Subspaces**: extending `Module.End A V`-linear maps on
   finitely generated `Module.End A V`-submodules to scalar multiplication by an element of `A`
   (`PaperLib.RepresentationTheory.Algebra.jacobsonDensity_submodule_linearMap_interpolation`).
2. **Left Primitive Rings and the Wedderburn–Artin Bridge**: faithful primitive finite-tuple
   density interpolation, injectivity of the double centralizer map, elementwise two-sided ideal
   primeness, and the left Artinian primitive matrix characterization $A \simeq M_n(D)$.
3. **Maschke–Frobenius Central-Idempotent Decomposition**: central component $A$-submodules
   `z • M`, internal direct-sum decomposition of arbitrary left $A$-modules, canonical Wedderburn
   block idempotents, simple corner product decomposition $A \simeq \prod_i e_i A e_i$, and
   minimal two-sided block ideals.

## Main definitions

Inside `PaperLib.RepresentationTheory.Algebra`:

* `centralMulLinearMap`: left multiplication by a central element as an `A`-linear endomorphism
  of a left `A`-module `M`.
* `centralIdempotentComponent`: the central component `A`-submodule `z • M` determined by
  `z : Subring.center A`.
* `semisimpleBlockCount`, `semisimpleCentralIdempotent`, `semisimpleRingEquivPiCorner`,
  `semisimpleBlockIdeal`: canonical Wedderburn–Artin block count, primitive central idempotents,
  corner product isomorphism, and minimal block ideals of a semisimple ring `A`.

## Main results

Inside `PaperLib.RepresentationTheory.Algebra`:

* `jacobsonDensity_submodule_linearMap_interpolation`: realizing `Module.End A V`-linear maps
  on finitely generated subspaces by elements of `A`.
* `isLeftPrimitiveRing_dense_interpolation`, `jacobsonDensity_faithfulPrimitive_injective`,
  `isLeftPrimitiveRing_twoSidedIdeal_prime`,
  `exists_ringEquiv_matrix_of_isArtinianRing_of_isLeftPrimitiveRing`,
  `isLeftPrimitiveRing_iff_exists_ringEquiv_matrix_of_isArtinianRing`: primitive ring density,
  two-sided ideal primeness, and Artinian Wedderburn–Artin equivalence.
* `directSum_isInternal_centralIdempotentComponent`, `semisimpleBlockIdeal_isAtom`,
  `semisimpleModule_directSum_isInternal`, `maschkeFrobenius_centralIdempotent_decomposition`,
  `maschkeFrobenius_semisimpleAlgebra_decomposition`: Maschke–Frobenius central-idempotent
  decomposition for semisimple rings and algebras.

## References

* [N. Jacobson, *Structure of Rings*][Jacobson1956] (1956), Colloq. Publ., Amer. Math. Soc.
  **37**, Ch. II & Ch. IV, Zbl 0073.02002.
* [N. Jacobson, *Basic Algebra. II*][jacobson1989] (1989), 2nd ed., W. H. Freeman, New York,
  Ch. 4, ISBN 0-7167-1933-9, MR1009787.
* [F. Lorenz, *Algebra. Volume II: Fields with Structure, Algebras and Advanced Topics*][Lorenz2008]
  (2008), Universitext, Springer, Ch. 28, doi:10.1007/978-0-387-72488-1, ISBN 978-0-387-72488-1.
* [T. Y. Lam, *Lectures on Modules and Rings*][lam_1999] (1999), Graduate Texts in Mathematics
  **189**, Springer, Ch. 1 & Ch. 4, doi:10.1007/978-1-4612-0525-8.

## Tags

Jacobson density, primitive ring, Wedderburn–Artin, semisimple ring, central idempotent,
Maschke–Frobenius decomposition
-/

public section

namespace PaperLib.RepresentationTheory.Algebra

universe u v w

/-! ### 1. Jacobson Density for Finitely Generated Subspaces -/

section JacobsonDensity

/-- **Jacobson Density Theorem (finite-dimensional subspace extension)**: for a simple left
$A$-module $V$, any finitely generated $\mathrm{End}_A(V)$-submodule
$W \le \mathrm{End}_A(V) \curvearrowright V$ and any $\mathrm{End}_A(V)$-linear map
$g : W \to_{\mathrm{End}_A(V)} V$ are realized by scalar multiplication with a single element
$a \in A$. -/
theorem jacobsonDensity_submodule_linearMap_interpolation
    {A : Type u} {V : Type v} [Ring A] [AddCommGroup V] [Module A V] [IsSimpleModule A V]
    (W : Submodule (Module.End A V) V) [Module.Finite (Module.End A V) W]
    (g : W →ₗ[Module.End A V] V) :
    ∃ a : A, ∀ w : W, g w = a • (w : V) := by
  classical
  obtain ⟨f, hf⟩ := g.exists_extend
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := Module.End A V) (M := W)
  obtain ⟨a, ha⟩ := jacobson_density f (s.image Subtype.val)
  refine ⟨a, fun w ↦ (LinearMap.congr_fun hf w).symm.trans ?_⟩
  have hw_top : w ∈ Submodule.span (Module.End A V) (s : Set W) := hs.symm ▸ Submodule.mem_top
  induction hw_top using Submodule.span_induction with
  | mem x hx => exact ha x.1 (Finset.mem_image_of_mem Subtype.val hx)
  | zero => simp
  | add x y _ _ hx hy => simp only [Submodule.coe_add, map_add, smul_add]; rw [hx, hy]
  | smul d x _ hx =>
    simp only [SetLike.val_smul, map_smul]
    rw [hx, Module.End.smul_def, Module.End.smul_def, map_smul]

end JacobsonDensity

/-! ### 2. Left Primitive Rings and the Wedderburn–Artin Bridge -/

section LeftPrimitive

/-- **Faithful Primitive Ring Density Corollary**: if `A` is a left primitive ring, then there
exists a faithful simple left `A`-module `V` such that `A` interpolates every finite
`Module.End A V`-linearly independent tuple in `V` to any target tuple. -/
theorem isLeftPrimitiveRing_dense_interpolation (A : Type u) [Ring A] [IsLeftPrimitiveRing A] :
    ∃ (V : Type u) (instG : AddCommGroup V) (instM : Module A V),
      let _ : AddCommGroup V := instG
      let _ : Module A V := instM
      IsSimpleModule A V ∧ FaithfulSMul A V ∧
      (∀ (ι : Type w) [Finite ι] (v : ι → V),
        LinearIndependent (Module.End A V) v → ∀ w : ι → V, ∃ a : A, ∀ i : ι, a • v i = w i) := by
  obtain ⟨V, instG, instM, hS, hF⟩ := (isLeftPrimitiveRing_iff (R := A)).mp inferInstance
  let _ : AddCommGroup V := instG; let _ : Module A V := instM
  exact ⟨V, instG, instM, hS, hF, fun _ _ _ hv w ↦ hv.exists_smul_eq w⟩

/-- **Faithful simple module density and injectivity**: for any faithful simple left `A`-module
`V`, `A` is left primitive, `Module.toModuleEnd (Module.End A V) (S := A) V` is injective, and
`A` satisfies finite-tuple Jacobson density on `V`. -/
theorem jacobsonDensity_faithfulPrimitive_injective {A : Type u} {V : Type v} [Ring A]
    [AddCommGroup V] [Module A V] [IsSimpleModule A V] [FaithfulSMul A V] :
    IsLeftPrimitiveRing A ∧
      Function.Injective (Module.toModuleEnd (Module.End A V) (S := A) V) ∧
      (∀ (ι : Type w) [Finite ι] (v : ι → V),
        LinearIndependent (Module.End A V) v → ∀ w : ι → V, ∃ a : A, ∀ i : ι, a • v i = w i) :=
  ⟨IsLeftPrimitiveRing.of_faithful_simple_module V,
    fun _ _ h ↦ eq_of_smul_eq_smul (α := V) fun v ↦ LinearMap.congr_fun h v,
    fun _ _ _ hv w ↦ hv.exists_smul_eq w⟩

/-- Every left primitive ring is prime on two-sided ideals (`∀ I J, I * J = 0 → I = ⊥ ∨ J = ⊥`). -/
theorem isLeftPrimitiveRing_twoSidedIdeal_prime {A : Type u} [Ring A] [IsLeftPrimitiveRing A] :
    ∀ I J : TwoSidedIdeal A, (∀ x ∈ I, ∀ y ∈ J, x * y = 0) → I = ⊥ ∨ J = ⊥ := by
  have hprime : TwoSidedIdeal.IsPrime (⊥ : TwoSidedIdeal A) :=
    (IsLeftPrimitiveRing.instIsPrimeRing A).isPrime_bot
  intro I J hIJ
  have hmul : I.asIdeal * J.asIdeal ≤ (⊥ : TwoSidedIdeal A).asIdeal :=
    Ideal.mul_le.mpr fun a ha b hb ↦ by
      rw [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_bot]
      exact hIJ a (TwoSidedIdeal.mem_asIdeal.mp ha) b (TwoSidedIdeal.mem_asIdeal.mp hb)
  rcases ((TwoSidedIdeal.isPrime_iff_forall_ideal_mul_le (P := ⊥)).mp hprime).2
    I.asIdeal J.asIdeal hmul with hI | hJ
  · exact Or.inl (le_bot_iff.mp fun x hx ↦
      (TwoSidedIdeal.mem_bot A).mp (hI (TwoSidedIdeal.mem_asIdeal.mpr hx)))
  · exact Or.inr (le_bot_iff.mp fun x hx ↦
      (TwoSidedIdeal.mem_bot A).mp (hJ (TwoSidedIdeal.mem_asIdeal.mpr hx)))

/-- **Wedderburn–Artin Bridge for Left Artinian Primitive Rings**: every left Artinian left
primitive ring $A : \mathrm{Type}\,u$ is ring isomorphic to $M_n(D)$ for some $n \ge 1$ and some
division ring $D : \mathrm{Type}\,u$. -/
theorem exists_ringEquiv_matrix_of_isArtinianRing_of_isLeftPrimitiveRing
    (A : Type u) [Ring A] [IsArtinianRing A] [IsLeftPrimitiveRing A] :
    ∃ (n : ℕ) (_ : 1 ≤ n) (D : Type u) (_ : DivisionRing D),
      Nonempty (A ≃+* Matrix (Fin n) (Fin n) D) := by
  have : IsSimpleRing A := (IsArtinianRing.isLeftPrimitiveRing_iff_isSimpleRing A).mp inferInstance
  obtain ⟨n, hn, D, hD, he⟩ := IsSimpleRing.exists_ringEquiv_matrix_divisionRing (R := A)
  exact ⟨n, Nat.pos_of_ne_zero hn.ne, D, hD, he⟩

/-- Characterization of left Artinian left primitive rings: a left Artinian ring $A$ is left
primitive if and only if $A \simeq M_n(D)$ for some $n \ge 1$ and some division ring $D$. -/
theorem isLeftPrimitiveRing_iff_exists_ringEquiv_matrix_of_isArtinianRing
    (A : Type u) [Ring A] [IsArtinianRing A] :
    IsLeftPrimitiveRing A ↔
      ∃ (n : ℕ) (_ : 1 ≤ n) (D : Type u) (_ : DivisionRing D),
        Nonempty (A ≃+* Matrix (Fin n) (Fin n) D) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · let _ := h
    exact exists_ringEquiv_matrix_of_isArtinianRing_of_isLeftPrimitiveRing A
  · rintro ⟨n, hn, D, _, ⟨e⟩⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact (RingEquiv.isLeftPrimitiveRing_iff e).mpr inferInstance

end LeftPrimitive

/-! ### 3. Maschke–Frobenius Central-Idempotent Decomposition -/

section MaschkeFrobenius

section CentralComponent

variable {A : Type u} [Ring A] (M : Type v) [AddCommGroup M] [Module A M]

/-- Left multiplication by a central element `z : Subring.center A` on a left `A`-module `M`,
packaged as an `A`-linear endomorphism `M →ₗ[A] M`. -/
def centralMulLinearMap (z : Subring.center A) : M →ₗ[A] M where
  toFun m := (z : A) • m
  map_add' := smul_add (z : A)
  map_smul' a m := by rw [RingHom.id_apply, smul_smul, z.2.comm a, ← smul_smul]

/-- Applying `centralMulLinearMap M z` to `m` yields `(z : A) • m`. -/
@[simp, grind =]
theorem centralMulLinearMap_apply (z : Subring.center A) (m : M) :
    centralMulLinearMap M z m = (z : A) • m := by rfl

/-- The `A`-submodule `z • M` of a left `A`-module `M` determined by a central element
`z : Subring.center A`. -/
def centralIdempotentComponent (z : Subring.center A) : Submodule A M :=
  LinearMap.range (centralMulLinearMap M z)

/-- Every scalar multiple `(z : A) • m` belongs to `centralIdempotentComponent M z`. -/
theorem smul_mem_centralIdempotentComponent (z : Subring.center A) (m : M) :
    (z : A) • m ∈ centralIdempotentComponent M z :=
  ⟨m, by rfl⟩

/-- Membership characterization for `centralIdempotentComponent`. -/
theorem mem_centralIdempotentComponent_iff (z : Subring.center A) (x : M) :
    x ∈ centralIdempotentComponent M z ↔ ∃ m : M, (z : A) • m = x := by rfl

/-- When `z : Subring.center A` is idempotent, `x ∈ centralIdempotentComponent M z` if and only if
`(z : A) • x = x`. -/
theorem mem_centralIdempotentComponent_iff_of_isIdempotentElem
    {z : Subring.center A} (hz : IsIdempotentElem (z : A)) (x : M) :
    x ∈ centralIdempotentComponent M z ↔ (z : A) • x = x := by
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun hx ↦ ⟨x, by simpa [centralMulLinearMap_apply] using hx⟩⟩
  calc (z : A) • x = (z : A) • ((z : A) • m) := by rw [← hm, centralMulLinearMap_apply]
    _ = ((z : A) * (z : A)) • m := (mul_smul (z : A) (z : A) m).symm
    _ = x := by rw [hz.eq]; exact hm

end CentralComponent

private theorem iSup_centralIdempotentComponent_eq_top
    {A : Type u} [Ring A] {r : ℕ} {e : Fin r → A}
    (he : CompleteOrthogonalIdempotents e) (hc : ∀ i, e i ∈ Subring.center A)
    (M : Type v) [AddCommGroup M] [Module A M] :
    (⨆ i : Fin r, centralIdempotentComponent M ⟨e i, hc i⟩) = ⊤ := by
  rw [eq_top_iff]
  intro m _
  have hsum : (∑ i : Fin r, e i • m) = m := by rw [← Finset.sum_smul, he.complete, one_smul]
  rw [← hsum]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.mem_iSup_of_mem i (smul_mem_centralIdempotentComponent M ⟨e i, hc i⟩ m)

private theorem iSupIndep_centralIdempotentComponent
    {A : Type u} [Ring A] {r : ℕ} {e : Fin r → A}
    (he : CompleteOrthogonalIdempotents e) (hc : ∀ i, e i ∈ Subring.center A)
    (M : Type v) [AddCommGroup M] [Module A M] :
    iSupIndep (fun i : Fin r ↦ centralIdempotentComponent M ⟨e i, hc i⟩) := by
  intro i
  rw [disjoint_iff, Submodule.eq_bot_iff]
  intro x ⟨hxi, hxbi⟩
  have hle : (⨆ j ≠ i, centralIdempotentComponent M ⟨e j, hc j⟩) ≤
      LinearMap.ker (centralMulLinearMap M ⟨e i, hc i⟩) :=
    iSup₂_le fun j hij _ ⟨m, hm⟩ ↦ by
      rw [LinearMap.mem_ker, centralMulLinearMap_apply, ← hm, centralMulLinearMap_apply,
        ← mul_smul, he.ortho (Ne.symm hij), zero_smul]
  exact ((mem_centralIdempotentComponent_iff_of_isIdempotentElem M (he.idem i) x).mp hxi).symm.trans
    (hle hxbi)

/-- **Internal direct-sum decomposition for complete orthogonal central idempotents**: for any
ring `A`, any finite complete orthogonal family `e : Fin r → A` of central idempotents, and any
left `A`-module `M`, `M` decomposes as the internal direct sum of the `A`-submodules
`centralIdempotentComponent M ⟨e i, hc i⟩`. -/
theorem directSum_isInternal_centralIdempotentComponent
    {A : Type u} [Ring A] {r : ℕ} {e : Fin r → A}
    (he : CompleteOrthogonalIdempotents e) (hc : ∀ i, e i ∈ Subring.center A)
    (M : Type v) [AddCommGroup M] [Module A M] :
    DirectSum.IsInternal (fun i : Fin r ↦ centralIdempotentComponent M ⟨e i, hc i⟩) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_centralIdempotentComponent he hc M)
    (iSup_centralIdempotentComponent_eq_top he hc M)

/-- `ℤ`-submodule version of `directSum_isInternal_centralIdempotentComponent`. -/
theorem directSum_isInternal_centralIdempotentComponent_int
    {A : Type u} [Ring A] {r : ℕ} {e : Fin r → A}
    (he : CompleteOrthogonalIdempotents e) (hc : ∀ i, e i ∈ Subring.center A)
    (M : Type v) [AddCommGroup M] [Module A M] :
    DirectSum.IsInternal
      (fun i : Fin r ↦ (centralIdempotentComponent M ⟨e i, hc i⟩).restrictScalars ℤ) :=
  directSum_isInternal_centralIdempotentComponent he hc M

section SemisimpleBlocks

/-- The number of simple matrix blocks in the Wedderburn–Artin decomposition of a semisimple
ring `A`. -/
noncomputable def semisimpleBlockCount (A : Type u) [Ring A] [IsSemisimpleRing A] : ℕ :=
  (IsSemisimpleRing.wedderburnPresentation A).blockCount

private def toWIdx {A : Type u} [Ring A] [IsSemisimpleRing A]
    (i : Fin (semisimpleBlockCount A)) :
    Fin (IsSemisimpleRing.wedderburnPresentation A).blockCount :=
  i

private def fromWIdx {A : Type u} [Ring A] [IsSemisimpleRing A]
    (j : Fin (IsSemisimpleRing.wedderburnPresentation A).blockCount) :
    Fin (semisimpleBlockCount A) :=
  j

private theorem fromWIdx_toWIdx {A : Type u} [Ring A] [IsSemisimpleRing A]
    (i : Fin (semisimpleBlockCount A)) : fromWIdx (toWIdx i) = i := rfl

section SemisimpleBlocksAPI

variable (A : Type u) [Ring A] [IsSemisimpleRing A]

/-- The `i`-th primitive central idempotent of a semisimple ring `A`. -/
noncomputable def semisimpleCentralIdempotent (i : Fin (semisimpleBlockCount A)) : A :=
  let P := IsSemisimpleRing.wedderburnPresentation A
  P.equiv.symm (Pi.single (toWIdx i)
    (1 : Matrix (Fin (P.degree (toWIdx i))) (Fin (P.degree (toWIdx i)))
      (P.divisionRing (toWIdx i))))

private theorem wedderburn_equiv_semisimpleCentralIdempotent_same
    (i : Fin (semisimpleBlockCount A)) :
    (IsSemisimpleRing.wedderburnPresentation A).equiv (semisimpleCentralIdempotent A i)
      (toWIdx i) = 1 := by
  unfold semisimpleCentralIdempotent
  rw [(IsSemisimpleRing.wedderburnPresentation A).equiv.apply_symm_apply, Pi.single_eq_same]

private theorem wedderburn_equiv_semisimpleCentralIdempotent_ne
    {i : Fin (semisimpleBlockCount A)}
    {j : Fin (IsSemisimpleRing.wedderburnPresentation A).blockCount} (hij : j ≠ toWIdx i) :
    (IsSemisimpleRing.wedderburnPresentation A).equiv (semisimpleCentralIdempotent A i) j = 0 := by
  unfold semisimpleCentralIdempotent
  rw [(IsSemisimpleRing.wedderburnPresentation A).equiv.apply_symm_apply, Pi.single_eq_of_ne hij]

/-- Every canonical block idempotent `semisimpleCentralIdempotent A i` lies in the center
`Subring.center A`. -/
theorem semisimpleCentralIdempotent_mem_center (i : Fin (semisimpleBlockCount A)) :
    semisimpleCentralIdempotent A i ∈ Subring.center A := by
  rw [Subring.mem_center_iff]
  intro a
  apply (IsSemisimpleRing.wedderburnPresentation A).equiv.injective
  funext j
  rw [map_mul, map_mul, Pi.mul_apply, Pi.mul_apply]
  by_cases hij : j = toWIdx i
  · rw [hij, wedderburn_equiv_semisimpleCentralIdempotent_same, mul_one, one_mul]
  · rw [wedderburn_equiv_semisimpleCentralIdempotent_ne A hij, mul_zero, zero_mul]

/-- Every canonical block idempotent `semisimpleCentralIdempotent A i` is idempotent. -/
theorem semisimpleCentralIdempotent_idem (i : Fin (semisimpleBlockCount A)) :
    IsIdempotentElem (semisimpleCentralIdempotent A i) := by
  rw [IsIdempotentElem]
  apply (IsSemisimpleRing.wedderburnPresentation A).equiv.injective
  funext j
  rw [map_mul, Pi.mul_apply]
  by_cases hij : j = toWIdx i
  · rw [hij, wedderburn_equiv_semisimpleCentralIdempotent_same, mul_one]
  · rw [wedderburn_equiv_semisimpleCentralIdempotent_ne A hij, mul_zero]

/-- Distinct canonical block idempotents of a semisimple ring are orthogonal. -/
theorem semisimpleCentralIdempotent_mul_eq_zero {i j : Fin (semisimpleBlockCount A)}
    (hij : i ≠ j) :
    semisimpleCentralIdempotent A i * semisimpleCentralIdempotent A j = 0 := by
  apply (IsSemisimpleRing.wedderburnPresentation A).equiv.injective
  funext k
  rw [map_mul, map_zero, Pi.mul_apply, Pi.zero_apply]
  by_cases hki : k = toWIdx i
  · have hne : toWIdx i ≠ toWIdx j := fun h ↦
      hij (by rw [← fromWIdx_toWIdx i, h, fromWIdx_toWIdx])
    rw [hki, wedderburn_equiv_semisimpleCentralIdempotent_ne A hne, mul_zero]
  · rw [wedderburn_equiv_semisimpleCentralIdempotent_ne A hki, zero_mul]

/-- The canonical block idempotents of a semisimple ring sum to `1`. -/
theorem sum_semisimpleCentralIdempotent :
    ∑ i : Fin (semisimpleBlockCount A), semisimpleCentralIdempotent A i = 1 := by
  apply (IsSemisimpleRing.wedderburnPresentation A).equiv.injective
  funext j
  rw [map_sum, map_one, Finset.sum_apply, Pi.one_apply, Finset.sum_eq_single (fromWIdx j)]
  · exact wedderburn_equiv_semisimpleCentralIdempotent_same A (fromWIdx j)
  · intro c _ hcj
    exact wedderburn_equiv_semisimpleCentralIdempotent_ne A fun h ↦
      hcj (by rw [← fromWIdx_toWIdx c, ← h])
  · intro hj; exact False.elim (hj (Finset.mem_univ _))

/-- The canonical block idempotents of a semisimple ring form a complete orthogonal family. -/
theorem completeOrthogonalIdempotents_semisimpleCentralIdempotent :
    CompleteOrthogonalIdempotents (semisimpleCentralIdempotent A) where
  idem := semisimpleCentralIdempotent_idem A
  ortho _ _ hij := semisimpleCentralIdempotent_mul_eq_zero A hij
  complete := sum_semisimpleCentralIdempotent A

/-- Every canonical block idempotent `semisimpleCentralIdempotent A i` is nonzero. -/
theorem semisimpleCentralIdempotent_ne_zero (i : Fin (semisimpleBlockCount A)) :
    semisimpleCentralIdempotent A i ≠ 0 := by
  intro h0
  let P := IsSemisimpleRing.wedderburnPresentation A
  have h1 : P.equiv (semisimpleCentralIdempotent A i) (toWIdx i) = 0 := by
    rw [h0, map_zero, Pi.zero_apply]
  rw [wedderburn_equiv_semisimpleCentralIdempotent_same] at h1
  let k₀ : Fin (P.degree (toWIdx i)) := ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩
  have h2 := congrArg (fun M ↦ M k₀ k₀) h1
  simp at h2

private noncomputable def semisimpleCornerEquivMatrix (i : Fin (semisimpleBlockCount A)) :
    ((completeOrthogonalIdempotents_semisimpleCentralIdempotent A).idem i).Corner ≃+*
      Matrix (Fin ((IsSemisimpleRing.wedderburnPresentation A).degree (toWIdx i)))
        (Fin ((IsSemisimpleRing.wedderburnPresentation A).degree (toWIdx i)))
        ((IsSemisimpleRing.wedderburnPresentation A).divisionRing (toWIdx i)) where
  toFun x := (IsSemisimpleRing.wedderburnPresentation A).equiv x.1 (toWIdx i)
  invFun M := ⟨(IsSemisimpleRing.wedderburnPresentation A).equiv.symm (Pi.single (toWIdx i) M), by
    let P := IsSemisimpleRing.wedderburnPresentation A
    refine ⟨P.equiv.symm (Pi.single (toWIdx i) M), ?_⟩
    apply P.equiv.injective
    funext j
    rw [map_mul, map_mul, P.equiv.apply_symm_apply, Pi.mul_apply, Pi.mul_apply]
    by_cases hij : j = toWIdx i
    · rw [hij, wedderburn_equiv_semisimpleCentralIdempotent_same, one_mul, mul_one]
    · rw [wedderburn_equiv_semisimpleCentralIdempotent_ne A hij, zero_mul, mul_zero,
        Pi.single_eq_of_ne hij]⟩
  left_inv x := by
    apply Subtype.ext
    apply (IsSemisimpleRing.wedderburnPresentation A).equiv.injective
    funext j
    by_cases hij : j = toWIdx i
    · rw [hij, (IsSemisimpleRing.wedderburnPresentation A).equiv.apply_symm_apply,
        Pi.single_eq_same]
    · obtain ⟨z, hz⟩ := x.2
      rw [(IsSemisimpleRing.wedderburnPresentation A).equiv.apply_symm_apply,
        Pi.single_eq_of_ne hij, ← hz, map_mul, map_mul, Pi.mul_apply, Pi.mul_apply,
        wedderburn_equiv_semisimpleCentralIdempotent_ne A hij, zero_mul, zero_mul]
  right_inv M := by simp
  map_mul' x y := by
    change (IsSemisimpleRing.wedderburnPresentation A).equiv (x.1 * y.1) (toWIdx i) = _
    rw [map_mul, Pi.mul_apply]
  map_add' x y := by
    change (IsSemisimpleRing.wedderburnPresentation A).equiv (x.1 + y.1) (toWIdx i) = _
    rw [map_add, Pi.add_apply]

/-- Each block corner ring `e_i A e_i = A e_i` in the central-idempotent decomposition of a
semisimple ring `A` is a simple unital ring. -/
theorem isSimpleRing_semisimpleCorner (i : Fin (semisimpleBlockCount A)) :
    IsSimpleRing
      ((completeOrthogonalIdempotents_semisimpleCentralIdempotent A).idem i).Corner := by
  let P := IsSemisimpleRing.wedderburnPresentation A
  have : Nonempty (Fin (P.degree (toWIdx i))) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
  exact IsSimpleRing.of_ringEquiv (semisimpleCornerEquivMatrix A i).symm inferInstance

/-- **Maschke–Frobenius Ring Decomposition**: canonical ring isomorphism decomposing any
semisimple ring `A` into the direct product of its simple corner rings `A e_i`. -/
noncomputable def semisimpleRingEquivPiCorner :
    A ≃+* Π i : Fin (semisimpleBlockCount A),
      ((completeOrthogonalIdempotents_semisimpleCentralIdempotent A).idem i).Corner :=
  (completeOrthogonalIdempotents_semisimpleCentralIdempotent A).ringEquivOfIsMulCentral
    fun i ↦ semisimpleCentralIdempotent_mem_center A i

/-- Applying `semisimpleRingEquivPiCorner A` to `a : A` at index `i` yields `a * e_i`. -/
@[simp, grind =]
theorem coe_semisimpleRingEquivPiCorner_apply (a : A) (i : Fin (semisimpleBlockCount A)) :
    (semisimpleRingEquivPiCorner A a i).1 = a * semisimpleCentralIdempotent A i := by
  change semisimpleCentralIdempotent A i * a * semisimpleCentralIdempotent A i =
    a * semisimpleCentralIdempotent A i
  calc semisimpleCentralIdempotent A i * a * semisimpleCentralIdempotent A i
      = a * semisimpleCentralIdempotent A i * semisimpleCentralIdempotent A i := by
          rw [(semisimpleCentralIdempotent_mem_center A i).comm a]
    _ = a * (semisimpleCentralIdempotent A i * semisimpleCentralIdempotent A i) := mul_assoc ..
    _ = a * semisimpleCentralIdempotent A i := by rw [(semisimpleCentralIdempotent_idem A i).eq]

/-- Applying the inverse of `semisimpleRingEquivPiCorner A` to a tuple `x` sums the components
`x i`. -/
@[simp, grind =]
theorem semisimpleRingEquivPiCorner_symm_apply
    (x : Π i : Fin (semisimpleBlockCount A),
      ((completeOrthogonalIdempotents_semisimpleCentralIdempotent A).idem i).Corner) :
    (semisimpleRingEquivPiCorner A).symm x = ∑ i, (x i).1 := by rfl

/-- The `i`-th minimal nonzero two-sided ideal `A e_i` of a semisimple ring `A`. -/
noncomputable def semisimpleBlockIdeal (i : Fin (semisimpleBlockCount A)) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' { x : A | semisimpleCentralIdempotent A i * x = x } (mul_zero _)
    (fun {x y} hx hy ↦ by change _ * _ = _; rw [mul_add, hx, hy])
    (fun {x} hx ↦ by change _ * _ = _; rw [mul_neg, hx])
    (fun a {x} hx ↦ by
      change _ * _ = _
      rw [← mul_assoc, (semisimpleCentralIdempotent_mem_center A i).comm a, mul_assoc, hx])
    (fun {x} b hx ↦ by change _ * _ = _; rw [← mul_assoc, hx])

/-- Membership characterization for `semisimpleBlockIdeal`. -/
@[simp, grind =]
theorem mem_semisimpleBlockIdeal_iff (i : Fin (semisimpleBlockCount A)) (x : A) :
    x ∈ semisimpleBlockIdeal A i ↔ semisimpleCentralIdempotent A i * x = x := by
  simp [semisimpleBlockIdeal]

private noncomputable def blockProjIdeal
    (i : Fin (semisimpleBlockCount A)) (J : TwoSidedIdeal A) :
    TwoSidedIdeal (Matrix (Fin ((IsSemisimpleRing.wedderburnPresentation A).degree (toWIdx i)))
      (Fin ((IsSemisimpleRing.wedderburnPresentation A).degree (toWIdx i)))
      ((IsSemisimpleRing.wedderburnPresentation A).divisionRing (toWIdx i))) :=
  let P := IsSemisimpleRing.wedderburnPresentation A
  TwoSidedIdeal.mk' { M | ∃ y ∈ J, P.equiv y (toWIdx i) = M }
    ⟨0, J.zero_mem, by rw [map_zero, Pi.zero_apply]⟩
    (fun ⟨y₁, hy₁, h1⟩ ⟨y₂, hy₂, h2⟩ ↦
      ⟨y₁ + y₂, J.add_mem hy₁ hy₂, by rw [map_add, Pi.add_apply, h1, h2]⟩)
    (fun ⟨y, hy, h1⟩ ↦ ⟨-y, J.neg_mem hy, by rw [map_neg, Pi.neg_apply, h1]⟩)
    (fun {M _} ⟨y, hy, h1⟩ ↦
      ⟨P.equiv.symm (Pi.single (toWIdx i) M) * y, J.mul_mem_left _ _ hy, by
        rw [map_mul, Pi.mul_apply, P.equiv.apply_symm_apply, Pi.single_eq_same, h1]⟩)
    (fun {_ N} ⟨y, hy, h1⟩ ↦
      ⟨y * P.equiv.symm (Pi.single (toWIdx i) N), J.mul_mem_right _ _ hy, by
        rw [map_mul, Pi.mul_apply, P.equiv.apply_symm_apply, Pi.single_eq_same, h1]⟩)

private theorem mem_blockProjIdeal_iff
    (i : Fin (semisimpleBlockCount A)) (J : TwoSidedIdeal A)
    (M : Matrix (Fin ((IsSemisimpleRing.wedderburnPresentation A).degree (toWIdx i)))
      (Fin ((IsSemisimpleRing.wedderburnPresentation A).degree (toWIdx i)))
      ((IsSemisimpleRing.wedderburnPresentation A).divisionRing (toWIdx i))) :
    M ∈ blockProjIdeal A i J ↔
      ∃ y ∈ J, (IsSemisimpleRing.wedderburnPresentation A).equiv y (toWIdx i) = M := by
  simp [blockProjIdeal]

/-- Each block ideal `semisimpleBlockIdeal A i` is a minimal nonzero two-sided ideal (`IsAtom` in
`TwoSidedIdeal A`). -/
theorem semisimpleBlockIdeal_isAtom (i : Fin (semisimpleBlockCount A)) :
    IsAtom (semisimpleBlockIdeal A i) := by
  let P := IsSemisimpleRing.wedderburnPresentation A
  let e := semisimpleCentralIdempotent A i
  have he_mem : e ∈ semisimpleBlockIdeal A i :=
    (mem_semisimpleBlockIdeal_iff A i e).mpr (semisimpleCentralIdempotent_idem A i).eq
  refine ⟨fun hbot ↦ semisimpleCentralIdempotent_ne_zero A i
    ((TwoSidedIdeal.mem_bot A).mp (hbot ▸ he_mem)), fun J hJ ↦ ?_⟩
  obtain ⟨hJ_le, hJ_ne⟩ := lt_iff_le_and_ne.mp hJ
  by_contra hJ_bot
  -- Step 1: pick a nonzero element `x ∈ J` and project `J` to the `i`-th matrix factor.
  obtain ⟨x, hxJ, hx0⟩ : ∃ x ∈ J, x ≠ 0 := by
    by_contra! hall
    exact hJ_bot (TwoSidedIdeal.ext fun y ↦ by
      simp only [TwoSidedIdeal.mem_bot]
      exact ⟨fun hy ↦ hall y hy, fun hy ↦ hy ▸ J.zero_mem⟩)
  have hxI : e * x = x := (mem_semisimpleBlockIdeal_iff A i x).mp (hJ_le hxJ)
  let K := blockProjIdeal A i J
  have hK_ne_bot : K ≠ ⊥ := fun hKbot ↦ by
    have hmemK : P.equiv x (toWIdx i) ∈ K :=
      (mem_blockProjIdeal_iff A i J _).mpr ⟨x, hxJ, rfl⟩
    rw [hKbot, TwoSidedIdeal.mem_bot] at hmemK
    apply hx0
    apply P.equiv.injective
    funext j
    rw [map_zero, Pi.zero_apply]
    by_cases hij : j = toWIdx i
    · rw [hij]; exact hmemK
    · have h1 : P.equiv (e * x) j = P.equiv x j := congrArg (fun a ↦ P.equiv a j) hxI
      rw [map_mul, Pi.mul_apply, wedderburn_equiv_semisimpleCentralIdempotent_ne A hij,
        zero_mul] at h1
      exact h1.symm
  -- Step 2: simplicity of the `i`-th matrix factor forces `1 ∈ K`, lifting `e` into `J`.
  have : Nonempty (Fin (P.degree (toWIdx i))) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
  have hK_top : K = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top K).resolve_left hK_ne_bot
  have h1K : (1 : Matrix (Fin (P.degree (toWIdx i))) (Fin (P.degree (toWIdx i)))
      (P.divisionRing (toWIdx i))) ∈ K :=
    hK_top.symm ▸ TwoSidedIdeal.mem_top _
  obtain ⟨y, hyJ, hy1⟩ := (mem_blockProjIdeal_iff A i J _).mp h1K
  have hey : e * y = e := by
    apply P.equiv.injective
    funext j
    rw [map_mul, Pi.mul_apply]
    by_cases hij : j = toWIdx i
    · rw [hij, wedderburn_equiv_semisimpleCentralIdempotent_same, one_mul, hy1]
    · rw [wedderburn_equiv_semisimpleCentralIdempotent_ne A hij, zero_mul]
  have heJ : e ∈ J := hey ▸ J.mul_mem_left e y hyJ
  exact hJ_ne (le_antisymm hJ_le fun z hz ↦
    (mem_semisimpleBlockIdeal_iff A i z).mp hz ▸ J.mul_mem_right e z heJ)

/-- **Maschke–Frobenius Module Decomposition**: for any semisimple ring `A`, EVERY left
`A`-module `M` decomposes as the internal direct sum of the `A`-submodules
`centralIdempotentComponent M ⟨semisimpleCentralIdempotent A i, ...⟩`. -/
theorem semisimpleModule_directSum_isInternal (M : Type v) [AddCommGroup M] [Module A M] :
    DirectSum.IsInternal
      (fun i : Fin (semisimpleBlockCount A) ↦
        centralIdempotentComponent M
          ⟨semisimpleCentralIdempotent A i, semisimpleCentralIdempotent_mem_center A i⟩) :=
  directSum_isInternal_centralIdempotentComponent
    (completeOrthogonalIdempotents_semisimpleCentralIdempotent A)
    (semisimpleCentralIdempotent_mem_center A) M

/-- **Maschke–Frobenius Central-Idempotent Decomposition Theorem**: for any semisimple ring `A`,
there exist finitely many pairwise orthogonal nonzero central idempotents `e : Fin r → A` summing
to `1` such that `A` decomposes as the product of the simple corner rings `A e_i` and EVERY left
`A`-module `M` decomposes as the internal direct sum of the `A`-submodules `e_i M`. -/
theorem maschkeFrobenius_centralIdempotent_decomposition :
    ∃ (r : ℕ) (e : Fin r → A) (he : CompleteOrthogonalIdempotents e)
      (hc : ∀ i, e i ∈ Subring.center A),
      (∀ i, e i ≠ 0) ∧
      (∀ i, IsSimpleRing (he.idem i).Corner) ∧
      Nonempty (A ≃+* Π i : Fin r, (he.idem i).Corner) ∧
      (∀ (M : Type v) [AddCommGroup M] [Module A M],
        DirectSum.IsInternal (fun i : Fin r ↦ centralIdempotentComponent M ⟨e i, hc i⟩)) :=
  ⟨semisimpleBlockCount A, semisimpleCentralIdempotent A,
    completeOrthogonalIdempotents_semisimpleCentralIdempotent A,
    semisimpleCentralIdempotent_mem_center A, semisimpleCentralIdempotent_ne_zero A,
    isSimpleRing_semisimpleCorner A, ⟨semisimpleRingEquivPiCorner A⟩,
    fun M _ _ ↦ semisimpleModule_directSum_isInternal A M⟩

end SemisimpleBlocksAPI

/-- **Maschke–Frobenius Decomposition for Semisimple Algebras**: specialization to a semisimple
$k$-algebra $A$ over a field $k$, yielding central idempotents (commuting with all $k$-scalars),
simple two-sided ideal blocks, and internal direct-sum decomposition of every left $A$-module. -/
theorem maschkeFrobenius_semisimpleAlgebra_decomposition
    (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A] [IsSemisimpleRing A] :
    ∃ (r : ℕ) (e : Fin r → A) (he : CompleteOrthogonalIdempotents e)
      (hc : ∀ i, e i ∈ Subring.center A),
      (∀ i, e i ≠ 0) ∧
      (∀ i (c : k), algebraMap k A c * e i = e i * algebraMap k A c) ∧
      (∀ i, IsSimpleRing (he.idem i).Corner) ∧
      Nonempty (A ≃+* Π i : Fin r, (he.idem i).Corner) ∧
      (∀ (M : Type w) [AddCommGroup M] [Module A M],
        DirectSum.IsInternal (fun i : Fin r ↦ centralIdempotentComponent M ⟨e i, hc i⟩)) := by
  obtain ⟨r, e, he, hc, hne, hsimp, hring, hmod⟩ :=
    maschkeFrobenius_centralIdempotent_decomposition.{v, w} A
  exact ⟨r, e, he, hc, hne, fun i c ↦ Algebra.commutes c (e i), hsimp, hring, hmod⟩

end SemisimpleBlocks

end MaschkeFrobenius

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

open scoped Matrix.Module

-- Witness 1: M₂(ℚ) acting faithfully and irreducibly on ℚ²
example :
    IsSimpleModule (Matrix (Fin 2) (Fin 2) ℚ) (Fin 2 → ℚ) ∧
      FaithfulSMul (Matrix (Fin 2) (Fin 2) ℚ) (Fin 2 → ℚ) ∧
      IsLeftPrimitiveRing (Matrix (Fin 2) (Fin 2) ℚ) ∧
      Function.Bijective
        (algebraMap ℚ (Module.End (Matrix (Fin 2) (Fin 2) ℚ) (Fin 2 → ℚ))) ∧
      Function.Bijective
        (Module.toModuleEnd (Module.End (Matrix (Fin 2) (Fin 2) ℚ) (Fin 2 → ℚ))
          (S := Matrix (Fin 2) (Fin 2) ℚ) (Fin 2 → ℚ)) ∧
      (∀ w : Fin 2 → (Fin 2 → ℚ),
        ∃ M : Matrix (Fin 2) (Fin 2) ℚ,
          M • (![1, 0] : Fin 2 → ℚ) = w 0 ∧ M • (![0, 1] : Fin 2 → ℚ) = w 1) := by
  have hsimple : IsSimpleModule (Matrix (Fin 2) (Fin 2) ℚ) (Fin 2 → ℚ) :=
    PaperLib.Matrix.isSimpleModule_fin_two ℚ
  have hfaith : FaithfulSMul (Matrix (Fin 2) (Fin 2) ℚ) (Fin 2 → ℚ) :=
    PaperLib.Matrix.faithfulSMul_fin_two ℚ
  have hschur : Function.Bijective
      (algebraMap ℚ (Module.End (Matrix (Fin 2) (Fin 2) ℚ) (Fin 2 → ℚ))) := by
    have : Nontrivial (Fin 2 → ℚ) := IsSimpleModule.nontrivial (Matrix (Fin 2) (Fin 2) ℚ) _
    refine ⟨RingHom.injective _, fun f ↦ ?_⟩
    let c : ℚ := f ![1, 0] 0
    refine ⟨c, LinearMap.ext fun v ↦ ?_⟩
    have hv : v = Matrix.scalar (Fin 2) (v 0) • (![1, 0] : Fin 2 → ℚ) +
        Matrix.scalar (Fin 2) (v 1) • (![0, 1] : Fin 2 → ℚ) := by ext i; fin_cases i <;> simp
    have he10 : (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℚ)) • (![1, 0] : Fin 2 → ℚ) =
        ![0, 1] := by ext i; fin_cases i <;> simp [Matrix.Module.smul_apply]
    have he00 : (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ)) • (![1, 0] : Fin 2 → ℚ) =
        ![1, 0] := by ext i; fin_cases i <;> simp [Matrix.Module.smul_apply]
    have hf10 : f ![1, 0] = ![c, 0] := by
      have hcomm := LinearMap.map_smul f
        (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ)) (![1, 0] : Fin 2 → ℚ)
      rw [he00] at hcomm; ext i; fin_cases i
      · rfl
      · simpa [Matrix.Module.smul_apply, Matrix.mulVec, dotProduct] using congrFun hcomm 1
    have hf01 : f ![0, 1] = ![0, c] := by
      have hcomm := LinearMap.map_smul f
        (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℚ)) (![1, 0] : Fin 2 → ℚ)
      rw [he10, hf10] at hcomm; ext i; fin_cases i
      · simpa [Matrix.Module.smul_apply, Matrix.mulVec, dotProduct] using congrFun hcomm 0
      · simpa [c, Matrix.Module.smul_apply, Matrix.mulVec, dotProduct] using congrFun hcomm 1
    conv_rhs => rw [hv, map_add, map_smul, map_smul, hf10, hf01]
    ext i
    change c * v i = _
    fin_cases i <;> simp [c, mul_comm]
  have := Module.Finite.of_restrictScalars_finite ℚ
    (Module.End (Matrix (Fin 2) (Fin 2) ℚ) (Fin 2 → ℚ)) (Fin 2 → ℚ)
  refine ⟨hsimple, hfaith, IsLeftPrimitiveRing.of_faithful_simple_module (Fin 2 → ℚ), hschur,
    TauCeti.toModuleEnd_moduleEnd_bijective (Matrix (Fin 2) (Fin 2) ℚ) (Fin 2 → ℚ), fun w ↦ ?_⟩
  refine ⟨Matrix.of fun i j ↦ if j = 0 then w 0 i else w 1 i, ?_, ?_⟩ <;>
    (ext i; fin_cases i <;> simp)

-- Witness 2: Burnside's theorem over ℂ contrasted with ℝ
example :
    (IsAlgClosed ℂ ∧ FiniteDimensional ℂ ℂ ∧ IsSimpleModule ℂ ℂ ∧ FaithfulSMul ℂ ℂ ∧
      Function.Bijective (Algebra.lsmul ℂ ℂ ℂ : ℂ →ₐ[ℂ] Module.End ℂ ℂ)) ∧
    (IsAlgClosed ℂ ∧ FiniteDimensional ℂ (Fin 2 → ℂ) ∧
      IsSimpleModule (Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ) ∧
      FaithfulSMul (Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ) ∧
      Function.Surjective
        (Algebra.lsmul ℂ ℂ (Fin 2 → ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Module.End ℂ (Fin 2 → ℂ))) ∧
    (IsSimpleModule ℂ ℂ ∧ FaithfulSMul ℂ ℂ ∧ FiniteDimensional ℝ ℂ ∧
      ¬ Function.Surjective (Algebra.lsmul ℝ ℝ ℂ : ℂ →ₐ[ℝ] Module.End ℝ ℂ)) := by
  have hsim : IsSimpleModule (Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ) :=
    PaperLib.Matrix.isSimpleModule_fin_two ℂ
  have hfaith : FaithfulSMul (Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ) :=
    PaperLib.Matrix.faithfulSMul_fin_two ℂ
  exact ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance,
      PaperLib.IsSimpleModule.lsmul_bijective_of_faithful_of_isAlgClosed⟩,
    ⟨inferInstance, inferInstance, hsim, hfaith,
      PaperLib.IsSimpleModule.lsmul_surjective_of_isAlgClosed⟩,
    ⟨inferInstance, inferInstance, inferInstance, PaperLib.Complex.not_lsmul_real_surjective⟩⟩

-- Witness 3: Maschke–Frobenius decomposition on ℚ × ℚ
example :
    IsSemisimpleRing (ℚ × ℚ) ∧
      ¬ IsLeftPrimitiveRing (ℚ × ℚ) ∧
      ∃ (e : Fin 2 → ℚ × ℚ) (_he : CompleteOrthogonalIdempotents e)
        (hc : ∀ i, e i ∈ Subring.center (ℚ × ℚ)),
        e 0 = (1, 0) ∧ e 1 = (0, 1) ∧ e 0 ≠ 0 ∧ e 1 ≠ 0 ∧
        DirectSum.IsInternal
          (fun i : Fin 2 ↦ centralIdempotentComponent (ℚ × ℚ) ⟨e i, hc i⟩) := by
  have hnprim : ¬ IsLeftPrimitiveRing (ℚ × ℚ) := by
    intro hprim
    let I : TwoSidedIdeal (ℚ × ℚ) := TwoSidedIdeal.mk' {x : ℚ × ℚ | x.2 = 0} rfl
      (fun {a b} ha hb ↦ by change a.2 + b.2 = 0; rw [ha, hb, add_zero])
      (fun {a} ha ↦ by change -a.2 = 0; rw [ha, neg_zero])
      (fun a {b} hb ↦ by change a.2 * b.2 = 0; rw [hb, mul_zero])
      (fun {a} b ha ↦ by change a.2 * b.2 = 0; rw [ha, zero_mul])
    let J : TwoSidedIdeal (ℚ × ℚ) := TwoSidedIdeal.mk' {x : ℚ × ℚ | x.1 = 0} rfl
      (fun {a b} ha hb ↦ by change a.1 + b.1 = 0; rw [ha, hb, add_zero])
      (fun {a} ha ↦ by change -a.1 = 0; rw [ha, neg_zero])
      (fun a {b} hb ↦ by change a.1 * b.1 = 0; rw [hb, mul_zero])
      (fun {a} b ha ↦ by change a.1 * b.1 = 0; rw [ha, zero_mul])
    rcases isLeftPrimitiveRing_twoSidedIdeal_prime (A := ℚ × ℚ) I J (fun x hx y hy ↦ by
        ext <;> simp_all [I, J]) with hI | hJ
    · have h10 : ((1, 0) : ℚ × ℚ) ∈ I := (TwoSidedIdeal.mem_mk' ..).mpr rfl
      rw [hI, TwoSidedIdeal.mem_bot] at h10; exact one_ne_zero (congrArg Prod.fst h10)
    · have h01 : ((0, 1) : ℚ × ℚ) ∈ J := (TwoSidedIdeal.mem_mk' ..).mpr rfl
      rw [hJ, TwoSidedIdeal.mem_bot] at h01; exact one_ne_zero (congrArg Prod.snd h01)
  let e : Fin 2 → ℚ × ℚ := ![(1, 0), (0, 1)]
  have he : CompleteOrthogonalIdempotents e := by
    rw [CompleteOrthogonalIdempotents.pair_iffₛ]; refine ⟨?_, ?_⟩ <;> ext <;> simp
  have hc : ∀ i : Fin 2, e i ∈ Subring.center (ℚ × ℚ) := fun i ↦
    Subring.mem_center_iff.mpr fun x ↦ by fin_cases i <;> ext <;> simp [mul_comm]
  exact ⟨inferInstance, hnprim, e, he, hc, rfl, rfl, by decide, by decide,
    directSum_isInternal_centralIdempotentComponent he hc (ℚ × ℚ)⟩

end Witnesses

end PaperLib.RepresentationTheory.Algebra
