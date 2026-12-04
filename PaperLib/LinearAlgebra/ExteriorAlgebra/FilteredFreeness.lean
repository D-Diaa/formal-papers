/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.ExteriorAlgebra.GradedFrobenius
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.Exact.Basic
import Mathlib.Data.ZMod.Basic
import TauCeti.Algebra.Module.ProjectiveCover.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.IntegerGrading

/-!
# Filtered Freeness, Exact Sequences, and Graded Amplitude Bounds for Exterior Algebras

Projective-equals-free equivalence, direct-summand closure, 2-out-of-3 freeness in short exact
sequences, finite and descending `ℤ`-filtration freeness, 3-layer filtration freeness, and
basis-free graded amplitude lower bounds for nontrivial free `ExteriorAlgebra` modules. All
results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.ExteriorAlgebra.occDegrees`: the set of occupied degrees of a `ℤ`-graded family.

## Main results

- **Projective-injective-free equivalence and direct summands**:
  `PaperLib.ExteriorAlgebra.moduleFree_of_projective`,
  `PaperLib.ExteriorAlgebra.moduleFree_iff_projective`,
  `PaperLib.ExteriorAlgebra.moduleFree_iff_injective`,
  `PaperLib.ExteriorAlgebra.moduleFree_of_retract`,
  `PaperLib.ExteriorAlgebra.moduleFree_of_prod_left`,
  `PaperLib.ExteriorAlgebra.moduleFree_of_prod_right`,
  `PaperLib.ExteriorAlgebra.moduleFree_prod_iff`.
- **2-out-of-3 freeness in short exact sequences**:
  `PaperLib.ExteriorAlgebra.moduleFree_middle_of_exact`,
  `PaperLib.ExteriorAlgebra.moduleFree_left_of_exact`,
  `PaperLib.ExteriorAlgebra.moduleFree_right_of_exact`,
  `PaperLib.ExteriorAlgebra.moduleFree_of_submodule_of_quotient`,
  `PaperLib.ExteriorAlgebra.moduleFree_submodule_of_quotient`,
  `PaperLib.ExteriorAlgebra.moduleFree_quotient_of_submodule`.
- **Filtration freeness**:
  `PaperLib.ExteriorAlgebra.moduleFree_of_finiteFiltration`,
  `PaperLib.ExteriorAlgebra.moduleFree_of_intDescendingFiltration`,
  `PaperLib.ExteriorAlgebra.moduleFree_middle_quotient_of_threeLayerFiltration`,
  `PaperLib.ExteriorAlgebra.moduleFree_summand_of_threeLayerFiltration`.
- **Graded amplitude lower bounds**:
  `PaperLib.ExteriorAlgebra.IsNegOneGradedAction.smul_iotaMulti`,
  `PaperLib.ExteriorAlgebra.topBasis_smul_ne_zero_of_free`,
  `PaperLib.ExteriorAlgebra.exists_occ_and_sub_finrank_occ_of_free`,
  `PaperLib.ExteriorAlgebra.sub_ge_finrank_of_free`,
  `PaperLib.ExteriorAlgebra.finrank_le_max'_sub_min'_of_free`.
- **Sharpness counterexample**:
  `PaperLib.ExteriorAlgebra.exists_shortExact_free_not_free_int`.

## References

- D. Eisenbud, *Commutative Algebra: with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics 150, Springer-Verlag, New York, 1995, `doi:10.1007/978-1-4612-5350-1`.
- T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer, New
  York, 1999, `doi:10.1007/978-1-4612-0525-8`.
- A. G. Aramova, J. Herzog, and T. Hibi, *Gotzmann Theorems for Exterior Algebras and
  Combinatorics*, J. Algebra **191** (1997), no. 1, 174–211, `doi:10.1006/jabr.1996.6903`.
- D. Eisenbud, G. Fløystad, and F.-O. Schreyer, *Sheaf cohomology and free resolutions over
  exterior algebras*, Trans. Amer. Math. Soc. **355** (2003), no. 11, 4397–4426,
  `doi:10.1090/s0002-9947-03-03291-4`.
-/

public section

open scoped DirectSum Pointwise
open ExteriorAlgebra

namespace PaperLib.ExteriorAlgebra

/-! ### 1. Projective-Injective-Free Equivalence and Direct Summands -/

section ProjectiveFree

private def augLeftIdeal (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] :
    Ideal (ExteriorAlgebra k V) where
  carrier := {x | algebraMapInv x = 0}
  zero_mem' := map_zero _
  add_mem' {a b} ha hb := by
    change algebraMapInv (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  smul_mem' c {x} hx := by
    change algebraMapInv (c * x) = 0
    rw [map_mul, hx, mul_zero]

private lemma mem_augLeftIdeal_iff {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {x : ExteriorAlgebra k V} : x ∈ augLeftIdeal k V ↔ algebraMapInv x = 0 := Iff.rfl

private lemma augLeftIdeal_pow_le_augIdeal_pow {k V : Type*} [CommRing k] [AddCommGroup V]
    [Module k V] : ∀ (n : ℕ) {x : ExteriorAlgebra k V},
      x ∈ augLeftIdeal k V ^ (n + 1) → x ∈ augIdeal k V ^ (n + 1)
  | 0, _, hx => by
    rw [zero_add, Submodule.pow_one] at hx
    rw [zero_add, pow_one]
    exact mem_augIdeal_iff.mpr (mem_augLeftIdeal_iff.mp hx)
  | n + 1, _, hx => by
    rw [Submodule.pow_succ] at hx
    rw [pow_succ]
    exact Submodule.mul_induction_on hx
      (fun a ha b hb ↦ Submodule.mul_mem_mul (augLeftIdeal_pow_le_augIdeal_pow n ha)
        (mem_augIdeal_iff.mpr (mem_augLeftIdeal_iff.mp hb)))
      (fun _ _ ha hb ↦ add_mem ha hb)

private lemma isNilpotent_augLeftIdeal (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    [Module.Free k V] [Module.Finite k V] : IsNilpotent (augLeftIdeal k V) := by
  refine ⟨Module.finrank k V + 1, ?_⟩
  rw [Ideal.zero_eq_bot, eq_bot_iff]
  intro x hx
  have hmem : x ∈ (augIdeal k V) ^ (Module.finrank k V + 1) :=
    augLeftIdeal_pow_le_augIdeal_pow (Module.finrank k V) hx
  rwa [augIdeal_pow_eq_bot_of_finrank_lt (Nat.lt_succ_self _)] at hmem

universe u v w in
private lemma moduleBaer_of_projective {k : Type u} {V : Type v} {P : Type w}
    [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup P] [Module (ExteriorAlgebra k V) P]
    [Module.Projective (ExteriorAlgebra k V) P] :
    Module.Baer (ExteriorAlgebra k V) P := by
  let e : ULift.{max u v} P ≃ₗ[ExteriorAlgebra k V] P := ULift.moduleEquiv
  have : Module.Projective (ExteriorAlgebra k V) (ULift.{max u v} P) :=
    Module.Projective.of_equiv e.symm
  have hInj : Module.Injective (ExteriorAlgebra k V) (ULift.{max u v} P) :=
    moduleInjective_of_projective k V (ULift.{max u v} P)
  exact (Module.Baer.of_injective hInj).of_equiv e

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- **Every projective module over `ExteriorAlgebra k V` is free** (without any finiteness
assumption on the module): the augmentation ideal is nilpotent with residue field `k`, so any
projective module `M` and the free module on a `k`-basis of its top `M ⧸ augIdeal • M` are both
projective covers of that top, hence isomorphic. -/
theorem moduleFree_of_projective {M : Type*} [AddCommGroup M]
    [Module (ExteriorAlgebra k V) M] [Module.Projective (ExteriorAlgebra k V) M] :
    Module.Free (ExteriorAlgebra k V) M := by
  classical
  -- Step 1: Identify `Q = M ⧸ (I • ⊤)` as a `k`-vector space via `algebraMapInv`.
  let Λ := ExteriorAlgebra k V
  let I : Ideal Λ := augLeftIdeal k V
  have hI : IsNilpotent I := isNilpotent_augLeftIdeal k V
  let Q := M ⧸ (I • (⊤ : Submodule Λ M))
  let : Module k Q := Module.compHom Q (algebraMap k Λ)
  have hsmul_Q : ∀ (a : Λ) (q : Q), a • q = (algebraMapInv a : k) • q := by
    intro a q
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hdiff : a - algebraMap k Λ (algebraMapInv a) ∈ I := by
      rw [mem_augLeftIdeal_iff, map_sub, algebraMap_leftInverse, sub_self]
    have hsub : (a - algebraMap k Λ (algebraMapInv a)) • m ∈ I • (⊤ : Submodule Λ M) :=
      Submodule.smul_mem_smul hdiff Submodule.mem_top
    have h0 : (a - algebraMap k Λ (algebraMapInv a)) •
        Submodule.Quotient.mk (p := I • (⊤ : Submodule Λ M)) m = 0 := by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact hsub
    rw [sub_smul, sub_eq_zero] at h0
    exact h0
  -- Step 2: Lift a `k`-basis of `Q` to a projective cover `f : (ι →₀ Λ) →ₗ[Λ] Q`.
  let bQ := Module.Free.chooseBasis k Q
  let ι := Module.Free.ChooseBasisIndex k Q
  let f : (ι →₀ Λ) →ₗ[Λ] Q := Finsupp.linearCombination Λ bQ
  have hf_surj : Function.Surjective f := fun q ↦ by
    refine ⟨(bQ.repr q).mapRange (algebraMap k Λ) (map_zero _), ?_⟩
    rw [Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (fun i ↦ zero_smul Λ (bQ i))]
    change (bQ.repr q).sum (fun i c ↦ c • bQ i) = q
    simpa only [Finsupp.linearCombination_apply] using bQ.linearCombination_repr q
  have hf_ker : LinearMap.ker f ≤ I • (⊤ : Submodule Λ (ι →₀ Λ)) := by
    intro x hx
    rw [LinearMap.mem_ker, Finsupp.linearCombination_apply, Finsupp.sum] at hx
    have hsum : ∑ i ∈ x.support, algebraMapInv (x i) • bQ i = 0 := by
      simpa only [hsmul_Q] using hx
    have hcoeff : ∀ i ∈ x.support, algebraMapInv (x i) = 0 :=
      linearIndependent_iff'.mp bQ.linearIndependent x.support (fun i ↦ algebraMapInv (x i)) hsum
    have hx_eq : x = ∑ i ∈ x.support, x i • Finsupp.single i (1 : Λ) := by
      conv_lhs => rw [← Finsupp.sum_single x]
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem_smul (mem_augLeftIdeal_iff.mpr (hcoeff i hi)) Submodule.mem_top
  -- Step 3: Compare projective covers of `Q` to deduce `M ≃ₗ[Λ] (ι →₀ Λ)`.
  have hcov_f : TauCeti.IsProjectiveCover f :=
    { projective := inferInstance
      surjective := hf_surj
      isSuperfluous_ker := (TauCeti.isSuperfluous_smul_top_of_isNilpotent hI).mono hf_ker }
  have hcov_M : TauCeti.IsProjectiveCover (I • (⊤ : Submodule Λ M)).mkQ :=
    TauCeti.isProjectiveCover_mkQ_smul_top_of_isNilpotent hI
  obtain ⟨e, -⟩ := hcov_M.exists_linearEquiv hcov_f
  exact Module.Free.of_equiv e.symm

/-- **Free iff projective over `ExteriorAlgebra k V`**. -/
theorem moduleFree_iff_projective {M : Type*} [AddCommGroup M]
    [Module (ExteriorAlgebra k V) M] :
    Module.Free (ExteriorAlgebra k V) M ↔ Module.Projective (ExteriorAlgebra k V) M :=
  ⟨fun _ ↦ Module.Projective.of_free, fun _ ↦ moduleFree_of_projective⟩

universe w in
/-- **Free iff injective over `ExteriorAlgebra k V`** (combining local projective-freeness with
Frobenius self-injectivity). -/
theorem moduleFree_iff_injective {M : Type w} [Small.{w} (ExteriorAlgebra k V)] [AddCommGroup M]
    [Module (ExteriorAlgebra k V) M] :
    Module.Free (ExteriorAlgebra k V) M ↔ Module.Injective (ExteriorAlgebra k V) M :=
  moduleFree_iff_projective.trans (moduleProjective_iff_moduleInjective k V M)

/-- **Retract closure of freeness over `ExteriorAlgebra k V`**: any direct summand (retract) of a
free `ExteriorAlgebra k V`-module is free. -/
theorem moduleFree_of_retract {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module (ExteriorAlgebra k V) M] [Module (ExteriorAlgebra k V) N]
    (i : M →ₗ[ExteriorAlgebra k V] N) (r : N →ₗ[ExteriorAlgebra k V] M)
    (hri : r.comp i = LinearMap.id) [Module.Free (ExteriorAlgebra k V) N] :
    Module.Free (ExteriorAlgebra k V) M := by
  have : Module.Projective (ExteriorAlgebra k V) M := Module.Projective.of_split i r hri
  exact moduleFree_of_projective

/-- The left factor of a free product `ExteriorAlgebra k V`-module is free. -/
theorem moduleFree_of_prod_left {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module (ExteriorAlgebra k V) M] [Module (ExteriorAlgebra k V) N]
    (h : Module.Free (ExteriorAlgebra k V) (M × N)) :
    Module.Free (ExteriorAlgebra k V) M :=
  @moduleFree_of_retract k V _ _ _ _ M (M × N) _ _ _ _
    (LinearMap.inl (ExteriorAlgebra k V) M N)
    (LinearMap.fst (ExteriorAlgebra k V) M N) (LinearMap.fst_comp_inl _ _ _) h

/-- The right factor of a free product `ExteriorAlgebra k V`-module is free. -/
theorem moduleFree_of_prod_right {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module (ExteriorAlgebra k V) M] [Module (ExteriorAlgebra k V) N]
    (h : Module.Free (ExteriorAlgebra k V) (M × N)) :
    Module.Free (ExteriorAlgebra k V) N :=
  @moduleFree_of_retract k V _ _ _ _ N (M × N) _ _ _ _
    (LinearMap.inr (ExteriorAlgebra k V) M N)
    (LinearMap.snd (ExteriorAlgebra k V) M N) (LinearMap.snd_comp_inr _ _ _) h

/-- **Product characterization of freeness over `ExteriorAlgebra k V`**: `M × N` is free if and
only if both `M` and `N` are free. -/
theorem moduleFree_prod_iff {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module (ExteriorAlgebra k V) M] [Module (ExteriorAlgebra k V) N] :
    Module.Free (ExteriorAlgebra k V) (M × N) ↔
      Module.Free (ExteriorAlgebra k V) M ∧ Module.Free (ExteriorAlgebra k V) N :=
  ⟨fun h ↦ ⟨moduleFree_of_prod_left h, moduleFree_of_prod_right h⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

end ProjectiveFree

/-! ### 2. Two-Out-of-Three Freeness for Short Exact Sequences -/

section ExactGeneral

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- **Extension closure of freeness** (middle term of a short exact sequence): in an exact sequence
`0 → M₁ → M₂ → M₃ → 0` of `ExteriorAlgebra R V`-modules over any commutative ring `R`, if `M₁` and
`M₃` are free then `M₂` is free. -/
theorem moduleFree_middle_of_exact {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    [AddCommGroup M₃] [Module (ExteriorAlgebra R V) M₁] [Module (ExteriorAlgebra R V) M₂]
    [Module (ExteriorAlgebra R V) M₃]
    (f : M₁ →ₗ[ExteriorAlgebra R V] M₂) (g : M₂ →ₗ[ExteriorAlgebra R V] M₃)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g)
    [Module.Free (ExteriorAlgebra R V) M₁] [Module.Free (ExteriorAlgebra R V) M₃] :
    Module.Free (ExteriorAlgebra R V) M₂ := by
  have hexact : Function.Exact f g := LinearMap.exact_iff.mpr hfg.symm
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  let e : M₂ ≃ₗ[ExteriorAlgebra R V] M₁ × M₃ := (hexact.splitSurjectiveEquiv hf ⟨s, hs⟩).1
  exact Module.Free.of_equiv e.symm

/-- **Submodule-quotient extension closure**: if `N` and `M ⧸ N` are free
`ExteriorAlgebra R V`-modules, then `M` is free. -/
theorem moduleFree_of_submodule_of_quotient {M : Type*} [AddCommGroup M]
    [Module (ExteriorAlgebra R V) M] (N : Submodule (ExteriorAlgebra R V) M)
    [Module.Free (ExteriorAlgebra R V) N] [Module.Free (ExteriorAlgebra R V) (M ⧸ N)] :
    Module.Free (ExteriorAlgebra R V) M :=
  moduleFree_middle_of_exact N.subtype N.mkQ N.injective_subtype N.mkQ_surjective
    (by rw [Submodule.range_subtype, Submodule.ker_mkQ])

end ExactGeneral

section ExactField

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- **Kernel freeness in a short exact sequence** (left term of 2-out-of-3): in an exact sequence
`0 → M₁ → M₂ → M₃ → 0` of `ExteriorAlgebra k V`-modules, if `M₂` and `M₃` are free then `M₁` is
free. -/
theorem moduleFree_left_of_exact {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    [AddCommGroup M₃] [Module (ExteriorAlgebra k V) M₁] [Module (ExteriorAlgebra k V) M₂]
    [Module (ExteriorAlgebra k V) M₃]
    (f : M₁ →ₗ[ExteriorAlgebra k V] M₂) (g : M₂ →ₗ[ExteriorAlgebra k V] M₃)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g)
    [Module.Free (ExteriorAlgebra k V) M₂] [Module.Free (ExteriorAlgebra k V) M₃] :
    Module.Free (ExteriorAlgebra k V) M₁ := by
  have hexact : Function.Exact f g := LinearMap.exact_iff.mpr hfg.symm
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  let e : M₂ ≃ₗ[ExteriorAlgebra k V] M₁ × M₃ := (hexact.splitSurjectiveEquiv hf ⟨s, hs⟩).1
  exact moduleFree_of_prod_left (Module.Free.of_equiv e)

/-- **Cokernel freeness in a short exact sequence** (right term of 2-out-of-3): in an exact
sequence `0 → M₁ → M₂ → M₃ → 0` of `ExteriorAlgebra k V`-modules, if `M₁` and `M₂` are free then
`M₃` is free (using Frobenius self-injectivity of `ExteriorAlgebra k V` to split `f`). -/
theorem moduleFree_right_of_exact {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    [AddCommGroup M₃] [Module (ExteriorAlgebra k V) M₁] [Module (ExteriorAlgebra k V) M₂]
    [Module (ExteriorAlgebra k V) M₃]
    (f : M₁ →ₗ[ExteriorAlgebra k V] M₂) (g : M₂ →ₗ[ExteriorAlgebra k V] M₃)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g)
    [Module.Free (ExteriorAlgebra k V) M₁] [Module.Free (ExteriorAlgebra k V) M₂] :
    Module.Free (ExteriorAlgebra k V) M₃ := by
  have hexact : Function.Exact f g := LinearMap.exact_iff.mpr hfg.symm
  have hbaer : Module.Baer (ExteriorAlgebra k V) M₁ := moduleBaer_of_projective
  obtain ⟨r, hr⟩ := hbaer.extension_property f hf LinearMap.id
  let e : M₂ ≃ₗ[ExteriorAlgebra k V] M₁ × M₃ := (hexact.splitInjectiveEquiv hg ⟨r, hr⟩).1
  exact moduleFree_of_prod_right (Module.Free.of_equiv e)

/-- **Submodule freeness from free quotient**: if `M` and `M ⧸ N` are free
`ExteriorAlgebra k V`-modules, then `N` is free. -/
theorem moduleFree_submodule_of_quotient {M : Type*} [AddCommGroup M]
    [Module (ExteriorAlgebra k V) M] (N : Submodule (ExteriorAlgebra k V) M)
    [Module.Free (ExteriorAlgebra k V) M] [Module.Free (ExteriorAlgebra k V) (M ⧸ N)] :
    Module.Free (ExteriorAlgebra k V) N :=
  moduleFree_left_of_exact N.subtype N.mkQ N.injective_subtype N.mkQ_surjective
    (by rw [Submodule.range_subtype, Submodule.ker_mkQ])

/-- **Quotient freeness from free submodule**: if `M` and `N` are free
`ExteriorAlgebra k V`-modules, then `M ⧸ N` is free. -/
theorem moduleFree_quotient_of_submodule {M : Type*} [AddCommGroup M]
    [Module (ExteriorAlgebra k V) M] (N : Submodule (ExteriorAlgebra k V) M)
    [Module.Free (ExteriorAlgebra k V) M] [Module.Free (ExteriorAlgebra k V) N] :
    Module.Free (ExteriorAlgebra k V) (M ⧸ N) :=
  moduleFree_right_of_exact N.subtype N.mkQ N.injective_subtype N.mkQ_surjective
    (by rw [Submodule.range_subtype, Submodule.ker_mkQ])

end ExactField

/-! ### 3. Finite, Descending `ℤ`-, and Three-Layer Filtration Freeness -/

section FiltrationGeneral

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- **Finite ascending filtration freeness**: if
`F : Fin (n + 1) → Submodule (ExteriorAlgebra R V) M` is a monotone chain with `F 0 = ⊥`,
`F (Fin.last n) = ⊤`, and every successive quotient
`F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype` is free, then `M` is free. -/
theorem moduleFree_of_finiteFiltration {M : Type*} [AddCommGroup M]
    [Module (ExteriorAlgebra R V) M] {n : ℕ}
    (F : Fin (n + 1) → Submodule (ExteriorAlgebra R V) M)
    (hmono : Monotone F) (hbot : F 0 = ⊥) (htop : F (Fin.last n) = ⊤)
    (hgr : ∀ i : Fin n,
      Module.Free (ExteriorAlgebra R V)
        (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype)) :
    Module.Free (ExteriorAlgebra R V) M := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ n),
      Module.Free (ExteriorAlgebra R V) (F ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      change Module.Free (ExteriorAlgebra R V) (F 0)
      rw [hbot]
      infer_instance
    | succ k ih =>
      intro hk
      let i : Fin n := ⟨k, hk⟩
      change Module.Free (ExteriorAlgebra R V) (F i.succ)
      have hprev : Module.Free (ExteriorAlgebra R V) (F i.castSucc) := ih (Nat.le_of_succ_le hk)
      have hsub : Module.Free (ExteriorAlgebra R V)
          ((F i.castSucc).comap (F i.succ).subtype) :=
        Module.Free.of_equiv
          (Submodule.comapSubtypeEquivOfLe (hmono (Fin.castSucc_le_succ i))).symm
      have hq := hgr i
      exact moduleFree_of_submodule_of_quotient ((F i.castSucc).comap (F i.succ).subtype)
  have htopFree : Module.Free (ExteriorAlgebra R V) (F (Fin.last n)) := hstep n le_rfl
  rw [htop] at htopFree
  exact Module.Free.of_equiv Submodule.topEquiv

/-- **Finite descending `ℤ`-filtration freeness**: if `F : ℤ → Submodule (ExteriorAlgebra R V) M`
satisfies `F (m + 1) ≤ F m` for all `m`, `a ≤ b`, `F a = ⊤`, `F b = ⊥`, and every graded piece
`F m ⧸ (F (m + 1)).comap (F m).subtype` for `a ≤ m < b` is free, then `M` is free. -/
theorem moduleFree_of_intDescendingFiltration {M : Type*} [AddCommGroup M]
    [Module (ExteriorAlgebra R V) M] (F : ℤ → Submodule (ExteriorAlgebra R V) M)
    (hanti : ∀ m : ℤ, F (m + 1) ≤ F m) {a b : ℤ} (hab : a ≤ b)
    (htop : F a = ⊤) (hbot : F b = ⊥)
    (hgr : ∀ m : ℤ, a ≤ m → m < b →
      Module.Free (ExteriorAlgebra R V) (F m ⧸ (F (m + 1)).comap (F m).subtype)) :
    Module.Free (ExteriorAlgebra R V) M := by
  have hstep : ∀ (k : ℕ), (k : ℤ) ≤ b - a →
      Module.Free (ExteriorAlgebra R V) (F (b - (k : ℤ))) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.cast_zero, sub_zero, hbot]
      infer_instance
    | succ k ih =>
      intro hk
      set m : ℤ := b - ((k + 1 : ℕ) : ℤ)
      have hm_succ : m + 1 = b - (k : ℤ) := by dsimp only [m]; push_cast; ring
      have hprev : Module.Free (ExteriorAlgebra R V) (F (m + 1)) := by
        rw [hm_succ]
        exact ih (by omega)
      have hsub : Module.Free (ExteriorAlgebra R V) ((F (m + 1)).comap (F m).subtype) :=
        Module.Free.of_equiv (Submodule.comapSubtypeEquivOfLe (hanti m)).symm
      have hq := hgr m (by omega) (by omega)
      exact moduleFree_of_submodule_of_quotient ((F (m + 1)).comap (F m).subtype)
  have hba : b - ((b - a).toNat : ℤ) = a := by omega
  have hfree : Module.Free (ExteriorAlgebra R V) (F (b - ((b - a).toNat : ℤ))) :=
    hstep (b - a).toNat (by omega)
  rw [hba, htop] at hfree
  exact Module.Free.of_equiv Submodule.topEquiv

end FiltrationGeneral

section ThreeLayerFiltration

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- **Three-layer filtration freeness**: given `F₂ ≤ F₁ ≤ M` with `M`, `F₂`, and `M ⧸ F₁` free
over `ExteriorAlgebra k V`, both the middle layer `F₁` and the middle graded quotient
`F₁ ⧸ F₂.comap F₁.subtype` are free. -/
theorem moduleFree_middle_quotient_of_threeLayerFiltration {M : Type*} [AddCommGroup M]
    [Module (ExteriorAlgebra k V) M] {F₁ F₂ : Submodule (ExteriorAlgebra k V) M}
    (hle : F₂ ≤ F₁) [Module.Free (ExteriorAlgebra k V) M]
    [Module.Free (ExteriorAlgebra k V) F₂] [Module.Free (ExteriorAlgebra k V) (M ⧸ F₁)] :
    Module.Free (ExteriorAlgebra k V) F₁ ∧
      Module.Free (ExteriorAlgebra k V) (F₁ ⧸ F₂.comap F₁.subtype) := by
  have hF₁ : Module.Free (ExteriorAlgebra k V) F₁ := moduleFree_submodule_of_quotient F₁
  have hF₂ : Module.Free (ExteriorAlgebra k V) (F₂.comap F₁.subtype) :=
    Module.Free.of_equiv (Submodule.comapSubtypeEquivOfLe hle).symm
  exact ⟨hF₁, moduleFree_quotient_of_submodule (F₂.comap F₁.subtype)⟩

/-- **Direct summand of a three-layer filtration middle quotient**: under the hypotheses of
`PaperLib.ExteriorAlgebra.moduleFree_middle_quotient_of_threeLayerFiltration`, if
`(F₁ ⧸ F₂.comap F₁.subtype) ≃ₗ[ExteriorAlgebra k V] L × R`, then `L` is free. -/
theorem moduleFree_summand_of_threeLayerFiltration {M L R : Type*} [AddCommGroup M]
    [AddCommGroup L] [AddCommGroup R] [Module (ExteriorAlgebra k V) M]
    [Module (ExteriorAlgebra k V) L] [Module (ExteriorAlgebra k V) R]
    {F₁ F₂ : Submodule (ExteriorAlgebra k V) M} (hle : F₂ ≤ F₁)
    [Module.Free (ExteriorAlgebra k V) M] [Module.Free (ExteriorAlgebra k V) F₂]
    [Module.Free (ExteriorAlgebra k V) (M ⧸ F₁)]
    (e : (F₁ ⧸ F₂.comap F₁.subtype) ≃ₗ[ExteriorAlgebra k V] L × R) :
    Module.Free (ExteriorAlgebra k V) L := by
  have hQ : Module.Free (ExteriorAlgebra k V) (F₁ ⧸ F₂.comap F₁.subtype) :=
    (moduleFree_middle_quotient_of_threeLayerFiltration hle).2
  exact moduleFree_of_prod_left (Module.Free.of_equiv e)

end ThreeLayerFiltration

/-! ### 4. Occupied Degrees and Graded Amplitude Lower Bounds -/

section AmplitudeBounds

/-- The set of **occupied degrees** of a `ℤ`-graded family `M : ℤ → Type*`, namely those degrees
`i : ℤ` for which `M i` is nontrivial. -/
@[expose] def occDegrees (M : ℤ → Type*) : Set ℤ := {i | Nontrivial (M i)}

/-- Membership characterization for `PaperLib.ExteriorAlgebra.occDegrees`. -/
@[simp, grind =] theorem mem_occDegrees_iff {M : ℤ → Type*} {i : ℤ} :
    i ∈ occDegrees M ↔ Nontrivial (M i) := Iff.rfl

/-- An additive group component `M i` is occupied iff it contains a nonzero element. -/
theorem mem_occDegrees_iff_exists_ne_zero {M : ℤ → Type*} [∀ i, AddCommGroup (M i)] {i : ℤ} :
    i ∈ occDegrees M ↔ ∃ m : M i, m ≠ 0 := by
  rw [mem_occDegrees_iff, nontrivial_iff_exists_ne (0 : M i)]

/-- Any degree where an element `x : ⨁ i : ℤ, M i` has a nonzero component is occupied. -/
theorem mem_occDegrees_of_apply_ne_zero {M : ℤ → Type*} [∀ i, AddCommGroup (M i)]
    {x : ⨁ i : ℤ, M i} {i : ℤ} (hx : x i ≠ 0) : i ∈ occDegrees M :=
  mem_occDegrees_iff_exists_ne_zero.mpr ⟨x i, hx⟩

/-- A `ℤ`-graded direct sum is nontrivial iff its set of occupied degrees is nonempty. -/
theorem occDegrees_nonempty_iff {M : ℤ → Type*} [∀ i, AddCommGroup (M i)] :
    (occDegrees M).Nonempty ↔ Nontrivial (⨁ i : ℤ, M i) := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨m, hm⟩ := mem_occDegrees_iff_exists_ne_zero.mp hi
    exact nontrivial_iff_exists_ne 0 |>.mpr ⟨DirectSum.of M i m, fun h ↦
      hm (by simpa using congrArg (fun z : ⨁ j, M j ↦ z i) h)⟩
  · intro h
    obtain ⟨x, hx⟩ := nontrivial_iff_exists_ne (0 : ⨁ i : ℤ, M i) |>.mp h
    by_contra hempty
    apply hx
    ext i
    rw [DirectSum.zero_apply]
    by_contra hxi
    exact hempty ⟨i, mem_occDegrees_of_apply_ne_zero hxi⟩

/-- Occupied degrees are invariant under degreewise equivalences. -/
theorem occDegrees_congr {M N : ℤ → Type*} (e : ∀ i : ℤ, M i ≃ N i) :
    occDegrees M = occDegrees N := by
  ext i
  exact (e i).nontrivial_congr

private lemma nontrivial_ring_of_nontrivial_exteriorModule {R V N : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup N] [Module (ExteriorAlgebra R V) N]
    [Nontrivial N] : Nontrivial R := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  have : Subsingleton (ExteriorAlgebra R V) := Module.subsingleton R _
  have : Subsingleton N := Module.subsingleton (ExteriorAlgebra R V) _
  exact not_subsingleton N ‹_›

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Multiplying a degree-`d` element by an `n`-fold exterior product `ιMulti R n v` lands in
degree `d - n`. -/
theorem IsNegOneGradedAction.smul_iotaMulti {M : ℤ → Type*} [∀ i, AddCommGroup (M i)]
    [Module (ExteriorAlgebra R V) (⨁ i : ℤ, M i)]
    (hM : IsNegOneGradedAction (R := R) (V := V) M) :
    ∀ {n : ℕ} (v : Fin n → V) {d : ℤ} {x : ⨁ i : ℤ, M i},
      IsInDegree d x → IsInDegree (d - (n : ℤ)) (ιMulti R n v • x)
  | 0, _, _, _, hx => by
    rw [ιMulti_zero_apply, one_smul, Nat.cast_zero, sub_zero]
    exact hx
  | n + 1, v, d, x, hx => by
    rw [ιMulti_succ_apply, mul_smul]
    have hstep := hM.smul_isInDegree (v 0)
      (IsNegOneGradedAction.smul_iotaMulti hM (Matrix.vecTail v) hx)
    rwa [show d - (n : ℤ) - 1 = d - ((n + 1 : ℕ) : ℤ) by push_cast; ring] at hstep

/-- **Top-basis non-annihilation on nontrivial free modules**: for any finite ordered basis `b` of
`V` and any nontrivial free `ExteriorAlgebra R V`-module `N`, the top basis element
`b.ExteriorAlgebra Finset.univ` does not annihilate `N`. -/
theorem topBasis_smul_ne_zero_of_free {κ N : Type*} [Fintype κ] [LinearOrder κ]
    (b : Module.Basis κ R V) [AddCommGroup N] [Module (ExteriorAlgebra R V) N]
    [Module.Free (ExteriorAlgebra R V) N] [Nontrivial N] :
    ∃ z : N, b.ExteriorAlgebra Finset.univ • z ≠ 0 := by
  have : Nontrivial R := nontrivial_ring_of_nontrivial_exteriorModule (R := R) (V := V) (N := N)
  let e := Module.Free.chooseBasis (ExteriorAlgebra R V) N
  obtain ⟨α₀⟩ : Nonempty (Module.Free.ChooseBasisIndex (ExteriorAlgebra R V) N) :=
    e.index_nonempty
  refine ⟨e α₀, fun h0 ↦ ?_⟩
  have hcoord := congrArg (fun y : N ↦ e.repr y α₀) h0
  simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one, map_zero, Finsupp.zero_apply] at hcoord
  exact b.ExteriorAlgebra.ne_zero Finset.univ hcoord

/-- **Basis-free degree-span existence for nontrivial graded free exterior modules**: if
`⨁ i : ℤ, M i` is a nontrivial free `ExteriorAlgebra R V`-module carrying a degree-`-1` graded
action (with no homogeneous-basis assumption), then there exists an occupied degree `i` such that
`i - Module.finrank R V` is also occupied. -/
theorem exists_occ_and_sub_finrank_occ_of_free [Module.Free R V] [Module.Finite R V]
    {M : ℤ → Type*} [∀ i, AddCommGroup (M i)]
    [Module (ExteriorAlgebra R V) (⨁ i : ℤ, M i)]
    [Module.Free (ExteriorAlgebra R V) (⨁ i : ℤ, M i)]
    [Nontrivial (⨁ i : ℤ, M i)]
    (hM : IsNegOneGradedAction (R := R) (V := V) M) :
    ∃ i : ℤ, i ∈ occDegrees M ∧ i - (Module.finrank R V : ℤ) ∈ occDegrees M := by
  classical
  have : Nontrivial R :=
    nontrivial_ring_of_nontrivial_exteriorModule (R := R) (V := V) (N := ⨁ i : ℤ, M i)
  let b := Module.Free.chooseBasis R V
  have : Finite (Module.Free.ChooseBasisIndex R V) := Module.Finite.finite_basis b
  cases nonempty_fintype (Module.Free.ChooseBasisIndex R V)
  let : LinearOrder (Module.Free.ChooseBasisIndex R V) :=
    LinearOrder.lift' _ (Fintype.equivFin (Module.Free.ChooseBasisIndex R V)).injective
  have hrank : Fintype.card (Module.Free.ChooseBasisIndex R V) = Module.finrank R V :=
    (Module.finrank_eq_card_basis b).symm
  obtain ⟨z, hz⟩ := topBasis_smul_ne_zero_of_free b (N := ⨁ i : ℤ, M i)
  have hsum : b.ExteriorAlgebra Finset.univ • z =
      ∑ i ∈ z.support, b.ExteriorAlgebra Finset.univ • DirectSum.of M i (z i) := by
    conv_lhs => rw [← DirectSum.sum_support_of z]
    rw [Finset.smul_sum]
  obtain ⟨i, hi_supp, hi_ne⟩ :
      ∃ i ∈ z.support, b.ExteriorAlgebra Finset.univ • DirectSum.of M i (z i) ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (hsum.trans (Finset.sum_eq_zero h))
  have hi_occ : i ∈ occDegrees M :=
    mem_occDegrees_of_apply_ne_zero (DFinsupp.mem_support_iff.mp hi_supp)
  have hdeg : IsInDegree (i - (Module.finrank R V : ℤ))
      (b.ExteriorAlgebra Finset.univ • DirectSum.of M i (z i)) := by
    rw [ExteriorAlgebra.basis_apply, ← hrank, ← Finset.card_univ]
    exact IsNegOneGradedAction.smul_iotaMulti hM _ (isInDegree_of i (z i))
  have hsub_ne : (b.ExteriorAlgebra Finset.univ • DirectSum.of M i (z i))
      (i - (Module.finrank R V : ℤ)) ≠ 0 := fun h0 ↦
    hi_ne (by rw [isInDegree_iff_eq_of.mp hdeg, h0, map_zero])
  exact ⟨i, hi_occ, mem_occDegrees_of_apply_ne_zero hsub_ne⟩

/-- **Amplitude lower bound (interval form)**: if every occupied degree of a nontrivial degree-`-1`
graded free `ExteriorAlgebra R V`-module lies in `[a, b]`, then `Module.finrank R V ≤ b - a`. -/
theorem sub_ge_finrank_of_free [Module.Free R V] [Module.Finite R V]
    {M : ℤ → Type*} [∀ i, AddCommGroup (M i)]
    [Module (ExteriorAlgebra R V) (⨁ i : ℤ, M i)]
    [Module.Free (ExteriorAlgebra R V) (⨁ i : ℤ, M i)]
    [Nontrivial (⨁ i : ℤ, M i)]
    (hM : IsNegOneGradedAction (R := R) (V := V) M)
    {a b : ℤ} (hbound : ∀ i ∈ occDegrees M, a ≤ i ∧ i ≤ b) :
    (Module.finrank R V : ℤ) ≤ b - a := by
  obtain ⟨i, hi, hsub⟩ := exists_occ_and_sub_finrank_occ_of_free hM
  have h1 := (hbound i hi).2
  have h2 := (hbound _ hsub).1
  omega

/-- **Amplitude lower bound (`Finset` max-min form)**: if the occupied degrees of a degree-`-1`
graded free `ExteriorAlgebra R V`-module form a nonempty finite set `s : Finset ℤ`, then
`Module.finrank R V ≤ s.max' hs - s.min' hs`. -/
theorem finrank_le_max'_sub_min'_of_free [Module.Free R V] [Module.Finite R V]
    {M : ℤ → Type*} [∀ i, AddCommGroup (M i)]
    [Module (ExteriorAlgebra R V) (⨁ i : ℤ, M i)]
    [Module.Free (ExteriorAlgebra R V) (⨁ i : ℤ, M i)]
    (hM : IsNegOneGradedAction (R := R) (V := V) M)
    (s : Finset ℤ) (hs : s.Nonempty) (hocc : (s : Set ℤ) = occDegrees M) :
    (Module.finrank R V : ℤ) ≤ s.max' hs - s.min' hs := by
  have : Nontrivial (⨁ i : ℤ, M i) :=
    occDegrees_nonempty_iff.mp (hocc ▸ Finset.coe_nonempty.mpr hs)
  refine sub_ge_finrank_of_free hM fun i hi ↦ ?_
  have his : i ∈ s := by rwa [← Finset.mem_coe, hocc]
  exact ⟨Finset.min'_le s i his, Finset.le_max' s i his⟩

end AmplitudeBounds

/-! ### 5. Concrete Witnesses and Sharpness Counterexample -/

section Witnesses

private lemma integerGrading_rat_fin_two_eq_bot_of_not_mem {i : ℤ}
    (hne2 : i ≠ -2) (hne1 : i ≠ -1) (hne0 : i ≠ 0) :
    TauCeti.ExteriorAlgebra.integerGrading ℚ (Fin 2 → ℚ) ((Equiv.neg ℤ).symm i) = ⊥ := by
  have hneg : -i < 0 ∨ 2 < -i := by omega
  rcases hneg with hlt | hgt
  · exact TauCeti.ExteriorAlgebra.integerGrading_of_neg (by simpa [Equiv.neg] using hlt)
  · have hcast : (Equiv.neg ℤ).symm i = (((-i).toNat : ℕ) : ℤ) := by
      change -i = (((-i).toNat : ℕ) : ℤ)
      omega
    rw [hcast, TauCeti.ExteriorAlgebra.integerGrading_natCast]
    exact exteriorPower_eq_bot_of_finrank_lt (by simp; omega)

/- Amplitude exactness witness over `ExteriorAlgebra ℚ (Fin 2 → ℚ)`: the negatively graded
regular module has occupied degrees `{-2, -1, 0}`, achieving exact equality
`s.max' hs - s.min' hs = 2 = Module.finrank ℚ (Fin 2 → ℚ)` and witnessing both membership and
non-membership in `occDegrees`. -/
private theorem exists_amplitude_exact_witness_rat_fin_two :
    ∃ (W : ℤ → Type) (_ : ∀ i, AddCommGroup (W i))
      (_ : Module (ExteriorAlgebra ℚ (Fin 2 → ℚ)) (⨁ i : ℤ, W i))
      (_ : Module.Free (ExteriorAlgebra ℚ (Fin 2 → ℚ)) (⨁ i : ℤ, W i)),
      IsNegOneGradedAction (R := ℚ) (V := Fin 2 → ℚ) W ∧
      let s : Finset ℤ := {-2, -1, 0}
      (s : Set ℤ) = occDegrees W ∧
      (0 : ℤ) ∈ occDegrees W ∧
      (1 : ℤ) ∉ occDegrees W ∧
      s.max' (by simp [s]) - s.min' (by simp [s]) = (Module.finrank ℚ (Fin 2 → ℚ) : ℤ) := by
  classical
  -- Step 1: Negatively reindex the integer grading of `ExteriorAlgebra ℚ (Fin 2 → ℚ)`.
  let b := Pi.basisFun ℚ (Fin 2)
  let G := TauCeti.ExteriorAlgebra.integerGrading ℚ (Fin 2 → ℚ)
  let W : ℤ → Type := fun i ↦ ↥(G ((Equiv.neg ℤ).symm i))
  let eW : ExteriorAlgebra ℚ (Fin 2 → ℚ) ≃ₗ[ℚ] (⨁ i : ℤ, W i) :=
    (DirectSum.decomposeLinearEquiv G).trans (DirectSum.lequivCongrLeft ℚ (Equiv.neg ℤ))
  let : Module (ExteriorAlgebra ℚ (Fin 2 → ℚ)) (⨁ i : ℤ, W i) :=
    { smul a w := eW (a * eW.symm w)
      one_smul w := by simp [HSMul.hSMul, SMul.smul]
      mul_smul a₁ a₂ w := by simp [HSMul.hSMul, SMul.smul, mul_assoc]
      smul_zero a := by simp [HSMul.hSMul, SMul.smul]
      smul_add a w₁ w₂ := by simp [HSMul.hSMul, SMul.smul, mul_add]
      add_smul a₁ a₂ w := by simp [HSMul.hSMul, SMul.smul, add_mul]
      zero_smul w := by simp [HSMul.hSMul, SMul.smul] }
  let eW_alg : ExteriorAlgebra ℚ (Fin 2 → ℚ) ≃ₗ[ExteriorAlgebra ℚ (Fin 2 → ℚ)]
      (⨁ i : ℤ, W i) :=
    { toFun := eW, invFun := eW.symm, left_inv := eW.left_inv, right_inv := eW.right_inv,
      map_add' := eW.map_add, map_smul' := fun a x ↦ by
        change eW (a * x) = eW (a * eW.symm (eW x))
        rw [LinearEquiv.symm_apply_apply] }
  have hfree : Module.Free (ExteriorAlgebra ℚ (Fin 2 → ℚ)) (⨁ i : ℤ, W i) :=
    Module.Free.of_equiv eW_alg
  -- Step 2: Verify that left multiplication by `ι ℚ v` lowers degree by `1`.
  have heW_of : ∀ (i : ℤ) (w : W i), eW.symm (DirectSum.of W i w) = w.1 := fun i w ↦ by
    change (DirectSum.decomposeLinearEquiv G).symm
      ((DirectSum.lequivCongrLeft ℚ (Equiv.neg ℤ)).symm (DirectSum.lof ℚ ℤ W i w)) = w.1
    rw [DirectSum.lequivCongrLeft_symm_lof (R := ℚ) (h := Equiv.neg ℤ)
      (M := fun p ↦ ↥(G p)), DirectSum.decomposeLinearEquiv_symm_lof]
  have heW_apply_of : ∀ (i : ℤ) (x : ExteriorAlgebra ℚ (Fin 2 → ℚ))
      (hx : x ∈ G ((Equiv.neg ℤ).symm i)), eW x = DirectSum.of W i ⟨x, hx⟩ := fun i x hx ↦
    eW.symm.injective (by rw [LinearEquiv.symm_apply_apply, heW_of])
  have hW_act : IsNegOneGradedAction (R := ℚ) (V := Fin 2 → ℚ) W := fun v i w ↦ by
    change IsInDegree (i - 1) (eW (ι ℚ v * eW.symm (DirectSum.of W i w)))
    rw [heW_of]
    have hmem := TauCeti.ExteriorAlgebra.ι_mul_mem_integerGrading v w.2
    rw [show (Equiv.neg ℤ).symm i + 1 = (Equiv.neg ℤ).symm (i - 1) by simp [Equiv.neg]; ring]
      at hmem
    rw [heW_apply_of (i - 1) _ hmem]
    exact isInDegree_of _ _
  -- Step 3: Compute `occDegrees W = {-2, -1, 0}` and deduce amplitude equality.
  have hocc : (({-2, -1, 0} : Finset ℤ) : Set ℤ) = occDegrees W := by
    ext i
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, mem_occDegrees_iff_exists_ne_zero]
    constructor
    · rintro (rfl | rfl | rfl)
      · have h2 : b.ExteriorAlgebra Finset.univ ∈ G ((Equiv.neg ℤ).symm (-2 : ℤ)) := by
          have hpow : b.ExteriorAlgebra Finset.univ ∈ ⋀[ℚ]^2 (Fin 2 → ℚ) := by
            have h : b.ExteriorAlgebra Finset.univ ∈ ⋀[ℚ]^(Finset.univ : Finset (Fin 2)).card
                (Fin 2 → ℚ) := by rw [basis_apply]; exact ιMulti_range ℚ _ ⟨_, rfl⟩
            simpa only [Finset.card_univ, Fintype.card_fin] using h
          change b.ExteriorAlgebra Finset.univ ∈ G (-(-2 : ℤ))
          dsimp only [G]
          rwa [show -(-2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num,
            TauCeti.ExteriorAlgebra.integerGrading_natCast]
        exact ⟨⟨b.ExteriorAlgebra Finset.univ, h2⟩, fun h0 ↦
          b.ExteriorAlgebra.ne_zero Finset.univ (congrArg Subtype.val h0)⟩
      · have h1 : ι ℚ (b 0) ∈ G ((Equiv.neg ℤ).symm (-1 : ℤ)) := by
          change ι ℚ (b 0) ∈ G (-(-1 : ℤ))
          dsimp only [G]
          rw [show -(-1 : ℤ) = ((1 : ℕ) : ℤ) by norm_num,
            TauCeti.ExteriorAlgebra.integerGrading_natCast, exteriorPower, pow_one]
          exact LinearMap.mem_range_self _ (b 0)
        refine ⟨⟨ι ℚ (b 0), h1⟩, fun h0 ↦ ?_⟩
        have hval : ι ℚ (b 0) = 0 := congrArg Subtype.val h0
        have hmul := TauCeti.ExteriorAlgebra.ι_mul_basis b (0 : Fin 2) ({1} : Finset (Fin 2))
        have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
        have hins : insert (0 : Fin 2) ({1} : Finset (Fin 2)) = Finset.univ := by decide
        rw [hval, zero_mul, ite_eq_right h01, hins] at hmul
        rcases Int.units_eq_one_or
            (TauCeti.ExteriorAlgebra.basisEraseSign (0 : Fin 2) Finset.univ) with hu | hu <;>
          rw [hu] at hmul
        · rw [one_smul] at hmul
          exact b.ExteriorAlgebra.ne_zero Finset.univ hmul.symm
        · rw [Units.neg_smul, one_smul] at hmul
          exact b.ExteriorAlgebra.ne_zero Finset.univ (neg_eq_zero.mp hmul.symm)
      · have h0mem : (1 : ExteriorAlgebra ℚ (Fin 2 → ℚ)) ∈ G ((Equiv.neg ℤ).symm (0 : ℤ)) := by
          change (1 : ExteriorAlgebra ℚ (Fin 2 → ℚ)) ∈ G (-(0 : ℤ))
          dsimp only [G]
          rw [neg_zero, ← Nat.cast_zero, TauCeti.ExteriorAlgebra.integerGrading_natCast]
          exact SetLike.one_mem_graded _
        exact ⟨⟨1, h0mem⟩, fun h0 ↦ one_ne_zero (congrArg Subtype.val h0)⟩
    · rintro ⟨⟨x, hx⟩, hne⟩
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hne2, hne1, hne0⟩
      have hbot : G ((Equiv.neg ℤ).symm i) = ⊥ :=
        integerGrading_rat_fin_two_eq_bot_of_not_mem hne2 hne1 hne0
      rw [hbot, Submodule.mem_bot] at hx
      exact hne (Subtype.ext hx)
  refine ⟨W, inferInstance, inferInstance, hfree, hW_act, hocc, ?_, ?_, ?_⟩
  · rw [← hocc]; simp
  · rw [← hocc]; simp
  · rw [show Module.finrank ℚ (Fin 2 → ℚ) = 2 by simp]
    decide

/- Three-layer filtration witness on `Λ × Λ` for `Λ = ExteriorAlgebra ℚ (Fin 2 → ℚ)`:
taking `F₂ = ⊥` and `F₁ = range inl` yields a strictly three-layer filtration `F₂ < F₁ < ⊤`
whose middle layer `F₁` and middle graded quotient `F₁ ⧸ F₂.comap F₁.subtype` are both free and
nontrivial. -/
private theorem threeLayerFiltration_witness_rat_fin_two :
    let Λ := ExteriorAlgebra ℚ (Fin 2 → ℚ)
    let F₁ : Submodule Λ (Λ × Λ) := LinearMap.range (LinearMap.inl Λ Λ Λ)
    let F₂ : Submodule Λ (Λ × Λ) := ⊥
    F₂ < F₁ ∧ F₁ < ⊤ ∧
      Module.Free Λ F₁ ∧ Module.Free Λ (F₁ ⧸ F₂.comap F₁.subtype) ∧
      Nontrivial F₁ ∧ Nontrivial (F₁ ⧸ F₂.comap F₁.subtype) := by
  let Λ := ExteriorAlgebra ℚ (Fin 2 → ℚ)
  let F₁ : Submodule Λ (Λ × Λ) := LinearMap.range (LinearMap.inl Λ Λ Λ)
  let F₂ : Submodule Λ (Λ × Λ) := ⊥
  have hlt1 : F₂ < F₁ := by
    refine lt_of_le_of_ne bot_le fun h ↦ ?_
    have hmem : ((1 : Λ), (0 : Λ)) ∈ F₁ := ⟨1, rfl⟩
    rw [← h, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg Prod.fst hmem)
  have hlt2 : F₁ < ⊤ := by
    refine lt_of_le_of_ne le_top fun h ↦ ?_
    have hmem : ((0 : Λ), (1 : Λ)) ∈ F₁ := h.symm ▸ Submodule.mem_top
    obtain ⟨a, ha⟩ := hmem
    exact one_ne_zero (congrArg Prod.snd ha).symm
  have hqFree : Module.Free Λ ((Λ × Λ) ⧸ F₁) := by
    have hexact : Function.Exact (LinearMap.inl Λ Λ Λ) (LinearMap.snd Λ Λ Λ) :=
      Function.Exact.inl_snd
    exact Module.Free.of_equiv (hexact.linearEquivOfSurjective Prod.snd_surjective).symm
  obtain ⟨hF₁, hQ⟩ := moduleFree_middle_quotient_of_threeLayerFiltration (M := Λ × Λ) hlt1.le
  have hnt1 : Nontrivial F₁ :=
    nontrivial_iff_exists_ne 0 |>.mpr ⟨⟨(1, 0), ⟨1, rfl⟩⟩, fun h ↦
      one_ne_zero (congrArg (fun z : F₁ ↦ z.1.1) h)⟩
  have hntQ : Nontrivial (F₁ ⧸ F₂.comap F₁.subtype) := by
    refine nontrivial_iff_exists_ne 0 |>.mpr ⟨Submodule.Quotient.mk ⟨(1, 0), ⟨1, rfl⟩⟩, fun h ↦ ?_⟩
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.mem_bot] at h
    exact one_ne_zero (congrArg Prod.fst h)
  exact ⟨hlt1, hlt2, hF₁, hQ, hnt1, hntQ⟩

/-- **Sharpness counterexample over `ℤ`**: in the short exact sequence `0 → ℤ → ℤ → ZMod 2 → 0`
(multiplication by `2` followed by reduction mod `2`), both the left and middle `ℤ`-modules are
free, yet the quotient `ZMod 2` is not free over `ℤ`. Thus Frobenius self-injectivity is essential
for `PaperLib.ExteriorAlgebra.moduleFree_right_of_exact`. -/
theorem exists_shortExact_free_not_free_int :
    ∃ (f : ℤ →ₗ[ℤ] ℤ) (g : ℤ →ₗ[ℤ] ZMod 2),
      Function.Injective f ∧ Function.Surjective g ∧ LinearMap.range f = LinearMap.ker g ∧
      Module.Free ℤ ℤ ∧ ¬ Module.Free ℤ (ZMod 2) := by
  let f : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id
  let g : ℤ →ₗ[ℤ] ZMod 2 :=
    { toFun := Int.cast
      map_add' := Int.cast_add
      map_smul' := fun r x ↦ by simp [zsmul_eq_mul] }
  have hf : Function.Injective f := fun x y h ↦ by
    change (2 : ℤ) * x = 2 * y at h
    omega
  have hg : Function.Surjective g := ZMod.intCast_surjective
  have hfg : LinearMap.range f = LinearMap.ker g := by
    ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker, f, g, LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
      ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_iff_exists_eq_mul_right]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩⟩
  have hnotfree : ¬ Module.Free ℤ (ZMod 2) := fun h ↦ by
    let b := Module.Free.chooseBasis ℤ (ZMod 2)
    have h2 : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
    have hrepr := congrArg b.repr h2
    rw [map_smul, map_zero] at hrepr
    have hzero : b.repr (1 : ZMod 2) = 0 := by
      ext i
      have hi := congrArg (fun v : _ →₀ ℤ ↦ v i) hrepr
      simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at hi ⊢
      omega
    have h10 : (1 : ZMod 2) = 0 := b.repr.injective (by rwa [map_zero])
    exact one_ne_zero h10
  exact ⟨f, g, hf, hg, hfg, inferInstance, hnotfree⟩

end Witnesses

end PaperLib.ExteriorAlgebra
