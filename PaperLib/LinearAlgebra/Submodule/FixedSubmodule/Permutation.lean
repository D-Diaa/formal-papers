/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import TauCeti.LinearAlgebra.FixedSubmodule.AverageLattice
public import TauCeti.LinearAlgebra.FixedSubmodule.BaseChange

/-!
# Coordinate Permutations, Finitely Supported Orbits, Coinvariants, and Average Lattices

This module develops coordinate-permutation fixed submodules, coinvariants, scalar-extension
commutation, and orbit-average lattices, establishing:
1. **Finitely supported permutation fixed modules**: for any index set `I`,
   `Finsupp.lmapDomain M R σ` fixes `w` iff `w (σ i) = w i`; fixed vectors vanish on infinite
   orbits, identify with `PaperLib.Equiv.Perm.FiniteCycle σ →₀ M` via
   `PaperLib.Equiv.Perm.permutationFinsuppFixedEquiv`, and admit the finite-orbit indicator basis
   `PaperLib.Equiv.Perm.permutationFinsuppFixedBasis` (separated on `ℤ` for `Equiv.addRight 1`
   from full product fixed vectors).
2. **Cyclewise coinvariant isomorphism**: cycle summation
   `PaperLib.Equiv.Perm.permutationCoinvariantEval` is surjective with kernel `im(σ* - id)`,
   inducing `PaperLib.Equiv.Perm.permutationCoinvariantEquiv`.
3. **Universal scalar-extension commutation**: cycle sections split `(I → M)^{σ*}` and
   `im(σ* - id)` as direct summands, and `LinearMap.fixedSubmoduleBaseChange` is bijective over
   every commutative `R`-semialgebra `A`
   (`PaperLib.Equiv.Perm.permutationFixedSubmoduleBaseChangeEquiv`).
4. **Cyclic norms and orbit-average lattices**: `Equiv.Perm.permutationNorm` over `ℤ` at `k` is
   surjective iff every cycle has length `k`,
   `Equiv.Perm.permutationIntegralLattice = Equiv.Perm.permutationProjectedLattice` in
   characteristic zero iff `σ = 1`, and over `ℚ` folded orbit means form a `ℚ`-basis
   `PaperLib.Equiv.Perm.orbitMeanBasis` dual to cycle sums with `ℤ`-span
   `Equiv.Perm.permutationProjectedLattice`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Equiv.Perm.FiniteCycle`, `PaperLib.Equiv.Perm.permutationFinsuppFixedEquiv`,
  `PaperLib.Equiv.Perm.permutationFinsuppFixedBasis`,
  `PaperLib.Equiv.Perm.fixedSubmoduleFunCongrLeftAddRightOneIntEquiv`: finitely supported fixed
  modules, finite-orbit indicator bases, and infinite-orbit separation on `ℤ`.
- `PaperLib.Equiv.Perm.permutationCoinvariantEval`, `PaperLib.Equiv.Perm.permutationSectionLift`,
  `PaperLib.Equiv.Perm.permutationCoinvariantEquiv`: cyclewise summation, section lifts, and
  coinvariant isomorphism.
- `PaperLib.Equiv.Perm.permutationFixedSubmoduleBaseChangeEquiv`: universal scalar-extension
  isomorphism for finite coordinate permutations.
- `PaperLib.Equiv.Perm.orbitMeanFixed`, `PaperLib.Equiv.Perm.orbitMeanBasis`: lifted folded
  orbit-mean vectors and rational basis of the fixed space.

## Main results

- `PaperLib.Equiv.Perm.mem_fixedSubmodule_lmapDomain_iff`,
  `PaperLib.Equiv.Perm.lmapDomain_fixed_apply_eq_of_sameCycle`,
  `PaperLib.Equiv.Perm.lmapDomain_fixed_apply_eq_zero_of_infinite`,
  `PaperLib.Equiv.Perm.fixedSubmodule_lmapDomain_eq_bot_of_isEmpty_finiteCycle`,
  `PaperLib.Equiv.Perm.fixedSubmodule_lmapDomain_addRight_one_int_eq_bot`,
  `PaperLib.Equiv.Perm.fixedSubmodule_funCongrLeft_addRight_one_int_ne_bot`,
  `PaperLib.Equiv.Perm.fixedSubmodule_lmapDomain_neg_int_ne_bot`: orbit characterization of
  finitely supported fixed vectors and separation on `ℤ`.
- `PaperLib.Equiv.Perm.surjective_permutationCoinvariantEval`,
  `PaperLib.Equiv.Perm.ker_permutationCoinvariantEval`,
  `PaperLib.Equiv.Perm.mem_range_funCongrLeft_sub_id_iff`: kernel and surjectivity of cycle
  summation.
- `PaperLib.Equiv.Perm.isCompl_fixedSubmodule_ker_permutationFixedProjection`,
  `PaperLib.Equiv.Perm.isCompl_range_funCongrLeft_sub_id_range_permutationSectionLift`,
  `PaperLib.Equiv.Perm.bijective_permutationFixedSubmoduleBaseChange`: direct-summand splittings
  and base-change bijectivity.
- `PaperLib.Equiv.Perm.surjective_permutationNorm_int_iff`,
  `PaperLib.Equiv.Perm.surjective_permutationNorm_orderOf_int_iff`,
  `PaperLib.Equiv.Perm.permutationIntegralLattice_eq_permutationProjectedLattice_iff`,
  `PaperLib.Equiv.Perm.mem_permutationProjectedLattice_rat_iff_orbitMeanBasis_repr`,
  `PaperLib.Equiv.Perm.span_int_range_orbitMeanBasis`,
  `PaperLib.Equiv.Perm.finrank_permutationFixedSubmodule`,
  `PaperLib.Equiv.Perm.finrank_permutationFixedSubmodule_rat`: cyclic norm surjectivity, lattice
  equality criteria, rational `ℤ`-span, and rank formulas.

## References

* [H. Cartan and S. Eilenberg, *Homological Algebra*][cartan-eilenberg-1956] (1956), Princeton
  University Press, Princeton, NJ, Ch. XII, Sections 1–2, MR77480.
* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. II,
  Sections 1–3, ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. XVI, Sections 1–2,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [R. W. Carter, *Lie Algebras of Finite and Affine Type*][carter2005] (2005), Cambridge Studies in
  Advanced Mathematics 96, Ch. 18, doi:10.1017/cbo9780511614910, ISBN 978-0-521-85138-1, MR2188930.

## Tags

permutation, fixed submodule, coinvariants, base change, cyclic norm, orbit average
-/

public section

open Finset TensorProduct

namespace PaperLib.Equiv.Perm

open _root_.Equiv (Perm addRight neg swap swap_mul_self)
open _root_.Equiv.Perm

private theorem minimalPeriod_mk_out {I : Type*} (σ : Perm I) (i : I) :
    Function.minimalPeriod σ (Quotient.mk (SameCycle.setoid σ) i).out =
      Function.minimalPeriod σ i :=
  (Quotient.exact (Quotient.out_eq (Quotient.mk (SameCycle.setoid σ) i))).minimalPeriod_eq

/-! ### 1. Finitely supported permutation fixed modules and finite-orbit basis -/

section FinsuppFixed

variable {R M I : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The subtype of `σ`-cycles whose underlying fiber in `I` is finite. -/
abbrev FiniteCycle (σ : Perm I) : Type _ :=
  {c : Quotient (SameCycle.setoid σ) // Finite {i : I // Quotient.mk (SameCycle.setoid σ) i = c}}

/-- A finitely supported function `w : I →₀ M` lies in `(Finsupp.lmapDomain M R σ).fixedSubmodule`
if and only if `w (σ i) = w i` for every `i : I`. -/
theorem mem_fixedSubmodule_lmapDomain_iff (σ : Perm I) (w : I →₀ M) :
    w ∈ (Finsupp.lmapDomain M R σ).fixedSubmodule ↔ ∀ i : I, w (σ i) = w i := by
  rw [LinearMap.mem_fixedSubmodule_iff, Finsupp.ext_iff]
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_equiv_apply]
  exact ⟨fun h i ↦ (h (σ i)).symm.trans (by simp),
    fun h j ↦ (h (σ.symm j)).symm.trans (by simp)⟩

/-- Every coordinate `i` of a vector fixed by `Finsupp.lmapDomain M R σ` satisfies
`w.val (σ i) = w.val i`. -/
theorem lmapDomain_fixed_apply_perm (σ : Perm I)
    (w : (Finsupp.lmapDomain M R σ).fixedSubmodule) (i : I) : w.val (σ i) = w.val i :=
  (mem_fixedSubmodule_lmapDomain_iff σ w.val).mp w.property i

/-- Every vector fixed by `Finsupp.lmapDomain M R σ` is constant along each `σ`-cycle. -/
theorem lmapDomain_fixed_apply_eq_of_sameCycle (σ : Perm I)
    (w : (Finsupp.lmapDomain M R σ).fixedSubmodule) {i j : I} (h : σ.SameCycle i j) :
    w.val i = w.val j := h.apply_eq_of_apply_eq (lmapDomain_fixed_apply_perm σ w)

/-- Every vector fixed by `Finsupp.lmapDomain M R σ` takes equal values at coordinates in the same
cycle class of `Quotient (SameCycle.setoid σ)`. -/
theorem lmapDomain_fixed_apply_eq_of_quotient_eq (σ : Perm I)
    (w : (Finsupp.lmapDomain M R σ).fixedSubmodule) {i j : I}
    (h : Quotient.mk (SameCycle.setoid σ) i = Quotient.mk _ j) : w.val i = w.val j :=
  lmapDomain_fixed_apply_eq_of_sameCycle σ w (Quotient.exact h)

/-- Every vector fixed by `Finsupp.lmapDomain M R σ` vanishes on every infinite `σ`-orbit. -/
theorem lmapDomain_fixed_apply_eq_zero_of_infinite (σ : Perm I)
    (w : (Finsupp.lmapDomain M R σ).fixedSubmodule) (i : I)
    (hinf : Infinite {j : I // Quotient.mk (SameCycle.setoid σ) j = Quotient.mk _ i}) :
    w.val i = 0 := by
  by_contra hne
  let f : {j : I // Quotient.mk (SameCycle.setoid σ) j = Quotient.mk _ i} → w.val.support :=
    fun j ↦ ⟨j.1, Finsupp.mem_support_iff.mpr <| by
      rw [lmapDomain_fixed_apply_eq_of_quotient_eq σ w j.2]; exact hne⟩
  have hinj : Function.Injective f := fun a b hab ↦
    Subtype.ext (by simpa [f] using congrArg Subtype.val hab)
  have : Finite {j : I // Quotient.mk (SameCycle.setoid σ) j = Quotient.mk _ i} :=
    Finite.of_injective f hinj
  exact not_finite {j : I // Quotient.mk (SameCycle.setoid σ) j = Quotient.mk _ i}

private noncomputable def toFiniteCycleFinsupp (σ : Perm I)
    (w : (Finsupp.lmapDomain M R σ).fixedSubmodule) : FiniteCycle σ →₀ M := by
  classical
  have hfin : Set.Finite {c : FiniteCycle σ | w.val c.1.out ≠ 0} := by
    refine Set.Finite.of_finite_image (f := fun c : FiniteCycle σ ↦ c.1.out)
      (w.val.support.finite_toSet.subset ?_) ?_
    · rintro _ ⟨c, hc, rfl⟩; exact Finsupp.mem_support_iff.mpr hc
    · intro c₁ _ c₂ _ h; dsimp only at h
      exact Subtype.ext (by rw [← Quotient.out_eq c₁.1, ← Quotient.out_eq c₂.1, h])
  exact Finsupp.onFinset hfin.toFinset (fun c ↦ w.val c.1.out) fun _ hc ↦ hfin.mem_toFinset.mpr hc

private noncomputable def ofFiniteCycleClass (σ : Perm I) (u : FiniteCycle σ →₀ M)
    (c : Quotient (SameCycle.setoid σ)) : M := by
  classical
  exact if h : Finite {j : I // Quotient.mk (SameCycle.setoid σ) j = c} then u ⟨c, h⟩ else 0

private noncomputable def ofFiniteCycleFinsupp (σ : Perm I) (u : FiniteCycle σ →₀ M) :
    (Finsupp.lmapDomain M R σ).fixedSubmodule := by
  classical
  have hfin : Set.Finite {i : I | ofFiniteCycleClass σ u (Quotient.mk _ i) ≠ 0} := by
    let S := Σ c : u.support, {j : I // Quotient.mk (SameCycle.setoid σ) j = c.1.1}
    have : Finite S := @Finite.instSigma _ _ _ fun c ↦ c.1.2
    refine (Set.finite_range (fun s : S ↦ s.2.1)).subset fun i hi ↦ ?_
    simp only [Set.mem_ofPred_eq, ofFiniteCycleClass] at hi
    by_cases h : Finite {j : I // Quotient.mk (SameCycle.setoid σ) j = Quotient.mk _ i}
    · rw [dite_eq_left h] at hi
      exact ⟨⟨⟨⟨Quotient.mk _ i, h⟩, Finsupp.mem_support_iff.mpr hi⟩, ⟨i, rfl⟩⟩, rfl⟩
    · rw [dite_eq_right h] at hi; exact (hi rfl).elim
  refine ⟨Finsupp.onFinset hfin.toFinset (fun i ↦ ofFiniteCycleClass σ u (Quotient.mk _ i))
    (fun _ hi ↦ hfin.mem_toFinset.mpr hi), ?_⟩
  rw [mem_fixedSubmodule_lmapDomain_iff]
  exact fun i ↦ congrArg (ofFiniteCycleClass σ u)
    (Quotient.sound (sameCycle_apply_left.mpr (SameCycle.refl σ i)))

/-- Canonical `R`-linear isomorphism between `(Finsupp.lmapDomain M R σ).fixedSubmodule` and
finitely supported functions on the finite `σ`-cycles `FiniteCycle σ`. -/
noncomputable def permutationFinsuppFixedEquiv (σ : Perm I) :
    (Finsupp.lmapDomain M R σ).fixedSubmodule ≃ₗ[R] (FiniteCycle σ →₀ M) where
  toFun := toFiniteCycleFinsupp σ
  invFun := ofFiniteCycleFinsupp σ
  left_inv w := Subtype.ext <| Finsupp.ext fun i ↦ by
    change ofFiniteCycleClass σ (toFiniteCycleFinsupp σ w) (Quotient.mk _ i) = w.val i
    dsimp only [ofFiniteCycleClass]
    by_cases h : Finite {j : I // Quotient.mk (SameCycle.setoid σ) j = Quotient.mk _ i}
    · rw [dite_eq_left h]; exact lmapDomain_fixed_apply_eq_of_quotient_eq σ w (Quotient.out_eq _)
    · exact (dite_eq_right h).trans
        (lmapDomain_fixed_apply_eq_zero_of_infinite σ w i (not_finite_iff_infinite.mp h)).symm
  right_inv u := Finsupp.ext fun c ↦ by
    change ofFiniteCycleClass σ u (Quotient.mk _ c.1.out) = u c; rw [Quotient.out_eq c.1]
    exact dite_eq_left c.2
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Evaluating `permutationFinsuppFixedEquiv σ w` at a finite cycle `c` reads `w.val c.1.out`. -/
@[simp, grind =] theorem permutationFinsuppFixedEquiv_apply (σ : Perm I)
    (w : (Finsupp.lmapDomain M R σ).fixedSubmodule) (c : FiniteCycle σ) :
    permutationFinsuppFixedEquiv (R := R) (M := M) σ w c = w.val c.1.out := by rfl

/-- Evaluating `permutationFinsuppFixedEquiv σ w` at the finite cycle of `i` yields `w.val i`. -/
@[grind =] theorem permutationFinsuppFixedEquiv_apply_mk (σ : Perm I)
    (w : (Finsupp.lmapDomain M R σ).fixedSubmodule) (i : I)
    (hi : Finite {j : I // Quotient.mk (SameCycle.setoid σ) j = Quotient.mk _ i}) :
    permutationFinsuppFixedEquiv (R := R) (M := M) σ w ⟨Quotient.mk _ i, hi⟩ = w.val i :=
  lmapDomain_fixed_apply_eq_of_quotient_eq σ w (Quotient.out_eq _)

/-- On a coordinate `i` belonging to a finite `σ`-orbit, the inverse of
`permutationFinsuppFixedEquiv σ` evaluates `u : FiniteCycle σ →₀ M` at the cycle class of `i`. -/
theorem permutationFinsuppFixedEquiv_symm_apply_of_finite (σ : Perm I)
    (u : FiniteCycle σ →₀ M) (i : I)
    (h : Finite {j : I // Quotient.mk (SameCycle.setoid σ) j = Quotient.mk _ i}) :
    ((permutationFinsuppFixedEquiv (R := R) (M := M) σ).symm u).val i = u ⟨Quotient.mk _ i, h⟩ :=
  dite_eq_left h

/-- On a coordinate `i` belonging to an infinite `σ`-orbit, the inverse of
`permutationFinsuppFixedEquiv σ` evaluates every `u : FiniteCycle σ →₀ M` to `0`. -/
theorem permutationFinsuppFixedEquiv_symm_apply_of_infinite (σ : Perm I)
    (u : FiniteCycle σ →₀ M) (i : I)
    (h : Infinite {j : I // Quotient.mk (SameCycle.setoid σ) j = Quotient.mk _ i}) :
    ((permutationFinsuppFixedEquiv (R := R) (M := M) σ).symm u).val i = 0 :=
  dite_eq_right (not_finite_iff_infinite.mpr h)

/-- Coordinate formula for `(permutationFinsuppFixedEquiv σ).symm u` at `i : I`. -/
theorem permutationFinsuppFixedEquiv_symm_apply (σ : Perm I)
    (u : FiniteCycle σ →₀ M) (i : I)
    [Decidable (Finite {j : I // Quotient.mk (SameCycle.setoid σ) j = Quotient.mk _ i})] :
    ((permutationFinsuppFixedEquiv (R := R) (M := M) σ).symm u).val i =
      if h : Finite {j : I // Quotient.mk (SameCycle.setoid σ) j = Quotient.mk _ i} then
        u ⟨Quotient.mk _ i, h⟩ else 0 := by
  by_cases h : Finite {j : I // Quotient.mk (SameCycle.setoid σ) j = Quotient.mk _ i}
  · rw [dite_eq_left h]; exact permutationFinsuppFixedEquiv_symm_apply_of_finite σ u i h
  · rw [dite_eq_right h]
    exact permutationFinsuppFixedEquiv_symm_apply_of_infinite σ u i (not_finite_iff_infinite.mp h)

/-- When `σ` has no finite cycles, the finitely supported fixed submodule is trivial. -/
theorem fixedSubmodule_lmapDomain_eq_bot_of_isEmpty_finiteCycle (σ : Perm I)
    [IsEmpty (FiniteCycle σ)] : (Finsupp.lmapDomain M R σ).fixedSubmodule = ⊥ := by
  rw [← Submodule.subsingleton_iff_eq_bot]
  exact (permutationFinsuppFixedEquiv (R := R) (M := M) σ).toEquiv.subsingleton

/-- The indicator sums of finite `σ`-orbits form an `R`-basis of
`(Finsupp.lmapDomain R R σ).fixedSubmodule`. -/
noncomputable def permutationFinsuppFixedBasis (σ : Perm I) :
    Module.Basis (FiniteCycle σ) R (Finsupp.lmapDomain R R σ).fixedSubmodule :=
  Module.Basis.ofRepr (permutationFinsuppFixedEquiv (R := R) (M := R) σ)

/-- Explicit definition of `permutationFinsuppFixedBasis` via `Module.Basis.ofRepr`. -/
theorem permutationFinsuppFixedBasis_def (σ : Perm I) :
    permutationFinsuppFixedBasis (R := R) σ =
      Module.Basis.ofRepr (permutationFinsuppFixedEquiv (R := R) (M := R) σ) := by rfl

/-- The coordinate of `w` in `permutationFinsuppFixedBasis σ` at finite cycle `c` is
`w.val c.1.out`. -/
@[simp, grind =] theorem permutationFinsuppFixedBasis_repr (σ : Perm I)
    (w : (Finsupp.lmapDomain R R σ).fixedSubmodule) (c : FiniteCycle σ) :
    (permutationFinsuppFixedBasis (R := R) σ).repr w c = w.val c.1.out := by rfl

/-- Evaluating the finite-orbit basis vector `permutationFinsuppFixedBasis σ c` at `i` gives `1`
on `c` and `0` elsewhere. -/
@[simp, grind =] theorem permutationFinsuppFixedBasis_apply (σ : Perm I)
    [DecidableEq (Quotient (SameCycle.setoid σ))] (c : FiniteCycle σ) (i : I) :
    (permutationFinsuppFixedBasis (R := R) σ c).val i =
      if Quotient.mk (SameCycle.setoid σ) i = c.1 then 1 else 0 := by
  have hsymm : permutationFinsuppFixedBasis (R := R) σ c =
      (permutationFinsuppFixedEquiv (R := R) (M := R) σ).symm (Finsupp.single c 1) := by
    apply (permutationFinsuppFixedBasis (R := R) σ).repr.injective
    simp [permutationFinsuppFixedBasis_def]
  rw [hsymm]
  by_cases hq : Quotient.mk (SameCycle.setoid σ) i = c.1
  · have hf : Finite {j : I // Quotient.mk (SameCycle.setoid σ) j = Quotient.mk _ i} := by
      simpa only [hq] using c.2
    rw [permutationFinsuppFixedEquiv_symm_apply_of_finite σ _ i hf, ite_eq_left hq]
    have hc : (⟨Quotient.mk (SameCycle.setoid σ) i, hf⟩ : FiniteCycle σ) = c := Subtype.ext hq
    simp [hc]
  · rw [ite_eq_right hq]
    by_cases hf : Finite {j : I // Quotient.mk (SameCycle.setoid σ) j = Quotient.mk _ i}
    · rw [permutationFinsuppFixedEquiv_symm_apply_of_finite σ _ i hf]
      exact Finsupp.single_eq_of_ne (fun h ↦ hq (congrArg Subtype.val h.symm).symm)
    · exact permutationFinsuppFixedEquiv_symm_apply_of_infinite σ _ i
        (not_finite_iff_infinite.mp hf)

/-- Each finite-orbit basis element is the `finsum` of `Finsupp.single i 1` over its orbit. -/
theorem permutationFinsuppFixedBasis_coe_eq_finsum (σ : Perm I) (c : FiniteCycle σ) :
    (permutationFinsuppFixedBasis (R := R) σ c).val =
      ∑ᶠ i : {i : I // Quotient.mk (SameCycle.setoid σ) i = c.1},
        Finsupp.single i.1 (1 : R) := by
  classical
  have := c.2
  let _ := Fintype.ofFinite {i : I // Quotient.mk (SameCycle.setoid σ) i = c.1}
  rw [finsum_eq_sum_of_fintype]
  ext j
  rw [permutationFinsuppFixedBasis_apply]
  change _ = Finsupp.lapply (R := R) (M := R) j
    (∑ i : {i : I // Quotient.mk (SameCycle.setoid σ) i = c.1}, Finsupp.single i.1 (1 : R))
  rw [map_sum]
  simp only [Finsupp.lapply_apply]
  by_cases hj : Quotient.mk (SameCycle.setoid σ) j = c.1
  · rw [ite_eq_left hj, Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · exact fun k _ hk ↦ Finsupp.single_eq_of_ne fun h ↦ hk (Subtype.ext h.symm)
    · exact fun hnot ↦ (hnot (Finset.mem_univ _)).elim
  · rw [ite_eq_right hj]; symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Finsupp.single_apply]
    exact ite_eq_right fun (h : k.1 = j) ↦ hj (by rw [← h, k.2])

/-- Given a `Fintype` instance on the orbit fiber of a finite cycle `c`, the basis element
`permutationFinsuppFixedBasis σ c` equals the finite sum of `Finsupp.single i.1 1` over the
orbit of `c`. -/
theorem permutationFinsuppFixedBasis_coe_eq_sum (σ : Perm I) (c : FiniteCycle σ)
    [Fintype {i : I // Quotient.mk (SameCycle.setoid σ) i = c.1}] :
    (permutationFinsuppFixedBasis (R := R) σ c).val =
      ∑ i : {i : I // Quotient.mk (SameCycle.setoid σ) i = c.1}, Finsupp.single i.1 (1 : R) := by
  rw [permutationFinsuppFixedBasis_coe_eq_finsum, finsum_eq_sum_of_fintype]

/-! #### Infinite-orbit separation examples on `ℤ` -/

private theorem addRight_one_zpow_apply (k : ℤ) (x : ℤ) :
    ((addRight (1 : ℤ)) ^ k) x = x + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show ((n : ℤ) + 1) = 1 + (n : ℤ) by omega, zpow_one_add, Perm.mul_apply, ih]
    change (x + (n : ℤ)) + 1 = x + (1 + (n : ℤ)); omega
  | pred n ih =>
    rw [show (-(n : ℤ) - 1) = (-1 : ℤ) + -(n : ℤ) by omega, zpow_add, zpow_neg_one,
      Perm.mul_apply, ih]
    change (x + -(n : ℤ)) - 1 = x + (-1 + -(n : ℤ)); omega

/-- Any two integers lie in the same cycle of unit translation `Equiv.addRight (1 : ℤ)`. -/
theorem sameCycle_addRight_one_int (x y : ℤ) : (addRight (1 : ℤ)).SameCycle x y :=
  ⟨y - x, by rw [addRight_one_zpow_apply]; omega⟩

/-- Unit translation `z ↦ z + 1` on `ℤ` has no finite cycles. -/
theorem isEmpty_finiteCycle_addRight_one_int : IsEmpty (FiniteCycle (addRight (1 : ℤ))) := by
  refine ⟨fun c ↦ ?_⟩
  have hall (i : ℤ) : Quotient.mk (SameCycle.setoid (addRight (1 : ℤ))) i = c.1 :=
    (Quotient.sound (sameCycle_addRight_one_int i c.1.out)).trans (Quotient.out_eq c.1)
  have : Finite ℤ := @Finite.of_injective _ _ c.2
    (fun i : ℤ ↦ (⟨i, hall i⟩ :
      {i : ℤ // Quotient.mk (SameCycle.setoid (addRight (1 : ℤ))) i = c.1}))
    fun _ _ h ↦ congrArg Subtype.val h
  exact not_finite ℤ

/-- On `ℤ`, the pushforward of `Equiv.addRight 1` has trivial finitely supported fixed module. -/
theorem fixedSubmodule_lmapDomain_addRight_one_int_eq_bot :
    (Finsupp.lmapDomain M R (addRight (1 : ℤ))).fixedSubmodule = ⊥ := by
  have : IsEmpty (FiniteCycle (addRight (1 : ℤ))) :=
    isEmpty_finiteCycle_addRight_one_int
  exact fixedSubmodule_lmapDomain_eq_bot_of_isEmpty_finiteCycle (addRight (1 : ℤ))

/-- On `ℤ → M`, `(Equiv.addRight 1)*` has fixed submodule isomorphic to `M` via `v ↦ v 0`. -/
def fixedSubmoduleFunCongrLeftAddRightOneIntEquiv :
    (LinearEquiv.funCongrLeft R M (addRight (1 : ℤ))).toLinearMap.fixedSubmodule ≃ₗ[R] M where
  toFun v := v.val 0
  invFun m := ⟨fun _ ↦ m, LinearMap.mem_fixedSubmodule_iff.mpr rfl⟩
  left_inv v := Subtype.ext <| funext fun i ↦
    (addRight (1 : ℤ)).permutationFixed_apply_eq_of_quotient_eq
      v (Quotient.sound (sameCycle_addRight_one_int 0 i))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluating `fixedSubmoduleFunCongrLeftAddRightOneIntEquiv v` returns `v.val 0`. -/
theorem fixedSubmoduleFunCongrLeftAddRightOneIntEquiv_apply
    (v : (LinearEquiv.funCongrLeft R M (addRight (1 : ℤ))).toLinearMap.fixedSubmodule) :
    fixedSubmoduleFunCongrLeftAddRightOneIntEquiv (R := R) (M := M) v = v.val 0 := by rfl

/-- The inverse of `fixedSubmoduleFunCongrLeftAddRightOneIntEquiv` maps `m` to the constant
sequence `fun _ ↦ m`. -/
theorem fixedSubmoduleFunCongrLeftAddRightOneIntEquiv_symm_apply (m : M) (i : ℤ) :
    ((fixedSubmoduleFunCongrLeftAddRightOneIntEquiv (R := R) (M := M)).symm m).val i = m := by rfl

/-- Over any nontrivial semiring `R`, the full product fixed module of `Equiv.addRight 1` on
`ℤ → R` is nonzero, separating `(ℤ → R)^{σ*}` from `(ℤ →₀ R)^{σ_*} = ⊥`. -/
theorem fixedSubmodule_funCongrLeft_addRight_one_int_ne_bot [Nontrivial R] :
    (LinearEquiv.funCongrLeft R R (addRight (1 : ℤ))).toLinearMap.fixedSubmodule ≠ ⊥ := by
  intro hbot
  have : Subsingleton
      (LinearEquiv.funCongrLeft R R (addRight (1 : ℤ))).toLinearMap.fixedSubmodule :=
    Submodule.subsingleton_iff_eq_bot.mpr hbot
  exact not_subsingleton R
    (fixedSubmoduleFunCongrLeftAddRightOneIntEquiv (R := R) (M := R)).symm.toEquiv.subsingleton

/-- Negation `z ↦ -z` on `ℤ` has a finite cycle (the fixed point `0`). -/
theorem nonempty_finiteCycle_neg_int : Nonempty (FiniteCycle (neg ℤ)) := by
  have hsub : {i : ℤ | Quotient.mk (SameCycle.setoid (neg ℤ)) i = Quotient.mk _ 0} ⊆ {0} :=
    fun i hi ↦ Set.mem_singleton_iff.mpr
      ((Quotient.exact hi).symm.eq_of_left (rfl : neg ℤ 0 = 0)).symm
  exact ⟨⟨Quotient.mk _ 0, ((Set.finite_singleton (0 : ℤ)).subset hsub).to_subtype⟩⟩

/-- Over any nontrivial semiring `R`, the finitely supported fixed submodule of negation
`Equiv.neg ℤ` on `ℤ →₀ R` is nonzero. -/
theorem fixedSubmodule_lmapDomain_neg_int_ne_bot [Nontrivial R] :
    (Finsupp.lmapDomain R R (neg ℤ)).fixedSubmodule ≠ ⊥ := fun hbot ↦ by
  obtain ⟨c⟩ := nonempty_finiteCycle_neg_int
  have hz : permutationFinsuppFixedBasis (R := R) (neg ℤ) c = 0 := Subtype.ext
    ((Submodule.eq_bot_iff _).mp hbot _ (permutationFinsuppFixedBasis (R := R) (neg ℤ) c).2)
  have h1 : (1 : R) = 0 := by
    simpa using congrArg (fun x ↦ (permutationFinsuppFixedBasis (R := R) (neg ℤ)).repr x c) hz
  exact one_ne_zero h1

end FinsuppFixed

/-! ### 2. Cyclewise coinvariant isomorphism -/

section CoinvariantEval

variable {R M I : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Cyclewise summation `(I → M) →ₗ[R] (Quotient (SameCycle.setoid σ) → M)` sending `v` and `c` to
the sum of `v` over the elements of `c`. -/
noncomputable def permutationCoinvariantEval [Finite I] (σ : Perm I) :
    (I → M) →ₗ[R] (Quotient (SameCycle.setoid σ) → M) where
  toFun v c := ∑ᶠ i : {i : I // Quotient.mk (SameCycle.setoid σ) i = c}, v i.1
  map_add' x y := by
    classical
    let _ := Fintype.ofFinite I
    funext c; simp [finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
  map_smul' r x := by
    classical
    let _ := Fintype.ofFinite I
    funext c; simp [finsum_eq_sum_of_fintype, Finset.smul_sum]

/-- Pointwise evaluation of cyclewise summation `permutationCoinvariantEval`. -/
@[simp, grind =] theorem permutationCoinvariantEval_apply [Finite I] (σ : Perm I) (v : I → M)
    (c : Quotient (SameCycle.setoid σ)) : permutationCoinvariantEval (R := R) (M := M) σ v c =
      ∑ᶠ i : {i : I // Quotient.mk (SameCycle.setoid σ) i = c}, v i.1 := by rfl

/-- Under `Fintype I`, `permutationCoinvariantEval σ v c` is the filtered `Finset` sum over
`{i | σ.SameCycle c.out i}`. -/
theorem permutationCoinvariantEval_apply_eq_sum_filter [Fintype I] (σ : Perm I)
    [DecidableRel σ.SameCycle] (v : I → M) (c : Quotient (SameCycle.setoid σ)) :
    permutationCoinvariantEval (R := R) (M := M) σ v c = ∑ i with σ.SameCycle c.out i, v i := by
  classical
  rw [permutationCoinvariantEval_apply, finsum_eq_sum_of_fintype,
    ← Finset.sum_subtype (Finset.univ.filter (σ.SameCycle c.out)) (fun j ↦ ?_) v]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact σ.sameCycle_out_iff

/-- Given cycle representatives `s : Quotient (SameCycle.setoid σ) → I`, extend a cycle tuple `u`
by `0` outside the chosen representatives `s (Quotient.mk _ i)`. -/
noncomputable def permutationSectionLift (σ : Perm I) (s : Quotient (SameCycle.setoid σ) → I) :
    (Quotient (SameCycle.setoid σ) → M) →ₗ[R] (I → M) where
  toFun u i := by
    classical
    exact if i = s (Quotient.mk (SameCycle.setoid σ) i) then u (Quotient.mk _ i) else 0
  map_add' x y := funext fun i ↦ by
    classical
    by_cases h : i = s (Quotient.mk (SameCycle.setoid σ) i)
    · simp only [Pi.add_apply, ite_eq_left h]
    · simp only [Pi.add_apply, ite_eq_right h, add_zero]
  map_smul' r x := funext fun i ↦ by
    classical
    by_cases h : i = s (Quotient.mk (SameCycle.setoid σ) i)
    · simp only [Pi.smul_apply, RingHom.id_apply, ite_eq_left h]
    · simp only [Pi.smul_apply, RingHom.id_apply, ite_eq_right h, smul_zero]

/-- Coordinate formula for `permutationSectionLift σ s u`. -/
@[simp, grind =]
theorem permutationSectionLift_apply (σ : Perm I) (s : Quotient (SameCycle.setoid σ) → I)
    (u : Quotient (SameCycle.setoid σ) → M) (i : I) [DecidableEq I] :
    permutationSectionLift (R := R) (M := M) σ s u i =
      if i = s (Quotient.mk (SameCycle.setoid σ) i) then u (Quotient.mk _ i) else 0 := by
  dsimp only [permutationSectionLift]
  by_cases h : i = s (Quotient.mk (SameCycle.setoid σ) i)
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  · exact (ite_eq_right h).trans (ite_eq_right h).symm

/-- When `s` is a right inverse to `Quotient.mk`, `permutationSectionLift σ s` is a linear section
of `permutationCoinvariantEval σ`. -/
@[simp, grind =] theorem permutationCoinvariantEval_permutationSectionLift [Finite I] (σ : Perm I)
    (s : Quotient (SameCycle.setoid σ) → I)
    (hs : Function.RightInverse s (Quotient.mk (SameCycle.setoid σ)))
    (u : Quotient (SameCycle.setoid σ) → M) :
    permutationCoinvariantEval (R := R) (M := M) σ
      (permutationSectionLift (R := R) (M := M) σ s u) = u := by
  classical
  let _ := Fintype.ofFinite I
  funext c
  rw [permutationCoinvariantEval_apply_eq_sum_filter, Finset.sum_eq_single (s c)]
  · simp [permutationSectionLift_apply, hs c]
  · intro j hj hne
    rw [permutationSectionLift_apply, σ.sameCycle_out_iff.mp (Finset.mem_filter.mp hj).2,
      ite_eq_right hne]
  · exact fun hnot ↦ (hnot (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, σ.sameCycle_out_iff.mpr (hs c)⟩)).elim

/-- When `s` is a right inverse to `Quotient.mk (SameCycle.setoid σ)`, the composition
`permutationCoinvariantEval σ ∘ₗ permutationSectionLift σ s` equals the identity linear map. -/
theorem permutationCoinvariantEval_comp_permutationSectionLift [Finite I] (σ : Perm I)
    (s : Quotient (SameCycle.setoid σ) → I)
    (hs : Function.RightInverse s (Quotient.mk (SameCycle.setoid σ))) :
    (permutationCoinvariantEval (R := R) (M := M) σ).comp
      (permutationSectionLift (R := R) (M := M) σ s) = LinearMap.id := by
  ext u c; exact congrFun (permutationCoinvariantEval_permutationSectionLift σ s hs u) c

/-- Cyclewise summation is surjective for every permutation of a finite index set. -/
theorem surjective_permutationCoinvariantEval [Finite I] (σ : Perm I) :
    Function.Surjective (permutationCoinvariantEval (R := R) (M := M) σ) := fun u ↦
  ⟨_, permutationCoinvariantEval_permutationSectionLift σ Quotient.out Quotient.out_eq u⟩

/-- Cyclewise summation is invariant under coordinate precomposition by `σ`. -/
@[grind =] theorem permutationCoinvariantEval_funCongrLeft [Finite I] (σ : Perm I) (v : I → M) :
    permutationCoinvariantEval (R := R) (M := M) σ (LinearEquiv.funCongrLeft R M σ v) =
      permutationCoinvariantEval (R := R) (M := M) σ v := by
  classical
  let _ := Fintype.ofFinite I
  funext c
  rw [permutationCoinvariantEval_apply_eq_sum_filter,
    permutationCoinvariantEval_apply_eq_sum_filter]
  simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  simpa only [sameCycle_comm (f := σ) (x := c.out)] using σ.sum_filter_sameCycle_comp c.out v

/-- Precomposing `permutationCoinvariantEval σ` with `LinearEquiv.funCongrLeft R M σ` leaves
cyclewise summation unchanged. -/
@[simp, grind =] theorem permutationCoinvariantEval_comp_funCongrLeft [Finite I] (σ : Perm I) :
    (permutationCoinvariantEval (R := R) (M := M) σ).comp
        (LinearEquiv.funCongrLeft R M σ).toLinearMap =
      permutationCoinvariantEval (R := R) (M := M) σ := by
  ext v c; exact congrFun (permutationCoinvariantEval_funCongrLeft σ v) c

end CoinvariantEval

section CoinvariantEquiv

variable {R M I : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Cyclewise summation vanishes on coboundaries `(σ* - id) v`. -/
@[grind =] theorem permutationCoinvariantEval_sub_id [Finite I] (σ : Perm I) (v : I → M) :
    permutationCoinvariantEval (R := R) (M := M) σ
      (((LinearEquiv.funCongrLeft R M σ).toLinearMap -
        (LinearMap.id : (I → M) →ₗ[R] (I → M))) v) = 0 := by
  rw [LinearMap.sub_apply, map_sub, LinearEquiv.coe_coe, permutationCoinvariantEval_funCongrLeft,
    LinearMap.id_apply, sub_self]

/-- The composition of `permutationCoinvariantEval σ` with `σ* - id` is zero. -/
@[simp, grind =] theorem permutationCoinvariantEval_comp_sub_id [Finite I] (σ : Perm I) :
    (permutationCoinvariantEval (R := R) (M := M) σ).comp
      ((LinearEquiv.funCongrLeft R M σ).toLinearMap -
        (LinearMap.id : (I → M) →ₗ[R] (I → M))) = 0 := by
  ext v c; exact congrFun (permutationCoinvariantEval_sub_id (R := R) σ v) c

/-- The kernel of cyclewise summation `permutationCoinvariantEval σ` is precisely the coboundary
submodule `LinearMap.range ((LinearEquiv.funCongrLeft R M σ).toLinearMap - LinearMap.id)`. -/
theorem ker_permutationCoinvariantEval [Finite I] (σ : Perm I) :
    LinearMap.ker (permutationCoinvariantEval (R := R) (M := M) σ) =
      LinearMap.range ((LinearEquiv.funCongrLeft R M σ).toLinearMap - LinearMap.id) := by
  classical
  let _ := Fintype.ofFinite I
  ext v
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  -- Step 1: Coboundaries lie in the kernel; conversely construct partial orbit sums `W`.
  refine ⟨fun hv ↦ ?_, fun ⟨w, hw⟩ ↦ hw ▸ permutationCoinvariantEval_sub_id (R := R) σ w⟩
  let e := σ.sigmaCycleEquiv Quotient.out σ.existsUnique_sameCycle_out
  let W : (Σ c : Quotient (SameCycle.setoid σ),
      Fin (Function.minimalPeriod σ c.out - 1 + 1)) → M :=
    fun p ↦ ∑ t ∈ Finset.range (p.2 : ℕ), v ((σ ^ t) p.1.out)
  refine ⟨W ∘ e.symm, funext fun x ↦ ?_⟩
  -- Step 2: Check `(σ* - id) (W ∘ e.symm) = v` on interior steps and at the cycle wraparound.
  obtain ⟨⟨c, r⟩, rfl⟩ := e.surjective x
  have hrot : σ (e ⟨c, r⟩) = e ⟨c, finRotate _ r⟩ :=
    (σ.sigmaCycleEquiv_finRotate Quotient.out σ.existsUnique_sameCycle_out c r).symm
  simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, LinearMap.id_apply, Pi.sub_apply, Function.comp_apply]
  rw [hrot, e.symm_apply_apply, e.symm_apply_apply]
  dsimp only [W]; rw [coe_finRotate]
  by_cases hr : r = Fin.last _
  · rw [ite_eq_left hr, Finset.range_zero, Finset.sum_empty, zero_sub]
    have hc0 : ∑ t ∈ Finset.range (Function.minimalPeriod σ c.out), v ((σ ^ t) c.out) = 0 := by
      rw [σ.sum_range_minimalPeriod, ← permutationCoinvariantEval_apply_eq_sum_filter (R := R)]
      exact congrFun hv c
    rw [← σ.minimalPeriod_sub_one_add_one c.out, Finset.sum_range_succ] at hc0
    have hrval : (r : ℕ) = Function.minimalPeriod σ c.out - 1 := by simp [hr]
    rw [show e ⟨c, r⟩ = (σ ^ (r : ℕ)) c.out from
      σ.sigmaCycleEquiv_apply Quotient.out σ.existsUnique_sameCycle_out c r, hrval]
    exact (eq_neg_of_add_eq_zero_right hc0).symm
  · rw [ite_eq_right hr, Finset.sum_range_succ, add_sub_cancel_left]; simp [e]

/-- For a finite index set `I`, a vector `v : I → M` lies in the coboundary submodule
`LinearMap.range ((LinearEquiv.funCongrLeft R M σ).toLinearMap - LinearMap.id)` if and only if
`permutationCoinvariantEval σ v = 0`. -/
theorem mem_range_funCongrLeft_sub_id_iff [Finite I] (σ : Perm I) (v : I → M) :
    v ∈ LinearMap.range ((LinearEquiv.funCongrLeft R M σ).toLinearMap - LinearMap.id) ↔
      permutationCoinvariantEval (R := R) (M := M) σ v = 0 := by
  rw [← ker_permutationCoinvariantEval, LinearMap.mem_ker]

/-- Canonical `R`-linear coinvariant isomorphism between
`(I → M) ⧸ LinearMap.range ((LinearEquiv.funCongrLeft R M σ).toLinearMap - LinearMap.id)` and
functions on the cycle quotient `Quotient (SameCycle.setoid σ) → M`. -/
noncomputable def permutationCoinvariantEquiv [Finite I] (σ : Perm I) :
    ((I → M) ⧸ LinearMap.range ((LinearEquiv.funCongrLeft R M σ).toLinearMap - LinearMap.id)) ≃ₗ[R]
      (Quotient (SameCycle.setoid σ) → M) :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ _ (permutationCoinvariantEval (R := R) (M := M) σ)
      (le_of_eq (ker_permutationCoinvariantEval σ).symm))
    ((Submodule.mkQ _).comp (permutationSectionLift (R := R) (M := M) σ Quotient.out))
    (by
      ext u c
      exact congrFun
        (permutationCoinvariantEval_permutationSectionLift σ Quotient.out Quotient.out_eq u) c)
    (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun v ↦ by
      simp only [LinearMap.comp_apply, Submodule.liftQ_apply, Submodule.mkQ_apply,
        LinearMap.id_apply, Submodule.Quotient.eq, mem_range_funCongrLeft_sub_id_iff, map_sub,
        permutationCoinvariantEval_permutationSectionLift σ Quotient.out Quotient.out_eq,
        sub_self])

/-- Evaluating `permutationCoinvariantEquiv σ` on the quotient class of `v` gives
`permutationCoinvariantEval σ v`. -/
@[simp, grind =] theorem permutationCoinvariantEquiv_mk [Finite I] (σ : Perm I) (v : I → M) :
    permutationCoinvariantEquiv (R := R) (M := M) σ (Submodule.Quotient.mk v) =
      permutationCoinvariantEval (R := R) (M := M) σ v := by rfl

/-- Inverse of `permutationCoinvariantEquiv` expressed as the quotient class of a sum of
single-coordinate vectors at the cycle representatives `c.out`. -/
theorem permutationCoinvariantEquiv_symm_apply_sum [Finite I] [DecidableEq I]
    (σ : Perm I) [Fintype (Quotient (SameCycle.setoid σ))]
    (u : Quotient (SameCycle.setoid σ) → M) :
    (permutationCoinvariantEquiv (R := R) (M := M) σ).symm u =
      Submodule.Quotient.mk (∑ c : Quotient (SameCycle.setoid σ), Pi.single c.out (u c)) := by
  apply (permutationCoinvariantEquiv (R := R) (M := M) σ).injective
  rw [LinearEquiv.apply_symm_apply, permutationCoinvariantEquiv_mk]
  have heq : (∑ c : Quotient (SameCycle.setoid σ), Pi.single c.out (u c)) =
      permutationSectionLift (R := R) (M := M) σ Quotient.out u := by
    funext i
    rw [Finset.sum_apply, permutationSectionLift_apply]
    by_cases hi : i = (Quotient.mk (SameCycle.setoid σ) i).out
    · rw [ite_eq_left hi, Finset.sum_eq_single (Quotient.mk (SameCycle.setoid σ) i)]
      · simp [Pi.single_eq_same, hi.symm]
      · intro c _ hc; rw [Pi.single_apply]
        exact ite_eq_right fun h ↦ hc (by rw [← Quotient.out_eq c, ← h])
      · exact fun hnot ↦ (hnot (Finset.mem_univ _)).elim
    · rw [ite_eq_right hi]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [Pi.single_apply]; exact ite_eq_right fun h ↦ hi (by rw [h, Quotient.out_eq])
  rw [heq, permutationCoinvariantEval_permutationSectionLift σ Quotient.out Quotient.out_eq]

end CoinvariantEquiv

/-! ### 3. Universal scalar-extension commutation for coordinate permutations -/

section DirectSummand

variable {R M I : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Any section `s` of the cycle quotient exhibits `(I → M)^{σ*}` as an `R`-linear direct summand
of `I → M`, complementary to `ker (σ.permutationFixedProjection s)`. -/
theorem isCompl_fixedSubmodule_ker_permutationFixedProjection (σ : Perm I)
    (s : Quotient (SameCycle.setoid σ) → I)
    (hs : Function.RightInverse s (Quotient.mk (SameCycle.setoid σ))) :
    IsCompl (LinearEquiv.funCongrLeft R M σ).toLinearMap.fixedSubmodule
      (LinearMap.ker (σ.permutationFixedProjection (R := R) (M := M) s)) :=
  LinearMap.isCompl_of_proj (σ.permutationFixedProjection_fixed (R := R) (M := M) s hs)

/-- Any section `s` of the cycle quotient exhibits `im(σ* - id)` as an `R`-linear direct summand of
`I → M`, complementary to `range (permutationSectionLift σ s)`. -/
theorem isCompl_range_funCongrLeft_sub_id_range_permutationSectionLift [Finite I] (σ : Perm I)
    (s : Quotient (SameCycle.setoid σ) → I)
    (hs : Function.RightInverse s (Quotient.mk (SameCycle.setoid σ))) :
    IsCompl (LinearMap.range ((LinearEquiv.funCongrLeft R M σ).toLinearMap - LinearMap.id))
      (LinearMap.range (permutationSectionLift (R := R) (M := M) σ s)) := by
  let e := permutationCoinvariantEval (R := R) (M := M) σ
  let l := permutationSectionLift (R := R) (M := M) σ s
  have hp : IsIdempotentElem (l ∘ₗ e) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, LinearMap.comp_assoc, ← LinearMap.comp_assoc e,
      permutationCoinvariantEval_comp_permutationSectionLift σ s hs, LinearMap.id_comp]
  have hker : LinearMap.ker (l ∘ₗ e) = LinearMap.ker e :=
    LinearMap.ker_comp_of_ker_eq_bot e <| LinearMap.ker_eq_bot.mpr <|
      Function.HasLeftInverse.injective
        ⟨e, permutationCoinvariantEval_permutationSectionLift σ s hs⟩
  have hrange : LinearMap.range (l ∘ₗ e) = LinearMap.range l :=
    LinearMap.range_comp_of_range_eq_top l <|
      LinearMap.range_eq_top.mpr (surjective_permutationCoinvariantEval σ)
  rw [← ker_permutationCoinvariantEval, ← hker, ← hrange]
  exact (LinearMap.IsIdempotentElem.isCompl hp).symm

end DirectSummand

section BaseChange

variable {R I : Type*} [CommSemiring R]

/-- `TensorProduct.piScalarRight R A A I` intertwines the scalar extension of coordinate
precomposition over `R` with coordinate precomposition over `A`. -/
theorem piScalarRight_comp_funCongrLeft_baseChange (σ : Perm I) (A : Type*)
    [CommSemiring A] [Algebra R A] [Fintype I] [DecidableEq I] :
    (TensorProduct.piScalarRight R A A I).toLinearMap ∘ₗ
        ((LinearEquiv.funCongrLeft R R σ).toLinearMap).baseChange A =
      (LinearEquiv.funCongrLeft A A σ).toLinearMap ∘ₗ
        (TensorProduct.piScalarRight R A A I).toLinearMap := by
  ext v i; simp [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]

/-- For every finite index set `I` and every commutative `R`-semialgebra `A` (with zero flatness or
torsion assumptions on `A`), the canonical scalar-extension comparison map
`((LinearEquiv.funCongrLeft R R σ).toLinearMap).fixedSubmoduleBaseChange A` is bijective. -/
theorem bijective_permutationFixedSubmoduleBaseChange [Finite I] (σ : Perm I)
    (A : Type*) [CommSemiring A] [Algebra R A] :
    Function.Bijective
      (((LinearEquiv.funCongrLeft R R σ).toLinearMap).fixedSubmoduleBaseChange A) := by
  classical
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite (Quotient (SameCycle.setoid σ))
  -- Step 1: Transport `fixedSubmoduleBaseChange` to cycle-quotient coordinates via `piScalarRight`.
  let f := (LinearEquiv.funCongrLeft R R σ).toLinearMap
  let e₁ := (TensorProduct.piScalarRight R A A I).fixedSubmoduleCongr
    (piScalarRight_comp_funCongrLeft_baseChange (R := R) σ A)
  let e₂ := (σ.permutationFixedEquiv (R := A) (M := A)).symm
  let b₀ : Module.Basis (Quotient (SameCycle.setoid σ)) A (A ⊗[R] f.fixedSubmodule) :=
    (σ.permutationFixedBasis (R := R)).baseChange A
  let b₁ : Module.Basis (Quotient (SameCycle.setoid σ)) A (Quotient (SameCycle.setoid σ) → A) :=
    Pi.basisFun A (Quotient (SameCycle.setoid σ))
  -- Step 2: Identify the composite with the basis-change equivalence `b₀.repr.trans b₁.repr.symm`.
  have hΦ : e₂.toLinearMap ∘ₗ (e₁.toLinearMap ∘ₗ f.fixedSubmoduleBaseChange A) =
      (b₀.repr.trans b₁.repr.symm).toLinearMap := by
    refine b₀.ext fun c ↦ ?_
    ext d
    have hrhs : ((b₀.repr.trans b₁.repr.symm).toLinearMap (b₀ c)) d =
        (Pi.single c (1 : A) : Quotient (SameCycle.setoid σ) → A) d := by simp [b₁]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hrhs]
    simp only [b₀, Module.Basis.baseChange_apply]
    change (σ.permutationFixedEquiv (R := A) (M := A)).symm
      (e₁ (f.fixedSubmoduleBaseChange A ((1 : A) ⊗ₜ[R] σ.permutationFixedBasis c))) d =
      (Pi.single c (1 : A) : Quotient (SameCycle.setoid σ) → A) d
    rw [permutationFixedEquiv_symm_apply_out, LinearEquiv.fixedSubmoduleCongr_apply,
      LinearMap.fixedSubmoduleBaseChange_tmul, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul]
    dsimp only
    rw [permutationFixedBasis_apply, Quotient.out_eq]
    by_cases hdc : d = c <;> simp [hdc]
  have hbij : Function.Bijective
      (e₂.toLinearMap ∘ₗ (e₁.toLinearMap ∘ₗ f.fixedSubmoduleBaseChange A)) :=
    hΦ ▸ (b₀.repr.trans b₁.repr.symm).bijective
  exact (e₁.bijective.of_comp_iff' _).mp ((e₂.bijective.of_comp_iff' _).mp hbij)

/-- Universal scalar-extension `A`-linear isomorphism
`A ⊗[R] (I → R)^{σ*} ≃ₗ[A] (A ⊗[R] (I → R))^{(σ*)_A}` for any permutation `σ` of a finite index set
`I` and any commutative `R`-semialgebra `A`. -/
noncomputable def permutationFixedSubmoduleBaseChangeEquiv [Finite I] (σ : Perm I)
    (A : Type*) [CommSemiring A] [Algebra R A] :
    A ⊗[R] (LinearEquiv.funCongrLeft R R σ).toLinearMap.fixedSubmodule ≃ₗ[A]
      (((LinearEquiv.funCongrLeft R R σ).toLinearMap).baseChange A).fixedSubmodule :=
  LinearEquiv.ofBijective
    (((LinearEquiv.funCongrLeft R R σ).toLinearMap).fixedSubmoduleBaseChange A)
    (bijective_permutationFixedSubmoduleBaseChange σ A)

/-- The underlying `A`-linear map of `permutationFixedSubmoduleBaseChangeEquiv σ A` is
`fixedSubmoduleBaseChange A`. -/
theorem permutationFixedSubmoduleBaseChangeEquiv_def [Finite I] (σ : Perm I)
    (A : Type*) [CommSemiring A] [Algebra R A] :
    (permutationFixedSubmoduleBaseChangeEquiv (R := R) σ A).toLinearMap =
      ((LinearEquiv.funCongrLeft R R σ).toLinearMap).fixedSubmoduleBaseChange A := by rfl

/-- Applying `permutationFixedSubmoduleBaseChangeEquiv σ A` coincides with
`fixedSubmoduleBaseChange A`. -/
@[simp, grind =] theorem permutationFixedSubmoduleBaseChangeEquiv_apply [Finite I] (σ : Perm I)
    (A : Type*) [CommSemiring A] [Algebra R A]
    (x : A ⊗[R] (LinearEquiv.funCongrLeft R R σ).toLinearMap.fixedSubmodule) :
    permutationFixedSubmoduleBaseChangeEquiv (R := R) σ A x =
      ((LinearEquiv.funCongrLeft R R σ).toLinearMap).fixedSubmoduleBaseChange A x := by rfl

/-- Under `TensorProduct.piScalarRight R A A I`, the pure tensor `a ⊗ₜ[R] v` maps via
`permutationFixedSubmoduleBaseChangeEquiv σ A` to the coordinatewise scalar multiple
`i ↦ v.val i • a`. -/
theorem fixedSubmoduleCongr_piScalarRight_permutationFixedSubmoduleBaseChangeEquiv_tmul
    [Fintype I] [DecidableEq I] (σ : Perm I) (A : Type*) [CommSemiring A] [Algebra R A]
    (a : A) (v : (LinearEquiv.funCongrLeft R R σ).toLinearMap.fixedSubmodule) (i : I) :
    (((TensorProduct.piScalarRight R A A I).fixedSubmoduleCongr
        (piScalarRight_comp_funCongrLeft_baseChange (R := R) σ A)
        (permutationFixedSubmoduleBaseChangeEquiv σ A (a ⊗ₜ[R] v))) : I → A) i =
      v.val i • a := by
  simp [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]

end BaseChange

/-! ### 4. Cyclic norm surjectivity and orbit-average lattice completions -/

section CyclicNormSurjectivity

variable {I : Type*} [Finite I]

/-- Over `ℤ`, `σ.permutationNorm k hk` is surjective onto the integral fixed submodule if and only
if every `σ`-cycle has length equal to `k`. -/
theorem surjective_permutationNorm_int_iff (σ : Perm I) (k : ℕ) (hk : σ ^ k = 1) :
    Function.Surjective (σ.permutationNorm (R := ℤ) (M := ℤ) k hk) ↔
      ∀ c : Quotient (SameCycle.setoid σ), Function.minimalPeriod σ c.out = k := by
  constructor
  · intro hsurj c
    obtain ⟨x, hx⟩ := hsurj (σ.permutationFixedEquiv (R := ℤ) (M := ℤ) (fun _ ↦ 1))
    have hdvd : ((k / Function.minimalPeriod σ c.out : ℕ) : ℤ) ∣ 1 := by
      have hm := (σ.mem_range_permutationNorm_iff k hk _).mp ⟨x, hx⟩ c
      rwa [LinearEquiv.symm_apply_apply] at hm
    have hq : k / Function.minimalPeriod σ c.out = 1 := by
      have := Int.eq_one_of_dvd_one (Int.natCast_nonneg _) hdvd; omega
    have hp : Function.IsPeriodicPt σ k c.out := by
      simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← coe_pow, hk, one_apply]
    have hmul := Nat.div_mul_cancel hp.minimalPeriod_dvd
    rw [hq, one_mul] at hmul; exact hmul
  · intro hlen v
    refine (σ.mem_range_permutationNorm_iff k hk v).mpr fun c ↦ ?_
    rw [← hlen c, Nat.div_self
      (Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts c.out))]
    exact one_dvd _

/-- At exponent `orderOf σ`, the integral cyclic norm is surjective onto `(I → ℤ)^{σ*}` if and only
if all cycles of `σ` have equal length. -/
theorem surjective_permutationNorm_orderOf_int_iff (σ : Perm I) :
    Function.Surjective (σ.permutationNorm (R := ℤ) (M := ℤ) (orderOf σ) (pow_orderOf_eq_one σ)) ↔
      ∀ i j : I, Function.minimalPeriod σ i = Function.minimalPeriod σ j := by
  rw [surjective_permutationNorm_int_iff]
  constructor
  · intro hall i j
    have h (x : I) : Function.minimalPeriod σ x = orderOf σ := by
      rw [← minimalPeriod_mk_out σ x]; exact hall _
    exact (h i).trans (h j).symm
  · intro heq c
    have hpow : σ ^ Function.minimalPeriod σ c.out = 1 := by
      ext j; rw [coe_pow, heq c.out j, Function.iterate_minimalPeriod, one_apply]
    have hp : Function.IsPeriodicPt σ (orderOf σ) c.out := by
      simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← coe_pow, pow_orderOf_eq_one,
        one_apply]
    exact Nat.dvd_antisymm hp.minimalPeriod_dvd (orderOf_dvd_of_pow_eq_one hpow)

/-- Example: `Equiv.swap (0 : Fin 2) 1` has surjective integral cyclic norm at `2`. -/
theorem surjective_permutationNorm_swap_zero_one_fin_two :
    Function.Surjective ((swap (0 : Fin 2) 1).permutationNorm (R := ℤ) (M := ℤ) 2
      (by rw [sq, swap_mul_self])) := by
  refine (surjective_permutationNorm_int_iff _ _ _).mpr fun c ↦
    ((Nat.dvd_prime Nat.prime_two).mp (by simp [Function.IsPeriodicPt, Function.IsFixedPt] :
      Function.IsPeriodicPt (swap (0 : Fin 2) 1) 2 c.out).minimalPeriod_dvd).resolve_left ?_
  rw [Function.minimalPeriod_eq_one_iff_isFixedPt, Function.IsFixedPt]
  exact match c.out with | 0 => by decide | 1 => by decide

private theorem minimalPeriod_swap_zero_one_fin_three_zero :
    Function.minimalPeriod (swap (0 : Fin 3) 1) 0 = 2 :=
  ((Nat.dvd_prime Nat.prime_two).mp (by simp [Function.IsPeriodicPt, Function.IsFixedPt] :
    Function.IsPeriodicPt (swap (0 : Fin 3) 1) 2 0).minimalPeriod_dvd).resolve_left <| by
    rw [Function.minimalPeriod_eq_one_iff_isFixedPt, Function.IsFixedPt]; decide

private theorem minimalPeriod_swap_zero_one_fin_three_two :
    Function.minimalPeriod (swap (0 : Fin 3) 1) 2 = 1 :=
  Function.minimalPeriod_eq_one_iff_isFixedPt.mpr (by decide)

/-- Example: on `Fin 3`, `Equiv.swap 0 1` has order `2` with mixed cycle lengths `2` and `1`, so
its integral cyclic norm at `2` is not surjective. -/
theorem not_surjective_permutationNorm_swap_zero_one_fin_three :
    ¬ Function.Surjective ((swap (0 : Fin 3) 1).permutationNorm (R := ℤ) (M := ℤ) 2
      (by rw [sq, swap_mul_self])) := by
  rw [surjective_permutationNorm_int_iff]
  intro hall
  have h2 := hall (Quotient.mk _ (2 : Fin 3))
  rw [minimalPeriod_mk_out, minimalPeriod_swap_zero_one_fin_three_two] at h2
  omega

/-- The image of the order-`2` cyclic norm of `Equiv.swap 0 1` on `Fin 3 → ℤ` has index `2` inside
the integral fixed lattice. -/
theorem index_range_permutationNorm_swap_zero_one_fin_three :
    (LinearMap.range ((swap (0 : Fin 3) 1).permutationNorm (R := ℤ) (M := ℤ) 2
      (by rw [sq, swap_mul_self]))).toAddSubgroup.index = 2 := by
  classical
  let τ : Perm (Fin 3) := swap (0 : Fin 3) 1
  rw [τ.index_range_permutationNorm 2 (by rw [sq, swap_mul_self])]
  let c₀ : Quotient (SameCycle.setoid τ) := Quotient.mk _ 0
  let c₂ : Quotient (SameCycle.setoid τ) := Quotient.mk _ 2
  have hne : c₀ ≠ c₂ := fun h ↦ by
    have : (0 : Fin 3) = 2 := (Quotient.exact h).eq_of_right (by decide : τ 2 = 2); omega
  have huniv : (Finset.univ : Finset (Quotient (SameCycle.setoid τ))) = {c₀, c₂} := by
    ext q; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact Quotient.inductionOn q fun x ↦ by
      fin_cases x; exacts [Or.inl rfl, Or.inl (Quotient.sound ⟨1, by decide⟩), Or.inr rfl]
  rw [huniv, Finset.prod_pair hne, minimalPeriod_mk_out, minimalPeriod_mk_out,
    minimalPeriod_swap_zero_one_fin_three_zero, minimalPeriod_swap_zero_one_fin_three_two]
  norm_num

end CyclicNormSurjectivity

section AverageLatticeCompletion

variable {I : Type*}

/-- Over a characteristic-zero field `K` and a finite index set `I`, the integral fixed lattice
`σ.permutationIntegralLattice` coincides with the projected orbit-average lattice
`σ.permutationProjectedLattice` if and only if `σ = 1`. -/
theorem permutationIntegralLattice_eq_permutationProjectedLattice_iff [Finite I]
    {K : Type*} [Field K] [CharZero K] (σ : Perm I) :
    σ.permutationIntegralLattice (K := K) = σ.permutationProjectedLattice (K := K) ↔ σ = 1 := by
  constructor
  · -- Step 1: Test equality on the reciprocal-cycle-length vector `1 / ℓ(O)`.
    intro heq; ext i₀; rw [one_apply]
    let v := σ.permutationFixedEquiv (R := K) (M := K)
      (fun c ↦ (1 : K) / Function.minimalPeriod σ c.out)
    have hv_proj : v ∈ σ.permutationProjectedLattice (K := K) := by
      rw [mem_permutationProjectedLattice_iff]
      refine fun i ↦ ⟨1, ?_⟩
      simp only [v, permutationFixedEquiv_apply, Int.cast_one]
      rw [minimalPeriod_mk_out]
    -- Step 2: Deduce `ℓ(i₀) ∣ 1` in `ℤ`, forcing every `i₀` to be a fixed point of `σ`.
    rw [← heq, mem_permutationIntegralLattice_iff] at hv_proj
    obtain ⟨z, hz⟩ := hv_proj i₀
    simp only [v, permutationFixedEquiv_apply] at hz
    rw [minimalPeriod_mk_out] at hz
    have hpos : 0 < Function.minimalPeriod σ i₀ :=
      Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts i₀)
    have hmul : (1 : K) = (z : K) * (Function.minimalPeriod σ i₀ : K) := by
      rw [← hz, div_mul_cancel₀ 1 (Nat.cast_ne_zero.mpr hpos.ne')]
    have hzmul : (1 : ℤ) = z * (Function.minimalPeriod σ i₀ : ℤ) := by exact_mod_cast hmul
    have h1 : Function.minimalPeriod σ i₀ = 1 := by
      have : (Function.minimalPeriod σ i₀ : ℤ) ∣ 1 := ⟨z, by linarith⟩
      have := Int.eq_one_of_dvd_one (Int.natCast_nonneg _) this; omega
    exact Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1
  · rintro rfl
    refine le_antisymm (permutationIntegralLattice_le_permutationProjectedLattice 1) fun v hv ↦ ?_
    rw [mem_permutationProjectedLattice_iff] at hv
    rw [mem_permutationIntegralLattice_iff]
    intro i; obtain ⟨z, hz⟩ := hv i
    have hp1 : Function.minimalPeriod (1 : Perm I) i = 1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.mpr rfl
    exact ⟨z, by simpa [hp1] using hz⟩

section OrbitMeanBasis

variable [Fintype I] [DecidableEq I]

private theorem card_filter_sameCycle_out (σ : Perm I) (O : Quotient (SameCycle.setoid σ)) :
    #{j | σ.SameCycle j O.out} = Function.minimalPeriod σ O.out := by
  rw [← σ.ncard_setOf_sameCycle O.out, ← Set.ncard_coe_finset]
  congr 1; ext j; simp [sameCycle_comm]

private theorem sum_filter_sameCycle_fixed (σ : Perm I)
    (v : (LinearEquiv.funCongrLeft ℚ ℚ σ).toLinearMap.fixedSubmodule)
    (O : Quotient (SameCycle.setoid σ)) :
    ∑ i with σ.SameCycle i O.out, v.val i = (#{j | σ.SameCycle j O.out} : ℚ) * v.val O.out := by
  have hconst : ∀ i ∈ Finset.univ.filter (fun i ↦ σ.SameCycle i O.out), v.val i = v.val O.out :=
    fun i hi ↦ σ.permutationFixed_apply_eq_of_quotient_eq v
      (Quotient.sound (Finset.mem_filter.mp hi).2)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

/-- For every `σ`-cycle `O`, the folded orbit-mean vector `σ.orbitMean O : I → ℚ` lies in the
rational fixed submodule `(LinearEquiv.funCongrLeft ℚ ℚ σ).toLinearMap.fixedSubmodule`. -/
theorem orbitMean_mem_fixedSubmodule (σ : Perm I) (O : Quotient (SameCycle.setoid σ)) :
    σ.orbitMean O ∈ (LinearEquiv.funCongrLeft ℚ ℚ σ).toLinearMap.fixedSubmodule :=
  LinearMap.mem_fixedSubmodule_iff.mpr <| funext fun i ↦ by
    simp only [LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
      σ.orbitMean_apply, sameCycle_apply_left]

/-- Lift of `σ.orbitMean O` into `(LinearEquiv.funCongrLeft ℚ ℚ σ).toLinearMap.fixedSubmodule`. -/
noncomputable def orbitMeanFixed (σ : Perm I) (O : Quotient (SameCycle.setoid σ)) :
    (LinearEquiv.funCongrLeft ℚ ℚ σ).toLinearMap.fixedSubmodule :=
  ⟨σ.orbitMean O, orbitMean_mem_fixedSubmodule σ O⟩

/-- Definitional expansion of `orbitMeanFixed`. -/
theorem orbitMeanFixed_def (σ : Perm I) (O : Quotient (SameCycle.setoid σ)) :
    orbitMeanFixed σ O = ⟨σ.orbitMean O, orbitMean_mem_fixedSubmodule σ O⟩ := by rfl

/-- Underlying vector of `orbitMeanFixed σ O` in `I → ℚ`. -/
@[simp, grind =] theorem coe_orbitMeanFixed (σ : Perm I) (O : Quotient (SameCycle.setoid σ)) :
    (orbitMeanFixed σ O : I → ℚ) = σ.orbitMean O := by rfl

/-- The folded orbit-mean vectors form a `ℚ`-basis of
`(LinearEquiv.funCongrLeft ℚ ℚ σ).toLinearMap.fixedSubmodule` dual to cycle-sum coordinates. -/
noncomputable def orbitMeanBasis (σ : Perm I) :
    Module.Basis (Quotient (SameCycle.setoid σ)) ℚ
      (LinearEquiv.funCongrLeft ℚ ℚ σ).toLinearMap.fixedSubmodule :=
  Module.Basis.ofEquivFun ((σ.permutationFixedEquiv (R := ℚ) (M := ℚ)).symm.trans
    (LinearEquiv.piCongrRight fun O ↦
      LinearEquiv.smulOfNeZero ℚ ℚ (#{j | σ.SameCycle j O.out} : ℚ)
        (Nat.cast_ne_zero.mpr (σ.card_sameCycle_out_pos O).ne')))

/-- Explicit definition of `orbitMeanBasis` via `Module.Basis.ofEquivFun`. -/
theorem orbitMeanBasis_def (σ : Perm I) :
    orbitMeanBasis σ = Module.Basis.ofEquivFun
      ((σ.permutationFixedEquiv (R := ℚ) (M := ℚ)).symm.trans
        (LinearEquiv.piCongrRight fun O ↦
          LinearEquiv.smulOfNeZero ℚ ℚ (#{j | σ.SameCycle j O.out} : ℚ)
            (Nat.cast_ne_zero.mpr (σ.card_sameCycle_out_pos O).ne'))) := by rfl

/-- The `O`-coordinate of `v` in `orbitMeanBasis σ` is the sum of `v` across the cycle `O`. -/
@[simp, grind =] theorem orbitMeanBasis_repr (σ : Perm I)
    (v : (LinearEquiv.funCongrLeft ℚ ℚ σ).toLinearMap.fixedSubmodule)
    (O : Quotient (SameCycle.setoid σ)) :
    (orbitMeanBasis σ).repr v O = ∑ i with σ.SameCycle i O.out, v.val i := by
  rw [orbitMeanBasis_def, Module.Basis.ofEquivFun_repr_apply]
  simp only [LinearEquiv.trans_apply, permutationFixedEquiv_symm_apply_out,
    LinearEquiv.piCongrRight_apply]
  exact (sum_filter_sameCycle_fixed σ v O).symm

/-- Each basis vector `orbitMeanBasis σ O` has underlying vector `σ.orbitMean O`. -/
@[simp, grind =] theorem coe_orbitMeanBasis_apply (σ : Perm I) (O : Quotient (SameCycle.setoid σ)) :
    (orbitMeanBasis σ O : I → ℚ) = σ.orbitMean O := by
  classical
  suffices h : orbitMeanBasis σ O = orbitMeanFixed σ O by exact congrArg Subtype.val h
  apply (orbitMeanBasis σ).repr.injective
  ext P
  rw [Module.Basis.repr_self, Finsupp.single_apply, orbitMeanBasis_repr, coe_orbitMeanFixed]
  by_cases hOP : O = P
  · subst hOP
    have hconst : ∀ i ∈ Finset.univ.filter (fun i ↦ σ.SameCycle i O.out),
        σ.orbitMean O i = (#{j | σ.SameCycle j O.out} : ℚ)⁻¹ :=
      fun i hi ↦ by rw [σ.orbitMean_apply, ite_eq_left (Finset.mem_filter.mp hi).2]
    rw [ite_eq_left rfl, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (σ.card_sameCycle_out_pos O).ne')]
  · rw [ite_eq_right hOP]; symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [σ.orbitMean_apply, ite_eq_right fun hs ↦
      ne_of_sameCycle_out hs (Finset.mem_filter.mp hi).2 hOP rfl]

/-- A rational fixed vector belongs to `σ.permutationProjectedLattice` if and only if all of its
`orbitMeanBasis` coordinates are integers. -/
theorem mem_permutationProjectedLattice_rat_iff_orbitMeanBasis_repr (σ : Perm I)
    (v : (LinearEquiv.funCongrLeft ℚ ℚ σ).toLinearMap.fixedSubmodule) :
    v ∈ σ.permutationProjectedLattice (K := ℚ) ↔
      ∀ O : Quotient (SameCycle.setoid σ), ∃ z : ℤ, (orbitMeanBasis σ).repr v O = z := by
  rw [mem_permutationProjectedLattice_iff]
  constructor
  · intro hv O
    obtain ⟨z, hz⟩ := hv O.out; refine ⟨z, ?_⟩
    rw [orbitMeanBasis_repr, sum_filter_sameCycle_fixed, card_filter_sameCycle_out, hz,
      mul_div_cancel₀ (z : ℚ) (Nat.cast_ne_zero.mpr
        (Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts O.out)).ne')]
  · intro hO i
    let O : Quotient (SameCycle.setoid σ) := Quotient.mk _ i
    obtain ⟨z, hz⟩ := hO O; refine ⟨z, ?_⟩
    have hval : v.val O.out = v.val i :=
      σ.permutationFixed_apply_eq_of_quotient_eq v (Quotient.out_eq O)
    rw [orbitMeanBasis_repr, sum_filter_sameCycle_fixed, card_filter_sameCycle_out,
      minimalPeriod_mk_out, hval] at hz
    have hne : (Function.minimalPeriod σ i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts i)).ne'
    exact eq_div_of_mul_eq hne (by simpa [mul_comm] using hz)

/-- The `ℤ`-span of the folded orbit-mean basis vectors inside the rational fixed submodule is
precisely `σ.permutationProjectedLattice (K := ℚ)`. -/
theorem span_int_range_orbitMeanBasis (σ : Perm I) :
    Submodule.span ℤ (Set.range (orbitMeanBasis σ)) = σ.permutationProjectedLattice (K := ℚ) := by
  classical
  let _ := Fintype.ofFinite (Quotient (SameCycle.setoid σ))
  refine le_antisymm (Submodule.span_le.mpr ?_) fun v hv ↦ ?_
  · rintro _ ⟨O, rfl⟩
    rw [SetLike.mem_coe, mem_permutationProjectedLattice_rat_iff_orbitMeanBasis_repr]
    intro P; rw [Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : O = P <;> [exact ⟨1, by simp [h]⟩; exact ⟨0, by simp [h]⟩]
  · choose z hz using (mem_permutationProjectedLattice_rat_iff_orbitMeanBasis_repr σ v).mp hv
    rw [← (orbitMeanBasis σ).sum_repr v]
    refine sum_mem fun O _ ↦ ?_
    rw [hz O, Int.cast_smul_eq_zsmul ℚ (z O) (orbitMeanBasis σ O)]
    exact Submodule.smul_mem _ (z O) (Submodule.subset_span ⟨O, rfl⟩)

end OrbitMeanBasis

/-- Over any semiring `R` with the strong rank condition, the `R`-rank of
`(LinearEquiv.funCongrLeft R R σ).toLinearMap.fixedSubmodule` equals the number of cycles of `σ`
whenever `σ` has finitely many cycles. -/
theorem finrank_permutationFixedSubmodule {R : Type*} [Semiring R] [StrongRankCondition R]
    (σ : Perm I) [Finite (Quotient (SameCycle.setoid σ))] :
    Module.finrank R (LinearEquiv.funCongrLeft R R σ).toLinearMap.fixedSubmodule =
      Nat.card (Quotient (SameCycle.setoid σ)) :=
  Module.finrank_eq_nat_card_basis (σ.permutationFixedBasis (R := R))

/-- The `ℚ`-dimension of `(LinearEquiv.funCongrLeft ℚ ℚ σ).toLinearMap.fixedSubmodule` equals the
number of cycles of `σ`. -/
theorem finrank_permutationFixedSubmodule_rat [Finite I] (σ : Perm I) :
    Module.finrank ℚ (LinearEquiv.funCongrLeft ℚ ℚ σ).toLinearMap.fixedSubmodule =
      Nat.card (Quotient (SameCycle.setoid σ)) :=
  finrank_permutationFixedSubmodule σ

end AverageLatticeCompletion

end PaperLib.Equiv.Perm
