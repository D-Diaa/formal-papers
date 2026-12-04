/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Irreducible

import TauCeti.RepresentationTheory.Dual

/-!
# Finite-Dimensional Tensor–Dual Adjunctions and Schur's Lemma for Tensor Invariants

This module develops canonical tensor–dual adjunctions for group representations over a field `k`,
the resulting Schur-lemma dimension dichotomy for invariants `(π ⊗ ξ)^G` of a tensor product of
finite-dimensional irreducible representations, and the non-modular finite-group comparison
`(π ⊗ ξ)^G ≃ₗ[k] Hom_G(π, ξ^*)`. All definitions and theorems are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

In `namespace PaperLib.Representation`:

* `evalRepEquiv`: the canonical `G`-equivariant evaluation isomorphism `π.Equiv π.dual.dual` for
  a finite-dimensional representation `π`.
* `invariantsTprodEquivIntertwiningMapDualLeft`: the canonical `k`-linear isomorphism
  `(π.tprod ξ).invariants ≃ₗ[k] Representation.IntertwiningMap π.dual ξ` for finite-dimensional
  `π` and arbitrary `ξ`.
* `invariantsDualTprodEquivIntertwiningMapDualRight`: the canonical `k`-linear isomorphism
  `(π.tprod ξ).dual.invariants ≃ₗ[k] Representation.IntertwiningMap π ξ.dual` for arbitrary `π`
  and `ξ`.
* `invariantsTprodEquivIntertwiningMapDualOfIsIrreducible`: `k`-linear isomorphism
  `(π.tprod ξ).invariants ≃ₗ[k] Representation.IntertwiningMap π ξ.dual` for finite-dimensional
  irreducible representations over an algebraically closed field.
* `invariantsTprodEquivIntertwiningMapDual`: `k`-linear isomorphism
  `(π.tprod ξ).invariants ≃ₗ[k] Representation.IntertwiningMap π ξ.dual` for arbitrary
  finite-dimensional representations when `(Nat.card G : k)` is invertible.

## Main results

* `evalRepEquiv_apply`, `invariantsDualTprodEquivIntertwiningMapDualRight_apply`: pointwise
  evaluation formulas for the canonical double-dual and dual-tensor adjunction isomorphisms.
* `nonempty_equiv_dual_left_iff_dual_right`: equivalence symmetry
  `Nonempty (π.dual.Equiv ξ) ↔ Nonempty (π.Equiv ξ.dual)` for finite-dimensional representations.
* `finrank_invariants_tprod_eq_zero_of_isEmpty`,
  `finrank_invariants_tprod_eq_one_of_nonempty`,
  `finrank_invariants_tprod_eq_one_iff`,
  `finrank_invariants_tprod_eq_finrank_intertwiningMap_dual_of_isIrreducible`:
  Schur's lemma for the dimension of `(π.tprod ξ).invariants`.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics **42**,
  Springer-Verlag, New York, 1977 (`doi:10.1007/978-1-4684-9458-7`, `ISBN 978-0-387-90190-9`).
* A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton Mathematical Series **36**, Princeton University Press, 1986
  (`doi:10.1515/9781400883974`).
* A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
  Reductive Groups*, 2nd ed., Mathematical Surveys and Monographs **67**, American Mathematical
  Society, 2000 (`doi:10.1090/surv/067`).
-/

public section

namespace PaperLib.Representation

open scoped TensorProduct

section Adjunctions

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- For a finite-dimensional representation `π` of a group `G` over a field `k`, the canonical
evaluation isomorphism `Module.evalEquiv k V : V ≃ₗ[k] Module.Dual k (Module.Dual k V)` is
`G`-equivariant, giving `π.Equiv π.dual.dual`. -/
noncomputable def evalRepEquiv [FiniteDimensional k V] (π : Representation k G V) :
    π.Equiv π.dual.dual :=
  Representation.Equiv.mk (Module.evalEquiv k V) fun g ↦ by
    ext v φ
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.evalEquiv_apply,
      Module.Dual.eval_apply, Representation.dual_apply, Module.Dual.transpose_apply, inv_inv]

/-- Pointwise evaluation of `evalRepEquiv` sends `v : V` to evaluation at `v`. -/
@[simp]
theorem evalRepEquiv_apply [FiniteDimensional k V] (π : Representation k G V)
    (v : V) (φ : Module.Dual k V) :
    evalRepEquiv π v φ = φ v := by
  rfl

private noncomputable def invariantsEquivOfRepEquiv {U₁ U₂ : Type*}
    [AddCommGroup U₁] [Module k U₁] [AddCommGroup U₂] [Module k U₂]
    {ρ₁ : Representation k G U₁} {ρ₂ : Representation k G U₂} (e : ρ₁.Equiv ρ₂) :
    ρ₁.invariants ≃ₗ[k] ρ₂.invariants where
  toFun x := ⟨e x.val, fun g ↦
    calc
      ρ₂ g (e x.val) = e (ρ₁ g x.val) :=
        (e.toIntertwiningMap.isIntertwining ρ₁ ρ₂ g x.val).symm
      _ = e x.val := congrArg e (x.property g)⟩
  invFun y := ⟨e.symm y.val, fun g ↦
    calc
      ρ₁ g (e.symm y.val) = e.symm (ρ₂ g y.val) :=
        (e.symm.toIntertwiningMap.isIntertwining ρ₂ ρ₁ g y.val).symm
      _ = e.symm y.val := congrArg e.symm (y.property g)⟩
  map_add' _ _ := Subtype.ext (map_add e _ _)
  map_smul' _ _ := Subtype.ext (map_smul e _ _)
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)

private noncomputable def tprodEquivLeft {U₁ U₂ : Type*}
    [AddCommGroup U₁] [Module k U₁] [AddCommGroup U₂] [Module k U₂]
    {ρ₁ : Representation k G U₁} {ρ₂ : Representation k G U₂}
    (e : ρ₁.Equiv ρ₂) (ξ : Representation k G W) :
    (ρ₁.tprod ξ).Equiv (ρ₂.tprod ξ) :=
  Representation.Equiv.mk (TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl k W)) fun g ↦ by
    apply TensorProduct.ext'
    intro u w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, Representation.tprod_apply, TensorProduct.map_tmul]
    congr 1
    exact e.toIntertwiningMap.isIntertwining ρ₁ ρ₂ g u

/-- Canonical `k`-linear isomorphism `(π ⊗ ξ)^G ≃ₗ[k] Hom_G(π^*, ξ)` for a finite-dimensional
representation `π` and an arbitrary representation `ξ`. -/
noncomputable def invariantsTprodEquivIntertwiningMapDualLeft [FiniteDimensional k V]
    (π : Representation k G V) (ξ : Representation k G W) :
    (π.tprod ξ).invariants ≃ₗ[k] Representation.IntertwiningMap π.dual ξ :=
  (invariantsEquivOfRepEquiv
      ((tprodEquivLeft (evalRepEquiv π) ξ).trans
        (Representation.Equiv.dualTensorHom π.dual ξ))).trans
    (Representation.invariantsEquivIntertwiningMap π.dual ξ)

/-- Canonical `k`-linear isomorphism `((π ⊗ ξ)^*)^G ≃ₗ[k] Hom_G(π, ξ^*)` given by tensor–Hom
currying, without any finite-dimensionality assumption on `V` or `W`. -/
noncomputable def invariantsDualTprodEquivIntertwiningMapDualRight
    (π : Representation k G V) (ξ : Representation k G W) :
    (π.tprod ξ).dual.invariants ≃ₗ[k] Representation.IntertwiningMap π ξ.dual where
  toFun φ :=
    { toLinearMap := TensorProduct.curry φ.val
      isIntertwining' := fun g ↦ by
        ext v w
        have hinv := (Representation.mem_invariants _ _).mp φ.property g⁻¹
        have happ := LinearMap.congr_fun hinv (v ⊗ₜ[k] (ξ g⁻¹ w))
        simp only [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
          inv_inv, Representation.tprod_apply, TensorProduct.map_tmul,
          Representation.self_inv_apply] at happ
        simpa only [LinearMap.comp_apply, TensorProduct.curry_apply, Representation.dual_apply,
          Module.Dual.transpose_apply] using happ }
  invFun f :=
    ⟨TensorProduct.lift f.toLinearMap, (Representation.mem_invariants _ _).mpr fun g ↦ by
      apply TensorProduct.ext'
      intro v w
      simp only [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
        Representation.tprod_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul]
      have hcomm := LinearMap.congr_fun (f.isIntertwining π ξ.dual g⁻¹ v) (ξ g⁻¹ w)
      simp only [LinearMap.comp_apply, Representation.dual_apply, Module.Dual.transpose_apply,
        inv_inv, Representation.self_inv_apply] at hcomm
      exact hcomm⟩
  map_add' φ₁ φ₂ := by
    apply Representation.IntertwiningMap.ext
    ext v w
    rfl
  map_smul' c φ := by
    apply Representation.IntertwiningMap.ext
    ext v w
    rfl
  left_inv φ := by
    apply Subtype.ext
    apply TensorProduct.ext'
    intro v w
    rfl
  right_inv f := by
    apply Representation.IntertwiningMap.ext
    ext v w
    rfl

/-- Evaluation of `invariantsDualTprodEquivIntertwiningMapDualRight` on `v : V` and `w : W`
recovers the evaluation of the invariant functional on `v ⊗ₜ[k] w`. -/
@[simp]
theorem invariantsDualTprodEquivIntertwiningMapDualRight_apply
    (π : Representation k G V) (ξ : Representation k G W)
    (φ : (π.tprod ξ).dual.invariants) (v : V) (w : W) :
    invariantsDualTprodEquivIntertwiningMapDualRight π ξ φ v w = φ.val (v ⊗ₜ[k] w) := by
  rfl

private def dualEquivOfRepEquiv {U₁ U₂ : Type*}
    [AddCommGroup U₁] [Module k U₁] [AddCommGroup U₂] [Module k U₂]
    {ρ₁ : Representation k G U₁} {ρ₂ : Representation k G U₂} (e : ρ₁.Equiv ρ₂) :
    ρ₂.dual.Equiv ρ₁.dual :=
  Representation.Equiv.mk e.toLinearEquiv.dualMap fun g ↦ by
    ext φ u
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.dualMap_apply,
      Representation.dual_apply, Module.Dual.transpose_apply]
    congr 1
    exact (e.toIntertwiningMap.isIntertwining ρ₁ ρ₂ g⁻¹ u).symm

/-- For finite-dimensional representations `π` and `ξ` over a field `k`, `π.dual` is equivalent to
`ξ` if and only if `π` is equivalent to `ξ.dual`. -/
theorem nonempty_equiv_dual_left_iff_dual_right [FiniteDimensional k V] [FiniteDimensional k W]
    (π : Representation k G V) (ξ : Representation k G W) :
    Nonempty (π.dual.Equiv ξ) ↔ Nonempty (π.Equiv ξ.dual) :=
  ⟨fun ⟨e⟩ ↦ ⟨(evalRepEquiv π).trans (dualEquivOfRepEquiv e).symm⟩,
   fun ⟨e⟩ ↦ ⟨((evalRepEquiv ξ).trans (dualEquivOfRepEquiv e)).symm⟩⟩

end Adjunctions

section Schur

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

private theorem isIrreducible_dual [FiniteDimensional k V] {π : Representation k G V}
    (hπ : π.IsIrreducible) : π.dual.IsIrreducible := by
  have : π.IsIrreducible := hπ
  have : Nontrivial V := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have hbot : (⊥ : Subrepresentation π) = ⊤ :=
      Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _)
    exact hπ.bot_ne_top hbot
  have : Nontrivial (Module.Dual k V) := (Module.nontrivial_dual_iff k).mpr ‹Nontrivial V›
  have hnt : Nontrivial (Subrepresentation π.dual) :=
    ⟨⟨⊥, ⊤, fun hbt ↦ bot_ne_top (congrArg Subrepresentation.toSubmodule hbt)⟩⟩
  refine @IsSimpleOrder.mk (Subrepresentation π.dual) _ _ hnt fun S ↦ ?_
  let T : Subrepresentation π :=
    { toSubmodule := S.toSubmodule.dualCoannihilator
      apply_mem_toSubmodule := fun g v hv ↦ (Submodule.mem_dualCoannihilator _).mpr fun φ hφ ↦ by
        have hφ' : π.dual g⁻¹ φ ∈ S.toSubmodule := S.apply_mem_toSubmodule g⁻¹ hφ
        have hzero := (Submodule.mem_dualCoannihilator _).mp hv (π.dual g⁻¹ φ) hφ'
        simpa only [Representation.dual_apply, Module.Dual.transpose_apply,
          LinearMap.comp_apply, inv_inv] using hzero }
  rcases hπ.eq_bot_or_eq_top T with hbot | htop
  · right
    apply Subrepresentation.toSubmodule_injective
    have hco : S.toSubmodule.dualCoannihilator = ⊥ := congrArg Subrepresentation.toSubmodule hbot
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S.toSubmodule), hco,
      Submodule.dualAnnihilator_bot]
    rfl
  · left
    apply Subrepresentation.toSubmodule_injective
    have hco : S.toSubmodule.dualCoannihilator = ⊤ := congrArg Subrepresentation.toSubmodule htop
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S.toSubmodule), hco,
      Submodule.dualAnnihilator_top]
    rfl

private def intertwiningMapPrecompEquiv {U₁ U₂ U₃ : Type*}
    [AddCommGroup U₁] [Module k U₁] [AddCommGroup U₂] [Module k U₂]
    [AddCommGroup U₃] [Module k U₃]
    {ρ₁ : Representation k G U₁} {ρ₂ : Representation k G U₂} {ρ₃ : Representation k G U₃}
    (e : ρ₁.Equiv ρ₂) :
    Representation.IntertwiningMap ρ₂ ρ₃ ≃ₗ[k] Representation.IntertwiningMap ρ₁ ρ₃ where
  toFun f := f.comp e.toIntertwiningMap
  invFun f := f.comp e.symm.toIntertwiningMap
  map_add' _ _ := by apply Representation.IntertwiningMap.ext; ext _; rfl
  map_smul' _ _ := by apply Representation.IntertwiningMap.ext; ext _; rfl
  left_inv f := by
    apply Representation.IntertwiningMap.ext
    ext u
    exact congrArg f (e.apply_symm_apply u)
  right_inv f := by
    apply Representation.IntertwiningMap.ext
    ext u
    exact congrArg f (e.symm_apply_apply u)

private def intertwiningMapPostcompEquiv {U₁ U₂ U₃ : Type*}
    [AddCommGroup U₁] [Module k U₁] [AddCommGroup U₂] [Module k U₂]
    [AddCommGroup U₃] [Module k U₃]
    {ρ₁ : Representation k G U₁} {ρ₂ : Representation k G U₂} {ρ₃ : Representation k G U₃}
    (e : ρ₂.Equiv ρ₃) :
    Representation.IntertwiningMap ρ₁ ρ₂ ≃ₗ[k] Representation.IntertwiningMap ρ₁ ρ₃ where
  toFun f := e.toIntertwiningMap.comp f
  invFun f := e.symm.toIntertwiningMap.comp f
  map_add' _ _ := by apply Representation.IntertwiningMap.ext; ext _; exact map_add e _ _
  map_smul' _ _ := by apply Representation.IntertwiningMap.ext; ext _; exact map_smul e _ _
  left_inv f := by
    apply Representation.IntertwiningMap.ext
    ext u
    exact e.symm_apply_apply (f u)
  right_inv f := by
    apply Representation.IntertwiningMap.ext
    ext u
    exact e.apply_symm_apply (f u)

/-- Over any field `k`, if `π` and `ξ` are finite-dimensional irreducible representations with
`π` not equivalent to `ξ.dual`, then `(π ⊗ ξ)^G` has dimension `0`. -/
theorem finrank_invariants_tprod_eq_zero_of_isEmpty [FiniteDimensional k V] [FiniteDimensional k W]
    {π : Representation k G V} {ξ : Representation k G W}
    (hπ : π.IsIrreducible) (hξ : ξ.IsIrreducible) (he : IsEmpty (π.Equiv ξ.dual)) :
    Module.finrank k (π.tprod ξ).invariants = 0 := by
  have : π.dual.IsIrreducible := isIrreducible_dual hπ
  have : ξ.IsIrreducible := hξ
  have : IsEmpty (π.dual.Equiv ξ) :=
    not_nonempty_iff.mp fun hne ↦
      (not_nonempty_iff.mpr he) ((nonempty_equiv_dual_left_iff_dual_right π ξ).mp hne)
  have : Subsingleton (Representation.IntertwiningMap π.dual ξ) := inferInstance
  rw [(invariantsTprodEquivIntertwiningMapDualLeft π ξ).finrank_eq]
  exact Module.finrank_zero_of_subsingleton

/-- Over an algebraically closed field `k`, if `π` and `ξ` are finite-dimensional with `ξ`
irreducible and `π` equivalent to `ξ.dual`, then `(π ⊗ ξ)^G` has dimension `1`. -/
theorem finrank_invariants_tprod_eq_one_of_nonempty [IsAlgClosed k]
    [FiniteDimensional k V] [FiniteDimensional k W]
    {π : Representation k G V} {ξ : Representation k G W}
    (hξ : ξ.IsIrreducible) (hne : Nonempty (π.Equiv ξ.dual)) :
    Module.finrank k (π.tprod ξ).invariants = 1 := by
  have : ξ.IsIrreducible := hξ
  obtain ⟨e⟩ := (nonempty_equiv_dual_left_iff_dual_right π ξ).mpr hne
  have eEquiv := (invariantsTprodEquivIntertwiningMapDualLeft π ξ).trans
    (intertwiningMapPrecompEquiv e.symm)
  rw [eEquiv.finrank_eq]
  exact Representation.IsIrreducible.finrank_intertwiningMap_self ξ

/-- Over an algebraically closed field `k`, for finite-dimensional irreducible representations `π`
and `ξ`, `(π ⊗ ξ)^G` is one-dimensional if and only if `π` is equivalent to `ξ.dual`. -/
theorem finrank_invariants_tprod_eq_one_iff [IsAlgClosed k]
    [FiniteDimensional k V] [FiniteDimensional k W]
    {π : Representation k G V} {ξ : Representation k G W}
    (hπ : π.IsIrreducible) (hξ : ξ.IsIrreducible) :
    Module.finrank k (π.tprod ξ).invariants = 1 ↔ Nonempty (π.Equiv ξ.dual) := by
  constructor
  · intro h1
    by_contra hne
    have h0 := finrank_invariants_tprod_eq_zero_of_isEmpty hπ hξ (not_nonempty_iff.mp hne)
    omega
  · exact finrank_invariants_tprod_eq_one_of_nonempty hξ

/-- Over an algebraically closed field `k`, for finite-dimensional irreducible representations `π`
and `ξ`, `Module.finrank k (π.tprod ξ).invariants` equals
`Module.finrank k (Representation.IntertwiningMap π ξ.dual)`. -/
theorem finrank_invariants_tprod_eq_finrank_intertwiningMap_dual_of_isIrreducible [IsAlgClosed k]
    [FiniteDimensional k V] [FiniteDimensional k W]
    {π : Representation k G V} {ξ : Representation k G W}
    (hπ : π.IsIrreducible) (hξ : ξ.IsIrreducible) :
    Module.finrank k (π.tprod ξ).invariants =
      Module.finrank k (Representation.IntertwiningMap π ξ.dual) := by
  have : π.IsIrreducible := hπ
  by_cases hne : Nonempty (π.Equiv ξ.dual)
  · obtain ⟨e⟩ := hne
    rw [finrank_invariants_tprod_eq_one_of_nonempty hξ ⟨e⟩,
      (intertwiningMapPostcompEquiv e.symm).finrank_eq]
    exact (Representation.IsIrreducible.finrank_intertwiningMap_self π).symm
  · have he : IsEmpty (π.Equiv ξ.dual) := not_nonempty_iff.mp hne
    have : ξ.dual.IsIrreducible := isIrreducible_dual hξ
    have : Subsingleton (Representation.IntertwiningMap π ξ.dual) := inferInstance
    rw [finrank_invariants_tprod_eq_zero_of_isEmpty hπ hξ he, Module.finrank_zero_of_subsingleton]

/-- Over an algebraically closed field `k`, for finite-dimensional irreducible representations `π`
and `ξ`, there is a `k`-linear isomorphism
`(π.tprod ξ).invariants ≃ₗ[k] Representation.IntertwiningMap π ξ.dual`. -/
noncomputable def invariantsTprodEquivIntertwiningMapDualOfIsIrreducible [IsAlgClosed k]
    [FiniteDimensional k V] [FiniteDimensional k W]
    {π : Representation k G V} {ξ : Representation k G W}
    (hπ : π.IsIrreducible) (hξ : ξ.IsIrreducible) :
    (π.tprod ξ).invariants ≃ₗ[k] Representation.IntertwiningMap π ξ.dual :=
  have : Module.Free k (Representation.IntertwiningMap π ξ.dual) :=
    Module.Free.of_divisionRing k (Representation.IntertwiningMap π ξ.dual)
  LinearEquiv.ofFinrankEq (R := k) (π.tprod ξ).invariants (Representation.IntertwiningMap π ξ.dual)
    (finrank_invariants_tprod_eq_finrank_intertwiningMap_dual_of_isIrreducible hπ hξ)

end Schur

section Maschke

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- For arbitrary finite-dimensional representations `π` and `ξ` of a group `G` whose order is
invertible in `k`, there is a `k`-linear isomorphism
`(π.tprod ξ).invariants ≃ₗ[k] Representation.IntertwiningMap π ξ.dual`. -/
noncomputable def invariantsTprodEquivIntertwiningMapDual [Invertible (Nat.card G : k)]
    [FiniteDimensional k V] [FiniteDimensional k W]
    (π : Representation k G V) (ξ : Representation k G W) :
    (π.tprod ξ).invariants ≃ₗ[k] Representation.IntertwiningMap π ξ.dual :=
  have : Module.Free k (Representation.IntertwiningMap π ξ.dual) :=
    Module.Free.of_divisionRing k (Representation.IntertwiningMap π ξ.dual)
  LinearEquiv.ofFinrankEq (R := k) (π.tprod ξ).invariants (Representation.IntertwiningMap π ξ.dual)
    (by
      rw [← (invariantsDualTprodEquivIntertwiningMapDualRight π ξ).finrank_eq]
      exact (TauCeti.Representation.finrank_invariants_dual (π.tprod ξ)).symm)

end Maschke

end PaperLib.Representation
