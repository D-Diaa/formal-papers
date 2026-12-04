/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hyperbolic Inertia Splitting for Symmetric Bilinear Forms

This module formalizes the radical, nullity, negative inertia (Morse) index, codimension-one
positive-definite inertia criterion, and Witt-type hyperbolic isotropic-extension theorem for
symmetric bilinear forms on arbitrary real vector spaces:

- **Radical, nullity, and negative inertia index** (`LinearMap.BilinForm.radicalOn`,
  `LinearMap.BilinForm.nullityOn`, `LinearMap.BilinForm.negInertiaIndexOn`, and variational
  monotonicity `LinearMap.BilinForm.negInertiaIndexOn_le_of_le`).
- **Codimension-one positive-definite inertia criterion**
  (`LinearMap.BilinForm.bddAbove_negDef_of_codim_one_posDef`,
  `LinearMap.BilinForm.negInertiaIndexOn_eq_one_of_codim_one_posDef`,
  `LinearMap.BilinForm.radicalOn_eq_bot_of_codim_one_posDef`,
  `LinearMap.BilinForm.nullityOn_eq_zero_of_codim_one_posDef`).
- **Hyperbolic isotropic-extension theorem**
  (`LinearMap.BilinForm.bddAbove_negDef_hyperbolic_extension`,
  `LinearMap.BilinForm.negInertiaIndexOn_hyperbolic_extension`,
  `LinearMap.BilinForm.radicalOnHyperbolicEquiv`,
  `LinearMap.BilinForm.radicalOnHyperbolicEquiv_apply_of_decomp`,
  `LinearMap.BilinForm.nullityOn_hyperbolic_extension`).
- **Concrete witnesses** (`LinearMap.BilinForm.hyperbolicPlaneBilin`,
  `LinearMap.BilinForm.posSemidefDegBilin`, and their inertia/nullity evaluations).

## Main declarations

* `LinearMap.BilinForm.radicalOn`: radical subspace `{ u ∈ U | ∀ v ∈ U, S u v = 0 }` of a
  bilinear form `S` restricted to a subspace `U`.
* `LinearMap.BilinForm.nullityOn`: nullity `Module.finrank ℝ (S.radicalOn U)`.
* `LinearMap.BilinForm.negInertiaIndexOn`: supremum of dimensions of finite-dimensional
  subspaces of `U` on which `S` is strictly negative definite.
* `LinearMap.BilinForm.negInertiaIndexOn_le_of_le`: variational monotonicity of the negative
  inertia index under diagonal comparison `S₁ u u ≤ S₂ u u`.
* `LinearMap.BilinForm.negInertiaIndexOn_eq_one_of_codim_one_posDef`,
  `LinearMap.BilinForm.radicalOn_eq_bot_of_codim_one_posDef`: codimension-one positive-definite
  inertia and nondegeneracy criteria.
* `LinearMap.BilinForm.negInertiaIndexOn_hyperbolic_extension`,
  `LinearMap.BilinForm.radicalOnHyperbolicEquiv`,
  `LinearMap.BilinForm.nullityOn_hyperbolic_extension`: exact index jump by `finrank J₀` and
  radical isomorphism under nondegenerate hyperbolic pairing between an isotropic subspace `J₀`
  and a complementary subspace `P`.
-/

public section

namespace LinearMap.BilinForm

section Definitions

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The radical of a bilinear form `S` restricted to a linear subspace `U`, consisting of all
`u ∈ U` that left-annihilate `U`. -/
@[expose] def radicalOn (S : LinearMap.BilinForm ℝ V) (U : Submodule ℝ V) : Submodule ℝ V where
  carrier := { u ∈ U | ∀ v ∈ U, S u v = 0 }
  add_mem' {u₁ u₂} hu₁ hu₂ :=
    ⟨U.add_mem hu₁.1 hu₂.1, fun v hv ↦ by
      rw [LinearMap.BilinForm.add_left, hu₁.2 v hv, hu₂.2 v hv, add_zero]⟩
  zero_mem' := ⟨U.zero_mem, fun v _ ↦ LinearMap.BilinForm.zero_left v⟩
  smul_mem' c {u} hu :=
    ⟨U.smul_mem c hu.1, fun v hv ↦ by
      rw [LinearMap.BilinForm.smul_left, hu.2 v hv, mul_zero]⟩

@[simp, grind =]
theorem mem_radicalOn_iff {S : LinearMap.BilinForm ℝ V} {U : Submodule ℝ V} {u : V} :
    u ∈ radicalOn S U ↔ u ∈ U ∧ ∀ v ∈ U, S u v = 0 :=
  Iff.rfl

/-- Carrier set characterization of `radicalOn`. -/
theorem radicalOn_def (S : LinearMap.BilinForm ℝ V) (U : Submodule ℝ V) :
    (radicalOn S U : Set V) = { u ∈ U | ∀ v ∈ U, S u v = 0 } :=
  rfl

/-- The radical of `S` on `U` is contained in `U`. -/
theorem radicalOn_le (S : LinearMap.BilinForm ℝ V) (U : Submodule ℝ V) :
    radicalOn S U ≤ U :=
  fun _ hu ↦ hu.1

/-- The nullity of a bilinear form `S` on a subspace `U`, defined as the real dimension of its
radical `radicalOn S U`. -/
@[expose] noncomputable def nullityOn (S : LinearMap.BilinForm ℝ V) (U : Submodule ℝ V) : ℕ :=
  Module.finrank ℝ (radicalOn S U)

/-- Unfolding identity for `nullityOn`. -/
theorem nullityOn_def (S : LinearMap.BilinForm ℝ V) (U : Submodule ℝ V) :
    nullityOn S U = Module.finrank ℝ (radicalOn S U) :=
  rfl

/-- The negative inertia (Morse) index of a bilinear form `S` on a subspace `U`, defined as the
supremum of dimensions of finite-dimensional subspaces of `U` on which `S` is strictly negative
definite. -/
@[expose] noncomputable def negInertiaIndexOn (S : LinearMap.BilinForm ℝ V) (U : Submodule ℝ V) :
    ℕ :=
  sSup { d : ℕ | ∃ W : Submodule ℝ V, W ≤ U ∧ FiniteDimensional ℝ W ∧
    Module.finrank ℝ W = d ∧ ∀ u ∈ W, u ≠ 0 → S u u < 0 }

/-- Unfolding identity for `negInertiaIndexOn`. -/
theorem negInertiaIndexOn_def (S : LinearMap.BilinForm ℝ V) (U : Submodule ℝ V) :
    negInertiaIndexOn S U =
      sSup { d : ℕ | ∃ W : Submodule ℝ V, W ≤ U ∧ FiniteDimensional ℝ W ∧
        Module.finrank ℝ W = d ∧ ∀ u ∈ W, u ≠ 0 → S u u < 0 } :=
  rfl

private lemma zero_mem_negDefDims (S : LinearMap.BilinForm ℝ V) (U : Submodule ℝ V) :
    0 ∈ { d : ℕ | ∃ W : Submodule ℝ V, W ≤ U ∧ FiniteDimensional ℝ W ∧
      Module.finrank ℝ W = d ∧ ∀ u ∈ W, u ≠ 0 → S u u < 0 } :=
  ⟨⊥, bot_le, inferInstance, finrank_bot ℝ V,
    fun _ hu hne ↦ absurd ((Submodule.mem_bot ℝ).mp hu) hne⟩

/-- Uniform upper bound on negative-definite subspace dimensions yields boundedness above of the
dimension set defining `negInertiaIndexOn`. -/
theorem bddAbove_negDef_of_le {S : LinearMap.BilinForm ℝ V} {U : Submodule ℝ V} {n : ℕ}
    (h : ∀ W : Submodule ℝ V, W ≤ U → FiniteDimensional ℝ W →
      (∀ u ∈ W, u ≠ 0 → S u u < 0) → Module.finrank ℝ W ≤ n) :
    BddAbove { d : ℕ | ∃ W : Submodule ℝ V, W ≤ U ∧ FiniteDimensional ℝ W ∧
      Module.finrank ℝ W = d ∧ ∀ u ∈ W, u ≠ 0 → S u u < 0 } := by
  refine ⟨n, ?_⟩
  rintro d ⟨W, hWU, hWfin, rfl, hWneg⟩
  exact h W hWU hWfin hWneg

/-- Uniform upper bound on negative-definite subspace dimensions bounds `negInertiaIndexOn`. -/
theorem negInertiaIndexOn_le_of_bddAbove {S : LinearMap.BilinForm ℝ V} {U : Submodule ℝ V}
    {n : ℕ}
    (h : ∀ W : Submodule ℝ V, W ≤ U → FiniteDimensional ℝ W →
      (∀ u ∈ W, u ≠ 0 → S u u < 0) → Module.finrank ℝ W ≤ n) :
    negInertiaIndexOn S U ≤ n := by
  rw [negInertiaIndexOn_def]
  exact csSup_le ⟨0, zero_mem_negDefDims S U⟩
    (by rintro d ⟨W, hWU, hWfin, rfl, hWneg⟩; exact h W hWU hWfin hWneg)

/-- Any finite-dimensional subspace of `U` on which `S` is strictly negative definite has
dimension at most `negInertiaIndexOn S U` when the dimension set is bounded above. -/
theorem le_negInertiaIndexOn_of_negDef {S : LinearMap.BilinForm ℝ V} {U W : Submodule ℝ V}
    (hbdd : BddAbove { d : ℕ | ∃ W' : Submodule ℝ V, W' ≤ U ∧ FiniteDimensional ℝ W' ∧
      Module.finrank ℝ W' = d ∧ ∀ u ∈ W', u ≠ 0 → S u u < 0 })
    (hWU : W ≤ U) (hWfin : FiniteDimensional ℝ W)
    (hWneg : ∀ u ∈ W, u ≠ 0 → S u u < 0) :
    Module.finrank ℝ W ≤ negInertiaIndexOn S U := by
  rw [negInertiaIndexOn_def]
  exact le_csSup hbdd ⟨W, hWU, hWfin, rfl, hWneg⟩

/-- Existence of a finite-dimensional subspace of `U` achieving `negInertiaIndexOn S U` on
which `S` is strictly negative definite, whenever the dimension set is bounded above. -/
theorem exists_negDef_subspace_eq_negInertiaIndexOn {S : LinearMap.BilinForm ℝ V}
    {U : Submodule ℝ V}
    (hbdd : BddAbove { d : ℕ | ∃ W : Submodule ℝ V, W ≤ U ∧ FiniteDimensional ℝ W ∧
      Module.finrank ℝ W = d ∧ ∀ u ∈ W, u ≠ 0 → S u u < 0 }) :
    ∃ W : Submodule ℝ V, W ≤ U ∧ FiniteDimensional ℝ W ∧
      Module.finrank ℝ W = negInertiaIndexOn S U ∧ ∀ u ∈ W, u ≠ 0 → S u u < 0 :=
  Nat.sSup_mem ⟨0, zero_mem_negDefDims S U⟩ hbdd

/-- Variational monotonicity of the negative inertia index: if `S₁ u u ≤ S₂ u u` for all `u ∈ U`
and `S₁` has bounded negative-definite subspace dimensions on `U`, then
`negInertiaIndexOn S₂ U ≤ negInertiaIndexOn S₁ U`. -/
theorem negInertiaIndexOn_le_of_le {S₁ S₂ : LinearMap.BilinForm ℝ V}
    {U : Submodule ℝ V} (hle : ∀ u ∈ U, S₁ u u ≤ S₂ u u)
    (hbdd : BddAbove { d : ℕ | ∃ W : Submodule ℝ V, W ≤ U ∧ FiniteDimensional ℝ W ∧
      Module.finrank ℝ W = d ∧ ∀ u ∈ W, u ≠ 0 → S₁ u u < 0 }) :
    negInertiaIndexOn S₂ U ≤ negInertiaIndexOn S₁ U := by
  apply negInertiaIndexOn_le_of_bddAbove
  intro W hWU hWfin hWneg2
  refine le_negInertiaIndexOn_of_negDef hbdd hWU hWfin fun u hu hne ↦ ?_
  linarith [hWneg2 u hu hne, hle u (hWU hu)]

end Definitions

section CodimOnePosDef

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma finrank_le_one_of_codim_one_posDef {S : LinearMap.BilinForm ℝ V}
    {H : Submodule ℝ V} {e : V}
    (hH : ∀ h ∈ H, h ≠ 0 → 0 < S h h)
    (hspan : ⊤ = H ⊔ Submodule.span ℝ {e})
    {W : Submodule ℝ V} (_hWfin : FiniteDimensional ℝ W)
    (hWneg : ∀ u ∈ W, u ≠ 0 → S u u < 0) :
    Module.finrank ℝ W ≤ 1 := by
  have hdisj : Disjoint W H := by
    rw [Submodule.disjoint_def]
    intro u huW huH
    by_contra hne
    linarith [hWneg u huW hne, hH u huH hne]
  let f : W →ₗ[ℝ] V ⧸ H := H.mkQ.comp W.subtype
  have hker : LinearMap.ker f = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨u, huW⟩ hu
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hu
    ext
    exact Submodule.disjoint_def.mp hdisj u huW hu
  have hq_span : (⊤ : Submodule ℝ (V ⧸ H)) = Submodule.span ℝ {H.mkQ e} := by
    refine le_antisymm ?_ le_top
    rintro q -
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective H q
    have hv : v ∈ H ⊔ Submodule.span ℝ {e} := hspan ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at hv
    obtain ⟨h, hh, y, hy, rfl⟩ := hv
    rw [Submodule.mem_span_singleton] at hy
    obtain ⟨c, rfl⟩ := hy
    have hh0 : H.mkQ h = 0 := (Submodule.Quotient.mk_eq_zero H).mpr hh
    rw [map_add, hh0, zero_add, map_smul, Submodule.mem_span_singleton]
    exact ⟨c, rfl⟩
  have hsp : FiniteDimensional ℝ (Submodule.span ℝ ({H.mkQ e} : Set (V ⧸ H))) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)
  have hfin_q : FiniteDimensional ℝ (V ⧸ H) :=
    Module.Finite.equiv (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq _ _ hq_span)).symm
  have hq_le : Module.finrank ℝ (V ⧸ H) ≤ 1 := by
    rw [← finrank_top ℝ (V ⧸ H), hq_span]
    rcases eq_or_ne (H.mkQ e) 0 with h0 | hne
    · rw [h0, Submodule.span_zero_singleton, finrank_bot]
      exact zero_le_one
    · exact (finrank_span_singleton hne).le
  exact le_trans (LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hker)) hq_le

/-- If `S` is strictly positive definite on a subspace `H` and `⊤ = H ⊔ ℝ ∙ e` with `S e e < 0`,
then the dimensions of negative-definite subspaces of `V` are bounded above by `1`. -/
theorem bddAbove_negDef_of_codim_one_posDef {S : LinearMap.BilinForm ℝ V}
    {H : Submodule ℝ V} {e : V}
    (hH : ∀ h ∈ H, h ≠ 0 → 0 < S h h)
    (hspan : ⊤ = H ⊔ Submodule.span ℝ {e})
    (he : S e e < 0) :
    BddAbove { d : ℕ | ∃ W : Submodule ℝ V, W ≤ ⊤ ∧ FiniteDimensional ℝ W ∧
      Module.finrank ℝ W = d ∧ ∀ u ∈ W, u ≠ 0 → S u u < 0 } := by
  have _ := he
  exact bddAbove_negDef_of_le fun W _ hWfin hWneg ↦
    finrank_le_one_of_codim_one_posDef hH hspan hWfin hWneg

/-- Codimension-one positive-definite inertia criterion: if `S` is strictly positive definite on
`H` and `⊤ = H ⊔ ℝ ∙ e` with `S e e < 0`, then `negInertiaIndexOn S ⊤ = 1`. -/
theorem negInertiaIndexOn_eq_one_of_codim_one_posDef {S : LinearMap.BilinForm ℝ V}
    {H : Submodule ℝ V} {e : V}
    (hH : ∀ h ∈ H, h ≠ 0 → 0 < S h h)
    (hspan : ⊤ = H ⊔ Submodule.span ℝ {e})
    (he : S e e < 0) :
    negInertiaIndexOn S ⊤ = 1 := by
  have he_ne : e ≠ 0 := by
    rintro rfl
    rw [LinearMap.BilinForm.zero_left] at he
    exact lt_irrefl 0 he
  have hle : negInertiaIndexOn S ⊤ ≤ 1 :=
    negInertiaIndexOn_le_of_bddAbove fun W _ hWfin hWneg ↦
      finrank_le_one_of_codim_one_posDef hH hspan hWfin hWneg
  have hge : 1 ≤ negInertiaIndexOn S ⊤ := by
    rw [← finrank_span_singleton (K := ℝ) he_ne]
    refine le_negInertiaIndexOn_of_negDef
      (bddAbove_negDef_of_codim_one_posDef hH hspan he) le_top inferInstance ?_
    intro u hu hne
    rw [Submodule.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    have hc : c ≠ 0 := fun hc0 ↦ hne (by simp [hc0])
    rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
    have hsq : 0 < c * c := mul_self_pos.mpr hc
    nlinarith
  exact le_antisymm hle hge

/-- If a symmetric bilinear form `S` is strictly positive definite on `H`, `⊤ = H ⊔ ℝ ∙ e₀`,
`S e₀ h = 0` for all `h ∈ H`, and `S e₀ e₀ < 0`, then `S` has trivial radical on `V`. -/
theorem radicalOn_eq_bot_of_codim_one_posDef {S : LinearMap.BilinForm ℝ V}
    (hS : S.IsSymm) {H : Submodule ℝ V} {e₀ : V}
    (hH : ∀ h ∈ H, h ≠ 0 → 0 < S h h)
    (hspan : ⊤ = H ⊔ Submodule.span ℝ {e₀})
    (horth : ∀ h ∈ H, S e₀ h = 0)
    (he₀ : S e₀ e₀ < 0) :
    radicalOn S ⊤ = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [mem_radicalOn_iff] at hv
  have hv_mem : v ∈ H ⊔ Submodule.span ℝ {e₀} := hspan ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at hv_mem
  obtain ⟨h, hh, y, hy, rfl⟩ := hv_mem
  rw [Submodule.mem_span_singleton] at hy
  obtain ⟨c, rfl⟩ := hy
  have hh0 : h = 0 := by
    by_contra hne
    have h1 := hv.2 h Submodule.mem_top
    rw [LinearMap.BilinForm.add_left, LinearMap.BilinForm.smul_left, horth h hh,
      mul_zero, add_zero] at h1
    linarith [hH h hh hne]
  have hc0 : c = 0 := by
    have h2 := hv.2 e₀ Submodule.mem_top
    rw [hh0, zero_add, LinearMap.BilinForm.smul_left] at h2
    rcases mul_eq_zero.mp h2 with hc | hse
    · exact hc
    · linarith
  have _ := hS
  simp [hh0, hc0]

/-- Under the hypotheses of `radicalOn_eq_bot_of_codim_one_posDef`, `nullityOn S ⊤ = 0`. -/
theorem nullityOn_eq_zero_of_codim_one_posDef {S : LinearMap.BilinForm ℝ V}
    (hS : S.IsSymm) {H : Submodule ℝ V} {e₀ : V}
    (hH : ∀ h ∈ H, h ≠ 0 → 0 < S h h)
    (hspan : ⊤ = H ⊔ Submodule.span ℝ {e₀})
    (horth : ∀ h ∈ H, S e₀ h = 0)
    (he₀ : S e₀ e₀ < 0) :
    nullityOn S ⊤ = 0 := by
  rw [nullityOn_def,
    radicalOn_eq_bot_of_codim_one_posDef hS hH hspan horth he₀, finrank_bot]

end CodimOnePosDef

section HyperbolicExtension

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-! ### Private Helpers for Orthogonal Sums, Riesz Projections, and Nondegenerate Pairings -/

private lemma negDef_sup_of_orth {S : LinearMap.BilinForm ℝ V} (hS : S.IsSymm)
    {A B : Submodule ℝ V}
    (horth : ∀ a ∈ A, ∀ b ∈ B, S a b = 0)
    (hA : ∀ a ∈ A, a ≠ 0 → S a a < 0)
    (hB : ∀ b ∈ B, b ≠ 0 → S b b < 0) :
    Disjoint A B ∧ ∀ x ∈ A ⊔ B, x ≠ 0 → S x x < 0 := by
  have hdisj : Disjoint A B := by
    rw [Submodule.disjoint_def]
    intro x hxA hxB
    by_contra hne
    linarith [hA x hxA hne, horth x hxA x hxB]
  refine ⟨hdisj, ?_⟩
  intro x hx hne
  rw [Submodule.mem_sup] at hx
  obtain ⟨a, haA, b, hbB, rfl⟩ := hx
  have hbilin : S (a + b) (a + b) = S a a + S b b := by
    rw [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
      LinearMap.BilinForm.add_right, horth a haA b hbB, hS.eq b a, horth a haA b hbB]
    ring
  rw [hbilin]
  by_cases ha0 : a = 0
  · subst ha0
    rw [LinearMap.BilinForm.zero_left, zero_add]
    exact hB b hbB (by simpa using hne)
  · by_cases hb0 : b = 0
    · subst hb0
      rw [LinearMap.BilinForm.zero_left, add_zero]
      exact hA a haA ha0
    · linarith [hA a haA ha0, hB b hbB hb0]

private lemma exists_negDef_sup_maximal {S : LinearMap.BilinForm ℝ V} (hS : S.IsSymm)
    {W₀ U_ext : Submodule ℝ V}
    (horth : ∀ w ∈ W₀, ∀ u ∈ U_ext, S w u = 0)
    (hbdd_W₀ : BddAbove { d : ℕ | ∃ W : Submodule ℝ V, W ≤ W₀ ∧ FiniteDimensional ℝ W ∧
      Module.finrank ℝ W = d ∧ ∀ u ∈ W, u ≠ 0 → S u u < 0 })
    (hbdd_U : BddAbove { d : ℕ | ∃ W : Submodule ℝ V, W ≤ U_ext ∧ FiniteDimensional ℝ W ∧
      Module.finrank ℝ W = d ∧ ∀ u ∈ W, u ≠ 0 → S u u < 0 }) :
    ∃ N : Submodule ℝ V, N ≤ W₀ ⊔ U_ext ∧ FiniteDimensional ℝ N ∧
      Module.finrank ℝ N = negInertiaIndexOn S W₀ + negInertiaIndexOn S U_ext ∧
      ∀ n ∈ N, n ≠ 0 → S n n < 0 := by
  obtain ⟨N₀, hN₀_le, hN₀_fin, hN₀_dim, hN₀_neg⟩ :=
    exists_negDef_subspace_eq_negInertiaIndexOn hbdd_W₀
  obtain ⟨N₁, hN₁_le, hN₁_fin, hN₁_dim, hN₁_neg⟩ :=
    exists_negDef_subspace_eq_negInertiaIndexOn hbdd_U
  obtain ⟨hdisj, hneg⟩ := negDef_sup_of_orth hS
    (fun a ha b hb ↦ horth a (hN₀_le ha) b (hN₁_le hb)) hN₀_neg hN₁_neg
  refine ⟨N₀ ⊔ N₁, sup_le (le_trans hN₀_le le_sup_left) (le_trans hN₁_le le_sup_right),
    Submodule.finiteDimensional_sup N₀ N₁, ?_, hneg⟩
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq N₀ N₁
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, hN₀_dim, hN₁_dim] at hsum
  exact hsum

private noncomputable def bilinRestrictMap (S : LinearMap.BilinForm ℝ V)
    (A B : Submodule ℝ V) : A →ₗ[ℝ] Module.Dual ℝ B where
  toFun a :=
    { toFun := fun b ↦ S a.1 b.1
      map_add' := fun b₁ b₂ ↦ LinearMap.BilinForm.add_right a.1 b₁.1 b₂.1
      map_smul' := fun c b ↦ by simp }
  map_add' a₁ a₂ := by
    ext b
    exact LinearMap.BilinForm.add_left a₁.1 a₂.1 b.1
  map_smul' c a := by
    ext b
    simp

private noncomputable def negDefSubmoduleEquiv {S : LinearMap.BilinForm ℝ V}
    (N : Submodule ℝ V) [FiniteDimensional ℝ N]
    (hN : ∀ n ∈ N, n ≠ 0 → S n n < 0) :
    N ≃ₗ[ℝ] Module.Dual ℝ N := by
  have hinj : Function.Injective (bilinRestrictMap S N N) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨n, hn⟩ hker
    rw [LinearMap.mem_ker] at hker
    have hnn : S n n = 0 := congr_arg (fun φ : Module.Dual ℝ N ↦ φ ⟨n, hn⟩) hker
    ext
    by_contra hne
    linarith [hN n hn hne]
  exact LinearEquiv.ofBijective (bilinRestrictMap S N N)
    ⟨hinj, LinearMap.range_eq_top.mp
      ((LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank
        Subspace.dual_finrank_eq.symm).mp (LinearMap.ker_eq_bot.mpr hinj))⟩

private noncomputable def orthProjNegDef {S : LinearMap.BilinForm ℝ V}
    (N : Submodule ℝ V) [FiniteDimensional ℝ N]
    (hN : ∀ n ∈ N, n ≠ 0 → S n n < 0) :
    V →ₗ[ℝ] N where
  toFun v := (negDefSubmoduleEquiv N hN).symm
    { toFun := fun n ↦ S n.1 v
      map_add' := fun n₁ n₂ ↦ LinearMap.BilinForm.add_left n₁.1 n₂.1 v
      map_smul' := fun c n ↦ by simp }
  map_add' v₁ v₂ := by
    rw [← map_add]
    congr 1
    ext n
    exact LinearMap.BilinForm.add_right n.1 v₁ v₂
  map_smul' c v := by
    rw [← map_smul]
    congr 1
    ext n
    simp

private lemma orthProjNegDef_spec {S : LinearMap.BilinForm ℝ V} (hS : S.IsSymm)
    (N : Submodule ℝ V) [FiniteDimensional ℝ N]
    (hN : ∀ n ∈ N, n ≠ 0 → S n n < 0) (v : V) (n : N) :
    S n.1 (orthProjNegDef N hN v).1 = S n.1 v := by
  let φ : Module.Dual ℝ N :=
    { toFun := fun m ↦ S m.1 v
      map_add' := fun m₁ m₂ ↦ LinearMap.BilinForm.add_left m₁.1 m₂.1 v
      map_smul' := fun c m ↦ by simp }
  rw [hS.eq]
  change ((negDefSubmoduleEquiv N hN) ((negDefSubmoduleEquiv N hN).symm φ)) n = φ n
  exact congr_arg (fun ψ : Module.Dual ℝ N ↦ ψ n)
    ((negDefSubmoduleEquiv N hN).apply_symm_apply φ)

private lemma finrank_sup_span_negDef {S : LinearMap.BilinForm ℝ V} (hS : S.IsSymm)
    {N : Submodule ℝ V} [FiniteDimensional ℝ N]
    (hN : ∀ n ∈ N, n ≠ 0 → S n n < 0) {v : V}
    (hv_orth : ∀ n ∈ N, S n v = 0) (hv_neg : S v v < 0) :
    FiniteDimensional ℝ (N ⊔ Submodule.span ℝ {v} : Submodule ℝ V) ∧
      Module.finrank ℝ (N ⊔ Submodule.span ℝ {v} : Submodule ℝ V) = Module.finrank ℝ N + 1 ∧
      ∀ x ∈ N ⊔ Submodule.span ℝ {v}, x ≠ 0 → S x x < 0 := by
  have hv_ne : v ≠ 0 := by
    rintro rfl
    rw [LinearMap.BilinForm.zero_left] at hv_neg
    exact lt_irrefl 0 hv_neg
  have hspan_neg : ∀ y ∈ Submodule.span ℝ ({v} : Set V), y ≠ 0 → S y y < 0 := by
    intro y hy hne
    rw [Submodule.mem_span_singleton] at hy
    obtain ⟨c, rfl⟩ := hy
    have hc : c ≠ 0 := fun hc0 ↦ hne (by simp [hc0])
    rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
    have hsq : 0 < c * c := mul_self_pos.mpr hc
    nlinarith
  have horth_span : ∀ n ∈ N, ∀ y ∈ Submodule.span ℝ ({v} : Set V), S n y = 0 := by
    intro n hn y hy
    rw [Submodule.mem_span_singleton] at hy
    obtain ⟨c, rfl⟩ := hy
    rw [LinearMap.BilinForm.smul_right, hv_orth n hn, mul_zero]
  obtain ⟨hdisj, hneg⟩ := negDef_sup_of_orth hS horth_span hN hspan_neg
  refine ⟨Submodule.finiteDimensional_sup N (Submodule.span ℝ {v}), ?_, hneg⟩
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq N (Submodule.span ℝ {v})
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, finrank_span_singleton hv_ne] at hsum
  exact hsum

private lemma finrank_le_add_of_le_sup_orth {S : LinearMap.BilinForm ℝ V} (hS : S.IsSymm)
    {W₀ U_ext : Submodule ℝ V}
    (horth : ∀ w ∈ W₀, ∀ u ∈ U_ext, S w u = 0)
    (hbdd_W₀ : BddAbove { d : ℕ | ∃ W : Submodule ℝ V, W ≤ W₀ ∧ FiniteDimensional ℝ W ∧
      Module.finrank ℝ W = d ∧ ∀ u ∈ W, u ≠ 0 → S u u < 0 })
    (hbdd_U : BddAbove { d : ℕ | ∃ W : Submodule ℝ V, W ≤ U_ext ∧ FiniteDimensional ℝ W ∧
      Module.finrank ℝ W = d ∧ ∀ u ∈ W, u ≠ 0 → S u u < 0 })
    {Y : Submodule ℝ V} (hYle : Y ≤ W₀ ⊔ U_ext)
    (hYneg : ∀ y ∈ Y, y ≠ 0 → S y y < 0) :
    Module.finrank ℝ Y ≤ negInertiaIndexOn S W₀ + negInertiaIndexOn S U_ext := by
  obtain ⟨N₀, hN₀_le, hN₀_fin, hN₀_dim, hN₀_neg⟩ :=
    exists_negDef_subspace_eq_negInertiaIndexOn hbdd_W₀
  obtain ⟨N₁, hN₁_le, hN₁_fin, hN₁_dim, hN₁_neg⟩ :=
    exists_negDef_subspace_eq_negInertiaIndexOn hbdd_U
  obtain ⟨hN_disj, hN_neg⟩ := negDef_sup_of_orth hS
    (fun a ha b hb ↦ horth a (hN₀_le ha) b (hN₁_le hb)) hN₀_neg hN₁_neg
  let N : Submodule ℝ V := N₀ ⊔ N₁
  have hN_fin : FiniteDimensional ℝ N := Submodule.finiteDimensional_sup N₀ N₁
  have hN_dim : Module.finrank ℝ N = negInertiaIndexOn S W₀ + negInertiaIndexOn S U_ext := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq N₀ N₁
    rw [disjoint_iff.mp hN_disj, finrank_bot, add_zero, hN₀_dim, hN₁_dim] at hsum
    exact hsum
  let q : Y →ₗ[ℝ] N := (orthProjNegDef N hN_neg).comp Y.subtype
  have hq_inj : Function.Injective q := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨y, hyY⟩ hyq
    rw [LinearMap.mem_ker] at hyq
    have horth_N : ∀ n ∈ N, S n y = 0 := fun n hn ↦ by
      have hspec := orthProjNegDef_spec hS N hN_neg y ⟨n, hn⟩
      have h0 : (orthProjNegDef N hN_neg y).1 = 0 := congr_arg Subtype.val hyq
      rw [h0, LinearMap.BilinForm.zero_right] at hspec
      exact hspec.symm
    have hyWU : y ∈ W₀ ⊔ U_ext := hYle hyY
    rw [Submodule.mem_sup] at hyWU
    obtain ⟨w, hwW, u, huU, rfl⟩ := hyWU
    have hw_orth : ∀ n₀ ∈ N₀, S n₀ w = 0 := fun n₀ hn₀ ↦ by
      have h1 := horth_N n₀ (Submodule.mem_sup_left hn₀)
      rw [LinearMap.BilinForm.add_right, horth n₀ (hN₀_le hn₀) u huU, add_zero] at h1
      exact h1
    have hu_orth : ∀ n₁ ∈ N₁, S n₁ u = 0 := fun n₁ hn₁ ↦ by
      have h1 := horth_N n₁ (Submodule.mem_sup_right hn₁)
      rw [LinearMap.BilinForm.add_right, hS.eq n₁ w, horth w hwW n₁ (hN₁_le hn₁),
        zero_add] at h1
      exact h1
    have hw_nonneg : 0 ≤ S w w := by
      by_contra hlt
      push Not at hlt
      obtain ⟨hfin', hdim', hneg'⟩ := finrank_sup_span_negDef hS hN₀_neg hw_orth hlt
      have hle' := le_negInertiaIndexOn_of_negDef hbdd_W₀
        (sup_le hN₀_le ((Submodule.span_singleton_le_iff_mem w W₀).mpr hwW)) hfin' hneg'
      omega
    have hu_nonneg : 0 ≤ S u u := by
      by_contra hlt
      push Not at hlt
      obtain ⟨hfin', hdim', hneg'⟩ := finrank_sup_span_negDef hS hN₁_neg hu_orth hlt
      have hle' := le_negInertiaIndexOn_of_negDef hbdd_U
        (sup_le hN₁_le ((Submodule.span_singleton_le_iff_mem u U_ext).mpr huU)) hfin' hneg'
      omega
    have hsum_nonneg : 0 ≤ S (w + u) (w + u) := by
      rw [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
        LinearMap.BilinForm.add_right, horth w hwW u huU, hS.eq u w, horth w hwW u huU]
      linarith
    ext
    by_contra hne
    linarith [hYneg (w + u) hyY hne]
  rw [← hN_dim]
  exact LinearMap.finrank_le_finrank_of_injective hq_inj

private noncomputable def pairingLeftEquiv (S : LinearMap.BilinForm ℝ V)
    {J₀ P : Submodule ℝ V} [FiniteDimensional ℝ J₀] [FiniteDimensional ℝ P]
    (hdim : Module.finrank ℝ P = Module.finrank ℝ J₀)
    (hnondeg : ∀ z ∈ J₀, z ≠ 0 → ∃ p ∈ P, S z p ≠ 0) :
    J₀ ≃ₗ[ℝ] Module.Dual ℝ P := by
  have hfin_eq : Module.finrank ℝ J₀ = Module.finrank ℝ (Module.Dual ℝ P) := by
    rw [Subspace.dual_finrank_eq, hdim]
  have hinj : Function.Injective (bilinRestrictMap S J₀ P) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨z, hzJ⟩ hker
    rw [LinearMap.mem_ker] at hker
    ext
    by_contra hne
    obtain ⟨p, hpP, hsp⟩ := hnondeg z hzJ hne
    exact hsp (congr_arg (fun φ : Module.Dual ℝ P ↦ φ ⟨p, hpP⟩) hker)
  exact LinearEquiv.ofBijective (bilinRestrictMap S J₀ P)
    ⟨hinj, LinearMap.range_eq_top.mp
      ((LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank hfin_eq).mp
        (LinearMap.ker_eq_bot.mpr hinj))⟩

private lemma eq_zero_of_forall_dual_eq_zero {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] (x : M) (h : ∀ φ : Module.Dual ℝ M, φ x = 0) : x = 0 := by
  by_contra hx
  let b := Module.finBasis ℝ M
  have hex : ∃ i, b.coord i x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (b.ext_elem fun i ↦ by simpa [Module.Basis.coord_apply] using hall i)
  obtain ⟨i, hi⟩ := hex
  exact hi (h (b.coord i))

private noncomputable def pairingRightEquiv (S : LinearMap.BilinForm ℝ V)
    {J₀ P : Submodule ℝ V} [FiniteDimensional ℝ J₀] [FiniteDimensional ℝ P]
    (hdim : Module.finrank ℝ P = Module.finrank ℝ J₀)
    (hnondeg : ∀ z ∈ J₀, z ≠ 0 → ∃ p ∈ P, S z p ≠ 0) :
    P ≃ₗ[ℝ] Module.Dual ℝ J₀ := by
  let f : P →ₗ[ℝ] Module.Dual ℝ J₀ :=
    { toFun := fun p ↦
        { toFun := fun z ↦ S z.1 p.1
          map_add' := fun z₁ z₂ ↦ LinearMap.BilinForm.add_left z₁.1 z₂.1 p.1
          map_smul' := fun c z ↦ by simp }
      map_add' := fun p₁ p₂ ↦ by ext z; exact LinearMap.BilinForm.add_right z.1 p₁.1 p₂.1
      map_smul' := fun c p ↦ by ext z; simp }
  have hfin_eq : Module.finrank ℝ P = Module.finrank ℝ (Module.Dual ℝ J₀) := by
    rw [Subspace.dual_finrank_eq, hdim]
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨p, hpP⟩ hker
    rw [LinearMap.mem_ker] at hker
    let hleft := pairingLeftEquiv S hdim hnondeg
    refine eq_zero_of_forall_dual_eq_zero (⟨p, hpP⟩ : P) fun φ ↦ ?_
    obtain ⟨z, rfl⟩ := hleft.surjective φ
    change S z.1 p = 0
    exact congr_arg (fun ψ : Module.Dual ℝ J₀ ↦ ψ z) hker
  exact LinearEquiv.ofBijective f
    ⟨hinj, LinearMap.range_eq_top.mp
      ((LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank hfin_eq).mp
        (LinearMap.ker_eq_bot.mpr hinj))⟩

/-! ### Upper and Lower Index Bounds for `\label{thm:fbms-hyperbolic-extension}` -/

private lemma projectionOnto_add_symm {M : Type*} [AddCommGroup M] [Module ℝ M]
    {P Q : Submodule ℝ M} (h : IsCompl P Q) (v : M) :
    (P.projectionOnto Q h v : M) + (Q.projectionOnto P h.symm v : M) = v := by
  have hv : v ∈ P ⊔ Q := codisjoint_iff.mp h.codisjoint ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at hv
  obtain ⟨p, hp, q, hq, rfl⟩ := hv
  have h1 : P.projectionOnto Q h (p + q) = ⟨p, hp⟩ := by
    rw [map_add, Submodule.projectionOnto_apply_left h ⟨p, hp⟩,
      Submodule.projectionOnto_apply_right h ⟨q, hq⟩, add_zero]
  have h2 : Q.projectionOnto P h.symm (p + q) = ⟨q, hq⟩ := by
    rw [map_add, Submodule.projectionOnto_apply_right h.symm ⟨p, hp⟩,
      Submodule.projectionOnto_apply_left h.symm ⟨q, hq⟩, zero_add]
  rw [h1, h2]

private lemma hyperbolic_extension_upper_bound {S : LinearMap.BilinForm ℝ V} (hS : S.IsSymm)
    {W₀ U_ext J₀ P : Submodule ℝ V}
    (hspan : ⊤ = W₀ ⊔ U_ext ⊔ J₀ ⊔ P)
    (hdisjP : Disjoint (W₀ ⊔ U_ext ⊔ J₀) P)
    (horth : ∀ w ∈ W₀, ∀ u ∈ U_ext, S w u = 0)
    (_hJ₀_fin : FiniteDimensional ℝ J₀)
    (hJ₀_orth : ∀ z ∈ J₀, ∀ x ∈ W₀ ⊔ U_ext ⊔ J₀, S z x = 0)
    (hP_fin : FiniteDimensional ℝ P)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ J₀)
    (hbdd_W₀ : BddAbove { d : ℕ | ∃ W : Submodule ℝ V, W ≤ W₀ ∧ FiniteDimensional ℝ W ∧
      Module.finrank ℝ W = d ∧ ∀ u ∈ W, u ≠ 0 → S u u < 0 })
    (hbdd_U : BddAbove { d : ℕ | ∃ W : Submodule ℝ V, W ≤ U_ext ∧ FiniteDimensional ℝ W ∧
      Module.finrank ℝ W = d ∧ ∀ u ∈ W, u ≠ 0 → S u u < 0 })
    {W : Submodule ℝ V} (hWfin : FiniteDimensional ℝ W)
    (hWneg : ∀ u ∈ W, u ≠ 0 → S u u < 0) :
    Module.finrank ℝ W ≤
      negInertiaIndexOn S W₀ + negInertiaIndexOn S U_ext + Module.finrank ℝ J₀ := by
  let A : Submodule ℝ V := W₀ ⊔ U_ext
  let M : Submodule ℝ V := A ⊔ J₀
  let W' : Submodule ℝ V := W ⊓ M
  have hW'_fin : FiniteDimensional ℝ W' := Submodule.finiteDimensional_inf_left W M
  have hcomplP : IsCompl M P := ⟨hdisjP, codisjoint_iff.mpr hspan.symm⟩
  have hqM_dim : Module.finrank ℝ (V ⧸ M) = Module.finrank ℝ J₀ := by
    rw [(Submodule.quotientEquivOfIsCompl M P hcomplP).finrank_eq, hdim]
  let f : W →ₗ[ℝ] V ⧸ M := M.mkQ.comp W.subtype
  have hker_f : LinearMap.ker f = W'.comap W.subtype := by
    ext ⟨u, huW⟩
    simp [f, W', Submodule.Quotient.mk_eq_zero]
  have hker_f_dim : Module.finrank ℝ (LinearMap.ker f) = Module.finrank ℝ W' := by
    rw [hker_f]
    exact (W'.comapSubtypeEquivOfLe inf_le_left).finrank_eq
  have hf_rn := LinearMap.finrank_range_add_finrank_ker f
  have hfin_qM : FiniteDimensional ℝ (V ⧸ M) :=
    Module.Finite.equiv (M.quotientEquivOfIsCompl P hcomplP).symm
  have hf_range_le : Module.finrank ℝ (LinearMap.range f) ≤ Module.finrank ℝ J₀ := by
    rw [← hqM_dim]
    exact Submodule.finrank_le (LinearMap.range f)
  let I : Submodule ℝ J₀ := A.comap J₀.subtype
  obtain ⟨KJ, hcomplI⟩ := Submodule.exists_isCompl I
  let AM : Submodule ℝ M := A.comap M.subtype
  let KM : Submodule ℝ M := KJ.map (Submodule.inclusion le_sup_right)
  have hcomplAM : IsCompl AM KM := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      rintro ⟨x, hxM⟩ hxAM hxKM
      rcases Submodule.mem_map.mp hxKM with ⟨⟨z, hzJ⟩, hzKJ, hzx⟩
      have hz_eq_x : z = x := congr_arg Subtype.val hzx
      subst hz_eq_x
      have hzI : (⟨z, hzJ⟩ : J₀) ∈ I := hxAM
      have hz0 : (⟨z, hzJ⟩ : J₀) = 0 := Submodule.disjoint_def.mp hcomplI.disjoint _ hzI hzKJ
      ext
      exact congr_arg (Subtype.val : J₀ → V) hz0
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨m, hmM⟩ -
      rw [Submodule.mem_sup] at hmM
      obtain ⟨a, haA, z, hzJ, rfl⟩ := hmM
      have hz_sum := projectionOnto_add_symm hcomplI ⟨z, hzJ⟩
      set i : I := I.projectionOnto KJ hcomplI ⟨z, hzJ⟩
      set k : KJ := KJ.projectionOnto I hcomplI.symm ⟨z, hzJ⟩
      have hz_val : (i.1 : V) + (k.1 : V) = z := congr_arg Subtype.val hz_sum
      have hai_mem : a + (i.1 : V) ∈ A := A.add_mem haA i.2
      have hk_mem_KM : (⟨(k.1 : V), Submodule.mem_sup_right k.1.2⟩ : M) ∈ KM :=
        Submodule.mem_map.mpr ⟨k.1, k.2, rfl⟩
      have hm_eq : (⟨a + z, Submodule.add_mem _ (Submodule.mem_sup_left haA)
          (Submodule.mem_sup_right hzJ)⟩ : M) =
          ⟨a + (i.1 : V), Submodule.mem_sup_left hai_mem⟩ +
            ⟨(k.1 : V), Submodule.mem_sup_right k.1.2⟩ := by
        ext
        dsimp only [Submodule.coe_add]
        rw [← hz_val, add_assoc]
      rw [hm_eq]
      exact Submodule.add_mem_sup hai_mem hk_mem_KM
  let π_A : M →ₗ[ℝ] A :=
    (Submodule.comapSubtypeEquivOfLe le_sup_left).toLinearMap.comp (AM.projectionOnto KM hcomplAM)
  have hπ_diff : ∀ m : M, m.1 - (π_A m).1 ∈ J₀ := by
    intro m
    have hm_sum := congr_arg Subtype.val (projectionOnto_add_symm hcomplAM m)
    have hk_mem := (KM.projectionOnto AM hcomplAM.symm m).2
    rcases Submodule.mem_map.mp hk_mem with ⟨z, _, hz_eq⟩
    have hdiff_eq : m.1 - (π_A m).1 = z.1 := by
      have h1 : (π_A m).1 + (KM.projectionOnto AM hcomplAM.symm m).1.1 = m.1 := hm_sum
      have h2 : (KM.projectionOnto AM hcomplAM.symm m).1.1 = z.1 :=
        (congr_arg Subtype.val hz_eq).symm
      rw [h2] at h1
      exact sub_eq_of_eq_add' h1.symm
    rw [hdiff_eq]
    exact z.2
  have hπ_quad : ∀ m : M, S (π_A m).1 (π_A m).1 = S m.1 m.1 := by
    intro m
    set z : V := m.1 - (π_A m).1
    have hzJ : z ∈ J₀ := hπ_diff m
    have hm_decomp : m.1 = (π_A m).1 + z := by simp [z]
    have haM : (π_A m).1 ∈ W₀ ⊔ U_ext ⊔ J₀ := Submodule.mem_sup_left (π_A m).2
    have hzM : z ∈ W₀ ⊔ U_ext ⊔ J₀ := Submodule.mem_sup_right hzJ
    conv_rhs => rw [hm_decomp]
    rw [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
      LinearMap.BilinForm.add_right, hS.eq (π_A m).1 z,
      hJ₀_orth z hzJ (π_A m).1 haM, hJ₀_orth z hzJ z hzM, add_zero, add_zero, add_zero]
  let g : W' →ₗ[ℝ] A := π_A.comp (Submodule.inclusion inf_le_right)
  have hg_inj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨w, hwW'⟩ hgw
    rw [LinearMap.mem_ker] at hgw
    have h0 : (π_A ⟨w, hwW'.2⟩).1 = 0 := congr_arg Subtype.val hgw
    have hS0 : S w w = 0 := by
      have hq := hπ_quad ⟨w, hwW'.2⟩
      rw [h0, LinearMap.BilinForm.zero_left] at hq
      exact hq.symm
    ext
    by_contra hne
    linarith [hWneg w hwW'.1 hne]
  let Y' : Submodule ℝ V := (LinearMap.range g).map A.subtype
  have hY'_neg : ∀ y ∈ Y', y ≠ 0 → S y y < 0 := by
    rintro y hy hne
    rcases Submodule.mem_map.mp hy with ⟨_, ⟨⟨w, hwW'⟩, rfl⟩, rfl⟩
    have hw_ne : w ≠ 0 := fun hw0 ↦ hne (by subst hw0; exact map_zero (A.subtype.comp g))
    have hq := hπ_quad ⟨w, hwW'.2⟩
    change S (π_A ⟨w, hwW'.2⟩).1 (π_A ⟨w, hwW'.2⟩).1 < 0
    rw [hq]
    exact hWneg w hwW'.1 hw_ne
  have hdim_Y' : Module.finrank ℝ (LinearMap.range g) = Module.finrank ℝ Y' :=
    ((LinearMap.range g).equivMapOfInjective A.subtype (Submodule.subtype_injective A)).finrank_eq
  have hW'_le : Module.finrank ℝ W' ≤ negInertiaIndexOn S W₀ + negInertiaIndexOn S U_ext := by
    rw [← LinearMap.finrank_range_of_inj hg_inj, hdim_Y']
    exact finrank_le_add_of_le_sup_orth hS horth hbdd_W₀ hbdd_U
      (Submodule.map_subtype_le A (LinearMap.range g)) hY'_neg
  omega

private lemma hyperbolic_extension_lower_bound {S : LinearMap.BilinForm ℝ V} (hS : S.IsSymm)
    {W₀ U_ext J₀ P : Submodule ℝ V}
    (horth : ∀ w ∈ W₀, ∀ u ∈ U_ext, S w u = 0)
    (hJ₀_fin : FiniteDimensional ℝ J₀)
    (hJ₀_orth : ∀ z ∈ J₀, ∀ x ∈ W₀ ⊔ U_ext ⊔ J₀, S z x = 0)
    (hP_fin : FiniteDimensional ℝ P)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ J₀)
    (hnondeg : ∀ z ∈ J₀, z ≠ 0 → ∃ p ∈ P, S z p ≠ 0)
    (hbdd_W₀ : BddAbove { d : ℕ | ∃ W : Submodule ℝ V, W ≤ W₀ ∧ FiniteDimensional ℝ W ∧
      Module.finrank ℝ W = d ∧ ∀ u ∈ W, u ≠ 0 → S u u < 0 })
    (hbdd_U : BddAbove { d : ℕ | ∃ W : Submodule ℝ V, W ≤ U_ext ∧ FiniteDimensional ℝ W ∧
      Module.finrank ℝ W = d ∧ ∀ u ∈ W, u ≠ 0 → S u u < 0 })
    (hbdd_top : BddAbove { d : ℕ | ∃ W : Submodule ℝ V, W ≤ ⊤ ∧ FiniteDimensional ℝ W ∧
      Module.finrank ℝ W = d ∧ ∀ u ∈ W, u ≠ 0 → S u u < 0 }) :
    negInertiaIndexOn S W₀ + negInertiaIndexOn S U_ext + Module.finrank ℝ J₀ ≤
      negInertiaIndexOn S ⊤ := by
  obtain ⟨N, hN_le, hN_fin, hN_dim, hN_neg⟩ :=
    exists_negDef_sup_maximal hS horth hbdd_W₀ hbdd_U
  let n₀ : ℕ := Module.finrank ℝ J₀
  let zBasis : Module.Basis (Fin n₀) ℝ J₀ := Module.finBasis ℝ J₀
  let pBasis : Module.Basis (Fin n₀) ℝ P :=
    zBasis.dualBasis.map (pairingRightEquiv S hdim hnondeg).symm
  let q := orthProjNegDef N hN_neg
  let p'Vec : Fin n₀ → V := fun b ↦ (pBasis b).1 - (q (pBasis b).1).1
  have hp'_orth_N : ∀ n ∈ N, ∀ b : Fin n₀, S n (p'Vec b) = 0 := fun n hn b ↦ by
    dsimp only [p'Vec]
    rw [LinearMap.BilinForm.sub_right, orthProjNegDef_spec hS N hN_neg (pBasis b).1 ⟨n, hn⟩,
      sub_self]
  have hp'_dual : ∀ a b : Fin n₀, S (zBasis a).1 (p'Vec b) = if a = b then 1 else 0 := by
    intro a b
    dsimp only [p'Vec]
    have hq_mem : (q (pBasis b).1).1 ∈ W₀ ⊔ U_ext ⊔ J₀ :=
      Submodule.mem_sup_left (hN_le (q (pBasis b).1).2)
    rw [LinearMap.BilinForm.sub_right, hJ₀_orth (zBasis a).1 (zBasis a).2 _ hq_mem, sub_zero]
    have hpair : S (zBasis a).1 (pBasis b).1 = (pairingRightEquiv S hdim hnondeg (pBasis b))
        (zBasis a) := rfl
    rw [hpair]
    dsimp only [pBasis]
    rw [Module.Basis.map_apply, LinearEquiv.apply_symm_apply, Module.Basis.dualBasis_apply_self]
  let C : ℝ := ∑ a : Fin n₀, ∑ b : Fin n₀, |S (p'Vec a) (p'Vec b)|
  have hC_nonneg : 0 ≤ C :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let lam : ℝ := (C + 1) * (n₀ : ℝ)
  let yVec : Fin n₀ → V := fun a ↦ p'Vec a - lam • (zBasis a).1
  have hy_comb_neg : ∀ c : Fin n₀ → ℝ, c ≠ 0 →
      S (∑ a, c a • yVec a) (∑ a, c a • yVec a) < 0 := by
    intro c hc
    let p' : V := ∑ a, c a • p'Vec a
    let z : V := ∑ a, c a • (zBasis a).1
    have hcomb : (∑ a, c a • yVec a) = p' - lam • z := by
      dsimp only [yVec, p', z]
      simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul, mul_comm (c _)]
    rw [hcomb]
    have hz_mem : z ∈ J₀ := Submodule.sum_mem J₀ fun a _ ↦ J₀.smul_mem (c a) (zBasis a).2
    have hzz : S z z = 0 := hJ₀_orth z hz_mem z (Submodule.mem_sup_right hz_mem)
    have hzp' : S z p' = ∑ a, c a ^ 2 := by
      dsimp only [z, p']
      simp only [LinearMap.BilinForm.sum_left, LinearMap.BilinForm.sum_right,
        LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hp'_dual]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · simp [sq]
      · intro b _ hba; simp [hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    let s2 : ℝ := ∑ i : Fin n₀, c i ^ 2
    have hs2_pos : 0 < s2 := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
      refine Finset.sum_pos' (fun i _ ↦ sq_nonneg (c i))
        ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    have hn₀_pos : 1 ≤ (n₀ : ℝ) := by
      have : 0 < n₀ := by
        by_contra h0
        push Not at h0
        have hn0 : n₀ = 0 := Nat.eq_zero_of_le_zero h0
        exact hc (funext fun i ↦ Fin.elim0 (hn0 ▸ i))
      exact Nat.one_le_cast.mpr this
    have hp'p'_le : S p' p' ≤ C * s2 := by
      dsimp only [p', C]
      rw [LinearMap.BilinForm.sum_left, Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.sum_right,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      rw [LinearMap.BilinForm.smul_right]
      have hab_le : c a * (c b * S (p'Vec a) (p'Vec b)) ≤
          |c a| * |c b| * |S (p'Vec a) (p'Vec b)| := by
        calc c a * (c b * S (p'Vec a) (p'Vec b))
            ≤ |c a * (c b * S (p'Vec a) (p'Vec b))| := le_abs_self _
          _ = |c a| * |c b| * |S (p'Vec a) (p'Vec b)| := by simp [abs_mul, mul_assoc]
      have hprod_le : |c a| * |c b| ≤ s2 := by
        by_cases hab : a = b
        · subst hab
          rw [← sq, sq_abs]
          exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (c i)) (Finset.mem_univ a)
        · have h2 : 2 * (|c a| * |c b|) ≤ c a ^ 2 + c b ^ 2 := by
            nlinarith [sq_nonneg (|c a| - |c b|), sq_abs (c a), sq_abs (c b)]
          have hsum2 : c a ^ 2 + c b ^ 2 ≤ s2 :=
            Finset.add_le_sum (f := fun i ↦ c i ^ 2) (fun i _ ↦ sq_nonneg (c i))
              (Finset.mem_univ a) (Finset.mem_univ b) hab
          linarith
      calc c a * (c b * S (p'Vec a) (p'Vec b))
          ≤ |c a| * |c b| * |S (p'Vec a) (p'Vec b)| := hab_le
        _ ≤ s2 * |S (p'Vec a) (p'Vec b)| :=
            mul_le_mul_of_nonneg_right hprod_le (abs_nonneg _)
        _ = |S (p'Vec a) (p'Vec b)| * s2 := mul_comm _ _
    have hexpand : S (p' - lam • z) (p' - lam • z) = S p' p' - 2 * lam * s2 := by
      rw [LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right,
        LinearMap.BilinForm.sub_right, LinearMap.BilinForm.smul_left,
        LinearMap.BilinForm.smul_right, LinearMap.BilinForm.smul_left,
        LinearMap.BilinForm.smul_right, hzz, hS.eq p' z, hzp']
      ring
    rw [hexpand]
    dsimp only [lam]
    have hmul1 : (C + 1) * 1 ≤ (C + 1) * (n₀ : ℝ) :=
      mul_le_mul_of_nonneg_left hn₀_pos (by linarith)
    have hmul2 : 2 * ((C + 1) * 1) * s2 ≤ 2 * ((C + 1) * (n₀ : ℝ)) * s2 :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hs2_pos)
    have hpos_gap : 0 < (C + 2) * s2 := mul_pos (by linarith) hs2_pos
    linarith
  have hy_li : LinearIndependent ℝ yVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hneg := hy_comb_neg c (Function.ne_iff.mpr (not_forall.mp hne))
    rw [hc, LinearMap.BilinForm.zero_left] at hneg
    exact lt_irrefl 0 hneg
  let Y : Submodule ℝ V := Submodule.span ℝ (Set.range yVec)
  have hY_fin : FiniteDimensional ℝ Y := FiniteDimensional.span_of_finite ℝ (Set.finite_range yVec)
  have hY_dim : Module.finrank ℝ Y = n₀ := by
    rw [finrank_span_eq_card hy_li, Fintype.card_fin]
  have hY_neg : ∀ y ∈ Y, y ≠ 0 → S y y < 0 := by
    intro y hy hne
    let yBasis : Module.Basis (Fin n₀) ℝ Y := Module.Basis.span hy_li
    have hy_val : y = ∑ a, yBasis.repr ⟨y, hy⟩ a • yVec a := by
      have hyb : ∀ a, (yBasis a : V) = yVec a := fun a ↦
        congr_arg Subtype.val (Module.Basis.span_apply hy_li a)
      have hsr : (∑ a, yBasis.repr ⟨y, hy⟩ a • yBasis a : Y).1 = y :=
        congr_arg Subtype.val (yBasis.sum_repr ⟨y, hy⟩)
      rw [Submodule.coe_sum] at hsr
      simp only [Submodule.coe_smul, hyb] at hsr
      exact hsr.symm
    have hc_ne : (fun a ↦ yBasis.repr ⟨y, hy⟩ a) ≠ 0 := fun hc0 ↦
      hne (by rw [hy_val]; simp [hc0])
    rw [hy_val]
    exact hy_comb_neg _ hc_ne
  have hNY_orth : ∀ n ∈ N, ∀ y ∈ Y, S n y = 0 := by
    intro n hn y hy
    refine Submodule.span_induction (fun x hx ↦ ?_) (LinearMap.BilinForm.zero_right n)
      (fun x₁ x₂ _ _ ih₁ ih₂ ↦ by rw [LinearMap.BilinForm.add_right, ih₁, ih₂, add_zero])
      (fun c x _ ih ↦ by rw [LinearMap.BilinForm.smul_right, ih, mul_zero]) hy
    obtain ⟨a, rfl⟩ := hx
    dsimp only [yVec]
    rw [LinearMap.BilinForm.sub_right, LinearMap.BilinForm.smul_right, hp'_orth_N n hn a,
      hS.eq n (zBasis a).1,
      hJ₀_orth (zBasis a).1 (zBasis a).2 n (Submodule.mem_sup_left (hN_le hn)),
      mul_zero, sub_zero]
  obtain ⟨hNY_disj, hNY_neg⟩ := negDef_sup_of_orth hS hNY_orth hN_neg hY_neg
  have hNY_dim : Module.finrank ℝ (N ⊔ Y : Submodule ℝ V) =
      negInertiaIndexOn S W₀ + negInertiaIndexOn S U_ext + Module.finrank ℝ J₀ := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq N Y
    rw [disjoint_iff.mp hNY_disj, finrank_bot, add_zero, hN_dim, hY_dim] at hsum
    exact hsum
  rw [← hNY_dim]
  exact le_negInertiaIndexOn_of_negDef hbdd_top le_top
    (Submodule.finiteDimensional_sup N Y) hNY_neg

/-! ### Direct-Sum Projections for `\label{thm:fbms-hyperbolic-extension}`(b) -/

private lemma isCompl_comap_sup {A B : Submodule ℝ V} (h : Disjoint A B) :
    IsCompl (A.comap (A ⊔ B).subtype) (B.comap (A ⊔ B).subtype) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro ⟨x, _⟩ hxA hxB
    ext
    exact Submodule.disjoint_def.mp h x hxA hxB
  · rw [codisjoint_iff, eq_top_iff]
    rintro ⟨x, hxAB⟩ -
    rw [Submodule.mem_sup] at hxAB
    obtain ⟨a, haA, b, hbB, rfl⟩ := hxAB
    rw [Submodule.mem_sup]
    exact ⟨⟨a, Submodule.mem_sup_left haA⟩, haA,
      ⟨b, Submodule.mem_sup_right hbB⟩, hbB, rfl⟩

private noncomputable def directSumProj4 {W₀ U_ext J₀ P : Submodule ℝ V}
    (hspan : ⊤ = W₀ ⊔ U_ext ⊔ J₀ ⊔ P)
    (hdisjP : Disjoint (W₀ ⊔ U_ext ⊔ J₀) P)
    (hdisjJ₀ : Disjoint (W₀ ⊔ U_ext) J₀)
    (hdisjWU : Disjoint W₀ U_ext) :
    (V →ₗ[ℝ] W₀) × (V →ₗ[ℝ] U_ext) × (V →ₗ[ℝ] J₀) × (V →ₗ[ℝ] P) :=
  let A : Submodule ℝ V := W₀ ⊔ U_ext
  let M : Submodule ℝ V := A ⊔ J₀
  have hcomplP : IsCompl M P := ⟨hdisjP, codisjoint_iff.mpr hspan.symm⟩
  let projM : V →ₗ[ℝ] M := M.projectionOnto P hcomplP
  let projP : V →ₗ[ℝ] P := P.projectionOnto M hcomplP.symm
  have hcomplJ₀ := isCompl_comap_sup hdisjJ₀
  let projA : M →ₗ[ℝ] A :=
    (Submodule.comapSubtypeEquivOfLe le_sup_left).toLinearMap.comp
      ((A.comap M.subtype).projectionOnto (J₀.comap M.subtype) hcomplJ₀)
  let projJ₀ : M →ₗ[ℝ] J₀ :=
    (Submodule.comapSubtypeEquivOfLe le_sup_right).toLinearMap.comp
      ((J₀.comap M.subtype).projectionOnto (A.comap M.subtype) hcomplJ₀.symm)
  have hcomplWU := isCompl_comap_sup hdisjWU
  let projW₀ : A →ₗ[ℝ] W₀ :=
    (Submodule.comapSubtypeEquivOfLe le_sup_left).toLinearMap.comp
      ((W₀.comap A.subtype).projectionOnto (U_ext.comap A.subtype) hcomplWU)
  let projU : A →ₗ[ℝ] U_ext :=
    (Submodule.comapSubtypeEquivOfLe le_sup_right).toLinearMap.comp
      ((U_ext.comap A.subtype).projectionOnto (W₀.comap A.subtype) hcomplWU.symm)
  (projW₀.comp (projA.comp projM), projU.comp (projA.comp projM), projJ₀.comp projM, projP)

private lemma directSumProj4_sum {W₀ U_ext J₀ P : Submodule ℝ V}
    (hspan : ⊤ = W₀ ⊔ U_ext ⊔ J₀ ⊔ P)
    (hdisjP : Disjoint (W₀ ⊔ U_ext ⊔ J₀) P)
    (hdisjJ₀ : Disjoint (W₀ ⊔ U_ext) J₀)
    (hdisjWU : Disjoint W₀ U_ext) (v : V) :
    let π := directSumProj4 hspan hdisjP hdisjJ₀ hdisjWU
    (π.1 v).1 + (π.2.1 v).1 + (π.2.2.1 v).1 + (π.2.2.2 v).1 = v := by
  dsimp only [directSumProj4]
  set A : Submodule ℝ V := W₀ ⊔ U_ext
  set M : Submodule ℝ V := A ⊔ J₀
  have hcomplP : IsCompl M P := ⟨hdisjP, codisjoint_iff.mpr hspan.symm⟩
  set projM := M.projectionOnto P hcomplP
  have hMP : (projM v).1 + (P.projectionOnto M hcomplP.symm v).1 = v :=
    projectionOnto_add_symm hcomplP v
  have hcomplJ₀ := isCompl_comap_sup hdisjJ₀
  have hAJ : ((A.comap M.subtype).projectionOnto (J₀.comap M.subtype) hcomplJ₀ (projM v)).1.1 +
      ((J₀.comap M.subtype).projectionOnto (A.comap M.subtype) hcomplJ₀.symm (projM v)).1.1 =
      (projM v).1 :=
    congr_arg Subtype.val (projectionOnto_add_symm hcomplJ₀ (projM v))
  set a₀ : A := (Submodule.comapSubtypeEquivOfLe le_sup_left)
    ((A.comap M.subtype).projectionOnto (J₀.comap M.subtype) hcomplJ₀ (projM v))
  have hcomplWU := isCompl_comap_sup hdisjWU
  have hWU : ((W₀.comap A.subtype).projectionOnto (U_ext.comap A.subtype) hcomplWU a₀).1.1 +
      ((U_ext.comap A.subtype).projectionOnto (W₀.comap A.subtype) hcomplWU.symm a₀).1.1 =
      a₀.1 :=
    congr_arg Subtype.val (projectionOnto_add_symm hcomplWU a₀)
  simp only [LinearMap.comp_apply]
  change ((W₀.comap A.subtype).projectionOnto (U_ext.comap A.subtype) hcomplWU a₀).1.1 +
      ((U_ext.comap A.subtype).projectionOnto (W₀.comap A.subtype) hcomplWU.symm a₀).1.1 +
      ((J₀.comap M.subtype).projectionOnto (A.comap M.subtype) hcomplJ₀.symm (projM v)).1.1 +
      (P.projectionOnto M hcomplP.symm v).1 = v
  rw [hWU]
  change ((A.comap M.subtype).projectionOnto (J₀.comap M.subtype) hcomplJ₀ (projM v)).1.1 +
      ((J₀.comap M.subtype).projectionOnto (A.comap M.subtype) hcomplJ₀.symm (projM v)).1.1 +
      (P.projectionOnto M hcomplP.symm v).1 = v
  rw [hAJ, hMP]

private lemma directSumProj4_unique {W₀ U_ext J₀ P : Submodule ℝ V}
    (hspan : ⊤ = W₀ ⊔ U_ext ⊔ J₀ ⊔ P)
    (hdisjP : Disjoint (W₀ ⊔ U_ext ⊔ J₀) P)
    (hdisjJ₀ : Disjoint (W₀ ⊔ U_ext) J₀)
    (hdisjWU : Disjoint W₀ U_ext)
    (w₀ : W₀) (u : U_ext) (z : J₀) (p : P) :
    let π := directSumProj4 hspan hdisjP hdisjJ₀ hdisjWU
    let v := w₀.1 + u.1 + z.1 + p.1
    π.1 v = w₀ ∧ π.2.1 v = u ∧ π.2.2.1 v = z ∧ π.2.2.2 v = p := by
  dsimp only
  set π := directSumProj4 hspan hdisjP hdisjJ₀ hdisjWU
  set v := w₀.1 + u.1 + z.1 + p.1
  have hsum := directSumProj4_sum hspan hdisjP hdisjJ₀ hdisjWU v
  dsimp only at hsum
  have hp_eq : (π.2.2.2 v).1 = p.1 := by
    have hmemP : (π.2.2.2 v).1 - p.1 ∈ P := P.sub_mem (π.2.2.2 v).2 p.2
    have hmemM : (π.2.2.2 v).1 - p.1 ∈ W₀ ⊔ U_ext ⊔ J₀ := by
      have heq : (π.2.2.2 v).1 - p.1 =
          (w₀.1 - (π.1 v).1) + (u.1 - (π.2.1 v).1) + (z.1 - (π.2.2.1 v).1) := by
        have h0 : ((π.1 v).1 + (π.2.1 v).1 + (π.2.2.1 v).1 + (π.2.2.2 v).1) -
            (w₀.1 + u.1 + z.1 + p.1) = 0 := sub_eq_zero.mpr hsum
        have h1 : (π.2.2.2 v).1 - p.1 -
            ((w₀.1 - (π.1 v).1) + (u.1 - (π.2.1 v).1) + (z.1 - (π.2.2.1 v).1)) =
            ((π.1 v).1 + (π.2.1 v).1 + (π.2.2.1 v).1 + (π.2.2.2 v).1) -
              (w₀.1 + u.1 + z.1 + p.1) := by abel
        exact sub_eq_zero.mp (h1.trans h0)
      rw [heq]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.mem_sup_left (W₀.sub_mem w₀.2 (π.1 v).2)))
        (Submodule.mem_sup_left (Submodule.mem_sup_right (U_ext.sub_mem u.2 (π.2.1 v).2))))
        (Submodule.mem_sup_right (J₀.sub_mem z.2 (π.2.2.1 v).2))
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp hdisjP _ hmemM hmemP)
  have hsum_p : (π.1 v).1 + (π.2.1 v).1 + (π.2.2.1 v).1 + p.1 = w₀.1 + u.1 + z.1 + p.1 := by
    calc (π.1 v).1 + (π.2.1 v).1 + (π.2.2.1 v).1 + p.1
        = (π.1 v).1 + (π.2.1 v).1 + (π.2.2.1 v).1 + (π.2.2.2 v).1 := by rw [hp_eq]
      _ = v := hsum
  have hz_eq : (π.2.2.1 v).1 = z.1 := by
    have hmemJ : (π.2.2.1 v).1 - z.1 ∈ J₀ := J₀.sub_mem (π.2.2.1 v).2 z.2
    have hmemA : (π.2.2.1 v).1 - z.1 ∈ W₀ ⊔ U_ext := by
      have heq : (π.2.2.1 v).1 - z.1 = (w₀.1 - (π.1 v).1) + (u.1 - (π.2.1 v).1) := by
        have h0 : ((π.1 v).1 + (π.2.1 v).1 + (π.2.2.1 v).1 + p.1) -
            (w₀.1 + u.1 + z.1 + p.1) = 0 := sub_eq_zero.mpr hsum_p
        have h1 : (π.2.2.1 v).1 - z.1 - ((w₀.1 - (π.1 v).1) + (u.1 - (π.2.1 v).1)) =
            ((π.1 v).1 + (π.2.1 v).1 + (π.2.2.1 v).1 + p.1) -
              (w₀.1 + u.1 + z.1 + p.1) := by abel
        exact sub_eq_zero.mp (h1.trans h0)
      rw [heq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (W₀.sub_mem w₀.2 (π.1 v).2))
        (Submodule.mem_sup_right (U_ext.sub_mem u.2 (π.2.1 v).2))
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp hdisjJ₀ _ hmemA hmemJ)
  have hsum_pz : (π.1 v).1 + (π.2.1 v).1 + z.1 + p.1 = w₀.1 + u.1 + z.1 + p.1 := by
    calc (π.1 v).1 + (π.2.1 v).1 + z.1 + p.1
        = (π.1 v).1 + (π.2.1 v).1 + (π.2.2.1 v).1 + p.1 := by rw [hz_eq]
      _ = w₀.1 + u.1 + z.1 + p.1 := hsum_p
  have hu_eq : (π.2.1 v).1 = u.1 := by
    have hmemU : (π.2.1 v).1 - u.1 ∈ U_ext := U_ext.sub_mem (π.2.1 v).2 u.2
    have hmemW : (π.2.1 v).1 - u.1 ∈ W₀ := by
      have heq : (π.2.1 v).1 - u.1 = w₀.1 - (π.1 v).1 := by
        have h0 : ((π.1 v).1 + (π.2.1 v).1 + z.1 + p.1) -
            (w₀.1 + u.1 + z.1 + p.1) = 0 := sub_eq_zero.mpr hsum_pz
        have h1 : (π.2.1 v).1 - u.1 - (w₀.1 - (π.1 v).1) =
            ((π.1 v).1 + (π.2.1 v).1 + z.1 + p.1) - (w₀.1 + u.1 + z.1 + p.1) := by abel
        exact sub_eq_zero.mp (h1.trans h0)
      rw [heq]
      exact W₀.sub_mem w₀.2 (π.1 v).2
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp hdisjWU _ hmemW hmemU)
  have hw_eq : (π.1 v).1 = w₀.1 := by
    have hsum_pzu : (π.1 v).1 + u.1 + z.1 + p.1 = w₀.1 + u.1 + z.1 + p.1 := by
      calc (π.1 v).1 + u.1 + z.1 + p.1
          = (π.1 v).1 + (π.2.1 v).1 + z.1 + p.1 := by rw [hu_eq]
        _ = w₀.1 + u.1 + z.1 + p.1 := hsum_pz
    have h0 : ((π.1 v).1 + u.1 + z.1 + p.1) -
        (w₀.1 + u.1 + z.1 + p.1) = 0 := sub_eq_zero.mpr hsum_pzu
    have h1 : (π.1 v).1 - w₀.1 =
        ((π.1 v).1 + u.1 + z.1 + p.1) - (w₀.1 + u.1 + z.1 + p.1) := by abel
    exact sub_eq_zero.mp (h1.trans h0)
  exact ⟨Subtype.ext hw_eq, Subtype.ext hu_eq, Subtype.ext hz_eq, Subtype.ext hp_eq⟩

/-! ### Public Theorems for `\label{thm:fbms-hyperbolic-extension}` -/

/-- Under the hypotheses of the hyperbolic isotropic-extension theorem, the dimensions of
negative-definite subspaces of `V` are bounded above. -/
theorem bddAbove_negDef_hyperbolic_extension {S : LinearMap.BilinForm ℝ V} (hS : S.IsSymm)
    {W₀ U_ext J₀ P : Submodule ℝ V}
    (hspan : ⊤ = W₀ ⊔ U_ext ⊔ J₀ ⊔ P)
    (hdisjP : Disjoint (W₀ ⊔ U_ext ⊔ J₀) P)
    (horth : ∀ w ∈ W₀, ∀ u ∈ U_ext, S w u = 0)
    (hJ₀_fin : FiniteDimensional ℝ J₀)
    (hJ₀_orth : ∀ z ∈ J₀, ∀ x ∈ W₀ ⊔ U_ext ⊔ J₀, S z x = 0)
    (hP_fin : FiniteDimensional ℝ P)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ J₀)
    (hbdd_W₀ : BddAbove { d : ℕ | ∃ W : Submodule ℝ V, W ≤ W₀ ∧ FiniteDimensional ℝ W ∧
      Module.finrank ℝ W = d ∧ ∀ u ∈ W, u ≠ 0 → S u u < 0 })
    (hbdd_U : BddAbove { d : ℕ | ∃ W : Submodule ℝ V, W ≤ U_ext ∧ FiniteDimensional ℝ W ∧
      Module.finrank ℝ W = d ∧ ∀ u ∈ W, u ≠ 0 → S u u < 0 }) :
    BddAbove { d : ℕ | ∃ W : Submodule ℝ V, W ≤ ⊤ ∧ FiniteDimensional ℝ W ∧
      Module.finrank ℝ W = d ∧ ∀ u ∈ W, u ≠ 0 → S u u < 0 } :=
  bddAbove_negDef_of_le fun _ _ hWfin hWneg ↦
    hyperbolic_extension_upper_bound hS hspan hdisjP horth hJ₀_fin hJ₀_orth hP_fin hdim
      hbdd_W₀ hbdd_U hWfin hWneg

/-- Hyperbolic isotropic-extension index formula:
`negInertiaIndexOn S ⊤ = negInertiaIndexOn S W₀ + negInertiaIndexOn S U_ext +`
`Module.finrank ℝ J₀`. -/
theorem negInertiaIndexOn_hyperbolic_extension {S : LinearMap.BilinForm ℝ V} (hS : S.IsSymm)
    {W₀ U_ext J₀ P : Submodule ℝ V}
    (hspan : ⊤ = W₀ ⊔ U_ext ⊔ J₀ ⊔ P)
    (hdisjP : Disjoint (W₀ ⊔ U_ext ⊔ J₀) P)
    (horth : ∀ w ∈ W₀, ∀ u ∈ U_ext, S w u = 0)
    (hJ₀_fin : FiniteDimensional ℝ J₀)
    (hJ₀_orth : ∀ z ∈ J₀, ∀ x ∈ W₀ ⊔ U_ext ⊔ J₀, S z x = 0)
    (hP_fin : FiniteDimensional ℝ P)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ J₀)
    (hnondeg : ∀ z ∈ J₀, z ≠ 0 → ∃ p ∈ P, S z p ≠ 0)
    (hbdd_W₀ : BddAbove { d : ℕ | ∃ W : Submodule ℝ V, W ≤ W₀ ∧ FiniteDimensional ℝ W ∧
      Module.finrank ℝ W = d ∧ ∀ u ∈ W, u ≠ 0 → S u u < 0 })
    (hbdd_U : BddAbove { d : ℕ | ∃ W : Submodule ℝ V, W ≤ U_ext ∧ FiniteDimensional ℝ W ∧
      Module.finrank ℝ W = d ∧ ∀ u ∈ W, u ≠ 0 → S u u < 0 }) :
    negInertiaIndexOn S ⊤ =
      negInertiaIndexOn S W₀ + negInertiaIndexOn S U_ext + Module.finrank ℝ J₀ := by
  have hbdd_top := bddAbove_negDef_hyperbolic_extension hS hspan hdisjP horth hJ₀_fin hJ₀_orth
    hP_fin hdim hbdd_W₀ hbdd_U
  have hle : negInertiaIndexOn S ⊤ ≤
      negInertiaIndexOn S W₀ + negInertiaIndexOn S U_ext + Module.finrank ℝ J₀ :=
    negInertiaIndexOn_le_of_bddAbove fun _ _ hWfin hWneg ↦
      hyperbolic_extension_upper_bound hS hspan hdisjP horth hJ₀_fin hJ₀_orth hP_fin hdim
        hbdd_W₀ hbdd_U hWfin hWneg
  have hge := hyperbolic_extension_lower_bound hS horth hJ₀_fin hJ₀_orth hP_fin hdim hnondeg
    hbdd_W₀ hbdd_U hbdd_top
  exact le_antisymm hle hge

/-- Under the direct-sum hypotheses of the hyperbolic isotropic-extension theorem, projection onto
`U_ext` restricts to a linear isomorphism `radicalOn S ⊤ ≃ₗ[ℝ] radicalOn S U_ext`. -/
noncomputable def radicalOnHyperbolicEquiv {S : LinearMap.BilinForm ℝ V} (hS : S.IsSymm)
    {W₀ U_ext J₀ P : Submodule ℝ V}
    (hspan : ⊤ = W₀ ⊔ U_ext ⊔ J₀ ⊔ P)
    (hdisjP : Disjoint (W₀ ⊔ U_ext ⊔ J₀) P)
    (horth : ∀ w ∈ W₀, ∀ u ∈ U_ext, S w u = 0)
    (hJ₀_fin : FiniteDimensional ℝ J₀)
    (hJ₀_orth : ∀ z ∈ J₀, ∀ x ∈ W₀ ⊔ U_ext ⊔ J₀, S z x = 0)
    (hP_fin : FiniteDimensional ℝ P)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ J₀)
    (hnondeg : ∀ z ∈ J₀, z ≠ 0 → ∃ p ∈ P, S z p ≠ 0)
    (hdisjJ₀ : Disjoint (W₀ ⊔ U_ext) J₀)
    (hdisjWU : Disjoint W₀ U_ext)
    (hradW₀ : radicalOn S W₀ = ⊥) :
    radicalOn S ⊤ ≃ₗ[ℝ] radicalOn S U_ext := by
  let π := directSumProj4 hspan hdisjP hdisjJ₀ hdisjWU
  let Φ_left := pairingLeftEquiv S hdim hnondeg
  let zLift : U_ext →ₗ[ℝ] J₀ :=
    { toFun := fun u ↦ Φ_left.symm
        { toFun := fun p ↦ -S u.1 p.1
          map_add' := fun p₁ p₂ ↦ by
            rw [Submodule.coe_add, LinearMap.BilinForm.add_right, neg_add]
          map_smul' := fun c p ↦ by simp }
      map_add' := fun u₁ u₂ ↦ by
        rw [← map_add]
        congr 1
        ext p
        change -(S (u₁ + u₂).1 p.1) = -(S u₁.1 p.1) + -(S u₂.1 p.1)
        rw [Submodule.coe_add, LinearMap.BilinForm.add_left, neg_add]
      map_smul' := fun c u ↦ by
        rw [← map_smul]
        congr 1
        ext p
        simp }
  have hzLift_spec : ∀ (u : U_ext) (p : P), S (zLift u).1 p.1 = -S u.1 p.1 := fun u p ↦
    congr_arg (fun φ : Module.Dual ℝ P ↦ φ p) (Φ_left.apply_symm_apply _)
  have hv_decomp : ∀ v : radicalOn S ⊤,
      π.1 v.1 = 0 ∧ π.2.2.2 v.1 = 0 ∧ (π.2.1 v.1).1 ∈ radicalOn S U_ext := by
    intro v
    have hv_rad : ∀ y : V, S v.1 y = 0 := fun y ↦ (mem_radicalOn_iff.mp v.2).2 y Submodule.mem_top
    have hsum := directSumProj4_sum hspan hdisjP hdisjJ₀ hdisjWU v.1
    dsimp only at hsum
    have hp0 : π.2.2.2 v.1 = 0 := by
      refine eq_zero_of_forall_dual_eq_zero (π.2.2.2 v.1) fun φ ↦ ?_
      obtain ⟨z', rfl⟩ := Φ_left.surjective φ
      have hM_mem : (π.1 v.1).1 + (π.2.1 v.1).1 + (π.2.2.1 v.1).1 ∈ W₀ ⊔ U_ext ⊔ J₀ :=
        Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.mem_sup_left (π.1 v.1).2))
          (Submodule.mem_sup_left (Submodule.mem_sup_right (π.2.1 v.1).2)))
          (Submodule.mem_sup_right (π.2.2.1 v.1).2)
      have h0 := hv_rad z'.1
      rw [← hsum, LinearMap.BilinForm.add_left, hS.eq _ z'.1,
        hJ₀_orth z'.1 z'.2 _ hM_mem, zero_add, hS.eq _ z'.1] at h0
      exact h0
    have hp0_val : (π.2.2.2 v.1).1 = 0 := congr_arg Subtype.val hp0
    have hw0 : π.1 v.1 = 0 := by
      ext
      have hw_rad : (π.1 v.1).1 ∈ radicalOn S W₀ := by
        rw [mem_radicalOn_iff]
        refine ⟨(π.1 v.1).2, fun w' hw' ↦ ?_⟩
        have h0 := hv_rad w'
        have huw : S (π.2.1 v.1).1 w' = 0 := by
          rw [hS.eq]
          exact horth w' hw' (π.2.1 v.1).1 (π.2.1 v.1).2
        rw [← hsum, hp0_val, add_zero, LinearMap.BilinForm.add_left,
          LinearMap.BilinForm.add_left, huw,
          hJ₀_orth _ (π.2.2.1 v.1).2 w' (Submodule.mem_sup_left (Submodule.mem_sup_left hw')),
          add_zero, add_zero] at h0
        exact h0
      rw [hradW₀] at hw_rad
      exact (Submodule.mem_bot ℝ).mp hw_rad
    have hw0_val : (π.1 v.1).1 = 0 := congr_arg Subtype.val hw0
    have hu_rad : (π.2.1 v.1).1 ∈ radicalOn S U_ext := by
      rw [mem_radicalOn_iff]
      refine ⟨(π.2.1 v.1).2, fun u' hu' ↦ ?_⟩
      have h0 := hv_rad u'
      rw [← hsum, hp0_val, hw0_val, zero_add, add_zero, LinearMap.BilinForm.add_left,
        hJ₀_orth _ (π.2.2.1 v.1).2 u' (Submodule.mem_sup_left (Submodule.mem_sup_right hu')),
        add_zero] at h0
      exact h0
    exact ⟨hw0, hp0, hu_rad⟩
  refine
    { toFun := fun v ↦ ⟨(π.2.1 v.1).1, (hv_decomp v).2.2⟩
      map_add' := fun v₁ v₂ ↦ by ext; simp
      map_smul' := fun c v ↦ by ext; simp
      invFun := fun u ↦
        let uU : U_ext := ⟨u.1, (mem_radicalOn_iff.mp u.2).1⟩
        ⟨u.1 + (zLift uU).1, by
          rw [mem_radicalOn_iff]
          refine ⟨Submodule.mem_top, fun y _ ↦ ?_⟩
          have hy := directSumProj4_sum hspan hdisjP hdisjJ₀ hdisjWU y
          dsimp only at hy
          rw [← hy, LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
            LinearMap.BilinForm.add_right, LinearMap.BilinForm.add_right,
            LinearMap.BilinForm.add_right, LinearMap.BilinForm.add_right,
            LinearMap.BilinForm.add_right]
          have h1 : S u.1 (π.1 y).1 = 0 := by rw [hS.eq]; exact horth _ (π.1 y).2 _ uU.2
          have h2 : S u.1 (π.2.1 y).1 = 0 := (mem_radicalOn_iff.mp u.2).2 _ (π.2.1 y).2
          have hu_memA : u.1 ∈ W₀ ⊔ U_ext ⊔ J₀ :=
            Submodule.mem_sup_left (Submodule.mem_sup_right uU.2)
          have h3 : S u.1 (π.2.2.1 y).1 = 0 := by
            rw [hS.eq]; exact hJ₀_orth _ (π.2.2.1 y).2 _ hu_memA
          have h4 : S (zLift uU).1 (π.1 y).1 = 0 :=
            hJ₀_orth _ (zLift uU).2 _ (Submodule.mem_sup_left (Submodule.mem_sup_left (π.1 y).2))
          have h5 : S (zLift uU).1 (π.2.1 y).1 = 0 :=
            hJ₀_orth _ (zLift uU).2 _ (Submodule.mem_sup_left (Submodule.mem_sup_right (π.2.1 y).2))
          have h6 : S (zLift uU).1 (π.2.2.1 y).1 = 0 :=
            hJ₀_orth _ (zLift uU).2 _ (Submodule.mem_sup_right (π.2.2.1 y).2)
          have h7 : S (zLift uU).1 (π.2.2.2 y).1 = -S u.1 (π.2.2.2 y).1 :=
            hzLift_spec uU (π.2.2.2 y)
          linarith⟩
      left_inv := fun v ↦ by
        obtain ⟨hw0, hp0, _⟩ := hv_decomp v
        have hsum := directSumProj4_sum hspan hdisjP hdisjJ₀ hdisjWU v.1
        dsimp only at hsum
        have hv_eq : v.1 = (π.2.1 v.1).1 + (π.2.2.1 v.1).1 := by
          have hw0_val : (π.1 v.1).1 = 0 := congr_arg Subtype.val hw0
          have hp0_val : (π.2.2.2 v.1).1 = 0 := congr_arg Subtype.val hp0
          have h0 : 0 + (π.2.1 v.1).1 + (π.2.2.1 v.1).1 + 0 = v.1 := by
            calc 0 + (π.2.1 v.1).1 + (π.2.2.1 v.1).1 + 0
                = (π.1 v.1).1 + (π.2.1 v.1).1 + (π.2.2.1 v.1).1 + (π.2.2.2 v.1).1 := by
                    rw [hw0_val, hp0_val]
              _ = v.1 := hsum
          simpa using h0.symm
        have hz_eq : zLift (π.2.1 v.1) = π.2.2.1 v.1 := by
          apply Φ_left.injective
          ext p
          have h0 := (mem_radicalOn_iff.mp v.2).2 p.1 Submodule.mem_top
          rw [hv_eq, LinearMap.BilinForm.add_left] at h0
          have hspec := hzLift_spec (π.2.1 v.1) p
          have hleft_p : (Φ_left (zLift (π.2.1 v.1))) p = S (zLift (π.2.1 v.1)).1 p.1 := rfl
          have hright_p : (Φ_left (π.2.2.1 v.1)) p = S (π.2.2.1 v.1).1 p.1 := rfl
          linarith
        ext
        dsimp only
        rw [hz_eq, ← hv_eq]
      right_inv := fun u ↦ by
        ext
        dsimp only
        let uU : U_ext := ⟨u.1, (mem_radicalOn_iff.mp u.2).1⟩
        have huniq := directSumProj4_unique hspan hdisjP hdisjJ₀ hdisjWU 0 uU (zLift uU) 0
        dsimp only at huniq
        have hvec : (0 : W₀).1 + uU.1 + (zLift uU).1 + (0 : P).1 = u.1 + (zLift uU).1 := by
          simp [uU]
        rw [← hvec]
        exact congr_arg Subtype.val huniq.2.1 }

/-- The isomorphism `radicalOnHyperbolicEquiv` sends `v = w₀ + u + z + p` to its
`U_ext`-component `u`. -/
theorem radicalOnHyperbolicEquiv_apply_of_decomp {S : LinearMap.BilinForm ℝ V}
    (hS : S.IsSymm) {W₀ U_ext J₀ P : Submodule ℝ V}
    (hspan : ⊤ = W₀ ⊔ U_ext ⊔ J₀ ⊔ P)
    (hdisjP : Disjoint (W₀ ⊔ U_ext ⊔ J₀) P)
    (horth : ∀ w ∈ W₀, ∀ u ∈ U_ext, S w u = 0)
    (hJ₀_fin : FiniteDimensional ℝ J₀)
    (hJ₀_orth : ∀ z ∈ J₀, ∀ x ∈ W₀ ⊔ U_ext ⊔ J₀, S z x = 0)
    (hP_fin : FiniteDimensional ℝ P)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ J₀)
    (hnondeg : ∀ z ∈ J₀, z ≠ 0 → ∃ p ∈ P, S z p ≠ 0)
    (hdisjJ₀ : Disjoint (W₀ ⊔ U_ext) J₀)
    (hdisjWU : Disjoint W₀ U_ext)
    (hradW₀ : radicalOn S W₀ = ⊥)
    (v : radicalOn S ⊤) (w₀ : W₀) (u : U_ext) (z : J₀) (p : P)
    (hv : v.1 = w₀.1 + u.1 + z.1 + p.1) :
    ((radicalOnHyperbolicEquiv hS hspan hdisjP horth hJ₀_fin hJ₀_orth hP_fin hdim
      hnondeg hdisjJ₀ hdisjWU hradW₀ v : radicalOn S U_ext) : V) = u.1 := by
  have huniq := directSumProj4_unique hspan hdisjP hdisjJ₀ hdisjWU w₀ u z p
  dsimp only at huniq
  rw [← hv] at huniq
  exact congr_arg Subtype.val huniq.2.1

/-- Under the direct-sum hypotheses of the hyperbolic isotropic-extension theorem, the nullity
of `S` on `V` equals its nullity on `U_ext`: `nullityOn S ⊤ = nullityOn S U_ext`. -/
theorem nullityOn_hyperbolic_extension {S : LinearMap.BilinForm ℝ V} (hS : S.IsSymm)
    {W₀ U_ext J₀ P : Submodule ℝ V}
    (hspan : ⊤ = W₀ ⊔ U_ext ⊔ J₀ ⊔ P)
    (hdisjP : Disjoint (W₀ ⊔ U_ext ⊔ J₀) P)
    (horth : ∀ w ∈ W₀, ∀ u ∈ U_ext, S w u = 0)
    (hJ₀_fin : FiniteDimensional ℝ J₀)
    (hJ₀_orth : ∀ z ∈ J₀, ∀ x ∈ W₀ ⊔ U_ext ⊔ J₀, S z x = 0)
    (hP_fin : FiniteDimensional ℝ P)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ J₀)
    (hnondeg : ∀ z ∈ J₀, z ≠ 0 → ∃ p ∈ P, S z p ≠ 0)
    (hdisjJ₀ : Disjoint (W₀ ⊔ U_ext) J₀)
    (hdisjWU : Disjoint W₀ U_ext)
    (hradW₀ : radicalOn S W₀ = ⊥) :
    nullityOn S ⊤ = nullityOn S U_ext :=
  (radicalOnHyperbolicEquiv hS hspan hdisjP horth hJ₀_fin hJ₀_orth hP_fin hdim hnondeg
    hdisjJ₀ hdisjWU hradW₀).finrank_eq

end HyperbolicExtension

section Witnesses

/-- Standard 2-dimensional hyperbolic plane bilinear form `S (x, y) (x', y') = x * y' + y * x'`
on `ℝ × ℝ`. -/
@[expose] noncomputable def hyperbolicPlaneBilin : LinearMap.BilinForm ℝ (ℝ × ℝ) :=
  LinearMap.mk₂ ℝ (fun p q : ℝ × ℝ ↦ p.1 * q.2 + p.2 * q.1)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

@[simp]
theorem hyperbolicPlaneBilin_apply (p q : ℝ × ℝ) :
    hyperbolicPlaneBilin p q = p.1 * q.2 + p.2 * q.1 := by
  simp [hyperbolicPlaneBilin]

/-- Symmetry of the 2-dimensional hyperbolic plane bilinear form. -/
theorem hyperbolicPlaneBilin_isSymm : hyperbolicPlaneBilin.IsSymm :=
  ⟨fun p q ↦ by simp only [hyperbolicPlaneBilin_apply]; ring⟩

/-- Positive witness: on the 2-dimensional hyperbolic plane `ℝ × ℝ`, the negative inertia index
is `1` and the nullity is `0`, verified via the codimension-one positive-definite criterion on
`H = ℝ ∙ (1, 1)` and `e₀ = (1, -1)`. -/
theorem negInertiaIndexOn_and_nullityOn_hyperbolicPlaneBilin :
    negInertiaIndexOn hyperbolicPlaneBilin ⊤ = 1 ∧
      nullityOn hyperbolicPlaneBilin ⊤ = 0 := by
  let H : Submodule ℝ (ℝ × ℝ) := Submodule.span ℝ {((1 : ℝ), (1 : ℝ))}
  let e₀ : ℝ × ℝ := (1, -1)
  have hH : ∀ h ∈ H, h ≠ 0 → 0 < hyperbolicPlaneBilin h h := by
    intro h hh hne
    rw [Submodule.mem_span_singleton] at hh
    obtain ⟨c, rfl⟩ := hh
    have hc : c ≠ 0 := fun hc0 ↦ hne (by simp [hc0])
    simp only [hyperbolicPlaneBilin_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one]
    have hsq : 0 < c * c := mul_self_pos.mpr hc
    linarith
  have hspan : (⊤ : Submodule ℝ (ℝ × ℝ)) = H ⊔ Submodule.span ℝ {e₀} := by
    symm
    rw [eq_top_iff]
    rintro ⟨x, y⟩ -
    rw [Submodule.mem_sup]
    refine ⟨((x + y) / 2) • ((1 : ℝ), (1 : ℝ)), Submodule.mem_span_singleton.mpr ⟨_, rfl⟩,
      ((x - y) / 2) • e₀, Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, ?_⟩
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, e₀] <;> ring
  have horth : ∀ h ∈ H, hyperbolicPlaneBilin e₀ h = 0 := by
    intro h hh
    rw [Submodule.mem_span_singleton] at hh
    obtain ⟨c, rfl⟩ := hh
    simp only [hyperbolicPlaneBilin_apply, e₀, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one]
    ring
  have he₀ : hyperbolicPlaneBilin e₀ e₀ < 0 := by
    simp only [hyperbolicPlaneBilin_apply, e₀]
    norm_num
  exact ⟨negInertiaIndexOn_eq_one_of_codim_one_posDef hH hspan he₀,
    nullityOn_eq_zero_of_codim_one_posDef hyperbolicPlaneBilin_isSymm hH hspan horth he₀⟩

/-- Negative/semidefinite degenerate witness: the bilinear form `S (x, y) (x', y') = x * x'` on
`ℝ × ℝ` has negative inertia index `0` and nullity `1`. -/
@[expose] noncomputable def posSemidefDegBilin : LinearMap.BilinForm ℝ (ℝ × ℝ) :=
  LinearMap.mk₂ ℝ (fun p q : ℝ × ℝ ↦ p.1 * q.1)
    (fun _ _ _ ↦ by simp only [Prod.fst_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, smul_eq_mul]; ring)

@[simp]
theorem posSemidefDegBilin_apply (p q : ℝ × ℝ) :
    posSemidefDegBilin p q = p.1 * q.1 := by
  simp [posSemidefDegBilin]

/-- On `posSemidefDegBilin`, `negInertiaIndexOn posSemidefDegBilin ⊤ = 0` and
`nullityOn posSemidefDegBilin ⊤ = 1`. -/
theorem negInertiaIndexOn_and_nullityOn_posSemidefDegBilin :
    negInertiaIndexOn posSemidefDegBilin ⊤ = 0 ∧
      nullityOn posSemidefDegBilin ⊤ = 1 := by
  have hind : negInertiaIndexOn posSemidefDegBilin ⊤ = 0 := by
    rw [← Nat.le_zero]
    refine negInertiaIndexOn_le_of_bddAbove fun W _ hWfin hWneg ↦ ?_
    have hbot : W = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      by_contra hne
      have hneg := hWneg u hu hne
      simp only [posSemidefDegBilin_apply] at hneg
      linarith [mul_self_nonneg u.1]
    rw [hbot, finrank_bot]
  have hrad : radicalOn posSemidefDegBilin ⊤ = Submodule.span ℝ {((0 : ℝ), (1 : ℝ))} := by
    ext ⟨x, y⟩
    simp only [mem_radicalOn_iff, Submodule.mem_top, true_and, posSemidefDegBilin_apply,
      Submodule.mem_span_singleton, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨y, ?_, rfl⟩
      have hx := h (1, 0) trivial
      linarith
    · rintro ⟨c, rfl, rfl⟩ q _
      ring
  have hnull : nullityOn posSemidefDegBilin ⊤ = 1 := by
    rw [nullityOn_def, hrad, finrank_span_singleton]
    simp
  exact ⟨hind, hnull⟩

end Witnesses

end LinearMap.BilinForm

end
