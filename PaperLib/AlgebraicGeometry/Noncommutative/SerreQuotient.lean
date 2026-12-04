/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Localization.Linear
public import PaperLib.AlgebraicGeometry.Noncommutative.ZhangTwist
public import TauCeti.Algebra.Category.GradedModuleCat.Abelian
public import TauCeti.LinearAlgebra.Graded.ExtendByZero

import Mathlib.Algebra.MonoidAlgebra.Grading
import TauCeti.Algebra.Category.GradedModuleCat.Concentrated
import TauCeti.Algebra.Category.GradedModuleCat.Shift
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-!
# Right-Bounded Graded Torsion and the Artin–Zhang Projective Quotient Category

Let `k` be a commutative ring and `A` a `ℤ`-graded `k`-algebra (`𝒜 : ℤ → Submodule k A`).
Following Artin and Zhang, this module develops the Serre class of right-bounded modules in
`TauCeti.GradedModuleCat 𝒜`, constructs the projective quotient category `Tail 𝒜` and its exact
additive localization functor `tailQ 𝒜`, proves Artin–Zhang tail isomorphisms and descent of
right-boundedness-preserving additive equivalences (`tailShift` and `tailZhangTwistEquiv`), and
gives `[Nontrivial]` separation witnesses over `k[X]`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `TauCeti.GradedModuleCat.isRightBounded`, `TauCeti.GradedModuleCat.IsTailTorsion`: right-bounded
  `ObjectProperty` and tail-torsion predicate on `GradedModuleCat 𝒜`.
* `TauCeti.GradedModuleCat.tailSubmodule`, `TauCeti.GradedModuleCat.tailObj`,
  `TauCeti.GradedModuleCat.tailι`: degree-`≥ d` tail submodule, graded object, and monomorphism.
* `TauCeti.GradedModuleCat.Tail`, `TauCeti.GradedModuleCat.tailQ`,
  `TauCeti.GradedModuleCat.instIsSerreClassIsRightBounded`,
  `TauCeti.GradedModuleCat.instAbelianTail`: projective quotient category `Tail 𝒜`, exact
  `k`-linear localization functor `tailQ 𝒜`, Serre class instance, and abelian structure.
* `TauCeti.GradedModuleCat.tailObjIso`, `TauCeti.GradedModuleCat.tailObjComparisonIso`,
  `TauCeti.GradedModuleCat.tailEquivOfGradedEquiv`, `TauCeti.GradedModuleCat.tailShift`,
  `TauCeti.GradedModuleCat.tailZhangTwistEquiv`: tail isomorphisms, equivalence descent, twisting
  shifts, and Zhang twist invariance of `Tail`.
* `TauCeti.GradedModuleCat.polynomialIntGrade`, `TauCeti.GradedModuleCat.polynomialQuotientXObj`:
  `ℤ`-grading on `k[X]` and degree-`0` quotient module `k[X] ⧸ (X)`.

## Main results

* `TauCeti.GradedModuleCat.isRightBounded_of_isZero`,
  `TauCeti.GradedModuleCat.isRightBounded_of_mono`,
  `TauCeti.GradedModuleCat.isRightBounded_of_epi`,
  `TauCeti.GradedModuleCat.isRightBounded_X₂_of_shortExact`,
  `TauCeti.GradedModuleCat.isRightBounded_shiftObj_iff`,
  `TauCeti.GradedModuleCat.isRightBounded_shiftPow_iff`: Serre class closure and shift invariance.
* `TauCeti.GradedModuleCat.isZero_tailQ_obj_iff`, `TauCeti.GradedModuleCat.mono_tailQ_map_iff`,
  `TauCeti.GradedModuleCat.epi_tailQ_map_iff`, `TauCeti.GradedModuleCat.isIso_tailQ_map_iff`,
  `TauCeti.GradedModuleCat.isTailTorsion_of_isRightBounded`: exactness and zero/isomorphism
  criteria in `Tail 𝒜`, plus tail-torsion implication.
* `TauCeti.GradedModuleCat.isIso_tailQ_map_of_piece_bijective`,
  `TauCeti.GradedModuleCat.isIso_tailQ_map_tailι`,
  `TauCeti.GradedModuleCat.tailEquivOfGradedEquivCommIso`,
  `TauCeti.GradedModuleCat.tailShiftCommIso`, `TauCeti.GradedModuleCat.tailZhangTwistCommIso`:
  Artin–Zhang tail isomorphism theorem and descended equivalence commutation isomorphisms.
* `TauCeti.GradedModuleCat.not_isZero_polynomialQuotientXObj`,
  `TauCeti.GradedModuleCat.isZero_tailQ_polynomialQuotientXObj`,
  `TauCeti.GradedModuleCat.not_isRightBounded_polynomialRegular`,
  `TauCeti.GradedModuleCat.not_isTailTorsion_polynomialRegular`,
  `TauCeti.GradedModuleCat.not_isZero_tailQ_polynomialRegular`: separation witnesses over `k[X]`.

## References

* M. Artin and J. J. Zhang, *Noncommutative projective schemes*, Adv. Math. 109 (1994),
  no. 2, 228–287, doi:10.1006/aima.1994.1087, MR1304753.
* P. Gabriel, *Des catégories abéliennes*, Bull. Soc. Math. France 90 (1962), 323–448,
  MR0232821.
-/

public section

namespace TauCeti.GradedModuleCat

open CategoryTheory Limits ZeroObject _root_.DirectSum

universe v w uk uA uB

/-! ### 1. Right-Bounded Graded Modules, Tail Torsion, and Degree-`≥ d` Tails -/

section Predicates

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]

/-- The `ObjectProperty` on `TauCeti.GradedModuleCat 𝒜` consisting of **right-bounded** graded
modules: those admitting `N : ℤ` with `M.grading.piece p = ⊥` for all `p ≥ N`. -/
@[expose]
def isRightBounded (𝒜 : ℤ → Submodule k A) : ObjectProperty (GradedModuleCat.{v} 𝒜) :=
  fun M ↦ ∃ N : ℤ, ∀ p : ℤ, N ≤ p → M.grading.piece p = ⊥

/-- Definitional formula for `TauCeti.GradedModuleCat.isRightBounded`. -/
theorem isRightBounded_def (𝒜 : ℤ → Submodule k A) (M : GradedModuleCat.{v} 𝒜) :
    isRightBounded 𝒜 M = (∃ N : ℤ, ∀ p : ℤ, N ≤ p → M.grading.piece p = ⊥) :=
  rfl

variable {𝒜 : ℤ → Submodule k A}

/-- Unfolding characterization of `TauCeti.GradedModuleCat.isRightBounded`. -/
@[grind =]
theorem isRightBounded_iff (M : GradedModuleCat.{v} 𝒜) :
    isRightBounded 𝒜 M ↔ ∃ N : ℤ, ∀ p : ℤ, N ≤ p → M.grading.piece p = ⊥ :=
  Iff.rfl

/-- An element `x` of a right-bounded graded module with cutoff `N` vanishes whenever `x` belongs
to `M.grading.piece p` with `N ≤ p`. -/
theorem eq_zero_of_mem_piece_of_le {M : GradedModuleCat.{v} 𝒜} {N p : ℤ}
    (hN : ∀ q : ℤ, N ≤ q → M.grading.piece q = ⊥) (hp : N ≤ p)
    {x : M} (hx : x ∈ M.grading.piece p) : x = 0 := by
  rwa [hN p hp, Submodule.mem_bot] at hx

/-- Any graded module concentrated in a single internal degree `p₀` is right-bounded (with cutoff
`p₀ + 1`). -/
theorem isRightBounded_of_concentrated {M : GradedModuleCat.{v} 𝒜} (p₀ : ℤ)
    (hM : ∀ q : ℤ, q ≠ p₀ → M.grading.piece q = ⊥) : isRightBounded 𝒜 M :=
  ⟨p₀ + 1, fun q hq ↦ hM q (by omega)⟩

/-- A graded `𝒜`-module `M` is **tail-torsion** if every element `x : M` is annihilated by all
homogeneous algebra elements of sufficiently high degree:
`∃ N : ℤ, ∀ m ≥ N, ∀ a ∈ 𝒜 m, a • x = 0`. -/
@[expose]
def IsTailTorsion (M : GradedModuleCat.{v} 𝒜) : Prop :=
  ∀ x : M, ∃ N : ℤ, ∀ m : ℤ, N ≤ m → ∀ a ∈ 𝒜 m, a • x = 0

/-- Definitional formula for `TauCeti.GradedModuleCat.IsTailTorsion`. -/
theorem isTailTorsion_def (M : GradedModuleCat.{v} 𝒜) :
    M.IsTailTorsion = (∀ x : M, ∃ N : ℤ, ∀ m : ℤ, N ≤ m → ∀ a ∈ 𝒜 m, a • x = 0) :=
  rfl

/-- Unfolding characterization of `TauCeti.GradedModuleCat.IsTailTorsion`. -/
@[grind =]
theorem isTailTorsion_iff (M : GradedModuleCat.{v} 𝒜) :
    M.IsTailTorsion ↔ ∀ x : M, ∃ N : ℤ, ∀ m : ℤ, N ≤ m → ∀ a ∈ 𝒜 m, a • x = 0 :=
  Iff.rfl

/-- Every right-bounded graded `𝒜`-module is tail-torsion, without assuming that `𝒜` vanishes
in negative degrees. -/
theorem isTailTorsion_of_isRightBounded {M : GradedModuleCat.{v} 𝒜}
    (hM : isRightBounded 𝒜 M) : M.IsTailTorsion := by
  classical
  obtain ⟨N₀, hN₀⟩ := hM
  intro x
  let S := (DirectSum.decompose M.grading.piece x).support
  by_cases hS : S.Nonempty
  · refine ⟨N₀ - S.min' hS, fun m hm a ha ↦ ?_⟩
    conv_lhs => rw [← DirectSum.sum_support_decompose M.grading.piece x]
    rw [Finset.smul_sum]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hqmin : S.min' hS ≤ q := Finset.min'_le S q hq
    have hmem := SetLike.GradedSMul.smul_mem (B := M.grading.piece) ha
      (DirectSum.decompose M.grading.piece x q).property
    rw [vadd_eq_add] at hmem
    exact eq_zero_of_mem_piece_of_le hN₀ (by omega : N₀ ≤ m + q) hmem
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hx0 : x = 0 := by
      simpa [S, hS] using (DirectSum.sum_support_decompose M.grading.piece x).symm
    exact ⟨0, fun _ _ _ _ ↦ by rw [hx0, smul_zero]⟩

/-- Isomorphic graded `𝒜`-modules simultaneously satisfy or fail `IsTailTorsion`. -/
theorem isTailTorsion_iff_of_iso {M N : GradedModuleCat.{v} 𝒜} (e : M ≅ N) :
    M.IsTailTorsion ↔ N.IsTailTorsion := by
  have aux : ∀ {P Q : GradedModuleCat.{v} 𝒜}, (P ≅ Q) → P.IsTailTorsion → Q.IsTailTorsion := by
    intro P Q i hP y
    obtain ⟨N₀, hN₀⟩ := hP (i.inv.hom y)
    refine ⟨N₀, fun m hm a ha ↦ ?_⟩
    have hid : i.hom.hom (i.inv.hom y) = y :=
      LinearMap.congr_fun (congrArg Hom.hom i.inv_hom_id) y
    simpa only [map_smul, map_zero, hid] using congrArg i.hom.hom (hN₀ m hm a ha)
  exact ⟨aux e, aux e.symm⟩

end Predicates

section DegreeTails

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [DirectSum.Decomposition 𝒜]

/-- For an internally `ℤ`-graded `k`-algebra `(A, 𝒜)` concentrated in nonnegative degrees
(`h𝒜 : ∀ n < 0, 𝒜 n = ⊥`), `tailSubmodule M h𝒜 d` is the **degree-`≥ d` tail**
`A`-submodule `M_{≥ d} = ⨁_{p ≥ d} M_p` consisting of elements whose homogeneous components in
degrees `< d` vanish. -/
noncomputable def tailSubmodule (M : GradedModuleCat.{v} 𝒜)
    (h𝒜 : ∀ n : ℤ, n < 0 → 𝒜 n = ⊥) (d : ℤ) : Submodule A M where
  carrier := {x : M | ∀ p : ℤ, p < d → DirectSum.decompose M.grading.piece x p = 0}
  zero_mem' _ _ := by simp
  add_mem' {x y} hx hy p hp := by simp [hx p hp, hy p hp]
  smul_mem' a x hx p hp := by
    classical
    refine Subtype.ext ?_
    rw [ZeroMemClass.coe_zero]
    conv_lhs => rw [← DirectSum.sum_support_decompose M.grading.piece x]
    rw [Finset.smul_sum, DirectSum.decompose_sum, DFinsupp.finsetSum_apply,
      AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have h := DirectSum.coe_decompose_smul_add_of_right_mem 𝒜 M.grading.piece
      (DirectSum.decompose M.grading.piece x q).property (a := a) (i := p - q)
    rw [sub_add_cancel] at h
    rw [h]
    rcases lt_or_ge q d with hqd | hqd
    · rw [congrArg Subtype.val (hx q hqd), ZeroMemClass.coe_zero, smul_zero]
    · have haq : (DirectSum.decompose 𝒜 a (p - q) : A) = 0 := by
        simpa only [h𝒜 (p - q) (by omega), Submodule.mem_bot] using
          (DirectSum.decompose 𝒜 a (p - q)).property
      rw [haq, zero_smul]

/-- Carrier characterization of `TauCeti.GradedModuleCat.tailSubmodule`. -/
theorem tailSubmodule_def (M : GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ n : ℤ, n < 0 → 𝒜 n = ⊥) (d : ℤ) :
    (M.tailSubmodule h𝒜 d : Set M) =
      {x : M | ∀ p : ℤ, p < d → DirectSum.decompose M.grading.piece x p = 0} :=
  (rfl)

/-- Membership in `M.tailSubmodule h𝒜 d` holds iff all homogeneous components of degree `< d`
vanish. -/
@[grind =]
theorem mem_tailSubmodule_iff (M : GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ n : ℤ, n < 0 → 𝒜 n = ⊥)
    (d : ℤ) (x : M) :
    x ∈ M.tailSubmodule h𝒜 d ↔
      ∀ p : ℤ, p < d → DirectSum.decompose M.grading.piece x p = 0 :=
  Iff.rfl

/-- Every homogeneous element of degree `p ≥ d` belongs to `M.tailSubmodule h𝒜 d`. -/
theorem mem_tailSubmodule_of_mem_piece (M : GradedModuleCat.{v} 𝒜)
    (h𝒜 : ∀ n : ℤ, n < 0 → 𝒜 n = ⊥) {d p : ℤ} (hp : d ≤ p) {x : M}
    (hx : x ∈ M.grading.piece p) : x ∈ M.tailSubmodule h𝒜 d :=
  fun _ hq ↦ Subtype.ext (DirectSum.decompose_of_mem_ne M.grading.piece hx (by omega))

/-- As `k`-submodules of `M`, `(M.tailSubmodule h𝒜 d).restrictScalars k` equals the supremum
`⨆ p ≥ d, M.grading.piece p`. -/
theorem tailSubmodule_restrictScalars_eq_iSup (M : GradedModuleCat.{v} 𝒜)
    (h𝒜 : ∀ n : ℤ, n < 0 → 𝒜 n = ⊥) (d : ℤ) :
    (M.tailSubmodule h𝒜 d).restrictScalars k = ⨆ (p : ℤ) (_ : d ≤ p), M.grading.piece p := by
  classical
  refine le_antisymm (fun x hx ↦ ?_)
    (iSup₂_le fun p hp x hx ↦ M.mem_tailSubmodule_of_mem_piece h𝒜 hp hx)
  have hx' : x ∈ M.tailSubmodule h𝒜 d := hx
  rw [← DirectSum.sum_support_decompose M.grading.piece x]
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  rcases lt_or_ge p d with hpd | hpd
  · rw [congrArg Subtype.val (hx' p hpd), ZeroMemClass.coe_zero]
    exact Submodule.zero_mem _
  · exact Submodule.mem_iSup_of_mem p
      (Submodule.mem_iSup_of_mem hpd (DirectSum.decompose M.grading.piece x p).property)

/-- Monotonicity of degree tails: if `d₁ ≤ d₂`, then `M_{≥ d₂} ≤ M_{≥ d₁}`. -/
theorem tailSubmodule_antitone (M : GradedModuleCat.{v} 𝒜)
    (h𝒜 : ∀ n : ℤ, n < 0 → 𝒜 n = ⊥) {d₁ d₂ : ℤ} (hd : d₁ ≤ d₂) :
    M.tailSubmodule h𝒜 d₂ ≤ M.tailSubmodule h𝒜 d₁ :=
  fun _ hx p hp ↦ hx p (lt_of_lt_of_le hp hd)

/-- The degree-`≥ d` tail `M.tailSubmodule h𝒜 d` is a homogeneous `A`-submodule of `M`. -/
theorem isHomogeneous_tailSubmodule (M : GradedModuleCat.{v} 𝒜)
    (h𝒜 : ∀ n : ℤ, n < 0 → 𝒜 n = ⊥) (d : ℤ) :
    DirectSum.SetLike.IsHomogeneous M.grading.piece (M.tailSubmodule h𝒜 d) := by
  intro q x hx p hp
  refine Subtype.ext ?_
  rw [ZeroMemClass.coe_zero]
  by_cases hqp : q = p
  · subst hqp
    rw [DirectSum.decompose_of_mem_same M.grading.piece
      (DirectSum.decompose M.grading.piece x q).property]
    exact congrArg Subtype.val (hx q hp)
  · exact DirectSum.decompose_of_mem_ne M.grading.piece
      (DirectSum.decompose M.grading.piece x q).property hqp

/-- The **degree-`≥ d` tail** `M_{≥ d}` bundled as an object of `GradedModuleCat 𝒜`. -/
noncomputable abbrev tailObj (M : GradedModuleCat.{v} 𝒜)
    (h𝒜 : ∀ n : ℤ, n < 0 → 𝒜 n = ⊥) (d : ℤ) : GradedModuleCat.{v} 𝒜 where
  carrier := M.tailSubmodule h𝒜 d
  isAddCommGroup := Submodule.addCommGroup _
  isModule := Submodule.module _
  isModuleBase := Submodule.module' _
  grading := M.grading.submodule (M.tailSubmodule h𝒜 d) (M.isHomogeneous_tailSubmodule h𝒜 d)
  gradedSMul := ⟨fun {_ _} _ _ ha hx ↦ by
    rw [InternalGrading.mem_submodule_piece] at hx ⊢
    exact SetLike.GradedSMul.smul_mem (B := M.grading.piece) ha hx⟩

/-- An element of `M.tailObj h𝒜 d` lies in degree `p` iff its underlying element of `M` does. -/
@[grind =]
theorem mem_tailObj_piece_iff (M : GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ n : ℤ, n < 0 → 𝒜 n = ⊥)
    (d p : ℤ) (x : M.tailObj h𝒜 d) :
    x ∈ (M.tailObj h𝒜 d).grading.piece p ↔ (x : M) ∈ M.grading.piece p :=
  InternalGrading.mem_submodule_piece ..

/-- In degrees `p < d`, the homogeneous piece of `M.tailObj h𝒜 d` vanishes. -/
theorem tailObj_piece_eq_bot_of_lt (M : GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ n : ℤ, n < 0 → 𝒜 n = ⊥)
    {d p : ℤ} (hp : p < d) : (M.tailObj h𝒜 d).grading.piece p = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ Subtype.ext ?_
  have hxM : (x : M) ∈ M.grading.piece p := (M.mem_tailObj_piece_iff h𝒜 d p x).mp hx
  rw [ZeroMemClass.coe_zero, ← DirectSum.decompose_of_mem_same M.grading.piece hxM]
  exact congrArg Subtype.val (x.property p hp)

/-- In degrees `p ≥ d`, the subtype inclusion maps `(M.tailObj h𝒜 d).grading.piece p` onto
`M.grading.piece p`. -/
theorem map_subtype_tailObj_piece_of_le (M : GradedModuleCat.{v} 𝒜)
    (h𝒜 : ∀ n : ℤ, n < 0 → 𝒜 n = ⊥) {d p : ℤ} (hp : d ≤ p) :
    ((M.tailObj h𝒜 d).grading.piece p).map
        ((M.tailSubmodule h𝒜 d).subtype.restrictScalars k) = M.grading.piece p := by
  ext y
  exact Submodule.mem_map.trans
    ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (M.mem_tailObj_piece_iff h𝒜 d p x).mp hx, fun hy ↦
      ⟨⟨y, M.mem_tailSubmodule_of_mem_piece h𝒜 hp hy⟩,
        (M.mem_tailObj_piece_iff h𝒜 d p _).mpr hy, rfl⟩⟩

/-- The canonical degree-zero monomorphism `ι_{M, d} : M_{≥ d} ⟶ M` embedding
`M.tailObj h𝒜 d` into `M`. -/
@[expose]
noncomputable def tailι (M : GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ n : ℤ, n < 0 → 𝒜 n = ⊥) (d : ℤ) :
    M.tailObj h𝒜 d ⟶ M :=
  ofHom (M.tailSubmodule h𝒜 d).subtype <| LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
    simpa only [add_zero, Submodule.subtype_apply] using (M.mem_tailObj_piece_iff h𝒜 d p x).mp hx

/-- Definitional formula for `TauCeti.GradedModuleCat.tailι`. -/
theorem tailι_def (M : GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ n : ℤ, n < 0 → 𝒜 n = ⊥) (d : ℤ) :
    M.tailι h𝒜 d = ofHom (M.tailSubmodule h𝒜 d).subtype
      (LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
        simpa only [add_zero, Submodule.subtype_apply] using
          (M.mem_tailObj_piece_iff h𝒜 d p x).mp hx) :=
  rfl

/-- The underlying `A`-linear map of `M.tailι h𝒜 d` is the submodule inclusion `subtype`. -/
@[simp, grind =]
theorem hom_tailι (M : GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ n : ℤ, n < 0 → 𝒜 n = ⊥) (d : ℤ) :
    (M.tailι h𝒜 d).hom = (M.tailSubmodule h𝒜 d).subtype :=
  rfl

/-- The canonical tail inclusion `M.tailι h𝒜 d` is a monomorphism in `GradedModuleCat 𝒜`. -/
instance instMonoTailι (M : GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ n : ℤ, n < 0 → 𝒜 n = ⊥) (d : ℤ) :
    Mono (M.tailι h𝒜 d) :=
  (mono_iff_injective (M.tailι h𝒜 d)).mpr Subtype.val_injective

end DegreeTails

/-! ### 2. Serre Class Closure, Shift Invariance, and the Projective Quotient Category `Tail` -/

section SerreQuotient

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A}

/-- Every zero object in `GradedModuleCat 𝒜` is right-bounded. -/
theorem isRightBounded_of_isZero {M : GradedModuleCat.{v} 𝒜} (hM : IsZero M) :
    isRightBounded 𝒜 M := by
  refine ⟨0, fun p _ ↦ (Submodule.eq_bot_iff _).mpr fun x _ ↦ ?_⟩
  have : Subsingleton M := ModuleCat.subsingleton_of_isZero (toModuleCat.map_isZero hM)
  exact Subsingleton.elim x 0

/-- Right-boundedness in `GradedModuleCat 𝒜` is closed under subobjects (`Mono`). -/
theorem isRightBounded_of_mono {M₁ M₂ : GradedModuleCat.{v} 𝒜} (f : M₁ ⟶ M₂) [Mono f]
    (h₂ : isRightBounded 𝒜 M₂) : isRightBounded 𝒜 M₁ := by
  obtain ⟨N, hN⟩ := h₂
  have hinj : Function.Injective f.hom := (mono_iff_injective f).mp inferInstance
  refine ⟨N, fun p hp ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_⟩
  exact hinj ((eq_zero_of_mem_piece_of_le hN hp (map_mem f hx)).trans (map_zero f.hom).symm)

/-- Right-boundedness in `GradedModuleCat 𝒜` is closed under quotients (`Epi`). -/
theorem isRightBounded_of_epi {M₂ M₃ : GradedModuleCat.{v} 𝒜} (g : M₂ ⟶ M₃) [Epi g]
    (h₂ : isRightBounded 𝒜 M₂) : isRightBounded 𝒜 M₃ := by
  obtain ⟨N, hN⟩ := h₂
  exact ⟨N, fun p hp ↦
    piece_eq_bot_of_surjective g ((epi_iff_surjective g).mp inferInstance) p (hN p hp)⟩

/-- Right-boundedness in `GradedModuleCat 𝒜` is closed under short exact extensions. -/
theorem isRightBounded_X₂_of_shortExact {S : ShortComplex (GradedModuleCat.{v} 𝒜)}
    (hS : S.ShortExact) (h₁ : isRightBounded 𝒜 S.X₁) (h₃ : isRightBounded 𝒜 S.X₃) :
    isRightBounded 𝒜 S.X₂ := by
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₃, hN₃⟩ := h₃
  have hex : Function.Exact S.f.hom S.g.hom := exact_iff.mp hS.exact
  refine ⟨max N₁ N₃, fun p hp ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := (hex x).mp
    (eq_zero_of_mem_piece_of_le hN₃ (le_of_max_le_right hp) (map_mem S.g hx))
  have hdec := S.f.isHomogeneous.map_decompose p y
  rw [add_zero, hy, DirectSum.decompose_of_mem_same S.X₂.grading.piece hx,
    eq_zero_of_mem_piece_of_le hN₁ (le_of_max_le_left hp)
      (DirectSum.decompose S.X₁.grading.piece y p).property,
    map_zero] at hdec
  exact hdec.symm

/-- Right-bounded graded `𝒜`-modules form a Serre class (`ObjectProperty.IsSerreClass`) in the
abelian category `GradedModuleCat 𝒜`. -/
instance instIsSerreClassIsRightBounded (𝒜 : ℤ → Submodule k A) :
    (isRightBounded.{v} 𝒜).IsSerreClass where
  exists_zero := ⟨0, isZero_zero _, isRightBounded_of_isZero (isZero_zero _)⟩
  prop_of_mono f _ h₂ := isRightBounded_of_mono f h₂
  prop_of_epi g _ h₂ := isRightBounded_of_epi g h₂
  prop_X₂_of_shortExact hS h₁ h₃ := isRightBounded_X₂_of_shortExact hS h₁ h₃

/-- Right-boundedness is invariant under every explicit internal grading shift `M.shiftObj s`. -/
theorem isRightBounded_shiftObj_iff (M : GradedModuleCat.{v} 𝒜) (s : ℤ) :
    isRightBounded 𝒜 (M.shiftObj s) ↔ isRightBounded 𝒜 M := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N - s, fun q hq ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_⟩
    have hx' : x ∈ (M.shiftObj s).grading.piece (q + s) := by
      rw [mem_shiftObj_piece_iff]
      simpa only [add_sub_cancel_right] using hx
    exact eq_zero_of_mem_piece_of_le hN (by omega : N ≤ q + s) hx'
  · rintro ⟨N, hN⟩
    refine ⟨N + s, fun p hp ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_⟩
    rw [mem_shiftObj_piece_iff] at hx
    exact eq_zero_of_mem_piece_of_le hN (by omega : N ≤ p - s) hx

/-- Right-boundedness is invariant under every integer power `(shift 𝒜) ^ s` of the grading-shift
autoequivalence. -/
theorem isRightBounded_shiftPow_iff (M : GradedModuleCat.{v} 𝒜) (s : ℤ) :
    isRightBounded 𝒜 (((shift 𝒜) ^ s).functor.obj M) ↔ isRightBounded 𝒜 M :=
  ((isRightBounded 𝒜).prop_iff_of_iso ((shiftPowIso 𝒜 s).app M)).trans
    (isRightBounded_shiftObj_iff M s)

/-- The **Artin–Zhang noncommutative projective quotient category** `Tail 𝒜`, defined as the
Serre localization of `GradedModuleCat 𝒜` at `(isRightBounded 𝒜).isoModSerre`. -/
@[expose]
def Tail (𝒜 : ℤ → Submodule k A) := (isRightBounded.{v} 𝒜).isoModSerre.Localization

/-- Definitional formula for `TauCeti.GradedModuleCat.Tail`. -/
theorem tail_def (𝒜 : ℤ → Submodule k A) :
    Tail.{v} 𝒜 = (isRightBounded.{v} 𝒜).isoModSerre.Localization :=
  rfl

/-- Category structure on `TauCeti.GradedModuleCat.Tail 𝒜`. -/
noncomputable instance instCategoryTail (𝒜 : ℤ → Submodule k A) : Category (Tail.{v} 𝒜) :=
  inferInstanceAs (Category (isRightBounded.{v} 𝒜).isoModSerre.Localization)

/-- The canonical localization functor `π_A : GradedModuleCat 𝒜 ⥤ Tail 𝒜`. -/
@[expose]
noncomputable def tailQ (𝒜 : ℤ → Submodule k A) : GradedModuleCat.{v} 𝒜 ⥤ Tail.{v} 𝒜 :=
  (isRightBounded.{v} 𝒜).isoModSerre.Q

/-- Definitional formula for `TauCeti.GradedModuleCat.tailQ`. -/
theorem tailQ_def (𝒜 : ℤ → Submodule k A) : tailQ.{v} 𝒜 = (isRightBounded.{v} 𝒜).isoModSerre.Q :=
  rfl

/-- `tailQ 𝒜` is a categorical localization functor for `(isRightBounded 𝒜).isoModSerre`. -/
instance instIsLocalizationTailQ (𝒜 : ℤ → Submodule k A) :
    (tailQ.{v} 𝒜).IsLocalization (isRightBounded.{v} 𝒜).isoModSerre :=
  inferInstanceAs
    ((isRightBounded.{v} 𝒜).isoModSerre.Q.IsLocalization (isRightBounded.{v} 𝒜).isoModSerre)

/-- Preadditive category structure on `Tail 𝒜` induced by calculus of fractions. -/
noncomputable instance instPreadditiveTail (𝒜 : ℤ → Submodule k A) : Preadditive (Tail.{v} 𝒜) :=
  inferInstanceAs (Preadditive (isRightBounded.{v} 𝒜).isoModSerre.Localization)

/-- The localization functor `tailQ 𝒜` is additive. -/
instance instAdditiveTailQ (𝒜 : ℤ → Submodule k A) : (tailQ.{v} 𝒜).Additive :=
  inferInstanceAs (isRightBounded.{v} 𝒜).isoModSerre.Q.Additive

/-- Canonical `k`-linear category structure on `Tail 𝒜`. -/
noncomputable instance instLinearTail (𝒜 : ℤ → Submodule k A) : Linear k (Tail.{v} 𝒜) :=
  Localization.linear k (tailQ.{v} 𝒜) (isRightBounded.{v} 𝒜).isoModSerre

/-- The localization functor `tailQ 𝒜` is `k`-linear. -/
noncomputable instance instLinearTailQ (𝒜 : ℤ → Submodule k A) : (tailQ.{v} 𝒜).Linear k :=
  Localization.functor_linear k (tailQ.{v} 𝒜) (isRightBounded.{v} 𝒜).isoModSerre

/-- Canonical `Abelian` category structure on `Tail 𝒜` via Gabriel's Serre-quotient localization
theorem (`ObjectProperty.SerreClassLocalization.abelian`). -/
noncomputable instance instAbelianTail (𝒜 : ℤ → Submodule k A) : Abelian (Tail.{v} 𝒜) :=
  ObjectProperty.SerreClassLocalization.abelian (tailQ.{v} 𝒜) (isRightBounded.{v} 𝒜)

/-- The localization functor `tailQ 𝒜` preserves finite limits (left exactness). -/
instance instPreservesFiniteLimitsTailQ (𝒜 : ℤ → Submodule k A) :
    PreservesFiniteLimits (tailQ.{v} 𝒜) :=
  ObjectProperty.SerreClassLocalization.preservesFiniteLimits
    (tailQ.{v} 𝒜) (isRightBounded.{v} 𝒜)

/-- The localization functor `tailQ 𝒜` preserves finite colimits (right exactness). -/
instance instPreservesFiniteColimitsTailQ (𝒜 : ℤ → Submodule k A) :
    PreservesFiniteColimits (tailQ.{v} 𝒜) :=
  ObjectProperty.SerreClassLocalization.preservesFiniteColimits
    (tailQ.{v} 𝒜) (isRightBounded.{v} 𝒜)

/-- An object `(tailQ 𝒜).obj M` is a zero object in `Tail 𝒜` if and only if `M` is
right-bounded in `GradedModuleCat 𝒜`. -/
@[simp]
theorem isZero_tailQ_obj_iff (M : GradedModuleCat.{v} 𝒜) :
    IsZero ((tailQ 𝒜).obj M) ↔ isRightBounded 𝒜 M :=
  ObjectProperty.SerreClassLocalization.isZero_obj_iff (tailQ 𝒜) (isRightBounded 𝒜) M

/-- A morphism `f : M ⟶ N` in `GradedModuleCat 𝒜` becomes a monomorphism in `Tail 𝒜` if and
only if `kernel f` is right-bounded. -/
theorem mono_tailQ_map_iff {M N : GradedModuleCat.{v} 𝒜} (f : M ⟶ N) :
    Mono ((tailQ 𝒜).map f) ↔ isRightBounded 𝒜 (kernel f) :=
  ObjectProperty.SerreClassLocalization.mono_map_iff (tailQ 𝒜) (isRightBounded 𝒜) f

/-- A morphism `f : M ⟶ N` in `GradedModuleCat 𝒜` becomes an epimorphism in `Tail 𝒜` if and
only if `cokernel f` is right-bounded. -/
theorem epi_tailQ_map_iff {M N : GradedModuleCat.{v} 𝒜} (f : M ⟶ N) :
    Epi ((tailQ 𝒜).map f) ↔ isRightBounded 𝒜 (cokernel f) :=
  ObjectProperty.SerreClassLocalization.epi_map_iff (tailQ 𝒜) (isRightBounded 𝒜) f

/-- A morphism `f : M ⟶ N` in `GradedModuleCat 𝒜` becomes an isomorphism in `Tail 𝒜` if and
only if both `kernel f` and `cokernel f` are right-bounded. -/
theorem isIso_tailQ_map_iff {M N : GradedModuleCat.{v} 𝒜} (f : M ⟶ N) :
    IsIso ((tailQ 𝒜).map f) ↔ isRightBounded 𝒜 (kernel f) ∧ isRightBounded 𝒜 (cokernel f) :=
  ObjectProperty.SerreClassLocalization.isIso_map_iff (tailQ 𝒜) (isRightBounded 𝒜) f

end SerreQuotient

/-! ### 3. Artin–Zhang Tail Isomorphisms and Descended Equivalences -/

section TailIsomorphisms

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A}

/-- If a morphism `f : M ⟶ N` in `GradedModuleCat 𝒜` is injective on `M.grading.piece p` for
all `p ≥ d`, then `kernel f` is right-bounded (without assuming `𝒜 n = ⊥` for `n < 0`). -/
theorem isRightBounded_kernel_of_piece_injective {M N : GradedModuleCat.{v} 𝒜} (f : M ⟶ N)
    (d : ℤ) (hinj : ∀ p : ℤ, d ≤ p → ∀ x ∈ M.grading.piece p, f.hom x = 0 → x = 0) :
    isRightBounded 𝒜 (kernel f) := by
  refine (isRightBounded 𝒜).prop_of_iso
    (limit.isoLimitCone ⟨kernelCone f, kernelIsLimit f⟩).symm ?_
  refine ⟨d, fun p hp ↦ (Submodule.eq_bot_iff _).mpr fun z hz ↦ ?_⟩
  rw [mem_kernelCone_pt_piece_iff] at hz
  exact Subtype.ext (hinj p hp z.val hz z.property)

/-- If a morphism `f : M ⟶ N` in `GradedModuleCat 𝒜` maps `M.grading.piece p` surjectively onto
`N.grading.piece p` for all `p ≥ d`, then `cokernel f` is right-bounded (without assuming
`𝒜 n = ⊥` for `n < 0`). -/
theorem isRightBounded_cokernel_of_piece_surjective {M N : GradedModuleCat.{v} 𝒜} (f : M ⟶ N)
    (d : ℤ)
    (hsurj : ∀ p : ℤ, d ≤ p →
      ∀ y ∈ N.grading.piece p, ∃ x ∈ M.grading.piece p, f.hom x = y) :
    isRightBounded 𝒜 (cokernel f) := by
  refine (isRightBounded 𝒜).prop_of_iso
    (colimit.isoColimitCocone ⟨cokernelCocone f, cokernelIsColimit f⟩).symm ?_
  refine ⟨d, fun p hp ↦ (Submodule.eq_bot_iff _).mpr fun z hz ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := (mem_cokernelCocone_pt_piece_iff f).mp hz
  obtain ⟨x, _, rfl⟩ := hsurj p hp y hy
  exact LinearMap.congr_fun (congrArg Hom.hom (comp_cokernelπ f)) x

/-- **Artin–Zhang tail isomorphism criterion**: any morphism `f : M ⟶ N` in
`GradedModuleCat 𝒜` inducing bijections `M_p → N_p` for all `p ≥ d` becomes an isomorphism in
`Tail 𝒜` (without assuming `𝒜 n = ⊥` for `n < 0`). -/
theorem isIso_tailQ_map_of_piece_bijective {M N : GradedModuleCat.{v} 𝒜} (f : M ⟶ N) (d : ℤ)
    (hf : (∀ p : ℤ, d ≤ p → ∀ x ∈ M.grading.piece p, f.hom x = 0 → x = 0) ∧
      (∀ p : ℤ, d ≤ p →
        ∀ y ∈ N.grading.piece p, ∃ x ∈ M.grading.piece p, f.hom x = y)) :
    IsIso ((tailQ 𝒜).map f) :=
  (isIso_tailQ_map_iff f).mpr
    ⟨isRightBounded_kernel_of_piece_injective f d hf.1,
      isRightBounded_cokernel_of_piece_surjective f d hf.2⟩

section NonnegTailIso

variable [DirectSum.Decomposition 𝒜]

/-- For a nonnegatively graded algebra `(A, 𝒜)`, the canonical tail inclusion
`M.tailι h𝒜 d : M.tailObj h𝒜 d ⟶ M` becomes an isomorphism in `Tail 𝒜`. -/
instance isIso_tailQ_map_tailι (M : GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ n : ℤ, n < 0 → 𝒜 n = ⊥)
    (d : ℤ) : IsIso ((tailQ 𝒜).map (M.tailι h𝒜 d)) :=
  isIso_tailQ_map_of_piece_bijective (M.tailι h𝒜 d) d
    ⟨fun _ _ _ _ hx ↦ Subtype.ext hx, fun p hp y hy ↦
      ⟨⟨y, M.mem_tailSubmodule_of_mem_piece h𝒜 hp hy⟩,
        (M.mem_tailObj_piece_iff h𝒜 d p _).mpr hy, rfl⟩⟩

/-- Canonical tail isomorphism in `Tail 𝒜` induced by `M.tailι h𝒜 d`. -/
@[expose]
noncomputable def tailObjIso (M : GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ n : ℤ, n < 0 → 𝒜 n = ⊥) (d : ℤ) :
    (tailQ 𝒜).obj (M.tailObj h𝒜 d) ≅ (tailQ 𝒜).obj M :=
  asIso ((tailQ 𝒜).map (M.tailι h𝒜 d))

/-- The forward morphism of `M.tailObjIso h𝒜 d` is `(tailQ 𝒜).map (M.tailι h𝒜 d)`. -/
@[simp]
theorem tailObjIso_hom (M : GradedModuleCat.{v} 𝒜) (h𝒜 : ∀ n : ℤ, n < 0 → 𝒜 n = ⊥) (d : ℤ) :
    (M.tailObjIso h𝒜 d).hom = (tailQ 𝒜).map (M.tailι h𝒜 d) :=
  rfl

/-- Comparison isomorphism in `Tail 𝒜` between two degree tails of `M`. -/
noncomputable def tailObjComparisonIso (M : GradedModuleCat.{v} 𝒜)
    (h𝒜 : ∀ n : ℤ, n < 0 → 𝒜 n = ⊥) (d₁ d₂ : ℤ) :
    (tailQ 𝒜).obj (M.tailObj h𝒜 d₁) ≅ (tailQ 𝒜).obj (M.tailObj h𝒜 d₂) :=
  M.tailObjIso h𝒜 d₁ ≪≫ (M.tailObjIso h𝒜 d₂).symm

/-- Explicit formula for `TauCeti.GradedModuleCat.tailObjComparisonIso`. -/
theorem tailObjComparisonIso_def (M : GradedModuleCat.{v} 𝒜)
    (h𝒜 : ∀ n : ℤ, n < 0 → 𝒜 n = ⊥) (d₁ d₂ : ℤ) :
    M.tailObjComparisonIso h𝒜 d₁ d₂ = M.tailObjIso h𝒜 d₁ ≪≫ (M.tailObjIso h𝒜 d₂).symm := by
  rfl

/-- Composing `M.tailObjComparisonIso h𝒜 d₁ d₂` with `M.tailObjIso h𝒜 d₂` recovers
`M.tailObjIso h𝒜 d₁`. -/
theorem tailObjComparisonIso_trans_tailObjIso (M : GradedModuleCat.{v} 𝒜)
    (h𝒜 : ∀ n : ℤ, n < 0 → 𝒜 n = ⊥) (d₁ d₂ : ℤ) :
    (M.tailObjComparisonIso h𝒜 d₁ d₂).hom ≫ (M.tailObjIso h𝒜 d₂).hom =
      (M.tailObjIso h𝒜 d₁).hom := by
  rw [tailObjComparisonIso_def, Iso.trans_hom, Category.assoc, Iso.symm_hom,
    (M.tailObjIso h𝒜 d₂).inv_hom_id, Category.comp_id]

end NonnegTailIso

end TailIsomorphisms

section EquivalenceDescent

variable {k : Type uk} [CommRing k]
variable {A : Type uA} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
variable {B : Type uB} [Ring B] [Algebra k B] {ℬ : ℤ → Submodule k B}

/-- An additive categorical equivalence `Φ : GradedModuleCat 𝒜 ≌ GradedModuleCat ℬ` that
preserves and reflects right-bounded objects also preserves and reflects isomorphisms modulo
right-bounded objects (`isoModSerre`). -/
theorem isoModSerre_map_iff_of_additive_equiv
    (Φ : GradedModuleCat.{v} 𝒜 ≌ GradedModuleCat.{w} ℬ) [Φ.functor.Additive]
    (hΦ : ∀ M : GradedModuleCat.{v} 𝒜,
      isRightBounded ℬ (Φ.functor.obj M) ↔ isRightBounded 𝒜 M)
    {M N : GradedModuleCat.{v} 𝒜} (f : M ⟶ N) :
    (isRightBounded.{w} ℬ).isoModSerre (Φ.functor.map f) ↔
      (isRightBounded.{v} 𝒜).isoModSerre f := by
  rw [ObjectProperty.isoModSerre_iff, ObjectProperty.isoModSerre_iff,
    ObjectProperty.monoModSerre_iff, ObjectProperty.monoModSerre_iff,
    ObjectProperty.epiModSerre_iff, ObjectProperty.epiModSerre_iff]
  exact and_congr
    (((isRightBounded ℬ).prop_iff_of_iso (PreservesKernel.iso Φ.functor f).symm).trans
      (hΦ (kernel f)))
    (((isRightBounded ℬ).prop_iff_of_iso (PreservesCokernel.iso Φ.functor f).symm).trans
      (hΦ (cokernel f)))

private theorem isInvertedBy_tailQ_of_additive_equiv
    (Φ : GradedModuleCat.{v} 𝒜 ≌ GradedModuleCat.{w} ℬ) [Φ.functor.Additive]
    (hΦ : ∀ M : GradedModuleCat.{v} 𝒜, isRightBounded ℬ (Φ.functor.obj M) ↔ isRightBounded 𝒜 M) :
    (isRightBounded.{v} 𝒜).isoModSerre.IsInvertedBy (Φ.functor ⋙ tailQ ℬ) :=
  fun _ _ f hf ↦ Localization.inverts (tailQ ℬ) (isRightBounded ℬ).isoModSerre _
    ((isoModSerre_map_iff_of_additive_equiv Φ hΦ f).mpr hf)

/-- **Descent of additive equivalences to projective quotient categories**: any additive
equivalence `Φ : GradedModuleCat 𝒜 ≌ GradedModuleCat ℬ` preserving and reflecting
right-boundedness descends across `tailQ` to an equivalence `Tail 𝒜 ≌ Tail ℬ`. -/
noncomputable def tailEquivOfGradedEquiv
    (Φ : GradedModuleCat.{v} 𝒜 ≌ GradedModuleCat.{w} ℬ) [Φ.functor.Additive]
    (hΦ : ∀ M : GradedModuleCat.{v} 𝒜, isRightBounded ℬ (Φ.functor.obj M) ↔ isRightBounded 𝒜 M) :
    Tail.{v} 𝒜 ≌ Tail.{w} ℬ := by
  have hΦ_inv : ∀ N : GradedModuleCat.{w} ℬ,
      isRightBounded 𝒜 (Φ.inverse.obj N) ↔ isRightBounded ℬ N := fun N ↦
    (hΦ (Φ.inverse.obj N)).symm.trans ((isRightBounded ℬ).prop_iff_of_iso (Φ.counitIso.app N))
  have : Φ.symm.functor.Additive := inferInstanceAs Φ.inverse.Additive
  have hinv₁ := isInvertedBy_tailQ_of_additive_equiv Φ hΦ
  have hinv₂ := isInvertedBy_tailQ_of_additive_equiv Φ.symm hΦ_inv
  let G' : Tail.{v} 𝒜 ⥤ Tail.{w} ℬ := Localization.lift (Φ.functor ⋙ tailQ ℬ) hinv₁ (tailQ 𝒜)
  let F' : Tail.{w} ℬ ⥤ Tail.{v} 𝒜 := Localization.lift (Φ.inverse ⋙ tailQ 𝒜) hinv₂ (tailQ ℬ)
  have α : (Φ.functor ⋙ tailQ ℬ) ⋙ F' ≅ tailQ 𝒜 :=
    Functor.associator Φ.functor (tailQ ℬ) F' ≪≫
      Functor.isoWhiskerLeft Φ.functor (Localization.fac (Φ.inverse ⋙ tailQ 𝒜) hinv₂ (tailQ ℬ)) ≪≫
      (Functor.associator Φ.functor Φ.inverse (tailQ 𝒜)).symm ≪≫
      Functor.isoWhiskerRight Φ.unitIso.symm (tailQ 𝒜) ≪≫ Functor.leftUnitor (tailQ 𝒜)
  have β : (Φ.inverse ⋙ tailQ 𝒜) ⋙ G' ≅ tailQ ℬ :=
    Functor.associator Φ.inverse (tailQ 𝒜) G' ≪≫
      Functor.isoWhiskerLeft Φ.inverse (Localization.fac (Φ.functor ⋙ tailQ ℬ) hinv₁ (tailQ 𝒜)) ≪≫
      (Functor.associator Φ.inverse Φ.functor (tailQ ℬ)).symm ≪≫
      Functor.isoWhiskerRight Φ.counitIso (tailQ ℬ) ≪≫ Functor.leftUnitor (tailQ ℬ)
  exact Localization.equivalence (tailQ 𝒜) (isRightBounded 𝒜).isoModSerre
    (tailQ ℬ) (isRightBounded ℬ).isoModSerre
    (Φ.functor ⋙ tailQ ℬ) G' (Φ.inverse ⋙ tailQ 𝒜) F' α β

/-- Canonical natural isomorphism witnessing that `tailEquivOfGradedEquiv Φ hΦ` commutes with the
localization functors `tailQ 𝒜` and `tailQ ℬ`. -/
noncomputable def tailEquivOfGradedEquivCommIso
    (Φ : GradedModuleCat.{v} 𝒜 ≌ GradedModuleCat.{w} ℬ) [Φ.functor.Additive]
    (hΦ : ∀ M : GradedModuleCat.{v} 𝒜, isRightBounded ℬ (Φ.functor.obj M) ↔ isRightBounded 𝒜 M) :
    tailQ 𝒜 ⋙ (tailEquivOfGradedEquiv Φ hΦ).functor ≅ Φ.functor ⋙ tailQ ℬ :=
  Localization.fac (Φ.functor ⋙ tailQ ℬ) (isInvertedBy_tailQ_of_additive_equiv Φ hΦ) (tailQ 𝒜)

/-- The forward functor of `tailEquivOfGradedEquiv Φ hΦ` is additive. -/
instance instAdditiveTailEquivOfGradedEquivFunctor
    (Φ : GradedModuleCat.{v} 𝒜 ≌ GradedModuleCat.{w} ℬ) [Φ.functor.Additive]
    (hΦ : ∀ M : GradedModuleCat.{v} 𝒜, isRightBounded ℬ (Φ.functor.obj M) ↔ isRightBounded 𝒜 M) :
    (tailEquivOfGradedEquiv Φ hΦ).functor.Additive :=
  (Localization.functor_additive_iff (tailQ 𝒜) (isRightBounded 𝒜).isoModSerre _).mpr
    (Functor.additive_of_iso (tailEquivOfGradedEquivCommIso Φ hΦ).symm)

/-- Explicit internal shift by `s : ℤ` packaged as an autoequivalence of `GradedModuleCat 𝒜`,
with quasi-inverse `shiftFunctor (-s)`. -/
@[expose]
def shiftEquiv (𝒜 : ℤ → Submodule k A) (s : ℤ) :
    GradedModuleCat.{v} 𝒜 ≌ GradedModuleCat.{v} 𝒜 where
  functor := shiftFunctor (𝒜 := 𝒜) s
  inverse := shiftFunctor (𝒜 := 𝒜) (-s)
  unitIso := NatIso.ofComponents (fun M ↦ isoMk (LinearEquiv.refl A M) fun _ _ ↦ by simp)
    fun _ ↦ by ext; rfl
  counitIso := NatIso.ofComponents (fun M ↦ isoMk (LinearEquiv.refl A M) fun _ _ ↦ by simp)
    fun _ ↦ by ext; rfl
  functor_unitIso_comp _ := by ext; rfl

/-- The forward functor of `shiftEquiv 𝒜 s` is `shiftFunctor s`. -/
@[simp]
theorem shiftEquiv_functor (𝒜 : ℤ → Submodule k A) (s : ℤ) :
    (shiftEquiv.{v} 𝒜 s).functor = shiftFunctor (𝒜 := 𝒜) s :=
  rfl

/-- The quasi-inverse functor of `shiftEquiv 𝒜 s` is `shiftFunctor (-s)`. -/
@[simp]
theorem shiftEquiv_inverse (𝒜 : ℤ → Submodule k A) (s : ℤ) :
    (shiftEquiv.{v} 𝒜 s).inverse = shiftFunctor (𝒜 := 𝒜) (-s) :=
  rfl

/-- The forward functor of `shiftEquiv 𝒜 s` is additive. -/
instance instAdditiveShiftEquivFunctor (𝒜 : ℤ → Submodule k A) (s : ℤ) :
    (shiftEquiv.{v} 𝒜 s).functor.Additive :=
  inferInstanceAs (shiftFunctor (𝒜 := 𝒜) s).Additive

/-- **Descended twisting autoequivalence** `𝒮_s : Tail 𝒜 ≌ Tail 𝒜` induced by the integer
grading shift `shiftFunctor s : M ↦ M{s}` on `GradedModuleCat 𝒜`. -/
noncomputable def tailShift (𝒜 : ℤ → Submodule k A) (s : ℤ) :
    Tail.{v} 𝒜 ≌ Tail.{v} 𝒜 :=
  tailEquivOfGradedEquiv (shiftEquiv.{v} 𝒜 s) fun M ↦ isRightBounded_shiftObj_iff M s

/-- Natural isomorphism intertwining the descended shift autoequivalence `tailShift 𝒜 s` with
the explicit internal grading shift `shiftFunctor s`. -/
noncomputable def tailShiftCommIso (𝒜 : ℤ → Submodule k A) (s : ℤ) :
    tailQ.{v} 𝒜 ⋙ (tailShift.{v} 𝒜 s).functor ≅
      shiftFunctor (𝒜 := 𝒜) s ⋙ tailQ.{v} 𝒜 :=
  tailEquivOfGradedEquivCommIso (shiftEquiv.{v} 𝒜 s) fun M ↦ isRightBounded_shiftObj_iff M s

/-- Natural isomorphism intertwining `tailShift 𝒜 s` with the `s`-th integer power of
`shift 𝒜`. -/
noncomputable def tailShiftCommShiftPowIso (𝒜 : ℤ → Submodule k A) (s : ℤ) :
    tailQ.{v} 𝒜 ⋙ (tailShift.{v} 𝒜 s).functor ≅
      ((shift 𝒜) ^ s).functor ⋙ tailQ.{v} 𝒜 :=
  tailShiftCommIso.{v} 𝒜 s ≪≫
    Functor.isoWhiskerRight (shiftPowIso 𝒜 s).symm (tailQ.{v} 𝒜)


section ZhangTwistTail

variable [GradedAlgebra 𝒜] (τ : ℤ → (A ≃ₗ[k] A)) [GradedAlgebra.IsInvertibleZhangTwist 𝒜 τ]

/-- Zhang's graded module functor preserves and reflects right-boundedness. -/
theorem isRightBounded_zhangTwistGradedModuleFunctor_iff (M : GradedModuleCat.{v} 𝒜) :
    isRightBounded (GradedAlgebra.zhangTwistPiece 𝒜 (fun n ↦ (τ n).toLinearMap))
      ((zhangTwistGradedModuleFunctor.{v} τ).obj M) ↔ isRightBounded 𝒜 M :=
  Iff.rfl

/-- The forward functor of `zhangTwistGradedModuleEquiv τ` is additive. -/
instance instAdditiveZhangTwistGradedModuleEquivFunctor :
    (zhangTwistGradedModuleEquiv.{v} (𝒜 := 𝒜) τ).functor.Additive :=
  inferInstanceAs (zhangTwistGradedModuleFunctor.{v} (𝒜 := 𝒜) τ).Additive

/-- **Invariance of `Tail` under Invertible Zhang Twists**: Zhang's equivalence descends across
`tailQ` to an equivalence `Tail 𝒜 ≌ Tail (zhangTwistPiece 𝒜 τ)` of projective quotients. -/
noncomputable def tailZhangTwistEquiv :
    Tail.{v} 𝒜 ≌ Tail.{v} (GradedAlgebra.zhangTwistPiece 𝒜 (fun n ↦ (τ n).toLinearMap)) :=
  tailEquivOfGradedEquiv (zhangTwistGradedModuleEquiv.{v} τ) fun _ ↦ Iff.rfl

/-- Natural isomorphism intertwining `tailZhangTwistEquiv τ` with `zhangTwistGradedModuleFunctor`
across `tailQ`. -/
noncomputable def tailZhangTwistCommIso :
    tailQ.{v} 𝒜 ⋙ (tailZhangTwistEquiv.{v} τ).functor ≅
      zhangTwistGradedModuleFunctor.{v} τ ⋙
        tailQ.{v} (GradedAlgebra.zhangTwistPiece 𝒜 (fun n ↦ (τ n).toLinearMap)) :=
  tailEquivOfGradedEquivCommIso (zhangTwistGradedModuleEquiv.{v} τ) fun _ ↦ Iff.rfl

end ZhangTwistTail

end EquivalenceDescent

/-! ### 4. Separation in the Projective Quotient Category over `Polynomial k` -/

section PolynomialSeparation

variable (k : Type uk) [CommRing k]

/-- The standard `ℕ`-grading on `Polynomial k`, whose degree-`n` piece is the `k`-submodule
`LinearMap.range (Polynomial.monomial n)` spanned by `X ^ n`. -/
@[expose]
noncomputable def polynomialNatGrade (n : ℕ) : Submodule k (Polynomial k) :=
  LinearMap.range (Polynomial.monomial n)

/-- Definitional formula for `TauCeti.GradedModuleCat.polynomialNatGrade`. -/
theorem polynomialNatGrade_def (n : ℕ) :
    polynomialNatGrade k n = LinearMap.range (Polynomial.monomial n) :=
  rfl

/-- A polynomial belongs to `polynomialNatGrade k n` iff it is a monomial of degree `n`. -/
@[simp, grind =]
theorem mem_polynomialNatGrade_iff (n : ℕ) (f : Polynomial k) :
    f ∈ polynomialNatGrade k n ↔ ∃ c : k, Polynomial.monomial n c = f :=
  LinearMap.mem_range

/-- The standard nonnegative `ℤ`-grading on `Polynomial k`:
`LinearMap.range (Polynomial.monomial n.toNat)` for `0 ≤ n` and `⊥` for `n < 0`. -/
@[expose]
noncomputable def polynomialIntGrade : ℤ → Submodule k (Polynomial k) :=
  Graded.extendByZero (polynomialNatGrade k)

/-- Definitional formula for `TauCeti.GradedModuleCat.polynomialIntGrade`. -/
theorem polynomialIntGrade_def :
    polynomialIntGrade k = Graded.extendByZero (polynomialNatGrade k) :=
  rfl

/-- On natural degrees `n : ℕ`, `polynomialIntGrade k n` equals
`LinearMap.range (Polynomial.monomial n)`. -/
@[simp, grind =]
theorem polynomialIntGrade_natCast (n : ℕ) :
    polynomialIntGrade k n = LinearMap.range (Polynomial.monomial n) :=
  Graded.extendByZero_natCast _ n

/-- On negative integer degrees `n < 0`, `polynomialIntGrade k n` vanishes. -/
@[simp]
theorem polynomialIntGrade_of_neg {n : ℤ} (hn : n < 0) :
    polynomialIntGrade k n = ⊥ :=
  Graded.extendByZero_of_neg _ hn

/-- Explicit formula for `polynomialIntGrade k n` in nonnegative integer degrees `0 ≤ n`. -/
theorem polynomialIntGrade_of_nonneg {n : ℤ} (hn : 0 ≤ n) :
    polynomialIntGrade k n = LinearMap.range (Polynomial.monomial n.toNat) := by
  lift n to ℕ using hn
  simp

private theorem polynomialNatGrade_eq_map_grade (n : ℕ) :
    polynomialNatGrade k n = AddMonoidAlgebra.grade k n := by
  ext f
  simp only [mem_polynomialNatGrade_iff, AddMonoidAlgebra.mem_grade_iff']
  rfl

private theorem isInternal_polynomialNatGrade :
    DirectSum.IsInternal (polynomialNatGrade k) := by
  have hpiece : AddMonoidAlgebra.grade k = polynomialNatGrade k :=
    funext fun n ↦ (polynomialNatGrade_eq_map_grade k n).symm
  exact hpiece ▸ AddMonoidAlgebra.grade.isInternal

/-- Canonical `ℕ`-indexed `GradedAlgebra` instance on `Polynomial k` for
`polynomialNatGrade k`. -/
@[instance_reducible]
noncomputable def polynomialNatGradedAlgebra : GradedAlgebra (polynomialNatGrade k) :=
  { (isInternal_polynomialNatGrade k).chooseDecomposition with
    one_mem := ⟨1, Polynomial.monomial_zero_one⟩
    mul_mem := fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦
      ⟨a * b, by rw [← ha, ← hb, Polynomial.monomial_mul_monomial]⟩ }

/-- Canonical `ℤ`-indexed `GradedAlgebra` instance on `Polynomial k` for
`polynomialIntGrade k`. -/
@[instance_reducible]
noncomputable def polynomialIntGradedAlgebra : GradedAlgebra (polynomialIntGrade k) :=
  let _ := polynomialNatGradedAlgebra k
  Graded.gradedAlgebraExtendByZero (polynomialNatGrade k)

attribute [local instance] polynomialIntGradedAlgebra

/-- For every `p : ℕ`, `Polynomial.X ^ p` has degree `p` in `polynomialIntGrade k`. -/
theorem X_pow_mem_polynomialIntGrade (p : ℕ) :
    (Polynomial.X ^ p : Polynomial k) ∈ polynomialIntGrade k p := by
  rw [polynomialIntGrade_natCast, LinearMap.mem_range]
  exact ⟨1, Polynomial.monomial_one_right_eq_X_pow p⟩

/-- `Polynomial.X` has degree `1` in `polynomialIntGrade k`. -/
theorem X_mem_polynomialIntGrade_one :
    (Polynomial.X : Polynomial k) ∈ polynomialIntGrade k 1 := by
  simpa using X_pow_mem_polynomialIntGrade k 1

/-- The principal ideal `(X)` in `Polynomial k` is a homogeneous submodule with respect to
`(InternalGrading.ofDecomposition (polynomialIntGrade k)).piece`. -/
theorem isHomogeneous_span_X_polynomial :
    DirectSum.SetLike.IsHomogeneous
      (InternalGrading.ofDecomposition (polynomialIntGrade k)).piece
      (Ideal.span {(Polynomial.X : Polynomial k)}) :=
  (InternalGrading.isHomogeneous_ofDecomposition_piece_iff (polynomialIntGrade k)
    ((Ideal.span {(Polynomial.X : Polynomial k)} :
      Ideal (Polynomial k)).restrictScalars k)).mpr
    (Ideal.isHomogeneous_span_singleton (polynomialIntGrade k)
      ⟨1, X_mem_polynomialIntGrade_one k⟩)

/-- The induced quotient internal `ℤ`-grading on `Polynomial k ⧸ Ideal.span {Polynomial.X}`. -/
@[expose]
noncomputable def polynomialQuotientXGrading :
    InternalGrading k (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k)}) ℤ :=
  (InternalGrading.ofDecomposition (polynomialIntGrade k)).quotient
    (Ideal.span {(Polynomial.X : Polynomial k)})
    (isHomogeneous_span_X_polynomial k)

/-- Membership in the degree-`p` piece of `polynomialQuotientXGrading k` holds iff `y` lifts to a
degree-`p` polynomial in `polynomialIntGrade k p`. -/
@[grind =]
theorem mem_polynomialQuotientXGrading_piece_iff (p : ℤ)
    (y : Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k)}) :
    y ∈ (polynomialQuotientXGrading k).piece p ↔
      ∃ f ∈ polynomialIntGrade k p, Submodule.Quotient.mk f = y := by
  rw [polynomialQuotientXGrading, InternalGrading.mem_quotient_piece_iff,
    InternalGrading.ofDecomposition_piece]

/-- The degree-`0` quotient graded `k[X]`-module `k[X] ⧸ (X)` bundled in
`GradedModuleCat (polynomialIntGrade k)`. -/
noncomputable abbrev polynomialQuotientXObj :
    GradedModuleCat.{uk} (polynomialIntGrade k) where
  carrier := Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k)}
  grading := polynomialQuotientXGrading k
  gradedSMul := ⟨fun {_ _} a _ ha hy ↦ by
    obtain ⟨f, hf, rfl⟩ := (mem_polynomialQuotientXGrading_piece_iff k _ _).mp hy
    exact (mem_polynomialQuotientXGrading_piece_iff k _ _).mpr
      ⟨a * f, SetLike.GradedMul.mul_mem ha hf, rfl⟩⟩

/-- `polynomialQuotientXObj k` (`k[X] ⧸ (X)`) is concentrated in internal degree `0`: every piece
of degree `p ≠ 0` vanishes. -/
theorem polynomialQuotientXObj_piece_eq_bot_of_ne_zero {p : ℤ} (hp : p ≠ 0) :
    (polynomialQuotientXObj k).grading.piece p = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨f, hf, rfl⟩ := (mem_polynomialQuotientXGrading_piece_iff k p y).mp hy
  rcases lt_or_ge p 0 with hneg | hpos
  · rw [polynomialIntGrade_of_neg k hneg, Submodule.mem_bot] at hf
    simp [hf]
  · lift p to ℕ using hpos
    rw [polynomialIntGrade_natCast, LinearMap.mem_range] at hf
    obtain ⟨c, rfl⟩ := hf
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    exact ⟨Polynomial.monomial m c, by
      rw [← Polynomial.monomial_one_one_eq_X, Polynomial.monomial_mul_monomial, one_mul,
        Nat.add_comm 1 m]⟩

/-- The degree-`0` piece of `polynomialQuotientXObj k` is the entire underlying module. -/
theorem polynomialQuotientXObj_piece_zero_eq_top :
    (polynomialQuotientXObj k).grading.piece 0 = ⊤ :=
  piece_eq_top_of_concentrated fun _ hq ↦ polynomialQuotientXObj_piece_eq_bot_of_ne_zero k hq

/-- Positive-degree scalars annihilate `polynomialQuotientXObj k`. -/
theorem positive_smul_polynomialQuotientXObj_eq_bot :
    (⨆ (i : ℤ) (_ : 0 < i), polynomialIntGrade k i) •
        (⊤ : Submodule k (polynomialQuotientXObj k)) = ⊥ :=
  positive_smul_top_eq_bot_of_concentrated (polynomialQuotientXObj k) 0
    fun _ hq ↦ polynomialQuotientXObj_piece_eq_bot_of_ne_zero k hq

/-- Over any `[Nontrivial k]`, `polynomialQuotientXObj k` (`k[X] ⧸ (X)`) has a nontrivial
underlying carrier (`1 ≠ 0` modulo `(X)`). -/
theorem nontrivial_polynomialQuotientXObj [Nontrivial k] :
    Nontrivial (polynomialQuotientXObj k) := by
  refine ⟨⟨Submodule.Quotient.mk (1 : Polynomial k), 0, fun h ↦ ?_⟩⟩
  rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at h
  obtain ⟨g, hg⟩ := h
  simpa using congrArg (fun p : Polynomial k ↦ p.coeff 0) hg

/-- Over any `[Nontrivial k]`, `polynomialQuotientXObj k` (`k[X] ⧸ (X)`) is not a zero object in
`GradedModuleCat (polynomialIntGrade k)`. -/
theorem not_isZero_polynomialQuotientXObj [Nontrivial k] :
    ¬ IsZero (polynomialQuotientXObj k) := by
  intro hZ
  have : Subsingleton (polynomialQuotientXObj k) :=
    ModuleCat.subsingleton_of_isZero (toModuleCat.map_isZero hZ)
  have := nontrivial_polynomialQuotientXObj k
  exact false_of_nontrivial_of_subsingleton (polynomialQuotientXObj k)

/-- `polynomialQuotientXObj k` (`k[X] ⧸ (X)`) is right-bounded in
`GradedModuleCat (polynomialIntGrade k)`. -/
theorem isRightBounded_polynomialQuotientXObj :
    isRightBounded (polynomialIntGrade k) (polynomialQuotientXObj k) :=
  isRightBounded_of_concentrated 0 fun _ hq ↦ polynomialQuotientXObj_piece_eq_bot_of_ne_zero k hq

/-- `polynomialQuotientXObj k` (`k[X] ⧸ (X)`) is tail-torsion in
`GradedModuleCat (polynomialIntGrade k)`. -/
theorem isTailTorsion_polynomialQuotientXObj :
    (polynomialQuotientXObj k).IsTailTorsion :=
  isTailTorsion_of_isRightBounded (isRightBounded_polynomialQuotientXObj k)

/-- The image of `polynomialQuotientXObj k` (`k[X] ⧸ (X)`) in `Tail (polynomialIntGrade k)` is a
zero object. -/
theorem isZero_tailQ_polynomialQuotientXObj :
    IsZero ((tailQ (polynomialIntGrade k)).obj (polynomialQuotientXObj k)) :=
  (isZero_tailQ_obj_iff (polynomialQuotientXObj k)).mpr (isRightBounded_polynomialQuotientXObj k)

/-- In the regular graded `k[X]`-module `regular (𝒜 := polynomialIntGrade k)`, `X ^ p.toNat` lies
in the degree-`p` piece for every `p ≥ 0`. -/
theorem X_pow_mem_polynomialRegular_piece {p : ℤ} (hp : 0 ≤ p) :
    (Polynomial.X ^ p.toNat : regular (𝒜 := polynomialIntGrade k)) ∈
      (regular (𝒜 := polynomialIntGrade k)).grading.piece p := by
  rw [InternalGrading.ofDecomposition_piece, polynomialIntGrade_of_nonneg k hp,
    LinearMap.mem_range]
  exact ⟨1, Polynomial.monomial_one_right_eq_X_pow p.toNat⟩

/-- Over any `[Nontrivial k]`, `X ^ n` is nonzero in the regular graded module of `k[X]`. -/
theorem X_pow_ne_zero_polynomialRegular [Nontrivial k] (n : ℕ) :
    (Polynomial.X ^ n : regular (𝒜 := polynomialIntGrade k)) ≠ 0 := by
  intro h
  have hc := congrArg (fun f : Polynomial k ↦ f.coeff n) h
  simp at hc

/-- Over any `[Nontrivial k]`, the regular graded `k[X]`-module is not right-bounded. -/
theorem not_isRightBounded_polynomialRegular [Nontrivial k] :
    ¬ isRightBounded (polynomialIntGrade k) (regular (𝒜 := polynomialIntGrade k)) := by
  rintro ⟨N, hN⟩
  exact X_pow_ne_zero_polynomialRegular k (max N 0).toNat
    (eq_zero_of_mem_piece_of_le hN (le_max_left N 0)
      (X_pow_mem_polynomialRegular_piece k (le_max_right N 0)))

/-- Over any `[Nontrivial k]`, the regular graded `k[X]`-module is not tail-torsion. -/
theorem not_isTailTorsion_polynomialRegular [Nontrivial k] :
    ¬ (regular (𝒜 := polynomialIntGrade k)).IsTailTorsion := by
  intro hT
  obtain ⟨N, hN⟩ := hT (1 : Polynomial k)
  have hmem : (Polynomial.X ^ (max N 0).toNat : Polynomial k) ∈ polynomialIntGrade k (max N 0) := by
    simpa [InternalGrading.ofDecomposition_piece] using
      X_pow_mem_polynomialRegular_piece k (le_max_right N 0)
  have hkill := hN (max N 0) (le_max_left N 0) _ hmem
  rw [smul_eq_mul, mul_one] at hkill
  exact X_pow_ne_zero_polynomialRegular k (max N 0).toNat hkill

/-- Over any `[Nontrivial k]`, the image of the regular graded `k[X]`-module in
`Tail (polynomialIntGrade k)` is not a zero object. -/
theorem not_isZero_tailQ_polynomialRegular [Nontrivial k] :
    ¬ IsZero ((tailQ (polynomialIntGrade k)).obj (regular (𝒜 := polynomialIntGrade k))) := by
  rw [isZero_tailQ_obj_iff]
  exact not_isRightBounded_polynomialRegular k

end PolynomialSeparation

end TauCeti.GradedModuleCat
