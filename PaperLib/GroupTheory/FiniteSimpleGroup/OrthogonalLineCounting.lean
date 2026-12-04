module

public import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.QuadraticSign
public import PaperLib.GroupTheory.FiniteSimpleGroup.AschbacherSpaces
public import Mathlib.Basic.Real.Basic

import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.CharTwoClassification
import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.CharTwoPlanes
import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.CharTwoTransitivity
import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.QuadraticCounting
import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.Structure
import PaperLib.LinearAlgebra.QuadraticForm.CharTwoClassification
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.FieldTheory.SquareClassGroup.Basic
import TauCeti.FieldTheory.SquareClassGroup.Multiplicative
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic

/-!
# Isotropic and Nonsingular Lines, Counts, and Orthogonal Transitivity

This module develops $1$-subspace geometry, exact real-valued enumeration formulas, and orthogonal
transitivity on $1$-subspaces in finite-dimensional polar-nondegenerate quadratic spaces $(V, Q)$
over finite fields $K$, proved under standard Lean axioms:

1. **Line families**: `QuadraticForm.orthogonalIsotropicLines`,
   `QuadraticForm.orthogonalNonsingularLines`, `QuadraticForm.orthogonalSquareLines`, and
   `QuadraticForm.orthogonalNonsquareLines`, together with definitional and membership lemmas.
2. **Exact real-valued line counts**: `QuadraticForm.natCard_orthogonalIsotropicLines`,
   `QuadraticForm.natCard_orthogonalNonsingularLines`,
   `QuadraticForm.natCard_orthogonalSquareLines`, and
   `QuadraticForm.natCard_orthogonalNonsquareLines`.
3. **Transitivity of `Aschbacher.orthogonalSubgroup Q`**:
   `QuadraticForm.exists_orthogonalSubgroup_map_eq_isotropic`,
   `QuadraticForm.exists_orthogonalSubgroup_map_eq_nonsingular_charTwo`,
   `QuadraticForm.exists_orthogonalSubgroup_map_eq_square`, and
   `QuadraticForm.exists_orthogonalSubgroup_map_eq_nonsquare`.
-/

public section

namespace QuadraticForm

open TauCeti

section Lines

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Isotropic $1$-subspaces of `(V, Q)`: lines `L` with `Q v = 0` for all `v ∈ L`. -/
def orthogonalIsotropicLines (Q : QuadraticForm K V) : Set (Submodule K V) :=
  {L : Submodule K V | Module.finrank K L = 1 ∧ ∀ v ∈ L, Q v = 0}

/-- Definitional formula for `QuadraticForm.orthogonalIsotropicLines`. -/
theorem orthogonalIsotropicLines_def (Q : QuadraticForm K V) :
    orthogonalIsotropicLines Q =
      {L : Submodule K V | Module.finrank K L = 1 ∧ ∀ v ∈ L, Q v = 0} := by rfl

/-- Membership characterization for `QuadraticForm.orthogonalIsotropicLines`. -/
@[simp, grind =] theorem mem_orthogonalIsotropicLines_iff {Q : QuadraticForm K V}
    {L : Submodule K V} :
    L ∈ orthogonalIsotropicLines Q ↔ Module.finrank K L = 1 ∧ ∀ v ∈ L, Q v = 0 := by rfl

/-- Nonsingular $1$-subspaces of `(V, Q)`: lines `L` with `Q v ≠ 0` for all nonzero `v ∈ L`. -/
def orthogonalNonsingularLines (Q : QuadraticForm K V) : Set (Submodule K V) :=
  {L : Submodule K V | Module.finrank K L = 1 ∧ ∀ v ∈ L, v ≠ 0 → Q v ≠ 0}

/-- Definitional formula for `QuadraticForm.orthogonalNonsingularLines`. -/
theorem orthogonalNonsingularLines_def (Q : QuadraticForm K V) :
    orthogonalNonsingularLines Q =
      {L : Submodule K V | Module.finrank K L = 1 ∧ ∀ v ∈ L, v ≠ 0 → Q v ≠ 0} := by rfl

/-- Membership characterization for `QuadraticForm.orthogonalNonsingularLines`. -/
@[simp, grind =] theorem mem_orthogonalNonsingularLines_iff {Q : QuadraticForm K V}
    {L : Submodule K V} :
    L ∈ orthogonalNonsingularLines Q ↔ Module.finrank K L = 1 ∧ ∀ v ∈ L, v ≠ 0 → Q v ≠ 0 := by
  rfl

/-- Square-value nonsingular $1$-subspaces of `(V, Q)`. -/
def orthogonalSquareLines (Q : QuadraticForm K V) : Set (Submodule K V) :=
  {L : Submodule K V | Module.finrank K L = 1 ∧ ∃ w ∈ L, Q w ≠ 0 ∧ IsSquare (Q w)}

/-- Definitional formula for `QuadraticForm.orthogonalSquareLines`. -/
theorem orthogonalSquareLines_def (Q : QuadraticForm K V) :
    orthogonalSquareLines Q =
      {L : Submodule K V | Module.finrank K L = 1 ∧ ∃ w ∈ L, Q w ≠ 0 ∧ IsSquare (Q w)} := by
  rfl

/-- Membership characterization for `QuadraticForm.orthogonalSquareLines`. -/
@[simp, grind =] theorem mem_orthogonalSquareLines_iff {Q : QuadraticForm K V}
    {L : Submodule K V} :
    L ∈ orthogonalSquareLines Q ↔
      Module.finrank K L = 1 ∧ ∃ w ∈ L, Q w ≠ 0 ∧ IsSquare (Q w) := by rfl

/-- Nonsquare-value nonsingular $1$-subspaces of `(V, Q)`. -/
def orthogonalNonsquareLines (Q : QuadraticForm K V) : Set (Submodule K V) :=
  {L : Submodule K V | Module.finrank K L = 1 ∧ ∃ w ∈ L, ¬ IsSquare (Q w)}

/-- Definitional formula for `QuadraticForm.orthogonalNonsquareLines`. -/
theorem orthogonalNonsquareLines_def (Q : QuadraticForm K V) :
    orthogonalNonsquareLines Q =
      {L : Submodule K V | Module.finrank K L = 1 ∧ ∃ w ∈ L, ¬ IsSquare (Q w)} := by rfl

/-- Membership characterization for `QuadraticForm.orthogonalNonsquareLines`. -/
@[simp, grind =] theorem mem_orthogonalNonsquareLines_iff {Q : QuadraticForm K V}
    {L : Submodule K V} :
    L ∈ orthogonalNonsquareLines Q ↔ Module.finrank K L = 1 ∧ ∃ w ∈ L, ¬ IsSquare (Q w) := by
  rfl

private lemma span_singleton_eq_of_finrank_one {L : Submodule K V}
    (hL : Module.finrank K L = 1) {v : V} (hvL : v ∈ L) (hv0 : v ≠ 0) :
    Submodule.span K {v} = L := by
  have : FiniteDimensional K L := Module.finite_of_finrank_pos (hL ▸ zero_lt_one)
  exact Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvL))
    (by rw [finrank_span_singleton hv0, hL])

private lemma exists_ne_zero_of_finrank_one {L : Submodule K V}
    (hL : Module.finrank K L = 1) : ∃ v ∈ L, v ≠ 0 := by
  have : Nontrivial L := Module.nontrivial_of_finrank_pos (hL ▸ zero_lt_one)
  obtain ⟨⟨v, hvL⟩, hv0⟩ := exists_ne (0 : L)
  exact ⟨v, hvL, fun h ↦ hv0 (Subtype.ext h)⟩

/-- Nonsingular $1$-subspaces are precisely the lines that are not totally isotropic. -/
theorem mem_orthogonalNonsingularLines_iff_not_forall {Q : QuadraticForm K V}
    {L : Submodule K V} :
    L ∈ orthogonalNonsingularLines Q ↔ Module.finrank K L = 1 ∧ ¬ ∀ v ∈ L, Q v = 0 := by
  constructor
  · rintro ⟨hdim, hns⟩
    obtain ⟨v, hvL, hv0⟩ := exists_ne_zero_of_finrank_one hdim
    exact ⟨hdim, fun hall ↦ hns v hvL hv0 (hall v hvL)⟩
  · rintro ⟨hdim, hnot⟩
    refine ⟨hdim, fun v hvL hv0 hQv ↦ hnot fun w hwL ↦ ?_⟩
    have hsp := span_singleton_eq_of_finrank_one hdim hvL hv0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hsp ▸ hwL)
    simp [Q.map_smul, hQv]

/-- Every $1$-subspace of `(V, Q)` is either isotropic or nonsingular. -/
theorem mem_orthogonalIsotropicLines_or_nonsingular {Q : QuadraticForm K V}
    {L : Submodule K V} (hL : Module.finrank K L = 1) :
    L ∈ orthogonalIsotropicLines Q ∨ L ∈ orthogonalNonsingularLines Q := by
  by_cases h : ∀ v ∈ L, Q v = 0
  · exact .inl ⟨hL, h⟩
  · exact .inr (mem_orthogonalNonsingularLines_iff_not_forall.mpr ⟨hL, h⟩)

/-- Every nonsingular $1$-subspace of `(V, Q)` is either square-value or nonsquare-value. -/
theorem mem_orthogonalSquareLines_or_nonsquare {Q : QuadraticForm K V}
    {L : Submodule K V} (hL : L ∈ orthogonalNonsingularLines Q) :
    L ∈ orthogonalSquareLines Q ∨ L ∈ orthogonalNonsquareLines Q := by
  obtain ⟨hdim, hns⟩ := hL
  obtain ⟨v, hvL, hv0⟩ := exists_ne_zero_of_finrank_one hdim
  by_cases hsq : IsSquare (Q v)
  · exact .inl ⟨hdim, v, hvL, hns v hvL hv0, hsq⟩
  · exact .inr ⟨hdim, v, hvL, hsq⟩

/-- Orthogonal transformations preserve `orthogonalIsotropicLines Q`. -/
theorem map_mem_orthogonalIsotropicLines {Q : QuadraticForm K V} {g : V ≃ₗ[K] V}
    (hg : g ∈ Aschbacher.orthogonalSubgroup Q) {L : Submodule K V}
    (hL : L ∈ orthogonalIsotropicLines Q) :
    L.map g.toLinearMap ∈ orthogonalIsotropicLines Q := by
  refine ⟨(LinearEquiv.finrank_map_eq g L).trans hL.1, fun v hv ↦ ?_⟩
  obtain ⟨u, huL, rfl⟩ := Submodule.mem_map.mp hv
  exact ((Aschbacher.mem_orthogonalSubgroup_iff Q).mp hg u).trans (hL.2 u huL)

/-- Orthogonal transformations preserve `orthogonalNonsingularLines Q`. -/
theorem map_mem_orthogonalNonsingularLines {Q : QuadraticForm K V} {g : V ≃ₗ[K] V}
    (hg : g ∈ Aschbacher.orthogonalSubgroup Q) {L : Submodule K V}
    (hL : L ∈ orthogonalNonsingularLines Q) :
    L.map g.toLinearMap ∈ orthogonalNonsingularLines Q := by
  refine ⟨(LinearEquiv.finrank_map_eq g L).trans hL.1, fun v hv hv0 ↦ ?_⟩
  obtain ⟨u, huL, rfl⟩ := Submodule.mem_map.mp hv
  have hu0 : u ≠ 0 := fun h ↦ hv0 (by simp [h])
  rw [show Q (g.toLinearMap u) = Q u from (Aschbacher.mem_orthogonalSubgroup_iff Q).mp hg u]
  exact hL.2 u huL hu0

/-- Orthogonal transformations preserve `orthogonalSquareLines Q`. -/
theorem map_mem_orthogonalSquareLines {Q : QuadraticForm K V} {g : V ≃ₗ[K] V}
    (hg : g ∈ Aschbacher.orthogonalSubgroup Q) {L : Submodule K V}
    (hL : L ∈ orthogonalSquareLines Q) :
    L.map g.toLinearMap ∈ orthogonalSquareLines Q := by
  obtain ⟨hdim, w, hwL, hw_ne, hsq⟩ := hL
  refine ⟨(LinearEquiv.finrank_map_eq g L).trans hdim, g w, Submodule.mem_map_of_mem hwL, ?_⟩
  rw [(Aschbacher.mem_orthogonalSubgroup_iff Q).mp hg w]
  exact ⟨hw_ne, hsq⟩

/-- Orthogonal transformations preserve `orthogonalNonsquareLines Q`. -/
theorem map_mem_orthogonalNonsquareLines {Q : QuadraticForm K V} {g : V ≃ₗ[K] V}
    (hg : g ∈ Aschbacher.orthogonalSubgroup Q) {L : Submodule K V}
    (hL : L ∈ orthogonalNonsquareLines Q) :
    L.map g.toLinearMap ∈ orthogonalNonsquareLines Q := by
  obtain ⟨hdim, w, hwL, hnsq⟩ := hL
  refine ⟨(LinearEquiv.finrank_map_eq g L).trans hdim, g w, Submodule.mem_map_of_mem hwL, ?_⟩
  rwa [(Aschbacher.mem_orthogonalSubgroup_iff Q).mp hg w]

private lemma polar_self_zero_of_eq_zero {Q : QuadraticForm K V} {v : V} (hv : Q v = 0) :
    Q.polarBilin v v = 0 := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hv, smul_zero]

private noncomputable def hyperbolicSpanEquiv {Q : QuadraticForm K V} {v w : V}
    (hv : Q v = 0) (hw : Q w = 0) (hvw : Q.polarBilin v w = 1) :
    (hyperbolicPlane K).IsometryEquiv (Q.restrict (Submodule.span K ({v, w} : Set V))) :=
  have hpa (a b : K) : Q.polarBilin (a • v + b • w) w = a := by
    simp [map_add, map_smul, hvw, polar_self_zero_of_eq_zero hw]
  have hpb (a b : K) : Q.polarBilin v (a • v + b • w) = b := by
    simp [map_add, map_smul, hvw, polar_self_zero_of_eq_zero hv]
  ⟨{ toFun x := x 0 • ⟨v, Submodule.subset_span (Set.mem_insert v {w})⟩ +
       x 1 • ⟨w, Submodule.subset_span (Set.mem_insert_of_mem v rfl)⟩
     invFun u := ![Q.polarBilin u.1 w, Q.polarBilin v u.1]
     map_add' _ _ := Subtype.ext (by dsimp; module)
     map_smul' _ _ := Subtype.ext (by dsimp; module)
     left_inv x := by ext i; fin_cases i <;> [exact hpa _ _; exact hpb _ _]
     right_inv u := Subtype.ext <| by
       obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp u.2
       change Q.polarBilin u.1 w • v + Q.polarBilin v u.1 • w = u.1; rw [← hab, hpa, hpb] },
  fun x ↦ by
    rw [QuadraticMap.restrict_apply, hyperbolicPlane_apply]; change Q (x 0 • v + x 1 • w) = _
    rw [QuadraticMap.map_add Q, Q.map_smul, Q.map_smul, smul_eq_mul, smul_eq_mul, hv, hw]
    simp only [mul_zero, zero_add, add_zero]
    rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, smul_eq_mul, smul_eq_mul,
      ← QuadraticMap.polarBilin_apply_apply, hvw, mul_one]⟩

private lemma polarBilin_nondeg_of_equiv {W : Type*} [AddCommGroup W] [Module K W]
    {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W} (h₁ : Q₁.polarBilin.Nondegenerate)
    (e : Q₁.IsometryEquiv Q₂) : Q₂.polarBilin.Nondegenerate :=
  (LinearMap.IsRefl.nondegenerate_iff_separatingLeft (QuadraticMap.isSymm_polarBilin Q₂).isRefl
    ).mpr fun x hx ↦ e.symm.injective <| (map_zero e.symm).symm ▸ h₁.1 (e.symm x) fun y ↦ by
      have h0 := hx (e y); rwa [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
        ← e.apply_symm_apply x, ← map_add, e.map_app, e.map_app, e.map_app] at h0

private lemma map_span_singleton_eq {Q : QuadraticForm K V} {L₁ L₂ : Submodule K V} {v₁ v₂ : V}
    (hL₁ : Module.finrank K L₁ = 1) (hL₂ : Module.finrank K L₂ = 1)
    (hv₁ : v₁ ∈ L₁) (hv₂ : v₂ ∈ L₂) (hv₁0 : v₁ ≠ 0) (hv₂0 : v₂ ≠ 0)
    (f : Q.IsometryEquiv Q) (hf : f v₁ = v₂) :
    f.toLinearEquiv ∈ Aschbacher.orthogonalSubgroup Q ∧
      L₁.map f.toLinearEquiv.toLinearMap = L₂ := by
  refine ⟨(Aschbacher.mem_orthogonalSubgroup_iff Q).mpr f.map_app, ?_⟩
  rw [← span_singleton_eq_of_finrank_one hL₁ hv₁ hv₁0,
    ← span_singleton_eq_of_finrank_one hL₂ hv₂ hv₂0, Submodule.map_span, Set.image_singleton]
  change Submodule.span K {(f v₁ : V)} = Submodule.span K {v₂}
  rw [hf]

section LineCountingAndTransitivity

variable [Finite K] [FiniteDimensional K V]

/-- Exact real-valued count of isotropic $1$-subspaces in an even-dimensional (`2 * m`, `1 ≤ m`)
polar-nondegenerate quadratic space over a finite field `K`. -/
theorem natCard_orthogonalIsotropicLines {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    {m : ℕ} (hm : 1 ≤ m) (hdim : Module.finrank K V = 2 * m) :
    (Nat.card (orthogonalIsotropicLines Q) : ℝ) =
      ((Nat.card K : ℝ) ^ m - (Q.orthogonalSign.intVal : ℝ)) *
        ((Nat.card K : ℝ) ^ (m - 1) + (Q.orthogonalSign.intVal : ℝ)) /
        ((Nat.card K : ℝ) - 1) := by
  have hq : (1 : ℝ) < (Nat.card K : ℝ) := by exact_mod_cast Finite.one_lt_card (α := K)
  have hmul := congrArg (Int.cast (R := ℝ)) (natCard_isotropic_line_mul_int hQ hm hdim)
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_pow,
    Int.cast_add] at hmul
  rw [eq_div_iff (by linarith), mul_comm]
  exact hmul

/-- Exact real-valued count of nonsingular $1$-subspaces in an even-dimensional (`2 * m`, `1 ≤ m`)
polar-nondegenerate quadratic space over a finite field `K`. -/
theorem natCard_orthogonalNonsingularLines {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {m : ℕ} (hm : 1 ≤ m) (hdim : Module.finrank K V = 2 * m) :
    (Nat.card (orthogonalNonsingularLines Q) : ℝ) =
      (Nat.card K : ℝ) ^ (m - 1) * ((Nat.card K : ℝ) ^ m - (Q.orthogonalSign.intVal : ℝ)) := by
  have heqv : orthogonalNonsingularLines Q ≃
      {L : Submodule K V // Module.finrank K L = 1 ∧ ¬ ∀ v ∈ L, Q v = 0} :=
    Equiv.subtypeEquivRight fun _ ↦ mem_orthogonalNonsingularLines_iff_not_forall
  have hcast := congrArg (Int.cast (R := ℝ)) (natCard_nonsingular_line_int hQ hm hdim)
  simp only [Int.cast_natCast, Int.cast_mul, Int.cast_pow, Int.cast_sub] at hcast
  rw [Nat.card_congr heqv]
  exact hcast

/-- Exact real-valued count of square-value nonsingular $1$-subspaces in an even-dimensional
(`2 * m`, `1 ≤ m`) polar-nondegenerate quadratic space over a finite field `K` of odd
characteristic (`Invertible (2 : K)`). -/
theorem natCard_orthogonalSquareLines [Invertible (2 : K)] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {m : ℕ} (hm : 1 ≤ m) (hdim : Module.finrank K V = 2 * m) :
    (Nat.card (orthogonalSquareLines Q) : ℝ) =
      (Nat.card K : ℝ) ^ (m - 1) * ((Nat.card K : ℝ) ^ m - (Q.orthogonalSign.intVal : ℝ)) / 2 := by
  have heqv : orthogonalNonsingularLines Q ≃
      {L : Submodule K V // Module.finrank K L = 1 ∧ ¬ ∀ v ∈ L, Q v = 0} :=
    Equiv.subtypeEquivRight fun _ ↦ mem_orthogonalNonsingularLines_iff_not_forall
  have hcard1 : Nat.card (orthogonalSquareLines Q) =
      Nat.card {L : Submodule K V //
        Module.finrank K L = 1 ∧ ∃ w ∈ L, Q w ≠ 0 ∧ IsSquare (Q w)} := rfl
  have hcard2 : Nat.card {L : Submodule K V // Module.finrank K L = 1 ∧ ¬ ∀ v ∈ L, Q v = 0} =
      Nat.card (orthogonalNonsingularLines Q) := (Nat.card_congr heqv).symm
  have hsq := natCard_square_nonsingular_line hQ hm hdim
  rw [← hcard1, hcard2] at hsq
  have hsqR : (2 : ℝ) * (Nat.card (orthogonalSquareLines Q) : ℝ) =
      (Nat.card (orthogonalNonsingularLines Q) : ℝ) := by exact_mod_cast hsq
  rw [natCard_orthogonalNonsingularLines hQ hm hdim] at hsqR
  linarith

/-- Exact real-valued count of nonsquare-value nonsingular $1$-subspaces in an even-dimensional
(`2 * m`, `1 ≤ m`) polar-nondegenerate quadratic space over a finite field `K` of odd
characteristic (`Invertible (2 : K)`). -/
theorem natCard_orthogonalNonsquareLines [Invertible (2 : K)] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {m : ℕ} (hm : 1 ≤ m) (hdim : Module.finrank K V = 2 * m) :
    (Nat.card (orthogonalNonsquareLines Q) : ℝ) =
      (Nat.card K : ℝ) ^ (m - 1) * ((Nat.card K : ℝ) ^ m - (Q.orthogonalSign.intVal : ℝ)) / 2 := by
  have heqv : orthogonalNonsingularLines Q ≃
      {L : Submodule K V // Module.finrank K L = 1 ∧ ¬ ∀ v ∈ L, Q v = 0} :=
    Equiv.subtypeEquivRight fun _ ↦ mem_orthogonalNonsingularLines_iff_not_forall
  have hcard1 : Nat.card (orthogonalNonsquareLines Q) =
      Nat.card {L : Submodule K V // Module.finrank K L = 1 ∧ ∃ w ∈ L, ¬ IsSquare (Q w)} := rfl
  have hcard2 : Nat.card {L : Submodule K V // Module.finrank K L = 1 ∧ ¬ ∀ v ∈ L, Q v = 0} =
      Nat.card (orthogonalNonsingularLines Q) := (Nat.card_congr heqv).symm
  have hnsq := natCard_nonsquare_nonsingular_line hQ hm hdim
  rw [← hcard1, hcard2] at hnsq
  have hnsqR : (2 : ℝ) * (Nat.card (orthogonalNonsquareLines Q) : ℝ) =
      (Nat.card (orthogonalNonsingularLines Q) : ℝ) := by exact_mod_cast hnsq
  rw [natCard_orthogonalNonsingularLines hQ hm hdim] at hnsqR
  linarith

/-- Transitivity of `Aschbacher.orthogonalSubgroup Q` on isotropic $1$-subspaces. -/
theorem exists_orthogonalSubgroup_map_eq_isotropic {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {L₁ L₂ : Submodule K V}
    (hL₁ : L₁ ∈ orthogonalIsotropicLines Q) (hL₂ : L₂ ∈ orthogonalIsotropicLines Q) :
    ∃ g ∈ Aschbacher.orthogonalSubgroup Q, L₁.map g.toLinearMap = L₂ := by
  obtain ⟨v₁, hv₁L, hv₁0⟩ := exists_ne_zero_of_finrank_one hL₁.1
  obtain ⟨v₂, hv₂L, hv₂0⟩ := exists_ne_zero_of_finrank_one hL₂.1
  have hQv₁ : Q v₁ = 0 := hL₁.2 v₁ hv₁L
  have hQv₂ : Q v₂ = 0 := hL₂.2 v₂ hv₂L
  obtain ⟨w₁, hw₁, hvw₁⟩ := exists_hyperbolicPair_of_polarBilin_nondegenerate hQ hv₁0 hQv₁
  obtain ⟨w₂, hw₂, hvw₂⟩ := exists_hyperbolicPair_of_polarBilin_nondegenerate hQ hv₂0 hQv₂
  let e₁ := hyperbolicSpanEquiv hQv₁ hw₁ hvw₁
  let e₂ := hyperbolicSpanEquiv hQv₂ hw₂ hvw₂
  obtain ⟨Φ, hΦ⟩ := exists_isometryEquiv_extension_of_finite hQ
    (polarBilin_nondeg_of_equiv (polarBilin_hyperbolicPlane_nondegenerate K) e₁)
    (e₁.symm.trans e₂)
  have hv₁_mem : v₁ ∈ Submodule.span K ({v₁, w₁} : Set V) := Submodule.subset_span (by simp)
  have hΦv₁ : Φ v₁ = v₂ := by
    have h1 := hΦ ⟨v₁, hv₁_mem⟩
    have hv1_eq : (⟨v₁, hv₁_mem⟩ : Submodule.span K ({v₁, w₁} : Set V)) = e₁ ![1, 0] :=
      Subtype.ext (by change v₁ = (1 : K) • v₁ + (0 : K) • w₁; simp)
    have he1_val : ((e₁ ![1, 0] : Submodule.span K ({v₁, w₁} : Set V)) : V) = v₁ :=
      congrArg Subtype.val hv1_eq.symm
    have he2_val : ((e₂ ![1, 0] : Submodule.span K ({v₂, w₂} : Set V)) : V) = v₂ := by
      change (1 : K) • v₂ + (0 : K) • w₂ = v₂; simp
    rw [hv1_eq] at h1
    change Φ (e₁ ![1, 0] : V) = ((e₂ (e₁.symm (e₁ ![1, 0]))) : V) at h1
    rw [e₁.symm_apply_apply, he1_val, he2_val] at h1
    exact h1
  exact ⟨Φ.toLinearEquiv, map_span_singleton_eq hL₁.1 hL₂.1 hv₁L hv₂L hv₁0 hv₂0 Φ hΦv₁⟩

/-- Transitivity of `Aschbacher.orthogonalSubgroup Q` on nonsingular $1$-subspaces in
characteristic $2$. -/
theorem exists_orthogonalSubgroup_map_eq_nonsingular_charTwo [CharP K 2] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {L₁ L₂ : Submodule K V}
    (hL₁ : L₁ ∈ orthogonalNonsingularLines Q) (hL₂ : L₂ ∈ orthogonalNonsingularLines Q) :
    ∃ g ∈ Aschbacher.orthogonalSubgroup Q, L₁.map g.toLinearMap = L₂ := by
  obtain ⟨v₁, hv₁L, hv₁0⟩ := exists_ne_zero_of_finrank_one hL₁.1
  obtain ⟨v₂, hv₂L, hv₂0⟩ := exists_ne_zero_of_finrank_one hL₂.1
  have hQv₁ : Q v₁ ≠ 0 := hL₁.2 v₁ hv₁L hv₁0
  have hQv₂ : Q v₂ ≠ 0 := hL₂.2 v₂ hv₂L hv₂0
  obtain ⟨c, hc⟩ := FiniteField.exists_sq_eq_of_charTwo (Q v₁ / Q v₂)
  have hc0 : c ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hc
    exact div_ne_zero hQv₁ hQv₂ hc.symm
  have hQeq : Q v₁ = Q (c • v₂) := by
    rw [Q.map_smul, smul_eq_mul, ← _root_.sq, hc, div_mul_cancel₀ _ hQv₂]
  obtain ⟨Φ, hΦ⟩ := exists_isometryEquiv_apply_eq_of_map_eq_charTwo hQ hQeq hQv₁
  exact ⟨Φ.toLinearEquiv, map_span_singleton_eq hL₁.1 hL₂.1 hv₁L (L₂.smul_mem c hv₂L) hv₁0
    (smul_ne_zero hc0 hv₂0) Φ hΦ⟩

/-- Transitivity of `Aschbacher.orthogonalSubgroup Q` on square-value nonsingular $1$-subspaces
when `2` is invertible. -/
theorem exists_orthogonalSubgroup_map_eq_square {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {L₁ L₂ : Submodule K V}
    (hL₁ : L₁ ∈ orthogonalSquareLines Q) (hL₂ : L₂ ∈ orthogonalSquareLines Q) :
    ∃ g ∈ Aschbacher.orthogonalSubgroup Q, L₁.map g.toLinearMap = L₂ := by
  obtain ⟨hdim₁, w₁, hw₁L, hw₁_ne, c₁, hc₁⟩ := hL₁
  obtain ⟨hdim₂, w₂, hw₂L, hw₂_ne, c₂, hc₂⟩ := hL₂
  have hc₁0 : c₁ ≠ 0 := fun h ↦ hw₁_ne (by simp [hc₁, h])
  have hc₂0 : c₂ ≠ 0 := fun h ↦ hw₂_ne (by simp [hc₂, h])
  let u₁ := c₁⁻¹ • w₁
  let u₂ := c₂⁻¹ • w₂
  have hQu₁ : Q u₁ = 1 := by rw [Q.map_smul, smul_eq_mul, hc₁]; field_simp [hc₁0]
  have hQu₂ : Q u₂ = 1 := by rw [Q.map_smul, smul_eq_mul, hc₂]; field_simp [hc₂0]
  have hu₁0 : u₁ ≠ 0 := fun h ↦ one_ne_zero (by rw [← hQu₁, h, map_zero])
  have hu₂0 : u₂ ≠ 0 := fun h ↦ one_ne_zero (by rw [← hQu₂, h, map_zero])
  obtain ⟨Φ, hΦ⟩ := exists_isometryEquiv_apply_eq_of_map_eq_of_finite hQ (hQu₁.trans hQu₂.symm)
    (by rw [hQu₁]; exact one_ne_zero)
  exact ⟨Φ.toLinearEquiv, map_span_singleton_eq hdim₁ hdim₂ (L₁.smul_mem _ hw₁L)
    (L₂.smul_mem _ hw₂L) hu₁0 hu₂0 Φ hΦ⟩

/-- Transitivity of `Aschbacher.orthogonalSubgroup Q` on nonsquare-value nonsingular
$1$-subspaces over a finite field of odd characteristic (`Invertible (2 : K)`). -/
theorem exists_orthogonalSubgroup_map_eq_nonsquare [Invertible (2 : K)] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {L₁ L₂ : Submodule K V}
    (hL₁ : L₁ ∈ orthogonalNonsquareLines Q) (hL₂ : L₂ ∈ orthogonalNonsquareLines Q) :
    ∃ g ∈ Aschbacher.orthogonalSubgroup Q, L₁.map g.toLinearMap = L₂ := by
  classical
  obtain ⟨hdim₁, w₁, hw₁L, hw₁_nsq⟩ := hL₁
  obtain ⟨hdim₂, w₂, hw₂L, hw₂_nsq⟩ := hL₂
  have hw₁_ne : Q w₁ ≠ 0 := fun h0 ↦ hw₁_nsq (h0 ▸ IsSquare.zero)
  have hw₂_ne : Q w₂ ≠ 0 := fun h0 ↦ hw₂_nsq (h0 ▸ IsSquare.zero)
  let u₁ : Kˣ := Units.mk0 (Q w₁) hw₁_ne
  let u₂ : Kˣ := Units.mk0 (Q w₂) hw₂_ne
  have hn1 : squareClassHom u₁ ≠ 1 :=
    (squareClassHom_eq_one_iff u₁).not.mpr (mt Units.isSquare_coe_iff.mpr hw₁_nsq)
  have hn2 : squareClassHom u₂ ≠ 1 :=
    (squareClassHom_eq_one_iff u₂).not.mpr (mt Units.isSquare_coe_iff.mpr hw₂_nsq)
  have heq_cls : squareClassHom u₁ = squareClassHom u₂ := by
    by_contra hne
    let _ := Fintype.ofFinite (Kˣ ⧸ Subgroup.square Kˣ)
    have hcard3 : ({1, squareClassHom u₁, squareClassHom u₂} :
        Finset (Kˣ ⧸ Subgroup.square Kˣ)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using hne
      · simp [hn1.symm, hn2.symm]
    have hle : ({1, squareClassHom u₁, squareClassHom u₂} :
        Finset (Kˣ ⧸ Subgroup.square Kˣ)).card ≤ Nat.card (Kˣ ⧸ Subgroup.square Kˣ) := by
      rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ _
    rw [natCard_multiplicativeSquareClassGroup_of_finite, hcard3] at hle
    omega
  have hdiv : squareClassHom (u₁ / u₂) = 1 := by
    simp [map_div, heq_cls]
  obtain ⟨c, hc⟩ := Units.isSquare_coe_iff.mpr ((squareClassHom_eq_one_iff (u₁ / u₂)).mp hdiv)
  have hval : Q w₁ / Q w₂ = c * c := by simpa [u₁, u₂] using hc
  have hc0 : c ≠ 0 := fun h0 ↦ by
    have hval0 := hval
    rw [h0, mul_zero] at hval0
    exact div_ne_zero hw₁_ne hw₂_ne hval0
  have hQeq : Q w₁ = Q (c • w₂) := by
    rw [Q.map_smul, smul_eq_mul, ← hval, div_mul_cancel₀ _ hw₂_ne]
  have hw₁0 : w₁ ≠ 0 := fun h0 ↦ hw₁_ne (by simp [h0])
  have hw₂0 : w₂ ≠ 0 := fun h0 ↦ hw₂_ne (by simp [h0])
  obtain ⟨Φ, hΦ⟩ := exists_isometryEquiv_apply_eq_of_map_eq_of_finite hQ hQeq hw₁_ne
  exact ⟨Φ.toLinearEquiv, map_span_singleton_eq hdim₁ hdim₂ hw₁L (L₂.smul_mem c hw₂L) hw₁0
    (smul_ne_zero hc0 hw₂0) Φ hΦ⟩

end LineCountingAndTransitivity

end Lines

end QuadraticForm
