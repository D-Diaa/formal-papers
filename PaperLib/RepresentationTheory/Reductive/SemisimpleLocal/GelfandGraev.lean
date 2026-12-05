/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import PaperLib.RepresentationTheory.Reductive.SemisimpleLocal.GelfandGraevGL
public import TauCeti.FieldTheory.Finite.Frobenius
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection
import TauCeti.GroupTheory.TitsSystem.Bruhat.Uniqueness
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.TitsSystem
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.BruhatCell

/-!
# Gelfand--Graev Multiplicity One for Finite Unitary Groups and Unified Statement

Gelfand--Graev multiplicity one for `U_n(𝔽_q)` via twisted Bruhat decomposition, superdiagonal
commutator peeling, and antidiagonal-transpose invariance, combined with `GelfandGraevGL` into
`gelfandGraev_multiplicity_one`, with small-rank unitary ground evaluations and drop-one sharpness.

## References
* I. M. Gelfand and M. I. Graev, Dokl. Akad. Nauk SSSR 147 (1962), 529--532, MR0148765.
* R. Steinberg, *Endomorphisms of Linear Algebraic Groups*, Mem. AMS 80 (1968), §§11, 14, MR0230728.
* R. W. Carter, *Finite Groups of Lie Type*, Wiley, 1985, §§1.17--1.19, 8.1, MR0794307.
-/

public section
namespace PaperLib.RepresentationTheory.GelfandGraev
open scoped MonoidAlgebra Pointwise
open TauCeti

private abbrev Mat (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R

private abbrev UGL (n : ℕ) (R : Type*) [CommRing R] := upperUnitriangularGroup (Fin n) R

private abbrev BGL (n : ℕ) (R : Type*) [CommRing R] := upperTriangularGroup (Fin n) R

private abbrev tU {R : Type*} [CommRing R] {n : ℕ} {i j : Fin n} (hij : i < j) (x : R) :=
  transvectionUpper hij x

private abbrev pGL {R : Type*} [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n)) :=
  permutationGL (k := R) w

private abbrev glTau {R : Type*} [CommRing R] {n : ℕ} (g : GL (Fin n) R) := glAntiInvolution g

private theorem tMem {R : Type*} [CommRing R] {n : ℕ} {i j : Fin n} (hij : i < j) (x : R) :
    transvectionUnit (Fin.ne_of_lt hij) x ∈ UGL n R := transvectionUnit_mem_upperUnitriangular hij x

private theorem tEq {R : Type*} [CommRing R] {n : ℕ} {a b a' b' : Fin n} (h1 : a ≠ b) (h2 : a' ≠ b')
    {x y : R} (ha : a = a') (hb : b = b') (hxy : x = y) :
    transvectionUnit h1 x = transvectionUnit h2 y := transvectionUnit_eq_of_eq h1 h2 ha hb hxy

private theorem mVan {R : Type*} [CommRing R] {n : ℕ} {u v : UGL n R} {d : ℕ}
    (hu : ∀ r s : Fin n, r < s → s.1 - r.1 < d → (u.1 : Mat n R) r s = 0)
    {i j : Fin n} (hij : i < j) (hdiff : j.1 - i.1 ≤ d) :
    (((u * v : UGL n R).1 : Mat n R) i j) = (u.1 : Mat n R) i j + (v.1 : Mat n R) i j :=
  upperUnitriangular_mul_apply_of_vanish_lt hu hij hdiff

private theorem sSumT {R : Type*} [CommRing R] {n : ℕ} {i j : Fin n} (hij : i < j) (x : R) :
    superDiagSum (tU hij x) = if j.1 = i.1 + 1 then x else 0 := superDiagSum_transvectionUpper hij x

/-! ### Part 1: Gelfand--Graev Multiplicity One for `U_n(𝔽_q)` -/
section Unitary
variable {n : ℕ} {E : Type*}

/-- A field automorphism `σ : E ≃+* E` is a field involution if `σ² = id` and `σ ≠ id`. -/
@[expose] def IsFieldInvolution [Field E] (σ : E ≃+* E) : Prop :=
  (∀ x : E, σ (σ x) = x) ∧ ∃ x : E, σ x ≠ x

/-- The unitary twisted Frobenius endomorphism `F_σ(g) = w₀ ((g^σ)⁻¹)ᵀ w₀⁻¹` on `GL_n(E)`. -/
@[expose] def unitaryTwistedFrobenius [CommRing E] (σ : E ≃+* E) :
    GL (Fin n) E →* GL (Fin n) E where
  toFun g := glAntiInvolution ((Matrix.GeneralLinearGroup.map σ.toRingHom g)⁻¹)
  map_one' := by rw [map_one, inv_one, glAntiInvolution_one]
  map_mul' g h := by simp [map_mul, mul_inv_rev, glAntiInvolution_mul]

/-- The finite unitary group `U_n(σ) = GL_n(E)^{F_σ}` preserving the antidiagonal Hermitian form. -/
@[expose] def finiteUnitaryGroup (n : ℕ) {E : Type*} [CommRing E] (σ : E ≃+* E) :
    Subgroup (GL (Fin n) E) :=
  (unitaryTwistedFrobenius σ).eqLocus (MonoidHom.id _)

/-- Membership in `finiteUnitaryGroup n σ` holds iff `g` is fixed by `unitaryTwistedFrobenius σ`. -/
@[simp] theorem mem_finiteUnitaryGroup_iff [CommRing E] (σ : E ≃+* E) (g : GL (Fin n) E) :
    g ∈ finiteUnitaryGroup n σ ↔ unitaryTwistedFrobenius σ g = g := Iff.rfl

/-- The maximal unipotent subgroup `U_n^+(σ) = U_n(E) ∩ U_n(σ)` of `U_n(σ)`. -/
@[expose] def unitaryUpperUnitriangular (n : ℕ) {E : Type*} [CommRing E] (σ : E ≃+* E) :
    Subgroup (finiteUnitaryGroup n σ) :=
  (upperUnitriangularGroup (Fin n) E).subgroupOf (finiteUnitaryGroup n σ)

/-- A character `ψ` of `U_n^+(σ)` is generic if for every `F_σ`-orbit of simple roots
`{i, (i+1).rev}`, `ψ` is nontrivial on elements supported on that orbit's superdiagonal entries. -/
@[expose] def IsGenericUnitaryChar [CommRing E] {σ : E ≃+* E}
    (ψ : unitaryUpperUnitriangular n σ →* ℂˣ) : Prop :=
  ∀ (i : Fin n) (hi : i.1 + 1 < n), ∃ u : unitaryUpperUnitriangular n σ,
    (∀ (k : Fin n) (hk : k.1 + 1 < n), k ≠ i → k ≠ (⟨i.1 + 1, hi⟩ : Fin n).rev →
      ((u.1 : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) k ⟨k.1 + 1, hk⟩ = 0) ∧ ψ u ≠ 1

private abbrev UFG (n : ℕ) {E : Type*} [CommRing E] (σ : E ≃+* E) := finiteUnitaryGroup n σ

private abbrev UU (n : ℕ) {E : Type*} [CommRing E] (σ : E ≃+* E) := unitaryUpperUnitriangular n σ

private abbrev uFrob [CommRing E] (σ : E ≃+* E) := unitaryTwistedFrobenius (n := n) σ

private abbrev gMap [CommRing E] (σ : E ≃+* E) :=
  Matrix.GeneralLinearGroup.map (n := Fin n) σ.toRingHom

private def uuToU [CommRing E] (σ : E ≃+* E) : UU n σ →* UGL n E :=
  MonoidHom.mk' (fun u ↦ ⟨u.1.1, u.2⟩) fun _ _ ↦ rfl

private theorem uuToU_inj [CommRing E] (σ : E ≃+* E) : Function.Injective (uuToU (n := n) σ) :=
  fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : UGL n E ↦ x.1) h))

private theorem map_glTau [CommRing E] (σ : E ≃+* E) (g : GL (Fin n) E) :
    gMap σ (glTau g) = glTau (gMap σ g) :=
  Units.ext (by ext i j; simp [gMap, glAntiInvolution_apply])

private theorem uFrob_apply [CommRing E] (σ : E ≃+* E) (g : GL (Fin n) E) (i j : Fin n) :
    ((uFrob σ g : GL (Fin n) E) : Mat n E) i j =
      (((gMap σ g)⁻¹ : GL (Fin n) E) : Mat n E) j.rev i.rev := glAntiInvolution_apply _ i j

private theorem uFrob_glTau [CommRing E] (σ : E ≃+* E) (g : GL (Fin n) E) :
    uFrob σ (glTau g) = glTau (uFrob σ g) := by
  have hinv (h : GL (Fin n) E) : glTau h⁻¹ = (glTau h)⁻¹ := Units.ext rfl
  simp only [uFrob, unitaryTwistedFrobenius, MonoidHom.coe_mk, OneHom.coe_mk,
    show Matrix.GeneralLinearGroup.map σ.toRingHom (glTau g) = glTau (gMap σ g) from
      map_glTau σ g, hinv, glAntiInvolution_involutive]

private theorem mem_unitary_iff_anti_mul [CommRing E] (σ : E ≃+* E) (g : GL (Fin n) E) :
    g ∈ UFG n σ ↔ ((g : Mat n E).map σ).antitranspose * (g : Mat n E) = 1 := by
  have h1 : ((gMap σ g : GL (Fin n) E) : Mat n E).antitranspose *
      ((glTau ((gMap σ g)⁻¹) : GL (Fin n) E) : Mat n E) = 1 := by
    rw [show ((glTau ((gMap σ g)⁻¹) : GL (Fin n) E) : Mat n E) =
      (((gMap σ g)⁻¹ : GL (Fin n) E) : Mat n E).antitranspose from rfl,
      ← Matrix.antitranspose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.antitranspose_one]
  exact ⟨fun h ↦ by rwa [show glTau ((gMap σ g)⁻¹) = g from h] at h1, fun h ↦
    Units.ext ((glTau (gMap σ g)).isUnit.mul_left_cancel (h1.trans h.symm))⟩

/-- Membership in `finiteUnitaryGroup n σ` is equivalent to preserving the antidiagonal Hermitian
form `J = permutationGL Fin.revPerm`, i.e., `(g^σ)ᵀ J g = J`. -/
theorem mem_finiteUnitaryGroup_iff_hermitian [CommRing E] (σ : E ≃+* E) (g : GL (Fin n) E) :
    g ∈ finiteUnitaryGroup n σ ↔ ((g : Matrix (Fin n) (Fin n) E).map σ).transpose *
          (permutationGL (k := E) (Fin.revPerm (n := n)) : Matrix (Fin n) (Fin n) E) *
          (g : Matrix (Fin n) (Fin n) E) =
        (permutationGL (k := E) (Fin.revPerm (n := n)) : Matrix (Fin n) (Fin n) E) := by
  let J := pGL (R := E) (Fin.revPerm (n := n)); let JM : Mat n E := J; let GM : Mat n E := g
  have hJ2 : JM * JM = 1 := by
    have hJJ : J * J = 1 := by
      rw [← map_mul, show (Fin.revPerm (n := n)) * Fin.revPerm = 1 by ext i; simp, map_one]
    exact (congrArg Units.val hJJ).trans Units.val_one
  have hJ_e (i j : Fin n) : JM i j = if i = j.rev then 1 else 0 := by
    simpa [JM, J, Matrix.one_apply] using coe_mul_permutationGL_apply (k := E) 1 Fin.revPerm i j
  have hJ_anti (A : Mat n E) : JM * A.transpose * JM = A.antitranspose := by
    ext i j
    have h1 (k : Fin n) : (JM * A.transpose) i k = A k i.rev := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i.rev (fun r _ hne ↦ by
        rw [hJ_e]; simp [show i ≠ r.rev from fun h ↦ hne (Fin.rev_injective (by simp [h])).symm])
        (fun h ↦ absurd (Finset.mem_univ _) h), hJ_e]; simp
    rw [Matrix.mul_apply, Finset.sum_eq_single j.rev (fun k _ hne ↦ by rw [hJ_e]; simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h), hJ_e]; simp [h1, Matrix.antitranspose_apply]
  rw [mem_unitary_iff_anti_mul]
  exact ⟨fun h ↦ by
      rw [show (GM.map σ).transpose * JM * GM = JM * ((JM * (GM.map σ).transpose * JM) * GM) by
        simp only [← Matrix.mul_assoc, hJ2, Matrix.one_mul], hJ_anti, h, Matrix.mul_one],
    fun h ↦ by rw [← hJ_anti, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ JM, h, hJ2]⟩

private theorem uFrob_diagGL [CommRing E] (σ : E ≃+* E) (d : Fin n → Eˣ) :
    uFrob σ (diagGL d) = diagGL (fun i ↦ (Units.map σ.toMonoidHom (d i.rev))⁻¹) := by
  apply Units.ext; ext i j
  rw [uFrob_apply, show gMap σ (diagGL d) = diagGL (Units.map σ.toMonoidHom ∘ d) from
    map_diagGL _ _, ← map_inv diagGL, diagGL_apply, diagGL_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Fin.rev_injective.ne (Ne.symm hij)]

private theorem diagGL_mem_UFG [Field E] {σ : E ≃+* E} {d : Fin n → Eˣ}
    (hd : ∀ i, σ (d i.rev) * d i = 1) : diagGL d ∈ UFG n σ := by
  change uFrob σ (diagGL d) = diagGL d; rw [uFrob_diagGL]
  refine congrArg diagGL (funext fun i ↦ Units.ext ?_)
  rw [Units.val_inv_eq_inv_val]; exact inv_eq_of_mul_eq_one_right (hd i)

private def uTau [CommRing E] (σ : E ≃+* E) (x : UFG n σ) : UFG n σ :=
  ⟨glTau x.1, by
    change uFrob σ (glTau x.1) = glTau x.1; rw [uFrob_glTau, show uFrob σ x.1 = x.1 from x.2]⟩

private theorem uFrob_permGL [CommRing E] (σ : E ≃+* E) (w : Equiv.Perm (Fin n)) :
    uFrob σ (pGL w) = pGL (Fin.revPerm * w * Fin.revPerm) := by
  apply Units.ext; ext i j
  rw [uFrob_apply, show gMap σ (pGL w) = pGL w from map_permutationGL _ _, ← map_inv permutationGL]
  have h1 := coe_mul_permutationGL_apply (k := E) 1 w⁻¹ j.rev i.rev
  have h2 := coe_mul_permutationGL_apply (k := E) 1 (Fin.revPerm * w * Fin.revPerm) i j
  simp only [one_mul, Units.val_one, Matrix.one_apply] at h1 h2; rw [h1, h2]
  simp only [show j.rev = w⁻¹ i.rev ↔
      i = ((Fin.revPerm * w * Fin.revPerm : Equiv.Perm (Fin n)) j) by
    simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Equiv.Perm.inv_def]
    exact ⟨fun h ↦ by rw [h, Equiv.apply_symm_apply, Fin.rev_rev],
      fun h ↦ by rw [h, Fin.rev_rev, Equiv.symm_apply_apply]⟩]

private theorem uFrob_mem_B [Field E] (σ : E ≃+* E) {b : GL (Fin n) E} (hb : b ∈ BGL n E) :
    uFrob σ b ∈ BGL n E := UpperTriangularGroup.mem_iff.mpr fun _ _ hji ↦ by
  rw [uFrob_apply]
  have hm : gMap σ b ∈ BGL n E := by
    rw [gMap, ← UpperTriangularGroup.coe_map σ.toRingHom ⟨b, hb⟩]
    exact (UpperTriangularGroup.map _ _).2
  exact UpperTriangularGroup.mem_iff.mp (inv_mem hm) (Fin.rev_lt_rev.mpr hji)

private theorem uFrob_mem_U [CommRing E] (σ : E ≃+* E) {u : GL (Fin n) E} (hu : u ∈ UGL n E) :
    uFrob σ u ∈ UGL n E := glAntiInvolution_mem_upperUnitriangular <| inv_mem <| by
  rw [UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def] at hu ⊢
  exact ⟨fun _ _ hji ↦ by change σ _ = 0; rw [hu.1 hji, map_zero],
    fun i ↦ by change σ _ = 1; rw [hu.2 i, map_one]⟩

private def fixedSubfield [Field E] (σ : E ≃+* E) : Subfield E where
  carrier := {x : E | σ x = x}; zero_mem' := map_zero σ; one_mem' := map_one σ
  add_mem' hx hy := by change σ _ = _; rw [map_add, hx, hy]
  neg_mem' hx := by change σ _ = _; rw [map_neg, hx]
  mul_mem' hx hy := by change σ _ = _; rw [map_mul, hx, hy]
  inv_mem' _ hx := by change σ _ = _; rw [map_inv₀, hx]

private theorem exists_skew_unit [Field E] {σ : E ≃+* E} (hσ : IsFieldInvolution σ) :
    ∃ δ : Eˣ, σ δ = -δ := by
  obtain ⟨x, hx⟩ := hσ.2; by_cases h2 : (2 : E) = 0
  · exact ⟨1, by rw [Units.val_one, map_one]; exact (neg_eq_iff_add_eq_zero.mpr (by
      rwa [one_add_one_eq_two])).symm⟩
  · exact ⟨Units.mk0 (x - σ x) (sub_ne_zero.mpr hx.symm), by simp [map_sub, hσ.1]⟩

private theorem trace_surj [Field E] {σ : E ≃+* E} (hσ : IsFieldInvolution σ) {a : E}
    (ha : σ a = a) : ∃ x : E, x + σ x = a := by
  have hex : ∃ y : E, y + σ y ≠ 0 := by
    by_cases h2 : (2 : E) = 0
    · obtain ⟨y, hy⟩ := hσ.2; refine ⟨y, fun h ↦ hy ?_⟩
      have hneg (z : E) : -z = z := neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul, h2, zero_mul])
      have h1 := eq_neg_of_add_eq_zero_right h; rwa [hneg] at h1
    · exact ⟨1, by rwa [map_one, one_add_one_eq_two]⟩
  obtain ⟨y, hy⟩ := hex; have ht : σ (y + σ y) = y + σ y := by rw [map_add, hσ.1, add_comm]
  exact ⟨a * (y + σ y)⁻¹ * y, by
    rw [map_mul, map_mul, ha, map_inv₀, ht, ← mul_add, mul_assoc, inv_mul_cancel₀ hy, mul_one]⟩

private theorem sub_sigma_surj [Field E] {σ : E ≃+* E} (hσ : IsFieldInvolution σ) {a : E}
    (ha : σ a = -a) : ∃ x : E, x - σ x = a := by
  obtain ⟨δ, hδ⟩ := exists_skew_unit hσ; obtain ⟨y, hy⟩ := trace_surj hσ (a := (δ : E)⁻¹ * a)
    (by rw [map_mul, map_inv₀, hδ, ha, inv_neg, neg_mul_neg])
  exact ⟨(δ : E) * y, by
    rw [map_mul, hδ, neg_mul, sub_neg_eq_add, ← mul_add, hy]
    exact mul_inv_cancel_left₀ (Units.ne_zero δ) a⟩

private theorem norm_surj [Field E] [Finite E] {σ : E ≃+* E} (hσ : IsFieldInvolution σ) {a : Eˣ}
    (ha : σ a = a) : ∃ x : Eˣ, x * Units.map σ.toMonoidHom x = a := by
  let _ := Fintype.ofFinite E
  let φ : Eˣ →* Eˣ := MonoidHom.mk' (fun x ↦ x * (Units.map σ.toMonoidHom x)⁻¹)
    fun _ _ ↦ by simp [mul_mul_mul_comm, mul_comm]
  let Nm : Eˣ →* Eˣ := MonoidHom.mk' (fun x ↦ x * Units.map σ.toMonoidHom x)
    fun _ _ ↦ by simp [mul_mul_mul_comm]
  have hφv (x : Eˣ) : ((φ x : Eˣ) : E) = (x : E) * (σ x)⁻¹ := by
    simp [φ, Units.val_inv_eq_inv_val]
  have hNmv (x : Eˣ) : ((Nm x : Eˣ) : E) = (x : E) * σ x := by simp [Nm]
  have hker : Nm.ker ≤ φ.range := fun u hu ↦ by
    have hu' : (u : E) * σ u = 1 := by rw [← hNmv, hu, Units.val_one]
    have hex : ∃ c : E, c + (u : E) * σ c ≠ 0 := by
      by_contra hall; push Not at hall
      have hm1 : (u : E) = -1 := eq_neg_of_add_eq_zero_right (by simpa using hall 1)
      obtain ⟨z, hz⟩ := hσ.2; have := hall z; rw [hm1] at this
      exact hz (by linear_combination -this)
    obtain ⟨c, hc⟩ := hex; let y := Units.mk0 (c + (u : E) * σ c) hc; refine ⟨y, Units.ext ?_⟩
    have hσy : (u : E) * σ y = y := by
      simp only [y, Units.val_mk0, map_add, map_mul, hσ.1, mul_add, ← mul_assoc, hu', one_mul,
        add_comm]
    rw [hφv, ← mul_inv_cancel_right₀ ((map_ne_zero σ).mpr (Units.ne_zero y)) (u : E), hσy]
  have hle : Nm.range ≤ φ.ker := fun _ ⟨x, hx⟩ ↦ by
    rw [← hx]; apply Units.ext; rw [hφv, hNmv, Units.val_one, map_mul, hσ.1, mul_comm (σ x),
      mul_inv_cancel₀ (mul_ne_zero (Units.ne_zero x) ((map_ne_zero σ).mpr (Units.ne_zero x)))]
  have hcard : Nat.card φ.ker ≤ Nat.card Nm.range := by
    have h1 := Subgroup.card_mul_index φ.ker; have h2 := Subgroup.card_mul_index Nm.ker
    rw [Subgroup.index, Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv] at h1
    rw [Subgroup.index, Nat.card_congr (QuotientGroup.quotientKerEquivRange Nm).toEquiv] at h2
    have hle1 : Nat.card Nm.ker ≤ Nat.card φ.range := Nat.card_mono (Set.toFinite _) hker
    exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ hle1).trans_eq
      (by rw [mul_comm, h1, ← h2])) (Nat.card_pos_iff.mpr ⟨⟨1, one_mem _⟩, inferInstance⟩)
  change a ∈ Nm.range; rw [Subgroup.eq_of_le_of_card_ge hle hcard]
  exact Units.ext (by rw [hφv, ha, Units.val_one, mul_inv_cancel₀ (Units.ne_zero a)])

private theorem unitary_bruhat [Field E] {σ : E ≃+* E} (hσ : IsFieldInvolution σ) (g : UFG n σ) :
    ∃ (w : Equiv.Perm (Fin n)) (d : Fin n → Eˣ) (u₁ u₂ : UU n σ),
      (∀ i, w i.rev = (w i).rev) ∧ (∀ i, σ (d i.rev) * d i = 1) ∧
        g.1 = u₁.1.1 * (diagGL d * pGL w) * u₂.1.1 := by
  open UpperTriangularGroup in
  have : Nontrivial Eˣ := by
    obtain ⟨x, hx⟩ := hσ.2; exact ⟨⟨Units.mk0 x (by rintro rfl; exact hx (map_zero σ)), 1, fun h ↦
      hx (by have hx1 : x = 1 := (by simpa using congrArg Units.val h); rw [hx1, map_one])⟩⟩
  cases n with
  | zero =>
    exact ⟨1, 1, 1, 1, fun i ↦ i.elim0, fun i ↦ i.elim0, Units.ext (by ext i; exact i.elim0)⟩
  | succ m =>
    obtain ⟨w, hw_mem⟩ := exists_mem_doubleCoset_permutationGL g.1
    have hcell (x : GL (Fin (m + 1)) E) (v : Equiv.Perm (Fin (m + 1)))
        (hv : x ∈ DoubleCoset.doubleCoset (pGL v) (BGL (m + 1) E) (BGL (m + 1) E)) :
        x ∈ (glTitsSystem E m).bruhatCell ((glTitsSystemWeylGroupMulEquivPerm E m).symm v) := by
      rwa [glTitsSystemWeylGroupMulEquivPerm_symm_apply, TitsSystem.bruhatCell_mk,
        glTitsSystem_subgroupB]
    have hgfix : uFrob σ g.1 = g.1 := g.2
    have hcell2 := hcell g.1 (Fin.revPerm * w * Fin.revPerm) (by
      rw [← hgfix]; obtain ⟨b₁, hb₁, b₂, hb₂, hgb⟩ := DoubleCoset.mem_doubleCoset.mp hw_mem
      exact DoubleCoset.mem_doubleCoset.mpr ⟨_, uFrob_mem_B σ hb₁, _, uFrob_mem_B σ hb₂, by
        rw [hgb, map_mul, map_mul, uFrob_permGL]⟩)
    have hw_eq : Fin.revPerm * w * Fin.revPerm = w :=
      (glTitsSystemWeylGroupMulEquivPerm E m).symm.injective
        ((glTitsSystem E m).eq_of_mem_bruhatCell_of_mem hcell2 (hcell g.1 w hw_mem))
    have hw_rev (i : Fin (m + 1)) : w i.rev = (w i).rev := by
      simpa [Equiv.Perm.mul_apply] using congrArg Fin.rev (Equiv.Perm.congr_fun hw_eq i)
    obtain ⟨j, hj, b, hb, hgb⟩ := (mem_doubleCoset_permutationGL_iff w).mp hw_mem
    have hj' : uFrob σ j ∈ unitriangularInversionGroup E w := by
      have hj_lt : (((pGL (R := E) w)⁻¹ * j * pGL w : GL (Fin (m + 1)) E) :
          Mat (m + 1) E).IsLowerTriangular := (isLowerTriangular_permutationGL_inv_mul_mul_iff
        (mem_unitriangularInversionGroup_iff.mp hj).1.isUpperTriangular).mpr
        (mem_unitriangularInversionGroup_iff.mp hj).2
      have hfu := UpperUnitriangularGroup.mem_iff.mp (uFrob_mem_U σ
        (unitriangularInversionGroup_le_upperUnitriangularGroup w hj))
      refine mem_unitriangularInversionGroup_iff.mpr ⟨hfu,
        (isLowerTriangular_permutationGL_inv_mul_mul_iff hfu.isUpperTriangular).mp ?_⟩
      let h : GL (Fin (m + 1)) E := (pGL w)⁻¹ * j * pGL w
      let J := pGL (R := E) (Fin.revPerm (n := m + 1))
      have hJinv : J⁻¹ = J := by rw [← map_inv]; exact congrArg pGL (by ext i; simp)
      have hJ : J * h * J ∈ BGL (m + 1) E := UpperTriangularGroup.mem_iff.mpr fun r s hsr ↦ by
        have h1 := coe_permutationGL_inv_mul_mul_permutationGL_apply (k := E) Fin.revPerm h r s
        simp only [Fin.revPerm_apply] at h1
        rw [show J * h * J = J⁻¹ * h * J by rw [hJinv], h1]; exact hj_lt (Fin.rev_lt_rev.mpr hsr)
      have hJ' : J * (gMap σ h)⁻¹ * J ∈ BGL (m + 1) E := by
        rw [← show (gMap σ (J * h * J))⁻¹ = J * (gMap σ h)⁻¹ * J by
          simp only [gMap, map_mul, J, map_permutationGL, mul_inv_rev, hJinv, mul_assoc]]
        exact inv_mem (by rw [gMap, ← coe_map σ.toRingHom ⟨_, hJ⟩]; exact (map _ _).2)
      intro a c hac; rw [show (pGL (R := E) w)⁻¹ * uFrob σ j * pGL w = uFrob σ h by
        simp [h, map_mul, map_inv, uFrob_permGL, hw_eq], uFrob_apply]
      have h2 := coe_permutationGL_inv_mul_mul_permutationGL_apply (k := E)
        Fin.revPerm (gMap σ h)⁻¹ c a
      simp only [Fin.revPerm_apply] at h2; rw [← h2, hJinv]
      exact UpperTriangularGroup.mem_iff.mp hJ' hac
    have hfix_jb : j = uFrob σ j ∧ b = uFrob σ b :=
      eq_and_eq_of_mul_permutationGL_mul_eq hj hj' hb (uFrob_mem_B σ hb) <| by
        calc j * pGL w * b = uFrob σ g.1 := hgb.symm.trans g.2.symm
          _ = _ := by rw [hgb, map_mul, map_mul, uFrob_permGL, hw_eq]
    let d₂ := diag ⟨b, hb⟩; have hd₂ : ∀ i, σ (d₂ i.rev) * d₂ i = 1 := fun i ↦ by
      let bσ := map σ.toRingHom ⟨b, hb⟩
      have h1 : (diag bσ i.rev : E) * (diag bσ⁻¹ i.rev : E) = 1 := by
        rw [map_inv, Pi.inv_apply, Units.mul_inv]
      have hdiag := congrArg (fun x : GL (Fin (m + 1)) E ↦ (x : Mat (m + 1) E) i i) hfix_jb.2
      rw [uFrob_apply] at hdiag; rw [show (diag bσ i.rev : E) = σ (d₂ i.rev) by
          rw [diag_apply_val, map_apply, diag_apply_val]; rfl,
        show (diag bσ⁻¹ i.rev : E) = d₂ i by
          rw [diag_apply_val, Subgroup.coe_inv, coe_map, diag_apply_val, hdiag]] at h1; exact h1
    have hd₂_fix : uFrob σ (diagGL d₂) = diagGL d₂ := diagGL_mem_UFG hd₂
    let u₂_gl : GL (Fin (m + 1)) E := (diagGL d₂)⁻¹ * (b * (diagGL d₂)⁻¹) * diagGL d₂
    have hu₂_u : u₂_gl ∈ UGL (m + 1) E := by
      simpa [u₂_gl, ← map_inv] using diagGL_conj_mem_upperUnitriangular d₂⁻¹
        ((mul_inv_diagGL_mem_upperUnitriangularGroup_iff ⟨b, hb⟩ d₂).mpr rfl)
    have hu₂_fix : u₂_gl ∈ UFG (m + 1) σ := by
      change uFrob σ u₂_gl = u₂_gl; simp only [u₂_gl, map_mul, map_inv, hd₂_fix, ← hfix_jb.2]
    let d : Fin (m + 1) → Eˣ := fun i ↦ d₂ (w⁻¹ i)
    have hw_inv_rev (i : Fin (m + 1)) : w⁻¹ i.rev = (w⁻¹ i).rev :=
      w.injective (by simp [Equiv.Perm.inv_def, hw_rev])
    refine ⟨w, d, ⟨⟨j, hfix_jb.1.symm⟩,
        unitriangularInversionGroup_le_upperUnitriangularGroup w hj⟩,
      ⟨⟨u₂_gl, hu₂_fix⟩, hu₂_u⟩, hw_rev, fun i ↦ by simp only [d, hw_inv_rev, hd₂], ?_⟩
    calc g.1 = j * (pGL w * diagGL d₂) * u₂_gl := by rw [hgb]; simp only [u₂_gl]; group
      _ = _ := by rw [show pGL (R := E) w * diagGL d₂ = diagGL d * pGL w by
        rw [← permutationGL_mul_diagGL_mul_inv, inv_mul_cancel_right]]

private theorem uFrob_tUnit [CommRing E] (σ : E ≃+* E) {i j : Fin n} (hij : i ≠ j) (x : E) :
    uFrob σ (transvectionUnit hij x) = transvectionUnit (Fin.rev_injective.ne hij.symm) (-σ x) := by
  have hm : gMap σ (transvectionUnit hij x) = transvectionUnit hij (σ x) := Units.ext <| by
    ext r s; change σ ((transvectionUnit hij x : Mat n E) r s) = _
    simp only [coe_transvectionUnit_eq_one_add_single, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply, map_add]; split_ifs <;> simp
  have hinv : (transvectionUnit hij (σ x))⁻¹ = transvectionUnit hij (-σ x) :=
    inv_eq_of_mul_eq_one_right
      (by rw [← transvectionUnit_add, add_neg_cancel, transvectionUnit_zero])
  apply Units.ext; ext r s
  change ((glTau ((gMap σ (transvectionUnit hij x))⁻¹) : GL (Fin n) E) : Mat n E) r s = _
  rw [hm, hinv, glAntiInvolution_apply, coe_transvectionUnit_eq_one_add_single,
    coe_transvectionUnit_eq_one_add_single]
  have h1 : (s.rev = r.rev) ↔ (r = s) := by rw [Fin.rev_inj, eq_comm]
  have h2 : (i = s.rev ∧ j = r.rev) ↔ (j.rev = r ∧ i.rev = s) :=
    ⟨fun ⟨ha, hb⟩ ↦ ⟨by rw [hb, Fin.rev_rev], by rw [ha, Fin.rev_rev]⟩,
     fun ⟨ha, hb⟩ ↦ ⟨by rw [← hb, Fin.rev_rev], by rw [← ha, Fin.rev_rev]⟩⟩
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, h1, h2]

private def uAntiDiag [CommRing E] {σ : E ≃+* E} (i : Fin n) (hi : i < i.rev) (x : E)
    (hx : x + σ x = 0) : UU n σ :=
  ⟨⟨transvectionUnit (Fin.ne_of_lt hi) x, by
    change uFrob σ (transvectionUnit _ x) = transvectionUnit _ x; rw [uFrob_tUnit]
    exact tEq _ _ (Fin.rev_rev i) rfl (eq_neg_of_add_eq_zero_left hx).symm⟩, tMem hi x⟩

private def uPair [CommRing E] {σ : E ≃+* E} (hσ : ∀ z, σ (σ z) = z) (i j : Fin n) (hij : i < j)
    (hsum : i.1 + j.1 + 1 < n) (hj : j ≠ j.rev) (x : E) : UU n σ :=
  have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
  have hir : i.rev ≠ i := fun h ↦ by have := congrArg Fin.val h; rw [Fin.val_rev] at this; omega
  ⟨⟨transvectionUnit (Fin.ne_of_lt hij) x * transvectionUnit (Fin.ne_of_lt hrev) (-σ x), by
    change uFrob σ (_ * _) = _ * _; rw [map_mul, uFrob_tUnit, uFrob_tUnit,
      transvectionUnit_comm _ _ (by rw [Fin.rev_rev]; exact hir) (by rw [Fin.rev_rev]; exact hj)]
    exact congrArg₂ (· * ·) (tEq _ _ (Fin.rev_rev i) (Fin.rev_rev j) (by simp [hσ])) rfl⟩,
    mul_mem (tMem hij x) (tMem hrev (-σ x))⟩

private def uTriple [Field E] {σ : E ≃+* E} (hσ : ∀ z, σ (σ z) = z) (i j : Fin n) (hij : i < j)
    (hj : j = j.rev) (x y : E) (hy : y + σ y = x * σ x) : UU n σ :=
  have hrev : j < i.rev := hj.symm ▸ Fin.rev_lt_rev.mpr hij
  have hi_lt : i < i.rev := lt_trans hij hrev
  ⟨⟨transvectionUnit (Fin.ne_of_lt hij) x * transvectionUnit (Fin.ne_of_lt hrev) (-σ x) *
      transvectionUnit (Fin.ne_of_lt hi_lt) y, by
    change uFrob σ _ = transvectionUnit (Fin.ne_of_lt hij) x *
      transvectionUnit (Fin.ne_of_lt hrev) (-σ x) * transvectionUnit (Fin.ne_of_lt hi_lt) y
    rw [map_mul, map_mul, uFrob_tUnit, uFrob_tUnit, uFrob_tUnit,
      tEq _ (Fin.ne_of_lt hrev) hj.symm rfl rfl,
      tEq _ (Fin.ne_of_lt hij) (Fin.rev_rev i) hj.symm (y := x) (by simp [hσ]),
      tEq _ (Fin.ne_of_lt hi_lt) (Fin.rev_rev i) rfl rfl]
    have hcomm := commutatorElement_transvectionUnit (Fin.ne_of_lt hij) (Fin.ne_of_lt hrev)
      (Fin.ne_of_lt hi_lt) x (-σ x)
    rw [commutatorElement_def] at hcomm
    let t1 := transvectionUnit (Fin.ne_of_lt hij) x
    let t2 := transvectionUnit (Fin.ne_of_lt hrev) (-σ x)
    have hc1 : transvectionUnit (Fin.ne_of_lt hi_lt) (x * (-σ x)) * (t2 * t1) = t1 * t2 := by
      dsimp only [t1, t2]; rw [← hcomm]; group
    have hc2 : transvectionUnit (Fin.ne_of_lt hi_lt) (x * σ x) * (t1 * t2) =
        t1 * t2 * transvectionUnit (Fin.ne_of_lt hi_lt) (x * σ x) := by
      dsimp only [t1, t2]; rw [← mul_assoc,
        transvectionUnit_comm _ _ (Fin.ne_of_gt hi_lt) (Fin.ne_of_gt hij), mul_assoc,
        transvectionUnit_comm (Fin.ne_of_lt hi_lt) (Fin.ne_of_lt hrev) (Fin.ne_of_gt hrev)
          (Fin.ne_of_gt hi_lt), ← mul_assoc]
    have hswap : t2 * t1 = t1 * t2 * transvectionUnit (Fin.ne_of_lt hi_lt) (x * σ x) := by
      rw [← hc2, ← hc1, ← mul_assoc, ← transvectionUnit_add, mul_neg, add_neg_cancel,
        transvectionUnit_zero, one_mul]
    change t2 * t1 * _ = t1 * t2 * _; rw [hswap, mul_assoc, ← transvectionUnit_add,
      show x * σ x + -σ y = y by linear_combination -hy]⟩,
    mul_mem (mul_mem (tMem hij x) (tMem hrev (-σ x))) (tMem hi_lt y)⟩

private noncomputable def uOffDiag [Field E] {σ : E ≃+* E} (hσ : IsFieldInvolution σ)
    (i j : Fin n) (hij : i < j) (hsum : i.1 + j.1 + 1 < n) (x : E) : UU n σ :=
  if hj : j = j.rev then
    have hy := trace_surj hσ (a := x * σ x) (by rw [map_mul, hσ.1, mul_comm])
    uTriple hσ.1 i j hij hj x hy.choose hy.choose_spec
  else uPair hσ.1 i j hij hsum hj x

private theorem uOffDiag_apply_le [Field E] {σ : E ≃+* E} (hσ : IsFieldInvolution σ)
    {i j : Fin n} (hij : i < j) (hsum : i.1 + j.1 + 1 < n) (x : E) {r s : Fin n}
    (hrs : r < s) (hdiff : s.1 - r.1 ≤ j.1 - i.1) :
    ((uOffDiag hσ i j hij hsum x).1.1 : Mat n E) r s =
      (if i = r ∧ j = s then x else 0) + (if j.rev = r ∧ i.rev = s then -σ x else 0) := by
  have ht_van (a b : Fin n) (hab : a < b) (hge : j.1 - i.1 ≤ b.1 - a.1) (z : E) (p q : Fin n)
      (hpq : p < q) (hlt : q.1 - p.1 < j.1 - i.1) : ((tU hab z).1 : Mat n E) p q = 0 := by
    have hne : ¬(a = p ∧ b = q) := by rintro ⟨rfl, rfl⟩; omega
    simp [coe_transvectionUnit_eq_one_add_single, Fin.ne_of_lt hpq, hne]
  have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij; by_cases hj : j = j.rev
  · have hy := trace_surj hσ (a := x * σ x) (by rw [map_mul, hσ.1, mul_comm])
    rw [show uOffDiag hσ i j hij hsum x = uTriple hσ.1 i j hij hj x hy.choose hy.choose_spec from
      dite_eq_left_of_eq_true (eq_true hj)]
    have hrev' : j < i.rev := hj.symm ▸ hrev; have hi_lt : i < i.rev := lt_trans hij hrev'
    have hrev_d : i.rev.1 - j.1 = j.1 - i.1 := by
      have := congrArg Fin.val hj; simp [Fin.val_rev] at this ⊢; omega
    have h12 : ((tU hij x * tU hrev' (-σ x) : UGL n E).1 : Mat n E) r s =
        ((tU hij x).1 : Mat n E) r s + ((tU hrev' (-σ x)).1 : Mat n E) r s :=
      mVan (ht_van i j hij le_rfl x) hrs hdiff
    have h12_van (p q : Fin n) (hpq : p < q) (hlt : q.1 - p.1 < j.1 - i.1) :
        ((tU hij x * tU hrev' (-σ x) : UGL n E).1 : Mat n E) p q = 0 := by
      rw [mVan (ht_van i j hij le_rfl x) hpq hlt.le, ht_van i j hij le_rfl x p q hpq hlt,
        ht_van j i.rev hrev' hrev_d.ge (-σ x) p q hpq hlt, add_zero]
    have h3 : ¬(i = r ∧ i.rev = s) := by
      rintro ⟨rfl, rfl⟩; have h1 := congrArg Fin.val hj; rw [Fin.val_rev] at h1 hdiff
      have : i.1 < j.1 := hij; omega
    change (((tU hij x * tU hrev' (-σ x)) * tU hi_lt _ : UGL n E).1 : Mat n E) r s = _
    rw [mVan h12_van hrs hdiff, h12]
    simp only [coe_transvectionUnit_eq_one_add_single, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply, Fin.ne_of_lt hrs, h3, hj.symm, ↓reduceIte, zero_add, add_zero]
  · rw [show uOffDiag hσ i j hij hsum x = uPair hσ.1 i j hij hsum hj x from
      dite_eq_right_of_eq_false (eq_false hj)]
    change ((tU hij x * tU hrev (-σ x) : UGL n E).1 : Mat n E) r s = _
    rw [mVan (ht_van i j hij le_rfl x) hrs hdiff]
    simp [coe_transvectionUnit_eq_one_add_single, Matrix.single_apply, Fin.ne_of_lt hrs]

private theorem uOffDiag_vanish_lt [Field E] {σ : E ≃+* E} (hσ : IsFieldInvolution σ)
    {i j : Fin n} (hij : i < j) (hsum : i.1 + j.1 + 1 < n) (x : E) {r s : Fin n}
    (hrs : r < s) (hlt : s.1 - r.1 < j.1 - i.1) :
    ((uOffDiag hσ i j hij hsum x).1.1 : Mat n E) r s = 0 := by
  rw [uOffDiag_apply_le hσ hij hsum x hrs hlt.le]
  simp [show ¬(i = r ∧ j = s) by rintro ⟨rfl, rfl⟩; omega,
    show ¬(j.rev = r ∧ i.rev = s) by rintro ⟨rfl, rfl⟩; simp [Fin.val_rev] at hlt; omega]

private theorem uAntiDiag_apply [CommRing E] {σ : E ≃+* E} {i : Fin n} (hi : i < i.rev) (x : E)
    (hx : x + σ x = 0) {r s : Fin n} (hrs : r < s) :
    ((uAntiDiag i hi x hx).1.1 : Mat n E) r s = if i = r ∧ i.rev = s then x else 0 := by
  simp [uAntiDiag, coe_transvectionUnit_eq_one_add_single, Matrix.single_apply, Fin.ne_of_lt hrs]

private theorem unitary_vanish_mirror [CommRing E] {σ : E ≃+* E} {u : UU n σ} {d : ℕ} (hd : 1 ≤ d)
    (hu : ∀ r s : Fin n, r < s → s.1 - r.1 < d → (u.1.1 : Mat n E) r s = 0)
    {i j : Fin n} (hij : i < j) (hdiff : j.1 - i.1 = d) :
    (u.1.1 : Mat n E) i j + σ ((u.1.1 : Mat n E) j.rev i.rev) = 0 := by
  have hm := congrFun (congrFun ((mem_unitary_iff_anti_mul σ u.1.1).mp u.1.2) i) j
  rw [Matrix.mul_apply, Matrix.one_apply_ne (Fin.ne_of_lt hij),
    Finset.sum_eq_add i j (Fin.ne_of_lt hij) (fun k _ ⟨hki, hkj⟩ ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)] at hm
  · have hdi : (u.1.1 : Mat n E) i.rev i.rev = 1 :=
      UpperUnitriangularGroup.apply_diag ⟨u.1.1, u.2⟩ i.rev
    have hdj : (u.1.1 : Mat n E) j j = 1 := UpperUnitriangularGroup.apply_diag ⟨u.1.1, u.2⟩ j
    simpa [Matrix.antitranspose_apply, hdi, hdj] using hm
  · simp only [Matrix.antitranspose_apply, Matrix.map_apply]
    by_cases h1 : k < i
    · have h0 : (u.1.1 : Mat n E) k.rev i.rev = 0 :=
        UpperUnitriangularGroup.isUpperTriangular ⟨u.1.1, u.2⟩ (Fin.rev_lt_rev.mpr h1)
      rw [h0, map_zero, zero_mul]
    · by_cases h2 : j < k
      · have h0 : (u.1.1 : Mat n E) k j = 0 :=
          UpperUnitriangularGroup.isUpperTriangular ⟨u.1.1, u.2⟩ h2
        rw [h0, mul_zero]
      · have hkj' : k < j := lt_of_le_of_ne (not_lt.mp h2) hkj
        rw [hu k.rev i.rev (Fin.rev_lt_rev.mpr (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hki)))
          (by simp only [Fin.val_rev]; have : k.1 < j.1 := hkj'; omega), map_zero, zero_mul]

private theorem unitary_peel_ge2 [Field E] {σ : E ≃+* E} (hσ : IsFieldInvolution σ)
    (φ : UU n σ →* ℂˣ) (d : ℕ) (hd : 2 ≤ d) (u : UU n σ)
    (hu : ∀ r s : Fin n, r < s → s.1 - r.1 < d → (u.1.1 : Mat n E) r s = 0)
    (hex : ∃ i j : Fin n, i < j ∧ j.1 - i.1 = d ∧ (u.1.1 : Mat n E) i j ≠ 0) :
    ∃ w : UU n σ, φ w = 1 ∧
      (∀ r s : Fin n, r < s → s.1 - r.1 < d → (w.1.1 : Mat n E) r s = 0) ∧
      (∀ r s : Fin n, r < s → s.1 - r.1 = d → (u.1.1 : Mat n E) r s = 0 →
        (w.1.1 : Mat n E) r s = 0) ∧
      (∃ r s : Fin n, r < s ∧ s.1 - r.1 = d ∧ (u.1.1 : Mat n E) r s ≠ 0 ∧
        (w.1.1 : Mat n E) r s + (u.1.1 : Mat n E) r s = 0) := by
  have hex' : ∃ i j : Fin n, i < j ∧ j.1 - i.1 = d ∧ i.1 + j.1 + 1 ≤ n ∧
      (u.1.1 : Mat n E) i j ≠ 0 := by
    obtain ⟨i, j, hij, hdiff, hnz⟩ := hex; by_cases hle : i.1 + j.1 + 1 ≤ n
    · exact ⟨i, j, hij, hdiff, hle, hnz⟩
    · refine ⟨j.rev, i.rev, Fin.rev_lt_rev.mpr hij, by simp [Fin.val_rev]; omega,
        by simp [Fin.val_rev]; omega, fun h0 ↦ hnz ?_⟩
      have hm := unitary_vanish_mirror (by omega) hu hij hdiff; rw [h0, map_zero, add_zero] at hm
      exact hm
  obtain ⟨i, j, hij, hdiff, hsum, hnz⟩ := hex'; let k : Fin n := ⟨i.1 + 1, by have := j.2; omega⟩
  have hik : i < k := Nat.lt_succ_self i.1; have hkj : k < j := by change i.1 + 1 < j.1; omega
  have h_ik_sum : i.1 + k.1 + 1 < n := by dsimp [k]; omega
  suffices hbuild : ∃ a b : UU n σ,
      (∀ r s : Fin n, r < s → s.1 - r.1 < d - 1 → (b.1.1 : Mat n E) r s = 0) ∧
      (∀ r s : Fin n, r < s → s.1 - r.1 = d → r.1 + s.1 + 1 ≤ n →
        (((a * b * a⁻¹ * b⁻¹ : UU n σ).1.1 : Mat n E) r s) =
          if r = i then -(u.1.1 : Mat n E) i j else 0) by
    obtain ⟨a, b, hb, hval⟩ := hbuild; let w : UU n σ := a * b * a⁻¹ * b⁻¹
    have hvw : ∀ r s : Fin n, r < s → s.1 - r.1 < d → (w.1.1 : Mat n E) r s = 0 :=
      (commutator_upperUnitriangular_vanish_and_entry (a := uuToU σ a) (b := uuToU σ b) hd hb).1
    refine ⟨w, by simp only [w, map_mul, map_inv]; rw [mul_comm (φ a), mul_assoc (φ b),
        mul_inv_cancel, mul_one, mul_inv_cancel],
      hvw, fun r s hrs hrd h0 ↦ ?_, i, j, hij, hdiff, hnz, by rw [hval i j hij hdiff hsum]; simp⟩
    by_cases hle : r.1 + s.1 + 1 ≤ n
    · rw [hval r s hrs hrd hle]; split_ifs with hri
      · subst hri; have hsj : s = j := Fin.ext (by omega); subst hsj; exact absurd h0 hnz
      · rfl
    · have hm_w := unitary_vanish_mirror (by omega) hvw hrs hrd
      have hm_u := unitary_vanish_mirror (by omega) hu hrs hrd; rw [h0, zero_add] at hm_u
      have hsr0 : (u.1.1 : Mat n E) s.rev r.rev = 0 :=
        by_contra fun h' ↦ (map_ne_zero σ).mpr h' hm_u
      have hwsr : (w.1.1 : Mat n E) s.rev r.rev = 0 := by
        rw [hval s.rev r.rev (Fin.rev_lt_rev.mpr hrs) (by simp [Fin.val_rev]; omega)
          (by simp [Fin.val_rev]; omega)]
        split_ifs with hsi
        · have hsi' := congrArg Fin.val hsi; rw [Fin.val_rev] at hsi'
          rw [hsi, show r.rev = j from Fin.ext (by rw [Fin.val_rev]; omega)] at hsr0
          exact absurd hsr0 hnz
        · rfl
      rw [hwsr, map_zero, add_zero] at hm_w; exact hm_w
  let c : E := -(u.1.1 : Mat n E) i j
  have hcomm_e (a b : UU n σ) (hb : ∀ r s : Fin n, r < s → s.1 - r.1 < d - 1 →
      (b.1.1 : Mat n E) r s = 0) (r s : Fin n) (hrs : r < s) (hrd : s.1 - r.1 = d) :
      (((a * b * a⁻¹ * b⁻¹ : UU n σ).1.1 : Mat n E) r s) =
        (a.1.1 : Mat n E) r ⟨r.1 + 1, by have := s.2; omega⟩ *
          (b.1.1 : Mat n E) ⟨r.1 + 1, by have := s.2; omega⟩ s -
        (b.1.1 : Mat n E) r ⟨s.1 - 1, by have := s.2; omega⟩ *
          (a.1.1 : Mat n E) ⟨s.1 - 1, by have := s.2; omega⟩ s :=
    (commutator_upperUnitriangular_vanish_and_entry (a := uuToU σ a) (b := uuToU σ b) hd hb).2
      r s hrs hrd
  have ha1 (z : E) (r s : Fin n) (hrs : r < s) (hrd : s.1 - r.1 = d) (hrle : r.1 + s.1 + 1 ≤ n) :
      ((uOffDiag hσ i k hik h_ik_sum z).1.1 : Mat n E) r ⟨r.1 + 1, by have := s.2; omega⟩ =
        if r = i then z else 0 := by
    rw [uOffDiag_apply_le hσ hik h_ik_sum z (Nat.lt_succ_self r.1) (by dsimp [k]; omega)]
    have hkr : ¬(k.rev = r ∧ i.rev = ⟨r.1 + 1, by have := s.2; omega⟩) := by
      rintro ⟨h1, _⟩; have := congrArg Fin.val h1; simp [k, Fin.val_rev] at this; omega
    have h1 : (i = r ∧ k = ⟨r.1 + 1, by have := s.2; omega⟩) ↔ r = i :=
      ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, Fin.ext (by dsimp [k]; rw [h])⟩⟩
    simp only [h1, hkr, ↓reduceIte, add_zero]
  have ha2 (z : E) (r s : Fin n) (hrs : r < s) (hrd : s.1 - r.1 = d) (hrle : r.1 + s.1 + 1 ≤ n) :
      ((uOffDiag hσ i k hik h_ik_sum z).1.1 : Mat n E) ⟨s.1 - 1, by have := s.2; omega⟩ s =
        (if s = k then z else 0) + (if r = i ∧ j = i.rev then -σ z else 0) := by
    rw [uOffDiag_apply_le hσ hik h_ik_sum z
      (show (⟨s.1 - 1, _⟩ : Fin n) < s by change s.1 - 1 < s.1; omega) (by dsimp [k]; omega)]
    have h1 : (i = ⟨s.1 - 1, by have := s.2; omega⟩ ∧ k = s) ↔ s = k :=
      ⟨fun h ↦ h.2.symm, fun h ↦
        ⟨Fin.ext (by have := congrArg Fin.val h; dsimp [k] at this ⊢; omega), h.symm⟩⟩
    have h2 : (k.rev = ⟨s.1 - 1, by have := s.2; omega⟩ ∧ i.rev = s) ↔ r = i ∧ j = i.rev :=
      ⟨fun ⟨_, hs⟩ ↦ by
        have hs' := congrArg Fin.val hs; rw [Fin.val_rev] at hs'; have : r.1 < s.1 := hrs
        have : i.1 < j.1 := hij; exact ⟨Fin.ext (by omega), Fin.ext (by rw [Fin.val_rev]; omega)⟩,
       fun ⟨hr, hjr⟩ ↦ by
        subst hr; have hj' := congrArg Fin.val hjr; rw [Fin.val_rev] at hj'; have : r.1 < s.1 := hrs
        exact ⟨Fin.ext (by simp [k, Fin.val_rev]; omega), Fin.ext (by rw [Fin.val_rev]; omega)⟩⟩
    simp only [h1, h2]
  by_cases hlt_sum : i.1 + j.1 + 1 < n
  · have hji_ne : j ≠ i.rev := fun h ↦ by
      have := congrArg Fin.val h; rw [Fin.val_rev] at this; omega
    by_cases hkj_sum : k.1 + j.1 + 1 < n
    · have hb : ∀ r s : Fin n, r < s → s.1 - r.1 < d - 1 →
          ((uOffDiag hσ k j hkj hkj_sum 1).1.1 : Mat n E) r s = 0 :=
        fun r s hrs hlt ↦ uOffDiag_vanish_lt hσ hkj hkj_sum 1 hrs (by dsimp [k]; omega)
      refine ⟨uOffDiag hσ i k hik h_ik_sum c, uOffDiag hσ k j hkj hkj_sum 1, hb,
        fun r s hrs hrd hrle ↦ ?_⟩
      rw [hcomm_e _ _ hb r s hrs hrd, ha1 c r s hrs hrd hrle, ha2 c r s hrs hrd hrle]
      simp only [hji_ne, and_false, ↓reduceIte, add_zero]
      have ht2 : ((uOffDiag hσ k j hkj hkj_sum 1).1.1 : Mat n E) r
          ⟨s.1 - 1, by have := s.2; omega⟩ * (if s = k then c else 0) = 0 := by
        split_ifs with hsk
        · subst hsk; rw [uOffDiag_apply_le hσ hkj hkj_sum 1
            (show r < ⟨k.1 - 1, _⟩ by change r.1 < k.1 - 1; omega) (by dsimp [k]; omega)]
          have h1 : ¬(k = r ∧ j = ⟨k.1 - 1, by have := k.2; omega⟩) := by
            rintro ⟨_, h⟩; have := congrArg Fin.val h; dsimp [k] at this; omega
          have h2 : ¬(j.rev = r ∧ k.rev = ⟨k.1 - 1, by have := k.2; omega⟩) := by
            rintro ⟨_, h⟩; have := congrArg Fin.val h; simp [k, Fin.val_rev] at this; omega
          simp [h1, h2]
        · rw [mul_zero]
      rw [ht2, sub_zero]; by_cases hri : r = i
      · subst hri; have : r.1 < j.1 := hij; have : r.1 < s.1 := hrs
        have hsj : s = j := Fin.ext (by omega); subst hsj
        rw [uOffDiag_apply_le hσ hkj hkj_sum 1 (show (⟨r.1 + 1, _⟩ : Fin n) < s by
          change r.1 + 1 < s.1; omega) (by dsimp [k]; omega)]
        have hne : ¬(s.rev = k ∧ k.rev = s) := by
          rintro ⟨h1, _⟩; have := congrArg Fin.val h1; simp [k, Fin.val_rev] at this; omega
        simp [show (⟨r.1 + 1, by have := s.2; omega⟩ : Fin n) = k from rfl, hne, c]
      · simp [hri]
    · obtain ⟨δ, hδ⟩ := exists_skew_unit hσ
      have hδ0 : (δ : E) + σ (δ : E) = 0 := by rw [hδ, add_neg_cancel]
      have hkj_eq : k.rev = j := Fin.ext (by rw [Fin.val_rev]; dsimp [k] at *; omega)
      have hk_lt : k < k.rev := hkj_eq.symm ▸ hkj
      have hb : ∀ r s : Fin n, r < s → s.1 - r.1 < d - 1 →
          ((uAntiDiag k hk_lt (δ : E) hδ0).1.1 : Mat n E) r s = 0 := fun r s hrs hlt ↦ by
        rw [uAntiDiag_apply hk_lt (δ : E) hδ0 hrs]
        simp [show ¬(k = r ∧ k.rev = s) by
          rintro ⟨rfl, rfl⟩; rw [hkj_eq] at hlt; dsimp [k] at hlt; omega]
      refine ⟨uOffDiag hσ i k hik h_ik_sum (c * (δ : E)⁻¹), uAntiDiag k hk_lt (δ : E) hδ0, hb,
        fun r s hrs hrd hrle ↦ ?_⟩
      rw [hcomm_e _ _ hb r s hrs hrd, ha1 _ r s hrs hrd hrle, ha2 _ r s hrs hrd hrle,
        uAntiDiag_apply hk_lt (δ : E) hδ0 (show r < ⟨s.1 - 1, _⟩ by change r.1 < s.1 - 1; omega)]
      have ht2 : ¬(k = r ∧ k.rev = ⟨s.1 - 1, by have := s.2; omega⟩) := by
        rintro ⟨rfl, h1⟩; rw [hkj_eq] at h1; have := congrArg Fin.val h1; dsimp [k] at *; omega
      simp only [ht2, ↓reduceIte, zero_mul, sub_zero]; by_cases hri : r = i
      · subst hri; have : r.1 < j.1 := hij; have : r.1 < s.1 := hrs
        have hsj : s = j := Fin.ext (by omega); subst hsj
        rw [uAntiDiag_apply hk_lt (δ : E) hδ0 (show (⟨r.1 + 1, _⟩ : Fin n) < s by
          change r.1 + 1 < s.1; omega)]
        simp [show (⟨r.1 + 1, by have := s.2; omega⟩ : Fin n) = k from rfl, hkj_eq, c]
      · simp [hri]
  · have hji : j = i.rev := Fin.ext (by rw [Fin.val_rev]; omega)
    have hcm : σ c = -c := by
      have hm := unitary_vanish_mirror (by omega) hu hij hdiff
      rw [show j.rev = i by rw [hji, Fin.rev_rev], ← hji] at hm
      simp only [c, map_neg]; linear_combination -hm
    obtain ⟨x, hx⟩ := sub_sigma_surj hσ (a := -c) (by rw [map_neg, hcm])
    have hikr : i < k.rev := by
      have hji' := congrArg Fin.val hji; rw [Fin.val_rev] at hji'
      change i.1 < n - (i.1 + 1 + 1); omega
    have hikr_sum : i.1 + k.rev.1 + 1 < n := by simp [Fin.val_rev, k]; omega
    have hb : ∀ r s : Fin n, r < s → s.1 - r.1 < d - 1 →
        ((uOffDiag hσ i k.rev hikr hikr_sum 1).1.1 : Mat n E) r s = 0 :=
      fun r s hrs hlt ↦ uOffDiag_vanish_lt hσ hikr hikr_sum 1 hrs (by simp [Fin.val_rev, k]; omega)
    refine ⟨uOffDiag hσ i k hik h_ik_sum x, uOffDiag hσ i k.rev hikr hikr_sum 1, hb,
      fun r s hrs hrd hrle ↦ ?_⟩
    rw [hcomm_e _ _ hb r s hrs hrd, ha1 x r s hrs hrd hrle, ha2 x r s hrs hrd hrle]
    by_cases hri : r = i
    · subst hri; have : r.1 < j.1 := hij; have : r.1 < s.1 := hrs
      have hji' := congrArg Fin.val hji; rw [Fin.val_rev] at hji'
      have hsj : s = r.rev := Fin.ext (by rw [Fin.val_rev]; omega); subst hsj
      rw [uOffDiag_apply_le hσ hikr hikr_sum 1 (show (⟨r.1 + 1, _⟩ : Fin n) < r.rev by
            change r.1 + 1 < r.rev.1; omega) (by simp [Fin.val_rev, k]; omega),
          uOffDiag_apply_le hσ hikr hikr_sum 1 (show r < ⟨r.rev.1 - 1, _⟩ by
            change r.1 < r.rev.1 - 1; omega) (by simp [Fin.val_rev, k]; omega)]
      have hkr1 : (⟨r.rev.1 - 1, by have := r.rev.2; omega⟩ : Fin n) = k.rev :=
        Fin.ext (by simp [Fin.val_rev, k]; omega)
      have hne1 : r ≠ k := Fin.ne_of_lt hik; have hne2 : r.rev ≠ k := Fin.ne_of_gt (hji ▸ hkj)
      simp only [hji, show (⟨r.1 + 1, by have := r.rev.2; omega⟩ : Fin n) = k from rfl, hkr1,
        Fin.rev_rev, map_one, and_true, hne1, hne2, hne1.symm, false_and, ↓reduceIte, zero_add,
        add_zero, mul_neg, mul_one, one_mul, sub_neg_eq_add]
      dsimp only [c] at hx; rw [hji] at hx; linear_combination -hx
    · simp only [hri, false_and, ↓reduceIte, zero_mul, add_zero, zero_sub]
      split_ifs with hsk
      · subst hsk; rw [uOffDiag_apply_le hσ hikr hikr_sum 1
          (show r < ⟨k.1 - 1, _⟩ by change r.1 < k.1 - 1; omega) (by simp [Fin.val_rev, k]; omega)]
        have h1 : ¬(i = r ∧ k.rev = ⟨k.1 - 1, by have := k.2; omega⟩) := fun h ↦ hri h.1.symm
        have h2 : ¬(k = r ∧ i.rev = ⟨k.1 - 1, by have := k.2; omega⟩) := by
          rintro ⟨_, h⟩; have := congrArg Fin.val h; simp [k, Fin.val_rev] at this; omega
        simp [h1, h2]
      · simp

private theorem unitary_hom_eq_one_of_vanish_superDiag [Field E] {σ : E ≃+* E}
    (hσ : IsFieldInvolution σ) (φ : UU n σ →* ℂˣ) (u : UU n σ)
    (hu : ∀ (i : Fin n) (hi : i.1 + 1 < n), (u.1.1 : Mat n E) i ⟨i.1 + 1, hi⟩ = 0) : φ u = 1 :=
  hom_eq_one_of_diag_peel (uuToU σ) (uuToU_inj σ) φ (d0 := 2)
    (fun d v hd _ hv hex ↦ unitary_peel_ge2 hσ φ d hd v hv hex) u fun r s hrs hlt ↦ by
      have : r.1 < s.1 := hrs; have hr : r.1 + 1 < n := by have := s.2; omega
      have hs : s = ⟨r.1 + 1, hr⟩ := Fin.ext (by dsimp; omega); subst hs; exact hu r hr

private theorem unitary_hom_eq_one_of_vanish_simple [Field E] {σ : E ≃+* E}
    (hσ : IsFieldInvolution σ) (φ : UU n σ →* ℂˣ)
    (h1 : ∀ (i : Fin n) (hi : i.1 + 1 < n) (hsum : i.1 + (i.1 + 1) + 1 < n) (x : E),
      φ (uOffDiag hσ i ⟨i.1 + 1, hi⟩ (Nat.lt_succ_self i.1) hsum x) = 1)
    (h2 : ∀ (i : Fin n) (hi : i < i.rev) (_ : i.rev.1 = i.1 + 1) (x : E) (hx : x + σ x = 0),
      φ (uAntiDiag i hi x hx) = 1) (u : UU n σ) : φ u = 1 :=
  hom_eq_one_of_diag_peel (uuToU σ) (uuToU_inj σ) φ (d0 := 1) (fun d v hd _ hv hex ↦ by
    by_cases hd2 : 2 ≤ d
    · exact unitary_peel_ge2 hσ φ d hd2 v hv hex
    · have hd1 : d = 1 := by omega
      subst hd1
      have hex' : ∃ i : Fin n, ∃ hi : i.1 + 1 < n, i.1 + (i.1 + 1) + 1 ≤ n ∧
          (v.1.1 : Mat n E) i ⟨i.1 + 1, hi⟩ ≠ 0 := by
        obtain ⟨i, j, hij, hdiff, hnz⟩ := hex; have : i.1 < j.1 := hij
        have hi : i.1 + 1 < n := by have := j.2; omega
        have hj : j = ⟨i.1 + 1, hi⟩ := Fin.ext (by dsimp; omega); subst hj
        by_cases hle : i.1 + (i.1 + 1) + 1 ≤ n
        · exact ⟨i, hi, hle, hnz⟩
        · let i' : Fin n := (⟨i.1 + 1, hi⟩ : Fin n).rev
          have hi' : i'.1 + 1 < n := by simp [i', Fin.val_rev]; omega
          refine ⟨i', hi', by simp [i', Fin.val_rev]; omega, fun h0 ↦ hnz ?_⟩
          have hm := unitary_vanish_mirror le_rfl hv
            (show i < ⟨i.1 + 1, hi⟩ from Nat.lt_succ_self i.1) (by dsimp; omega)
          rw [show (⟨i'.1 + 1, hi'⟩ : Fin n) = i.rev from
            Fin.ext (by simp [i', Fin.val_rev]; omega)] at h0
          rw [h0, map_zero, add_zero] at hm; exact hm
      obtain ⟨i, hi, hle, hnz⟩ := hex'; let j : Fin n := ⟨i.1 + 1, hi⟩
      have hij : i < j := Nat.lt_succ_self i.1; by_cases hlt : i.1 + (i.1 + 1) + 1 < n
      · refine ⟨uOffDiag hσ i j hij hlt (-(v.1.1 : Mat n E) i j), h1 i hi hlt _,
          fun _ _ _ h ↦ by omega, fun r s hrs hrd h0 ↦ ?_, i, j, hij, by simp [j], hnz, ?_⟩
        · change ((uOffDiag hσ i j hij hlt _).1.1 : Mat n E) r s = 0
          rw [uOffDiag_apply_le hσ hij hlt _ hrs (by simp [j]; omega)]
          have hb : ¬(j.rev = r ∧ i.rev = s) := by
            rintro ⟨rfl, rfl⟩; have hm := unitary_vanish_mirror le_rfl hv hij (by simp [j])
            change (v.1.1 : Mat n E) j.rev i.rev = 0 at h0; rw [h0, map_zero, add_zero] at hm
            exact hnz hm
          simp [show ¬(i = r ∧ j = s) by rintro ⟨rfl, rfl⟩; exact hnz h0, hb]
        · change ((uOffDiag hσ i j hij hlt _).1.1 : Mat n E) i j + (v.1.1 : Mat n E) i j = 0
          rw [uOffDiag_apply_le hσ hij hlt _ hij (by simp [j])]
          simp [show ¬(j.rev = i ∧ i.rev = j) by
            rintro ⟨h, _⟩; have := congrArg Fin.val h; simp [j, Fin.val_rev] at this; omega]
      · have hjeq : i.rev = j := Fin.ext (by rw [Fin.val_rev]; dsimp [j]; omega)
        have hlt_r : i < i.rev := hjeq.symm ▸ hij
        have hx : -(v.1.1 : Mat n E) i j + σ (-(v.1.1 : Mat n E) i j) = 0 := by
          have hm := unitary_vanish_mirror le_rfl hv hij (by simp [j])
          rw [show j.rev = i by rw [← hjeq, Fin.rev_rev], hjeq] at hm
          rw [map_neg]; linear_combination -hm
        refine ⟨uAntiDiag i hlt_r (-(v.1.1 : Mat n E) i j) hx, h2 i hlt_r (by rw [hjeq]) _ hx,
          fun _ _ _ h ↦ by omega, fun r s hrs hrd h0 ↦ ?_, i, j, hij, by simp [j], hnz, ?_⟩
        · change ((uAntiDiag i hlt_r _ hx).1.1 : Mat n E) r s = 0
          rw [uAntiDiag_apply hlt_r _ hx hrs]
          simp [show ¬(i = r ∧ i.rev = s) by rintro ⟨rfl, rfl⟩; rw [hjeq] at h0; exact hnz h0]
        · change ((uAntiDiag i hlt_r _ hx).1.1 : Mat n E) i j + (v.1.1 : Mat n E) i j = 0
          rw [uAntiDiag_apply hlt_r _ hx hij]; simp [hjeq]) u fun _ _ _ h ↦ by omega

private theorem superDiagSum_skew [Field E] {σ : E ≃+* E} (u : UU n σ) :
    σ (superDiagSum (uuToU σ u)) = -superDiagSum (uuToU σ u) := by
  rw [superDiagSum_eq_sum, map_sum, ← Finset.sum_neg_distrib]
  refine (Fintype.sum_equiv (revShiftEquiv n) _ _ fun i ↦ ?_).symm
  have hm := unitary_vanish_mirror le_rfl (fun _ _ _ h ↦ by omega) (u := u)
    (show i.1 < ⟨i.1.1 + 1, i.2⟩ from Nat.lt_succ_self i.1.1) (by dsimp; omega)
  rw [show i.1.rev = ⟨(revShiftEquiv n i).1.1 + 1, (revShiftEquiv n i).2⟩ from
    Fin.ext (by simp only [Fin.val_rev, revShiftEquiv_coe]; have := i.2; omega)] at hm
  exact (eq_neg_of_add_eq_zero_left (by rwa [add_comm] at hm)).symm

private theorem skewDivMem [Field E] {σ : E ≃+* E} (hσ : IsFieldInvolution σ) {δ : Eˣ}
    (hδ : σ δ = -δ) (z : E) : (δ : E)⁻¹ * (z - σ z) ∈ fixedSubfield σ := by
  change σ _ = _; rw [map_mul, map_inv₀, hδ, map_sub, hσ.1, inv_neg]; ring

private theorem exists_skewDiv_eq [Field E] {σ : E ≃+* E} (hσ : IsFieldInvolution σ) {δ : Eˣ}
    (hδ : σ δ = -δ) (t : fixedSubfield σ) :
    ∃ x : E, (⟨(δ : E)⁻¹ * (x - σ x), skewDivMem hσ hδ x⟩ : fixedSubfield σ) = t := by
  obtain ⟨x, hx⟩ := sub_sigma_surj hσ (a := (δ : E) * t.1)
    (by rw [map_mul, hδ, show σ t.1 = t.1 from t.2, neg_mul])
  exact ⟨x, Subtype.ext (by
    change (δ : E)⁻¹ * _ = t.1; rw [hx, inv_mul_cancel_left₀ (Units.ne_zero δ)])⟩

private def unitaryStd [Field E] {σ : E ≃+* E} {δ : Eˣ} (hδ : σ δ = -δ)
    (χF : AddChar (fixedSubfield σ) ℂ) : UU n σ →* ℂˣ :=
  MonoidHom.mk' (fun u ↦ addCharToUnits χF ⟨(δ : E)⁻¹ * superDiagSum (uuToU σ u), by
    change σ _ = _; rw [map_mul, map_inv₀, hδ, superDiagSum_skew, inv_neg, neg_mul_neg]⟩)
    fun u v ↦ by
      rw [← addCharToUnits_add]; congr 1; apply Subtype.ext
      change (δ : E)⁻¹ * superDiagSum (uuToU σ (u * v)) =
        (δ : E)⁻¹ * superDiagSum (uuToU σ u) + (δ : E)⁻¹ * superDiagSum (uuToU σ v)
      rw [map_mul, superDiagSum_mul, mul_add]

private theorem unitaryStd_val_of_sum [Field E] {σ : E ≃+* E} {δ : Eˣ} (hδ : σ δ = -δ)
    (χF : AddChar (fixedSubfield σ) ℂ) (u : UU n σ) (t : fixedSubfield σ)
    (ht : (δ : E)⁻¹ * superDiagSum (uuToU σ u) = t.1) : (unitaryStd hδ χF u : ℂ) = χF t :=
  congrArg χF (Subtype.ext ht)

private theorem unitaryStd_uTau [Field E] {σ : E ≃+* E} {δ : Eˣ} (hδ : σ δ = -δ)
    (χF : AddChar (fixedSubfield σ) ℂ) (u : UU n σ) :
    unitaryStd hδ χF ⟨uTau σ u.1, glAntiInvolution_mem_upperUnitriangular u.2⟩ =
      unitaryStd hδ χF u := Units.ext <| congrArg χF <| Subtype.ext <|
  congrArg ((δ : E)⁻¹ * ·) (superDiagSum_glAntiInvolution (uuToU σ u))

private theorem superDiagSum_conj_uu [CommRing E] {σ : E ≃+* E} (m : UFG n σ) (u : UU n σ)
    {hu : m.1 * u.1.1 * m.1⁻¹ ∈ UGL n E} {hu' : m * u.1 * m⁻¹ ∈ UU n σ} :
    superDiagSum (uuToU σ ⟨m * u.1 * m⁻¹, hu'⟩) = superDiagSum ⟨m.1 * u.1.1 * m.1⁻¹, hu⟩ :=
  congrArg superDiagSum (Subtype.ext rfl)

private theorem conj_monomial_uOffDiag [Field E] {σ : E ≃+* E} (hσ : IsFieldInvolution σ)
    {d : Fin n → Eˣ} {w : Equiv.Perm (Fin n)} (hw : ∀ i, w i.rev = (w i).rev)
    (hd : ∀ i, σ (d i.rev) * d i = 1) {i j : Fin n} (hij : i < j) (hsum : i.1 + j.1 + 1 < n)
    (hlt : w i < w j) (x : E) :
    let m := diagGL d * pGL w
    ∃ hu : m * (uOffDiag hσ i j hij hsum x).1.1 * m⁻¹ ∈ UGL n E,
      superDiagSum ⟨m * (uOffDiag hσ i j hij hsum x).1.1 * m⁻¹, hu⟩ =
        if (w j).1 = (w i).1 + 1 then
          ((d (w i) : E) * ((d (w j))⁻¹ : Eˣ)) * x -
            σ (((d (w i) : E) * ((d (w j))⁻¹ : Eˣ)) * x)
        else 0 := by
  intro m; have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
  have hw_rev_lt : (w j).rev < (w i).rev := Fin.rev_lt_rev.mpr hlt
  have hcr : (d (w j).rev : E) * (-σ x) * ((d (w i).rev)⁻¹ : Eˣ) =
      -σ (((d (w i) : E) * ((d (w j))⁻¹ : Eˣ)) * x) := by
    have h1 : (d (w j).rev : E) = (σ (d (w j)))⁻¹ := (inv_eq_of_mul_eq_one_right (by
      rw [← hσ.1 (d (w j).rev), ← map_mul, mul_comm, hd (w j), map_one])).symm
    have h2 : ((d (w i).rev)⁻¹ : Eˣ) = σ (d (w i)) := by
      rw [Units.val_inv_eq_inv_val]
      exact inv_eq_of_mul_eq_one_left (by simpa [Fin.rev_rev] using hd (w i).rev)
    rw [h1, h2, map_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, mul_neg, neg_mul]; ring
  have hstep_iff : (w i).rev.1 = (w j).rev.1 + 1 ↔ (w j).1 = (w i).1 + 1 := by
    simp only [Fin.val_rev]; have := (w i).2; have := (w j).2; omega
  by_cases hj : j = j.rev
  · have hy := trace_surj hσ (a := x * σ x) (by rw [map_mul, hσ.1, mul_comm])
    rw [show uOffDiag hσ i j hij hsum x = uTriple hσ.1 i j hij hj x hy.choose hy.choose_spec by
      unfold uOffDiag; exact dite_eq_left_of_eq_true (eq_true hj)]
    have hwj : w j = (w j).rev := by rw [← hw, ← hj]
    have hlt2 : w j < (w i).rev := hwj.symm ▸ hw_rev_lt
    have hlt3 : w i < (w i).rev := lt_trans hlt hlt2
    have hcm : m * (uTriple hσ.1 i j hij hj x hy.choose hy.choose_spec).1.1 * m⁻¹ =
        (tU hlt ((d (w i) : E) * x * ((d (w j))⁻¹ : Eˣ))).1 *
        (tU hlt2 ((d (w j) : E) * (-σ x) * ((d (w i).rev)⁻¹ : Eˣ))).1 *
        (tU hlt3 ((d (w i) : E) * hy.choose * ((d (w i).rev)⁻¹ : Eˣ))).1 := by
      change m * (transvectionUnit _ x * transvectionUnit _ (-σ x) *
        transvectionUnit _ hy.choose) * m⁻¹ = _
      rw [show ∀ a b c : GL (Fin n) E, m * (a * b * c) * m⁻¹ =
        (m * a * m⁻¹) * (m * b * m⁻¹) * (m * c * m⁻¹) by intros; group,
        conj_monomial_transvectionUnit, conj_monomial_transvectionUnit,
        conj_monomial_transvectionUnit]
      exact congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (tEq _ _ rfl (hw i) (by rw [hw i])))
        (tEq _ _ rfl (hw i) (by rw [hw i]))
    refine ⟨hcm ▸ mul_mem (mul_mem (tMem hlt _) (tMem hlt2 _)) (tMem hlt3 _), ?_⟩
    rw [show (⟨_, _⟩ : UGL n E) = tU hlt _ * tU hlt2 _ * tU hlt3 _ from Subtype.ext hcm,
      superDiagSum_mul, superDiagSum_mul, sSumT, sSumT, sSumT]
    have hno3 : (w i).rev.1 ≠ (w i).1 + 1 := by
      have : (w i).1 < (w j).1 := hlt; have : (w j).1 < (w i).rev.1 := hlt2; omega
    have hst2 : (w i).rev.1 = (w j).1 + 1 ↔ (w j).1 = (w i).1 + 1 := by
      rw [← hwj] at hstep_iff; exact hstep_iff
    simp only [hno3, ↓reduceIte, add_zero]; by_cases hst : (w j).1 = (w i).1 + 1
    · simp only [hst, hst2.mpr hst, ↓reduceIte]; rw [← hwj] at hcr; rw [hcr]; ring
    · simp only [hst, mt hst2.mp hst, ↓reduceIte, add_zero]
  · rw [show uOffDiag hσ i j hij hsum x = uPair hσ.1 i j hij hsum hj x by
      unfold uOffDiag; exact dite_eq_right_of_eq_false (eq_false hj)]
    have hcm : m * (uPair hσ.1 i j hij hsum hj x).1.1 * m⁻¹ =
        (tU hlt ((d (w i) : E) * x * ((d (w j))⁻¹ : Eˣ))).1 *
        (tU hw_rev_lt ((d (w j).rev : E) * (-σ x) * ((d (w i).rev)⁻¹ : Eˣ))).1 := by
      change m * (transvectionUnit _ x * transvectionUnit _ (-σ x)) * m⁻¹ = _
      rw [show ∀ a b : GL (Fin n) E, m * (a * b) * m⁻¹ = (m * a * m⁻¹) * (m * b * m⁻¹) by
        intros; group, conj_monomial_transvectionUnit, conj_monomial_transvectionUnit]
      exact congrArg₂ (· * ·) rfl (tEq _ _ (hw j) (hw i) (by rw [hw j, hw i]))
    refine ⟨hcm ▸ mul_mem (tMem hlt _) (tMem hw_rev_lt _), ?_⟩
    rw [show (⟨_, _⟩ : UGL n E) = tU hlt _ * tU hw_rev_lt _ from Subtype.ext hcm,
      superDiagSum_mul, sSumT, sSumT]
    by_cases hst : (w j).1 = (w i).1 + 1
    · simp only [hst, hstep_iff.mpr hst, ↓reduceIte]; rw [hcr]; ring
    · simp only [hst, mt hstep_iff.mp hst, ↓reduceIte, add_zero]

private theorem conj_monomial_uAntiDiag [Field E] {σ : E ≃+* E} {d : Fin n → Eˣ}
    {w : Equiv.Perm (Fin n)} (hw : ∀ i, w i.rev = (w i).rev) {i : Fin n} (hi : i < i.rev)
    (hlt : w i < (w i).rev) (x : E) (hx : x + σ x = 0) :
    let m := diagGL d * pGL w
    ∃ hu : m * (uAntiDiag i hi x hx).1.1 * m⁻¹ ∈ UGL n E,
      superDiagSum ⟨m * (uAntiDiag i hi x hx).1.1 * m⁻¹, hu⟩ =
        if (w i).rev.1 = (w i).1 + 1 then (d (w i) : E) * x * ((d (w i).rev)⁻¹ : Eˣ) else 0 := by
  intro m; have hcm : m * (uAntiDiag i hi x hx).1.1 * m⁻¹ =
      (tU hlt ((d (w i) : E) * x * ((d (w i).rev)⁻¹ : Eˣ))).1 := by
    change m * transvectionUnit _ x * m⁻¹ = _; rw [conj_monomial_transvectionUnit]
    exact tEq _ _ rfl (hw i) (by rw [hw i])
  exact ⟨hcm ▸ tMem hlt _, by rw [show (⟨_, _⟩ : UGL n E) = tU hlt _ from Subtype.ext hcm, sSumT]⟩

private theorem superDiagSum_uOffDiag [Field E] {σ : E ≃+* E} (hσ : IsFieldInvolution σ)
    {i : Fin n} (hi : i.1 + 1 < n) (hsum : i.1 + (i.1 + 1) + 1 < n) (x : E) :
    superDiagSum (uuToU σ (uOffDiag hσ i ⟨i.1 + 1, hi⟩ (Nat.lt_succ_self i.1) hsum x)) =
      x - σ x := by
  obtain ⟨hu0, hs0⟩ := conj_monomial_uOffDiag hσ (d := 1) (w := 1) (fun _ ↦ rfl) (fun _ ↦ by simp)
    (show i < ⟨i.1 + 1, hi⟩ from Nat.lt_succ_self i.1) hsum (Nat.lt_succ_self i.1) x
  rw [show uuToU σ _ = ⟨(diagGL 1 * pGL 1) * _ * (diagGL 1 * pGL 1)⁻¹, hu0⟩ from
    Subtype.ext (by simp [uuToU]), hs0]; simp

private theorem superDiagSum_uAntiDiag [Field E] {σ : E ≃+* E} {i : Fin n} (hi : i < i.rev)
    (hstep : i.rev.1 = i.1 + 1) (x : E) (hx : x + σ x = 0) :
    superDiagSum (uuToU σ (uAntiDiag i hi x hx)) = x := by
  obtain ⟨hu0, hs0⟩ := conj_monomial_uAntiDiag (d := 1) (w := 1) (fun _ ↦ rfl) hi hi x hx
  rw [show uuToU σ _ = ⟨(diagGL 1 * pGL 1) * _ * (diagGL 1 * pGL 1)⁻¹, hu0⟩ from
    Subtype.ext (by simp [uuToU]), hs0]
  simp only [Equiv.Perm.one_apply, hstep, ↓reduceIte, Pi.one_apply, Units.val_one, one_mul, inv_one,
    mul_one]

private theorem unitary_bruhat_step_lt [Field E] {σ : E ≃+* E} (hσ : IsFieldInvolution σ)
    {δ : Eˣ} (hδ : σ δ = -δ) {χF : AddChar (fixedSubfield σ) ℂ} (hχF : χF ≠ 1)
    {d : Fin n → Eˣ} {w : Equiv.Perm (Fin n)} (hw_rev : ∀ i, w i.rev = (w i).rev)
    (hd_u : ∀ i, σ (d i.rev) * d i = 1) (hm_mem : diagGL d * pGL w ∈ UFG n σ)
    (hcompat : ∀ v₁ v₂ : UU n σ, (v₁ : UFG n σ) * ⟨diagGL d * pGL w, hm_mem⟩ =
      ⟨diagGL d * pGL w, hm_mem⟩ * v₂ → unitaryStd hδ χF v₁ = unitaryStd hδ χF v₂)
    {i₀ : Fin n} (hi₀ : i₀.1 + 1 < n) (hsum : i₀.1 + (i₀.1 + 1) + 1 < n)
    (hlt : w i₀ < w ⟨i₀.1 + 1, hi₀⟩) :
    (w ⟨i₀.1 + 1, hi₀⟩).1 = (w i₀).1 + 1 ∧ d (w i₀) = d (w ⟨i₀.1 + 1, hi₀⟩) := by
  let m : UFG n σ := ⟨diagGL d * pGL w, hm_mem⟩
  let j₀ : Fin n := ⟨i₀.1 + 1, hi₀⟩; let c : E := (d (w i₀) : E) * ((d (w j₀))⁻¹ : Eˣ)
  have hcomp (x : E) : (if (w j₀).1 = (w i₀).1 + 1 then
      χF ⟨(δ : E)⁻¹ * (c * x - σ (c * x)), skewDivMem hσ hδ _⟩ else 1) =
      χF ⟨(δ : E)⁻¹ * (x - σ x), skewDivMem hσ hδ x⟩ := by
    let u := uOffDiag hσ i₀ j₀ (Nat.lt_succ_self i₀.1) hsum x
    obtain ⟨hu1, hs1⟩ := conj_monomial_uOffDiag hσ hw_rev hd_u (Nat.lt_succ_self i₀.1) hsum hlt x
    have h0 := congrArg Units.val (hcompat ⟨m * u.1 * m⁻¹, hu1⟩ u
      (Subtype.ext (by simp only [Subgroup.coe_mul, Subgroup.coe_inv, m]; group)))
    rw [unitaryStd_val_of_sum hδ χF u ⟨(δ : E)⁻¹ * (x - σ x), skewDivMem hσ hδ x⟩
      (by rw [superDiagSum_uOffDiag])] at h0
    have h1' := (superDiagSum_conj_uu m u (hu := hu1) (hu' := hu1)).trans hs1
    by_cases hst : (w j₀).1 = (w i₀).1 + 1
    · simp only [hst, ↓reduceIte] at ⊢; dsimp only [j₀] at hst; simp only [hst, ↓reduceIte] at h1'
      rwa [unitaryStd_val_of_sum hδ χF _ ⟨(δ : E)⁻¹ * (c * x - σ (c * x)), skewDivMem hσ hδ _⟩
        (by rw [h1'])] at h0
    · simp only [hst, ↓reduceIte] at ⊢; dsimp only [j₀] at hst; simp only [hst, ↓reduceIte] at h1'
      rwa [unitaryStd_val_of_sum hδ χF _ 0 (by change _ = 0; rw [h1', mul_zero]),
        AddChar.map_zero_eq_one] at h0
  have hstep : (w j₀).1 = (w i₀).1 + 1 := by
    by_contra hne; apply hχF; ext t; obtain ⟨x, hx⟩ := exists_skewDiv_eq hσ hδ t
    have h1 := hcomp x; simp only [hne, ↓reduceIte, hx] at h1; exact h1.symm
  refine ⟨hstep, mul_inv_eq_one.mp (Units.ext ?_)⟩
  by_contra hne; apply hχF; ext t; have hcne : c ≠ 1 := by simpa [c, j₀] using hne
  obtain ⟨y, hy⟩ := exists_skewDiv_eq hσ hδ t; let x : E := (c - 1)⁻¹ * y
  have hsub : c * x - x = y := by rw [← sub_one_mul, mul_inv_cancel_left₀ (sub_ne_zero.mpr hcne)]
  have h1 := hcomp x; simp only [hstep, ↓reduceIte] at h1
  have hadd : (⟨(δ : E)⁻¹ * (y - σ y), skewDivMem hσ hδ y⟩ : fixedSubfield σ) +
      ⟨(δ : E)⁻¹ * (x - σ x), skewDivMem hσ hδ x⟩ =
      ⟨(δ : E)⁻¹ * (c * x - σ (c * x)), skewDivMem hσ hδ _⟩ := Subtype.ext (by
    change (δ : E)⁻¹ * (y - σ y) + (δ : E)⁻¹ * (x - σ x) = (δ : E)⁻¹ * (c * x - σ (c * x))
    rw [← hsub, map_sub]; ring)
  have hm := congrArg χF hadd; rw [AddChar.map_add_eq_mul, h1, hy] at hm
  exact mul_right_cancel₀ (addCharToUnits χF _).ne_zero (hm.trans (one_mul _).symm)

private theorem unitary_bruhat_support [Field E] [Finite E] {σ : E ≃+* E} (hσ : IsFieldInvolution σ)
    {δ : Eˣ} (hδ : σ δ = -δ) {χF : AddChar (fixedSubfield σ) ℂ} (hχF : χF ≠ 1) (g : UFG n σ) :
    (∃ u₁ u₂ : UU n σ, (u₁ : UFG n σ) * g = g * u₂ ∧
      unitaryStd hδ χF u₁ ≠ unitaryStd hδ χF u₂) ∨
    (∃ u₁ u₂ : UU n σ, uTau σ g = (u₁ : UFG n σ) * g * u₂ ∧
      unitaryStd hδ χF u₁ * unitaryStd hδ χF u₂ = 1) := by
  obtain ⟨w, d, u₁, u₂, hw_rev, hd_u, hg⟩ := unitary_bruhat hσ g
  have hm_mem : diagGL d * pGL w ∈ UFG n σ := mul_mem (diagGL_mem_UFG hd_u) (by
    change uFrob σ (pGL w) = pGL w; rw [uFrob_permGL]; congr 1; ext i; simp [hw_rev])
  let m : UFG n σ := ⟨diagGL d * pGL w, hm_mem⟩
  refine doubleCoset_support_of_fixed_rep _ (unitaryStd hδ χF) (uTau σ)
    (fun a b ↦ Subtype.ext (glAntiInvolution_mul a.1 b.1))
    (fun _ hu ↦ glAntiInvolution_mem_upperUnitriangular hu) (unitaryStd_uTau hδ χF)
    (m := m) u₁ u₂ (Subtype.ext hg) fun hcompat ↦
      Subtype.ext <| glAntiInvolution_monomial_eq_self d w fun i hi ↦ ?_
  let j : Fin n := ⟨i.1 + 1, hi⟩; have hij : i < j := Nat.lt_succ_self i.1
  rcases lt_or_gt_of_ne (w.injective.ne (Fin.ne_of_lt hij)) with hlt | hgt
  · right; rcases lt_trichotomy (i.1 + (i.1 + 1) + 1) n with hsum | heq_sum | hgt_sum
    · exact unitary_bruhat_step_lt hσ hδ hχF hw_rev hd_u hm_mem hcompat hi hsum hlt
    · have hjeq : i.rev = j := Fin.ext (by rw [Fin.val_rev]; dsimp [j]; omega)
      have hlt_r : i < i.rev := hjeq.symm ▸ hij
      have hwj : (w i).rev = w j := (hw_rev i).symm.trans (congrArg w hjeq)
      have hwi_lt : w i < (w i).rev := hwj.symm ▸ hlt
      let c : E := (d (w i) : E) * ((d (w j))⁻¹ : Eˣ)
      have hc_fix : σ c = c := by
        have h1 : ((d (w j))⁻¹ : Eˣ) = σ (d (w i)) := by
          rw [← hwj, Units.val_inv_eq_inv_val]
          exact inv_eq_of_mul_eq_one_left (by simpa [Fin.rev_rev] using hd_u (w i).rev)
        simp only [c, h1, map_mul, hσ.1, mul_comm]
      have hcompat_a (t : fixedSubfield σ) :
          (if (w j).1 = (w i).1 + 1 then χF (⟨c, hc_fix⟩ * t) else 1) = χF t := by
        let x : E := (δ : E) * t.1
        have hx : x + σ x = 0 := by simp [x, map_mul, hδ, show σ t.1 = t.1 from t.2]
        let u := uAntiDiag i hlt_r x hx
        obtain ⟨hu1, hs1⟩ := conj_monomial_uAntiDiag hw_rev hlt_r hwi_lt x hx
        have h0 := congrArg Units.val (hcompat ⟨m * u.1 * m⁻¹, hu1⟩ u
          (Subtype.ext (by simp only [Subgroup.coe_mul, Subgroup.coe_inv, m]; group)))
        rw [hwj] at hs1
        rw [unitaryStd_val_of_sum hδ χF u t (by
          rw [superDiagSum_uAntiDiag hlt_r (by rw [hjeq]), inv_mul_cancel_left₀ (Units.ne_zero δ)])]
          at h0
        have h1' := (superDiagSum_conj_uu m u (hu := hu1) (hu' := hu1)).trans hs1
        by_cases hst : (w j).1 = (w i).1 + 1
        · simp only [hst, ↓reduceIte] at h1' ⊢
          rwa [unitaryStd_val_of_sum hδ χF _ (⟨c, hc_fix⟩ * t) (by
            change (δ : E)⁻¹ * _ = c * t.1; rw [h1']; simp only [c, x]
            field_simp [Units.ne_zero δ])] at h0
        · simp only [hst, ↓reduceIte] at h1' ⊢
          rwa [unitaryStd_val_of_sum hδ χF _ 0 (by change _ = 0; rw [h1', mul_zero]),
            AddChar.map_zero_eq_one] at h0
      have hst : (w j).1 = (w i).1 + 1 := by
        by_contra hne; apply hχF; ext t; simpa [hne] using (hcompat_a t).symm
      refine ⟨hst, mul_inv_eq_one.mp (Units.ext ?_)⟩
      exact congrArg Subtype.val (eq_one_of_addChar_mul_eq hχF fun t ↦ by
        simpa [hst] using hcompat_a t)
    · let i' : Fin n := j.rev; have hi' : i'.1 + 1 < n := by simp [i', j, Fin.val_rev]; omega
      have hj' : (⟨i'.1 + 1, hi'⟩ : Fin n) = i.rev := Fin.ext (by simp [i', j, Fin.val_rev]; omega)
      obtain ⟨h1, h2⟩ := unitary_bruhat_step_lt hσ hδ hχF hw_rev hd_u hm_mem hcompat hi'
        (by simp [i', j, Fin.val_rev]; omega)
        (by rw [hj', hw_rev, hw_rev]; exact Fin.rev_lt_rev.mpr hlt)
      rw [hj', hw_rev, hw_rev] at h1 h2
      refine ⟨by
          rw [Fin.val_rev, Fin.val_rev] at h1; dsimp [j] at h1
          have := (w i).2; have := (w ⟨i.1 + 1, hi⟩).2
          have : (w i).1 < (w ⟨i.1 + 1, hi⟩).1 := hlt; omega,
        Units.ext <| σ.injective <| (inv_injective ?_).symm⟩
      rw [inv_eq_of_mul_eq_one_right (by simpa [Fin.rev_rev] using hd_u (w j).rev),
        inv_eq_of_mul_eq_one_right (by simpa [Fin.rev_rev] using hd_u (w i).rev)]
      exact congrArg Units.val h2
  · exact Or.inl hgt

/-- **Commutativity of the Gelfand--Graev Hecke algebra for `U_n(𝔽_q)`**. -/
theorem commute_endGelfandGraev_unitary [Field E] [Finite E] {σ : E ≃+* E}
    (hσ : IsFieldInvolution σ) (ψ : unitaryUpperUnitriangular n σ →* ℂˣ)
    (hψ : IsGenericUnitaryChar ψ) :
    ∀ f₁ f₂ : Representation.IntertwiningMap
        (gelfandGraevRep (unitaryUpperUnitriangular n σ) ψ)
        (gelfandGraevRep (unitaryUpperUnitriangular n σ) ψ), f₁ * f₂ = f₂ * f₁ := by
  obtain ⟨δ, hδ⟩ := exists_skew_unit hσ; obtain ⟨χF, hχF⟩ := exists_ne_one_addChar (fixedSubfield σ)
  let χ0 : AddChar E ℂ :=
    { toFun := fun x ↦ χF ⟨(δ : E)⁻¹ * (x - σ x), skewDivMem hσ hδ x⟩
      map_zero_eq_one' := by
        rw [show (⟨_, _⟩ : fixedSubfield σ) = 0 from Subtype.ext (by simp), AddChar.map_zero_eq_one]
      map_add_eq_mul' := fun x y ↦ by
        rw [← AddChar.map_add_eq_mul]; congr 1; apply Subtype.ext
        change (δ : E)⁻¹ * _ = (δ : E)⁻¹ * _ + (δ : E)⁻¹ * _; rw [map_add]; ring }
  have hχ0 : χ0 ≠ 1 := fun h ↦ hχF <| by
    ext t; obtain ⟨x, hx⟩ := exists_skewDiv_eq hσ hδ t; simpa [χ0, hx] using DFunLike.congr_fun h x
  have hmul_inv_sup (x y : UU n σ) (r : Fin n) (hr : r.1 + 1 < n) :
      (((x * y⁻¹ : UU n σ).1.1 : Mat n E) r ⟨r.1 + 1, hr⟩) =
        (x.1.1 : Mat n E) r ⟨r.1 + 1, hr⟩ + -(y.1.1 : Mat n E) r ⟨r.1 + 1, hr⟩ := by
    have h := superDiagEntry_mul (uuToU σ y) (uuToU σ y⁻¹) r hr
    rw [← map_mul, mul_inv_cancel, map_one] at h
    have h0 : ((1 : UGL n E).1 : Mat n E) r ⟨r.1 + 1, hr⟩ = 0 := by
      simp [Fin.ne_of_lt (show r < ⟨r.1 + 1, hr⟩ from Nat.lt_succ_self r.1)]
    have hi : ((uuToU σ y⁻¹).1 : Mat n E) r ⟨r.1 + 1, hr⟩ =
        -((uuToU σ y).1 : Mat n E) r ⟨r.1 + 1, hr⟩ :=
      eq_neg_of_add_eq_zero_right (h0 ▸ h).symm
    change ((uuToU σ (x * y⁻¹)).1 : Mat n E) _ _ = _; rw [map_mul, superDiagEntry_mul, hi]; rfl
  have hα (i : Fin n) (hi : i.1 + 1 < n) (hsum : i.1 + (i.1 + 1) + 1 < n) :
      ∃ a : Eˣ, ∀ x : E,
        (ψ (uOffDiag hσ i ⟨i.1 + 1, hi⟩ (Nat.lt_succ_self i.1) hsum x) : ℂ) = χ0 ((a : E) * x) := by
    let j : Fin n := ⟨i.1 + 1, hi⟩; have hij : i < j := Nat.lt_succ_self i.1
    let g (x : E) := uOffDiag hσ i j hij hsum x
    have hg_mul (x y : E) : ψ (g (x + y)) = ψ (g x) * ψ (g y) := by
      rw [← map_mul, ← mul_inv_eq_one, ← map_inv, ← map_mul]
      refine unitary_hom_eq_one_of_vanish_superDiag hσ ψ _ fun r hr ↦ ?_
      rw [hmul_inv_sup, show ((g x * g y : UU n σ).1.1 : Mat n E) r ⟨r.1 + 1, hr⟩ =
        ((g x).1.1 : Mat n E) r ⟨r.1 + 1, hr⟩ + ((g y).1.1 : Mat n E) r ⟨r.1 + 1, hr⟩ from
          superDiagEntry_mul (uuToU σ (g x)) (uuToU σ (g y)) r hr,
        uOffDiag_apply_le hσ hij hsum (x + y) (Nat.lt_succ_self r.1) (by simp [j]),
        uOffDiag_apply_le hσ hij hsum x (Nat.lt_succ_self r.1) (by simp [j]),
        uOffDiag_apply_le hσ hij hsum y (Nat.lt_succ_self r.1) (by simp [j])]
      split_ifs <;> simp [map_add] <;> ring
    let χi : AddChar E ℂ :=
      { toFun := fun x ↦ ψ (g x)
        map_zero_eq_one' := congrArg Units.val (by simpa using (hg_mul 0 0).symm)
        map_add_eq_mul' := fun x y ↦ by simp [hg_mul] }
    exact exists_mul_eq_addChar (χ₂ := χi) hχ0 fun h1 ↦ by
      obtain ⟨u, hsupp, hne⟩ := hψ i hi; apply hne
      have hux : ψ (u * (g ((u.1.1 : Mat n E) i j))⁻¹) = 1 :=
        unitary_hom_eq_one_of_vanish_superDiag hσ ψ _ fun r hr ↦ by
          rw [hmul_inv_sup, uOffDiag_apply_le hσ hij hsum _ (Nat.lt_succ_self r.1) (by simp [j])]
          by_cases hri : r = i
          · subst hri; simp [j, show j.rev ≠ r from fun h ↦ by
              have := congrArg Fin.val h; simp [j, Fin.val_rev] at this; omega]
          · by_cases hrj : r = j.rev
            · subst hrj; have hm := unitary_vanish_mirror le_rfl (fun _ _ _ h ↦ by omega) (u := u)
                hij (by simp [j])
              simp only [show (⟨j.rev.1 + 1, hr⟩ : Fin n) = i.rev from
                Fin.ext (by simp [j, Fin.val_rev]; omega), Ne.symm hri, false_and, ↓reduceIte,
                true_and, zero_add, neg_neg]
              have hhm := congrArg σ hm; rw [map_add, hσ.1, map_zero, add_comm] at hhm; exact hhm
            · rw [hsupp r hr hri hrj]; simp [Ne.symm hri, Ne.symm hrj]
      rw [map_mul, map_inv, mul_inv_eq_one] at hux
      exact hux.trans (Units.ext (by simpa [χi] using DFunLike.congr_fun h1 _))
  choose a ha using hα
  have hmid (i : Fin n) (hi : i.1 + 1 < n) (heq : i.1 + (i.1 + 1) + 1 = n) :
      ∃ c : Eˣ, ∀ t : fixedSubfield σ,
        (ψ (uAntiDiag i (by
            rw [show i.rev = ⟨i.1 + 1, hi⟩ from Fin.ext (by rw [Fin.val_rev]; dsimp; omega)]
            exact Nat.lt_succ_self i.1) ((δ : E) * t.1) (by
            rw [map_mul, hδ, show σ t.1 = t.1 from t.2, neg_mul, add_neg_cancel])) : ℂ) =
          χF ⟨(c : E) * σ c * t.1, by
            change σ _ = _
            rw [map_mul, map_mul, hσ.1, show σ t.1 = t.1 from t.2, mul_comm (σ c)]⟩ := by
    have hjeq : i.rev = ⟨i.1 + 1, hi⟩ := Fin.ext (by rw [Fin.val_rev]; dsimp; omega)
    have hlt : i < i.rev := hjeq.symm ▸ Nat.lt_succ_self i.1
    let g (t : fixedSubfield σ) := uAntiDiag i hlt ((δ : E) * t.1)
      (by rw [map_mul, hδ, show σ t.1 = t.1 from t.2, neg_mul, add_neg_cancel])
    let χm : AddChar (fixedSubfield σ) ℂ :=
      { toFun := fun t ↦ ψ (g t)
        map_zero_eq_one' := by
          rw [show g 0 = 1 from Subtype.ext (Subtype.ext (by
            change transvectionUnit _ ((δ : E) * 0) = 1; rw [mul_zero, transvectionUnit_zero])),
            map_one, Units.val_one]
        map_add_eq_mul' := fun t₁ t₂ ↦ by
          rw [show g (t₁ + t₂) = g t₁ * g t₂ from Subtype.ext (Subtype.ext (by
            change transvectionUnit _ ((δ : E) * (t₁.1 + t₂.1)) =
              transvectionUnit _ ((δ : E) * t₁.1) * transvectionUnit _ ((δ : E) * t₂.1)
            rw [mul_add, transvectionUnit_add])), map_mul, Units.val_mul] }
    have hχm : χm ≠ 1 := fun h1 ↦ by
      obtain ⟨u, hsupp, hne⟩ := hψ i hi; apply hne
      let t0 : fixedSubfield σ := ⟨(δ : E)⁻¹ * (u.1.1 : Mat n E) i ⟨i.1 + 1, hi⟩, by
        have hm := unitary_vanish_mirror le_rfl (fun _ _ _ h ↦ by omega) (u := u)
          (show i < ⟨i.1 + 1, hi⟩ from Nat.lt_succ_self i.1) (by dsimp; omega)
        rw [show (⟨i.1 + 1, hi⟩ : Fin n).rev = i by rw [← hjeq, Fin.rev_rev], hjeq] at hm
        change σ _ = _
        rw [map_mul, map_inv₀, hδ, eq_neg_of_add_eq_zero_right hm, inv_neg, neg_mul_neg]⟩
      have hux : ψ (u * (g t0)⁻¹) = 1 :=
        unitary_hom_eq_one_of_vanish_superDiag hσ ψ _ fun r hr ↦ by
          rw [hmul_inv_sup, uAntiDiag_apply hlt _ _ (Nat.lt_succ_self r.1)]; by_cases hri : r = i
          · subst hri; simp [hjeq, t0]
          · rw [hsupp r hr hri (by rw [← hjeq, Fin.rev_rev]; exact hri)]; simp [Ne.symm hri]
      rw [map_mul, map_inv, mul_inv_eq_one] at hux
      exact hux.trans (Units.ext (by simpa [χm] using DFunLike.congr_fun h1 t0))
    obtain ⟨b, hb⟩ := exists_mul_eq_addChar hχF hχm; obtain ⟨c, hc⟩ := norm_surj hσ
      (a := Units.mk0 b.1.1 fun h ↦ Units.ne_zero b (Subtype.ext h)) b.1.2
    refine ⟨c, fun t ↦ (hb t).trans (congrArg χF (Subtype.ext ?_))⟩
    change b.1.1 * t.1 = (c : E) * σ c * t.1
    rw [show (c : E) * σ c = b.1.1 by simpa using congrArg Units.val hc]
  let aExt (r : Fin n) : Eˣ :=
    if h : ∃ hi : r.1 + 1 < n, r.1 + (r.1 + 1) + 1 < n then a r h.1 h.2 else 1
  let base : Eˣ := if h : Even n ∧ 2 ≤ n then
    (hmid ⟨n / 2 - 1, by omega⟩ (by dsimp; omega)
      (by obtain ⟨⟨m, rfl⟩, _⟩ := h; dsimp; omega)).choose else 1
  let tHalf (k : Fin n) : Eˣ :=
    (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ k.1 ≤ r.1 ∧ r.1 + (r.1 + 1) + 1 < n), aExt r) * base
  let t (k : Fin n) : Eˣ :=
    if 2 * k.1 + 1 < n then tHalf k else if 2 * k.1 + 1 = n then 1
    else (Units.map σ.toMonoidHom (tHalf k.rev))⁻¹
  have ht_u : ∀ k : Fin n, σ (t k.rev) * t k = 1 := fun k ↦ by
    have hkr : k.rev.1 = n - (k.1 + 1) := Fin.val_rev k
    rcases lt_trichotomy (2 * k.1 + 1) n with h1 | h2 | h3
    · simp only [t, h1, show ¬(2 * k.rev.1 + 1 < n) by omega,
        show ¬(2 * k.rev.1 + 1 = n) by omega, ↓reduceIte, Fin.rev_rev, Units.val_inv_eq_inv_val]
      change σ ((σ (tHalf k))⁻¹) * tHalf k = 1
      rw [map_inv₀, hσ.1, inv_mul_cancel₀ (Units.ne_zero _)]
    · simp only [t, show k.rev = k from Fin.ext (by omega), lt_irrefl, h2, ↓reduceIte,
        Units.val_one, map_one, mul_one]
    · simp only [t, show 2 * k.rev.1 + 1 < n by omega, show ¬(2 * k.1 + 1 < n) by omega,
        show ¬(2 * k.1 + 1 = n) by omega, ↓reduceIte, Units.val_inv_eq_inv_val]
      change σ (tHalf k.rev) * (σ (tHalf k.rev))⁻¹ = 1
      exact mul_inv_cancel₀ ((map_ne_zero σ).mpr (Units.ne_zero _))
  let T : UFG n σ := ⟨diagGL t, diagGL_mem_UFG ht_u⟩
  have hT_u (u : UFG n σ) (hu : u ∈ UU n σ) : T * u * T⁻¹ ∈ UU n σ :=
    diagGL_conj_mem_upperUnitriangular t hu
  have hT_u_inv (u : UFG n σ) (hu : u ∈ UU n σ) : T⁻¹ * u * T ∈ UU n σ := by
    change (diagGL t)⁻¹ * u.1 * diagGL t ∈ UGL n E
    simpa [← map_inv] using diagGL_conj_mem_upperUnitriangular t⁻¹ hu
  refine commute_endGelfandGraev_of_conj_antiInvolution _ ψ (unitaryStd hδ χF) T hT_u hT_u_inv
    (fun u ↦ ?_) (uTau σ) (fun a b ↦ Subtype.ext (glAntiInvolution_mul a.1 b.1))
    (fun a ↦ Subtype.ext (glAntiInvolution_involutive a.1))
    (fun _ hu ↦ glAntiInvolution_mem_upperUnitriangular hu) (unitaryStd_uTau hδ χF)
    (unitary_bruhat_support hσ hδ hχF)
  let φ : UU n σ →* ℂˣ :=
    MonoidHom.mk' (fun v ↦ unitaryStd hδ χF ⟨T * v.1 * T⁻¹, hT_u v.1 v.2⟩ * (ψ v)⁻¹) fun v w ↦ by
      rw [show (⟨T * (v * w).1 * T⁻¹, hT_u (v * w).1 (v * w).2⟩ : UU n σ) =
        ⟨T * v.1 * T⁻¹, hT_u v.1 v.2⟩ * ⟨T * w.1 * T⁻¹, hT_u w.1 w.2⟩ by
        apply Subtype.ext; simp only [Subgroup.coe_mul]; group, map_mul, map_mul, mul_inv,
        mul_mul_mul_comm]
  refine mul_inv_eq_one.mp <| unitary_hom_eq_one_of_vanish_simple hσ φ
    (fun i hi hsum x ↦ ?_) (fun i hi hstep x hx ↦ ?_) u
  · apply mul_inv_eq_one.mpr; apply Units.ext; rw [ha i hi hsum x]
    have htr : t i * (t ⟨i.1 + 1, hi⟩)⁻¹ = a i hi hsum := by
      have h1 : 2 * i.1 + 1 < n := by omega
      have hae : aExt i = a i hi hsum :=
        dite_eq_left_of_eq_true (eq_true (⟨hi, hsum⟩ : ∃ hi : i.1 + 1 < n, i.1 + (i.1 + 1) + 1 < n))
      by_cases h2 : 2 * (i.1 + 1) + 1 < n
      · simp only [t, h1, h2, ↓reduceIte, tHalf]
        have hf : Finset.univ.filter (fun r : Fin n ↦ i.1 ≤ r.1 ∧ r.1 + (r.1 + 1) + 1 < n) =
            insert i (Finset.univ.filter
              (fun r : Fin n ↦ i.1 + 1 ≤ r.1 ∧ r.1 + (r.1 + 1) + 1 < n)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact ⟨fun ⟨hle, hs⟩ ↦
              (eq_or_lt_of_le hle).imp (fun h ↦ Fin.ext h.symm) (fun h ↦ ⟨h, hs⟩),
            fun h ↦ h.elim (fun hr ↦ by subst hr; exact ⟨le_rfl, hsum⟩)
              fun ⟨hle, hs⟩ ↦ ⟨by omega, hs⟩⟩
        rw [hf, Finset.prod_insert (by simp), hae]; group
      · have h2eq : 2 * (i.1 + 1) + 1 = n := by omega
        have hno : ¬(Even n ∧ 2 ≤ n) := by rintro ⟨⟨m, hm⟩, _⟩; omega
        have hf : Finset.univ.filter
            (fun r : Fin n ↦ i.1 ≤ r.1 ∧ r.1 + (r.1 + 1) + 1 < n) = {i} := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ ↦ Fin.ext (by omega), fun h ↦ by subst h; exact ⟨le_rfl, hsum⟩⟩
        simp only [t, h1, h2eq, lt_irrefl, ↓reduceIte, tHalf, base, hno, ↓reduceDIte, hf,
          Finset.prod_singleton, hae, inv_one, mul_one]
    obtain ⟨hu1, hs1⟩ := conj_monomial_uOffDiag hσ (d := t) (w := 1) (fun _ ↦ rfl) ht_u
      (show i < ⟨i.1 + 1, hi⟩ from Nat.lt_succ_self i.1) hsum (Nat.lt_succ_self i.1) x
    have htr' : (t i : E) * ((t ⟨i.1 + 1, hi⟩)⁻¹ : Eˣ) = a i hi hsum :=
      (Units.val_mul _ _).symm.trans (congrArg Units.val htr)
    let v0 := uOffDiag hσ i ⟨i.1 + 1, hi⟩ (Nat.lt_succ_self i.1) hsum x
    refine congrArg χF <| Subtype.ext <| congrArg ((δ : E)⁻¹ * ·) ?_
    rw [show uuToU σ ⟨T * v0.1 * T⁻¹, hT_u v0.1 v0.2⟩ =
        ⟨(diagGL t * pGL 1) * v0.1.1 * (diagGL t * pGL 1)⁻¹, hu1⟩ from
      Subtype.ext (by simp [uuToU, T]), hs1]; simp only [Equiv.Perm.one_apply, ↓reduceIte, htr']
  · apply mul_inv_eq_one.mpr; apply Units.ext
    have hev : Even n ∧ 2 ≤ n := ⟨⟨i.1 + 1, by have := Fin.val_rev i; omega⟩, by omega⟩
    let t0 : fixedSubfield σ := ⟨(δ : E)⁻¹ * x, by
      change σ _ = _
      rw [map_mul, map_inv₀, hδ, eq_neg_of_add_eq_zero_right hx, inv_neg, neg_mul_neg]⟩
    have hxt : x = (δ : E) * t0.1 := (mul_inv_cancel_left₀ (Units.ne_zero δ) x).symm
    have hmid_i : (⟨n / 2 - 1, by omega⟩ : Fin n) = i :=
      Fin.ext (by have := Fin.val_rev i; dsimp; omega)
    rw [show (ψ (uAntiDiag i hi x hx) : ℂ) = χF ⟨(base : E) * σ base * t0.1, by
        change σ _ = _
        rw [map_mul, map_mul, hσ.1, show σ t0.1 = t0.1 from t0.2, mul_comm (σ base)]⟩ by
      rw [show base = (hmid ⟨n / 2 - 1, by omega⟩ (by dsimp; omega)
        (by obtain ⟨⟨m, rfl⟩, _⟩ := hev; dsimp; omega)).choose from
          dite_eq_left_of_eq_true (eq_true hev)]
      convert (hmid ⟨n / 2 - 1, by omega⟩ (by dsimp; omega)
        (by obtain ⟨⟨m, rfl⟩, _⟩ := hev; dsimp; omega)).choose_spec t0 using 2
      congr 1; apply Subtype.ext; apply Subtype.ext; exact tEq _ _ hmid_i.symm (by rw [hmid_i]) hxt]
    have hti : t i = base := by
      have hf : Finset.univ.filter (fun r : Fin n ↦ i.1 ≤ r.1 ∧ r.1 + (r.1 + 1) + 1 < n) = ∅ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; have := Fin.val_rev i; omega
      simp only [t, show 2 * i.1 + 1 < n by have := Fin.val_rev i; omega, ↓reduceIte, tHalf, hf,
        Finset.prod_empty, one_mul]
    have htir : ((t i.rev)⁻¹ : Eˣ) = σ base := by
      rw [Units.val_inv_eq_inv_val, ← hti]
      exact inv_eq_of_mul_eq_one_left (by simpa [Fin.rev_rev] using ht_u i.rev)
    obtain ⟨hu1, hs1⟩ := conj_monomial_uAntiDiag (d := t) (w := 1) (fun _ ↦ rfl) hi hi x hx
    refine congrArg χF <| Subtype.ext ?_
    let v0 := uAntiDiag i hi x hx
    change (δ : E)⁻¹ * superDiagSum (uuToU σ ⟨T * v0.1 * T⁻¹, hT_u v0.1 v0.2⟩) = _
    rw [show uuToU σ ⟨T * v0.1 * T⁻¹, hT_u v0.1 v0.2⟩ =
        ⟨(diagGL t * pGL 1) * v0.1.1 * (diagGL t * pGL 1)⁻¹, hu1⟩ from
      Subtype.ext (by simp [uuToU, T]), hs1]
    simp only [Equiv.Perm.one_apply, hstep, ↓reduceIte, hti, htir, hxt]
    field_simp [Units.ne_zero δ]

/-- **Gelfand--Graev multiplicity one for `U_n(𝔽_q)`**: every irreducible complex representation
`π` satisfies `dim_ℂ Hom_G(Γ_ψ, π) ≤ 1` for every generic unipotent character `ψ`. -/
theorem gelfandGraev_multiplicity_one_unitary.{u, v} {n : ℕ} {E : Type u} [Field E] [Finite E]
    {σ : E ≃+* E} (hσ : IsFieldInvolution σ) (ψ : unitaryUpperUnitriangular n σ →* ℂˣ)
    (hψ : IsGenericUnitaryChar ψ) (V : Type v) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (finiteUnitaryGroup n σ) V) [π.IsIrreducible] :
    Module.finrank ℂ (Representation.IntertwiningMap
      (gelfandGraevRep (unitaryUpperUnitriangular n σ) ψ) π) ≤ 1 :=
  finrank_intertwiningMap_gelfandGraev_le_one_of_commute _ ψ
    (commute_endGelfandGraev_unitary hσ ψ hψ) V π

/-! ### Part 2: Unified Gelfand--Graev Multiplicity One for `GL_n(𝔽_q)` and `U_n(𝔽_q)` -/
/-- **Gelfand--Graev Multiplicity One** for finite general linear groups `GL_n(𝔽_q)` and finite
unitary groups `U_n(𝔽_q)`: for every generic unipotent character `ψ`, the twisted Hecke algebra
`End_G(Ind_U^G ψ)` is commutative and every irreducible complex representation `π` satisfies
`dim_ℂ Hom_G(Γ_ψ, π) ≤ 1`. -/
theorem gelfandGraev_multiplicity_one.{u, v} {n : ℕ} {F E : Type u} [Field F] [Finite F]
    [Field E] [Finite E] {σ : E ≃+* E} (hσ : IsFieldInvolution σ)
    (ψGL : upperUnitriangularGroup (Fin n) F →* ℂˣ) (hψGL : IsGenericGLChar ψGL)
    (ψU : unitaryUpperUnitriangular n σ →* ℂˣ) (hψU : IsGenericUnitaryChar ψU) :
    (∀ f₁ f₂ : Representation.IntertwiningMap
        (gelfandGraevRep (upperUnitriangularGroup (Fin n) F) ψGL)
        (gelfandGraevRep (upperUnitriangularGroup (Fin n) F) ψGL), f₁ * f₂ = f₂ * f₁) ∧
    (∀ (V : Type v) [AddCommGroup V] [Module ℂ V]
        (π : Representation ℂ (GL (Fin n) F) V) [π.IsIrreducible],
      Module.finrank ℂ (Representation.IntertwiningMap
        (gelfandGraevRep (upperUnitriangularGroup (Fin n) F) ψGL) π) ≤ 1) ∧
    (∀ f₁ f₂ : Representation.IntertwiningMap
        (gelfandGraevRep (unitaryUpperUnitriangular n σ) ψU)
        (gelfandGraevRep (unitaryUpperUnitriangular n σ) ψU), f₁ * f₂ = f₂ * f₁) ∧
    (∀ (V : Type v) [AddCommGroup V] [Module ℂ V]
        (π : Representation ℂ (finiteUnitaryGroup n σ) V) [π.IsIrreducible],
      Module.finrank ℂ (Representation.IntertwiningMap
        (gelfandGraevRep (unitaryUpperUnitriangular n σ) ψU) π) ≤ 1) :=
  ⟨commute_endGelfandGraev_gl ψGL hψGL,
   fun V _ _ π _ ↦ gelfandGraev_multiplicity_one_gl ψGL hψGL V π,
   commute_endGelfandGraev_unitary hσ ψU hψU,
   fun V _ _ π _ ↦ gelfandGraev_multiplicity_one_unitary hσ ψU hψU V π⟩

/-! ### Part 3: Unitary Ground Evaluations and Drop-One Sharpness -/
/-- The Frobenius automorphism `x ↦ x^p` on `𝔽_{p²} = GaloisField p 2` is a field involution. -/
theorem isFieldInvolution_galoisField_sq (p : ℕ) [Fact p.Prime] :
    IsFieldInvolution (frobeniusEquiv (GaloisField p 2) p) := by
  classical
  let _ := Fintype.ofFinite (GaloisField p 2)
  have hcard : Nat.card (GaloisField p 2) = p ^ 2 := GaloisField.card p 2 (by decide)
  refine ⟨TauCeti.FiniteField.frobeniusEquiv_involutive hcard, ?_⟩
  by_contra hall; push Not at hall; have hp : p.Prime := Fact.out
  let P : Polynomial (GaloisField p 2) := Polynomial.X ^ p - Polynomial.X
  have hsub : (Finset.univ : Finset (GaloisField p 2)) ⊆ P.roots.toFinset := fun x _ ↦
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (Polynomial.X_pow_sub_X_ne_zero hp.one_lt)).mpr
      (by simpa [P, sub_eq_zero, frobeniusEquiv_def, frobenius_def] using hall x))
  have hle : p ^ 2 ≤ p := by
    rw [← hcard, Nat.card_eq_fintype_card]
    exact ((Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)).trans
      ((Polynomial.card_roots' P).trans ((Polynomial.natDegree_sub_le _ _).trans
        (by simp [Polynomial.natDegree_X, hp.one_le])))
  have h2 : 2 ≤ p := hp.two_le; nlinarith

private theorem gelfandGraev_u_f2_aux (n : ℕ) (hn : 2 ≤ n) :
    let σ := frobeniusEquiv (GaloisField 2 2) 2
    ∃ ψ : unitaryUpperUnitriangular n σ →* ℂˣ, IsGenericUnitaryChar ψ ∧
      (∀ (V : Type) [AddCommGroup V] [Module ℂ V]
          (π : Representation ℂ (finiteUnitaryGroup n σ) V) [π.IsIrreducible],
        Module.finrank ℂ (Representation.IntertwiningMap
          (gelfandGraevRep (unitaryUpperUnitriangular n σ) ψ) π) ≤ 1) ∧
      Module.finrank ℂ (Representation.IntertwiningMap
        (gelfandGraevRep (unitaryUpperUnitriangular n σ) ψ)
        (Representation.trivial ℂ (finiteUnitaryGroup n σ) ℂ)) = 0 := by
  dsimp only; let σ := frobeniusEquiv (GaloisField 2 2) 2
  have hσ : IsFieldInvolution σ := isFieldInvolution_galoisField_sq 2
  obtain ⟨δ, hδ⟩ := exists_skew_unit hσ; obtain ⟨χF, hχF⟩ := exists_ne_one_addChar (fixedSubfield σ)
  obtain ⟨t0, ht0⟩ : ∃ t : fixedSubfield σ, χF t ≠ 1 :=
    by_contra fun hall ↦ hχF (DFunLike.ext _ _ (by simpa using hall))
  have hpair (a : Fin n) (ha : a.1 + 1 < n) (hlt : a.1 + (a.1 + 1) + 1 < n) :
      ∃ u : UU n σ, (∀ (k : Fin n) (hk : k.1 + 1 < n), k ≠ a →
        k ≠ (⟨a.1 + 1, ha⟩ : Fin n).rev → (u.1.1 : Mat n (GaloisField 2 2)) k ⟨k.1 + 1, hk⟩ = 0) ∧
        unitaryStd hδ χF u ≠ 1 := by
    let b : Fin n := ⟨a.1 + 1, ha⟩; have hab : a < b := Nat.lt_succ_self a.1
    obtain ⟨x, hx⟩ := exists_skewDiv_eq hσ hδ t0
    refine ⟨uOffDiag hσ a b hab hlt x, fun k hk hka hkb ↦ ?_, fun h ↦ ht0 <|
      (unitaryStd_val_of_sum hδ χF _ t0 (by
        rw [superDiagSum_uOffDiag]; exact congrArg Subtype.val hx)).symm.trans
        (by rw [h, Units.val_one])⟩
    have hkb' : k ≠ b.rev := hkb
    rw [uOffDiag_apply_le hσ hab hlt x (Nat.lt_succ_self k.1) (by simp [b])]
    simp [Ne.symm hka, Ne.symm hkb']
  have hgen : IsGenericUnitaryChar (unitaryStd (n := n) hδ χF) := fun i hi ↦ by
    let j : Fin n := ⟨i.1 + 1, hi⟩; have hij : i < j := Nat.lt_succ_self i.1
    rcases lt_trichotomy (i.1 + (i.1 + 1) + 1) n with hlt | heq | hgt
    · exact hpair i hi hlt
    · have hjeq : i.rev = j := Fin.ext (by rw [Fin.val_rev]; dsimp [j]; omega)
      have hlt_r : i < i.rev := hjeq.symm ▸ hij
      have hx : (δ : GaloisField 2 2) * t0.1 + σ ((δ : GaloisField 2 2) * t0.1) = 0 := by
        rw [map_mul, hδ, show σ t0.1 = t0.1 from t0.2, neg_mul, add_neg_cancel]
      refine ⟨uAntiDiag i hlt_r ((δ : GaloisField 2 2) * t0.1) hx, fun k hk hki _ ↦ ?_,
        fun h ↦ ht0 <| (unitaryStd_val_of_sum hδ χF _ t0 (by
          rw [superDiagSum_uAntiDiag hlt_r (by rw [hjeq]), inv_mul_cancel_left₀ (Units.ne_zero δ)])
        ).symm.trans (by rw [h, Units.val_one])⟩
      rw [uAntiDiag_apply hlt_r _ hx (Nat.lt_succ_self k.1)]; simp [Ne.symm hki]
    · let i' : Fin n := j.rev; have hi' : i'.1 + 1 < n := by simp [i', j, Fin.val_rev]; omega
      obtain ⟨u, hu, hne⟩ := hpair i' hi' (by simp [i', j, Fin.val_rev]; omega)
      refine ⟨u, fun k hk hki hkj ↦ hu k hk hkj ?_, hne⟩
      rwa [show (⟨i'.1 + 1, hi'⟩ : Fin n).rev = i from
        Fin.ext (by simp [i', j, Fin.val_rev]; omega)]
  refine ⟨unitaryStd hδ χF, hgen,
    fun V _ _ π _ ↦ gelfandGraev_multiplicity_one_unitary hσ (unitaryStd hδ χF) hgen V π,
    finrank_intertwiningMap_gelfandGraev_trivial_eq_zero _ _ ?_⟩
  obtain ⟨u, _, hu⟩ := hgen ⟨0, by omega⟩ (by dsimp; omega); exact ⟨u, hu⟩

/-- Concrete ground evaluation for `U_2(𝔽_2)` (over `𝔽_4 / 𝔽_2`): exhibits a generic unipotent
character `ψ`, verifies multiplicity one for all irreducibles, and shows Whittaker dimension `0`
on the trivial representation. -/
theorem gelfandGraev_u2_f2 :
    let σ := frobeniusEquiv (GaloisField 2 2) 2
    ∃ ψ : unitaryUpperUnitriangular 2 σ →* ℂˣ, IsGenericUnitaryChar ψ ∧
      (∀ (V : Type) [AddCommGroup V] [Module ℂ V]
          (π : Representation ℂ (finiteUnitaryGroup 2 σ) V) [π.IsIrreducible],
        Module.finrank ℂ (Representation.IntertwiningMap
          (gelfandGraevRep (unitaryUpperUnitriangular 2 σ) ψ) π) ≤ 1) ∧
      Module.finrank ℂ (Representation.IntertwiningMap
        (gelfandGraevRep (unitaryUpperUnitriangular 2 σ) ψ)
        (Representation.trivial ℂ (finiteUnitaryGroup 2 σ) ℂ)) = 0 :=
  gelfandGraev_u_f2_aux 2 le_rfl

/-- Concrete ground evaluation for `U_3(𝔽_2)` (over `𝔽_4 / 𝔽_2`): exhibits a generic unipotent
character `ψ`, verifies multiplicity one for all irreducibles, and shows Whittaker dimension `0`
on the trivial representation. -/
theorem gelfandGraev_u3_f2 :
    let σ := frobeniusEquiv (GaloisField 2 2) 2
    ∃ ψ : unitaryUpperUnitriangular 3 σ →* ℂˣ, IsGenericUnitaryChar ψ ∧
      (∀ (V : Type) [AddCommGroup V] [Module ℂ V]
          (π : Representation ℂ (finiteUnitaryGroup 3 σ) V) [π.IsIrreducible],
        Module.finrank ℂ (Representation.IntertwiningMap
          (gelfandGraevRep (unitaryUpperUnitriangular 3 σ) ψ) π) ≤ 1) ∧
      Module.finrank ℂ (Representation.IntertwiningMap
        (gelfandGraevRep (unitaryUpperUnitriangular 3 σ) ψ)
        (Representation.trivial ℂ (finiteUnitaryGroup 3 σ) ℂ)) = 0 :=
  gelfandGraev_u_f2_aux 3 (by decide)

/-- Drop-one sharpness for `U_2(𝔽_3)` (over `𝔽_9 / 𝔽_3`): dropping genericity (`ψ = 1`) breaks
multiplicity one. -/
theorem not_gelfandGraev_multiplicity_one_u2_f3_trivial :
    let σ := frobeniusEquiv (GaloisField 3 2) 3
    ¬ ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
        (π : Representation ℂ (finiteUnitaryGroup 2 σ) V) [π.IsIrreducible],
      Module.finrank ℂ (Representation.IntertwiningMap
        (gelfandGraevRep (unitaryUpperUnitriangular 2 σ) 1) π) ≤ 1 := by
  dsimp only; let σ := frobeniusEquiv (GaloisField 3 2) 3
  have hσ : IsFieldInvolution σ := isFieldInvolution_galoisField_sq 3
  obtain ⟨a, ha⟩ := norm_surj hσ (a := (-1 : (GaloisField 3 2)ˣ)) (by simp)
  let d : Fin 2 → (GaloisField 3 2)ˣ := ![a, (Units.map σ.toMonoidHom a)⁻¹]
  have hd_u : ∀ i : Fin 2, σ (d i.rev) * d i = 1 := fun i ↦ by
    fin_cases i <;> (dsimp [d]; rw [Units.val_inv_eq_inv_val])
    · change σ (σ (a : GaloisField 3 2)⁻¹) * a = 1; rw [hσ.1, inv_mul_cancel₀ (Units.ne_zero a)]
    · change σ a * σ (a : GaloisField 3 2)⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ (Units.ne_zero a), map_one]
  have hW_mem : pGL (R := GaloisField 3 2) (Fin.revPerm (n := 2)) ∈ UFG 2 σ := by
    change uFrob σ (pGL Fin.revPerm) = pGL Fin.revPerm; rw [uFrob_permGL]; congr 1; ext i; simp
  have hd_ne : d ⟨0, by decide⟩ ≠ d (⟨0, by decide⟩ : Fin 2).rev := fun h ↦ by
    have h1 : a * Units.map σ.toMonoidHom a = 1 := mul_eq_one_iff_eq_inv.mpr h; rw [ha] at h1
    have h1' : (-1 : GaloisField 3 2) = 1 := congrArg Units.val h1
    have h2 : (2 : GaloisField 3 2) = 0 := by linear_combination -h1'
    exact absurd ((CharP.cast_eq_zero_iff (GaloisField 3 2) 3 2).mp (by simpa using h2)) (by decide)
  exact not_gelfandGraev_multiplicity_one_of_diag_ne (by omega : 2 ≤ 2) (UFG 2 σ).subtype
    Subtype.val_injective (UU 2 σ) (fun _ h ↦ h) 1 ⟨diagGL d, diagGL_mem_UFG hd_u⟩
    ⟨pGL Fin.revPerm, hW_mem⟩ d rfl rfl
    (fun _ hu ↦ diagGL_conj_mem_upperUnitriangular d hu) (fun _ ↦ rfl) hd_ne

end Unitary

end PaperLib.RepresentationTheory.GelfandGraev
