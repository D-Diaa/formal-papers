module

public import PaperLib.Algebra.KTheory.Determinant.LocalEuclidean
public import PaperLib.Algebra.KTheory.SteinbergGroup.MilnorK2
public import PaperLib.GroupTheory.GroupHomology.HopfFormula.Theorem
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.DedekindDomain.Instances
public import Mathlib.RingTheory.DedekindDomain.SInteger

import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality

/-!
# Linear Homology Stability, Unimodular Frame Complexes, and Unstable-to-Stable `K₂`

Classical low-degree linear homology stability, unimodular partial-frame complexes, infinite-field
center-dilation coinvariant annihilation, unstable `K₂` stabilization, Dedekind `S`-integer
functoriality, and Steinberg's Schur-multiplier identification `H₂(E(R), ℤ) ≃+ K₂(R)` under
standard Lean axioms (Milnor 1971, van der Kallen 1980, Suslin 1982 and 1984).
-/
public section
noncomputable section
open CategoryTheory
open Matrix (GeneralLinearGroup SpecialLinearGroup)
open PaperLib.Algebra.KTheory (IndexedSteinbergGen IndexedSteinbergGroup UnstableSteinbergGroup
  SteinbergGroup AlgebraicK2 stRelSet)
open TauCeti (transvectionUnit stabilizeGL)
open scoped Matrix NumberField Polynomial TensorProduct commutatorElement nonZeroDivisors
private def h1TrivialIntAddEquivAux (G : Type) [Group G] :
    groupHomology (Rep.trivial ℤ G ℤ) 1 ≃+ Additive (Group.Abelianization G) :=
  (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ G ℤ)).trans
    (TensorProduct.rid ℤ (Additive (Group.Abelianization G))).toAddEquiv
private lemma h1TrivialIntAddEquivAux_map {H G : Type} [Group H] [Group G] (f : H →* G)
    (y : groupHomology (Rep.trivial ℤ H ℤ) 1) :
    h1TrivialIntAddEquivAux G
        ((groupHomology.map f (Rep.isIntertwiningMap_trivial (R := ℤ) ℤ f).toRes 1).hom y) =
      (Group.Abelianization.map f).toAdditive (h1TrivialIntAddEquivAux H y) := by
  dsimp only [h1TrivialIntAddEquivAux, AddEquiv.trans_apply]
  rw [TauCeti.groupHomology.H1AddEquivOfIsTrivial_map]
  refine TensorProduct.inductionOn (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ H ℤ) y)
    (fun _ _ ↦ by simp [map_zsmul]) fun _ _ h₁ h₂ ↦ by
      simp only [map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]

namespace PaperLib.Algebra.KTheory.SuslinLinearStability
/-! ### 1. Block Stabilization, Determinant Semidirect Splitting, and Elementary Subgroups -/
section BlockStabilization
/-- Upper-left block stabilization `g ↦ diag(g, 1)` from `GLₙ(R)` to `GLₙ₊₁(R)`. -/
def glStabilize (n : ℕ) (R : Type*) [CommRing R] : GL (Fin n) R →* GL (Fin (n + 1)) R :=
    stabilizeGL R (Nat.le_succ n)
/-- One-step block stabilization `glStabilize n R` is injective for every `n`. -/
theorem glStabilize_injective (n : ℕ) (R : Type*) [CommRing R] : Function.Injective (glStabilize n
    R) := TauCeti.stabilizeGL_injective (Nat.le_succ n)
/-- Upper-left block stabilization preserves the determinant. -/
@[scoped simp] theorem det_glStabilize {n : ℕ} {R : Type*} [CommRing R] (g : GL (Fin n) R) :
    GeneralLinearGroup.det (glStabilize n R g) = GeneralLinearGroup.det g :=
    TauCeti.det_stabilizeGL (Nat.le_succ n) g
/-- Iterated block stabilization `g ↦ diag(g, Iₖ)` from `GLₘ(R)` to `GLₘ₊ₖ(R)`. -/
def glStabilizeIter (m k : ℕ) (R : Type*) [CommRing R] : GL (Fin m) R →* GL (Fin (m + k)) R :=
    stabilizeGL R (Nat.le_add_right m k)
/-- Iterated block stabilization steps by `glStabilize`, is injective, and preserves `det`. -/
theorem glStabilizeIter_props (m k : ℕ) (R : Type*) [CommRing R] (g : GL (Fin m) R) :
    glStabilizeIter m 0 R = MonoidHom.id (GL (Fin m) R) ∧ glStabilize (m + k) R (glStabilizeIter m
    k R g) = glStabilizeIter m (k + 1) R g ∧ Function.Injective (glStabilizeIter m k R) ∧
    GeneralLinearGroup.det (glStabilizeIter m k R g) = GeneralLinearGroup.det g :=
    ⟨TauCeti.stabilizeGL_refl m, TauCeti.stabilizeGL_stabilizeGL (Nat.le_add_right m k)
    (Nat.le_succ (m + k)) g, TauCeti.stabilizeGL_injective (Nat.le_add_right m k),
    TauCeti.det_stabilizeGL (Nat.le_add_right m k) g⟩
/-- Upper-left block stabilization `s ↦ diag(s, 1)` from `SLₙ(R)` to `SLₙ₊₁(R)`. -/
def slStabilize (n : ℕ) (R : Type*) [CommRing R] : SpecialLinearGroup (Fin n) R →*
    SpecialLinearGroup (Fin (n + 1)) R := SpecialLinearGroup.toGLKerEquiv.symm.toMonoidHom.comp
    (((glStabilize n R).comp SpecialLinearGroup.toGL).codRestrict GeneralLinearGroup.det.ker fun s
    ↦ (det_glStabilize s.toGL).trans (SpecialLinearGroup.coeToGL_det s))
/-- `slStabilize` intertwines `SpecialLinearGroup.toGL` with `glStabilize`. -/
@[scoped simp] theorem toGL_slStabilize {n : ℕ} {R : Type*} [CommRing R] (s : SpecialLinearGroup
    (Fin n) R) : (slStabilize n R s).toGL = glStabilize n R s.toGL := Units.ext rfl
/-- One-step block stabilization `slStabilize n R` on `SLₙ(R)` is injective for every `n`. -/
theorem slStabilize_injective (n : ℕ) (R : Type*) [CommRing R] : Function.Injective (slStabilize n
    R) := fun _ _ hab ↦ SpecialLinearGroup.toGL_injective
    (glStabilize_injective n R (by simpa only [toGL_slStabilize] using congrArg (·.toGL) hab))
/-- Iterated block stabilization `s ↦ diag(s, Iₖ)` from `SLₘ(R)` to `SLₘ₊ₖ(R)`. -/
def slStabilizeIter (m k : ℕ) (R : Type*) [CommRing R] : SpecialLinearGroup (Fin m) R →*
    SpecialLinearGroup (Fin (m + k)) R := SpecialLinearGroup.toGLKerEquiv.symm.toMonoidHom.comp
    (((glStabilizeIter m k R).comp SpecialLinearGroup.toGL).codRestrict GeneralLinearGroup.det.ker
    fun s ↦ (glStabilizeIter_props m k R s.toGL).2.2.2.trans (SpecialLinearGroup.coeToGL_det s))
/-- `slStabilizeIter` intertwines `toGL` with `glStabilizeIter` and is injective. -/
theorem slStabilizeIter_injective (m k : ℕ) (R : Type*) [CommRing R] : (∀ s : SpecialLinearGroup
    (Fin m) R, (slStabilizeIter m k R s).toGL = glStabilizeIter m k R s.toGL) ∧ Function.Injective
    (slStabilizeIter m k R) := by
  have hto : ∀ s : SpecialLinearGroup (Fin m) R,
      (slStabilizeIter m k R s).toGL = glStabilizeIter m k R s.toGL := fun _ ↦ Units.ext rfl
  refine ⟨hto, fun _ _ hab ↦ SpecialLinearGroup.toGL_injective ?_⟩
  exact (glStabilizeIter_props m k R 1).2.2.1 (by simpa only [hto] using congrArg (·.toGL) hab)
/-- First-coordinate diagonal unit section `u ↦ diag(u, 1, …, 1) ∈ GLₙ(R)` for `n ≥ 1`. -/
def detUnitSection (n : ℕ) [NeZero n] (R : Type*) [CommRing R] : Rˣ →* GL (Fin n) R := (stabilizeGL
    R (Nat.pos_of_neZero n)).comp (PaperLib.Algebra.KTheory.glOfUnits R)
/-- `detUnitSection n R` is a right inverse to `GeneralLinearGroup.det`. -/
@[scoped simp] theorem det_detUnitSection (n : ℕ) [NeZero n] (R : Type*) [CommRing R] (u : Rˣ) :
    GeneralLinearGroup.det (detUnitSection n R u) = u := by
  rw [detUnitSection, MonoidHom.comp_apply, TauCeti.det_stabilizeGL,
    PaperLib.Algebra.KTheory.det_glOfUnits]
/-- Stabilizing `detUnitSection n R u` produces `detUnitSection (n + 1) R u`. -/
@[scoped simp] theorem glStabilize_detUnitSection (n : ℕ) [NeZero n] (R : Type*) [CommRing R] (u :
    Rˣ) : glStabilize n R (detUnitSection n R u) = detUnitSection (n + 1) R u := by
  rw [glStabilize, detUnitSection, detUnitSection, MonoidHom.comp_apply, MonoidHom.comp_apply,
    TauCeti.stabilizeGL_stabilizeGL]
private lemma det_conj_detUnitSection {n : ℕ} [NeZero n] {R : Type*} [CommRing R] (u : Rˣ) (s :
    SpecialLinearGroup (Fin n) R) : detUnitSection n R u * s.toGL * (detUnitSection n R u)⁻¹ ∈
    GeneralLinearGroup.det.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, det_detUnitSection,
    SpecialLinearGroup.coeToGL_det, mul_one, mul_inv_cancel]
private lemma toGL_symm_ker {n : ℕ} {R : Type*} [CommRing R] (g : GL (Fin n) R) (hg : g ∈
    GeneralLinearGroup.det.ker) : (SpecialLinearGroup.toGLKerEquiv.symm ⟨g, hg⟩).toGL = g :=
    Units.ext rfl
private def slConjMap {n : ℕ} [NeZero n] {R : Type*} [CommRing R] (u : Rˣ) (s : SpecialLinearGroup
    (Fin n) R) : SpecialLinearGroup (Fin n) R := SpecialLinearGroup.toGLKerEquiv.symm
    ⟨detUnitSection n R u * s.toGL * (detUnitSection n R u)⁻¹, det_conj_detUnitSection u s⟩
private lemma slConjMap_mul {n : ℕ} [NeZero n] {R : Type*} [CommRing R] (u v : Rˣ) (s :
    SpecialLinearGroup (Fin n) R) : slConjMap u (slConjMap v s) = slConjMap (u * v) s :=
  SpecialLinearGroup.toGL_injective (by
    dsimp only [slConjMap]
    rw [toGL_symm_ker, toGL_symm_ker, toGL_symm_ker, map_mul]
    group)
private lemma slConjMap_one {n : ℕ} [NeZero n] {R : Type*} [CommRing R] (s : SpecialLinearGroup
    (Fin n) R) : slConjMap 1 s = s :=
  SpecialLinearGroup.toGL_injective (by simp [slConjMap, toGL_symm_ker])
/-- Conjugation action of `Rˣ` on `SLₙ(R)` via `detUnitSection n R` (`n ≥ 1`). -/
def slConjByUnit (n : ℕ) [NeZero n] (R : Type*) [CommRing R] :
    Rˣ →* MulAut (SpecialLinearGroup (Fin n) R) where
  toFun u :=
    { toFun := slConjMap u
      invFun := slConjMap u⁻¹
      left_inv := fun s ↦ (slConjMap_mul u⁻¹ u s).trans (by rw [inv_mul_cancel, slConjMap_one])
      right_inv := fun s ↦ (slConjMap_mul u u⁻¹ s).trans (by rw [mul_inv_cancel, slConjMap_one])
      map_mul' := fun a b ↦ SpecialLinearGroup.toGL_injective (by
        dsimp only [slConjMap]
        rw [toGL_symm_ker, map_mul, map_mul, toGL_symm_ker, toGL_symm_ker]
        group) }
  map_one' := MulEquiv.ext slConjMap_one
  map_mul' u v := MulEquiv.ext fun s ↦ (slConjMap_mul u v s).symm
/-- Embedding `toGL` of `slConjByUnit n R u s` conjugates `s.toGL` by `detUnitSection n R u`. -/
@[scoped simp] theorem toGL_slConjByUnit (n : ℕ) [NeZero n] {R : Type*} [CommRing R] (u : Rˣ) (s :
    SpecialLinearGroup (Fin n) R) : (slConjByUnit n R u s).toGL = detUnitSection n R u * s.toGL *
    (detUnitSection n R u)⁻¹ := Units.ext rfl
private lemma semidirect_lift_apply (n : ℕ) [NeZero n] {R : Type*} [CommRing R]
    (x : SpecialLinearGroup (Fin n) R ⋊[slConjByUnit n R] Rˣ) :
    SemidirectProduct.lift SpecialLinearGroup.toGL (detUnitSection n R)
      (fun u ↦ MonoidHom.ext fun s ↦ toGL_slConjByUnit n u s) x =
      x.left.toGL * detUnitSection n R x.right := by
  conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right x]
  rw [map_mul, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr]
/-- Canonical semidirect product decomposition `SLₙ(R) ⋊ Rˣ ≃* GLₙ(R)` for `n ≥ 1`. -/
def glSemidirectEquiv (n : ℕ) [NeZero n] (R : Type*) [CommRing R] : (SpecialLinearGroup (Fin n) R
    ⋊[slConjByUnit n R] Rˣ) ≃* GL (Fin n) R :=
  let fwd := SemidirectProduct.lift SpecialLinearGroup.toGL (detUnitSection n R)
    (fun u ↦ MonoidHom.ext fun s ↦ toGL_slConjByUnit n u s)
  let invHom : GL (Fin n) R →* SpecialLinearGroup (Fin n) R ⋊[slConjByUnit n R] Rˣ :=
    { toFun := fun g ↦ ⟨SpecialLinearGroup.toGLKerEquiv.symm ⟨g * (detUnitSection n R g.det)⁻¹,
        by rw [MonoidHom.mem_ker, map_mul, map_inv, det_detUnitSection, mul_inv_cancel]⟩, g.det⟩
      map_one' := SemidirectProduct.ext
        (SpecialLinearGroup.toGL_injective (by simp [toGL_symm_ker])) (map_one _)
      map_mul' := fun g h ↦ SemidirectProduct.ext (SpecialLinearGroup.toGL_injective (by
        simp only [SemidirectProduct.mul_left, toGL_symm_ker, map_mul, toGL_slConjByUnit]
        group)) (map_mul _ g h) }
  MonoidHom.toMulEquiv fwd invHom (MonoidHom.ext fun x ↦ by
      have hdet : (fwd x).det = x.right := by
        rw [semidirect_lift_apply n x, map_mul, SpecialLinearGroup.coeToGL_det,
          det_detUnitSection, one_mul]
      refine SemidirectProduct.ext (SpecialLinearGroup.toGL_injective ?_) hdet
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, invHom, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [toGL_symm_ker, hdet, semidirect_lift_apply n x]
      group)
    (MonoidHom.ext fun g ↦ by
      change fwd (invHom g) = g
      rw [semidirect_lift_apply n (invHom g)]
      simp only [invHom, MonoidHom.coe_mk, OneHom.coe_mk, toGL_symm_ker]
      group)
/-- `glSemidirectEquiv n R` multiplies `x.left.toGL` by `detUnitSection n R x.right`. -/
@[scoped simp] theorem glSemidirectEquiv_apply {n : ℕ} [NeZero n] {R : Type*} [CommRing R] (x :
    SpecialLinearGroup (Fin n) R ⋊[slConjByUnit n R] Rˣ) : glSemidirectEquiv n R x = x.left.toGL *
    detUnitSection n R x.right := semidirect_lift_apply n x
/-- Elementary transvection subgroup `Eₙ(R) ≤ SLₙ(R)` generated by off-diagonal transvections. -/
def slElementarySubgroup (n : ℕ) (R : Type*) [CommRing R] : Subgroup (SpecialLinearGroup (Fin n) R)
    := Subgroup.closure {s | ∃ (i j : Fin n) (hij : i ≠ j) (r : R), SpecialLinearGroup.transvection
    hij r = s}
/-- `s ∈ slElementarySubgroup n R` iff `s.toGL ∈ TauCeti.elementarySubgroup (Fin n) R`. -/
theorem mem_slElementarySubgroup_iff_toGL {n : ℕ} {R : Type*} [CommRing R] {s : SpecialLinearGroup
    (Fin n) R} : s ∈ slElementarySubgroup n R ↔ s.toGL ∈ TauCeti.elementarySubgroup (Fin n) R := by
  have hmap : (slElementarySubgroup n R).map SpecialLinearGroup.toGL =
      TauCeti.elementarySubgroup (Fin n) R := by
    refine le_antisymm ?_ (TauCeti.elementarySubgroup_le_iff.mpr fun i j hij r ↦
      ⟨SpecialLinearGroup.transvection hij r, Subgroup.subset_closure ⟨i, j, hij, r, rfl⟩,
        TauCeti.toGL_transvection_eq_transvectionUnit hij r⟩)
    rw [Subgroup.map_le_iff_le_comap, slElementarySubgroup, Subgroup.closure_le]
    rintro _ ⟨i, j, hij, r, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap, TauCeti.toGL_transvection_eq_transvectionUnit]
    exact TauCeti.transvectionUnit_mem_elementarySubgroup hij r
  rw [← hmap]
  exact ⟨fun hs ↦ ⟨s, hs, rfl⟩, fun ⟨t, ht, hEq⟩ ↦ SpecialLinearGroup.toGL_injective hEq ▸ ht⟩
/-- Steinberg–Chevalley commutator identity `[eᵢⱼ(r), eⱼₖ(s)] = eᵢₖ(r * s)` in `SLₙ(R)`. -/
theorem commutator_slTransvection {n : ℕ} {R : Type*} [CommRing R] {i j k : Fin n} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) (r s : R) : ⁅SpecialLinearGroup.transvection hij r,
    SpecialLinearGroup.transvection hjk s⁆ = SpecialLinearGroup.transvection hik (r * s) :=
  SpecialLinearGroup.toGL_injective (by
    rw [map_commutatorElement, TauCeti.toGL_transvection_eq_transvectionUnit,
      TauCeti.toGL_transvection_eq_transvectionUnit, TauCeti.toGL_transvection_eq_transvectionUnit,
      TauCeti.commutatorElement_transvectionUnit hij hjk hik r s])
/-- For `n ≥ 3`, the elementary subgroup `Eₙ(R) ≤ SLₙ(R)` equals its own commutator subgroup. -/
theorem commutator_slElementarySubgroup_eq_self {n : ℕ} (R : Type*) [CommRing R] (hn : 3 ≤ n) :
    ⁅slElementarySubgroup n R, slElementarySubgroup n R⁆ = slElementarySubgroup n R := by
  refine le_antisymm (Subgroup.commutator_le.mpr fun a ha b hb ↦ ?_) ?_
  · rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
  · rw [slElementarySubgroup, Subgroup.closure_le]
    rintro _ ⟨i, k, hik, r, rfl⟩
    have hlt : ({i, k} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_two.trans_lt
        (((Finset.card_univ).trans (Fintype.card_fin n)).symm ▸ (by omega : 2 < n))
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hij : i ≠ j := fun h ↦ hj (by simp [h])
    have hjk : j ≠ k := fun h ↦ hj (by simp [h])
    rw [← mul_one r, ← commutator_slTransvection hij hjk hik r 1]
    exact Subgroup.commutator_mem_commutator (Subgroup.subset_closure ⟨i, j, hij, r, rfl⟩)
      (Subgroup.subset_closure ⟨j, k, hjk, 1, rfl⟩)
/-- For `n ≥ 3`, the elementary subgroup `Eₙ(R)` is a perfect group. -/
theorem isPerfect_slElementarySubgroup {n : ℕ} (R : Type*) [CommRing R] (hn : 3 ≤ n) :
    Group.IsPerfect (slElementarySubgroup n R) :=
  ⟨(Subgroup.eq_top_iff' _).mpr fun x ↦ by
    have hx : x.1 ∈ ⁅slElementarySubgroup n R, slElementarySubgroup n R⁆ :=
      (commutator_slElementarySubgroup_eq_self R hn).symm ▸ x.2
    rw [← (slElementarySubgroup n R).map_subtype_commutator] at hx
    obtain ⟨c, hc, hval⟩ := hx
    exact Subtype.ext hval ▸ hc⟩
/-- Canonical evaluation homomorphism `Stₙ(R) →* GLₙ(R)` sending `xᵢⱼ(r)` to `eᵢⱼ(r)`. -/
def unstableToGL (n : ℕ) (R : Type*) [Ring R] : UnstableSteinbergGroup n R →* GL (Fin n) R :=
    IndexedSteinbergGroup.lift (fun hij r ↦ transvectionUnit hij r) (fun hij r s ↦
    (TauCeti.transvectionUnit_add hij r s).symm) (fun hij hkl hjk hil r s ↦
    TauCeti.commute_transvectionUnit hij hkl hjk hil.symm r s) (fun hij hjk hik r s ↦
    TauCeti.commutatorElement_transvectionUnit hij hjk hik r s)
/-- `unstableToGL n R` maps `gen hij r` to `transvectionUnit hij r`. -/
@[scoped simp] theorem unstableToGL_gen {n : ℕ} {R : Type*} [Ring R] {i j : Fin n} (hij : i ≠ j) (r
    : R) : unstableToGL n R (IndexedSteinbergGroup.gen hij r) = transvectionUnit hij r :=
  IndexedSteinbergGroup.lift_gen (x := fun hij r ↦ transvectionUnit hij r)
    (h_add := fun hij r s ↦ (TauCeti.transvectionUnit_add hij r s).symm)
    (h_comm := fun hij hkl hjk hil r s ↦
      TauCeti.commute_transvectionUnit hij hkl hjk hil.symm r s)
    (h_chevalley := fun hij hjk hik r s ↦
      TauCeti.commutatorElement_transvectionUnit hij hjk hik r s) hij r
/-- Image and stabilization compatibility of `unstableToGL`. -/
theorem stabilizeGL_unstableToGL {m n : ℕ} {R : Type*} [Ring R] (h : m ≤ n) (x :
    UnstableSteinbergGroup m R) : (unstableToGL m R).range = TauCeti.elementarySubgroup (Fin m) R ∧
    stabilizeGL R h (unstableToGL m R x) = unstableToGL n R (UnstableSteinbergGroup.stabilize h x)
    ∧ TauCeti.StableGeneralLinearGroup.of R m (unstableToGL m R x) = SteinbergGroup.toStableGL R
    (SteinbergGroup.ofUnstable R m x) := by
  refine ⟨le_antisymm ?_ (TauCeti.elementarySubgroup_le_iff.mpr fun i j hij r ↦
      ⟨IndexedSteinbergGroup.gen hij r, unstableToGL_gen hij r⟩), ?_, ?_⟩
  · rw [MonoidHom.range_eq_map, ← IndexedSteinbergGroup.closure_range_gen,
      MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨i, j, hij, r, rfl⟩, rfl⟩
    rw [unstableToGL_gen]
    exact TauCeti.transvectionUnit_mem_elementarySubgroup hij r
  · exact DFunLike.congr_fun (IndexedSteinbergGroup.hom_ext
      (f := (stabilizeGL R h).comp (unstableToGL m R))
      (g := (unstableToGL n R).comp (UnstableSteinbergGroup.stabilize h)) fun hij r ↦ by
        simp [TauCeti.stabilizeGL_transvectionUnit]) x
  · exact DFunLike.congr_fun (IndexedSteinbergGroup.hom_ext
      (f := (TauCeti.StableGeneralLinearGroup.of R m).comp (unstableToGL m R))
      (g := (SteinbergGroup.toStableGL R).comp (SteinbergGroup.ofUnstable R m))
      fun {i j} hij r ↦ by
        simp only [MonoidHom.comp_apply, unstableToGL_gen, SteinbergGroup.ofUnstable_gen]
        exact (SteinbergGroup.toStableGL_gen_of_lt i.isLt j.isLt
          (Fin.val_injective.ne hij) r).symm) x
private lemma slTransv_add {n : ℕ} {R : Type*} [CommRing R] {i j : Fin n} (hij : i ≠ j) (r s : R) :
    SpecialLinearGroup.transvection hij r * SpecialLinearGroup.transvection hij s =
    SpecialLinearGroup.transvection hij (r + s) :=
  SpecialLinearGroup.toGL_injective (by
    simp [TauCeti.toGL_transvection_eq_transvectionUnit, ← TauCeti.transvectionUnit_add])
private lemma slTransv_comm {n : ℕ} {R : Type*} [CommRing R] {i j k l : Fin n} (hij : i ≠ j) (hkl :
    k ≠ l) (hjk : j ≠ k) (hil : i ≠ l) (r s : R) : Commute (SpecialLinearGroup.transvection hij r)
    (SpecialLinearGroup.transvection hkl s) :=
  commutatorElement_eq_one_iff_commute.mp (SpecialLinearGroup.toGL_injective (by
    rw [map_commutatorElement, map_one, TauCeti.toGL_transvection_eq_transvectionUnit,
      TauCeti.toGL_transvection_eq_transvectionUnit]
    exact commutatorElement_eq_one_iff_commute.mpr
      (TauCeti.commute_transvectionUnit hij hkl hjk hil.symm r s)))
/-- Canonical evaluation homomorphism `Stₙ(R) →* SLₙ(R)` over a commutative ring `R`. -/
def unstableToSL (n : ℕ) (R : Type*) [CommRing R] : UnstableSteinbergGroup n R →*
    SpecialLinearGroup (Fin n) R := IndexedSteinbergGroup.lift (fun hij r ↦
    SpecialLinearGroup.transvection hij r) (fun hij r s ↦ slTransv_add hij r s) (fun hij hkl hjk
    hil r s ↦ slTransv_comm hij hkl hjk hil r s) (fun hij hjk hik r s ↦ commutator_slTransvection
    hij hjk hik r s)
/-- `unstableToSL n R` lifts `unstableToGL n R` with image `slElementarySubgroup n R`. -/
theorem range_unstableToSL (n : ℕ) (R : Type*) [CommRing R] : (∀ x : UnstableSteinbergGroup n R,
    (unstableToSL n R x).toGL = unstableToGL n R x) ∧ (unstableToSL n R).range =
    slElementarySubgroup n R := by
  have hto : ∀ x, (unstableToSL n R x).toGL = unstableToGL n R x := fun x ↦ by
    have hcomp : SpecialLinearGroup.toGL.comp (unstableToSL n R) = unstableToGL n R := by
      ext i j hij r
      rw [MonoidHom.comp_apply, unstableToGL_gen, unstableToSL,
        IndexedSteinbergGroup.lift_gen, TauCeti.toGL_transvection_eq_transvectionUnit]
    exact DFunLike.congr_fun hcomp x
  refine ⟨hto, ?_⟩
  ext s
  rw [MonoidHom.mem_range, mem_slElementarySubgroup_iff_toGL,
    ← (stabilizeGL_unstableToGL (le_refl n) 1).1, MonoidHom.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, (hto x).symm.trans (congrArg (·.toGL) hx)⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, SpecialLinearGroup.toGL_injective ((hto x).trans hx)⟩⟩
end BlockStabilization
/-! ### 2. Unimodular Partial Frames, Affine Stabilizers, and Infinite-Field Center-Kill -/
section UnimodularFramesAndAffine
/-- A tuple `v` in `Rⁿ` is a unimodular `k`-frame if it has a biorthogonal dual `w`. -/
@[expose] def IsUnimodularFrame {k n : ℕ} {R : Type*} [CommRing R] (v : Fin k → Fin n → R) : Prop
    := ∃ w : Fin k → Fin n → R, ∀ a b : Fin k, (∑ m : Fin n, w a m * v b m) = if a = b then 1 else
    0
/-- Carrier of unimodular `k`-frames in `Rⁿ` (`U_k(Rⁿ)`). -/
@[expose] def UnimodularFrame (k n : ℕ) (R : Type*) [CommRing R] : Type _ := {v : Fin k → Fin n → R
    // IsUnimodularFrame v}
/-- Standard coordinate unimodular `k`-frame `(e₀, …, e_{k-1})` in `Rⁿ` for `k ≤ n`. -/
def stdUnimodularFrame (k n : ℕ) (R : Type*) [CommRing R] (hkn : k ≤ n) : UnimodularFrame k n R :=
    ⟨fun a ↦ Pi.single (Fin.castLE hkn a) 1, ⟨fun a ↦ Pi.single (Fin.castLE hkn a) 1, fun a b ↦ by
    rw [Finset.sum_eq_single (Fin.castLE hkn a)]
    · by_cases hab : a = b
      · subst hab
        simp
      · simp [hab, (Fin.castLE_injective hkn).ne hab]
    · exact fun m _ hm ↦ by simp [Pi.single_eq_of_ne hm]
    · exact fun ha ↦ False.elim (ha (Finset.mem_univ _))⟩⟩
/-- Concrete non-axis sheared unimodular `2`-frame in `ℚ³` (`v₀ = (1, 2, 0)`, `v₁ = (0, 1, 3)`). -/
def ratShearedTwoFrame : UnimodularFrame 2 3 ℚ :=
  ⟨![![1, 2, 0], ![0, 1, 3]], ⟨![![1, 0, 0], ![-2, 1, 0]], fun a b ↦
    Fin.cases (Fin.cases (by simp [Fin.sum_univ_three])
        fun j ↦ Subsingleton.elim j 0 ▸ by simp [Fin.sum_univ_three])
      (fun i ↦ Subsingleton.elim i 0 ▸ Fin.cases (by simp [Fin.sum_univ_three])
        fun j ↦ Subsingleton.elim j 0 ▸ by simp [Fin.sum_univ_three]) a b⟩⟩
/-- Concrete unimodular `2`-frame in `GaussianInt³` (`ℤ[i]³`) with imaginary off-diagonal shears. -/
def gaussianIntUnimodularTwoFrame : UnimodularFrame 2 3 GaussianInt :=
  ⟨![![1, ⟨0, 1⟩, 0], ![0, 1, ⟨1, 1⟩]], ⟨![![1, 0, 0], ![-⟨0, 1⟩, 1, 0]], fun a b ↦
    Fin.cases (Fin.cases (by simp [Fin.sum_univ_three])
        fun j ↦ Subsingleton.elim j 0 ▸ by simp [Fin.sum_univ_three])
      (fun i ↦ Subsingleton.elim i 0 ▸ Fin.cases (by simp [Fin.sum_univ_three])
        fun j ↦ Subsingleton.elim j 0 ▸ by simp [Fin.sum_univ_three]) a b⟩⟩
/-- Concrete Bézout unimodular `1`-frame `(3, 2)` in `ℤ²` with dual `(1, -1)`. -/
def intBezoutOneFrame : UnimodularFrame 1 2 ℤ := ⟨![![3, 2]], ⟨![![1, -1]], by decide⟩⟩
/-- Standard coordinate `k`-tuple satisfies `IsUnimodularFrame` for `k ≤ n`. -/
theorem isUnimodularFrame_std (k n : ℕ) (R : Type*) [CommRing R] (hkn : k ≤ n) :
    IsUnimodularFrame (stdUnimodularFrame k n R hkn).1 := (stdUnimodularFrame k n R hkn).2
/-- Closed witness that the Bézout pair `(3, 2)` in `ℤ²` satisfies `IsUnimodularFrame`. -/
theorem isUnimodularFrame_intBezoutOne : IsUnimodularFrame ![![(3 : ℤ), 2]] := intBezoutOneFrame.2
/-- Natural left action of `GLₙ(R)` on `k`-tuples of vectors in `Rⁿ` by column multiplication. -/
def frameActGL {k n : ℕ} {R : Type*} [CommRing R] (g : GL (Fin n) R) (v : Fin k → Fin n → R) : Fin
    k → Fin n → R := fun a ↦ g.val.mulVec (v a)
/-- Acting by `g ∈ GLₙ(R)` preserves unimodularity of `k`-frames. -/
theorem IsUnimodularFrame.actGL {k n : ℕ} {R : Type*} [CommRing R] {v : Fin k → Fin n → R} (hv :
    IsUnimodularFrame v) (g : GL (Fin n) R) : IsUnimodularFrame (frameActGL g v) := by
  obtain ⟨w, hw⟩ := hv
  refine ⟨fun a ↦ (g⁻¹).val.transpose.mulVec (w a), fun a b ↦ ?_⟩
  change dotProduct ((g⁻¹).val.transpose.mulVec (w a)) (g.val.mulVec (v b)) = _
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, Matrix.vecMul_one]
  exact hw a b
/-- Action of `GLₙ(R)` on the carrier `UnimodularFrame k n R`. -/
def unimodularFrameActGL {k n : ℕ} {R : Type*} [CommRing R] (g : GL (Fin n) R) (u : UnimodularFrame
    k n R) : UnimodularFrame k n R := ⟨frameActGL g u.1, u.2.actGL g⟩
/-- Underlying tuple of `unimodularFrameActGL g u`. -/
@[scoped simp] theorem val_unimodularFrameActGL {k n : ℕ} {R : Type*} [CommRing R] (g : GL (Fin n)
    R) (u : UnimodularFrame k n R) :
    (unimodularFrameActGL g u).1 = frameActGL g u.1 := by rfl
/-- Simplicial face map `dᵢ : U_{k+1}(Rⁿ) → U_k(Rⁿ)` deleting vertex `i`. -/
def unimodularFrameFace {k n : ℕ} {R : Type*} [CommRing R] (i : Fin (k + 1)) (u : UnimodularFrame
    (k + 1) n R) : UnimodularFrame k n R := ⟨u.1 ∘ i.succAbove, by
    obtain ⟨w, hw⟩ := u.2
    refine ⟨w ∘ i.succAbove, fun a b ↦ ?_⟩
    simpa only [Function.comp_apply, (Fin.strictMono_succAbove i).injective.eq_iff] using
      hw (i.succAbove a) (i.succAbove b)⟩
/-- Simplicial identity `dᵢ ∘ d_{j+1} = dⱼ ∘ dᵢ` for `i ≤ j` in `Fin (k + 1)`. -/
theorem unimodularFrameFace_comp_succ {k n : ℕ} {R : Type*} [CommRing R] {i j : Fin (k + 1)} (hij :
    i ≤ j) (u : UnimodularFrame (k + 2) n R) : unimodularFrameFace i (unimodularFrameFace j.succ u)
    = unimodularFrameFace j (unimodularFrameFace i.castSucc u) := by
  refine Subtype.ext (funext fun a ↦ congrArg u.1 (Fin.ext ?_))
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  have hij_val : (i : ℕ) ≤ (j : ℕ) := hij
  by_cases ha1 : (a : ℕ) < (i : ℕ)
  · simp [ha1, show (a : ℕ) < (j : ℕ) + 1 by omega, show (a : ℕ) < (j : ℕ) by omega]
  · by_cases ha3 : (a : ℕ) < (j : ℕ)
    · simp [ha1, ha3, show (a : ℕ) + 1 < (j : ℕ) + 1 by omega]
    · simp [ha1, ha3, show ¬ (a : ℕ) + 1 < (j : ℕ) + 1 by omega,
        show ¬ (a : ℕ) + 1 < (i : ℕ) by omega]
/-- Simplicial boundary differential `∂ : ℤ[U_{k+2}(Rⁿ)] →ₗ[ℤ] ℤ[U_{k+1}(Rⁿ)]`. -/
def unimodularFrameBoundary (k n : ℕ) (R : Type*) [CommRing R] : (UnimodularFrame (k + 2) n R →₀ ℤ)
    →ₗ[ℤ] (UnimodularFrame (k + 1) n R →₀ ℤ) := Finsupp.lsum ℤ fun u ↦ ∑ i : Fin (k + 2), (-1 : ℤ)
    ^ (i : ℕ) • Finsupp.lsingle (unimodularFrameFace i u)
/-- Evaluation of `unimodularFrameBoundary` on a single basis `(k + 2)`-frame `u`. -/
@[scoped simp] theorem unimodularFrameBoundary_single {k n : ℕ} {R : Type*} [CommRing R] (u :
    UnimodularFrame (k + 2) n R) (c : ℤ) : unimodularFrameBoundary k n R (Finsupp.single u c) = ∑ i
    : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (unimodularFrameFace i u) c := by
  simp [unimodularFrameBoundary]
/-- Augmentation `ε : ℤ[U₁(Rⁿ)] →ₗ[ℤ] ℤ` summing coefficients of unimodular `1`-frames. -/
def unimodularFrameAugmentation (n : ℕ) (R : Type*) [CommRing R] : (UnimodularFrame 1 n R →₀ ℤ)
    →ₗ[ℤ] ℤ := Finsupp.lsum ℤ fun _ ↦ LinearMap.id
/-- Augmentation kills boundaries: `ε ∘ ∂₀ = 0`. -/
@[scoped simp] theorem unimodularFrameAugmentation_comp_boundary (n : ℕ) (R : Type*) [CommRing R] :
    (unimodularFrameAugmentation n R).comp (unimodularFrameBoundary 0 n R) = 0 := by
  refine Finsupp.lhom_ext fun u c ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, unimodularFrameBoundary_single,
    Fin.sum_univ_two, map_add, LinearMap.map_smul, LinearMap.map_smul]
  simp [unimodularFrameAugmentation]
/-- **Simplicial Chain Complex Identity `∂² = 0`** on unimodular partial frames. -/
@[scoped simp] theorem unimodularFrameBoundary_comp_boundary (k n : ℕ) (R : Type*) [CommRing R] :
    (unimodularFrameBoundary k n R).comp (unimodularFrameBoundary (k + 1) n R) = 0 := by
  refine Finsupp.lhom_ext fun u c ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, unimodularFrameBoundary_single,
    map_sum, LinearMap.map_smul, Finset.smul_sum, smul_smul, ← Fintype.sum_prod_type']
  let term : Fin (k + 3) × Fin (k + 2) → (UnimodularFrame (k + 1) n R →₀ ℤ) := fun p ↦
    ((-1 : ℤ) ^ (p.1 : ℕ) * (-1 : ℤ) ^ (p.2 : ℕ)) •
      Finsupp.single (unimodularFrameFace p.2 (unimodularFrameFace p.1 u)) c
  change ∑ p ∈ (Finset.univ : Finset (Fin (k + 3) × Fin (k + 2))), term p = 0
  let invMap : Fin (k + 3) × Fin (k + 2) → Fin (k + 3) × Fin (k + 2) := fun p ↦
    if hp : (p.1 : ℕ) ≤ (p.2 : ℕ) then (p.2.succ, ⟨p.1, by omega⟩)
    else (p.2.castSucc, ⟨p.1 - 1, by omega⟩)
  refine Finset.sum_involution (fun p _ ↦ invMap p) ?_ ?_ (fun _ _ ↦ Finset.mem_univ _) ?_
  · intro p _
    by_cases hp : (p.1 : ℕ) ≤ (p.2 : ℕ)
    · simp only [invMap, hp, ↓reduceDIte]
      let i' : Fin (k + 2) := ⟨p.1, by omega⟩
      change term p + ((-1 : ℤ) ^ ((p.2 : ℕ) + 1) * (-1 : ℤ) ^ (i' : ℕ)) •
        Finsupp.single (unimodularFrameFace i' (unimodularFrameFace p.2.succ u)) c = 0
      rw [unimodularFrameFace_comp_succ (hp : i' ≤ p.2) u, show i'.castSucc = p.1 from Fin.ext rfl]
      dsimp only [term]
      rw [← add_smul, pow_succ]
      exact (congrArg (· • _) (by ring)).trans (zero_smul _ _)
    · simp only [invMap, hp, ↓reduceDIte]
      let j' : Fin (k + 2) := ⟨p.1 - 1, by omega⟩
      have hj' : p.2 ≤ j' := Nat.le_sub_one_of_lt (Nat.lt_of_not_le hp)
      have hsucc : j'.succ = p.1 := Fin.ext (Nat.sub_add_cancel (by omega : 1 ≤ (p.1 : ℕ)))
      change term p + ((-1 : ℤ) ^ (p.2 : ℕ) * (-1 : ℤ) ^ (j' : ℕ)) •
        Finsupp.single (unimodularFrameFace j' (unimodularFrameFace p.2.castSucc u)) c = 0
      rw [← unimodularFrameFace_comp_succ hj' u, hsucc]
      dsimp only [term]
      rw [← add_smul, show (p.1 : ℕ) = (j' : ℕ) + 1 from
        (Nat.sub_add_cancel (by omega : 1 ≤ (p.1 : ℕ))).symm, pow_succ]
      exact (congrArg (· • _) (by ring)).trans (zero_smul _ _)
  · intro p _ _ hfix
    have h1 := congrArg (fun q : Fin (k + 3) × Fin (k + 2) ↦ (q.1 : ℕ)) hfix
    by_cases hp : (p.1 : ℕ) ≤ (p.2 : ℕ)
    · simp only [invMap, hp, ↓reduceDIte, Fin.val_succ] at h1
      omega
    · simp only [invMap, hp, ↓reduceDIte, Fin.val_castSucc] at h1
      omega
  · intro p _
    by_cases hp : (p.1 : ℕ) ≤ (p.2 : ℕ)
    · simp only [invMap, hp, ↓reduceDIte, Fin.val_succ, show ¬ (p.2 : ℕ) + 1 ≤ (p.1 : ℕ) by omega]
      exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
    · simp only [invMap, hp, ↓reduceDIte, Fin.val_castSucc, show (p.2 : ℕ) ≤ (p.1 : ℕ) - 1 by omega]
      exact Prod.ext (Fin.ext (Nat.sub_add_cancel (by omega : 1 ≤ (p.1 : ℕ)))) (Fin.ext rfl)
/-- Stabilization embedding `U_k(Rⁿ) → U_k(Rⁿ⁺¹)` extending each vector by `0` in coordinate `n`. -/
def unimodularFrameStabilize {k n : ℕ} {R : Type*} [CommRing R] (u : UnimodularFrame k n R) :
    UnimodularFrame k (n + 1) R := ⟨fun a ↦ Fin.snoc (u.1 a) 0, by
    obtain ⟨w, hw⟩ := u.2
    exact ⟨fun a ↦ Fin.snoc (w a) 0, fun a b ↦ by simpa [Fin.sum_univ_castSucc] using hw a b⟩⟩
/-- Induced chain map `ι_* : ℤ[U_k(Rⁿ)] →ₗ[ℤ] ℤ[U_k(Rⁿ⁺¹)]`. -/
def unimodularChainStabilize (k n : ℕ) (R : Type*) [CommRing R] : (UnimodularFrame k n R →₀ ℤ)
    →ₗ[ℤ] (UnimodularFrame k (n + 1) R →₀ ℤ) := Finsupp.lmapDomain ℤ ℤ unimodularFrameStabilize
/-- Cone map `U_k(Rⁿ) → U_{k+1}(Rⁿ⁺¹)` prepending `e_{last}` to a stabilized frame. -/
def unimodularFrameCone {k n : ℕ} {R : Type*} [CommRing R] (u : UnimodularFrame k n R) :
    UnimodularFrame (k + 1) (n + 1) R := ⟨Fin.cons (Pi.single (Fin.last n) 1) (fun a ↦ Fin.snoc
    (u.1 a) 0), by
    obtain ⟨w, hw⟩ := u.2
    refine ⟨Fin.cons (Pi.single (Fin.last n) 1) (fun a ↦ Fin.snoc (w a) 0), fun a b ↦ ?_⟩
    refine Fin.cases (Fin.cases ?_ fun b' ↦ ?_) (fun a' ↦ Fin.cases ?_ fun b' ↦ ?_) a b
    · simp [Fin.sum_univ_castSucc]
    · simp [Fin.sum_univ_castSucc, (Fin.succ_ne_zero b').symm]
    · simp [Fin.sum_univ_castSucc, Fin.succ_ne_zero a']
    · simpa [Fin.sum_univ_castSucc, Fin.succ_inj] using hw a' b'⟩
/-- Stabilization cone homotopy `sₖ : ℤ[U_{k+1}(Rⁿ)] →ₗ[ℤ] ℤ[U_{k+2}(Rⁿ⁺¹)]`. -/
def unimodularConeHomotopy (k n : ℕ) (R : Type*) [CommRing R] : (UnimodularFrame (k + 1) n R →₀ ℤ)
    →ₗ[ℤ] (UnimodularFrame (k + 2) (n + 1) R →₀ ℤ) := Finsupp.lmapDomain ℤ ℤ unimodularFrameCone
/-- Contracting chain homotopy `∂ ∘ s_{k+1} + s_k ∘ ∂ = ι_*` on `ℤ[U_{k+2}(Rⁿ)]`. -/
theorem unimodularConeHomotopy_contract (k n : ℕ) (R : Type*) [CommRing R] :
    (unimodularFrameBoundary (k + 1) (n + 1) R).comp (unimodularConeHomotopy (k + 1) n R) +
    (unimodularConeHomotopy k n R).comp (unimodularFrameBoundary k n R) = unimodularChainStabilize
    (k + 2) n R := by
  refine Finsupp.lhom_ext fun u c ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, unimodularConeHomotopy,
    unimodularChainStabilize, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    unimodularFrameBoundary_single, map_sum, LinearMap.map_smul]
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul]
  have hface0 : unimodularFrameFace 0 (unimodularFrameCone u) = unimodularFrameStabilize u :=
    Subtype.ext (funext fun _ ↦ rfl)
  have hfacesucc : ∀ i : Fin (k + 2), unimodularFrameFace i.succ (unimodularFrameCone u) =
      unimodularFrameCone (unimodularFrameFace i u) := fun i ↦
    Subtype.ext (funext fun a ↦ Fin.cases rfl (fun a' ↦
      congrArg (unimodularFrameCone u).1 (Fin.succ_succAbove_succ i a')) a)
  have hcancel : (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i.succ : ℕ) •
        Finsupp.single (unimodularFrameFace i.succ (unimodularFrameCone u)) c) +
      (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
        Finsupp.single (unimodularFrameCone (unimodularFrameFace i u)) c) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Fin.val_succ, hfacesucc i, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
  exact (add_assoc _ _ _).trans (by rw [hcancel, add_zero, hface0])
private lemma exists_slElementary_stdBasis_to_of_coord0 {n : ℕ} {F : Type*} [Field F]
    (hn : 2 ≤ n) {v : Fin n → F} (hv0 : v ⟨0, by omega⟩ ≠ 0) :
    ∃ g ∈ slElementarySubgroup n F,
      (g : Matrix (Fin n) (Fin n) F).mulVec (Pi.single ⟨0, by omega⟩ 1) = v := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h10 : i₁ ≠ i₀ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  let M : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦
    if j = i₀ then v i else if i = j then (if j = i₁ then (v i₀)⁻¹ else 1) else 0
  have hlow : M.IsLowerTriangular := fun i j hij ↦ by
    have hj0 : j ≠ i₀ := Fin.ne_of_val_ne (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hij))
    simp [M, hj0, ne_of_lt (show i < j from hij)]
  have hdet : M.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular M hlow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ i₁⟩)]
    have hrest : ∏ k ∈ (Finset.univ.erase i₀).erase i₁, M k k = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        simp [M, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]
    rw [hrest, mul_one]
    simp [M, h10, i₀, mul_inv_cancel₀ hv0]
  let g : SpecialLinearGroup (Fin n) F := ⟨M, hdet⟩
  exact ⟨g, mem_slElementarySubgroup_iff_toGL.mpr
    (TauCeti.mem_elementarySubgroup_of_euclideanDomain_of_det_eq_one
      (SpecialLinearGroup.coeToGL_det g)),
    funext fun i ↦ by simp [g, M, i₀]⟩
private lemma exists_slElementary_stdBasis_to {n : ℕ} {F : Type*} [Field F] (hn : 2 ≤ n) {v : Fin n
    → F} (hv : v ≠ 0) : ∃ g ∈ slElementarySubgroup n F, (g : Matrix (Fin n) (Fin n) F).mulVec
    (Pi.single ⟨0, by omega⟩ 1) = v := by
  let i₀ : Fin n := ⟨0, by omega⟩
  by_cases hv0 : v i₀ ≠ 0
  · exact exists_slElementary_stdBasis_to_of_coord0 hn hv0
  · have hv0' : v i₀ = 0 := not_ne_iff.mp hv0
    have hex : ∃ j : Fin n, v j ≠ 0 := by
      by_contra! hzero
      exact hv (funext hzero)
    obtain ⟨j, hvj⟩ := hex
    have h0j : i₀ ≠ j := fun h ↦ hvj (h ▸ hv0')
    let s := SpecialLinearGroup.transvection h0j (1 : F)
    have hsv0 : ((s : Matrix (Fin n) (Fin n) F).mulVec v) i₀ ≠ 0 := by
      have hcoe : (s : Matrix (Fin n) (Fin n) F) = 1 + Matrix.single i₀ j 1 := by
        change (s.toGL : Matrix (Fin n) (Fin n) F) = _
        rw [TauCeti.toGL_transvection_eq_transvectionUnit,
          TauCeti.coe_transvectionUnit_eq_one_add_single]
      rw [hcoe, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, hv0', zero_add,
        Matrix.mulVec, dotProduct, Finset.sum_eq_single j (fun b _ hbj ↦ by
          rw [Matrix.single_apply_of_col_ne _ _ hbj.symm, zero_mul])
          (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
      simpa using hvj
    obtain ⟨h, hh, hmul⟩ := exists_slElementary_stdBasis_to_of_coord0 hn hsv0
    refine ⟨s⁻¹ * h, mul_mem (inv_mem (Subgroup.subset_closure ⟨_, _, h0j, _, rfl⟩)) hh, ?_⟩
    rw [SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_mulVec,
      ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one, Matrix.one_mulVec]
/-- Over any field `F` and for every `n ≥ 2`, `Eₙ(F) ≤ SLₙ(F)` acts transitively on `Fⁿ \ {0}`. -/
theorem elementary_transitive_nonzero_vec {n : ℕ} {F : Type*} [Field F] (hn : 2 ≤ n) {v w : Fin n →
    F} (hv : v ≠ 0) (hw : w ≠ 0) : ∃ g ∈ slElementarySubgroup n F, (g : Matrix (Fin n) (Fin n)
    F).mulVec v = w := by
  obtain ⟨g₁, hg₁, h₁⟩ := exists_slElementary_stdBasis_to hn hv
  obtain ⟨g₂, hg₂, h₂⟩ := exists_slElementary_stdBasis_to hn hw
  refine ⟨g₂ * g₁⁻¹, mul_mem hg₂ (inv_mem hg₁), ?_⟩
  rw [← h₁, Matrix.mulVec_mulVec, SpecialLinearGroup.coe_mul, mul_assoc,
    ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one, mul_one, h₂]
/-- Over any field `F` and for every `n ≥ 2`, `SLₙ(F)` acts transitively on `Fⁿ \ {0}`. -/
theorem sl_transitive_nonzero_vec {n : ℕ} {F : Type*} [Field F] (hn : 2 ≤ n) {v w : Fin n → F} (hv
    : v ≠ 0) (hw : w ≠ 0) : ∃ g : SpecialLinearGroup (Fin n) F, (g : Matrix (Fin n) (Fin n)
    F).mulVec v = w :=
  let ⟨g, _, hg⟩ := elementary_transitive_nonzero_vec hn hv hw
  ⟨g, hg⟩
/-- Stabilizer subgroup `Stab_{GLₙ₊₁(R)}(e_{last}) ≤ GLₙ₊₁(R)` fixing `Pi.single (Fin.last n) 1`. -/
def glLastBasisStabilizer (n : ℕ) (R : Type*) [CommRing R] : Subgroup (GL (Fin (n + 1)) R) where
  carrier := {g | g.val.mulVec (Pi.single (Fin.last n) 1) = Pi.single (Fin.last n) 1}
  one_mem' := Matrix.one_mulVec _
  mul_mem' := fun {a b} ha hb ↦ (Matrix.mulVec_mulVec _ _ _).symm.trans
    ((congrArg a.val.mulVec hb).trans ha)
  inv_mem' := fun {a} ha ↦ by
    have h := congrArg (a⁻¹).val.mulVec ha
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec] at h
    exact h.symm
private lemma mem_glLastBasisStabilizer_iff {n : ℕ} {R : Type*} [CommRing R] {g : GL (Fin (n + 1))
    R} : g ∈ glLastBasisStabilizer n R ↔ ∀ i : Fin (n + 1), g.val i (Fin.last n) = if i = Fin.last
    n then 1 else 0 := by
  change g.val.mulVec (Pi.single (Fin.last n) 1) = Pi.single (Fin.last n) 1 ↔ _
  rw [Matrix.mulVec_single_one, funext_iff]
  exact forall_congr' fun i ↦ if hi : i = Fin.last n then hi ▸ by simp else by simp [hi]
private lemma upperLeftBlock_mul_of_mem_stab {n : ℕ} {R : Type*} [CommRing R] {g h : GL (Fin (n +
    1)) R} (hg : g ∈ glLastBasisStabilizer n R) : (Matrix.of fun i j : Fin n ↦ g.val i.castSucc
    j.castSucc) * (Matrix.of fun i j : Fin n ↦ h.val i.castSucc j.castSucc) = Matrix.of fun i j :
    Fin n ↦ (g * h).val i.castSucc j.castSucc :=
  Matrix.ext fun i j ↦ by
    simp only [Matrix.mul_apply, Matrix.of_apply, Units.val_mul, Fin.sum_univ_castSucc]
    rw [show g.val i.castSucc (Fin.last n) = 0 by
      simpa [Fin.castSucc_ne_last i] using (mem_glLastBasisStabilizer_iff.mp hg) i.castSucc,
      zero_mul, add_zero]
/-- Canonical upper-left block projection `Stab_{GLₙ₊₁(R)}(e_{last}) →* GLₙ(R)`. -/
def affineStabilizerProj (n : ℕ) (R : Type*) [CommRing R] :
    glLastBasisStabilizer n R →* GL (Fin n) R where
  toFun g :=
    { val := Matrix.of fun i j : Fin n ↦ g.1.val i.castSucc j.castSucc
      inv := Matrix.of fun i j : Fin n ↦ (g.1⁻¹).val i.castSucc j.castSucc
      val_inv := (upperLeftBlock_mul_of_mem_stab g.2).trans
        (Matrix.ext fun _ _ ↦ by simp [mul_inv_cancel, Matrix.one_apply])
      inv_val := (upperLeftBlock_mul_of_mem_stab ((glLastBasisStabilizer n R).inv_mem g.2)).trans
        (Matrix.ext fun _ _ ↦ by simp [inv_mul_cancel, Matrix.one_apply]) }
  map_one' := Units.ext (Matrix.ext fun _ _ ↦ by simp [Matrix.one_apply])
  map_mul' a _ := Units.ext (upperLeftBlock_mul_of_mem_stab a.2).symm
/-- Explicit right splitting `GLₙ(R) →* Stab_{GLₙ₊₁(R)}(e_{last})` via `glStabilize n R`. -/
def affineStabilizerSection (n : ℕ) (R : Type*) [CommRing R] : GL (Fin n) R →*
    glLastBasisStabilizer n R := (glStabilize n R).codRestrict (glLastBasisStabilizer n R) fun _ ↦
  mem_glLastBasisStabilizer_iff.mpr fun i ↦ by
    rw [glStabilize, TauCeti.coe_stabilizeGL_apply, dite_eq_right_iff.mpr fun h ↦
      False.elim ((by simp : ¬ ((i : ℕ) < n ∧ (Fin.last n : ℕ) < n)) h), Matrix.one_apply]
/-- `affineStabilizerSection n R` is a right section of `affineStabilizerProj n R`. -/
@[scoped simp] theorem affineStabilizerProj_comp_section (n : ℕ) (R : Type*) [CommRing R] :
    (affineStabilizerProj n R).comp (affineStabilizerSection n R) = MonoidHom.id (GL (Fin n) R) :=
  MonoidHom.ext fun _ ↦ Units.ext (Matrix.ext fun _ _ ↦ by
    simp [affineStabilizerProj, affineStabilizerSection, glStabilize,
      TauCeti.coe_stabilizeGL_apply])
private def lowerRowMat {n : ℕ} {R : Type*} [CommRing R] (w : Fin n → R) : Matrix (Fin (n + 1))
    (Fin (n + 1)) R := Matrix.of fun i j ↦ if i = Fin.last n then if hj : (j : ℕ) < n then w ⟨j,
    hj⟩ else 0 else 0
private lemma lowerRowMat_mul {n : ℕ} {R : Type*} [CommRing R] (u v : Fin n → R) : lowerRowMat u *
    lowerRowMat v = 0 := Matrix.ext fun _ _ ↦ by
  rw [Matrix.mul_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun k _ ↦
    if hk : k = Fin.last n then hk ▸ by simp [lowerRowMat] else by simp [lowerRowMat, hk]
private lemma lowerRowMat_add {n : ℕ} {R : Type*} [CommRing R] (u v : Fin n → R) : lowerRowMat u +
    lowerRowMat v = lowerRowMat (u + v) := Matrix.ext fun i j ↦
  if hi : i = Fin.last n then hi ▸ (if hj : (j : ℕ) < n then by simp [lowerRowMat, hj]
    else by simp [lowerRowMat, hj]) else by simp [lowerRowMat, hi]
private lemma lowerRowMat_zero (n : ℕ) (R : Type*) [CommRing R] :
    lowerRowMat (0 : Fin n → R) = 0 := Matrix.ext fun _ _ ↦ by simp [lowerRowMat]
private lemma one_add_lowerRowMat_mul {n : ℕ} {R : Type*} [CommRing R] (u v : Fin n → R) : (1 +
    lowerRowMat u) * (1 + lowerRowMat v) = 1 + lowerRowMat (u + v) := by
  simp only [add_mul, mul_add, one_mul, mul_one, lowerRowMat_mul, add_zero, add_assoc,
    lowerRowMat_add]
/-- Unipotent translation embedding `Multiplicative (Fin n → R) →* glLastBasisStabilizer n R`. -/
def affineTranslationHom (n : ℕ) (R : Type*) [CommRing R] :
    Multiplicative (Fin n → R) →* glLastBasisStabilizer n R where
  toFun w := ⟨{
      val := 1 + lowerRowMat w.toAdd
      inv := 1 + lowerRowMat (-w.toAdd)
      val_inv := (one_add_lowerRowMat_mul _ _).trans
        (by rw [add_neg_cancel, lowerRowMat_zero, add_zero])
      inv_val := (one_add_lowerRowMat_mul _ _).trans
        (by rw [neg_add_cancel, lowerRowMat_zero, add_zero]) }, by
    rw [mem_glLastBasisStabilizer_iff]
    intro i
    simp [lowerRowMat, Matrix.one_apply]⟩
  map_one' := Subtype.ext (Units.ext (Matrix.ext fun _ _ ↦ by simp [lowerRowMat]))
  map_mul' u v := Subtype.ext (Units.ext (one_add_lowerRowMat_mul u.toAdd v.toAdd).symm)
/-- Split exactness of `1 → Rⁿ → Stab_{GLₙ₊₁(R)}(e_{last}) → GLₙ(R) → 1`. -/
theorem range_affineTranslationHom_eq_ker (n : ℕ) (R : Type*) [CommRing R] : Function.Injective
    (affineTranslationHom n R) ∧ Function.Surjective (affineStabilizerProj n R) ∧
    (affineTranslationHom n R).range = (affineStabilizerProj n R).ker := by
  refine ⟨fun u v huv ↦ Multiplicative.toAdd.injective (funext fun j ↦ ?_),
    fun g ↦ ⟨affineStabilizerSection n R g,
      DFunLike.congr_fun (affineStabilizerProj_comp_section n R) g⟩, ?_⟩
  · have hmat := congrArg (fun x : glLastBasisStabilizer n R ↦ x.1.val (Fin.last n) j.castSucc) huv
    simpa [affineTranslationHom, lowerRowMat, Matrix.one_apply, (Fin.castSucc_ne_last j).symm,
      j.isLt] using hmat
  · ext g
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    refine ⟨?_, fun hg ↦ ⟨Multiplicative.ofAdd (fun j : Fin n ↦ g.1.val (Fin.last n) j.castSucc),
      Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_))⟩⟩
    · rintro ⟨w, rfl⟩
      exact Units.ext (Matrix.ext fun i j ↦ by
        simp [affineStabilizerProj, affineTranslationHom, lowerRowMat, Matrix.one_apply])
    · change ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) +
        lowerRowMat (fun k : Fin n ↦ g.1.val (Fin.last n) k.castSucc)) i j = g.1.val i j
      refine Fin.lastCases ?_ (fun j' ↦ Fin.lastCases ?_ (fun i' ↦ ?_) i) j
      · simpa [lowerRowMat, Matrix.one_apply] using ((mem_glLastBasisStabilizer_iff.mp g.2) i).symm
      · simp [lowerRowMat, (Fin.castSucc_ne_last j').symm, j'.isLt]
      · simpa [affineStabilizerProj, lowerRowMat, Fin.castSucc_ne_last i', Matrix.one_apply] using
          (congrArg (fun M : GL (Fin n) R ↦ M.val i' j') hg).symm
/-- Infinite-field diagonal weight evasion: some `u : Fˣ` satisfies `∏ j, (u^{m j} - 1) ≠ 0`. -/
theorem exists_unit_prod_pow_sub_one_ne_zero {F : Type*} [Field F] [Infinite F] {ι : Type*}
    [Fintype ι] (m : ι → ℕ) (hm : ∀ j : ι, 1 ≤ m j) : ∃ u : Fˣ, (∏ j : ι, ((u : F) ^ m j - 1)) ≠ 0
    := by
  classical
  let P : F[X] := Polynomial.X * ∏ j : ι, (Polynomial.X ^ m j - 1)
  have hmonic : P.Monic := Polynomial.Monic.mul Polynomial.monic_X
    (Polynomial.monic_prod_of_monic _ _ fun j _ ↦ by
      simpa using Polynomial.monic_X_pow_sub_C (1 : F) (Nat.ne_of_gt (hm j)))
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset P.roots.toFinset
  have heval : P.eval a ≠ 0 := fun h0 ↦
    ha (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hmonic.ne_zero).mpr h0))
  rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod] at heval
  exact ⟨Units.mk0 a (left_ne_zero_of_mul heval), by
    simpa [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] using
      right_ne_zero_of_mul heval⟩
private lemma coinvariants_mk_end_prod_eq_smul {F M : Type*} [Field F] [AddCommGroup M] [Module F
    M] (ρ : Representation F Fˣ M) (u : Fˣ) : ∀ (r : ℕ) (m : Fin r → ℕ) (x : M),
    Representation.Coinvariants.mk ρ ((List.ofFn fun j : Fin r ↦ (ρ u - (u : F) ^ m j •
    LinearMap.id : Module.End F M)).prod x) = (∏ j : Fin r, (1 - (u : F) ^ m j)) •
    Representation.Coinvariants.mk ρ x
  | 0, _, x => by simp
  | r + 1, m, x => by
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    change Representation.Coinvariants.mk ρ ((ρ u - (u : F) ^ m 0 • LinearMap.id : Module.End F M)
        ((List.ofFn fun j : Fin r ↦
          (ρ u - (u : F) ^ m j.succ • LinearMap.id : Module.End F M)).prod x)) = _
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul,
      Representation.Coinvariants.mk_self_apply,
      coinvariants_mk_end_prod_eq_smul ρ u r (fun j ↦ m j.succ) x, ← smul_smul, sub_smul, one_smul]
/-- Suslin center-kill theorem: `(M)_{Fˣ} = 0` for positive weights over infinite `F`. -/
theorem subsingleton_coinvariants_of_pos_weights {F M : Type*} [Field F] [Infinite F] [AddCommGroup
    M] [Module F M] (ρ : Representation F Fˣ M) {r : ℕ} (m : Fin r → ℕ) (hm : ∀ j : Fin r, 1 ≤ m j)
    (hann : ∀ u : Fˣ, (List.ofFn fun j : Fin r ↦ (ρ u - (u : F) ^ m j • LinearMap.id : Module.End F
    M)).prod = 0) : Subsingleton (Representation.Coinvariants ρ) := by
  obtain ⟨u, hu⟩ := exists_unit_prod_pow_sub_one_ne_zero (F := F) m hm
  have hprod_ne : (∏ j : Fin r, (1 - (u : F) ^ m j)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff] at hu ⊢
    exact fun j hj hzero ↦ hu j hj (sub_eq_zero.mpr (sub_eq_zero.mp hzero).symm)
  refine subsingleton_of_forall_eq 0 fun q ↦ ?_
  obtain ⟨x, rfl⟩ := Representation.Coinvariants.mk_surjective ρ q
  have hzero := coinvariants_mk_end_prod_eq_smul ρ u r m x
  rw [hann u, LinearMap.zero_apply, map_zero] at hzero
  exact (smul_eq_zero.mp hzero.symm).resolve_left hprod_ne
/-- Homogeneous weight-`d` representation `ρ_d(u)(x) = u^d • x` of `Fˣ` on `M`. -/
def homogeneousWeightRep (F M : Type*) [Field F] [AddCommGroup M] [Module F M] (d : ℕ) :
    Representation F Fˣ M where
  toFun u := ((u : F) ^ d) • (1 : Module.End F M)
  map_one' := by simp
  map_mul' u v := LinearMap.ext fun x ↦ by
    change ((u : F) * (v : F)) ^ d • x = (u : F) ^ d • ((v : F) ^ d • x)
    rw [mul_pow, mul_smul]
/-- Over an infinite field `F`, positive-weight homogeneous representations have `H₀(Fˣ, M) = 0`. -/
theorem isZero_H0_homogeneousWeightRep {F M : Type} [Field F] [Infinite F] [AddCommGroup M] [Module
    F M] {d : ℕ} (hd : 1 ≤ d) : Subsingleton (Representation.Coinvariants (homogeneousWeightRep F M
    d)) ∧ Limits.IsZero (groupHomology (Rep.of (homogeneousWeightRep F M d)) 0) := by
  have hsub : Subsingleton (Representation.Coinvariants (homogeneousWeightRep F M d)) :=
    subsingleton_coinvariants_of_pos_weights (homogeneousWeightRep F M d) (fun _ : Fin 1 ↦ d)
      (fun _ ↦ hd) fun _ ↦ LinearMap.ext fun _ ↦ by simp [homogeneousWeightRep, List.ofFn_succ]
  refine ⟨hsub, ?_⟩
  rw [ModuleCat.isZero_iff_subsingleton]
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  induction z using groupHomology.H0_induction_on with | h a =>
  apply (groupHomology.H0Iso (Rep.of (homogeneousWeightRep F M d))).toLinearEquiv.injective
  rw [map_zero]
  change ((groupHomology.H0π (Rep.of (homogeneousWeightRep F M d)) ≫
    (groupHomology.H0Iso (Rep.of (homogeneousWeightRep F M d))).hom) a) = 0
  rw [groupHomology.H0π_comp_H0Iso_hom]
  exact hsub.elim _ 0
end UnimodularFramesAndAffine
/-! ### 3. Suslin Degree-`1` Homology Stability and the `(1 → 2, 𝔽₂)` Sharpness Counterexample -/
section DegreeOneSuslinStability
/-- Over any finite field `F` with `3 ≤ Fintype.card F`, the unit group `Fˣ` is nontrivial. -/
theorem nontrivial_units_of_three_le_fintypeCard {F : Type*} [Field F] [Fintype F] (hF : 3 ≤
    Fintype.card F) : Nontrivial Fˣ := by
  classical
  have hlt : ({0, (1 : F)} : Finset F).card < (Finset.univ : Finset F).card :=
    Finset.card_le_two.trans_lt ((Finset.card_univ (α := F)).symm ▸ hF)
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have ha1 : a ≠ 1 := fun h ↦ ha (by simp [h])
  exact ⟨⟨Units.mk0 a (fun h ↦ ha (by simp [h])), 1, fun h ↦ ha1 (congrArg Units.val h)⟩⟩
/-- Over any infinite field `F`, the unit group `Fˣ` is nontrivial. -/
theorem nontrivial_units_of_infinite (F : Type*) [Field F] [Infinite F] : Nontrivial Fˣ :=
  let ⟨u, hu⟩ := exists_unit_prod_pow_sub_one_ne_zero (F := F) (fun _ : Fin 1 ↦ 1) (fun _ ↦ le_rfl)
  ⟨⟨u, 1, fun h ↦ hu (by simp [h])⟩⟩
private lemma singleCoordDiag_mul {n : ℕ} {F : Type*} [Field F] (i : Fin n) {u v : F} (huv : u * v
    = 1) : (Matrix.diagonal fun k ↦ if k = i then u else 1) * (Matrix.diagonal fun k ↦ if k = i
    then v else 1) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  exact Matrix.ext fun p q ↦ if hp : p = q then hp ▸ (if hpi : p = i then by simp [hpi, huv]
    else by simp [hpi]) else by simp [Matrix.diagonal_apply_ne _ hp, Matrix.one_apply_ne hp]
private def singleCoordDiagGL {n : ℕ} {F : Type*} [Field F] (i : Fin n) (u : Fˣ) :
    GL (Fin n) F where
  val := Matrix.diagonal fun k ↦ if k = i then (u : F) else 1
  inv := Matrix.diagonal fun k ↦ if k = i then (↑u⁻¹ : F) else 1
  val_inv := singleCoordDiag_mul i u.mul_inv
  inv_val := singleCoordDiag_mul i u.inv_mul
private lemma singleCoordDiagGL_conj_transvectionUnit {n : ℕ} {F : Type*} [Field F] {i j : Fin n}
    (hij : i ≠ j) (u : Fˣ) (b : F) : singleCoordDiagGL i u * transvectionUnit hij b *
    (singleCoordDiagGL i u)⁻¹ = transvectionUnit hij ((u : F) * b) := by
  refine Units.ext ?_
  have hinv : (singleCoordDiagGL i u)⁻¹ = singleCoordDiagGL i u⁻¹ := Units.ext rfl
  have hdiag1 : (singleCoordDiagGL i u).val * (singleCoordDiagGL i u⁻¹).val = 1 :=
    (singleCoordDiagGL i u).val_inv
  rw [hinv, Units.val_mul, Units.val_mul, TauCeti.coe_transvectionUnit_eq_one_add_single,
    TauCeti.coe_transvectionUnit_eq_one_add_single, mul_add, mul_one, add_mul, hdiag1]
  refine congrArg (1 + ·) (Matrix.ext fun p q ↦ ?_)
  simp only [singleCoordDiagGL, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hp : p = i
  · subst hp
    by_cases hq : q = j
    · subst hq
      simp [hij.symm]
    · simp [Matrix.single_apply_of_col_ne _ _ (Ne.symm hq)]
  · simp [Matrix.single_apply_of_row_ne (Ne.symm hp)]
/-- Commutator subgroup `[GLₙ(F), GLₙ(F)] = ker(det)` over any field `F` with `Nontrivial Fˣ`. -/
theorem commutator_gl_eq_ker_det (n : ℕ) {F : Type*} [Field F] (hF : Nontrivial Fˣ) : commutator
    (GL (Fin n) F) = (GeneralLinearGroup.det : GL (Fin n) F →* Fˣ).ker := by
  refine le_antisymm (commutator_def (GL (Fin n) F) ▸ Subgroup.commutator_le.mpr fun _ _ _ _ ↦
    MonoidHom.mem_ker.mpr ((map_commutatorElement _ _ _).trans
      (commutatorElement_eq_one_iff_commute.mpr (mul_comm _ _)))) ?_
  obtain ⟨u, hu1⟩ := exists_ne (1 : Fˣ)
  have hu_sub : (u : F) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hu1 (Units.ext h)
  have helem : TauCeti.elementarySubgroup (Fin n) F ≤ commutator (GL (Fin n) F) :=
    TauCeti.elementarySubgroup_le_iff.mpr fun i j hij c ↦ by
      let b : F := ((u : F) - 1)⁻¹ * c
      have hcomm : ⁅singleCoordDiagGL i u, transvectionUnit hij b⁆ = transvectionUnit hij c := by
        rw [commutatorElement_def, singleCoordDiagGL_conj_transvectionUnit,
          TauCeti.transvectionUnit_inv, ← TauCeti.transvectionUnit_add]
        exact congrArg (transvectionUnit hij)
          ((by ring : (u : F) * b + -b = ((u : F) - 1) * (((u : F) - 1)⁻¹ * c)).trans
            (mul_inv_cancel_left₀ hu_sub c))
      exact hcomm ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  exact fun _ hg ↦ helem (TauCeti.mem_elementarySubgroup_of_euclideanDomain_of_det_eq_one hg)
/-- Canonical determinant abelianization isomorphism `GLₙ(F)ᵃᵇ ≃* Fˣ` for `n ≥ 1` and `|F| ≥ 3`. -/
def glAbelianizationEquivUnits (n : ℕ) [NeZero n] {F : Type*} [Field F] (hF : Nontrivial Fˣ) :
    Group.Abelianization (GL (Fin n) F) ≃* Fˣ := MonoidHom.toMulEquiv (Group.Abelianization.lift
    GeneralLinearGroup.det) (Group.Abelianization.of.comp (detUnitSection n F))
    (Group.Abelianization.hom_ext _ _ (MonoidHom.ext fun g ↦ QuotientGroup.eq.mpr (by
      rw [commutator_gl_eq_ker_det n hF, MonoidHom.mem_ker, map_mul, map_inv,
        Group.Abelianization.lift_apply_of, det_detUnitSection, inv_mul_cancel])))
    (MonoidHom.ext fun u ↦ det_detUnitSection n F u)
/-- Canonical identification `H₁(G, ℤ) ≃+ Additive (Abelianization G)` for any group `G`. -/
def h1TrivialIntAddEquiv (G : Type) [Group G] : groupHomology (Rep.trivial ℤ G ℤ) 1 ≃+ Additive
    (Group.Abelianization G) := h1TrivialIntAddEquivAux G
/-- Induced additive homomorphism `H₁(H, ℤ) →+ H₁(G, ℤ)` along `f : H →* G`. -/
def h1TrivialIntMap {H G : Type} [Group H] [Group G] (f : H →* G) : groupHomology (Rep.trivial ℤ H
    ℤ) 1 →+ groupHomology (Rep.trivial ℤ G ℤ) 1 := (groupHomology.map f
    (Rep.isIntertwiningMap_trivial (R := ℤ) ℤ f).toRes 1).hom.toAddMonoidHom
/-- `h1TrivialIntAddEquiv` intertwines `h1TrivialIntMap` with `Abelianization.map`. -/
@[scoped simp] theorem h1TrivialIntAddEquiv_map {H G : Type} [Group H] [Group G] (f : H →* G) (y :
    groupHomology (Rep.trivial ℤ H ℤ) 1) : h1TrivialIntAddEquiv G (h1TrivialIntMap f y) =
    (Group.Abelianization.map f).toAdditive (h1TrivialIntAddEquiv H y) :=
      h1TrivialIntAddEquivAux_map f y
/-- Determinant isomorphism `H₁(GLₙ(F), ℤ) ≃+ Additive Fˣ` for `n ≥ 1` when `Nontrivial Fˣ`. -/
def glH1DetAddEquiv (n : ℕ) [NeZero n] {F : Type} [Field F] (hF : Nontrivial Fˣ) : groupHomology
    (Rep.trivial ℤ (GL (Fin n) F) ℤ) 1 ≃+ Additive Fˣ := (h1TrivialIntAddEquiv (GL (Fin n)
    F)).trans (glAbelianizationEquivUnits n hF).toAdditive
/-- Suslin degree-`1` homology stability `H₁(GLₙ(F), ℤ) ≃+ H₁(GLₙ₊₁(F), ℤ)` (`n ≥ 1`). -/
def suslinH1StabilityAddEquiv (n : ℕ) [NeZero n] {F : Type} [Field F] (hF : Nontrivial Fˣ) :
    groupHomology (Rep.trivial ℤ (GL (Fin n) F) ℤ) 1 ≃+ groupHomology (Rep.trivial ℤ (GL (Fin (n +
    1)) F) ℤ) 1 :=
  AddEquiv.ofBijective (h1TrivialIntMap (glStabilize n F)) (by
    have hcomp : ∀ y, glH1DetAddEquiv (n + 1) hF (h1TrivialIntMap (glStabilize n F) y) =
        glH1DetAddEquiv n hF y := fun y ↦ by
      simp only [glH1DetAddEquiv, AddEquiv.trans_apply, h1TrivialIntAddEquiv_map]
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective _ (h1TrivialIntAddEquiv _ y).toMul
      rw [show h1TrivialIntAddEquiv _ y = Additive.ofMul (Group.Abelianization.of g) from
        Additive.toMul.injective hg.symm]
      change Additive.ofMul (glAbelianizationEquivUnits (n + 1) hF
          (Group.Abelianization.map (glStabilize n F) (Group.Abelianization.of g))) =
        Additive.ofMul (glAbelianizationEquivUnits n hF (Group.Abelianization.of g))
      rw [Group.Abelianization.map_of]
      exact congrArg Additive.ofMul (det_glStabilize g)
    refine ⟨fun a b hab ↦ (glH1DetAddEquiv n hF).injective ?_, fun z ↦
      ⟨(glH1DetAddEquiv n hF).symm (glH1DetAddEquiv (n + 1) hF z),
        (glH1DetAddEquiv (n + 1) hF).injective ?_⟩⟩
    · rw [← hcomp a, ← hcomp b, hab]
    · rw [hcomp, AddEquiv.apply_symm_apply])
/-- `suslinH1StabilityAddEquiv` acts as `h1TrivialIntMap (glStabilize n F)`. -/
@[scoped simp] theorem suslinH1StabilityAddEquiv_apply (n : ℕ) [NeZero n] {F : Type} [Field F] (hF
    : Nontrivial Fˣ) (y : groupHomology (Rep.trivial ℤ (GL (Fin n) F) ℤ) 1) :
    suslinH1StabilityAddEquiv n hF y = h1TrivialIntMap (glStabilize n F) y := by rfl
/-- **Suslin Degree-`1` Homology Stability over Infinite Fields (`n ≥ 1`)**. -/
def suslinH1StabilityAddEquivOfInfinite (n : ℕ) [NeZero n] (F : Type) [Field F] [Infinite F] :
    groupHomology (Rep.trivial ℤ (GL (Fin n) F) ℤ) 1 ≃+ groupHomology (Rep.trivial ℤ (GL (Fin (n +
    1)) F) ℤ) 1 := suslinH1StabilityAddEquiv n (nontrivial_units_of_infinite F)
/-- Over `𝔽₂ = ZMod 2`, `GL₁(𝔽₂)` has cardinality `1` and `H₁(GL₁(𝔽₂), ℤ)` is subsingleton. -/
theorem subsingleton_h1_gl_one_zmod_two : Nat.card (GL (Fin 1) (ZMod 2)) = 1 ∧ Subsingleton
    (groupHomology (Rep.trivial ℤ (GL (Fin 1) (ZMod 2)) ℤ) 1) := by
  have hsub : Subsingleton (GL (Fin 1) (ZMod 2)) :=
    subsingleton_of_forall_eq 1 fun g ↦ Units.ext (Matrix.ext fun i j ↦ by
      fin_cases i
      fin_cases j
      have hmul : g.val 0 0 * (g⁻¹).val 0 0 = 1 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_one] using congrFun (congrFun g.val_inv 0) 0
      exact (by decide : ∀ a b : ZMod 2, a * b = 1 → a = 1) _ _ hmul)
  have hab : Subsingleton (Additive (Group.Abelianization (GL (Fin 1) (ZMod 2)))) :=
    subsingleton_of_forall_eq 0 fun q ↦ by
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective _ q.toMul
      exact Additive.toMul.injective (hg.symm.trans (hsub.elim g 1 ▸ map_one _))
  exact ⟨@Nat.card_unique _ ⟨1⟩ hsub, @Equiv.subsingleton _ _
    (h1TrivialIntAddEquiv (GL (Fin 1) (ZMod 2))).toEquiv hab⟩
private def f2NonzeroEquivFin3 : {v : Fin 2 → ZMod 2 // v ≠ 0} ≃ Fin 3 where
  toFun v := if v.1 0 = 0 then 1 else if v.1 1 = 0 then 0 else 2
  invFun i := if i = 0 then ⟨![1, 0], by decide⟩ else if i = 1 then ⟨![0, 1], by decide⟩
    else ⟨![1, 1], by decide⟩
  left_inv v := Subtype.ext (by
    simp only [apply_ite Subtype.val]
    exact (by decide : ∀ u : Fin 2 → ZMod 2, u ≠ 0 →
      (if (if u 0 = 0 then (1 : Fin 3) else if u 1 = 0 then 0 else 2) = 0 then
        (![1, 0] : Fin 2 → ZMod 2)
      else if (if u 0 = 0 then (1 : Fin 3) else if u 1 = 0 then 0 else 2) = 1 then ![0, 1]
      else ![1, 1]) = u) v.1 v.2)
  right_inv := by decide
private lemma gl_mulVec_inv_mulVec {n : ℕ} {R : Type*} [CommRing R] (g : GL (Fin n) R)
    (v : Fin n → R) : (g⁻¹).val.mulVec (g.val.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
private def glTwoZModTwoToPerm3 : GL (Fin 2) (ZMod 2) →* Equiv.Perm (Fin 3) where
  toFun g := Equiv.permCongr f2NonzeroEquivFin3
    { toFun := fun v ↦ ⟨g.val.mulVec v.1, fun h0 ↦ v.2 ((gl_mulVec_inv_mulVec g v.1).symm.trans
        ((congrArg (g⁻¹).val.mulVec h0).trans (Matrix.mulVec_zero _)))⟩
      invFun := fun v ↦ ⟨(g⁻¹).val.mulVec v.1, fun h0 ↦ v.2
        ((gl_mulVec_inv_mulVec g⁻¹ v.1).symm.trans
          ((congrArg g.val.mulVec h0).trans (Matrix.mulVec_zero _)))⟩
      left_inv := fun v ↦ Subtype.ext (gl_mulVec_inv_mulVec g v.1)
      right_inv := fun v ↦ Subtype.ext (gl_mulVec_inv_mulVec g⁻¹ v.1) }
  map_one' := Equiv.ext fun _ ↦ by simp [Equiv.permCongr_apply, Matrix.one_mulVec]
  map_mul' _ _ := Equiv.ext fun _ ↦ by simp [Equiv.permCongr_apply, Matrix.mulVec_mulVec]
/-- Canonical permutation isomorphism `GL₂(𝔽₂) ≃* Equiv.Perm (Fin 3)` (`S₃`). -/
def glTwoZModTwoEquivPerm3 : GL (Fin 2) (ZMod 2) ≃* Equiv.Perm (Fin 3) :=
  let hact : ∀ (M : GL (Fin 2) (ZMod 2)) (k : Fin 3),
      (f2NonzeroEquivFin3.symm (glTwoZModTwoToPerm3 M k)).1 =
        M.val.mulVec (f2NonzeroEquivFin3.symm k).1 := fun _ _ ↦
    congrArg Subtype.val (f2NonzeroEquivFin3.symm_apply_apply _)
  let hvec : ∀ k : Fin 3, (f2NonzeroEquivFin3.symm k).1 =
      if k = 0 then ![1, 0] else if k = 1 then ![0, 1] else ![1, 1] := fun k ↦ by
    simp only [f2NonzeroEquivFin3, Equiv.coe_fn_symm_mk, apply_ite Subtype.val]
  let hs_eq : ∀ {a b : Fin 2} (hab : a ≠ b) (τ : Equiv.Perm (Fin 3)),
      (∀ m : Fin 3, (1 + Matrix.single a b (1 : ZMod 2)).mulVec
        (if m = 0 then ![1, 0] else if m = 1 then ![0, 1] else ![1, 1]) =
        if τ m = 0 then ![1, 0] else if τ m = 1 then ![0, 1] else ![1, 1]) →
      glTwoZModTwoToPerm3 (transvectionUnit hab 1) = τ := fun hab τ hdec ↦
    Equiv.ext fun k ↦ f2NonzeroEquivFin3.symm.injective (Subtype.ext (by
      rw [hact _ k, hvec k, hvec (τ k)]
      change (transvectionUnit hab (1 : ZMod 2) : Matrix (Fin 2) (Fin 2) (ZMod 2)).mulVec _ = _
      rw [TauCeti.coe_transvectionUnit_eq_one_add_single]
      exact hdec k))
  MulEquiv.ofBijective glTwoZModTwoToPerm3 ⟨ fun g h hgh ↦ Units.ext (Matrix.ext fun i j ↦ by
      have hv : ∀ k : Fin 3, g.val.mulVec (f2NonzeroEquivFin3.symm k).1 =
          h.val.mulVec (f2NonzeroEquivFin3.symm k).1 := fun k ↦ by rw [← hact g k, ← hact h k, hgh]
      fin_cases j
      · simpa [hvec 0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hv 0) i
      · simpa [hvec 1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hv 1) i),
    fun σ ↦ by
      let s01 := transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (1 : ZMod 2)
      let s10 := transvectionUnit (by decide : (1 : Fin 2) ≠ 0) (1 : ZMod 2)
      have hs01 : glTwoZModTwoToPerm3 s01 = Equiv.swap 1 2 :=
        hs_eq (by decide : (0 : Fin 2) ≠ 1) (Equiv.swap 1 2) (by decide)
      have hs10 : glTwoZModTwoToPerm3 s10 = Equiv.swap 0 2 :=
        hs_eq (by decide : (1 : Fin 2) ≠ 0) (Equiv.swap 0 2) (by decide)
      rcases (by decide : ∀ τ : Equiv.Perm (Fin 3),
          τ = 1 ∨ τ = Equiv.swap 1 2 ∨ τ = Equiv.swap 0 2 ∨ τ = Equiv.swap 1 2 * Equiv.swap 0 2 ∨
            τ = Equiv.swap 0 2 * Equiv.swap 1 2 ∨
            τ = Equiv.swap 1 2 * Equiv.swap 0 2 * Equiv.swap 1 2) σ with
          rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, map_one _⟩
      · exact ⟨s01, hs01⟩
      · exact ⟨s10, hs10⟩
      · exact ⟨s01 * s10, by rw [map_mul, hs01, hs10]⟩
      · exact ⟨s10 * s01, by rw [map_mul, hs10, hs01]⟩
      · exact ⟨s01 * s10 * s01, by rw [map_mul, map_mul, hs01, hs10]⟩⟩
private lemma commutator_perm_fin3_eq_ker_sign : commutator (Equiv.Perm (Fin 3)) =
    Equiv.Perm.sign.ker := by
  refine le_antisymm (commutator_def (Equiv.Perm (Fin 3)) ▸ Subgroup.commutator_le.mpr
    fun _ _ _ _ ↦ MonoidHom.mem_ker.mpr ((map_commutatorElement _ _ _).trans
      (commutatorElement_eq_one_iff_commute.mpr (mul_comm _ _)))) fun σ hσ ↦ ?_
  rcases (by decide : ∀ τ : Equiv.Perm (Fin 3), Equiv.Perm.sign τ = 1 →
      τ = 1 ∨ τ = ⁅Equiv.swap (1 : Fin 3) 2, Equiv.swap 0 2⁆ ∨
        τ = ⁅Equiv.swap (0 : Fin 3) 2, Equiv.swap 1 2⁆) σ hσ with rfl | rfl | rfl
  · exact one_mem _
  · exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  · exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
private lemma map_commutator_glTwoZModTwo : (commutator (GL (Fin 2) (ZMod 2))).map
    glTwoZModTwoEquivPerm3.toMonoidHom = commutator (Equiv.Perm (Fin 3)) := by
  rw [commutator_def, commutator_def, Subgroup.map_commutator,
    Subgroup.map_top_of_surjective glTwoZModTwoEquivPerm3.toMonoidHom
      glTwoZModTwoEquivPerm3.surjective]
/-- `GL₂(𝔽₂)` has exact cardinality `6`. -/
theorem natCard_gl_two_zmod_two : Nat.card (GL (Fin 2) (ZMod 2)) = 6 :=
  (Nat.card_congr glTwoZModTwoEquivPerm3.toEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))
/-- The commutator subgroup `[GL₂(𝔽₂), GL₂(𝔽₂)]` has cardinality `3` (index `2` in `SL₂(𝔽₂)`). -/
theorem natCard_commutator_gl_two_zmod_two : Nat.card (commutator (GL (Fin 2) (ZMod 2))) = 3 := by
  have heq := Subgroup.equivMapOfInjective (commutator (GL (Fin 2) (ZMod 2)))
    glTwoZModTwoEquivPerm3.toMonoidHom glTwoZModTwoEquivPerm3.injective
  rw [Nat.card_congr heq.toEquiv, map_commutator_glTwoZModTwo, commutator_perm_fin3_eq_ker_sign,
    Nat.card_eq_fintype_card]
  decide
/-- Explicit nontrivial first homology isomorphism `H₁(GL₂(𝔽₂), ℤ) ≃+ ZMod 2`. -/
def glTwoZModTwoH1AddEquiv : groupHomology (Rep.trivial ℤ (GL (Fin 2) (ZMod 2)) ℤ) 1 ≃+ ZMod 2 :=
  let sgnHom : GL (Fin 2) (ZMod 2) →* ℤˣ := Equiv.Perm.sign.comp glTwoZModTwoEquivPerm3.toMonoidHom
  have hcomm_ker : commutator (GL (Fin 2) (ZMod 2)) = sgnHom.ker := Subgroup.ext fun g ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker,
      ← commutator_perm_fin3_eq_ker_sign, ← map_commutator_glTwoZModTwo]
    exact ⟨fun hg ↦ ⟨g, hg, rfl⟩, fun ⟨h, hh, hEq⟩ ↦ glTwoZModTwoEquivPerm3.injective hEq ▸ hh⟩
  let abEquiv : Group.Abelianization (GL (Fin 2) (ZMod 2)) ≃* ℤˣ :=
    MulEquiv.ofBijective (Group.Abelianization.lift sgnHom) ⟨ fun q₁ q₂ hq ↦ by
        obtain ⟨g₁, rfl⟩ := QuotientGroup.mk'_surjective _ q₁
        obtain ⟨g₂, rfl⟩ := QuotientGroup.mk'_surjective _ q₂
        have hq' : sgnHom g₁ = sgnHom g₂ := hq
        exact QuotientGroup.eq.mpr
          (by rw [hcomm_ker, MonoidHom.mem_ker, map_mul, map_inv, hq', inv_mul_cancel]),
      fun u ↦ by
        rcases Int.units_eq_one_or u with rfl | rfl
        · exact ⟨1, map_one _⟩
        · refine ⟨Group.Abelianization.of (glTwoZModTwoEquivPerm3.symm (Equiv.swap 0 1)), ?_⟩
          change Equiv.Perm.sign (glTwoZModTwoEquivPerm3 (glTwoZModTwoEquivPerm3.symm _)) = -1
          rw [MulEquiv.apply_symm_apply]
          decide⟩
  (h1TrivialIntAddEquiv (GL (Fin 2) (ZMod 2))).trans
    ((abEquiv.trans TauCeti.intUnitsMulEquivZModTwo).toAdditive.trans
      { toFun := Multiplicative.toAdd, invFun := Multiplicative.ofAdd,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl })
/-- Sharpness at `(1 → 2, 𝔽₂)`: `H₁(GL₁(𝔽₂), ℤ) →+ H₁(GL₂(𝔽₂), ℤ)` is not surjective. -/
theorem not_surjective_h1Map_glStabilize_one_zmod_two : ¬ Function.Surjective (h1TrivialIntMap
    (glStabilize 1 (ZMod 2))) := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj (glTwoZModTwoH1AddEquiv.symm 1)
  rw [subsingleton_h1_gl_one_zmod_two.2.elim x 0, map_zero] at hx
  exact zero_ne_one (by simpa using congrArg glTwoZModTwoH1AddEquiv hx : (0 : ZMod 2) = 1)
end DegreeOneSuslinStability
/-! ### 4. Unstable `K₂`, Dedekind `S`-Integer Localization, and Steinberg's Schur Multiplier -/
section UnstableK2DedekindAndHopf
/-- Unstable `K₂` subgroup `ker(Stₙ(R) →* GLₙ(R)) ≤ Stₙ(R)`. -/
def unstableK2Subgroup (n : ℕ) (R : Type*) [Ring R] : Subgroup (UnstableSteinbergGroup n R) :=
    (unstableToGL n R).ker
/-- Carrier of the unstable `K₂` group `K_{2,n}(R) := ker(Stₙ(R) →* GLₙ(R))`. -/
abbrev UnstableK2 (n : ℕ) (R : Type*) [Ring R] : Type _ := ↥(unstableK2Subgroup n R)
/-- Stabilization homomorphism `K_{2,m}(R) →* K_{2,n}(R)` for `m ≤ n`. -/
def unstableK2Stabilize {m n : ℕ} (R : Type*) [Ring R] (h : m ≤ n) :
    UnstableK2 m R →* UnstableK2 n R where
  toFun x := ⟨UnstableSteinbergGroup.stabilize h x.1, by
    change unstableToGL n R (UnstableSteinbergGroup.stabilize h x.1) = 1
    rw [← (stabilizeGL_unstableToGL h x.1).2.1, MonoidHom.mem_ker.mp x.2, map_one]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.1 b.1)
/-- Canonical stabilization homomorphism `K_{2,n}(R) →* K₂(R)` into `AlgebraicK2 R`. -/
def unstableK2ToStable (n : ℕ) (R : Type*) [Ring R] : UnstableK2 n R →* AlgebraicK2 R where
  toFun x := ⟨SteinbergGroup.ofUnstable R n x.1, by
    rw [MonoidHom.mem_ker, ← (stabilizeGL_unstableToGL (le_refl n) x.1).2.2,
      MonoidHom.mem_ker.mp x.2, map_one]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.1 b.1)
/-- `unstableK2ToStable` commutes with `unstableK2Stabilize`. -/
@[scoped simp] theorem unstableK2ToStable_stabilize {m n : ℕ} {R : Type*} [Ring R] (h : m ≤ n) (x :
    UnstableK2 m R) : unstableK2ToStable n R (unstableK2Stabilize R h x) = unstableK2ToStable m R x
    := Subtype.ext (SteinbergGroup.ofUnstable_stabilize h x.1)
/-- Colimit exhaustion of `K₂(R)`: every element lifts to `UnstableK2 n R` at finite rank `n`. -/
theorem exists_unstableK2ToStable_eq {R : Type*} [Ring R] (z : AlgebraicK2 R) : ∃ (n : ℕ) (x :
    UnstableK2 n R), unstableK2ToStable n R x = z := by
  obtain ⟨q, hq⟩ := (SteinbergGroup.directLimitEquiv R).surjective z.1
  obtain ⟨⟨n, y⟩, rfl⟩ := Quotient.exists_rep q
  rw [SteinbergGroup.directLimitEquiv_mk] at hq
  refine ⟨n, ⟨y, ?_⟩, Subtype.ext hq⟩
  rw [unstableK2Subgroup, MonoidHom.mem_ker]
  apply TauCeti.StableGeneralLinearGroup.of_injective n
  rw [map_one, (stabilizeGL_unstableToGL (le_refl n) y).2.2, hq, MonoidHom.mem_ker.mp z.2]
/-- Covariant functoriality `K_{2,n}(f) : K_{2,n}(R) →* K_{2,n}(S)` along `f : R →+* S`. -/
def unstableK2Map (n : ℕ) {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    UnstableK2 n R →* UnstableK2 n S where
  toFun x := ⟨IndexedSteinbergGroup.mapNonUnital f.toNonUnitalRingHom x.1, by
    have hcomm : (unstableToGL n S).comp
        (IndexedSteinbergGroup.mapNonUnital f.toNonUnitalRingHom) =
        (Units.map (f.mapMatrix (m := Fin n)).toMonoidHom).comp (unstableToGL n R) := by
      ext i j hij r p q
      simp [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.one_apply, Matrix.single_apply]
      rfl
    change (unstableToGL n S).comp
      (IndexedSteinbergGroup.mapNonUnital f.toNonUnitalRingHom) x.1 = 1
    rw [hcomm, MonoidHom.comp_apply, MonoidHom.mem_ker.mp x.2, map_one]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.1 b.1)
/-- `unstableK2ToStable` intertwines `unstableK2Map` with `AlgebraicK2.map`. -/
theorem algebraicK2Map_unstableK2ToStable (n : ℕ) {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x
    : UnstableK2 n R) : AlgebraicK2.map f (unstableK2ToStable n R x) = unstableK2ToStable n S
    (unstableK2Map n f x) :=
  Subtype.ext ((AlgebraicK2.subtype_map f _).trans (DFunLike.congr_fun
    (IndexedSteinbergGroup.hom_ext
      (f := (SteinbergGroup.map f).comp (SteinbergGroup.ofUnstable R n))
      (g := (SteinbergGroup.ofUnstable S n).comp
        (IndexedSteinbergGroup.mapNonUnital f.toNonUnitalRingHom))
      fun _ _ ↦ by
        simp only [MonoidHom.comp_apply, SteinbergGroup.ofUnstable_gen, SteinbergGroup.map_gen,
          IndexedSteinbergGroup.mapNonUnital_gen]
        rfl) x.1))
/-- Canonical localization homomorphism `K_{2,n}(R) →* K_{2,n}(Localization M)`. -/
def unstableK2LocalizationMap (n : ℕ) {R : Type*} [CommRing R] (M : Submonoid R) : UnstableK2 n R
    →* UnstableK2 n (Localization M) := unstableK2Map n (algebraMap R (Localization M))
/-- Canonical stable `K₂` localization homomorphism `K₂(R) →* K₂(Localization M)`. -/
def algebraicK2LocalizationMap {R : Type*} [CommRing R] (M : Submonoid R) : AlgebraicK2 R →*
    AlgebraicK2 (Localization M) := AlgebraicK2.map (algebraMap R (Localization M))
/-- Localizing a Dedekind domain at `M ≤ R⁰` preserves `IsDedekindDomain` and `K₂` stabilization. -/
theorem isDedekindDomain_of_localization (R : Type*) [CommRing R] [IsDedekindDomain R] {M :
    Submonoid R} (hM : M ≤ R⁰) (S : Type*) [CommRing S] [IsDomain S] [Algebra R S] [IsLocalization
    M S] (n : ℕ) (x : UnstableK2 n R) : IsDedekindDomain S ∧ AlgebraicK2.map (algebraMap R S)
    (unstableK2ToStable n R x) = unstableK2ToStable n S (unstableK2Map n (algebraMap R S) x) ∧
    algebraicK2LocalizationMap M (unstableK2ToStable n R x) =
      unstableK2ToStable n (Localization M) (unstableK2LocalizationMap n M x) :=
  ⟨IsLocalization.isDedekindDomain R hM S, algebraicK2Map_unstableK2ToStable n (algebraMap R S) x,
    algebraicK2Map_unstableK2ToStable n (algebraMap R (Localization M)) x⟩
/-- Canonical inclusion ring homomorphism `S₁.integer K →+* S₂.integer K` for `S₁ ⊆ S₂`. -/
def sIntegerInclusionHom {R : Type*} [CommRing R] [IsDedekindDomain R] {S₁ S₂ : Set
    (IsDedekindDomain.HeightOneSpectrum R)} (K : Type*) [Field K] [Algebra R K] [IsFractionRing R
    K] (hS : S₁ ⊆ S₂) : S₁.integer K →+* S₂.integer K := Subring.inclusion fun _ hx v hv ↦ hx v fun
    hv1 ↦ hv (hS hv1)
/-- Induced unstable `K_{2,n}` homomorphism along `S₁.integer K →+* S₂.integer K` (`S₁ ⊆ S₂`). -/
def unstableK2SIntegerMap (n : ℕ) {R : Type*} [CommRing R] [IsDedekindDomain R] {S₁ S₂ : Set
    (IsDedekindDomain.HeightOneSpectrum R)} (K : Type*) [Field K] [Algebra R K] [IsFractionRing R
    K] (hS : S₁ ⊆ S₂) : UnstableK2 n (S₁.integer K) →* UnstableK2 n (S₂.integer K) := unstableK2Map
    n (sIntegerInclusionHom K hS)
/-- Induced stable `K₂` homomorphism `K₂(𝒪_{K,S₁}) →* K₂(𝒪_{K,S₂})` for `S₁ ⊆ S₂`. -/
def algebraicK2SIntegerMap {R : Type*} [CommRing R] [IsDedekindDomain R] {S₁ S₂ : Set
    (IsDedekindDomain.HeightOneSpectrum R)} (K : Type*) [Field K] [Algebra R K] [IsFractionRing R
    K] (hS : S₁ ⊆ S₂) : AlgebraicK2 (S₁.integer K) →* AlgebraicK2 (S₂.integer K) := AlgebraicK2.map
    (sIntegerInclusionHom K hS)
/-- Transitivity of `algebraicK2SIntegerMap` along `S₁ ⊆ S₂ ⊆ S₃`. -/
@[scoped simp] theorem algebraicK2SIntegerMap_comp {R : Type*} [CommRing R] [IsDedekindDomain R]
    {S₁ S₂ S₃ : Set (IsDedekindDomain.HeightOneSpectrum R)} (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (h₁₂ : S₁ ⊆ S₂) (h₂₃ : S₂ ⊆ S₃) : (algebraicK2SIntegerMap K h₂₃).comp
    (algebraicK2SIntegerMap K h₁₂) = algebraicK2SIntegerMap K (h₁₂.trans h₂₃) :=
  (AlgebraicK2.map_comp _ _).symm.trans (congrArg AlgebraicK2.map (RingHom.ext fun _ ↦ rfl))
/-- Number-field specialization `K₂(𝓞 K) →* K₂(S.integer K)` for `[NumberField K]`. -/
def numberFieldRingOfIntegersToSIntegerK2 (K : Type*) [Field K] [NumberField K] (S : Set
    (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) : AlgebraicK2 (𝓞 K) →* AlgebraicK2 (S.integer K) :=
    AlgebraicK2.map (algebraMap (𝓞 K) (S.integer K))
/-- Composing `numberFieldRingOfIntegersToSIntegerK2 K S` into `K₂(K)` agrees with `algebraMap`. -/
theorem map_val_numberFieldRingOfIntegersToSIntegerK2 (K : Type*) [Field K] [NumberField K] (S :
    Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) : (AlgebraicK2.map (S.integer K).val).comp
    (numberFieldRingOfIntegersToSIntegerK2 K S) = AlgebraicK2.map (algebraMap (𝓞 K) K) :=
  (AlgebraicK2.map_comp _ _).symm.trans (congrArg AlgebraicK2.map (RingHom.ext fun _ ↦ rfl))
/-- Over any Euclidean domain `R`, `SLₙ(R) = Eₙ(R)` for every `n : ℕ`. -/
theorem slElementarySubgroup_eq_top_of_euclideanDomain (n : ℕ) (R : Type*) [EuclideanDomain R] :
    slElementarySubgroup n R = ⊤ := (Subgroup.eq_top_iff' _).mpr fun s ↦
  mem_slElementarySubgroup_iff_toGL.mpr
    (TauCeti.mem_elementarySubgroup_of_euclideanDomain_of_det_eq_one
      (SpecialLinearGroup.coeToGL_det s))
/-- Over any Euclidean domain `R`, `unstableToSL n R : Stₙ(R) →* SLₙ(R)` is surjective. -/
theorem unstableToSL_surjective_of_euclideanDomain (n : ℕ) (R : Type*) [EuclideanDomain R] :
    Function.Surjective (unstableToSL n R) := MonoidHom.range_eq_top.mp ((range_unstableToSL n
    R).2.trans (slElementarySubgroup_eq_top_of_euclideanDomain n R))
/-- Over any local commutative ring `R`, `SLₙ(R) = Eₙ(R)` and `unstableToSL n R` is surjective. -/
theorem slElementarySubgroup_eq_top_of_isLocalRing (n : ℕ) (R : Type*) [CommRing R] [IsLocalRing R]
    : slElementarySubgroup n R = ⊤ ∧ Function.Surjective (unstableToSL n R) :=
  let htop : slElementarySubgroup n R = ⊤ := (Subgroup.eq_top_iff' _).mpr fun s ↦
    mem_slElementarySubgroup_iff_toGL.mpr
      (TauCeti.mem_elementarySubgroup_of_isLocalRing_of_det_eq_one
        (SpecialLinearGroup.coeToGL_det s))
  ⟨htop, MonoidHom.range_eq_top.mp ((range_unstableToSL n R).2.trans htop)⟩
section CentralExtension
private lemma comm_mul_center {E : Type*} [Group E] {x y z₁ z₂ : E} (hz₁ : z₁ ∈ Subgroup.center E)
    (hz₂ : z₂ ∈ Subgroup.center E) : ⁅x * z₁, y * z₂⁆ = ⁅x, y⁆ := by
  have hr : ∀ a b z : E, z ∈ Subgroup.center E → ⁅a, b * z⁆ = ⁅a, b⁆ := fun a b z hz ↦ by
    have hza : z * a⁻¹ = a⁻¹ * z := (Subgroup.mem_center_iff.mp hz a⁻¹).symm
    calc ⁅a, b * z⁆ = a * b * (z * a⁻¹) * (z⁻¹ * b⁻¹) := by
          rw [commutatorElement_def]
          group
      _ = a * b * (a⁻¹ * z) * (z⁻¹ * b⁻¹) := by rw [hza]
      _ = ⁅a, b⁆ := by
          rw [commutatorElement_def]
          group
  have hl : ∀ a b z : E, z ∈ Subgroup.center E → ⁅a * z, b⁆ = ⁅a, b⁆ := fun a b z hz ↦
    inv_injective (by rw [commutatorElement_inv, hr b a z hz, ← commutatorElement_inv])
  exact (hr (x * z₁) y z₂ hz₂).trans (hl x y z₁ hz₁)
private lemma comm_eq_of_proj_eq {E G : Type*} [Group E] [Group G] {π : E →* G} (hker : π.ker ≤
    Subgroup.center E) {a a' b b' : E} (ha : π a = π a') (hb : π b = π b') : ⁅a, b⁆ = ⁅a', b'⁆ :=
    by
  have hz₁ : a'⁻¹ * a ∈ Subgroup.center E :=
    hker (by rw [MonoidHom.mem_ker, map_mul, map_inv, ha, inv_mul_cancel])
  have hz₂ : b'⁻¹ * b ∈ Subgroup.center E :=
    hker (by rw [MonoidHom.mem_ker, map_mul, map_inv, hb, inv_mul_cancel])
  rw [show a = a' * (a'⁻¹ * a) by group, show b = b' * (b'⁻¹ * b) by group, comm_mul_center hz₁ hz₂]
private lemma exists_ne4 {I : Type*} (emb5 : Fin 5 ↪ I) (a b c d : I) : ∃ e : I, e ≠ a ∧ e ≠ b ∧ e
    ≠ c ∧ e ≠ d := by
  classical
  have hcard : ({a, b, c, d} : Finset I).card < (Finset.univ.map emb5).card := by
    have hle : ({a, b, c, d} : Finset I).card ≤ 4 := (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)))
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨e, -, he⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  exact ⟨e, fun h ↦ he (by simp [h]), fun h ↦ he (by simp [h]), fun h ↦ he (by simp [h]),
    fun h ↦ he (by simp [h])⟩
private lemma conj_eq_comm_mul {E : Type*} [Group E] (x y : E) : x * y * x⁻¹ = ⁅x, y⁆ * y :=
  (by group : x * y * x⁻¹ = x * y * x⁻¹ * y⁻¹ * y).trans
    (congrArg (· * y) (commutatorElement_def x y).symm)
private lemma conj_comm_elem {E : Type*} [Group E] (x y z : E) : x * ⁅y, z⁆ * x⁻¹ = ⁅x * y * x⁻¹, x
    * z * x⁻¹⁆ := by
  simp only [commutatorElement_def]
  group
private lemma comm_mul_right_elem {E : Type*} [Group E] (x y z : E) : ⁅x, y * z⁆ = ⁅x, y⁆ * (y *
    ⁅x, z⁆ * y⁻¹) := by
  simp only [commutatorElement_def]
  group
private lemma commute_lifts_of_nonchain {I R E : Type*} [Ring R] [Group E] (emb5 : Fin 5 ↪ I) {π :
    E →* IndexedSteinbergGroup I R} (hπ : Function.Surjective π) (hker : π.ker ≤ Subgroup.center E)
    {a b c d : I} (hab : a ≠ b) (hcd : c ≠ d) (hbc : b ≠ c) (had : a ≠ d) {r s : R} {u v : E} (hu :
    π u = IndexedSteinbergGroup.gen hab r) (hv : π v = IndexedSteinbergGroup.gen hcd s) : Commute u
    v := by
  obtain ⟨e, hea, heb, hec, hed⟩ := exists_ne4 emb5 a b c d
  let y : E := (hπ (IndexedSteinbergGroup.gen hec.symm s)).choose
  let z : E := (hπ (IndexedSteinbergGroup.gen hed 1)).choose
  have hy : π y = IndexedSteinbergGroup.gen hec.symm s := (hπ _).choose_spec
  have hz : π z = IndexedSteinbergGroup.gen hed 1 := (hπ _).choose_spec
  have huy : ⁅u, y⁆ ∈ Subgroup.center E := hker (by
    rw [MonoidHom.mem_ker, map_commutatorElement, hu, hy,
      IndexedSteinbergGroup.commutatorElement_gen_of_ne hab hec.symm hbc hea.symm])
  have huz : ⁅u, z⁆ ∈ Subgroup.center E := hker (by
    rw [MonoidHom.mem_ker, map_commutatorElement, hu, hz,
      IndexedSteinbergGroup.commutatorElement_gen_of_ne hab hed heb.symm had])
  have hcomm_yz : Commute u ⁅y, z⁆ := eq_mul_of_mul_inv_eq (by
    rw [conj_comm_elem, (conj_eq_comm_mul u y).trans (Subgroup.mem_center_iff.mp huy y).symm,
      (conj_eq_comm_mul u z).trans (Subgroup.mem_center_iff.mp huz z).symm,
      comm_mul_center huy huz])
  have hv_yz : ⁅y, z⁆⁻¹ * v ∈ Subgroup.center E := hker (by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_commutatorElement, hy, hz, hv,
      IndexedSteinbergGroup.commutatorElement_gen hec.symm hed hcd, mul_one, inv_mul_cancel])
  rw [show v = ⁅y, z⁆ * (⁅y, z⁆⁻¹ * v) by group]
  exact hcomm_yz.mul_right (Subgroup.mem_center_iff.mp hv_yz u)
private lemma chevalley_group_calc {E : Type*} [Group E] {a b c : E} (hac : Commute a c) (hbd :
    Commute b ⁅b, c⁆) (hdw : Commute ⁅b, c⁆ ⁅a, ⁅b, c⁆⁆) (hbw : Commute b ⁅a, ⁅b, c⁆⁆) (hXw :
    Commute ⁅a, b⁆ ⁅a, ⁅b, c⁆⁆) : ⁅⁅a, b⁆, c⁆ = ⁅a, ⁅b, c⁆⁆ := by
  let d : E := ⁅b, c⁆
  let w : E := ⁅a, d⁆
  let X : E := ⁅a, b⁆
  have hcb : c * b * c⁻¹ = b * d⁻¹ :=
    ((conj_eq_comm_mul c b).trans (congrArg (· * b) (commutatorElement_inv b c).symm)).trans
      hbd.inv_right.symm.eq
  have had_inv : ⁅a, d⁻¹⁆ = w⁻¹ := by
    have had : a * d * a⁻¹ = d * w := (conj_eq_comm_mul a d).trans hdw.symm.eq
    have had' : a * d⁻¹ * a⁻¹ = w⁻¹ * d⁻¹ := (show a * d⁻¹ * a⁻¹ = (a * d * a⁻¹)⁻¹ by group).trans
        ((congrArg Inv.inv had).trans (mul_inv_rev d w))
    rw [show ⁅a, d⁻¹⁆ = (a * d⁻¹ * a⁻¹) * d by rw [commutatorElement_def, inv_inv], had']
    group
  have hcX : c * X * c⁻¹ = w⁻¹ * X := by
    rw [conj_comm_elem c a b, mul_inv_eq_of_eq_mul hac.symm.eq, hcb, comm_mul_right_elem a b d⁻¹,
      had_inv, mul_inv_eq_of_eq_mul hbw.inv_right.eq]
    exact hXw.inv_right.eq
  change ⁅X, c⁆ = w
  calc ⁅X, c⁆ = X * (c * X * c⁻¹)⁻¹ := by
        rw [commutatorElement_def]
        group
    _ = X * (w⁻¹ * X)⁻¹ := by rw [hcX]
    _ = w := by group
private def candGenLiftCore {I R E : Type*} [Ring R] [Group E] (emb5 : Fin 5 ↪ I) (π : E →*
    IndexedSteinbergGroup I R) (hπ : Function.Surjective π) (i k : I) (r : R) : E := ⁅(hπ
    (IndexedSteinbergGroup.gen (exists_ne4 emb5 i k i k).choose_spec.1.symm 1)).choose, (hπ
    (IndexedSteinbergGroup.gen (exists_ne4 emb5 i k i k).choose_spec.2.1 r)).choose⁆
private lemma proj_candGenLift {I R E : Type*} [Ring R] [Group E] (emb5 : Fin 5 ↪ I) (π : E →*
    IndexedSteinbergGroup I R) (hπ : Function.Surjective π) {i k : I} (hik : i ≠ k) (r : R) : π
    (candGenLiftCore emb5 π hπ i k r) = IndexedSteinbergGroup.gen hik r := by
  dsimp only [candGenLiftCore]
  rw [map_commutatorElement, (hπ _).choose_spec, (hπ _).choose_spec,
    IndexedSteinbergGroup.commutatorElement_gen _ _ hik, one_mul]
private lemma candGenLift_add {I R E : Type*} [Ring R] [Group E] (emb5 : Fin 5 ↪ I) (π : E →*
    IndexedSteinbergGroup I R) (hπ : Function.Surjective π) (hker : π.ker ≤ Subgroup.center E) {i k
    : I} (hik : i ≠ k) (r s : R) : candGenLiftCore emb5 π hπ i k r * candGenLiftCore emb5 π hπ i k
    s = candGenLiftCore emb5 π hπ i k (r + s) := by
  let hmid_l : i ≠ (exists_ne4 emb5 i k i k).choose := (exists_ne4 emb5 i k i k).choose_spec.1.symm
  let hmid_r : (exists_ne4 emb5 i k i k).choose ≠ k := (exists_ne4 emb5 i k i k).choose_spec.2.1
  let u : E := (hπ (IndexedSteinbergGroup.gen hmid_l 1)).choose
  let v₁ : E := (hπ (IndexedSteinbergGroup.gen hmid_r r)).choose
  let v₂ : E := (hπ (IndexedSteinbergGroup.gen hmid_r s)).choose
  have hu : π u = IndexedSteinbergGroup.gen hmid_l 1 := (hπ _).choose_spec
  have hv₁ : π v₁ = IndexedSteinbergGroup.gen hmid_r r := (hπ _).choose_spec
  have hv₁₂ : π (v₁ * v₂) = IndexedSteinbergGroup.gen hmid_r (r + s) := by
    rw [map_mul, hv₁, (hπ _).choose_spec, IndexedSteinbergGroup.gen_mul_gen]
  have huv₂ : π ⁅u, v₂⁆ = IndexedSteinbergGroup.gen hik s := by
    rw [map_commutatorElement, hu, (hπ _).choose_spec,
      IndexedSteinbergGroup.commutatorElement_gen _ _ hik, one_mul]
  have hcomm := commute_lifts_of_nonchain emb5 hπ hker hmid_r hik hik.symm hmid_r hv₁ huv₂
  have hexp : ⁅u, v₁ * v₂⁆ = ⁅u, v₁⁆ * ⁅u, v₂⁆ :=
    (comm_mul_right_elem u v₁ v₂).trans (congrArg (⁅u, v₁⁆ * ·) (mul_inv_eq_of_eq_mul hcomm.eq))
  have hrhs : candGenLiftCore emb5 π hπ i k (r + s) = ⁅u, v₁ * v₂⁆ :=
    comm_eq_of_proj_eq hker ((hπ _).choose_spec.trans hu.symm)
      ((hπ _).choose_spec.trans hv₁₂.symm)
  exact hexp.symm.trans hrhs.symm
private lemma candGenLift_comm {I R E : Type*} [Ring R] [Group E] (emb5 : Fin 5 ↪ I) (π : E →*
    IndexedSteinbergGroup I R) (hπ : Function.Surjective π) (hker : π.ker ≤ Subgroup.center E) {i j
    k l : I} (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hil : i ≠ l) (r s : R) : Commute
    (candGenLiftCore emb5 π hπ i j r) (candGenLiftCore emb5 π hπ k l s) :=
    commute_lifts_of_nonchain emb5 hπ hker hij hkl hjk hil (proj_candGenLift emb5 π hπ hij r)
    (proj_candGenLift emb5 π hπ hkl s)
private lemma liftComm_step3 {I R E : Type*} [Ring R] [Group E] (emb5 : Fin 5 ↪ I) (π : E →*
    IndexedSteinbergGroup I R) (hπ : Function.Surjective π) (hker : π.ker ≤ Subgroup.center E) {i j
    k l : I} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hil : i ≠ l) (hlj : l ≠ j) (hlk : l ≠ k) (r
    s : R) : ⁅(hπ (IndexedSteinbergGroup.gen hij r)).choose, (hπ (IndexedSteinbergGroup.gen hjk
    s)).choose⁆ = ⁅(hπ (IndexedSteinbergGroup.gen hil 1)).choose, (hπ (IndexedSteinbergGroup.gen
    hlk (r * s))).choose⁆ := by
  let a : E := (hπ (IndexedSteinbergGroup.gen hil 1)).choose
  let b : E := (hπ (IndexedSteinbergGroup.gen hlj r)).choose
  let c : E := (hπ (IndexedSteinbergGroup.gen hjk s)).choose
  have hX : π ⁅a, b⁆ = IndexedSteinbergGroup.gen hij r := by
    rw [map_commutatorElement, (hπ _).choose_spec, (hπ _).choose_spec,
      IndexedSteinbergGroup.commutatorElement_gen hil hlj hij, one_mul]
  have hd : π ⁅b, c⁆ = IndexedSteinbergGroup.gen hlk (r * s) := by
    rw [map_commutatorElement, (hπ _).choose_spec, (hπ _).choose_spec,
      IndexedSteinbergGroup.commutatorElement_gen hlj hjk hlk]
  have hw : π ⁅a, ⁅b, c⁆⁆ = IndexedSteinbergGroup.gen hik (r * s) := by
    rw [map_commutatorElement, (hπ _).choose_spec, hd,
      IndexedSteinbergGroup.commutatorElement_gen hil hlk hik, one_mul]
  have hcalc := chevalley_group_calc
    (commute_lifts_of_nonchain emb5 hπ hker hil hjk hlj hik (hπ _).choose_spec (hπ _).choose_spec)
    (commute_lifts_of_nonchain emb5 hπ hker hlj hlk hlj.symm hlk (hπ _).choose_spec hd)
    (commute_lifts_of_nonchain emb5 hπ hker hlk hik hik.symm hlk hd hw)
    (commute_lifts_of_nonchain emb5 hπ hker hlj hik hij.symm hlk (hπ _).choose_spec hw)
    (commute_lifts_of_nonchain emb5 hπ hker hij hik hij.symm hik hX hw)
  exact (comm_eq_of_proj_eq hker ((hπ _).choose_spec.trans hX.symm) rfl).trans
    (hcalc.trans (comm_eq_of_proj_eq hker rfl (hd.trans (hπ _).choose_spec.symm)))
private lemma candGenLift_chevalley {I R E : Type*} [Ring R] [Group E] (emb5 : Fin 5 ↪ I) (π : E →*
    IndexedSteinbergGroup I R) (hπ : Function.Surjective π) (hker : π.ker ≤ Subgroup.center E) {i j
    k : I} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r s : R) : ⁅candGenLiftCore emb5 π hπ i j r,
    candGenLiftCore emb5 π hπ j k s⁆ = candGenLiftCore emb5 π hπ i k (r * s) := by
  let m := (exists_ne4 emb5 i k i k).choose
  let hmid_l : i ≠ m := (exists_ne4 emb5 i k i k).choose_spec.1.symm
  let hmid_r : m ≠ k := (exists_ne4 emb5 i k i k).choose_spec.2.1
  obtain ⟨l, hli, hlj, hlk, hlm⟩ := exists_ne4 emb5 i j k m
  have h1 := comm_eq_of_proj_eq hker
    ((proj_candGenLift emb5 π hπ hij r).trans (hπ _).choose_spec.symm)
    ((proj_candGenLift emb5 π hπ hjk s).trans (hπ _).choose_spec.symm)
  have h2 := liftComm_step3 emb5 π hπ hker hij hjk hik hli.symm hlj hlk r s
  have h3 := liftComm_step3 emb5 π hπ hker hmid_l hmid_r hik hli.symm hlm hlk 1 (r * s)
  rw [one_mul] at h3
  exact h1.trans (h2.trans h3.symm)
/-- Universal central extension section `IndexedSteinbergGroup I R →* E` when `Fin 5 ↪ I`. -/
def centralExtensionSection {I R E : Type*} [Ring R] [Group E] (emb5 : Fin 5 ↪ I) (π : E →*
    IndexedSteinbergGroup I R) (hπ : Function.Surjective π) (hker : π.ker ≤ Subgroup.center E) :
    IndexedSteinbergGroup I R →* E := IndexedSteinbergGroup.lift (fun {i k} _ r ↦ candGenLiftCore
    emb5 π hπ i k r) (fun hij r s ↦ candGenLift_add emb5 π hπ hker hij r s) (fun hij hkl hjk hil r
    s ↦ candGenLift_comm emb5 π hπ hker hij hkl hjk hil r s) (fun hij hjk hik r s ↦
    candGenLift_chevalley emb5 π hπ hker hij hjk hik r s)
/-- `centralExtensionSection` is a right inverse to `π`, and is the unique homomorphic section. -/
theorem centralExtensionSection_unique {I R E : Type*} [Ring R] [Group E] (emb5 : Fin 5 ↪ I) (π : E
    →* IndexedSteinbergGroup I R) (hπ : Function.Surjective π) (hker : π.ker ≤ Subgroup.center E) :
    π.comp (centralExtensionSection emb5 π hπ hker) = MonoidHom.id (IndexedSteinbergGroup I R) ∧ ∀
    s : IndexedSteinbergGroup I R →* E, π.comp s = MonoidHom.id (IndexedSteinbergGroup I R) → s =
    centralExtensionSection emb5 π hπ hker := by
  let sec := centralExtensionSection emb5 π hπ hker
  have hright : π.comp sec = MonoidHom.id (IndexedSteinbergGroup I R) :=
    IndexedSteinbergGroup.hom_ext fun hij r ↦ by
      change π (centralExtensionSection emb5 π hπ hker (IndexedSteinbergGroup.gen hij r)) = _
      rw [centralExtensionSection, IndexedSteinbergGroup.lift_gen]
      exact proj_candGenLift emb5 π hπ hij r
  refine ⟨hright, fun s hs ↦ IndexedSteinbergGroup.hom_ext fun {i k} hik r ↦ ?_⟩
  obtain ⟨j, hji, hjk, -, -⟩ := exists_ne4 emb5 i k i k
  let g₁ := IndexedSteinbergGroup.gen hji.symm r
  let g₂ := IndexedSteinbergGroup.gen hjk (1 : R)
  rw [show IndexedSteinbergGroup.gen hik r = ⁅g₁, g₂⁆ by
    rw [IndexedSteinbergGroup.commutatorElement_gen hji.symm hjk hik, mul_one],
    map_commutatorElement, map_commutatorElement]
  exact comm_eq_of_proj_eq hker
    ((DFunLike.congr_fun hs g₁).trans (DFunLike.congr_fun hright g₁).symm)
    ((DFunLike.congr_fun hs g₂).trans (DFunLike.congr_fun hright g₂).symm)
end CentralExtension
/-- **Vanishing of `H₂(St_I(R), ℤ)` (`|I| ≥ 5`, Milnor Theorem 5.10)**. -/
theorem isZero_H2_indexedSteinbergGroup {I R : Type} [Ring R] (emb5 : Fin 5 ↪ I) : Limits.IsZero
    (groupHomology (Rep.trivial ℤ (IndexedSteinbergGroup I R) ℤ) 2) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  let p : FreeGroup (IndexedSteinbergGen I R) →* IndexedSteinbergGroup I R :=
    PresentedGroup.mk (stRelSet I R)
  have hp : Function.Surjective p := QuotientGroup.mk'_surjective _
  refine (groupHomology.hopfFreeAddEquiv p hp).toEquiv.subsingleton_congr.mpr
    (subsingleton_of_forall_eq 0 fun q ↦ ?_)
  obtain ⟨⟨w, hw_ker, hw_comm⟩, rfl⟩ : ∃ x : ↥(p.ker ⊓ commutator _),
      Additive.ofMul (QuotientGroup.mk x) = q := ⟨Quotient.out q.toMul, by simp [QuotientGroup.mk]⟩
  let M : Subgroup (FreeGroup (IndexedSteinbergGen I R)) :=
    ⁅(⊤ : Subgroup (FreeGroup (IndexedSteinbergGen I R))), p.ker⁆
  let qM := QuotientGroup.mk' M
  let π := QuotientGroup.lift M p fun x hx ↦
    MonoidHom.mem_ker.mpr ((groupHomology.mutualCommutator_le_inf_commutator _ p.ker hx).1)
  have hπ : Function.Surjective π := fun x ↦ ⟨qM (hp x).choose, (hp x).choose_spec⟩
  have hker : π.ker ≤ Subgroup.center _ := fun z hz ↦ Subgroup.mem_center_iff.mpr fun y ↦ by
    obtain ⟨r, rfl⟩ := QuotientGroup.mk'_surjective _ z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ y
    exact (commutatorElement_eq_one_iff_commute.mp ((map_commutatorElement qM g r).symm.trans
      ((QuotientGroup.eq_one_iff ⁅g, r⁆).mpr
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (hz : p r = 1))))).eq
  let s := centralExtensionSection emb5 π hπ hker
  have hs_right := (centralExtensionSection_unique emb5 π hπ hker).1
  have heq_on_comm : commutator (FreeGroup (IndexedSteinbergGen I R)) ≤
      MonoidHom.eqLocus (s.comp p) qM :=
    commutator_def (FreeGroup (IndexedSteinbergGen I R)) ▸ Subgroup.commutator_le.mpr
      fun u _ v _ ↦ by
        change s (p ⁅u, v⁆) = qM ⁅u, v⁆
        rw [map_commutatorElement, map_commutatorElement, map_commutatorElement]
        exact comm_eq_of_proj_eq hker (DFunLike.congr_fun hs_right (p u))
          (DFunLike.congr_fun hs_right (p v))
  have hqw : qM w = 1 := by
    rw [← heq_on_comm hw_comm, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hw_ker, map_one]
  have hmk1 : (QuotientGroup.mk (s := M.subgroupOf (p.ker ⊓ commutator _))
      ⟨w, hw_ker, hw_comm⟩) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ((QuotientGroup.eq_one_iff w).mp hqw)
  exact Additive.toMul.injective hmk1
/-- For every `n ≥ 5` and ring `R`, `H₂(Stₙ(R), ℤ) = 0`. -/
theorem isZero_H2_unstableSteinbergGroup {n : ℕ} (R : Type) [Ring R] (hn : 5 ≤ n) : Limits.IsZero
    (groupHomology (Rep.trivial ℤ (UnstableSteinbergGroup n R) ℤ) 2) :=
    isZero_H2_indexedSteinbergGroup ⟨Fin.castLE hn, Fin.castLE_injective hn⟩
/-- For every ring `R`, `H₂(St(R), ℤ) = 0`. -/
theorem isZero_H2_steinbergGroup (R : Type) [Ring R] : Limits.IsZero (groupHomology (Rep.trivial ℤ
    (SteinbergGroup R) ℤ) 2) := isZero_H2_indexedSteinbergGroup ⟨Fin.val, Fin.val_injective⟩
/-- **Unstable Schur Multiplier of `SLₙ(R)` (`n ≥ 5`)** over any Euclidean domain `R`. -/
def h2SpecialLinearAddEquivUnstableK2Quot {n : ℕ} (R : Type) [EuclideanDomain R] (hn : 5 ≤ n) :
    groupHomology (Rep.trivial ℤ (SpecialLinearGroup (Fin n) R) ℤ) 2 ≃+ Additive (UnstableK2 n R ⧸
    ⁅(⊤ : Subgroup (UnstableSteinbergGroup n R)), unstableK2Subgroup n R⁆.subgroupOf
    (unstableK2Subgroup n R)) :=
  let p := unstableToSL n R
  have hker_eq : p.ker = unstableK2Subgroup n R := Subgroup.ext fun x ↦ by
    rw [MonoidHom.mem_ker, unstableK2Subgroup, MonoidHom.mem_ker, ← (range_unstableToSL n R).1 x,
      ← SpecialLinearGroup.toGL_inj, map_one]
  have hperf : commutator (UnstableSteinbergGroup n R) = ⊤ :=
    UnstableSteinbergGroup.commutator_eq_top R (by omega)
  let fwd := (QuotientGroup.mk' (⁅(⊤ : Subgroup (UnstableSteinbergGroup n R)),
      unstableK2Subgroup n R⁆.subgroupOf (unstableK2Subgroup n R))).comp
    { toFun := fun (x : ↥(p.ker ⊓ commutator (UnstableSteinbergGroup n R))) ↦
        ⟨x.1, hker_eq ▸ x.2.1⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  (groupHomology.hopfAddEquiv p (unstableToSL_surjective_of_euclideanDomain n R)
    (isZero_H2_unstableSteinbergGroup R hn)).trans
    (MonoidHom.toMulEquiv
      (QuotientGroup.lift _ fwd fun _ hx ↦ (QuotientGroup.eq_one_iff _).mpr (by
        simpa only [Subgroup.mem_subgroupOf, hker_eq, MonoidHom.coe_mk, OneHom.coe_mk] using hx))
      (QuotientGroup.lift _ ((QuotientGroup.mk' _).comp
          { toFun := fun y ↦ ⟨y.1, hker_eq.symm ▸ y.2, hperf ▸ Subgroup.mem_top y.1⟩,
            map_one' := rfl, map_mul' := fun _ _ ↦ rfl })
        fun _ hy ↦ (QuotientGroup.eq_one_iff _).mpr (by
          simpa only [Subgroup.mem_subgroupOf, hker_eq, MonoidHom.coe_mk, OneHom.coe_mk] using hy))
      (MonoidHom.ext fun q ↦ QuotientGroup.induction_on q fun _ ↦ rfl)
      (MonoidHom.ext fun q ↦ QuotientGroup.induction_on q fun _ ↦ rfl)).toAdditive
/-- **Milnor–Steinberg Schur Multiplier Identification (`H₂(E(R), ℤ) ≃+ Additive K₂(R)`)**. -/
def h2ElementaryAddEquivAlgebraicK2 (R : Type) [Ring R] : groupHomology (Rep.trivial ℤ
    (TauCeti.StableGeneralLinearGroup.elementarySubgroup R) ℤ) 2 ≃+ Additive (AlgebraicK2 R) :=
  let proj : SteinbergGroup R →* TauCeti.StableGeneralLinearGroup.elementarySubgroup R :=
    (SteinbergGroup.toStableGL R).codRestrict
      (TauCeti.StableGeneralLinearGroup.elementarySubgroup R)
      fun x ↦ SteinbergGroup.range_toStableGL R ▸ ⟨x, rfl⟩
  have hproj : Function.Surjective proj := fun ⟨_, hy⟩ ↦
    ⟨(SteinbergGroup.range_toStableGL R ▸ hy).choose,
      Subtype.ext (SteinbergGroup.range_toStableGL R ▸ hy).choose_spec⟩
  have hker_eq : proj.ker = (SteinbergGroup.toStableGL R).ker :=
    Subgroup.ext fun x ↦ by simp [proj, MonoidHom.mem_ker]
  have hmut_bot : ⁅(⊤ : Subgroup (SteinbergGroup R)), proj.ker⁆ = ⊥ :=
    eq_bot_iff.mpr (Subgroup.commutator_le.mpr fun g _ _ hz ↦ Subgroup.mem_bot.mpr
      (commutatorElement_eq_one_iff_commute.mpr (Subgroup.mem_center_iff.mp
        (SteinbergGroup.ker_toStableGL_eq_center R ▸ hker_eq ▸ hz) g)))
  let fwd : ↥(proj.ker ⊓ commutator (SteinbergGroup R)) →* AlgebraicK2 R :=
    { toFun := fun x ↦ ⟨x.1, hker_eq ▸ x.2.1⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  let bwd : AlgebraicK2 R →* ↥(proj.ker ⊓ commutator (SteinbergGroup R)) ⧸
      ⁅(⊤ : Subgroup (SteinbergGroup R)), proj.ker⁆.subgroupOf
        (proj.ker ⊓ commutator (SteinbergGroup R)) :=
    (QuotientGroup.mk' _).comp
      { toFun := fun z ↦ ⟨z.1, hker_eq.symm ▸ z.2,
          SteinbergGroup.commutator_eq_top R ▸ Subgroup.mem_top z.1⟩,
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  (groupHomology.hopfAddEquiv proj hproj (isZero_H2_steinbergGroup R)).trans
    (MonoidHom.toMulEquiv
      (QuotientGroup.lift _ fwd fun _ hx ↦ Subtype.ext (Subgroup.mem_bot.mp (hmut_bot ▸ hx)))
      bwd
      (MonoidHom.ext fun q ↦ QuotientGroup.induction_on q fun _ ↦ rfl)
      (MonoidHom.ext fun _ ↦ rfl)).toAdditive
end UnstableK2DedekindAndHopf
end PaperLib.Algebra.KTheory.SuslinLinearStability
