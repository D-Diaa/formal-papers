/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.KlVerma.SoergelBimodule

/-!
# Graded Left `R`-Modules, Direct-Summand Freeness, and Graded Rank

This file develops the graded left `R`-module (`R := soergelRing F N`) infrastructure used across
Soergel's (2007) support filtration and Hom formula theory:

* `SoergelBimodule.GradedRModule`: `ℤ`-graded left modules over `soergelRing F N`, together with
  graded morphisms (`Hom`), graded equivalences (`Equiv`), shifts (`shift`), direct sums (`prod`),
  and forgetful functors (`ofBimodule`, `homOfBimodule`, `equivOfBimoduleIso`).
* `SoergelBimodule.GradedRModule.IsGradedFree`: graded finite-freeness (existence of a finite
  homogeneous `R`-basis), with closure under shifts, direct sums, graded extensions
  (`IsGradedFree.of_exact_middle`), kernels of surjections onto free modules
  (`IsGradedFree.of_exact_left`), and graded direct summands (`IsGradedFree.of_retract`, proved
  via degree-block diagonalization of the augmented idempotent matrix and unitriangular lifting).
* `SoergelBimodule.GradedRModule.gradedRank`: well-defined graded rank in `LaurentPolynomial ℤ`
  with `gradedRank (R(a)) = T (-a)`, additivity on direct sums and short exact sequences, and
  vanishing characterization.
-/

@[expose] public section

namespace SoergelBimodule

open CategoryTheory RootPairing TauCeti

universe uι uF uM uN

/-! ### Graded Left `R`-Modules, Graded Freeness of Summands, and Graded Rank -/

section GradedRModule

variable (F : Type uF) (N : Type uN) [Field F] [AddCommGroup N] [Module F N]

/-- Augmentation `R = Sym(N) →ₐ[F] F` sending every linear form `ι n` to `0`. -/
noncomputable def soergelAug : soergelRing F N →ₐ[F] F :=
  SymmetricAlgebra.lift (0 : N →ₗ[F] F)

theorem soergelAug_eq_zero_of_pos {k : ℤ} (hk : 0 < k) {r : soergelRing F N}
    (hr : r ∈ soergelGrading F N k) : soergelAug F N r = 0 := by
  by_cases hev : Even k
  · obtain ⟨m, hm⟩ := hev
    have hm0 : 0 < m := by omega
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = (n : ℤ) := Int.eq_ofNat_of_zero_le (by omega)
    have hn : n ≠ 0 := by omega
    have hk' : k = 2 * (n : ℤ) := by omega
    rw [hk', soergelGrading_two_mul, TauCeti.SymmetricAlgebra.homogeneousSubmodule] at hr
    have hle : LinearMap.range (SymmetricAlgebra.ι F N) ≤
        (RingHom.ker (soergelAug F N).toRingHom).restrictScalars F := by
      rintro _ ⟨v, rfl⟩; change soergelAug F N (SymmetricAlgebra.ι F N v) = 0
      simp [soergelAug]
    have hpow : (LinearMap.range (SymmetricAlgebra.ι F N)) ^ n ≤
        (RingHom.ker (soergelAug F N).toRingHom).restrictScalars F := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      induction t with
      | zero => simpa using hle
      | succ t ih =>
        rw [pow_succ]
        refine Submodule.mul_le.mpr fun a ha b hb ↦ ?_
        have hb' : soergelAug F N b = 0 := hle hb
        change soergelAug F N (a * b) = 0; rw [map_mul, hb', mul_zero]
    exact hpow hr
  · rw [soergelGrading_eq_bot_of_not_even F N hev, Submodule.mem_bot] at hr
    rw [hr, map_zero]

theorem algebraMap_soergelAug_of_mem_zero {r : soergelRing F N}
    (hr : r ∈ soergelGrading F N 0) :
    algebraMap F (soergelRing F N) (soergelAug F N r) = r := by
  rw [soergelGrading_zero_eq_range] at hr
  obtain ⟨c, rfl⟩ := hr
  simp [soergelAug]

/-- A `ℤ`-graded left module over `R := soergelRing F N`. -/
structure GradedRModule where
  /-- Underlying carrier type. -/
  carrier : Type (max uF uN)
  [addCommGroup : AddCommGroup carrier]
  [moduleF : Module F carrier]
  [moduleR : Module (soergelRing F N) carrier]
  [isScalarTower : IsScalarTower F (soergelRing F N) carrier]
  /-- Internal `ℤ`-grading over `F`. -/
  grading : TauCeti.InternalGrading F carrier ℤ
  /-- Left `R`-action respects the grading. -/
  [gradedSMul : SetLike.GradedSMul (soergelGrading F N) grading.piece]

attribute [instance] GradedRModule.addCommGroup GradedRModule.moduleF
  GradedRModule.moduleR GradedRModule.isScalarTower GradedRModule.gradedSMul

instance instCoeSortGradedRModule : CoeSort (GradedRModule F N) (Type (max uF uN)) :=
  ⟨GradedRModule.carrier⟩

variable {F N}

namespace GradedRModule

/-- Degree-`k` homogeneous piece of a `GradedRModule F N`. -/
abbrev piece (M : GradedRModule F N) (k : ℤ) : Submodule F M :=
  M.grading.piece k

/-- Degree-`0` morphism of graded left `R`-modules. -/
structure Hom (M₁ M₂ : GradedRModule F N) where
  /-- Underlying `R`-linear map. -/
  toLinearMap : M₁ →ₗ[soergelRing F N] M₂
  /-- Preserves homogeneous pieces. -/
  map_piece' : ∀ {k : ℤ} {x : M₁}, x ∈ M₁.piece k → toLinearMap x ∈ M₂.piece k

instance instFunLikeHom (M₁ M₂ : GradedRModule F N) : FunLike (Hom M₁ M₂) M₁ M₂ where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr 1; exact LinearMap.ext fun x ↦ congrFun h x

instance instLinearMapClassHom (M₁ M₂ : GradedRModule F N) :
    LinearMapClass (Hom M₁ M₂) (soergelRing F N) M₁ M₂ where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

theorem Hom.map_piece {M₁ M₂ : GradedRModule F N} (f : Hom M₁ M₂)
    {k : ℤ} {x : M₁} (hx : x ∈ M₁.piece k) : f x ∈ M₂.piece k := f.map_piece' hx

theorem Hom.isHomogeneous {M₁ M₂ : GradedRModule F N} (f : Hom M₁ M₂) :
    TauCeti.LinearMap.IsHomogeneous (f.toLinearMap.restrictScalars F) M₁.piece M₂.piece 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro k x hx; rw [add_zero]; exact f.map_piece' hx

/-- Degree-`0` isomorphism of graded left `R`-modules. -/
structure Equiv (M₁ M₂ : GradedRModule F N) where
  /-- Underlying `R`-linear equivalence. -/
  toLinearEquiv : M₁ ≃ₗ[soergelRing F N] M₂
  /-- Preserves homogeneous pieces in both directions. -/
  map_piece_iff' : ∀ {k : ℤ} {x : M₁}, toLinearEquiv x ∈ M₂.piece k ↔ x ∈ M₁.piece k

/-- Inverse graded `R`-module equivalence. -/
def Equiv.symm {M₁ M₂ : GradedRModule F N} (e : Equiv M₁ M₂) : Equiv M₂ M₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_piece_iff' {k y} := by
    have h := e.map_piece_iff' (k := k) (x := e.toLinearEquiv.symm y)
    rw [e.toLinearEquiv.apply_symm_apply] at h; exact h.symm

/-- Construct a graded `R`-module equivalence from a bijective graded morphism. -/
noncomputable def equivOfBijective {M₁ M₂ : GradedRModule F N}
    (f : Hom M₁ M₂) (hf : Function.Bijective f) : Equiv M₁ M₂ := by
  let e : M₁ ≃ₗ[soergelRing F N] M₂ := LinearEquiv.ofBijective f.toLinearMap hf
  have hinv : ∀ {k : ℤ} {y : M₂}, y ∈ M₂.piece k → e.symm y ∈ M₁.piece k := by
    intro k y hy; classical
    have hcomp : ∀ d : ℤ, d ≠ k → (DirectSum.decompose M₁.piece (e.symm y) d : M₁) = 0 := by
      intro d hd; apply e.injective; rw [map_zero]
      have hdec := f.isHomogeneous.map_decompose d (e.symm y); rw [add_zero] at hdec
      have hfy : f (e.symm y) = y := e.apply_symm_apply y
      change f (DirectSum.decompose M₁.piece (e.symm y) d : M₁) =
        (DirectSum.decompose M₂.piece (f (e.symm y)) d : M₂) at hdec
      change f (DirectSum.decompose M₁.piece (e.symm y) d : M₁) = 0
      rw [hdec, hfy, DirectSum.decompose_of_mem_ne M₂.piece hy (Ne.symm hd)]
    have heq : e.symm y = (DirectSum.decompose M₁.piece (e.symm y) k : M₁) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose M₁.piece (e.symm y)]
      by_cases hk : k ∈ (DirectSum.decompose M₁.piece (e.symm y)).support
      · exact Finset.sum_eq_single k (fun d _ hdk ↦ hcomp d hdk) (fun h ↦ absurd hk h)
      · rw [Finset.sum_eq_zero fun d hd ↦ hcomp d (fun h ↦ hk (h ▸ hd))]
        have h0 : DirectSum.decompose M₁.piece (e.symm y) k = 0 := by
          by_contra hne; exact hk (DFinsupp.mem_support_iff.mpr hne)
        change (0 : M₁) = (DirectSum.decompose M₁.piece (e.symm y) k : M₁); rw [h0]; rfl
    rw [heq]; exact (DirectSum.decompose M₁.piece (e.symm y) k).2
  exact
    { toLinearEquiv := e
      map_piece_iff' {k x} := ⟨fun hx ↦ by simpa [e.symm_apply_apply] using hinv hx, f.map_piece⟩ }

/-- Shift of a `GradedRModule F N`: `(M.shift n).piece k = M.piece (k + n)`. -/
def shift (M : GradedRModule F N) (n : ℤ) : GradedRModule F N where
  carrier := M.carrier
  addCommGroup := M.addCommGroup
  moduleF := M.moduleF
  moduleR := M.moduleR
  isScalarTower := M.isScalarTower
  grading := M.grading.shift n
  gradedSMul :=
    { smul_mem := fun {p q _ _} hr hx ↦ by
        rw [TauCeti.InternalGrading.shift_piece] at hx ⊢
        rw [vadd_eq_add, add_assoc]; exact M.gradedSMul.smul_mem hr hx }

@[simp] theorem shift_piece (M : GradedRModule F N) (n k : ℤ) :
    (M.shift n).piece k = M.piece (k + n) :=
  TauCeti.InternalGrading.shift_piece M.grading n k

/-- Direct sum of two `GradedRModule F N`. -/
noncomputable def prod (M₁ M₂ : GradedRModule F N) : GradedRModule F N where
  carrier := M₁ × M₂
  grading := M₁.grading.prod M₂.grading
  gradedSMul :=
    { smul_mem := fun {_ _ _ _} hr hx ↦ by
        rw [TauCeti.InternalGrading.prod_piece] at hx ⊢
        exact ⟨M₁.gradedSMul.smul_mem hr hx.1, M₂.gradedSMul.smul_mem hr hx.2⟩ }

section Explicit
variable (F N)

/-- The regular graded left `R`-module `R`. -/
noncomputable def regular : GradedRModule F N where
  carrier := soergelRing F N
  grading := soergelInternalGrading F N
  gradedSMul :=
    { smul_mem := fun {_ _ _ _} hr hx ↦ by
        rw [soergelInternalGrading_piece] at hx ⊢
        exact SetLike.GradedMul.mul_mem (A := soergelGrading F N) hr hx }

end Explicit

/-- View a `GradedRBimodule F N` as a graded left `R`-module via `LeftMod`. -/
def ofBimodule (B : GradedRBimodule F N) : GradedRModule F N where
  carrier := LeftMod B
  addCommGroup := instAddCommGroupLeftMod B
  moduleF := instModuleFLeftMod B
  moduleR := instModuleRLeftMod B
  isScalarTower := instIsScalarTowerLeftMod B
  grading := B.grading
  gradedSMul := instGradedSMulLeftMod B

/-- Forget right action on a bimodule morphism to obtain a graded left `R`-module morphism. -/
def homOfBimodule {B C : GradedRBimodule F N} (f : B ⟶ C) :
    Hom (ofBimodule B) (ofBimodule C) where
  toLinearMap := { toFun := f, map_add' := f.map_add, map_smul' r x := f.map_lsmul r x }
  map_piece' hx := f.map_piece hx

/-- Forget right action on a bimodule isomorphism to obtain a graded left `R`-module equivalence. -/
def equivOfBimoduleIso {B C : GradedRBimodule F N} (e : B ≅ C) :
    Equiv (ofBimodule B) (ofBimodule C) where
  toLinearEquiv :=
    { toFun := e.hom, invFun := e.inv
      map_add' := e.hom.map_add, map_smul' r x := e.hom.map_lsmul r x
      left_inv x := congrArg (fun f : B ⟶ B ↦ f x) e.hom_inv_id
      right_inv y := congrArg (fun f : C ⟶ C ↦ f y) e.inv_hom_id }
  map_piece_iff' {k x} :=
    ⟨fun hx ↦ by
      have h : e.inv (e.hom x) ∈ B.piece k := e.inv.map_piece hx
      rwa [show e.inv (e.hom x) = x from congrArg (fun f : B ⟶ B ↦ f x) e.hom_inv_id] at h,
     fun hx ↦ e.hom.map_piece hx⟩

/-- A `GradedRModule F N` is **graded finite-free** if it admits a finite homogeneous `R`-basis. -/
def IsGradedFree (M : GradedRModule F N) : Prop :=
  ∃ (n : ℕ) (d : Fin n → ℤ) (b : Module.Basis (Fin n) (soergelRing F N) M),
    ∀ i, b i ∈ M.piece (d i)

theorem IsGradedFree.of_equiv {M₁ M₂ : GradedRModule F N} (h : IsGradedFree M₁)
    (e : Equiv M₁ M₂) : IsGradedFree M₂ := by
  obtain ⟨n, d, b, hb⟩ := h
  exact ⟨n, d, b.map e.toLinearEquiv, fun i ↦ by
    simpa [Module.Basis.map_apply] using (e.map_piece_iff').mpr (hb i)⟩

section ExplicitReg
variable (F N)

theorem IsGradedFree.regular : IsGradedFree (regular F N) := by
  refine ⟨1, fun _ ↦ 0, Module.Basis.singleton (Fin 1) (soergelRing F N), fun i ↦ ?_⟩
  change (Module.Basis.singleton (Fin 1) (soergelRing F N)) i ∈ (soergelInternalGrading F N).piece 0
  rw [Module.Basis.singleton_apply, soergelInternalGrading_piece]
  simpa using algebraMap_mem_soergelGrading_zero F N 1

end ExplicitReg

theorem IsGradedFree.shift {M : GradedRModule F N} (h : IsGradedFree M) (a : ℤ) :
    IsGradedFree (M.shift a) := by
  obtain ⟨n, d, b, hb⟩ := h
  exact ⟨n, fun i ↦ d i - a, b, fun i ↦ by rw [shift_piece, sub_add_cancel]; exact hb i⟩

theorem IsGradedFree.prod {M₁ M₂ : GradedRModule F N}
    (h₁ : IsGradedFree M₁) (h₂ : IsGradedFree M₂) : IsGradedFree (M₁.prod M₂) := by
  obtain ⟨n₁, d₁, b₁, hb₁⟩ := h₁; obtain ⟨n₂, d₂, b₂, hb₂⟩ := h₂
  let e : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂) := finSumFinEquiv
  let b := (b₁.prod b₂).reindex e
  refine ⟨n₁ + n₂, Sum.elim d₁ d₂ ∘ e.symm, b, fun i ↦ ?_⟩
  change b i ∈ (M₁.grading.prod M₂.grading).piece _
  rw [TauCeti.InternalGrading.prod_piece]
  simp only [b, Module.Basis.reindex_apply, Function.comp_apply]
  rcases e.symm i with j | j <;> simp [hb₁, hb₂]

private theorem basis_repr_sum_smul {M : GradedRModule F N} {n : ℕ}
    (b : Module.Basis (Fin n) (soergelRing F N) M) (c : Fin n → soergelRing F N) (i : Fin n) :
    b.repr (∑ j : Fin n, c j • b j) i = c i := by
  rw [map_sum, Finset.sum_apply']
  trans ∑ j : Fin n, if j = i then c j else 0
  · refine Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
      split_ifs <;> simp
  · simp

private theorem decompose_finset_sum {M : GradedRModule F N} {α : Type} (s : Finset α) (f : α → M)
    (k : ℤ) :
    (DirectSum.decompose M.piece (∑ a ∈ s, f a) k : M) =
      ∑ a ∈ s, (DirectSum.decompose M.piece (f a) k : M) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- In a graded finite-free module with homogeneous basis `b` of degrees `d`, an element is in
degree `k` iff each coordinate `b.repr x i` is in degree `k - d i`. -/
theorem mem_piece_iff_repr {M : GradedRModule F N} {n : ℕ} {d : Fin n → ℤ}
    (b : Module.Basis (Fin n) (soergelRing F N) M) (hb : ∀ i, b i ∈ M.piece (d i))
    (k : ℤ) (x : M) :
    x ∈ M.piece k ↔ ∀ i, b.repr x i ∈ soergelGrading F N (k - d i) := by
  classical
  constructor
  · intro hx i
    have hcomp : ∀ j p, (DirectSum.decompose (soergelInternalGrading F N).piece (b.repr x j) p :
        soergelRing F N) • b j ∈ M.piece (p + d j) := fun j p ↦ by
      have h := M.gradedSMul.smul_mem (by
        rw [← soergelInternalGrading_piece]
        exact (DirectSum.decompose (soergelInternalGrading F N).piece (b.repr x j) p).2) (hb j)
      rwa [vadd_eq_add] at h
    have hsum : x = ∑ j : Fin n, ∑ p ∈ (DirectSum.decompose (soergelInternalGrading F N).piece
        (b.repr x j)).support,
        (DirectSum.decompose (soergelInternalGrading F N).piece (b.repr x j) p :
          soergelRing F N) • b j := by
      conv_lhs => rw [← b.sum_repr x]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_smul, DirectSum.sum_support_decompose (soergelInternalGrading F N).piece]
    have hdecomp_k : x = ∑ j : Fin n,
        (DirectSum.decompose (soergelInternalGrading F N).piece (b.repr x j) (k - d j) :
          soergelRing F N) • b j := by
      conv_lhs => rw [← DirectSum.decompose_of_mem_same M.piece hx, hsum, decompose_finset_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [decompose_finset_sum]
      by_cases hmem : k - d j ∈ (DirectSum.decompose (soergelInternalGrading F N).piece
          (b.repr x j)).support
      · rw [Finset.sum_eq_single (k - d j)]
        · exact DirectSum.decompose_of_mem_same M.piece (by
            have h := hcomp j (k - d j); rwa [sub_add_cancel] at h)
        · intro p _ hp; exact DirectSum.decompose_of_mem_ne M.piece (hcomp j p) (by omega)
        · intro h; exact absurd hmem h
      · rw [Finset.sum_eq_zero fun p hp ↦ DirectSum.decompose_of_mem_ne M.piece (hcomp j p)
            (fun heq ↦ hmem (by rw [show k - d j = p by omega]; exact hp))]
        have h0 : DirectSum.decompose (soergelInternalGrading F N).piece (b.repr x j)
            (k - d j) = 0 := by by_contra hne; exact hmem (DFinsupp.mem_support_iff.mpr hne)
        rw [h0, ZeroMemClass.coe_zero, zero_smul]
    have hrepr := congrArg (fun y ↦ b.repr y i) hdecomp_k
    rw [basis_repr_sum_smul] at hrepr
    rw [hrepr, ← soergelInternalGrading_piece]
    exact (DirectSum.decompose (soergelInternalGrading F N).piece (b.repr x i) (k - d i)).2
  · intro hr
    rw [← b.sum_repr x]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have h := M.gradedSMul.smul_mem (hr i) (hb i); rwa [vadd_eq_add, sub_add_cancel] at h

theorem IsGradedFree.finrank_piece_eq [FiniteDimensional F N]
    {M : GradedRModule F N} {n : ℕ} {d : Fin n → ℤ}
    (b : Module.Basis (Fin n) (soergelRing F N) M) (hb : ∀ i, b i ∈ M.piece (d i)) (k : ℤ) :
    FiniteDimensional F (M.piece k) ∧
    Module.finrank F (M.piece k) =
      ∑ i : Fin n, Module.finrank F (soergelGrading F N (k - d i)) := by
  let φ : M.piece k ≃ₗ[F] (∀ i : Fin n, soergelGrading F N (k - d i)) :=
    { toFun x i := ⟨b.repr x.1 i, (mem_piece_iff_repr b hb k x.1).mp x.2 i⟩
      invFun f := ⟨∑ i : Fin n, (f i).1 • b i, (mem_piece_iff_repr b hb k _).mpr fun i ↦ by
        rw [basis_repr_sum_smul]; exact (f i).2⟩
      map_add' _ _ := funext fun _ ↦ Subtype.ext (by simp)
      map_smul' c x := funext fun i ↦ Subtype.ext (by
        change b.repr (c • x.1) i = c • b.repr x.1 i
        rw [← algebraMap_smul (soergelRing F N) c x.1, map_smul, Finsupp.smul_apply,
          smul_eq_mul, ← Algebra.smul_def])
      left_inv x := Subtype.ext (b.sum_repr x.1)
      right_inv _ := funext fun _ ↦ Subtype.ext (basis_repr_sum_smul b _ _) }
  have _ : ∀ i : Fin n, FiniteDimensional F (soergelGrading F N (k - d i)) := fun i ↦
    finiteDimensional_soergelGrading F N (k - d i)
  exact ⟨Module.Finite.equiv φ.symm, by rw [φ.finrank_eq, Module.finrank_pi_fintype]⟩

section ExplicitZero
variable (F N)

theorem finrank_soergelGrading_zero :
    Module.finrank F (soergelGrading F N 0) = 1 := by
  rw [soergelGrading_zero_eq_range,
    LinearMap.finrank_range_of_inj (algebraMap F (soergelRing F N)).injective, Module.finrank_self]

end ExplicitZero

/-- Uniqueness of `∑ i, T (d i)` from the `F`-dimensions of homogeneous pieces. -/
theorem sum_T_eq_of_finrank_eq {n₁ n₂ : ℕ}
    {d₁ : Fin n₁ → ℤ} {d₂ : Fin n₂ → ℤ}
    (h : ∀ k : ℤ, ∑ i : Fin n₁, Module.finrank F (soergelGrading F N (k - d₁ i)) =
      ∑ j : Fin n₂, Module.finrank F (soergelGrading F N (k - d₂ j))) :
    (∑ i : Fin n₁, LaurentPolynomial.T (d₁ i) : LaurentPolynomial ℤ) =
      ∑ j : Fin n₂, LaurentPolynomial.T (d₂ j) := by
  classical
  let c₁ (d : ℤ) : ℕ := (Finset.univ.filter fun i : Fin n₁ ↦ d₁ i = d).card
  let c₂ (d : ℤ) : ℕ := (Finset.univ.filter fun j : Fin n₂ ↦ d₂ j = d).card
  let S : Finset ℤ := Finset.univ.image d₁ ∪ Finset.univ.image d₂
  have hc_out : ∀ k ∉ S, c₁ k = 0 ∧ c₂ k = 0 := fun k hk ↦
    ⟨Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
        hk (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩))),
     Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦
        hk (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩)))⟩
  have hcoeff : ∀ k : ℤ, c₁ k = c₂ k := by
    by_contra hne; push Not at hne
    have hdiff_ne : (S.filter fun k ↦ c₁ k ≠ c₂ k).Nonempty := by
      obtain ⟨k, hk⟩ := hne
      refine ⟨k, Finset.mem_filter.mpr ⟨?_, hk⟩⟩
      by_contra hnot; obtain ⟨h1, h2⟩ := hc_out k hnot; exact hk (h1.trans h2.symm)
    let k₀ := (S.filter fun k ↦ c₁ k ≠ c₂ k).min' hdiff_ne
    have hk₀_mem := Finset.min'_mem (S.filter fun k ↦ c₁ k ≠ c₂ k) hdiff_ne
    have hlt_eq : ∀ d < k₀, c₁ d = c₂ d := fun d hd ↦ by
      by_contra hcd
      by_cases hdS : d ∈ S
      · exact absurd (Finset.min'_le _ d (Finset.mem_filter.mpr ⟨hdS, hcd⟩)) (not_le.mpr hd)
      · obtain ⟨h1, h2⟩ := hc_out d hdS; exact hcd (h1.trans h2.symm)
    have hfib : ∀ {l : ℕ} (f : Fin l → ℤ), Finset.univ.image f ⊆ S →
        ∑ i : Fin l, Module.finrank F (soergelGrading F N (k₀ - f i)) =
          ∑ d ∈ S, (Finset.univ.filter fun i : Fin l ↦ f i = d).card *
            Module.finrank F (soergelGrading F N (k₀ - d)) := fun f hf ↦ by
      rw [← Finset.sum_fiberwise_of_maps_to (g := f)
        (fun i _ ↦ hf (Finset.mem_image_of_mem f (Finset.mem_univ i)))]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      trans ∑ _i ∈ Finset.univ.filter (fun i ↦ f i = d),
        Module.finrank F (soergelGrading F N (k₀ - d))
      · exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      · rw [Finset.sum_const, smul_eq_mul]
    have hsplit : ∀ (c : ℤ → ℕ), ∑ d ∈ S, c d * Module.finrank F (soergelGrading F N (k₀ - d)) =
        c k₀ + ∑ d ∈ S.filter (fun d ↦ d < k₀),
          c d * Module.finrank F (soergelGrading F N (k₀ - d)) := by
      intro c
      rw [← Finset.sum_subset (Finset.filter_subset (fun d ↦ d ≤ k₀) S) fun d hd hnot ↦ by
        have hgt : k₀ - d < 0 := by
          have : ¬ d ≤ k₀ := fun hle ↦ hnot (Finset.mem_filter.mpr ⟨hd, hle⟩); omega
        rw [soergelGrading_eq_bot_of_neg F N hgt, finrank_bot, mul_zero]]
      have hins : S.filter (fun d ↦ d ≤ k₀) = insert k₀ (S.filter fun d ↦ d < k₀) := by
        ext d; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hdS, hle⟩; rcases eq_or_lt_of_le hle with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hdS, hlt⟩
        · rintro (rfl | ⟨hdS, hlt⟩)
          · exact ⟨(Finset.mem_filter.mp hk₀_mem).1, le_rfl⟩
          · exact ⟨hdS, le_of_lt hlt⟩
      rw [hins, Finset.sum_insert (by simp), sub_self, finrank_soergelGrading_zero, mul_one]
    have hsum := h k₀
    rw [hfib d₁ Finset.subset_union_left, hfib d₂ Finset.subset_union_right,
      hsplit c₁, hsplit c₂] at hsum
    have hlt_sum : ∑ d ∈ S.filter (fun d ↦ d < k₀),
        c₁ d * Module.finrank F (soergelGrading F N (k₀ - d)) =
        ∑ d ∈ S.filter (fun d ↦ d < k₀), c₂ d * Module.finrank F (soergelGrading F N (k₀ - d)) :=
      Finset.sum_congr rfl fun d hd ↦ by rw [hlt_eq d (Finset.mem_filter.mp hd).2]
    rw [hlt_sum] at hsum
    exact (Finset.mem_filter.mp hk₀_mem).2 (Nat.add_right_cancel hsum)
  ext k
  have hsum_coeff : ∀ (l : ℕ) (f : Fin l → ℤ),
      (∑ i : Fin l, (LaurentPolynomial.T (f i) : LaurentPolynomial ℤ)).coeff k =
        ((Finset.univ.filter fun i : Fin l ↦ f i = k).card : ℤ) := fun l f ↦ by
    simp only [AddMonoidAlgebra.coeff_sum, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single]
    rw [Finset.sum_apply']
    simp [Finsupp.single_apply, Finset.sum_boole]
  rw [hsum_coeff n₁ d₁, hsum_coeff n₂ d₂]; exact congrArg Nat.cast (hcoeff k)

/-- **Graded rank** of a `GradedRModule F N` in `LaurentPolynomial ℤ`: for a graded finite-free
module with homogeneous basis of degrees `d : Fin n → ℤ`, this equals `∑ i, T (d i)` (in
particular `gradedRank (R.shift a) = T (-a)`). -/
noncomputable def gradedRank (M : GradedRModule F N) : LaurentPolynomial ℤ := by
  classical
  exact if h : IsGradedFree M then
    ∑ i : Fin h.choose, LaurentPolynomial.T (h.choose_spec.choose i)
  else 0

theorem gradedRank_eq_sum_T [FiniteDimensional F N] {M : GradedRModule F N} {n : ℕ} {d : Fin n → ℤ}
    (b : Module.Basis (Fin n) (soergelRing F N) M) (hb : ∀ i, b i ∈ M.piece (d i)) :
    gradedRank M = ∑ i : Fin n, LaurentPolynomial.T (d i) := by
  classical
  have hM : IsGradedFree M := ⟨n, d, b, hb⟩
  simp only [gradedRank, hM, ↓reduceDIte]
  obtain ⟨b', hb'⟩ := hM.choose_spec.choose_spec
  exact sum_T_eq_of_finrank_eq fun k ↦
    ((IsGradedFree.finrank_piece_eq b' hb' k).2.symm.trans (IsGradedFree.finrank_piece_eq b hb k).2)

theorem gradedRank_regular [FiniteDimensional F N] : gradedRank (regular F N) = 1 := by
  have hb : ∀ i : Fin 1, (Module.Basis.singleton (Fin 1) (soergelRing F N)) i ∈
      (regular F N).piece ((fun _ ↦ (0 : ℤ)) i) := fun _ ↦ by
    rw [Module.Basis.singleton_apply]
    change (1 : soergelRing F N) ∈ (soergelInternalGrading F N).piece 0
    rw [soergelInternalGrading_piece]; simpa using algebraMap_mem_soergelGrading_zero F N 1
  rw [gradedRank_eq_sum_T (Module.Basis.singleton (Fin 1) (soergelRing F N)) hb]; simp

theorem gradedRank_shift [FiniteDimensional F N] {M : GradedRModule F N}
    (hM : IsGradedFree M) (a : ℤ) :
    gradedRank (M.shift a) = LaurentPolynomial.T (-a) * gradedRank M := by
  obtain ⟨n, d, b, hb⟩ := hM
  rw [gradedRank_eq_sum_T (M := M.shift a) (d := fun i ↦ d i - a) b
    (fun i ↦ by rw [shift_piece, sub_add_cancel]; exact hb i),
    gradedRank_eq_sum_T b hb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by
    rw [← LaurentPolynomial.T_add, show -a + d i = d i - a by omega]

theorem gradedRank_prod [FiniteDimensional F N] {M₁ M₂ : GradedRModule F N}
    (h₁ : IsGradedFree M₁) (h₂ : IsGradedFree M₂) :
    gradedRank (M₁.prod M₂) = gradedRank M₁ + gradedRank M₂ := by
  obtain ⟨n₁, d₁, b₁, hb₁⟩ := h₁; obtain ⟨n₂, d₂, b₂, hb₂⟩ := h₂
  let e : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂) := finSumFinEquiv
  let b := (b₁.prod b₂).reindex e
  have hb : ∀ i, b i ∈ (M₁.prod M₂).piece ((Sum.elim d₁ d₂ ∘ e.symm) i) := fun i ↦ by
    change b i ∈ (M₁.grading.prod M₂.grading).piece _
    rw [TauCeti.InternalGrading.prod_piece]
    simp only [b, Module.Basis.reindex_apply, Function.comp_apply]
    rcases e.symm i with j | j <;> simp [hb₁, hb₂]
  rw [gradedRank_eq_sum_T b hb, gradedRank_eq_sum_T b₁ hb₁, gradedRank_eq_sum_T b₂ hb₂,
    ← Equiv.sum_comp e]; simp [Fintype.sum_sum_type]

theorem gradedRank_of_equiv [FiniteDimensional F N] {M₁ M₂ : GradedRModule F N}
    (h₁ : IsGradedFree M₁) (e : Equiv M₁ M₂) :
    gradedRank M₁ = gradedRank M₂ := by
  obtain ⟨n, d, b, hb⟩ := h₁
  rw [gradedRank_eq_sum_T b hb, gradedRank_eq_sum_T (b.map e.toLinearEquiv)
    (fun i ↦ by simpa [Module.Basis.map_apply] using (e.map_piece_iff').mpr (hb i))]

theorem subsingleton_of_isGradedFree_of_gradedRank_eq_zero [FiniteDimensional F N]
    {M : GradedRModule F N} (h : IsGradedFree M) (h0 : gradedRank M = 0) : Subsingleton M := by
  obtain ⟨n, d, b, hb⟩ := h
  rw [gradedRank_eq_sum_T b hb] at h0
  have hn : n = 0 := by
    by_contra hne
    let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hne⟩
    have hc : ((Finset.univ.filter fun i : Fin n ↦ d i = d i₀).card : ℤ) = 0 := by
      have h0' := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff (d i₀)) h0
      simp only [AddMonoidAlgebra.coeff_sum, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_zero] at h0'
      rw [Finset.sum_apply'] at h0'
      simpa [Finsupp.single_apply, Finset.sum_boole] using h0'
    have hpos : 0 < (Finset.univ.filter fun i : Fin n ↦ d i = d i₀).card :=
      Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩⟩
    omega
  subst hn; exact subsingleton_of_forall_eq 0 fun x ↦ by rw [← b.sum_repr x]; simp

/-- Block-diagonal idempotent eigenbasis helper for `IsGradedFree.of_retract`. -/
private theorem exists_idemp_block_basis {n : ℕ} (c : Fin n → ℤ)
    (fA : (Fin n → F) →ₗ[F] (Fin n → F)) (hfA_idemp : ∀ v, fA (fA v) = fA v)
    (hfA_block : ∀ d v, (∀ i, c i ≠ d → v i = 0) → ∀ i, c i ≠ d → fA v i = 0) :
    ∃ (idx : Type) (_ : Fintype idx) (vB : Module.Basis idx F (Fin n → F))
      (deg : idx → ℤ) (isL : idx → Bool),
      (∀ x i, c i ≠ deg x → vB x i = 0) ∧
      (∀ x, fA (vB x) = if isL x then vB x else 0) := by
  classical
  let V (d : ℤ) : Submodule F (Fin n → F) :=
    { carrier := {v | ∀ i, c i ≠ d → v i = 0}
      add_mem' ha hb' i hi := by simp [ha i hi, hb' i hi]
      zero_mem' _ _ := rfl
      smul_mem' a _ ha i hi := by simp [ha i hi] }
  let fAd (d : ℤ) : V d →ₗ[F] V d :=
    { toFun v := ⟨fA v.1, hfA_block d v.1 v.2⟩
      map_add' _ _ := Subtype.ext (map_add fA _ _)
      map_smul' a _ := Subtype.ext (map_smul fA a _) }
  let S : Finset ℤ := Finset.univ.image c
  let idx := Σ d : S,
    Fin (Module.finrank F (LinearMap.range (fAd d.1))) ⊕
      Fin (Module.finrank F (LinearMap.ker (fAd d.1)))
  let vFam : idx → (Fin n → F) := fun ⟨d, s⟩ ↦ s.elim
    (fun j ↦ ((Module.finBasis F (LinearMap.range (fAd d.1)) j).1).1)
    (fun j ↦ ((Module.finBasis F (LinearMap.ker (fAd d.1)) j).1).1)
  have hvFam_V : ∀ x : idx, vFam x ∈ V x.1.1 := fun ⟨d, s⟩ ↦ by
    rcases s with j | j
    · exact ((Module.finBasis F (LinearMap.range (fAd d.1)) j).1).2
    · exact ((Module.finBasis F (LinearMap.ker (fAd d.1)) j).1).2
  have hvFam_fA : ∀ x : idx, fA (vFam x) = if x.2.isLeft then vFam x else 0 := fun ⟨d, s⟩ ↦ by
    rcases s with j | j
    · simp only [Sum.isLeft_inl, ↓reduceIte, vFam, Sum.elim_inl]
      obtain ⟨w, hw⟩ := (Module.finBasis F (LinearMap.range (fAd d.1)) j).2
      have h1 : fA w.1 = ((Module.finBasis F (LinearMap.range (fAd d.1)) j).1).1 :=
        congrArg Subtype.val hw
      rw [← h1, hfA_idemp]
    · simp only [Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte, vFam, Sum.elim_inr]
      exact congrArg Subtype.val (Module.finBasis F (LinearMap.ker (fAd d.1)) j).2
  have hvFam_span : Submodule.span F (Set.range vFam) = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hv_sum : v = ∑ d ∈ S, (fun i ↦ if c i = d then v i else 0) := funext fun i ↦ by
      rw [Finset.sum_apply, Finset.sum_eq_single (c i)]
      · simp
      · intro d _ hdc; simp [Ne.symm hdc]
      · intro h; exact absurd (Finset.mem_image_of_mem c (Finset.mem_univ i)) h
    rw [hv_sum]; refine Submodule.sum_mem _ fun d hd ↦ ?_
    let vd : V d := ⟨fun i ↦ if c i = d then v i else 0, fun i hi ↦ by simp [hi]⟩
    have hsplit : vd = fAd d vd + (vd - fAd d vd) := by abel
    have h1 : (fAd d vd).1 ∈ Submodule.span F (Set.range vFam) := by
      let B := Module.finBasis F (LinearMap.range (fAd d))
      let w : LinearMap.range (fAd d) := ⟨fAd d vd, ⟨vd, rfl⟩⟩
      have hw : w.1.1 = ∑ j, B.repr w j • vFam ⟨⟨d, hd⟩, Sum.inl j⟩ := by
        have := congrArg (fun z : LinearMap.range (fAd d) ↦ z.1.1) (B.sum_repr w)
        simpa only [Submodule.coe_sum, SetLike.val_smul, vFam, B, Sum.elim_inl] using this.symm
      rw [show (fAd d vd).1 = w.1.1 from rfl, hw]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨⟨d, hd⟩, Sum.inl j⟩, rfl⟩)
    have h2 : (vd - fAd d vd).1 ∈ Submodule.span F (Set.range vFam) := by
      let B := Module.finBasis F (LinearMap.ker (fAd d))
      let w : LinearMap.ker (fAd d) := ⟨vd - fAd d vd, Subtype.ext <| by
        change fA (vd.1 - fA vd.1) = 0; rw [map_sub, hfA_idemp, sub_self]⟩
      have hw : w.1.1 = ∑ j, B.repr w j • vFam ⟨⟨d, hd⟩, Sum.inr j⟩ := by
        have := congrArg (fun z : LinearMap.ker (fAd d) ↦ z.1.1) (B.sum_repr w)
        simpa only [Submodule.coe_sum, SetLike.val_smul, vFam, B, Sum.elim_inr] using this.symm
      rw [show (vd - fAd d vd).1 = w.1.1 from rfl, hw]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨⟨d, hd⟩, Sum.inr j⟩, rfl⟩)
    have := Submodule.add_mem _ h1 h2
    rwa [show (fAd d vd).1 + (vd - fAd d vd).1 = vd.1 from congrArg Subtype.val hsplit.symm] at this
  have hvFam_li : LinearIndependent F vFam := by
    rw [Fintype.linearIndependent_iff]; intro g hg ⟨d, s⟩
    have hV_sum : ∀ d' : S, (∑ t : Fin (Module.finrank F (LinearMap.range (fAd d'.1))) ⊕
        Fin (Module.finrank F (LinearMap.ker (fAd d'.1))), g ⟨d', t⟩ • vFam ⟨d', t⟩) ∈ V d'.1 :=
      fun d' ↦ Submodule.sum_mem _ fun t _ ↦ (V d'.1).smul_mem _ (hvFam_V ⟨d', t⟩)
    have hd_zero : (∑ t : Fin (Module.finrank F (LinearMap.range (fAd d.1))) ⊕
        Fin (Module.finrank F (LinearMap.ker (fAd d.1))), g ⟨d, t⟩ • vFam ⟨d, t⟩) = 0 := by
      funext i
      by_cases hci : c i = d.1
      · have hgi := congrFun hg i
        rw [Finset.sum_apply, Fintype.sum_sigma] at hgi
        rw [Finset.sum_eq_single d] at hgi
        · simpa [Finset.sum_apply] using hgi
        · intro d' _ hd'
          have h0 := hV_sum d' i (hci.symm ▸ fun h ↦ hd' (Subtype.ext h.symm))
          simpa [Finset.sum_apply] using h0
        · intro h; exact absurd (Finset.mem_univ d) h
      · exact hV_sum d i hci
    rw [Fintype.sum_sum_type] at hd_zero
    have him : ∑ j, g ⟨d, Sum.inl j⟩ • vFam ⟨d, Sum.inl j⟩ = 0 := by
      have h := congrArg fA hd_zero
      rw [map_add, map_sum, map_sum, map_zero] at h
      have hL : ∀ j, fA (g ⟨d, Sum.inl j⟩ • vFam ⟨d, Sum.inl j⟩) =
          g ⟨d, Sum.inl j⟩ • vFam ⟨d, Sum.inl j⟩ := fun j ↦ by
        rw [map_smul, hvFam_fA ⟨d, Sum.inl j⟩]; simp
      have hR : ∀ j, fA (g ⟨d, Sum.inr j⟩ • vFam ⟨d, Sum.inr j⟩) = 0 := fun j ↦ by
        rw [map_smul, hvFam_fA ⟨d, Sum.inr j⟩]; simp
      simp_rw [hL, hR, Finset.sum_const_zero, add_zero] at h; exact h
    have hker : ∑ j, g ⟨d, Sum.inr j⟩ • vFam ⟨d, Sum.inr j⟩ = 0 := by
      rw [him, zero_add] at hd_zero; exact hd_zero
    rcases s with j | j
    · exact Fintype.linearIndependent_iff.mp
        (Module.finBasis F (LinearMap.range (fAd d.1))).linearIndependent
        (fun l ↦ g ⟨d, Sum.inl l⟩) (Subtype.ext (Subtype.ext (by
          simpa [Submodule.coe_sum, SetLike.val_smul, vFam] using him))) j
    · exact Fintype.linearIndependent_iff.mp
        (Module.finBasis F (LinearMap.ker (fAd d.1))).linearIndependent
        (fun l ↦ g ⟨d, Sum.inr l⟩) (Subtype.ext (Subtype.ext (by
          simpa [Submodule.coe_sum, SetLike.val_smul, vFam] using hker))) j
  exact ⟨idx, inferInstance, Module.Basis.mk hvFam_li hvFam_span.ge, fun x ↦ x.1.1,
    fun x ↦ x.2.isLeft, fun x i hi ↦ by rw [Module.Basis.coe_mk]; exact hvFam_V x i hi,
    fun x ↦ by rw [Module.Basis.coe_mk]; exact hvFam_fA x⟩

/-- Unitriangular change-of-basis helper over `soergelRing F N`. -/
private theorem basis_of_unitriangular {P : GradedRModule F N} {idx : Type}
    [Finite idx] [DecidableEq idx]
    (b' : Module.Basis idx (soergelRing F N) P) (deg : idx → ℤ) (e : idx → P)
    (hT_eq : ∀ y x, deg x = deg y → b'.repr (e x) y = if y = x then 1 else 0)
    (hT_lt : ∀ y x, deg x < deg y → b'.repr (e x) y = 0) :
    LinearIndependent (soergelRing F N) e ∧ Submodule.span (soergelRing F N) (Set.range e) = ⊤ := by
  classical
  let _ : Fintype idx := Fintype.ofFinite idx
  let S : Finset ℤ := Finset.univ.image deg
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]; intro g hg
    by_contra hne; push Not at hne
    have hsupp : (Finset.univ.filter fun x : idx ↦ g x ≠ 0).Nonempty := by
      obtain ⟨x, hx⟩ := hne; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
    obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_max_image _ deg hsupp
    have h0 := congrArg (fun y ↦ b'.repr y x₀) hg
    rw [map_sum, Finset.sum_apply', map_zero, Finsupp.zero_apply] at h0
    have hcollapse : ∑ x : idx, b'.repr (g x • e x) x₀ = g x₀ := by
      rw [Finset.sum_eq_single x₀]
      · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hT_eq x₀ x₀ rfl, ite_eq_left rfl, mul_one]
      · intro x _ hxx₀
        by_cases hgx : g x = 0
        · simp [hgx]
        · have hle : deg x ≤ deg x₀ := hmax x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hgx⟩)
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
          rcases eq_or_lt_of_le hle with heq | hlt
          · rw [hT_eq x₀ x heq, ite_eq_right (Ne.symm hxx₀), mul_zero]
          · rw [hT_lt x₀ x hlt, mul_zero]
      · intro h; exact absurd (Finset.mem_univ x₀) h
    rw [hcollapse] at h0
    exact (Finset.mem_filter.mp hx₀).2 h0
  · suffices h : ∀ (m : ℕ) (x : idx), (S.filter fun d ↦ d < deg x).card ≤ m →
        b' x ∈ Submodule.span (soergelRing F N) (Set.range e) by
      rw [eq_top_iff]; intro y _; rw [← b'.sum_repr y]
      exact Submodule.sum_mem _ fun x _ ↦
        Submodule.smul_mem _ _ (h S.card x (Finset.card_filter_le _ _))
    intro m; induction m with
    | zero =>
      intro x hx
      have heq : e x = b' x := by
        rw [← b'.sum_repr (e x), Finset.sum_eq_single x]
        · rw [hT_eq x x rfl, ite_eq_left rfl, one_smul]
        · intro y _ hyx
          have hle : deg x ≤ deg y := by
            by_contra hlt; push Not at hlt
            have hpos : 0 < (S.filter fun d ↦ d < deg x).card :=
              Finset.card_pos.mpr ⟨deg y,
                Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem deg (Finset.mem_univ y), hlt⟩⟩
            omega
          rcases eq_or_lt_of_le hle with heq' | hlt'
          · rw [hT_eq y x heq', ite_eq_right hyx, zero_smul]
          · rw [hT_lt y x hlt', zero_smul]
        · intro h; exact absurd (Finset.mem_univ x) h
      rw [← heq]; exact Submodule.subset_span ⟨x, rfl⟩
    | succ m ih =>
      intro x hx
      have hdecomp : e x = b' x + ∑ y ∈ Finset.univ.filter (fun y : idx ↦ deg y < deg x),
          b'.repr (e x) y • b' y := by
        conv_lhs => rw [← b'.sum_repr (e x)]
        have hsub : insert x (Finset.univ.filter fun y : idx ↦ deg y < deg x) ⊆ Finset.univ :=
          Finset.subset_univ _
        rw [← Finset.sum_subset hsub fun y _ hnot ↦ by
          have hyx : y ≠ x := fun h ↦ hnot (h.symm ▸ Finset.mem_insert_self x _)
          have hle : deg x ≤ deg y := by
            by_contra hlt; push Not at hlt
            exact hnot (Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hlt⟩))
          rcases eq_or_lt_of_le hle with heq' | hlt'
          · rw [hT_eq y x heq', ite_eq_right hyx, zero_smul]
          · rw [hT_lt y x hlt', zero_smul],
          Finset.sum_insert (by simp), hT_eq x x rfl, ite_eq_left rfl, one_smul]
      have hsum_mem : ∑ y ∈ Finset.univ.filter (fun y : idx ↦ deg y < deg x),
          b'.repr (e x) y • b' y ∈ Submodule.span (soergelRing F N) (Set.range e) := by
        refine Submodule.sum_mem _ fun y hy ↦ Submodule.smul_mem _ _ (ih y ?_)
        have hlt : deg y < deg x := (Finset.mem_filter.mp hy).2
        have hss : S.filter (fun d ↦ d < deg y) ⊂ S.filter (fun d ↦ d < deg x) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun d hd ↦
            Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2.trans hlt⟩,
            fun heq ↦ ?_⟩
          have hyin : deg y ∈ S.filter (fun d ↦ d < deg x) :=
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem deg (Finset.mem_univ y), hlt⟩
          rw [← heq] at hyin; exact lt_irrefl _ (Finset.mem_filter.mp hyin).2
        have := Finset.card_lt_card hss; omega
      have hb'eq : b' x = e x - ∑ y ∈ Finset.univ.filter (fun y : idx ↦ deg y < deg x),
          b'.repr (e x) y • b' y := eq_sub_of_add_eq hdecomp.symm
      rw [hb'eq]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨x, rfl⟩) hsum_mem

/-- Base-change a homogeneous `R`-basis `b` of `P` along an `F`-basis `vB` of `Fin n → F`. -/
private noncomputable def baseChangeBasis {P : GradedRModule F N} {n : ℕ} {idx : Type} [Fintype idx]
    (b : Module.Basis (Fin n) (soergelRing F N) P) (vB : Module.Basis idx F (Fin n → F)) :
    Module.Basis idx (soergelRing F N) P := by
  classical
  let b'Fun : idx → P := fun x ↦ ∑ i : Fin n, algebraMap F (soergelRing F N) (vB x i) • b i
  let b'Lin : (idx → soergelRing F N) →ₗ[soergelRing F N] P :=
    Fintype.linearCombination (soergelRing F N) b'Fun
  let b'Inv : P →ₗ[soergelRing F N] (idx → soergelRing F N) :=
    { toFun y x :=
        ∑ i : Fin n, algebraMap F (soergelRing F N) (vB.repr (Pi.single i 1) x) * b.repr y i
      map_add' _ _ := funext fun _ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' r y := funext fun x ↦ by
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Pi.smul_apply,
          RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
  have hb'_right : ∀ y, b'Lin (b'Inv y) = y := fun y ↦ by
    simp only [b'Lin, Fintype.linearCombination_apply, b'Fun, b'Inv,
      LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [← b.sum_repr y]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoeff : ∀ j : Fin n, ∑ x : idx, algebraMap F (soergelRing F N)
        (vB.repr (Pi.single j 1) x) * algebraMap F (soergelRing F N) (vB x i) =
        if j = i then 1 else 0 := fun j ↦ by
      simp_rw [← map_mul, ← map_sum]
      have hsr := congrFun (vB.sum_repr (Pi.single j (1 : F))) i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsr
      rw [hsr, Pi.single_apply]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    have hstep : ∑ x : idx, (∑ j : Fin n, algebraMap F (soergelRing F N)
        (vB.repr (Pi.single j 1) x) * b.repr y j) •
        (algebraMap F (soergelRing F N) (vB x i) • b i) =
        (∑ j : Fin n, (∑ x : idx, algebraMap F (soergelRing F N) (vB.repr (Pi.single j 1) x) *
          algebraMap F (soergelRing F N) (vB x i)) * b.repr y j) • b i := by
      trans ∑ x : idx, ∑ j : Fin n, (algebraMap F (soergelRing F N)
          (vB.repr (Pi.single j 1) x) * b.repr y j) •
          (algebraMap F (soergelRing F N) (vB x i) • b i)
      · exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_smul ..
      · rw [Finset.sum_comm, Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_smul]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [smul_smul]; congr 1; ring
    rw [hstep]
    simp only [hcoeff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hb'_left : ∀ f, b'Inv (b'Lin f) = f := fun f ↦ funext fun x ↦ by
    simp only [b'Inv, LinearMap.coe_mk, AddHom.coe_mk, b'Lin,
      Fintype.linearCombination_apply, b'Fun]
    have hrep : ∀ i : Fin n, b.repr (∑ y : idx, f y • ∑ j : Fin n,
        algebraMap F (soergelRing F N) (vB y j) • b j) i =
        ∑ y : idx, f y * algebraMap F (soergelRing F N) (vB y i) := fun i ↦ by
      simp_rw [map_sum, Finset.sum_apply', map_smul, Finsupp.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [basis_repr_sum_smul]
    simp_rw [hrep, Finset.mul_sum]; rw [Finset.sum_comm]
    trans ∑ y : idx, (if y = x then 1 else 0) * f y
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      have h1 : ∑ i : Fin n, algebraMap F (soergelRing F N) (vB.repr (Pi.single i 1) x) *
          (f y * algebraMap F (soergelRing F N) (vB y i)) =
          algebraMap F (soergelRing F N)
            (∑ i : Fin n, vB y i * vB.repr (Pi.single i 1) x) * f y := by
        rw [map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul]; ring
      rw [h1]; congr 1
      have hvec : vB y = ∑ i : Fin n, vB y i • Pi.single i (1 : F) := funext fun j ↦ by
        simp [Finset.sum_apply, Pi.single_apply]
      have hr := congrArg (fun w ↦ vB.repr w x) hvec
      rw [vB.repr_self, Finsupp.single_apply] at hr
      simp only [map_sum, Finset.sum_apply', map_smul, Finsupp.smul_apply, smul_eq_mul] at hr
      rw [← hr]; split_ifs <;> simp
    · simp
  exact Module.Basis.ofEquivFun
    (LinearEquiv.ofLinearMap b'Inv b'Lin (LinearMap.ext hb'_left) (LinearMap.ext hb'_right))

/-- **Graded freeness of direct summands**: every graded direct summand of a graded finite-free
left `R`-module is itself graded finite-free. -/
theorem IsGradedFree.of_retract {M P : GradedRModule F N} (hP : IsGradedFree P)
    (ι : Hom M P) (π : Hom P M) (hιπ : ∀ x : M, π (ι x) = x) :
    IsGradedFree M := by
  classical
  obtain ⟨n, c, b, hb⟩ := hP
  let q : P →ₗ[soergelRing F N] P := ι.toLinearMap.comp π.toLinearMap
  have hq_idemp : ∀ x, q (q x) = q x := fun x ↦ by
    change ι (π (ι (π x))) = ι (π x); rw [hιπ]
  have hq_piece : ∀ {k x}, x ∈ P.piece k → q x ∈ P.piece k := fun hx ↦ ι.map_piece (π.map_piece hx)
  let fA : (Fin n → F) →ₗ[F] (Fin n → F) :=
    { toFun v i := ∑ j : Fin n, soergelAug F N (b.repr (q (b j)) i) * v j
      map_add' _ _ := funext fun _ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' a _ := funext fun _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hq_deg : ∀ i j, b.repr (q (b j)) i ∈ soergelGrading F N (c j - c i) := fun i j ↦
    (mem_piece_iff_repr b hb (c j) (q (b j))).mp (hq_piece (hb j)) i
  have haug_ne : ∀ i j, c i ≠ c j → soergelAug F N (b.repr (q (b j)) i) = 0 := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact soergelAug_eq_zero_of_pos F N (by omega) (hq_deg i j)
    · have h0 := hq_deg i j
      rw [soergelGrading_eq_bot_of_neg F N (by omega), Submodule.mem_bot] at h0
      rw [h0, map_zero]
  have hfA_idemp : ∀ v, fA (fA v) = fA v := fun v ↦ funext fun i ↦ by
    have hmul : ∀ j, ∑ k : Fin n, soergelAug F N (b.repr (q (b k)) i) *
        soergelAug F N (b.repr (q (b j)) k) = soergelAug F N (b.repr (q (b j)) i) := fun j ↦ by
      have hq2 : b.repr (q (q (b j))) i = ∑ k : Fin n, b.repr (q (b j)) k * b.repr (q (b k)) i := by
        conv_lhs => rw [← b.sum_repr (q (b j)), map_sum, map_sum, Finset.sum_apply']
        refine Finset.sum_congr rfl fun k _ ↦ by
          rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
      rw [hq_idemp] at hq2
      have := congrArg (soergelAug F N) hq2
      simp only [map_sum, map_mul] at this
      rw [this]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    change ∑ k, soergelAug F N (b.repr (q (b k)) i) *
      (∑ j, soergelAug F N (b.repr (q (b j)) k) * v j) =
      ∑ j, soergelAug F N (b.repr (q (b j)) i) * v j
    simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, hmul j]
  have hfA_block : ∀ d v, (∀ i, c i ≠ d → v i = 0) → ∀ i, c i ≠ d → fA v i = 0 :=
    fun d v hv i hi ↦ by
      change ∑ j : Fin n, soergelAug F N (b.repr (q (b j)) i) * v j = 0
      exact Finset.sum_eq_zero fun j _ ↦ by
        by_cases hcj : c j = d
        · rw [haug_ne i j (hcj ▸ hi), zero_mul]
        · rw [hv j hcj, mul_zero]
  obtain ⟨idx, _, vB, deg, isL, hvB_V, hvB_fA⟩ := exists_idemp_block_basis c fA hfA_idemp hfA_block
  let b' : Module.Basis idx (soergelRing F N) P := baseChangeBasis b vB
  have hb'_eq : ∀ x, b' x = ∑ i : Fin n, algebraMap F (soergelRing F N) (vB x i) • b i := fun x ↦ by
    simp [b', baseChangeBasis, Module.Basis.ofEquivFun, Fintype.linearCombination_apply]
  have hb'_repr : ∀ y x, b'.repr y x =
      ∑ i : Fin n, algebraMap F (soergelRing F N) (vB.repr (Pi.single i 1) x) * b.repr y i :=
    fun _ _ ↦ rfl
  have hb'_piece : ∀ x, b' x ∈ P.piece (deg x) := fun x ↦ by
    rw [hb'_eq x]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hci : c i = deg x
    · rw [algebraMap_smul]; exact (P.piece (deg x)).smul_mem _ (hci ▸ hb i)
    · rw [hvB_V x i hci, map_zero, zero_smul]; exact Submodule.zero_mem _
  let e : idx → P := fun x ↦ if isL x then q (b' x) else b' x - q (b' x)
  have he_piece : ∀ x, e x ∈ P.piece (deg x) := fun x ↦ by
    dsimp only [e]; split_ifs
    · exact hq_piece (hb'_piece x)
    · exact Submodule.sub_mem _ (hb'_piece x) (hq_piece (hb'_piece x))
  have hT_deg : ∀ y x, b'.repr (e x) y ∈ soergelGrading F N (deg x - deg y) := fun y x ↦ by
    let eqv := Fintype.equivFin idx
    have h := (mem_piece_iff_repr (b'.reindex eqv) (fun i ↦ by
      rw [Module.Basis.reindex_apply]; exact hb'_piece _) (deg x) (e x)).mp (he_piece x) (eqv y)
    simpa [Module.Basis.repr_reindex] using h
  have hT_aug : ∀ y x, soergelAug F N (b'.repr (e x) y) = if y = x then 1 else 0 := fun y x ↦ by
    have haug_q : ∀ y x, soergelAug F N (b'.repr (q (b' x)) y) =
        if isL x ∧ y = x then 1 else 0 := fun y x ↦ by
      rw [hb'_repr, map_sum]
      have hterm : ∀ i : Fin n, soergelAug F N (algebraMap F (soergelRing F N)
          (vB.repr (Pi.single i 1) y) * b.repr (q (b' x)) i) =
          vB.repr (Pi.single i 1) y * (fA (vB x) i) := fun i ↦ by
        rw [map_mul, AlgHom.commutes]; simp only [Algebra.algebraMap_self, RingHom.id_apply]
        congr 1; rw [hb'_eq x]
        simp only [map_sum, map_smul, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul,
          map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, fA,
          LinearMap.coe_mk, AddHom.coe_mk]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      simp_rw [hterm, hvB_fA x]
      by_cases hx : isL x = true
      · simp only [hx, ↓reduceIte, true_and]
        have hvec : vB x = ∑ i : Fin n, vB x i • Pi.single i (1 : F) := funext fun j ↦ by
          simp [Finset.sum_apply, Pi.single_apply]
        have hr := congrArg (fun w ↦ vB.repr w y) hvec
        rw [vB.repr_self, Finsupp.single_apply] at hr
        simp only [map_sum, Finset.sum_apply', map_smul, Finsupp.smul_apply, smul_eq_mul] at hr
        rw [show (∑ i, vB.repr (Pi.single i 1) y * vB x i) =
            ∑ i, vB x i * vB.repr (Pi.single i 1) y from
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, ← hr]
        by_cases hxy : y = x <;> simp [hxy, eq_comm]
      · simp [hx]
    dsimp only [e]
    by_cases hx : isL x = true
    · rw [ite_eq_left hx, haug_q y x]; simp [hx]
    · rw [ite_eq_right hx, map_sub, Finsupp.sub_apply, map_sub, haug_q y x,
        b'.repr_self, Finsupp.single_apply]
      have hnot : ¬ (isL x = true ∧ y = x) := fun h ↦ hx h.1
      rw [ite_eq_right hnot, sub_zero]
      by_cases hxy : y = x
      · subst hxy; simp
      · simp [hxy, Ne.symm hxy]
  have hT_eq : ∀ y x, deg x = deg y → b'.repr (e x) y = if y = x then 1 else 0 := fun y x heq ↦ by
    have h0 := hT_deg y x; rw [heq, sub_self] at h0
    rw [← algebraMap_soergelAug_of_mem_zero F N h0, hT_aug y x]; split_ifs <;> simp
  have hT_lt : ∀ y x, deg x < deg y → b'.repr (e x) y = 0 := fun y x hlt ↦ by
    have h0 := hT_deg y x
    rw [soergelGrading_eq_bot_of_neg F N (by omega), Submodule.mem_bot] at h0; exact h0
  obtain ⟨he_li, he_span⟩ := basis_of_unitriangular b' deg e hT_eq hT_lt
  let idxM := {x : idx // isL x = true}
  let eqvM : idxM ≃ Fin (Fintype.card idxM) := Fintype.equivFin idxM
  let fM : Fin (Fintype.card idxM) → M := fun i ↦ π (e (eqvM.symm i).1)
  have hfM_li : LinearIndependent (soergelRing F N) fM := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have h0 : ∑ x : idx, (if hx : isL x = true then g (eqvM ⟨x, hx⟩) else 0) • e x = 0 := by
      have hι0 := congrArg ι hg
      rw [map_sum, map_zero] at hι0
      rw [← hι0, ← Finset.sum_subset (Finset.filter_subset (fun x : idx ↦ isL x = true) Finset.univ)
        (fun x _ hnot ↦ by
          have hx : isL x ≠ true := fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
          simp [hx])]
      refine Finset.sum_bij (fun x hx ↦ eqvM ⟨x, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val (eqvM.injective h))
        (fun j _ ↦ ⟨(eqvM.symm j).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eqvM.symm j).2⟩, by simp⟩)
        fun x hx ↦ ?_
      have hxt : isL x = true := (Finset.mem_filter.mp hx).2
      simp only [hxt, ↓reduceDIte, map_smul, fM, Equiv.symm_apply_apply]
      congr 1; simp only [e, hxt, ↓reduceIte]; exact (hq_idemp (b' x)).symm
    have := Fintype.linearIndependent_iff.mp he_li _ h0 (eqvM.symm i).1
    simpa [(eqvM.symm i).2] using this
  have hfM_span : Submodule.span (soergelRing F N) (Set.range fM) = ⊤ := by
    rw [eq_top_iff]; intro y _
    let bE : Module.Basis idx (soergelRing F N) P := Module.Basis.mk he_li he_span.ge
    have hy : y = π (∑ x : idx, bE.repr (ι y) x • e x) := by
      conv_lhs => rw [← hιπ y, ← bE.sum_repr (ι y)]
      simp [bE]
    rw [hy, map_sum]; refine Submodule.sum_mem _ fun x _ ↦ ?_; rw [map_smul]
    by_cases hx : isL x = true
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨eqvM ⟨x, hx⟩, by simp [fM]⟩)
    · have hπe : π (e x) = 0 := by
        simp only [e, hx, Bool.false_eq_true, ↓reduceIte, map_sub]
        change π (b' x) - π (ι (π (b' x))) = 0; rw [hιπ, sub_self]
      rw [hπe, smul_zero]; exact Submodule.zero_mem _
  exact ⟨Fintype.card idxM, fun i ↦ deg (eqvM.symm i).1,
    Module.Basis.mk hfM_li hfM_span.ge, fun i ↦ by
      rw [Module.Basis.coe_mk]; exact π.map_piece (he_piece (eqvM.symm i).1)⟩

/-- Any graded short exact sequence `0 → A → B → C → 0` with `C` graded finite-free splits as
graded left `R`-modules: `∃ e : Equiv (A.prod C) B`. -/
theorem exists_splitOfExactFree {A B C : GradedRModule F N}
    (ι : Hom A B) (π : Hom B C)
    (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (hex : ∀ x : B, π x = 0 ↔ x ∈ Set.range ι) (hC : IsGradedFree C) :
    ∃ e : Equiv (A.prod C) B,
      ∀ a : A, e.toLinearEquiv ((a, 0) : A.prod C) = ι a := by
  classical
  obtain ⟨n, d, bC, hbC⟩ := hC
  have hlift : ∀ i : Fin n, ∃ y : B, y ∈ B.piece (d i) ∧ π y = bC i := fun i ↦ by
    obtain ⟨y₀, hy₀⟩ := hπ (bC i)
    refine ⟨(DirectSum.decompose B.piece y₀ (d i) : B),
      (DirectSum.decompose B.piece y₀ (d i)).2, ?_⟩
    have hdec := π.isHomogeneous.map_decompose (d i) y₀; rw [add_zero] at hdec
    change π (DirectSum.decompose B.piece y₀ (d i) : B) =
      (DirectSum.decompose C.piece (π y₀) (d i) : C) at hdec
    rw [hdec, hy₀, DirectSum.decompose_of_mem_same C.piece (hbC i)]
  choose s hs_piece hs_π using hlift
  let sec : C →ₗ[soergelRing F N] B := bC.constr (soergelRing F N) s
  have hsec_π : ∀ c : C, π (sec c) = c := fun c ↦ by
    rw [← bC.sum_repr c, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, map_smul, show sec (bC i) = s i from bC.constr_basis _ _ i, hs_π i]
  have hsec_piece : ∀ {k : ℤ} {c : C}, c ∈ C.piece k → sec c ∈ B.piece k := by
    intro k c hc
    rw [← bC.sum_repr c, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul, show sec (bC i) = s i from bC.constr_basis _ _ i]
    have h := B.gradedSMul.smul_mem ((mem_piece_iff_repr bC hbC k c).mp hc i) (hs_piece i)
    rwa [vadd_eq_add, sub_add_cancel] at h
  let f : Hom (A.prod C) B :=
    { toLinearMap :=
        { toFun p := ι p.1 + sec p.2
          map_add' p q := by
            change ι (p.1 + q.1) + sec (p.2 + q.2) = (ι p.1 + sec p.2) + (ι q.1 + sec q.2)
            rw [map_add, map_add]; abel
          map_smul' r p := by
            change ι (r • p.1) + sec (r • p.2) = r • (ι p.1 + sec p.2)
            rw [map_smul, map_smul, smul_add] }
      map_piece' {k p} hp := by
        change p ∈ (A.grading.prod C.grading).piece k at hp
        rw [TauCeti.InternalGrading.prod_piece] at hp
        exact Submodule.add_mem _ (ι.map_piece hp.1) (hsec_piece hp.2) }
  have hbij : Function.Bijective f :=
    ⟨fun p₁ p₂ h ↦ by
      have h2 : p₁.2 = p₂.2 := by
        have hp := congrArg π h
        change π (ι p₁.1 + sec p₁.2) = π (ι p₂.1 + sec p₂.2) at hp
        rw [map_add, map_add, hsec_π, hsec_π, show π (ι p₁.1) = 0 from (hex _).mpr ⟨p₁.1, rfl⟩,
          show π (ι p₂.1) = 0 from (hex _).mpr ⟨p₂.1, rfl⟩, zero_add, zero_add] at hp; exact hp
      refine Prod.ext (hι ?_) h2
      change ι p₁.1 + sec p₁.2 = ι p₂.1 + sec p₂.2 at h; rw [h2] at h; exact add_right_cancel h,
     fun y ↦ by
      obtain ⟨a, ha⟩ := (hex _).mp (show π (y - sec (π y)) = 0 by rw [map_sub, hsec_π, sub_self])
      exact ⟨(a, π y), by change ι a + sec (π y) = y; rw [ha, sub_add_cancel]⟩⟩
  refine ⟨equivOfBijective f hbij, fun a ↦ by change ι a + sec 0 = ι a; simp⟩

theorem IsGradedFree.of_exact_middle {A B C : GradedRModule F N}
    (ι : Hom A B) (π : Hom B C)
    (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (hex : ∀ x : B, π x = 0 ↔ x ∈ Set.range ι)
    (hA : IsGradedFree A) (hC : IsGradedFree C) : IsGradedFree B := by
  obtain ⟨e, _⟩ := exists_splitOfExactFree ι π hι hπ hex hC
  exact (hA.prod hC).of_equiv e

theorem IsGradedFree.of_exact_left {A B C : GradedRModule F N}
    (ι : Hom A B) (π : Hom B C)
    (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (hex : ∀ x : B, π x = 0 ↔ x ∈ Set.range ι)
    (hB : IsGradedFree B) (hC : IsGradedFree C) : IsGradedFree A := by
  obtain ⟨e, he⟩ := exists_splitOfExactFree ι π hι hπ hex hC
  refine IsGradedFree.of_retract hB ι
    { toLinearMap := (LinearMap.fst (soergelRing F N) A C).comp e.toLinearEquiv.symm.toLinearMap
      map_piece' {k x} hx := by
        have h : e.toLinearEquiv.symm x ∈ (A.prod C).piece k := e.symm.map_piece_iff'.mpr hx
        change _ ∈ (A.grading.prod C.grading).piece k at h
        rw [TauCeti.InternalGrading.prod_piece] at h; exact h.1 }
    fun a ↦ by
      have ha : e.toLinearEquiv.symm (ι a) = ((a, 0) : A.prod C) := by
        rw [← he a]; exact e.toLinearEquiv.symm_apply_apply ((a, 0) : A.prod C)
      change (e.toLinearEquiv.symm (ι a)).1 = a; rw [ha]

theorem gradedRank_exact [FiniteDimensional F N] {A B C : GradedRModule F N}
    (ι : Hom A B) (π : Hom B C)
    (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (hex : ∀ x : B, π x = 0 ↔ x ∈ Set.range ι)
    (hA : IsGradedFree A) (hC : IsGradedFree C) :
    gradedRank B = gradedRank A + gradedRank C := by
  obtain ⟨e, _⟩ := exists_splitOfExactFree ι π hι hπ hex hC
  rw [← gradedRank_of_equiv (hA.prod hC) e, gradedRank_prod hA hC]

end GradedRModule

end GradedRModule

end SoergelBimodule
