/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.FractionRing
public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.KlVerma.SoergelGradedModule

/-!
# Generic Localization, Weyl Eigenspaces, and Support Functors

For a root pairing `P : RootPairing ι F M N` over a field `F`, this file develops Soergel's (2007)
Section 5 localization and support-functor machinery for graded `(R, R)`-bimodules:

* Generic localization `LocLeft B := K ⊗_R B` (`K := FractionRing (soergelRing F N)`), Weyl
  eigenspaces `eigenspace P B x`, linear independence `eigenspace_iSupIndep`, and generic
  semisimplicity `HasWeylSupport P B` (proved for all standard and Soergel bimodules).
* Homogeneous support subbimodules `supportSub` (`Γ_A B`) and support quotients `supportQuot`
  (`Γ^A B`), relative subquotients `supportSlice`, singleton bimodule structure
  (`supportedOnSingleton_equiv_standardBimodule`), and the explicit wall-crossing equivalences
  `frobTensorRight_pair_equiv` on `s_i`-pairs `{x, x * s_i}`.
-/

@[expose] public section

namespace SoergelBimodule

open CategoryTheory RootPairing TauCeti
open scoped TensorProduct

universe uι uF uM uN

/-! ### 1. Generic Localization and Weyl Eigenspace Decomposition -/

/-- Fraction field `K := FractionRing (soergelRing F N)` of `R = Sym(N)`. -/
abbrev soergelFrac (F : Type uF) (N : Type uN) [Field F] [AddCommGroup N] [Module F N] :
    Type (max uF uN) :=
  FractionRing (soergelRing F N)

section GenericLocalization

variable {ι : Type uι} {F : Type uF} {M : Type uM} {N : Type uN}
  [Field F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]

/-- Generic localization `K ⊗_R B` of a graded `(R, R)`-bimodule `B` as a `K`-vector space. -/
abbrev LocLeft (B : GradedRBimodule F N) : Type (max uF uN) :=
  TensorProduct (soergelRing F N) (soergelFrac F N) (LeftMod B)

/-- Coerce `x : B` into `LeftMod B` without unfolding `LeftMod`. -/
def toLeftMod {B : GradedRBimodule F N} (x : B) : LeftMod B := x

/-- Left `R`-linear map induced by a bimodule morphism `f : B ⟶ C`. -/
def leftLinearMap {B C : GradedRBimodule F N} (f : B ⟶ C) :
    LeftMod B →ₗ[soergelRing F N] LeftMod C where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := f.map_lsmul r x

/-- Right multiplication by `r : R` viewed as a left `R`-linear endomorphism of `LeftMod B`. -/
def rightMulLeftLinear (B : GradedRBimodule F N) (r : soergelRing F N) :
    LeftMod B →ₗ[soergelRing F N] LeftMod B where
  toFun x := B.rsmul x r
  map_add' x y := B.rsmul_add x y r
  map_smul' s x := (B.lsmul_rsmul s r x).symm

/-- Canonical left `R`-linear localization map `b ↦ 1 ⊗ₜ b : LeftMod B →ₗ[R] LocLeft B`. -/
noncomputable def locMap (B : GradedRBimodule F N) :
    LeftMod B →ₗ[soergelRing F N] LocLeft B :=
  TensorProduct.mk (soergelRing F N) (soergelFrac F N) (LeftMod B) 1

/-- Induced `K`-linear map `K ⊗_R B →ₗ[K] K ⊗_R C` of a bimodule morphism `f : B ⟶ C`. -/
noncomputable def locMapHom {B C : GradedRBimodule F N} (f : B ⟶ C) :
    LocLeft B →ₗ[soergelFrac F N] LocLeft C :=
  (leftLinearMap f).baseChange (soergelFrac F N)

/-- Right `R`-action on `LocLeft B` as a `K`-linear endomorphism. -/
noncomputable def locRsmulLinear (B : GradedRBimodule F N) (r : soergelRing F N) :
    LocLeft B →ₗ[soergelFrac F N] LocLeft B :=
  (rightMulLeftLinear B r).baseChange (soergelFrac F N)

/-- Right `R`-action on `LocLeft B`. -/
noncomputable abbrev locRsmul (B : GradedRBimodule F N) (v : LocLeft B) (r : soergelRing F N) :
    LocLeft B :=
  locRsmulLinear B r v

@[simp] theorem locMap_zero (B : GradedRBimodule F N) : locMap B (0 : B) = 0 := map_zero _

@[simp] theorem locMap_add (B : GradedRBimodule F N) (x y : B) :
    locMap B (x + y) = locMap B x + locMap B y := (locMap B).map_add x y

@[simp] theorem locMap_sub (B : GradedRBimodule F N) (x y : B) :
    locMap B (x - y) = locMap B x - locMap B y := (locMap B).map_sub x y

@[simp] theorem locMap_lsmul (B : GradedRBimodule F N) (r : soergelRing F N) (x : B) :
    locMap B (B.lsmul r x) =
      algebraMap (soergelRing F N) (soergelFrac F N) r • locMap B x := by
  have h : locMap B (r • toLeftMod x) = r • locMap B (toLeftMod x) := (locMap B).map_smul r _
  exact h.trans (algebraMap_smul (soergelFrac F N) r _).symm

/-- `locMap B` is a localization map for `nonZeroDivisors (soergelRing F N)`. -/
instance instIsLocalizedModuleLocMap (B : GradedRBimodule F N) :
    IsLocalizedModule (nonZeroDivisors (soergelRing F N)) (locMap B) :=
  IsLocalization.tensorProduct_isLocalizedModule (nonZeroDivisors (soergelRing F N))
    (soergelFrac F N)

@[simp] theorem locMapHom_tmul {B C : GradedRBimodule F N} (f : B ⟶ C)
    (k : soergelFrac F N) (x : LeftMod B) :
    locMapHom f (k ⊗ₜ[soergelRing F N] x) = k ⊗ₜ[soergelRing F N] toLeftMod (f x) := rfl

@[simp] theorem locMapHom_locMap {B C : GradedRBimodule F N} (f : B ⟶ C) (x : B) :
    locMapHom f (locMap B x) = locMap C (f x) := rfl

@[simp] theorem locMapHom_id (B : GradedRBimodule F N) (v : LocLeft B) :
    locMapHom (𝟙 B) v = v := by
  induction v using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ hx hy => rw [map_add, hx, hy]

@[simp] theorem locMapHom_comp {A B C : GradedRBimodule F N} (f : A ⟶ B) (g : B ⟶ C)
    (v : LocLeft A) : locMapHom (f ≫ g) v = locMapHom g (locMapHom f v) := by
  induction v using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]

@[simp] theorem locRsmul_tmul (B : GradedRBimodule F N) (k : soergelFrac F N)
    (x : LeftMod B) (r : soergelRing F N) :
    locRsmul B (k ⊗ₜ[soergelRing F N] x) r =
      k ⊗ₜ[soergelRing F N] toLeftMod (B.rsmul x r) := rfl

@[simp] theorem locRsmul_locMap (B : GradedRBimodule F N) (x : B) (r : soergelRing F N) :
    locRsmul B (locMap B x) r = locMap B (B.rsmul x r) := rfl

@[simp] theorem locRsmul_zero (B : GradedRBimodule F N) (r : soergelRing F N) :
    locRsmul B 0 r = 0 := (locRsmulLinear B r).map_zero

@[simp] theorem locRsmul_add (B : GradedRBimodule F N) (u v : LocLeft B) (r : soergelRing F N) :
    locRsmul B (u + v) r = locRsmul B u r + locRsmul B v r := (locRsmulLinear B r).map_add u v

@[simp] theorem locRsmul_sub (B : GradedRBimodule F N) (u v : LocLeft B) (r : soergelRing F N) :
    locRsmul B (u - v) r = locRsmul B u r - locRsmul B v r := (locRsmulLinear B r).map_sub u v

theorem locRsmul_smul (B : GradedRBimodule F N) (k : soergelFrac F N)
    (v : LocLeft B) (r : soergelRing F N) :
    locRsmul B (k • v) r = k • locRsmul B v r := (locRsmulLinear B r).map_smul k v

theorem locRsmul_mul (B : GradedRBimodule F N) (v : LocLeft B) (r s : soergelRing F N) :
    locRsmul B v (r * s) = locRsmul B (locRsmul B v r) s := by
  induction v using TensorProduct.inductionOn with
  | tmul k x =>
    simp only [locRsmul_tmul]; congr 1; exact B.rsmul_mul x r s
  | add _ _ hx hy => rw [locRsmul_add, locRsmul_add, locRsmul_add, hx, hy]

theorem locRsmul_comm (B : GradedRBimodule F N) (v : LocLeft B) (r s : soergelRing F N) :
    locRsmul B (locRsmul B v r) s = locRsmul B (locRsmul B v s) r := by
  rw [← locRsmul_mul, mul_comm, locRsmul_mul]

theorem locMapHom_locRsmul {B C : GradedRBimodule F N} (f : B ⟶ C)
    (v : LocLeft B) (r : soergelRing F N) :
    locMapHom f (locRsmul B v r) = locRsmul C (locMapHom f v) r := by
  induction v using TensorProduct.inductionOn with
  | tmul k x =>
    simp only [locRsmul_tmul, locMapHom_tmul]; congr 1; exact f.map_rsmul x r
  | add _ _ hx hy => rw [locRsmul_add, map_add, map_add, locRsmul_add, hx, hy]

/-- Left `R`-torsion-freeness of a graded `(R, R)`-bimodule. -/
def IsLeftTorsionFree (B : GradedRBimodule F N) : Prop :=
  ∀ (r : soergelRing F N) (x : B), r ≠ 0 → B.lsmul r x = 0 → x = 0

theorem isLeftTorsionFree_of_isGradedFree {B : GradedRBimodule F N}
    (hB : (GradedRModule.ofBimodule B).IsGradedFree) : IsLeftTorsionFree B := by
  obtain ⟨n, _, b, _⟩ := hB
  intro r x hr hrx
  let x' : GradedRModule.ofBimodule B := x
  have h0 : ∀ i : Fin n, b.repr x' i = 0 := fun i ↦ by
    have hrx' : r • x' = 0 := hrx
    have hi : b.repr (r • x') i = 0 := by rw [hrx', map_zero, Finsupp.zero_apply]
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at hi
    exact (mul_eq_zero.mp hi).resolve_left hr
  change x' = 0
  rw [← b.sum_repr x']
  exact Finset.sum_eq_zero fun i _ ↦ by rw [h0 i, zero_smul]

theorem locMap_eq_zero_iff (B : GradedRBimodule F N) (x : B) :
    locMap B x = 0 ↔ ∃ r : soergelRing F N, r ≠ 0 ∧ B.lsmul r x = 0 := by
  have heq : locMap B (toLeftMod x) = locMap B 0 ↔
      ∃ c : nonZeroDivisors (soergelRing F N), c • toLeftMod x = c • (0 : LeftMod B) :=
    IsLocalizedModule.eq_iff_exists (nonZeroDivisors (soergelRing F N)) (locMap B)
  rw [map_zero] at heq
  change locMap B (toLeftMod x) = 0 ↔ _
  rw [heq]
  constructor
  · rintro ⟨⟨r, hr⟩, hrx⟩
    rw [smul_zero] at hrx
    exact ⟨r, mem_nonZeroDivisors_iff_ne_zero.mp hr, hrx⟩
  · rintro ⟨r, hr, hrx⟩
    refine ⟨⟨r, mem_nonZeroDivisors_iff_ne_zero.mpr hr⟩, ?_⟩
    rw [smul_zero]; exact hrx

theorem locMap_injective_of_isLeftTorsionFree {B : GradedRBimodule F N}
    (hT : IsLeftTorsionFree B) : Function.Injective (locMap B) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨r, hr, hrx⟩ := (locMap_eq_zero_iff B x).mp hx
  exact hT r x hr hrx

theorem locMapHom_eq_localizedMap {B C : GradedRBimodule F N} (f : B ⟶ C) (v : LocLeft B) :
    locMapHom f v =
      IsLocalizedModule.map (nonZeroDivisors (soergelRing F N)) (locMap B) (locMap C)
        (leftLinearMap f) v := by
  have hcomp : (locMapHom f).restrictScalars (soergelRing F N) ∘ₗ locMap B =
      locMap C ∘ₗ leftLinearMap f := LinearMap.ext fun _ ↦ rfl
  have hmap := IsLocalizedModule.map_comp (nonZeroDivisors (soergelRing F N)) (locMap B) (locMap C)
    (leftLinearMap f)
  have huniq : (locMapHom f).restrictScalars (soergelRing F N) =
      IsLocalizedModule.map (nonZeroDivisors (soergelRing F N)) (locMap B) (locMap C)
        (leftLinearMap f) :=
    IsLocalizedModule.ext (nonZeroDivisors (soergelRing F N)) (locMap B)
      (IsLocalizedModule.map_units (locMap C)) (hcomp.trans hmap.symm)
  exact congrArg (fun g : LocLeft B →ₗ[soergelRing F N] LocLeft C ↦ g v) huniq

theorem locMapHom_injective {B C : GradedRBimodule F N} (f : B ⟶ C)
    (hf : Function.Injective f) : Function.Injective (locMapHom f) := by
  intro u v huv
  rw [locMapHom_eq_localizedMap, locMapHom_eq_localizedMap] at huv
  exact IsLocalizedModule.map_injective (nonZeroDivisors (soergelRing F N)) (locMap B) (locMap C)
    (leftLinearMap f) hf huv

theorem locMapHom_surjective {B C : GradedRBimodule F N} (f : B ⟶ C)
    (hf : Function.Surjective f) : Function.Surjective (locMapHom f) := by
  intro v
  induction v using TensorProduct.inductionOn with
  | tmul k y =>
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨k ⊗ₜ[soergelRing F N] toLeftMod x, rfl⟩
  | add _ _ hu hv =>
    obtain ⟨u', rfl⟩ := hu; obtain ⟨v', rfl⟩ := hv
    exact ⟨u' + v', map_add _ _ _⟩

theorem locMapHom_exact {A B C : GradedRBimodule F N} (f : A ⟶ B) (g : B ⟶ C)
    (hex : Function.Exact (leftLinearMap f) (leftLinearMap g)) :
    Function.Exact (locMapHom f) (locMapHom g) := by
  have h := IsLocalizedModule.map_exact (nonZeroDivisors (soergelRing F N))
    (locMap A) (locMap B) (locMap C) (leftLinearMap f) (leftLinearMap g) hex
  intro v
  have hv := h v
  simp only [Set.mem_range] at hv ⊢
  simp_rw [locMapHom_eq_localizedMap]
  exact hv

variable (P : RootPairing ι F M N)

/-- Distinct elements of `P.weylGroup` act differently on some linear form `ι n ∈ R^2`. -/
theorem exists_ι_weylAlgEquiv_ne {x y : P.weylGroup} (hxy : x ≠ y) :
    ∃ n : N, weylAlgEquiv P x (SymmetricAlgebra.ι F N n) ≠
      weylAlgEquiv P y (SymmetricAlgebra.ι F N n) := by
  have hne : weylCoweightEquiv P x ≠ weylCoweightEquiv P y :=
    fun h ↦ hxy (weylCoweightEquiv_injective P h)
  have hex : ∃ n : N, weylCoweightEquiv P x n ≠ weylCoweightEquiv P y n := by
    by_contra hall; push Not at hall; exact hne (LinearEquiv.ext hall)
  obtain ⟨n, hn⟩ := hex
  refine ⟨n, fun h ↦ hn (SymmetricAlgebra.ι_injective F N ?_)⟩
  simpa only [weylAlgEquiv_ι] using h

/-- Weyl `x`-eigenspace inside `LocLeft B = K ⊗_R B`. -/
noncomputable def eigenspace (B : GradedRBimodule F N) (x : P.weylGroup) :
    Submodule (soergelFrac F N) (LocLeft B) where
  carrier := {v | ∀ r : soergelRing F N,
    locRsmul B v r = algebraMap (soergelRing F N) (soergelFrac F N) (weylAlgEquiv P x r) • v}
  add_mem' {u v} hu hv r := by rw [locRsmul_add, hu r, hv r, smul_add]
  zero_mem' r := by rw [locRsmul_zero, smul_zero]
  smul_mem' k {v} hv r := by rw [locRsmul_smul, hv r, smul_comm]

theorem mem_eigenspace_iff {B : GradedRBimodule F N} {x : P.weylGroup} {v : LocLeft B} :
    v ∈ eigenspace P B x ↔
      ∀ r : soergelRing F N,
        locRsmul B v r =
          algebraMap (soergelRing F N) (soergelFrac F N) (weylAlgEquiv P x r) • v :=
  Iff.rfl

theorem locMapHom_mem_eigenspace {B C : GradedRBimodule F N} (f : B ⟶ C)
    {x : P.weylGroup} {v : LocLeft B} (hv : v ∈ eigenspace P B x) :
    locMapHom f v ∈ eigenspace P C x := fun r ↦ by
  rw [← locMapHom_locRsmul, hv r, map_smul]

/-- Distinct Weyl eigenspaces in `LocLeft B` are linearly independent (`iSupIndep`). -/
theorem eigenspace_iSupIndep (B : GradedRBimodule F N) :
    iSupIndep (eigenspace P B) := by
  classical
  rw [iSupIndep_def]
  intro x
  rw [Submodule.disjoint_def]
  intro v hvx hvrest
  suffices h : ∀ (s : Finset P.weylGroup) (f : P.weylGroup → LocLeft B),
      (∀ y ∈ s, f y ∈ eigenspace P B y) → x ∉ s →
      (∑ y ∈ s, f y) ∈ eigenspace P B x → (∑ y ∈ s, f y) = 0 by
    have hmem : v ∈ ⨆ (y : P.weylGroup) (_ : y ≠ x), eigenspace P B y := hvrest
    rw [Submodule.mem_iSup_iff_exists_finset] at hmem
    obtain ⟨s, hs⟩ := hmem
    have hle : (⨆ y ∈ s, ⨆ (_ : y ≠ x), eigenspace P B y) ≤
        ⨆ y ∈ s.erase x, eigenspace P B y :=
      iSup₂_le fun y hy ↦ iSup_le fun hyx ↦
        le_iSup₂_of_le y (Finset.mem_erase.mpr ⟨hyx, hy⟩) le_rfl
    have hv' := hle hs
    rw [Submodule.mem_iSup_finset_iff_exists_sum] at hv'
    obtain ⟨f, rfl⟩ := hv'
    exact h (s.erase x) (fun y ↦ (f y : LocLeft B)) (fun y _ ↦ (f y).2)
      (Finset.notMem_erase x s) hvx
  intro s
  induction s using Finset.induction_on with
  | empty => intro _ _ _ _; simp
  | insert y s hys ih =>
    intro f hf hxs hsum
    have hxy : x ≠ y := fun h ↦ hxs (h ▸ Finset.mem_insert_self y s)
    obtain ⟨n, hn⟩ := exists_ι_weylAlgEquiv_ne P hxy
    let r : soergelRing F N := SymmetricAlgebra.ι F N n
    let cy : soergelFrac F N := algebraMap (soergelRing F N) (soergelFrac F N) (weylAlgEquiv P y r)
    let cx : soergelFrac F N := algebraMap (soergelRing F N) (soergelFrac F N) (weylAlgEquiv P x r)
    have hcx_ne_cy : cx ≠ cy := fun h ↦
      hn (IsFractionRing.injective (soergelRing F N) (soergelFrac F N) h)
    let g : P.weylGroup → LocLeft B := fun z ↦ locRsmul B (f z) r - cy • f z
    have hgf : ∀ z ∈ s, g z ∈ eigenspace P B z := fun z hz t ↦ by
      dsimp only [g]
      rw [locRsmul_sub, locRsmul_smul, locRsmul_comm, hf z (Finset.mem_insert_of_mem hz) t,
        locRsmul_smul, smul_comm, ← smul_sub]
    have hsum_g : ∑ z ∈ s, g z = (cx - cy) • (∑ z ∈ insert y s, f z) := by
      have hstep : locRsmul B (∑ z ∈ insert y s, f z) r - cy • (∑ z ∈ insert y s, f z) =
          ∑ z ∈ s, g z := by
        change (locRsmulLinear B r) (∑ z ∈ insert y s, f z) - _ = _
        rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hys]
        change (locRsmul B (f y) r - cy • f y) + ∑ z ∈ s, g z = ∑ z ∈ s, g z
        rw [hf y (Finset.mem_insert_self y s) r, sub_self, zero_add]
      rw [← hstep, hsum r, sub_smul]
    have h0 : ∑ z ∈ s, g z = 0 :=
      ih g hgf (fun h ↦ hxs (Finset.mem_insert_of_mem h))
        (hsum_g ▸ (eigenspace P B x).smul_mem _ hsum)
    rw [hsum_g, smul_eq_zero] at h0
    exact h0.resolve_left (sub_ne_zero.mpr hcx_ne_cy)

/-- Generic semisimplicity over the Weyl group: `K ⊗_R B = ⨁_{x ∈ W} eigenspace P B x`. -/
def HasWeylSupport (B : GradedRBimodule F N) : Prop :=
  (⨆ x : P.weylGroup, eigenspace P B x) = ⊤

theorem hasWeylSupport_iff_isInternal [DecidableEq P.weylGroup] (B : GradedRBimodule F N) :
    HasWeylSupport P B ↔ DirectSum.IsInternal (eigenspace P B) :=
  ⟨fun h ↦ (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨eigenspace_iSupIndep P B, h⟩,
   fun h ↦ ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp h).2⟩

/-- Any `locRsmul`-invariant `K`-subspace of a `HasWeylSupport` space decomposes along Weyl
eigenspaces. -/
theorem submodule_eq_iSup_inf_eigenspace {B : GradedRBimodule F N} (hW : HasWeylSupport P B)
    (V : Submodule (soergelFrac F N) (LocLeft B))
    (hV : ∀ v ∈ V, ∀ r : soergelRing F N, locRsmul B v r ∈ V) :
    V = ⨆ x : P.weylGroup, V ⊓ eigenspace P B x := by
  classical
  apply le_antisymm
  · intro v hv
    have hv_top : v ∈ ⨆ x : P.weylGroup, eigenspace P B x := by rw [hW]; trivial
    rw [Submodule.mem_iSup_iff_exists_finset] at hv_top
    obtain ⟨s, hs⟩ := hv_top
    rw [Submodule.mem_iSup_finset_iff_exists_sum] at hs
    obtain ⟨f, rfl⟩ := hs
    suffices hall : ∀ (t : Finset P.weylGroup) (g : P.weylGroup → LocLeft B),
        (∀ x ∈ t, g x ∈ eigenspace P B x) → (∑ x ∈ t, g x) ∈ V →
        ∀ x ∈ t, g x ∈ V by
      exact Submodule.sum_mem _ fun x hx ↦ Submodule.mem_iSup_of_mem x
        ⟨hall s (fun y ↦ (f y : LocLeft B)) (fun y _ ↦ (f y).2) hv x hx, (f x).2⟩
    intro t
    induction t using Finset.induction_on with
    | empty => intro _ _ _ _ hx; exact absurd hx (Finset.notMem_empty _)
    | insert y t hyt ih =>
      intro g hg hsum
      have htail : ∀ z ∈ t, g z ∈ V := fun z hz ↦ by
        have hzy : z ≠ y := fun h ↦ hyt (h ▸ hz)
        obtain ⟨n, hn⟩ := exists_ι_weylAlgEquiv_ne P hzy
        let r : soergelRing F N := SymmetricAlgebra.ι F N n
        let cy : soergelFrac F N :=
          algebraMap (soergelRing F N) (soergelFrac F N) (weylAlgEquiv P y r)
        let cz : soergelFrac F N :=
          algebraMap (soergelRing F N) (soergelFrac F N) (weylAlgEquiv P z r)
        have hne : cz - cy ≠ 0 := sub_ne_zero.mpr fun h ↦
          hn (IsFractionRing.injective (soergelRing F N) (soergelFrac F N) h)
        let g' : P.weylGroup → LocLeft B := fun u ↦ locRsmul B (g u) r - cy • g u
        have hg'_eig : ∀ u ∈ t, g' u ∈ eigenspace P B u := fun u hu w ↦ by
          dsimp only [g']
          rw [locRsmul_sub, locRsmul_smul, locRsmul_comm, hg u (Finset.mem_insert_of_mem hu) w,
            locRsmul_smul, smul_comm, ← smul_sub]
        have hg'_sum : ∑ u ∈ t, g' u ∈ V := by
          have heq : ∑ u ∈ t, g' u =
              locRsmul B (∑ u ∈ insert y t, g u) r - cy • (∑ u ∈ insert y t, g u) := by
            change _ = (locRsmulLinear B r) (∑ u ∈ insert y t, g u) - _
            rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hyt]
            change ∑ u ∈ t, g' u = (locRsmul B (g y) r - cy • g y) + ∑ u ∈ t, g' u
            rw [hg y (Finset.mem_insert_self y t) r, sub_self, zero_add]
          rw [heq]; exact V.sub_mem (hV _ hsum r) (V.smul_mem cy hsum)
        have hgzV : (cz - cy) • g z ∈ V := by
          have := ih g' hg'_eig hg'_sum z hz
          rwa [show g' z = (cz - cy) • g z by
            dsimp only [g']; rw [hg z (Finset.mem_insert_of_mem hz) r, sub_smul]] at this
        have := V.smul_mem (cz - cy)⁻¹ hgzV; rwa [inv_smul_smul₀ hne] at this
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxt
      · have := V.sub_mem hsum (Submodule.sum_mem _ htail)
        rwa [Finset.sum_insert hyt, add_sub_cancel_right] at this
      · exact htail x hxt
  · exact iSup_le fun _ ↦ inf_le_left

theorem hasWeylSupport_of_injective {B C : GradedRBimodule F N} (f : B ⟶ C)
    (hf : Function.Injective f) (hC : HasWeylSupport P C) : HasWeylSupport P B := by
  rw [HasWeylSupport, eq_top_iff]; intro v _
  have hfinj := locMapHom_injective f hf
  let V := LinearMap.range (locMapHom f)
  have hV : ∀ u ∈ V, ∀ r : soergelRing F N, locRsmul C u r ∈ V := by
    rintro _ ⟨w, rfl⟩ r; exact ⟨locRsmul B w r, locMapHom_locRsmul f w r⟩
  have hv_mem : locMapHom f v ∈ ⨆ x : P.weylGroup, V ⊓ eigenspace P C x := by
    rw [← submodule_eq_iSup_inf_eigenspace P hC V hV]; exact ⟨v, rfl⟩
  have hmap_le : (⨆ x : P.weylGroup, V ⊓ eigenspace P C x) ≤
      Submodule.map (locMapHom f) (⨆ x : P.weylGroup, eigenspace P B x) := by
    refine iSup_le fun x u hu ↦ ?_
    rcases hu with ⟨⟨w, rfl⟩, hwx⟩
    refine ⟨w, Submodule.mem_iSup_of_mem x fun r ↦ ?_, rfl⟩
    exact hfinj (by rw [locMapHom_locRsmul, hwx r, map_smul])
  obtain ⟨w, hw, hwv⟩ := hmap_le hv_mem
  rwa [← hfinj hwv]

theorem hasWeylSupport_of_surjective {B C : GradedRBimodule F N} (f : B ⟶ C)
    (hf : Function.Surjective f) (hB : HasWeylSupport P B) : HasWeylSupport P C := by
  rw [HasWeylSupport, eq_top_iff]; intro v _
  obtain ⟨u, rfl⟩ := locMapHom_surjective f hf v
  have hle : Submodule.map (locMapHom f) (⨆ x : P.weylGroup, eigenspace P B x) ≤
      ⨆ x : P.weylGroup, eigenspace P C x := by
    rw [Submodule.map_le_iff_le_comap]
    exact iSup_le fun x _ hy ↦ Submodule.mem_iSup_of_mem x (locMapHom_mem_eigenspace P f hy)
  exact hle ⟨u, by rw [hB]; trivial, rfl⟩

theorem hasWeylSupport_of_iso {B C : GradedRBimodule F N} (e : B ≅ C)
    (hB : HasWeylSupport P B) : HasWeylSupport P C :=
  hasWeylSupport_of_surjective P e.hom
    (fun y ↦ ⟨e.inv y, congrArg (fun g : C ⟶ C ↦ g y) e.inv_hom_id⟩) hB

theorem hasWeylSupport_standardBimodule (w : P.weylGroup) :
    HasWeylSupport P (standardBimodule P w) := by
  rw [HasWeylSupport, eq_top_iff]
  suffices h : ∀ u : LocLeft (standardBimodule P w),
      u ∈ eigenspace P (standardBimodule P w) w from
    fun v _ ↦ Submodule.mem_iSup_of_mem w (h v)
  intro u r
  induction u using TensorProduct.inductionOn with
  | tmul k x =>
    let xR : soergelRing F N := x
    change k ⊗ₜ[soergelRing F N] toLeftMod ((standardBimodule P w).rsmul xR r) =
      algebraMap (soergelRing F N) (soergelFrac F N) (weylAlgEquiv P w r) •
        (k ⊗ₜ[soergelRing F N] x)
    rw [algebraMap_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul]
    congr 1
    change xR * weylAlgEquiv P w r = weylAlgEquiv P w r * xR
    ring
  | add _ _ ha hb => rw [locRsmul_add, smul_add, ha, hb]

theorem hasWeylSupport_regularBimodule : HasWeylSupport P (regularBimodule F N) :=
  hasWeylSupport_of_iso P (standardBimoduleOneIso P) (hasWeylSupport_standardBimodule P 1)

theorem hasWeylSupport_zeroBimodule : HasWeylSupport P (zeroBimodule F N) := by
  rw [HasWeylSupport, eq_top_iff]
  suffices h : ∀ u : LocLeft (zeroBimodule F N),
      u ∈ ⨆ x : P.weylGroup, eigenspace P (zeroBimodule F N) x from fun v _ ↦ h v
  have _ : Subsingleton (LeftMod (zeroBimodule F N)) := show Subsingleton PUnit from inferInstance
  intro u
  induction u using TensorProduct.inductionOn with
  | tmul _ x =>
    have hx : x = 0 := Subsingleton.elim _ _
    rw [hx, TensorProduct.tmul_zero]; exact Submodule.zero_mem _
  | add _ _ ha hb => exact Submodule.add_mem _ ha hb

theorem hasWeylSupport_shift {B : GradedRBimodule F N} (hB : HasWeylSupport P B) (n : ℤ) :
    HasWeylSupport P (B.shift n) := hB

theorem hasWeylSupport_prod {B C : GradedRBimodule F N}
    (hB : HasWeylSupport P B) (hC : HasWeylSupport P C) :
    HasWeylSupport P (prodBimodule B C) := by
  rw [HasWeylSupport, eq_top_iff]; intro v _
  have h1 : ∀ u : LocLeft (prodBimodule B C),
      locMapHom (prodInl B C) (locMapHom (prodFst B C) u) +
        locMapHom (prodInr B C) (locMapHom (prodSnd B C) u) = u := fun u ↦ by
    induction u using TensorProduct.inductionOn with
    | tmul _ x =>
      simp only [locMapHom_tmul, ← TensorProduct.tmul_add]; congr 1
      exact Prod.ext (by change x.1 + 0 = x.1; simp) (by change 0 + x.2 = x.2; simp)
    | add _ _ ha hb => rw [map_add, map_add, map_add, map_add, add_add_add_comm, ha, hb]
  rw [← h1 v]
  have hleB : Submodule.map (locMapHom (prodInl B C)) (⨆ x, eigenspace P B x) ≤
      ⨆ x, eigenspace P (prodBimodule B C) x := by
    rw [Submodule.map_le_iff_le_comap]
    exact iSup_le fun x _ hy ↦ Submodule.mem_iSup_of_mem x (locMapHom_mem_eigenspace P _ hy)
  have hleC : Submodule.map (locMapHom (prodInr B C)) (⨆ x, eigenspace P C x) ≤
      ⨆ x, eigenspace P (prodBimodule B C) x := by
    rw [Submodule.map_le_iff_le_comap]
    exact iSup_le fun x _ hy ↦ Submodule.mem_iSup_of_mem x (locMapHom_mem_eigenspace P _ hy)
  exact Submodule.add_mem _
    (hleB ⟨locMapHom (prodFst B C) v, by rw [hB]; trivial, rfl⟩)
    (hleC ⟨locMapHom (prodSnd B C) v, by rw [hC]; trivial, rfl⟩)

/-- `weylAlgEquiv P x (halfCoroot P i) ≠ 0` when `[CharZero F]`. -/
theorem weylAlgEquiv_halfCoroot_ne_zero [CharZero F] (x : P.weylGroup) (i : ι) :
    weylAlgEquiv P x (halfCoroot P i) ≠ 0 := fun h0 ↦
  one_ne_zero (by
    rw [← demazureOp_halfCoroot P i, ((weylAlgEquiv P x).map_eq_zero_iff).mp h0, map_zero])

/-- First summand inclusion `LocLeft B →ₗ[K] LocLeft (frobTensorRight P B i)` on generic
localizations. -/
noncomputable def frobIn1K [CharZero F] (B : GradedRBimodule F N) (i : ι) :
    LocLeft B →ₗ[soergelFrac F N] LocLeft (frobTensorRight P B i) :=
  LinearMap.baseChange (soergelFrac F N)
    ({ toFun := fun b ↦ ((b, 0) : frobTensorRight P B i)
       map_add' := fun _ _ ↦ Prod.ext rfl (add_zero 0).symm
       map_smul' := fun r _ ↦ Prod.ext rfl (B.lsmul_zero_right r).symm } :
      LeftMod B →ₗ[soergelRing F N] LeftMod (frobTensorRight P B i))

/-- Second summand inclusion `LocLeft B →ₗ[K] LocLeft (frobTensorRight P B i)` on generic
localizations. -/
noncomputable def frobIn2K [CharZero F] (B : GradedRBimodule F N) (i : ι) :
    LocLeft B →ₗ[soergelFrac F N] LocLeft (frobTensorRight P B i) :=
  LinearMap.baseChange (soergelFrac F N)
    ({ toFun := fun b ↦ ((0, b) : frobTensorRight P B i)
       map_add' := fun _ _ ↦ Prod.ext (add_zero 0).symm rfl
       map_smul' := fun r _ ↦ Prod.ext (B.lsmul_zero_right r).symm rfl } :
      LeftMod B →ₗ[soergelRing F N] LeftMod (frobTensorRight P B i))

/-- Both inclusions `frobIn1K` and `frobIn2K` map `eigenspace P B x` into
`eigenspace P (frobTensorRight P B i) x ⊔ eigenspace P (frobTensorRight P B i) (x * s_i)`. -/
theorem frobIn_mem_sup_eigenspace [CharZero F] (B : GradedRBimodule F N) (i : ι)
    (x : P.weylGroup) {v : LocLeft B} (hv : v ∈ eigenspace P B x) :
    frobIn1K P B i v ∈ eigenspace P (frobTensorRight P B i) x ⊔
      eigenspace P (frobTensorRight P B i) (x * RootPairing.weylGroup.ofIdx P i) ∧
    frobIn2K P B i v ∈ eigenspace P (frobTensorRight P B i) x ⊔
      eigenspace P (frobTensorRight P B i) (x * RootPairing.weylGroup.ofIdx P i) := by
  let in1K := frobIn1K P B i
  let in2K := frobIn2K P B i
  have hrsmul_in1 : ∀ (u : LocLeft B) (r : soergelRing F N),
      locRsmul (frobTensorRight P B i) (in1K u) r =
        in1K (locRsmul B u ((demazureOp P i).demazure (r * halfCoroot P i))) +
        in2K (locRsmul B u ((demazureOp P i).demazure r)) := fun u r ↦ by
    induction u using TensorProduct.inductionOn with
    | tmul k z =>
      change k ⊗ₜ[soergelRing F N] toLeftMod ((frobTensorRight P B i).rsmul (z, 0) r) =
        k ⊗ₜ[soergelRing F N] toLeftMod
          ((B.rsmul z ((demazureOp P i).demazure (r * halfCoroot P i)), 0) :
            frobTensorRight P B i) +
        k ⊗ₜ[soergelRing F N] toLeftMod ((0, B.rsmul z ((demazureOp P i).demazure r)) :
          frobTensorRight P B i)
      rw [← TensorProduct.tmul_add]; congr 1
      refine Prod.ext ?_ ?_
      · change B.rsmul z _ + B.rsmul 0 _ = B.rsmul z _ + 0; rw [B.rsmul_zero_left]
      · change B.rsmul z _ + B.rsmul 0 _ = 0 + B.rsmul z _
        rw [B.rsmul_zero_left, add_zero, zero_add]
    | add _ _ ha hb =>
      rw [map_add, locRsmul_add, locRsmul_add, locRsmul_add, map_add, map_add, ha, hb]; abel
  have hrsmul_in2 : ∀ (u : LocLeft B) (r : soergelRing F N),
      locRsmul (frobTensorRight P B i) (in2K u) r =
        in1K (locRsmul B u (halfCoroot P i ^ 2 * (demazureOp P i).demazure r)) +
        in2K (locRsmul B u ((demazureOp P i).demazure (r * halfCoroot P i))) := fun u r ↦ by
    induction u using TensorProduct.inductionOn with
    | tmul k z =>
      change k ⊗ₜ[soergelRing F N] toLeftMod ((frobTensorRight P B i).rsmul (0, z) r) =
        k ⊗ₜ[soergelRing F N] toLeftMod
          ((B.rsmul z (halfCoroot P i ^ 2 * (demazureOp P i).demazure r), 0) :
            frobTensorRight P B i) +
        k ⊗ₜ[soergelRing F N] toLeftMod
          ((0, B.rsmul z ((demazureOp P i).demazure (r * halfCoroot P i))) :
            frobTensorRight P B i)
      rw [← TensorProduct.tmul_add]; congr 1
      refine Prod.ext ?_ ?_
      · change B.rsmul 0 _ + B.rsmul z _ = B.rsmul z _ + 0
        rw [B.rsmul_zero_left, zero_add, add_zero]
      · change B.rsmul 0 _ + B.rsmul z _ = 0 + B.rsmul z _; rw [B.rsmul_zero_left]
    | add _ _ ha hb =>
      rw [map_add, locRsmul_add, locRsmul_add, locRsmul_add, map_add, map_add, ha, hb]; abel
  set lam := algebraMap (soergelRing F N) (soergelFrac F N) (weylAlgEquiv P x (halfCoroot P i))
  have hinv : ∀ c ∈ invariantsSubalgebra P i,
      weylAlgEquiv P (x * RootPairing.weylGroup.ofIdx P i) c = weylAlgEquiv P x c :=
    fun c hc ↦ by rw [weylAlgEquiv_mul, (mem_invariantsSubalgebra P i c).mp hc]
  have hpos : lam • in1K v + in2K v ∈ eigenspace P (frobTensorRight P B i) x := fun r ↦ by
    set a := algebraMap (soergelRing F N) (soergelFrac F N)
      (weylAlgEquiv P x ((demazureOp P i).demazure (r * halfCoroot P i)))
    set b := algebraMap (soergelRing F N) (soergelFrac F N)
      (weylAlgEquiv P x ((demazureOp P i).demazure r))
    have hr_eq : algebraMap (soergelRing F N) (soergelFrac F N) (weylAlgEquiv P x r) =
        a + b * lam := by
      have hdec := congrArg (weylAlgEquiv P x) (frobenius_decomp P i r)
      simpa only [map_add, map_mul, a, b, lam] using
        congrArg (algebraMap (soergelRing F N) (soergelFrac F N)) hdec
    have hsq : algebraMap (soergelRing F N) (soergelFrac F N)
        (weylAlgEquiv P x (halfCoroot P i ^ 2 * (demazureOp P i).demazure r)) =
        lam * lam * b := by simp only [sq, map_mul, lam, b]
    rw [locRsmul_add, locRsmul_smul, hrsmul_in1, hrsmul_in2, hv _, hv _, hv _,
      map_smul, map_smul, map_smul, map_smul, hsq, hr_eq]
    change lam • (a • in1K v + b • in2K v) + ((lam * lam * b) • in1K v + a • in2K v) =
      (a + b * lam) • (lam • in1K v + in2K v)
    calc lam • (a • in1K v + b • in2K v) + ((lam * lam * b) • in1K v + a • in2K v)
        = (lam * a + lam * lam * b) • in1K v + (lam * b + a) • in2K v := by
          simp only [smul_add, add_smul, smul_smul]; abel
      _ = ((a + b * lam) * lam) • in1K v + (a + b * lam) • in2K v := by
          congr 2 <;> ring
      _ = (a + b * lam) • (lam • in1K v + in2K v) := by
          simp only [smul_add, smul_smul]
  have hneg : (-lam) • in1K v + in2K v ∈
      eigenspace P (frobTensorRight P B i) (x * RootPairing.weylGroup.ofIdx P i) := fun r ↦ by
    set a := algebraMap (soergelRing F N) (soergelFrac F N)
      (weylAlgEquiv P x ((demazureOp P i).demazure (r * halfCoroot P i)))
    set b := algebraMap (soergelRing F N) (soergelFrac F N)
      (weylAlgEquiv P x ((demazureOp P i).demazure r))
    have hr_eq : algebraMap (soergelRing F N) (soergelFrac F N)
        (weylAlgEquiv P (x * RootPairing.weylGroup.ofIdx P i) r) = a - b * lam := by
      have h1 : weylAlgEquiv P (x * RootPairing.weylGroup.ofIdx P i) r =
          weylAlgEquiv P x ((demazureOp P i).demazure (r * halfCoroot P i)) +
          weylAlgEquiv P x ((demazureOp P i).demazure r) *
            (-weylAlgEquiv P x (halfCoroot P i)) := by
        conv_lhs => rw [frobenius_decomp P i r]
        rw [map_add (weylAlgEquiv P (x * RootPairing.weylGroup.ofIdx P i)),
          map_mul (weylAlgEquiv P (x * RootPairing.weylGroup.ofIdx P i)),
          hinv _ (demazureOp_mem_invariants P i _),
          hinv _ (demazureOp_mem_invariants P i _),
          weylAlgEquiv_mul, weylAlgEquiv_ofIdx_halfCoroot, map_neg]
      simpa only [map_add, map_mul, map_neg, mul_neg, sub_eq_add_neg, a, b, lam] using
        congrArg (algebraMap (soergelRing F N) (soergelFrac F N)) h1
    have hsq : algebraMap (soergelRing F N) (soergelFrac F N)
        (weylAlgEquiv P x (halfCoroot P i ^ 2 * (demazureOp P i).demazure r)) =
        lam * lam * b := by simp only [sq, map_mul, lam, b]
    rw [locRsmul_add, locRsmul_smul, hrsmul_in1, hrsmul_in2, hv _, hv _, hv _,
      map_smul, map_smul, map_smul, map_smul, hsq, hr_eq]
    change (-lam) • (a • in1K v + b • in2K v) +
        ((lam * lam * b) • in1K v + a • in2K v) =
      (a - b * lam) • ((-lam) • in1K v + in2K v)
    calc (-lam) • (a • in1K v + b • in2K v) + ((lam * lam * b) • in1K v + a • in2K v)
        = ((-lam) * a + lam * lam * b) • in1K v + ((-lam) * b + a) • in2K v := by
          simp only [smul_add, add_smul, smul_smul]; abel
      _ = ((a - b * lam) * (-lam)) • in1K v + (a - b * lam) • in2K v := by
          congr 2 <;> ring
      _ = (a - b * lam) • ((-lam) • in1K v + in2K v) := by
          simp only [smul_add, smul_smul]
  have hlam : lam ≠ 0 := fun h ↦ weylAlgEquiv_halfCoroot_ne_zero P x i
    (IsFractionRing.injective (soergelRing F N) (soergelFrac F N) (by simpa [lam] using h))
  have h2K : (2 : soergelFrac F N) ≠ 0 := by
    intro h0
    have h0' : algebraMap F (soergelFrac F N) 2 = 0 := by rw [map_ofNat]; exact h0
    exact two_ne_zero ((algebraMap F (soergelFrac F N)).injective (h0'.trans (map_zero _).symm))
  have hpos' : lam • in1K v + in2K v ∈ eigenspace P (frobTensorRight P B i) x ⊔
      eigenspace P (frobTensorRight P B i) (x * RootPairing.weylGroup.ofIdx P i) :=
    Submodule.mem_sup_left hpos
  have hneg' : (-lam) • in1K v + in2K v ∈ eigenspace P (frobTensorRight P B i) x ⊔
      eigenspace P (frobTensorRight P B i) (x * RootPairing.weylGroup.ofIdx P i) :=
    Submodule.mem_sup_right hneg
  refine ⟨?_, ?_⟩
  · have hsub : (lam • in1K v + in2K v) - ((-lam) • in1K v + in2K v) =
        ((2 : soergelFrac F N) * lam) • in1K v := by rw [two_mul, add_smul, neg_smul]; abel
    have h1 : ((2 : soergelFrac F N) * lam)⁻¹ •
        ((lam • in1K v + in2K v) - ((-lam) • in1K v + in2K v)) = in1K v := by
      rw [hsub, inv_smul_smul₀ (mul_ne_zero h2K hlam)]
    rw [← h1]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hpos' hneg')
  · have hadd : (lam • in1K v + in2K v) + ((-lam) • in1K v + in2K v) =
        (2 : soergelFrac F N) • in2K v := by rw [two_smul, neg_smul]; abel
    have h1 : (2 : soergelFrac F N)⁻¹ •
        ((lam • in1K v + in2K v) + ((-lam) • in1K v + in2K v)) = in2K v := by
      rw [hadd, inv_smul_smul₀ h2K]
    rw [← h1]; exact Submodule.smul_mem _ _ (Submodule.add_mem _ hpos' hneg')

/-- Generic semisimplicity is preserved by wall-crossing `frobTensorRight P B i`. -/
theorem hasWeylSupport_frobTensorRight [CharZero F] {B : GradedRBimodule F N}
    (hB : HasWeylSupport P B) (i : ι) :
    HasWeylSupport P (frobTensorRight P B i) := by
  have hin_mem : ∀ v : LocLeft B,
      frobIn1K P B i v ∈ ⨆ y : P.weylGroup, eigenspace P (frobTensorRight P B i) y ∧
      frobIn2K P B i v ∈ ⨆ y : P.weylGroup, eigenspace P (frobTensorRight P B i) y := by
    have hspan : (⨆ x : P.weylGroup, eigenspace P B x) ≤
        Submodule.comap (frobIn1K P B i) (⨆ y, eigenspace P (frobTensorRight P B i) y) ⊓
        Submodule.comap (frobIn2K P B i) (⨆ y, eigenspace P (frobTensorRight P B i) y) := by
      refine iSup_le fun x v hv ↦ ?_
      have hsup : eigenspace P (frobTensorRight P B i) x ⊔
          eigenspace P (frobTensorRight P B i) (x * RootPairing.weylGroup.ofIdx P i) ≤
          ⨆ y, eigenspace P (frobTensorRight P B i) y :=
        sup_le (le_iSup _ x) (le_iSup _ (x * RootPairing.weylGroup.ofIdx P i))
      exact ⟨hsup (frobIn_mem_sup_eigenspace P B i x hv).1,
        hsup (frobIn_mem_sup_eigenspace P B i x hv).2⟩
    intro v; exact hspan (by rw [hB]; trivial)
  rw [HasWeylSupport, eq_top_iff]
  suffices h : ∀ u : LocLeft (frobTensorRight P B i),
      u ∈ ⨆ x : P.weylGroup, eigenspace P (frobTensorRight P B i) x from fun v _ ↦ h v
  intro u
  induction u using TensorProduct.inductionOn with
  | tmul k p =>
    have heq : k ⊗ₜ[soergelRing F N] p =
        frobIn1K P B i (k ⊗ₜ[soergelRing F N] toLeftMod p.1) +
        frobIn2K P B i (k ⊗ₜ[soergelRing F N] toLeftMod p.2) := by
      change k ⊗ₜ[soergelRing F N] p =
        k ⊗ₜ[soergelRing F N] toLeftMod ((p.1, 0) : frobTensorRight P B i) +
        k ⊗ₜ[soergelRing F N] toLeftMod ((0, p.2) : frobTensorRight P B i)
      rw [← TensorProduct.tmul_add]; congr 1
      exact Prod.ext (add_zero p.1).symm (zero_add p.2).symm
    rw [heq]; exact Submodule.add_mem _ (hin_mem _).1 (hin_mem _).2
  | add _ _ ha hb => exact Submodule.add_mem _ ha hb

/-- Left graded freeness is preserved by `frobTensorRight P B i`. -/
theorem isGradedFree_frobTensorRight [CharZero F] {B : GradedRBimodule F N}
    (hB : (GradedRModule.ofBimodule B).IsGradedFree) (i : ι) :
    (GradedRModule.ofBimodule (frobTensorRight P B i)).IsGradedFree := by
  let e : GradedRModule.Equiv
      ((GradedRModule.ofBimodule B).shift 1 |>.prod ((GradedRModule.ofBimodule B).shift (-1)))
      (GradedRModule.ofBimodule (frobTensorRight P B i)) :=
    { toLinearEquiv :=
        { toFun p := p, invFun p := p
          map_add' _ _ := rfl, map_smul' _ _ := rfl, left_inv _ := rfl, right_inv _ := rfl }
      map_piece_iff' := Iff.rfl }
  exact ((hB.shift 1).prod (hB.shift (-1))).of_equiv e

/-- Every Soergel bimodule is left graded finite-free and generically semisimple over `W`. -/
theorem isGradedFree_and_hasWeylSupport_of_isSoergelBimodule [CharZero F] {b : P.Base}
    {B : GradedRBimodule F N} (hB : IsSoergelBimodule P b B) :
    (GradedRModule.ofBimodule B).IsGradedFree ∧ HasWeylSupport P B := by
  induction hB with
  | bottSamelson l =>
    induction l with
    | nil =>
      exact ⟨GradedRModule.IsGradedFree.regular F N, hasWeylSupport_regularBimodule P⟩
    | cons i l ih =>
      have hiso : frobTensorRight P (bottSamelson P b l) i.1 ≅
          bottSamelson P b (i :: l) :=
        (tensorWallRightIso P (bottSamelson P b l) i.1).symm
      exact ⟨(isGradedFree_frobTensorRight P ih.1 i.1).of_equiv
          (GradedRModule.equivOfBimoduleIso hiso),
        hasWeylSupport_of_iso P hiso (hasWeylSupport_frobTensorRight P ih.2 i.1)⟩
  | shift _ n ih => exact ⟨ih.1.shift n, hasWeylSupport_shift P ih.2 n⟩
  | zero =>
    have _ : Subsingleton (GradedRModule.ofBimodule (zeroBimodule F N)) :=
      show Subsingleton PUnit from inferInstance
    exact ⟨⟨0, Fin.elim0, Module.Basis.empty _, fun i ↦ Fin.elim0 i⟩,
      hasWeylSupport_zeroBimodule P⟩
  | prod _ _ ih₁ ih₂ => exact ⟨ih₁.1.prod ih₂.1, hasWeylSupport_prod P ih₁.2 ih₂.2⟩
  | summand _ ι π hιπ ih =>
    have hret : ∀ x, π (ι x) = x := fun x ↦ congrArg (fun g ↦ g x) hιπ
    exact ⟨GradedRModule.IsGradedFree.of_retract ih.1
        (GradedRModule.homOfBimodule ι) (GradedRModule.homOfBimodule π) hret,
      hasWeylSupport_of_injective P ι (fun x y h ↦ by
        have := congrArg π h; rwa [hret, hret] at this) ih.2⟩

theorem isGradedFree_of_isSoergelBimodule [CharZero F] {b : P.Base}
    {B : GradedRBimodule F N} (hB : IsSoergelBimodule P b B) :
    (GradedRModule.ofBimodule B).IsGradedFree :=
  (isGradedFree_and_hasWeylSupport_of_isSoergelBimodule P hB).1

theorem hasWeylSupport_of_isSoergelBimodule [CharZero F] {b : P.Base}
    {B : GradedRBimodule F N} (hB : IsSoergelBimodule P b B) :
    HasWeylSupport P B :=
  (isGradedFree_and_hasWeylSupport_of_isSoergelBimodule P hB).2

end GenericLocalization

/-! ### 2. Support Subbimodules `Γ_A B` and Support Quotients `Γ^A B` -/

section SupportFunctors

variable {ι : Type uι} {F : Type uF} {M : Type uM} {N : Type uN}
  [Field F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  (P : RootPairing ι F M N)

/-- The `F`-submodule `Γ_A B ≤ B` of elements whose generic localization lies in
`⨆ w ∈ A, eigenspace P B w`. -/
noncomputable def supportSubmodule (B : GradedRBimodule F N) (A : Set P.weylGroup) :
    Submodule F B :=
  ((⨆ w ∈ A, eigenspace P B w).restrictScalars F).comap
    ((locMap B).restrictScalars F)

theorem mem_supportSubmodule_iff {B : GradedRBimodule F N} {A : Set P.weylGroup} {x : B} :
    x ∈ supportSubmodule P B A ↔ locMap B x ∈ ⨆ w ∈ A, eigenspace P B w :=
  Iff.rfl

theorem supportSubmodule_lsmul_mem (B : GradedRBimodule F N) (A : Set P.weylGroup)
    (r : soergelRing F N) {x : B} (hx : x ∈ supportSubmodule P B A) :
    B.lsmul r x ∈ supportSubmodule P B A := by
  rw [mem_supportSubmodule_iff, locMap_lsmul]
  exact Submodule.smul_mem _ _ hx

theorem supportSubmodule_rsmul_mem (B : GradedRBimodule F N) (A : Set P.weylGroup)
    {x : B} (r : soergelRing F N) (hx : x ∈ supportSubmodule P B A) :
    B.rsmul x r ∈ supportSubmodule P B A := by
  rw [mem_supportSubmodule_iff] at hx ⊢
  rw [← locRsmul_locMap]
  have hle : Submodule.map (locRsmulLinear B r) (⨆ w ∈ A, eigenspace P B w) ≤
      ⨆ w ∈ A, eigenspace P B w := by
    rw [Submodule.map_le_iff_le_comap]
    refine iSup₂_le fun w hw v hv ↦
      Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem hw ?_)
    change locRsmul B v r ∈ eigenspace P B w
    rw [hv r]; exact (eigenspace P B w).smul_mem _ hv
  exact hle ⟨locMap B x, hx, rfl⟩

/-- **Homogeneity of `supportSubmodule`**: when `P.weylGroup` is finite, `B` is left-torsion-free,
and `HasWeylSupport P B`, `Γ_A B` is a homogeneous submodule of `B`. -/
theorem isHomogeneous_supportSubmodule [Finite P.weylGroup] {B : GradedRBimodule F N}
    (hT : IsLeftTorsionFree B) (hW : HasWeylSupport P B) (A : Set P.weylGroup) :
    DirectSum.SetLike.IsHomogeneous B.piece (supportSubmodule P B A) := by
  classical
  let _ : Fintype P.weylGroup := Fintype.ofFinite P.weylGroup
  let Af : Finset P.weylGroup := Finset.univ.filter (· ∈ A)
  have hex_op : ∀ v ∉ A, ∃ (d : ℤ) (Φ : B →ₗ[F] B)
      (ΦK : LocLeft B →ₗ[soergelFrac F N] LocLeft B),
      TauCeti.LinearMap.IsHomogeneous Φ B.piece B.piece d ∧
      (∀ x : B, locMap B (Φ x) = ΦK (locMap B x)) ∧
      (∀ w : P.weylGroup, ∀ y ∈ eigenspace P B w, ΦK y ∈ eigenspace P B w) ∧
      (∀ u ∈ A, ∀ y ∈ eigenspace P B u, ΦK y = 0) ∧
      (∃ c : soergelFrac F N, c ≠ 0 ∧ ∀ y ∈ eigenspace P B v, ΦK y = c • y) := by
    intro v hv
    suffices hl : ∀ (l : List P.weylGroup), (∀ u ∈ l, u ∈ A) →
        ∃ (d : ℤ) (Φ : B →ₗ[F] B) (ΦK : LocLeft B →ₗ[soergelFrac F N] LocLeft B),
          TauCeti.LinearMap.IsHomogeneous Φ B.piece B.piece d ∧
          (∀ x : B, locMap B (Φ x) = ΦK (locMap B x)) ∧
          (∀ w : P.weylGroup, ∀ y ∈ eigenspace P B w, ΦK y ∈ eigenspace P B w) ∧
          (∀ u ∈ l, ∀ y ∈ eigenspace P B u, ΦK y = 0) ∧
          (∃ c : soergelFrac F N, c ≠ 0 ∧ ∀ y ∈ eigenspace P B v, ΦK y = c • y) by
      obtain ⟨d, Φ, ΦK, hhom, hcomm, heig, hkill, hact⟩ :=
        hl Af.toList (fun u hu ↦ (Finset.mem_filter.mp (Finset.mem_toList.mp hu)).2)
      exact ⟨d, Φ, ΦK, hhom, hcomm, heig,
        fun u hu ↦ hkill u
          (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)),
        hact⟩
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨0, LinearMap.id, LinearMap.id, ?_, fun _ ↦ rfl, fun _ _ hy ↦ hy,
        fun _ h ↦ absurd h (by simp), ⟨1, one_ne_zero, fun _ _ ↦ (one_smul _ _).symm⟩⟩
      rw [TauCeti.LinearMap.isHomogeneous_def]; intro k x hx; simpa using hx
    | cons u rest ih =>
      intro hmem
      obtain ⟨d, Φ, ΦK, hhom, hcomm, heig, hkill, c, hc, hact⟩ :=
        ih (fun w hw ↦ hmem w (List.mem_cons_of_mem u hw))
      have huv : u ≠ v := fun h ↦ hv (h ▸ hmem u List.mem_cons_self)
      obtain ⟨n, hn⟩ := exists_ι_weylAlgEquiv_ne P huv
      let r : soergelRing F N := SymmetricAlgebra.ι F N n
      let ur : soergelRing F N := weylAlgEquiv P u r
      let D : B →ₗ[F] B :=
        { toFun x := B.rsmul x r - B.lsmul ur x
          map_add' x y := by rw [B.rsmul_add, B.lsmul_add]; abel
          map_smul' a x := by
            simp only [RingHom.id_apply, smul_sub]
            have h1 : B.rsmul (a • x) r = a • B.rsmul x r := by
              rw [← B.lsmul_algebraMap a x]
              exact (B.lsmul_rsmul (algebraMap F (soergelRing F N) a) r x).symm.trans
                (B.lsmul_algebraMap a (B.rsmul x r))
            have h2 : B.lsmul ur (a • x) = a • B.lsmul ur x := by
              rw [← B.lsmul_algebraMap a x]
              exact (B.lsmul_mul ur (algebraMap F (soergelRing F N) a) x).symm.trans
                ((congrArg (fun s ↦ B.lsmul s x) (mul_comm _ _)).trans
                  ((B.lsmul_mul (algebraMap F (soergelRing F N) a) ur x).trans
                    (B.lsmul_algebraMap a (B.lsmul ur x))))
            rw [h1, h2] }
      let DK : LocLeft B →ₗ[soergelFrac F N] LocLeft B :=
        locRsmulLinear B r - algebraMap (soergelRing F N) (soergelFrac F N) ur • LinearMap.id
      have hD_hom : TauCeti.LinearMap.IsHomogeneous D B.piece B.piece 2 := by
        rw [TauCeti.LinearMap.isHomogeneous_def]; intro k x hx
        have hr2 : r ∈ soergelGrading F N 2 := ι_mem_soergelGrading_two F N n
        have hur2 : ur ∈ soergelGrading F N 2 := weylAlgEquiv_mem_soergelGrading P u hr2
        refine Submodule.sub_mem _ (B.rsmul_mem hr2 hx) ?_
        have h := B.lsmul_mem hur2 hx; rwa [add_comm] at h
      have hD_comm : ∀ x : B, locMap B (D x) = DK (locMap B x) := fun x ↦ by
        change locMap B (B.rsmul x r - B.lsmul ur x) =
          locRsmul B (locMap B x) r -
            algebraMap (soergelRing F N) (soergelFrac F N) ur • locMap B x
        rw [locMap_sub, locRsmul_locMap, locMap_lsmul]
      have hD_eig : ∀ (w : P.weylGroup) (y : LocLeft B),
          y ∈ eigenspace P B w → DK y ∈ eigenspace P B w := fun w y hy t ↦ by
        change locRsmul B (locRsmul B y r -
            algebraMap (soergelRing F N) (soergelFrac F N) ur • y) t = _
        rw [locRsmul_sub, locRsmul_smul, locRsmul_comm, hy t, locRsmul_smul,
          smul_comm, ← smul_sub]
        rfl
      refine ⟨d + 2, Φ.comp D, ΦK.comp DK, ?_, fun x ↦ by simp [hD_comm, hcomm],
        fun w y hy ↦ heig w (DK y) (hD_eig w y hy), ?_, ?_⟩
      · rw [TauCeti.LinearMap.isHomogeneous_def]; intro k x hx
        rw [LinearMap.comp_apply, show k + (d + 2) = (k + 2) + d by omega]
        exact (TauCeti.LinearMap.isHomogeneous_def.mp hhom) _ _
          ((TauCeti.LinearMap.isHomogeneous_def.mp hD_hom) k x hx)
      · intro w hw y hy
        rcases List.mem_cons.mp hw with rfl | hwr
        · rw [LinearMap.comp_apply]
          have h0 : DK y = 0 := by
            change locRsmul B y r - algebraMap (soergelRing F N) (soergelFrac F N) ur • y = 0
            rw [hy r, sub_self]
          rw [h0, map_zero]
        · exact hkill w hwr (DK y) (hD_eig w y hy)
      · let lam := algebraMap (soergelRing F N) (soergelFrac F N) (weylAlgEquiv P v r) -
            algebraMap (soergelRing F N) (soergelFrac F N) ur
        have hlam : lam ≠ 0 := sub_ne_zero.mpr fun h ↦
          hn (IsFractionRing.injective (soergelRing F N) (soergelFrac F N) h).symm
        refine ⟨c * lam, mul_ne_zero hc hlam, fun y hy ↦ ?_⟩
        rw [LinearMap.comp_apply]
        have hDy : DK y = lam • y := by
          change locRsmul B y r -
            algebraMap (soergelRing F N) (soergelFrac F N) ur • y = lam • y
          rw [hy r, ← sub_smul]
        rw [hDy, map_smul, hact y hy, smul_smul, mul_comm]
  have _ : DirectSum.Decomposition (eigenspace P B) :=
    ((hasWeylSupport_iff_isInternal P B).mp hW).chooseDecomposition
  have hmem_iff : ∀ z : B, z ∈ supportSubmodule P B A ↔
      ∀ (v : P.weylGroup) (hv : v ∉ A), (hex_op v hv).choose_spec.choose z = 0 := by
    intro z
    have hinj := locMap_injective_of_isLeftTorsionFree hT
    constructor
    · intro hz v hv
      set op := hex_op v hv
      have hkill_iSup : ∀ u ∈ ⨆ w ∈ A, eigenspace P B w,
          op.choose_spec.choose_spec.choose u = 0 := by
        have hle : (⨆ w ∈ A, eigenspace P B w) ≤
            LinearMap.ker op.choose_spec.choose_spec.choose :=
          iSup₂_le fun w hw y hy ↦ op.choose_spec.choose_spec.choose_spec.2.2.2.1 w hw y hy
        exact fun u hu ↦ hle hu
      apply hinj
      rw [locMap_zero, op.choose_spec.choose_spec.choose_spec.2.1 z]
      exact hkill_iSup (locMap B z) hz
    · intro hall
      let dec := DirectSum.decompose (eigenspace P B) (locMap B z)
      have hsum : ∑ w : P.weylGroup, (dec w : LocLeft B) = locMap B z := by
        calc ∑ w : P.weylGroup, (dec w : LocLeft B)
            = ∑ w ∈ dec.support, (dec w : LocLeft B) :=
              (Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ by
                have h0 : dec w = 0 := by by_contra hne; exact hw (DFinsupp.mem_support_iff.mpr hne)
                simp [h0]).symm
          _ = locMap B z := DirectSum.sum_support_decompose (eigenspace P B) (locMap B z)
      have hzero_out : ∀ v : P.weylGroup, v ∉ A → (dec v : LocLeft B) = 0 := by
        intro v hv
        set op := hex_op v hv
        let ΦK := op.choose_spec.choose_spec.choose
        have heig := op.choose_spec.choose_spec.choose_spec.2.2.1
        obtain ⟨c, hc, hact⟩ := op.choose_spec.choose_spec.choose_spec.2.2.2.2
        have hΦK_z : ∑ w : P.weylGroup, ΦK (dec w : LocLeft B) = 0 := by
          rw [← map_sum, hsum, ← op.choose_spec.choose_spec.choose_spec.2.1 z, hall v hv,
            locMap_zero]
        have hsplit : ΦK (dec v : LocLeft B) =
            -(∑ w ∈ Finset.univ.erase v, ΦK (dec w : LocLeft B)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at hΦK_z
          exact eq_neg_of_add_eq_zero_left hΦK_z
        have hmem_v : ΦK (dec v : LocLeft B) ∈ eigenspace P B v := heig v _ (dec v).2
        have hmem_rest :
            ΦK (dec v : LocLeft B) ∈ ⨆ (w : P.weylGroup) (_ : w ≠ v), eigenspace P B w := by
          rw [hsplit]
          refine Submodule.neg_mem _ (Submodule.sum_mem _ fun w hw ↦ ?_)
          exact Submodule.mem_iSup_of_mem w
            (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hw) (heig w _ (dec w).2))
        have h0 : ΦK (dec v : LocLeft B) = 0 :=
          Submodule.disjoint_def.mp ((iSupIndep_def.mp (eigenspace_iSupIndep P B)) v) _
            hmem_v hmem_rest
        rw [hact _ (dec v).2, smul_eq_zero] at h0
        exact h0.resolve_left hc
      rw [mem_supportSubmodule_iff, ← hsum]
      refine Submodule.sum_mem _ fun w _ ↦ ?_
      by_cases hw : w ∈ A
      · exact Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem hw (dec w).2)
      · rw [hzero_out w hw]; exact Submodule.zero_mem _
  intro k x hx
  rw [hmem_iff] at hx ⊢
  intro v hv
  set op := hex_op v hv
  have hdec := op.choose_spec.choose_spec.choose_spec.1.map_decompose k x
  rw [hx v hv, DirectSum.decompose_zero] at hdec
  exact hdec.trans (by simp)

/-- The **support subbimodule** `Γ_A B` as a `GradedRBimodule F N`. -/
noncomputable def supportSub [Finite P.weylGroup] (B : GradedRBimodule F N)
    (hT : IsLeftTorsionFree B) (hW : HasWeylSupport P B) (A : Set P.weylGroup) :
    GradedRBimodule F N :=
  subBimodule B (supportSubmodule P B A)
    (supportSubmodule_lsmul_mem P B A)
    (fun r hx ↦ supportSubmodule_rsmul_mem P B A r hx)
    (isHomogeneous_supportSubmodule P hT hW A)

/-- Canonical inclusion `Γ_A B ⟶ B`. -/
noncomputable def supportSubIncl [Finite P.weylGroup] (B : GradedRBimodule F N)
    (hT : IsLeftTorsionFree B) (hW : HasWeylSupport P B) (A : Set P.weylGroup) :
    supportSub P B hT hW A ⟶ B :=
  subBimoduleIncl B (supportSubmodule P B A)
    (supportSubmodule_lsmul_mem P B A)
    (fun r hx ↦ supportSubmodule_rsmul_mem P B A r hx)
    (isHomogeneous_supportSubmodule P hT hW A)

/-- The **support quotient** `Γ^A B := B / Γ_{Aᶜ} B` as a `GradedRBimodule F N`. -/
noncomputable def supportQuot [Finite P.weylGroup] (B : GradedRBimodule F N)
    (hT : IsLeftTorsionFree B) (hW : HasWeylSupport P B) (A : Set P.weylGroup) :
    GradedRBimodule F N :=
  quotBimodule B (supportSubmodule P B Aᶜ)
    (supportSubmodule_lsmul_mem P B Aᶜ)
    (fun r hx ↦ supportSubmodule_rsmul_mem P B Aᶜ r hx)
    (isHomogeneous_supportSubmodule P hT hW Aᶜ)

/-- Canonical surjection `B ⟶ Γ^A B`. -/
noncomputable def supportQuotMk [Finite P.weylGroup] (B : GradedRBimodule F N)
    (hT : IsLeftTorsionFree B) (hW : HasWeylSupport P B) (A : Set P.weylGroup) :
    B ⟶ supportQuot P B hT hW A :=
  quotBimoduleMk B (supportSubmodule P B Aᶜ)
    (supportSubmodule_lsmul_mem P B Aᶜ)
    (fun r hx ↦ supportSubmodule_rsmul_mem P B Aᶜ r hx)
    (isHomogeneous_supportSubmodule P hT hW Aᶜ)

theorem supportSubIncl_injective [Finite P.weylGroup] (B : GradedRBimodule F N)
    (hT : IsLeftTorsionFree B) (hW : HasWeylSupport P B) (A : Set P.weylGroup) :
    Function.Injective (supportSubIncl P B hT hW A) := Subtype.val_injective

theorem supportQuotMk_surjective [Finite P.weylGroup] (B : GradedRBimodule F N)
    (hT : IsLeftTorsionFree B) (hW : HasWeylSupport P B) (A : Set P.weylGroup) :
    Function.Surjective (supportQuotMk P B hT hW A) := Submodule.Quotient.mk_surjective _

theorem supportSub_isLeftTorsionFree [Finite P.weylGroup] (B : GradedRBimodule F N)
    (hT : IsLeftTorsionFree B) (hW : HasWeylSupport P B) (A : Set P.weylGroup) :
    IsLeftTorsionFree (supportSub P B hT hW A) := fun r x hr hrx ↦
  Subtype.ext (hT r x.1 hr (congrArg Subtype.val hrx))

theorem supportQuot_isLeftTorsionFree [Finite P.weylGroup] (B : GradedRBimodule F N)
    (hT : IsLeftTorsionFree B) (hW : HasWeylSupport P B) (A : Set P.weylGroup) :
    IsLeftTorsionFree (supportQuot P B hT hW A) := by
  intro r x hr hrx
  refine Quotient.inductionOn' x (fun a h ↦ ?_) hrx
  change Submodule.Quotient.mk (B.lsmul r a) = 0 at h
  change Submodule.Quotient.mk a = 0
  rw [Submodule.Quotient.mk_eq_zero, mem_supportSubmodule_iff, locMap_lsmul] at h
  rw [Submodule.Quotient.mk_eq_zero, mem_supportSubmodule_iff]
  have hrK : algebraMap (soergelRing F N) (soergelFrac F N) r ≠ 0 :=
    fun h0 ↦ hr (IsFractionRing.injective (soergelRing F N) (soergelFrac F N) (by simpa using h0))
  have := Submodule.smul_mem _ (algebraMap (soergelRing F N) (soergelFrac F N) r)⁻¹ h
  rwa [inv_smul_smul₀ hrK] at this

theorem supportSub_hasWeylSupport [Finite P.weylGroup] (B : GradedRBimodule F N)
    (hT : IsLeftTorsionFree B) (hW : HasWeylSupport P B) (A : Set P.weylGroup) :
    HasWeylSupport P (supportSub P B hT hW A) :=
  hasWeylSupport_of_injective P (supportSubIncl P B hT hW A) Subtype.val_injective hW

theorem supportQuot_hasWeylSupport [Finite P.weylGroup] (B : GradedRBimodule F N)
    (hT : IsLeftTorsionFree B) (hW : HasWeylSupport P B) (A : Set P.weylGroup) :
    HasWeylSupport P (supportQuot P B hT hW A) :=
  hasWeylSupport_of_surjective P (supportQuotMk P B hT hW A)
    (Submodule.Quotient.mk_surjective _) hW

theorem supportSub_supportQuot_exact [Finite P.weylGroup] (B : GradedRBimodule F N)
    (hT : IsLeftTorsionFree B) (hW : HasWeylSupport P B) (A : Set P.weylGroup) (x : B) :
    supportQuotMk P B hT hW Aᶜ x = 0 ↔ x ∈ Set.range (supportSubIncl P B hT hW A) := by
  change Submodule.Quotient.mk x = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, compl_compl]
  exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩

/-- Relative support subquotient `Γ_{A₂} B / Γ_{A₁} B` for `A₁ ⊆ A₂`. -/
noncomputable def supportSlice [Finite P.weylGroup] (B : GradedRBimodule F N)
    (hT : IsLeftTorsionFree B) (hW : HasWeylSupport P B)
    (A₁ A₂ : Set P.weylGroup) : GradedRBimodule F N :=
  supportQuot P (supportSub P B hT hW A₂)
    (supportSub_isLeftTorsionFree P B hT hW A₂)
    (supportSub_hasWeylSupport P B hT hW A₂) A₁ᶜ

/-- On any left-torsion-free bimodule `B` whose support is contained in `{x}`, the right action
agrees with the `x`-twisted left action. -/
theorem rsmul_eq_lsmul_weyl_of_support_singleton {B : GradedRBimodule F N}
    (hT : IsLeftTorsionFree B) {x : P.weylGroup}
    (hsupp : ∀ b : B, locMap B b ∈ eigenspace P B x) (b : B) (r : soergelRing F N) :
    B.rsmul b r = B.lsmul (weylAlgEquiv P x r) b :=
  locMap_injective_of_isLeftTorsionFree hT (by rw [← locRsmul_locMap, hsupp b r, locMap_lsmul])

/-- **Singleton bimodule structure**: a left-torsion-free bimodule supported on `{x}` with a
homogeneous left `R`-basis `b` of degrees `d : Fin n → ℤ` decomposes into shifted copies of
`standardBimodule P x`. -/
theorem supportedOnSingleton_equiv_standardBimodule {B : GradedRBimodule F N}
    (hT : IsLeftTorsionFree B) {x : P.weylGroup}
    (hsupp : ∀ b : B, locMap B b ∈ eigenspace P B x)
    {n : ℕ} {d : Fin n → ℤ}
    (b : Module.Basis (Fin n) (soergelRing F N) (GradedRModule.ofBimodule B))
    (hb : ∀ i : Fin n, b i ∈ (GradedRModule.ofBimodule B).piece (d i)) :
    ∀ i : Fin n, ∃ (ιi : (standardBimodule P x).shift (-d i) ⟶ B)
      (πi : B ⟶ (standardBimodule P x).shift (-d i)),
      (∀ r : soergelRing F N, ιi r = B.lsmul r (b i)) ∧
      (∀ y : B, (πi y : soergelRing F N) = b.repr (y : GradedRModule.ofBimodule B) i) := by
  intro i
  have hrsmul := rsmul_eq_lsmul_weyl_of_support_singleton P hT hsupp
  let toM : B → GradedRModule.ofBimodule B := id
  let bi : B := b i
  let ιi : (standardBimodule P x).shift (-d i) ⟶ B :=
    { toLinearMap :=
        { toFun r := B.lsmul r bi
          map_add' r s := B.add_lsmul r s bi
          map_smul' c r := by
            let rR : soergelRing F N := r
            change B.lsmul (c • rR) bi = c • B.lsmul rR bi
            rw [Algebra.smul_def c rR]
            exact (B.lsmul_mul (algebraMap F (soergelRing F N) c) rR bi).trans
              (B.lsmul_algebraMap c (B.lsmul rR bi)) }
      map_lsmul' r s := B.lsmul_mul r s bi
      map_rsmul' r s := by
        let rR : soergelRing F N := r
        change B.lsmul (rR * weylAlgEquiv P x s) bi = B.rsmul (B.lsmul rR bi) s
        rw [hrsmul, ← B.lsmul_mul, mul_comm]
      map_piece' {k r} hr := by
        rw [GradedRBimodule.shift_piece] at hr
        change r ∈ (soergelInternalGrading F N).piece (k + -d i) at hr
        rw [soergelInternalGrading_piece] at hr
        have h := B.lsmul_mem hr (hb i)
        rwa [show k + -d i + d i = k by omega] at h }
  let πi : B ⟶ (standardBimodule P x).shift (-d i) :=
    { toLinearMap :=
        { toFun y := b.repr (toM y) i
          map_add' y z := by
            change b.repr (toM y + toM z) i = b.repr (toM y) i + b.repr (toM z) i
            rw [map_add, Finsupp.add_apply]
          map_smul' c y := by
            have h1 : toM (c • y) = (algebraMap F (soergelRing F N) c) • toM y :=
              (B.lsmul_algebraMap c y).symm
            change b.repr (toM (c • y)) i = c • b.repr (toM y) i
            rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul, ← Algebra.smul_def] }
      map_lsmul' r y := by
        change b.repr (r • toM y) i = r * b.repr (toM y) i
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      map_rsmul' y r := by
        change b.repr (toM (B.rsmul y r)) i = b.repr (toM y) i * weylAlgEquiv P x r
        rw [hrsmul]
        change b.repr (weylAlgEquiv P x r • toM y) i = _
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
      map_piece' {k y} hy := by
        rw [GradedRBimodule.shift_piece]
        change b.repr (toM y) i ∈ (soergelInternalGrading F N).piece (k + -d i)
        rw [soergelInternalGrading_piece, show k + -d i = k - d i by omega]
        exact (GradedRModule.mem_piece_iff_repr b hb k (toM y)).mp hy i }
  exact ⟨ιi, πi, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- **Wall-crossing on an `s_i`-pair `{x, x * s_i}`**: if `E` is left-torsion-free and supported on
`{x, x * s_i}`, then `Γ_{x}(E ⊗ B_i) ≃ E(-1)` and `Γ^{x * s_i}(E ⊗ B_i) ≃ E(1)` as graded left
`R`-modules. -/
theorem frobTensorRight_pair_equiv [CharZero F] [Finite P.weylGroup] {E : GradedRBimodule F N}
    (hT : IsLeftTorsionFree E) (hW : HasWeylSupport P E) (x : P.weylGroup) (i : ι)
    (hsupp : ∀ e : E, locMap E e ∈
      eigenspace P E x ⊔ eigenspace P E (x * RootPairing.weylGroup.ofIdx P i)) :
    let E' := frobTensorRight P E i
    have hT' : IsLeftTorsionFree E' := fun r p hr h0 ↦
      Prod.ext (hT r p.1 hr (congrArg Prod.fst h0)) (hT r p.2 hr (congrArg Prod.snd h0))
    have hW' : HasWeylSupport P E' := hasWeylSupport_frobTensorRight P hW i
    Nonempty (GradedRModule.Equiv
      ((GradedRModule.ofBimodule E).shift (-1))
      (GradedRModule.ofBimodule (supportSub P E' hT' hW' {x}))) ∧
    Nonempty (GradedRModule.Equiv
      (GradedRModule.ofBimodule (supportQuot P E' hT' hW' {x * RootPairing.weylGroup.ofIdx P i}))
      ((GradedRModule.ofBimodule E).shift 1)) := by
  intro E' hT' hW'
  set s := RootPairing.weylGroup.ofIdx P i
  set lamR : soergelRing F N := weylAlgEquiv P x (halfCoroot P i)
  have hlamR_deg : lamR ∈ soergelGrading F N 2 :=
    weylAlgEquiv_mem_soergelGrading P x (halfCoroot_mem_soergelGrading_two P i)
  have hinv_act : ∀ (e : E) (c : soergelRing F N), c ∈ invariantsSubalgebra P i →
      E.rsmul e c = E.lsmul (weylAlgEquiv P x c) e := fun e c hc ↦ by
    apply locMap_injective_of_isLeftTorsionFree hT
    rw [← locRsmul_locMap, locMap_lsmul]
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hsupp e)
    have hxc : weylAlgEquiv P (x * s) c = weylAlgEquiv P x c := by
      rw [weylAlgEquiv_mul, (mem_invariantsSubalgebra P i c).mp hc]
    rw [← huv, locRsmul_add, hu c, hv c, hxc, ← smul_add]
  have hmem_x : ∀ p : E', p ∈ supportSubmodule P E' {x} ↔ p.1 = E.lsmul lamR p.2 := by
    intro p
    constructor
    · intro hp
      rw [mem_supportSubmodule_iff, iSup_singleton] at hp
      have hr : E'.rsmul p (halfCoroot P i) = E'.lsmul lamR p :=
        locMap_injective_of_isLeftTorsionFree hT'
          (by rw [← locRsmul_locMap, hp (halfCoroot P i), locMap_lsmul])
      have h2 := congrArg Prod.snd hr
      have hdem1 := demazureOp_halfCoroot P i
      have hdem2 : (demazureOp P i).demazure (halfCoroot P i * halfCoroot P i) = 0 :=
        demazureOp_eq_zero_of_mem_invariants P i (halfCoroot_sq_mem_invariants P i)
      change E.rsmul p.1 ((demazureOp P i).demazure (halfCoroot P i)) +
          E.rsmul p.2 ((demazureOp P i).demazure (halfCoroot P i * halfCoroot P i)) =
          E.lsmul lamR p.2 at h2
      simpa only [hdem1, hdem2, E.rsmul_one, E.rsmul_zero, add_zero] using h2
    · intro hp
      rw [mem_supportSubmodule_iff, iSup_singleton]
      intro r
      rw [locRsmul_locMap]
      have heq : E'.rsmul p r = E'.lsmul (weylAlgEquiv P x r) p := by
        set a := (demazureOp P i).demazure (r * halfCoroot P i)
        set b := (demazureOp P i).demazure r
        have ha := demazureOp_mem_invariants P i (r * halfCoroot P i)
        have hb := demazureOp_mem_invariants P i r
        have hsq : halfCoroot P i ^ 2 * b ∈ invariantsSubalgebra P i := by
          rw [sq]; exact (invariantsSubalgebra P i).mul_mem (halfCoroot_sq_mem_invariants P i) hb
        have hr_dec : weylAlgEquiv P x r = weylAlgEquiv P x a + weylAlgEquiv P x b * lamR := by
          simpa only [map_add, map_mul, a, b, lamR] using
            congrArg (weylAlgEquiv P x) (frobenius_decomp P i r)
        refine Prod.ext ?_ ?_
        · change E.rsmul p.1 a + E.rsmul p.2 (halfCoroot P i ^ 2 * b) =
            E.lsmul (weylAlgEquiv P x r) p.1
          rw [hinv_act p.1 a ha, hinv_act p.2 _ hsq, hp, ← E.lsmul_mul, ← E.lsmul_mul,
            ← E.add_lsmul, hr_dec, map_mul, sq, map_mul]; congr 1; ring
        · change E.rsmul p.1 b + E.rsmul p.2 a = E.lsmul (weylAlgEquiv P x r) p.2
          rw [hinv_act p.1 b hb, hinv_act p.2 a ha, hp, ← E.lsmul_mul, ← E.add_lsmul, hr_dec]
          congr 1; ring
      rw [heq, locMap_lsmul]
  have h2R : (2 : soergelRing F N) ≠ 0 := by
    intro h
    have h0 : algebraMap F (soergelRing F N) 2 = 0 := by rw [map_ofNat]; exact h
    exact two_ne_zero ((algebraMap F (soergelRing F N)).injective (h0.trans (map_zero _).symm))
  have hneg_lsmul : ∀ (s : soergelRing F N) (e : E), E.lsmul (-s) e = -E.lsmul s e := fun s e ↦
    eq_neg_of_add_eq_zero_left (by rw [← E.add_lsmul, neg_add_cancel, E.lsmul_zero])
  let mkE' : E → E → E' := fun a b ↦ (a, b)
  have hcompl : supportSubmodule P E' {x * s}ᶜ = supportSubmodule P E' {x} := by
    have hE'_supp : ∀ p : E', locMap E' p ∈ eigenspace P E' x ⊔ eigenspace P E' (x * s) := by
      intro p
      have hsub_s : ∀ e : E,
          locMap E' (mkE' (E.lsmul (-lamR) e) e) ∈ eigenspace P E' (x * s) := by
        intro e r
        rw [locRsmul_locMap]
        set a := (demazureOp P i).demazure (r * halfCoroot P i)
        set b := (demazureOp P i).demazure r
        have ha := demazureOp_mem_invariants P i (r * halfCoroot P i)
        have hb := demazureOp_mem_invariants P i r
        have hsq : halfCoroot P i ^ 2 * b ∈ invariantsSubalgebra P i := by
          rw [sq]; exact (invariantsSubalgebra P i).mul_mem (halfCoroot_sq_mem_invariants P i) hb
        have hinv_xs : ∀ c ∈ invariantsSubalgebra P i,
            weylAlgEquiv P (x * s) c = weylAlgEquiv P x c := fun c hc ↦ by
          rw [weylAlgEquiv_mul, (mem_invariantsSubalgebra P i c).mp hc]
        have hr_dec : weylAlgEquiv P (x * s) r =
            weylAlgEquiv P x a - weylAlgEquiv P x b * lamR := by
          conv_lhs => rw [frobenius_decomp P i r]
          rw [map_add (weylAlgEquiv P (x * s)), map_mul (weylAlgEquiv P (x * s)),
            hinv_xs a ha, hinv_xs b hb, weylAlgEquiv_mul,
            weylAlgEquiv_ofIdx_halfCoroot, map_neg]; ring
        have heq : E'.rsmul (mkE' (E.lsmul (-lamR) e) e) r =
            E'.lsmul (weylAlgEquiv P (x * s) r) (mkE' (E.lsmul (-lamR) e) e) := by
          refine Prod.ext ?_ ?_
          · change E.rsmul (E.lsmul (-lamR) e) a + E.rsmul e (halfCoroot P i ^ 2 * b) =
              E.lsmul (weylAlgEquiv P (x * s) r) (E.lsmul (-lamR) e)
            rw [hinv_act _ a ha, hinv_act e _ hsq, ← E.lsmul_mul, ← E.lsmul_mul,
              ← E.add_lsmul, hr_dec, map_mul, sq, map_mul]; congr 1; ring
          · change E.rsmul (E.lsmul (-lamR) e) b + E.rsmul e a =
              E.lsmul (weylAlgEquiv P (x * s) r) e
            rw [hinv_act _ b hb, hinv_act e a ha, ← E.lsmul_mul, ← E.add_lsmul, hr_dec]
            congr 1; ring
        rw [heq, locMap_lsmul]
      have hlamK : algebraMap (soergelRing F N) (soergelFrac F N) (2 * lamR) ≠ 0 := fun h ↦ by
        have h0 : (2 : soergelRing F N) * lamR = 0 :=
          IsFractionRing.injective (soergelRing F N) (soergelFrac F N) (h.trans (map_zero _).symm)
        exact weylAlgEquiv_halfCoroot_ne_zero P x i ((mul_eq_zero.mp h0).resolve_left h2R)
      let ePlus : E := p.1 + E.lsmul lamR p.2
      let eMinus : E := E.lsmul lamR p.2 - p.1
      have h2p : E'.lsmul (2 * lamR) p =
          mkE' (E.lsmul lamR ePlus) ePlus + mkE' (E.lsmul (-lamR) eMinus) eMinus := by
        refine Prod.ext ?_ ?_
        · change E.lsmul (2 * lamR) p.1 =
            E.lsmul lamR (p.1 + E.lsmul lamR p.2) + E.lsmul (-lamR) (E.lsmul lamR p.2 - p.1)
          rw [E.lsmul_add, E.lsmul_sub, ← E.lsmul_mul, ← E.lsmul_mul,
            show (2 : soergelRing F N) * lamR = lamR + lamR by ring, E.add_lsmul,
            neg_mul, hneg_lsmul, hneg_lsmul]; abel
        · change E.lsmul (2 * lamR) p.2 = (p.1 + E.lsmul lamR p.2) + (E.lsmul lamR p.2 - p.1)
          rw [show (2 : soergelRing F N) * lamR = lamR + lamR by ring, E.add_lsmul]; abel
      have h1 : locMap E' (mkE' (E.lsmul lamR ePlus) ePlus) ∈ eigenspace P E' x := by
        have hm : mkE' (E.lsmul lamR ePlus) ePlus ∈ supportSubmodule P E' {x} :=
          (hmem_x (mkE' (E.lsmul lamR ePlus) ePlus)).mpr rfl
        rwa [mem_supportSubmodule_iff, iSup_singleton] at hm
      have hsum_mem : algebraMap (soergelRing F N) (soergelFrac F N) (2 * lamR) • locMap E' p ∈
          eigenspace P E' x ⊔ eigenspace P E' (x * s) := by
        rw [← locMap_lsmul, h2p, locMap_add]
        exact Submodule.add_mem_sup h1 (hsub_s eMinus)
      have := Submodule.smul_mem _ (algebraMap (soergelRing F N) (soergelFrac F N) (2 * lamR))⁻¹
        hsum_mem
      rwa [inv_smul_smul₀ hlamK] at this
    ext p; simp only [mem_supportSubmodule_iff, iSup_singleton]
    have hxs_ne : x ≠ x * s := fun h ↦ by
      have hs1 : s = 1 := by simpa using congrArg (x⁻¹ * ·) h.symm
      have h0 := weylAlgEquiv_ofIdx_halfCoroot P i
      rw [show RootPairing.weylGroup.ofIdx P i = 1 from hs1, weylAlgEquiv_one] at h0
      have hhc : halfCoroot P i = 0 := (mul_eq_zero.mp (by
        rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr h0)).resolve_left h2R
      have := weylAlgEquiv_halfCoroot_ne_zero P 1 i
      rw [hhc, map_zero] at this; exact this rfl
    constructor
    · intro hp
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hE'_supp p)
      have hv_in_compl : v ∈ ⨆ (w : P.weylGroup) (_ : w ≠ x * s), eigenspace P E' w := by
        rw [show v = locMap E' p - u by rw [← huv]; abel]
        have hle : (⨆ w ∈ ({x * s}ᶜ : Set P.weylGroup), eigenspace P E' w) ≤
            ⨆ (w : P.weylGroup) (_ : w ≠ x * s), eigenspace P E' w :=
          iSup₂_le fun w hw ↦ le_iSup₂_of_le w hw le_rfl
        exact Submodule.sub_mem _ (hle hp)
          (Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem hxs_ne hu))
      have hv0 : v = 0 := Submodule.disjoint_def.mp
        ((iSupIndep_def.mp (eigenspace_iSupIndep P E')) (x * s)) v hv hv_in_compl
      rwa [← huv, hv0, add_zero]
    · intro hp; exact Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem hxs_ne hp)
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · let fromM : ((GradedRModule.ofBimodule E).shift (-1)) → E := id
    exact
      { toLinearEquiv :=
          { toFun e := ⟨mkE' (E.lsmul lamR (fromM e)) (fromM e), (hmem_x _).mpr rfl⟩
            invFun p := p.1.2
            map_add' a b := Subtype.ext (Prod.ext (E.lsmul_add lamR (fromM a) (fromM b)) rfl)
            map_smul' r e := Subtype.ext (Prod.ext (by
              change E.lsmul lamR (E.lsmul r (fromM e)) = E.lsmul r (E.lsmul lamR (fromM e))
              rw [← E.lsmul_mul, ← E.lsmul_mul, mul_comm]) rfl)
            left_inv _ := rfl
            right_inv p := Subtype.ext (Prod.ext ((hmem_x p.1).mp p.2).symm rfl) }
        map_piece_iff' {k e} := by
          rw [GradedRModule.shift_piece]
          have hsub : (⟨mkE' (E.lsmul lamR (fromM e)) (fromM e), (hmem_x _).mpr rfl⟩ :
              supportSub P E' hT' hW' {x}) ∈ (supportSub P E' hT' hW' {x}).piece k ↔
              mkE' (E.lsmul lamR (fromM e)) (fromM e) ∈ E'.piece k :=
            TauCeti.InternalGrading.mem_submodule_piece E'.grading (supportSubmodule P E' {x}) _
          have hfrob : mkE' (E.lsmul lamR (fromM e)) (fromM e) ∈ E'.piece k ↔
              E.lsmul lamR (fromM e) ∈ E.piece (k + 1) ∧ fromM e ∈ E.piece (k + -1) :=
            frob_piece_iff P E i k (E.lsmul lamR (fromM e), fromM e)
          exact (hsub.trans hfrob).trans ⟨fun h ↦ h.2, fun he ↦ ⟨by
            have h := E.lsmul_mem hlamR_deg he
            rwa [show 2 + (k + -1) = k + 1 by omega] at h, he⟩⟩ }
  · let fromM1 : ((GradedRModule.ofBimodule E).shift 1) → E := id
    let φ : LeftMod E' →ₗ[soergelRing F N] LeftMod E :=
      { toFun p := p.1 - E.lsmul lamR p.2
        map_add' p q := by
          change (p.1 + q.1) - E.lsmul lamR (p.2 + q.2) =
            (p.1 - E.lsmul lamR p.2) + (q.1 - E.lsmul lamR q.2)
          rw [E.lsmul_add]; abel
        map_smul' r p := by
          change E.lsmul r p.1 - E.lsmul lamR (E.lsmul r p.2) =
            E.lsmul r (p.1 - E.lsmul lamR p.2)
          rw [E.lsmul_sub, ← E.lsmul_mul, ← E.lsmul_mul, mul_comm] }
    have hker : ∀ p : E', φ p = 0 ↔ p ∈ supportSubmodule P E' {x * s}ᶜ := fun p ↦ by
      rw [hcompl, hmem_x]; exact sub_eq_zero
    let U := supportSubmodule P E' {x * s}ᶜ
    let mkQ := U.mkQ
    let ψ : (GradedRModule.ofBimodule (supportQuot P E' hT' hW' {x * s})) →ₗ[soergelRing F N]
        ((GradedRModule.ofBimodule E).shift 1) :=
      { toFun := Submodule.liftQ U (φ.restrictScalars F) (fun p hp ↦ (hker p).mpr hp)
        map_add' x y := map_add _ x y
        map_smul' r x := Quotient.inductionOn' x fun p ↦ φ.map_smul r p }
    let ψInv : ((GradedRModule.ofBimodule E).shift 1) →ₗ[soergelRing F N]
        (GradedRModule.ofBimodule (supportQuot P E' hT' hW' {x * s})) :=
      { toFun e := mkQ (mkE' (fromM1 e) 0)
        map_add' a b := by
          change mkQ (mkE' (fromM1 a + fromM1 b) 0) =
            mkQ (mkE' (fromM1 a) 0) + mkQ (mkE' (fromM1 b) 0)
          rw [← map_add]; congr 1
          exact Prod.ext rfl (add_zero 0).symm
        map_smul' r e := by
          change mkQ (mkE' (E.lsmul r (fromM1 e)) 0) = mkQ (E'.lsmul r (mkE' (fromM1 e) 0))
          congr 1; exact Prod.ext rfl (E.lsmul_zero_right r).symm }
    have hdiff_mem : ∀ p : E', mkE' (p.1 - E.lsmul lamR p.2) 0 - p ∈ U := fun p ↦ by
      rw [← hker]
      change (p.1 - E.lsmul lamR p.2 - p.1) - E.lsmul lamR (0 - p.2) = 0
      rw [zero_sub, E.lsmul_neg]; abel
    exact
      { toLinearEquiv :=
          LinearEquiv.ofLinearMap ψ ψInv
            (LinearMap.ext fun e ↦ by
              change fromM1 e - E.lsmul lamR 0 = fromM1 e; rw [E.lsmul_zero_right, sub_zero])
            (LinearMap.ext fun q ↦ Quotient.inductionOn' q fun p ↦ by
              change mkQ (mkE' (p.1 - E.lsmul lamR p.2) 0) = mkQ p
              exact (Submodule.Quotient.eq U).mpr (hdiff_mem p))
        map_piece_iff' {k q} := Quotient.inductionOn' q fun p ↦ by
          rw [GradedRModule.shift_piece]
          change (p.1 - E.lsmul lamR p.2 : E) ∈ E.piece (k + 1) ↔
            mkQ p ∈ (E'.grading.quotient U _).piece k
          rw [TauCeti.InternalGrading.quotient_piece]
          constructor
          · intro hp
            refine ⟨mkE' (p.1 - E.lsmul lamR p.2) 0, ?_,
              (Submodule.Quotient.eq U).mpr (hdiff_mem p)⟩
            exact (frob_piece_iff P E i k (p.1 - E.lsmul lamR p.2, 0)).mpr
              ⟨hp, Submodule.zero_mem _⟩
          · rintro ⟨a, ha, hap⟩
            change a ∈ E'.piece k at ha
            rw [frob_piece_iff] at ha
            have h0 : φ (toLeftMod p) - φ (toLeftMod a) = 0 := by
              rw [← φ.map_sub]
              exact (hker (p - a)).mpr ((Submodule.Quotient.eq U).mp hap.symm)
            have heq : p.1 - E.lsmul lamR p.2 = a.1 - E.lsmul lamR a.2 := sub_eq_zero.mp h0
            rw [heq]
            exact Submodule.sub_mem _ ha.1 (by
              have h := E.lsmul_mem hlamR_deg ha.2
              rwa [show 2 + (k + -1) = k + 1 by omega] at h) }

end SupportFunctors

end SoergelBimodule
