/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
public import PaperLib.NumberTheory.AdelicTheta.Sec2_3.SLocalIdeles
public import PaperLib.NumberTheory.AdelicTheta.Sec2_4_3.SchwartzBruhat
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.LocallyConvex.Bounded
public import TauCeti.NumberTheory.LFunctions.Theta.Gaussian

import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Module.LocallyConvex
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# `S`-Local Schwartz–Bruhat Space `𝓢(A_{F,S})`

For a number field `F` and a finite set `S` of finite places of `F`, this module provides the
`S`-local Schwartz–Bruhat space `𝓢(A_{F,S})` (`NumberField.SLocalSchwartz F S`), unified onto the
canonical strict LF-space carrier `NumberField.AdelicTheta.Sec243.SLocalSchwartz F S`.

The finite `S`-adic factor `A_{F,S}^f = ∏_{v ∈ S} F_v` is filtered by compact open additive
subgroups `U_m ≤ K_m ≤ A_{F,S}^f`:

- `K_m = {y ∈ A_{F,S}^f | ∀ v ∈ S, Valued.v (y v) ≤ exp m}` (`sLocalFiniteBall F S m`),
- `U_m = {y ∈ A_{F,S}^f | ∀ v ∈ S, Valued.v (y v) ≤ exp (-m)}` (`sLocalFiniteOpenSubgroup F S m`).

An element `f ∈ 𝓢(A_{F,S})` is evaluated on `(x, y) ∈ A_{F,S} = F_∞ × A_{F,S}^f` via
`f (x, y) = f.slice y (archToMixed F x)`, where `f.slice = f.toFun : A_{F,S}^f → 𝓢(mixedSpace F, ℂ)`
vanishes outside some `K_m` and is `U_m`-translation-invariant. The module equips `SLocalSchwartz`
with its `FunLike` coercion to `SLocalAdeleRing F S → ℂ`, `PolynormableSpace ℂ` structure, explicit
ball-supremum seminorms on each Fréchet step `SLocalSchwartzStep F S m`, pure-tensor and Gaussian
constructors, and the Dieudonné–Schwartz boundedness characterization.

## Main declarations

- `NumberField.sLocalFiniteBall`, `NumberField.sLocalFiniteOpenSubgroup`,
  `NumberField.isCompact_sLocalFiniteBall`, `NumberField.isOpen_sLocalFiniteOpenSubgroup`
- `NumberField.SLocalSchwartz`: transparent compatibility alias for
  `NumberField.AdelicTheta.Sec243.SLocalSchwartz`, equipped with `FunLike`, `PolynormableSpace ℂ`,
  and the slice / evaluation API.
- `NumberField.SLocalSchwartzStep`: compatibility alias for the `m`-th Fréchet level
  `NumberField.AdelicTheta.Sec243.SLocalSchwartzLevel` with `stepSeminormFamily` and
  `WithSeminorms`.
- `NumberField.SLocalSchwartz.isVonNBounded_characterization`: Dieudonné–Schwartz boundedness
  characterization for `𝓢(A_{F,S})`.
- `NumberField.SLocalSchwartz.ofPureTensor`, `NumberField.SLocalSchwartz.standardGaussian`:
  pure-tensor and Gaussian Schwartz–Bruhat constructors (with non-vacuity witness).

## References

- F. Bruhat, *Distributions sur un groupe localement compact et applications à l'étude des
  représentations des groupes `p`-adiques*, Bull. Soc. Math. France **89** (1961), 43–75.
- J. Dieudonné and L. Schwartz, *La dualité dans les espaces `(ℱ)` et `(ℒℱ)`*,
  Ann. Inst. Fourier **1** (1949), 61–101.
- A. Weil, *Basic Number Theory*, Chapter VII.
-/

public section
noncomputable section

open Bornology Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  NumberField.mixedEmbedding TauCeti Topology
open scoped NNReal NumberField SchwartzMap WithZero

-- Infinite places carry no computable real/complex decidability; matching Mathlib's `mixedSpace`
-- instances supplies `Fintype` on subtypes of `InfinitePlace F`.
attribute [local instance 10] Classical.propDecidable

namespace NumberField

variable (F : Type*) [Field F] [NumberField F]
variable (S : Finset (HeightOneSpectrum (𝓞 F)))

/-! ### Compact Open Subgroup Filtration on `A_{F,S}^f = ∏_{v ∈ S} F_v` -/

/-- The compact open ball `K_m = {y ∈ A_{F,S}^f | ∀ v ∈ S, Valued.v (y v) ≤ exp m}` as an
additive subgroup of `SLocalFiniteAdeleRing F S`. -/
@[expose]
def sLocalFiniteBall (m : ℕ) : AddSubgroup (SLocalFiniteAdeleRing F S) where
  carrier := NumberField.AdelicTheta.Sec243.sLocalCompactBall F S m
  zero_mem' := NumberField.AdelicTheta.Sec243.zero_mem_sLocalCompactBall F S m
  add_mem' ha hb := NumberField.AdelicTheta.Sec243.add_mem_sLocalCompactBall F S ha hb
  neg_mem' {a} ha v := by simpa using ha v

/-- The compact open subgroup `U_m = {y ∈ A_{F,S}^f | ∀ v ∈ S, Valued.v (y v) ≤ exp (-m)}` of
`SLocalFiniteAdeleRing F S`, matching `NumberField.AdelicTheta.Sec243.sLocalCompactSubgroup`. -/
@[expose]
def sLocalFiniteOpenSubgroup (m : ℕ) : AddSubgroup (SLocalFiniteAdeleRing F S) :=
  NumberField.AdelicTheta.Sec243.sLocalCompactSubgroup F S m

@[simp]
theorem mem_sLocalFiniteBall_iff (m : ℕ) (y : SLocalFiniteAdeleRing F S) :
    y ∈ sLocalFiniteBall F S m ↔ ∀ v : S, Valued.v (y v) ≤ WithZero.exp (m : ℤ) :=
  Iff.rfl

@[simp]
theorem mem_sLocalFiniteOpenSubgroup_iff (m : ℕ) (y : SLocalFiniteAdeleRing F S) :
    y ∈ sLocalFiniteOpenSubgroup F S m ↔ ∀ v : S, Valued.v (y v) ≤ WithZero.exp (-(m : ℤ)) :=
  Iff.rfl

theorem sLocalFiniteBall_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    sLocalFiniteBall F S m₁ ≤ sLocalFiniteBall F S m₂ :=
  NumberField.AdelicTheta.Sec243.sLocalCompactBall_mono F S h

theorem sLocalFiniteOpenSubgroup_anti {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    sLocalFiniteOpenSubgroup F S m₂ ≤ sLocalFiniteOpenSubgroup F S m₁ :=
  NumberField.AdelicTheta.Sec243.sLocalCompactSubgroup_antitone F S h

theorem sLocalFiniteOpenSubgroup_le_ball (m : ℕ) :
    sLocalFiniteOpenSubgroup F S m ≤ sLocalFiniteBall F S m :=
  NumberField.AdelicTheta.Sec243.sLocalCompactSubgroup_le_ball F S m

/-- Every element of `A_{F,S}^f` lies in `K_m` for sufficiently large `m`. -/
theorem exists_mem_sLocalFiniteBall (y : SLocalFiniteAdeleRing F S) :
    ∃ m : ℕ, y ∈ sLocalFiniteBall F S m := by
  classical
  let k : S → ℕ := fun v ↦
    if Valued.v (y v) = 0 then 0 else (WithZero.log (Valued.v (y v))).toNat
  let m : ℕ := Finset.univ.sup k
  refine ⟨m, fun v ↦ ?_⟩
  by_cases hv : Valued.v (y v) = 0
  · rw [hv]; exact zero_le
  · have hle : k v ≤ m := Finset.le_sup (Finset.mem_univ v)
    have hlog : WithZero.log (Valued.v (y v)) ≤ (m : ℤ) := by
      have h1 : WithZero.log (Valued.v (y v)) ≤ (k v : ℤ) := by
        simp only [k, hv, ↓reduceIte]
        exact Int.self_le_toNat _
      exact h1.trans (by exact_mod_cast hle)
    rw [← WithZero.exp_log hv]
    exact WithZero.exp_le_exp.mpr hlog

theorem isOpen_sLocalFiniteBall (m : ℕ) :
    IsOpen (sLocalFiniteBall F S m : Set (SLocalFiniteAdeleRing F S)) := by
  have hset : (sLocalFiniteBall F S m : Set (SLocalFiniteAdeleRing F S)) =
      Set.univ.pi fun v : S ↦ {x : v.1.adicCompletion F | Valued.v x ≤ WithZero.exp (m : ℤ)} := by
    ext y; simp [mem_sLocalFiniteBall_iff]
  rw [hset]
  exact isOpen_set_pi Set.finite_univ fun v _ ↦
    v.1.isOpen_setOf_valued_le (K := F) WithZero.exp_ne_zero

theorem isCompact_sLocalFiniteBall (m : ℕ) :
    IsCompact (sLocalFiniteBall F S m : Set (SLocalFiniteAdeleRing F S)) :=
  NumberField.AdelicTheta.Sec243.isCompact_sLocalCompactBall F S m

theorem isOpen_sLocalFiniteOpenSubgroup (m : ℕ) :
    IsOpen (sLocalFiniteOpenSubgroup F S m : Set (SLocalFiniteAdeleRing F S)) :=
  NumberField.AdelicTheta.Sec243.isOpen_sLocalCompactSubgroup F S m

theorem isCompact_sLocalFiniteOpenSubgroup (m : ℕ) :
    IsCompact (sLocalFiniteOpenSubgroup F S m : Set (SLocalFiniteAdeleRing F S)) :=
  (isCompact_sLocalFiniteBall F S m).of_isClosed_subset
    (AddSubgroup.isClosed_of_isOpen (sLocalFiniteOpenSubgroup F S m)
      (isOpen_sLocalFiniteOpenSubgroup F S m))
    (sLocalFiniteOpenSubgroup_le_ball F S m)

/-- For any `k, m : ℕ`, the compact set `K_k` is covered by finitely many translates of the open
subgroup `U_m`. -/
theorem exists_finset_cover_sLocalFiniteBall (k m : ℕ) :
    ∃ T : Finset (SLocalFiniteAdeleRing F S),
      (∀ y ∈ T, y ∈ sLocalFiniteBall F S k) ∧
      ∀ y ∈ sLocalFiniteBall F S k, ∃ t ∈ T, y - t ∈ sLocalFiniteOpenSubgroup F S m := by
  classical
  have hcomp := isCompact_sLocalFiniteBall F S k
  have hopen := isOpen_sLocalFiniteOpenSubgroup F S m
  let U : SLocalFiniteAdeleRing F S → Set (SLocalFiniteAdeleRing F S) :=
    fun t ↦ (fun y ↦ y - t) ⁻¹' (sLocalFiniteOpenSubgroup F S m : Set (SLocalFiniteAdeleRing F S))
  have hU_open (t : SLocalFiniteAdeleRing F S) : IsOpen (U t) :=
    hopen.preimage (continuous_id.sub continuous_const)
  have hcover : (sLocalFiniteBall F S k : Set (SLocalFiniteAdeleRing F S)) ⊆
      ⋃ t ∈ (sLocalFiniteBall F S k : Set (SLocalFiniteAdeleRing F S)), U t := by
    intro y hy
    exact Set.mem_biUnion hy (by simp [U])
  obtain ⟨T, hT_sub, hT_fin, hT_cover⟩ :=
    hcomp.elim_finite_subcover_image (fun t _ ↦ hU_open t) hcover
  refine ⟨hT_fin.toFinset, fun y hy ↦ hT_sub (hT_fin.mem_toFinset.mp hy), fun y hy ↦ ?_⟩
  obtain ⟨t, ht, hyt⟩ := Set.mem_iUnion₂.mp (hT_cover hy)
  exact ⟨t, hT_fin.mem_toFinset.mpr ht, hyt⟩

/-! ### The `S`-Local Schwartz–Bruhat Space `𝓢(A_{F,S})` -/

/-- The canonical archimedean ring isomorphism `F_∞ ≃+* mixedSpace F`
(shorthand for `InfiniteAdeleRing.ringEquiv_mixedSpace F`). -/
abbrev archToMixed : InfiniteAdeleRing F ≃+* mixedSpace F :=
  InfiniteAdeleRing.ringEquiv_mixedSpace F

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- **The `S`-local Schwartz–Bruhat space `𝓢(A_{F,S})`**, unified onto the canonical
`NumberField.AdelicTheta.Sec243.SLocalSchwartz` carrier. -/
abbrev SLocalSchwartz : Type _ :=
  NumberField.AdelicTheta.Sec243.SLocalSchwartz F S

namespace SLocalSchwartz

variable {F S}

/-- For each finite `S`-adele `y`, the archimedean Schwartz slice on `mixedSpace F`. -/
abbrev slice (f : SLocalSchwartz F S) : SLocalFiniteAdeleRing F S → 𝓢(mixedSpace F, ℂ) :=
  f.toFun

theorem slice_def (f : SLocalSchwartz F S) : f.slice = f.toFun := rfl

/-- Level condition compatibility projection: every `f ∈ 𝓢(A_{F,S})` is supported in some `K_m`
and invariant under translation by `U_m`. -/
theorem exists_level (f : SLocalSchwartz F S) :
    ∃ m : ℕ,
      (∀ y, y ∉ sLocalFiniteBall F S m → f.slice y = 0) ∧
      (∀ y u, u ∈ sLocalFiniteOpenSubgroup F S m → f.slice (y + u) = f.slice y) :=
  NumberField.AdelicTheta.Sec243.SLocalSchwartz.exists_level f

/-- Evaluation of `f ∈ 𝓢(A_{F,S})` at an `S`-local adele `a = (x, y) ∈ A_{F,S}`. -/
instance instFunLike : FunLike (SLocalSchwartz F S) (SLocalAdeleRing F S) ℂ where
  coe f a := f.slice a.2 (archToMixed F a.1)
  coe_injective f g h := by
    classical
    ext y z
    have hval := congrFun h ((archToMixed F).symm z, y)
    dsimp only [slice] at hval
    rwa [RingEquiv.apply_symm_apply] at hval

@[simp]
theorem apply_mk (f : SLocalSchwartz F S) (x : InfiniteAdeleRing F)
    (y : SLocalFiniteAdeleRing F S) :
    f (x, y) = f.slice y (archToMixed F x) :=
  rfl

theorem apply_eq_zero_of_not_mem (f : SLocalSchwartz F S) {m : ℕ}
    (hsupp : ∀ y, y ∉ sLocalFiniteBall F S m → f.slice y = 0)
    (x : InfiniteAdeleRing F) {y : SLocalFiniteAdeleRing F S}
    (hy : y ∉ sLocalFiniteBall F S m) : f (x, y) = 0 := by
  rw [apply_mk, hsupp y hy]
  rfl

theorem ext_slice {f g : SLocalSchwartz F S} (h : ∀ y, f.slice y = g.slice y) : f = g := by
  ext y z
  exact congrFun (congrArg DFunLike.coe (h y)) z

theorem ext {f g : SLocalSchwartz F S} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Every `f ∈ 𝓢(A_{F,S})` is continuous on `A_{F,S} = F_∞ × A_{F,S}^f`. -/
theorem continuous (f : SLocalSchwartz F S) : Continuous f := by
  classical
  obtain ⟨m, _, hinv⟩ := f.exists_level
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩
  let V : Set (SLocalFiniteAdeleRing F S) :=
    (fun y ↦ y - y₀) ⁻¹' (sLocalFiniteOpenSubgroup F S m : Set (SLocalFiniteAdeleRing F S))
  have hV_open : IsOpen V :=
    (isOpen_sLocalFiniteOpenSubgroup F S m).preimage (continuous_id.sub continuous_const)
  have hy₀V : y₀ ∈ V := by simp [V]
  have heq : ∀ᶠ p : SLocalAdeleRing F S in 𝓝 (x₀, y₀),
      f p = f.slice y₀ (archToMixed F p.1) := by
    filter_upwards [(isOpen_univ.prod hV_open).mem_nhds ⟨trivial, hy₀V⟩] with ⟨x, y⟩ ⟨_, hy⟩
    have hdiff : y - y₀ ∈ sLocalFiniteOpenSubgroup F S m := hy
    have hslice : f.slice y = f.slice y₀ := by
      simpa [add_sub_cancel] using hinv y₀ (y - y₀) hdiff
    rw [apply_mk, hslice]
  have hcont : Continuous fun p : SLocalAdeleRing F S ↦ f.slice y₀ (archToMixed F p.1) :=
    (f.slice y₀).continuous.comp
      ((InfiniteAdeleRing.continuous_ringEquiv_mixedSpace F).comp continuous_fst)
  exact hcont.continuousAt.congr (Filter.EventuallyEq.symm heq)

theorem slice_zero (y : SLocalFiniteAdeleRing F S) :
    (0 : SLocalSchwartz F S).slice y = 0 := rfl

theorem slice_add (f g : SLocalSchwartz F S) (y : SLocalFiniteAdeleRing F S) :
    (f + g).slice y = f.slice y + g.slice y := rfl

theorem slice_neg (f : SLocalSchwartz F S) (y : SLocalFiniteAdeleRing F S) :
    (-f).slice y = -f.slice y := rfl

theorem slice_sub (f g : SLocalSchwartz F S) (y : SLocalFiniteAdeleRing F S) :
    (f - g).slice y = f.slice y - g.slice y := rfl

theorem slice_smul_complex (c : ℂ) (f : SLocalSchwartz F S)
    (y : SLocalFiniteAdeleRing F S) :
    (c • f).slice y = c • f.slice y := rfl

theorem slice_smul_real (r : ℝ) (f : SLocalSchwartz F S)
    (y : SLocalFiniteAdeleRing F S) :
    (r • f).slice y = r • f.slice y := rfl

@[simp] theorem zero_apply (a : SLocalAdeleRing F S) : (0 : SLocalSchwartz F S) a = 0 := by
  classical
  cases a
  rw [apply_mk, slice_zero, _root_.zero_apply]

@[simp] theorem add_apply (f g : SLocalSchwartz F S) (a : SLocalAdeleRing F S) :
    (f + g) a = f a + g a := by
  classical
  cases a
  rw [apply_mk, slice_add, _root_.add_apply, apply_mk, apply_mk]

@[simp] theorem neg_apply (f : SLocalSchwartz F S) (a : SLocalAdeleRing F S) :
    (-f) a = -f a := by
  classical
  cases a
  rw [apply_mk, slice_neg, _root_.neg_apply, apply_mk]

@[simp] theorem sub_apply (f g : SLocalSchwartz F S) (a : SLocalAdeleRing F S) :
    (f - g) a = f a - g a := by
  classical
  cases a
  rw [apply_mk, slice_sub, _root_.sub_apply, apply_mk, apply_mk]

@[simp] theorem smul_complex_apply (c : ℂ) (f : SLocalSchwartz F S)
    (a : SLocalAdeleRing F S) : (c • f) a = c • f a := by
  classical
  cases a
  rw [apply_mk, slice_smul_complex, _root_.smul_apply, apply_mk]

@[simp] theorem smul_real_apply (r : ℝ) (f : SLocalSchwartz F S)
    (a : SLocalAdeleRing F S) : (r • f) a = r • f a := by
  classical
  cases a
  rw [apply_mk, slice_smul_real, _root_.smul_apply, apply_mk]

/-- Construct a pure-tensor `S`-local Schwartz–Bruhat function `φ(x) · 1_{K_m}(y)` from an
archimedean Schwartz function `φ : 𝓢(mixedSpace F, ℂ)` and a level `m : ℕ`. -/
def ofPureTensor (m : ℕ) (φ : 𝓢(mixedSpace F, ℂ)) : SLocalSchwartz F S where
  toFun := fun y ↦ if y ∈ sLocalFiniteBall F S m then φ else 0
  exists_level := by
    refine ⟨m, fun y hy ↦ ite_eq_right hy, fun y u hu ↦ ?_⟩
    have huK : u ∈ sLocalFiniteBall F S m := sLocalFiniteOpenSubgroup_le_ball F S m hu
    have hiff : y + u ∈ sLocalFiniteBall F S m ↔ y ∈ sLocalFiniteBall F S m :=
      ⟨fun h ↦ by simpa [add_sub_cancel_right] using (sLocalFiniteBall F S m).sub_mem h huK,
       fun h ↦ (sLocalFiniteBall F S m).add_mem h huK⟩
    simp [hiff]

@[simp]
theorem slice_ofPureTensor (m : ℕ) (φ : 𝓢(mixedSpace F, ℂ)) (y : SLocalFiniteAdeleRing F S) :
    (ofPureTensor m φ).slice y = if y ∈ sLocalFiniteBall F S m then φ else 0 := by
  rfl

theorem ofPureTensor_apply (m : ℕ) (φ : 𝓢(mixedSpace F, ℂ))
    (x : InfiniteAdeleRing F) (y : SLocalFiniteAdeleRing F S) :
    ofPureTensor m φ (x, y) = if y ∈ sLocalFiniteBall F S m then φ (archToMixed F x) else 0 := by
  simp only [apply_mk, slice_ofPureTensor]
  split_ifs <;> rfl

/-- The canonical non-zero Schwartz–Bruhat test function on `A_{F,S}`: the standard archimedean
Gaussian paired with the indicator of `K_0 = ∏_{v ∈ S} 𝒪_v`. -/
def standardGaussian : SLocalSchwartz F S :=
  ofPureTensor 0 (TauCeti.LFunctions.archGaussianSchwartz (K := F) 1 (fun _ ↦ one_pos))

theorem standardGaussian_eq_gaussianSLocalSchwartz :
    standardGaussian (F := F) (S := S) =
      NumberField.AdelicTheta.Sec243.gaussianSLocalSchwartz F S := by
  ext y x
  have hmem : y ∈ sLocalFiniteBall F S 0 ↔
      y ∈ NumberField.AdelicTheta.Sec243.sLocalCompactSubgroup F S 0 := by
    rw [mem_sLocalFiniteBall_iff, NumberField.AdelicTheta.Sec243.mem_sLocalCompactSubgroup]
    simp
  change (if y ∈ sLocalFiniteBall F S 0 then
      TauCeti.LFunctions.archGaussianSchwartz (K := F) 1 (fun _ ↦ one_pos) else 0) x =
    (if y ∈ NumberField.AdelicTheta.Sec243.sLocalCompactSubgroup F S 0 then
      TauCeti.LFunctions.archGaussianSchwartz (K := F) 1 (fun _ ↦ zero_lt_one) else 0) x
  simp only [hmem]

theorem standardGaussian_apply (x : InfiniteAdeleRing F) (y : SLocalFiniteAdeleRing F S) :
    standardGaussian (F := F) (S := S) (x, y) =
      if y ∈ sLocalFiniteBall F S 0 then
        TauCeti.LFunctions.archGaussian 1 (archToMixed F x)
      else 0 := by
  rw [standardGaussian, ofPureTensor_apply]
  split_ifs
  · exact TauCeti.LFunctions.archGaussianSchwartz_apply 1 (fun _ ↦ one_pos) _
  · rfl

theorem standardGaussian_apply_zero :
    standardGaussian (F := F) (S := S) (0, 0) = 1 := by
  classical
  rw [standardGaussian, ofPureTensor_apply, ite_eq_left (zero_mem _), map_zero,
    TauCeti.LFunctions.archGaussianSchwartz_apply, TauCeti.LFunctions.archGaussian_zero]

theorem standardGaussian_ne_zero : (standardGaussian (F := F) (S := S)) ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : SLocalSchwartz F S ↦ f (0, 0)) h
  rw [standardGaussian_apply_zero, zero_apply] at h0
  exact one_ne_zero h0

end SLocalSchwartz

/-! ### Fréchet Steps `𝓢_m(A_{F,S})` and Locally Convex Inductive-Limit Topology -/

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- The `m`-th Fréchet step `𝓢_m(A_{F,S})`: the `ℂ`-submodule of `𝓢(A_{F,S})` consisting of
functions supported in `K_m` and invariant under `U_m`, unified onto
`NumberField.AdelicTheta.Sec243.SLocalSchwartzLevel`. -/
abbrev sLocalSchwartzStepSubmodule (m : ℕ) : Submodule ℂ (SLocalSchwartz F S) :=
  NumberField.AdelicTheta.Sec243.SLocalSchwartzLevel F S m

/-- The `m`-th step `𝓢_m(A_{F,S})` as a type, equipped with its subspace Fréchet topology. -/
abbrev SLocalSchwartzStep (m : ℕ) : Type _ :=
  sLocalSchwartzStepSubmodule F S m

namespace SLocalSchwartzStep

variable {F S}

/-- For any `f ∈ 𝓢(A_{F,S})`, the values of `f.slice y` over `y ∈ K_k` form a finite set, so
`sup_{y ∈ K_k} SchwartzMap.seminorm ℂ a b (f.slice y)` is achieved on a finite cover. -/
theorem bddAbove_seminorm_on_ball (f : SLocalSchwartz F S) (k a b : ℕ) :
    BddAbove ((fun y ↦ SchwartzMap.seminorm ℂ a b (f.slice y)) ''
      (sLocalFiniteBall F S k : Set (SLocalFiniteAdeleRing F S))) := by
  obtain ⟨m, _, hinv⟩ := f.exists_level
  obtain ⟨T, _, hT_cover⟩ := exists_finset_cover_sLocalFiniteBall F S k m
  have hT_ne : T.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    obtain ⟨t, ht, _⟩ := hT_cover 0 (zero_mem _)
    simp [hne] at ht
  refine ⟨T.sup' hT_ne (fun t ↦ SchwartzMap.seminorm ℂ a b (f.slice t)), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨t, ht, hyt⟩ := hT_cover y hy
  have hslice : f.slice y = f.slice t := by
    simpa [SLocalSchwartz.slice, add_sub_cancel] using hinv t (y - t) hyt
  dsimp only
  rw [hslice]
  exact Finset.le_sup' (fun t ↦ SchwartzMap.seminorm ℂ a b (f.slice t)) ht

/-- The global seminorm `q_{k,a,b}(f) = sup_{y ∈ K_k} SchwartzMap.seminorm ℂ a b (f.slice y)`
on `𝓢(A_{F,S})`. -/
def ballSeminorm (k a b : ℕ) : Seminorm ℂ (SLocalSchwartz F S) :=
  Seminorm.ofSMulLE
    (fun f : SLocalSchwartz F S ↦
      sSup ((fun y ↦ SchwartzMap.seminorm ℂ a b (f.slice y)) ''
        (sLocalFiniteBall F S k : Set (SLocalFiniteAdeleRing F S))))
    (by
      have himg : ((fun y ↦ SchwartzMap.seminorm ℂ a b ((0 : SLocalSchwartz F S).slice y)) ''
          (sLocalFiniteBall F S k : Set (SLocalFiniteAdeleRing F S))) = {0} := by
        ext r
        simp only [SLocalSchwartz.slice_zero, map_zero, Set.mem_image, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨0, zero_mem _, hr.symm⟩⟩
      rw [himg, csSup_singleton])
    (fun (f g : SLocalSchwartz F S) ↦ by
      have hne : ((fun y ↦ SchwartzMap.seminorm ℂ a b ((f + g).slice y)) ''
          (sLocalFiniteBall F S k : Set (SLocalFiniteAdeleRing F S))).Nonempty :=
        ⟨_, ⟨0, zero_mem _, rfl⟩⟩
      refine csSup_le hne ?_
      rintro _ ⟨y, hy, rfl⟩
      calc SchwartzMap.seminorm ℂ a b (f.slice y + g.slice y)
          ≤ SchwartzMap.seminorm ℂ a b (f.slice y) + SchwartzMap.seminorm ℂ a b (g.slice y) :=
            map_add_le_add _ _ _
        _ ≤ sSup ((fun y ↦ SchwartzMap.seminorm ℂ a b (f.slice y)) ''
              (sLocalFiniteBall F S k : Set (SLocalFiniteAdeleRing F S))) +
            sSup ((fun y ↦ SchwartzMap.seminorm ℂ a b (g.slice y)) ''
              (sLocalFiniteBall F S k : Set (SLocalFiniteAdeleRing F S))) :=
            add_le_add (le_csSup (bddAbove_seminorm_on_ball f k a b) ⟨y, hy, rfl⟩)
              (le_csSup (bddAbove_seminorm_on_ball g k a b) ⟨y, hy, rfl⟩))
    (fun (c : ℂ) (f : SLocalSchwartz F S) ↦ by
      have hne : ((fun y ↦ SchwartzMap.seminorm ℂ a b ((c • f).slice y)) ''
          (sLocalFiniteBall F S k : Set (SLocalFiniteAdeleRing F S))).Nonempty :=
        ⟨_, ⟨0, zero_mem _, rfl⟩⟩
      refine csSup_le hne ?_
      rintro _ ⟨y, hy, rfl⟩
      dsimp only
      rw [SLocalSchwartz.slice_smul_complex, map_smul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (le_csSup (bddAbove_seminorm_on_ball f k a b) ⟨y, hy, rfl⟩) (norm_nonneg c))

theorem ballSeminorm_apply (k a b : ℕ) (f : SLocalSchwartz F S) :
    ballSeminorm k a b f =
      sSup ((fun y ↦ SchwartzMap.seminorm ℂ a b (f.slice y)) ''
        (sLocalFiniteBall F S k : Set (SLocalFiniteAdeleRing F S))) := by
  unfold ballSeminorm Seminorm.ofSMulLE
  rfl

theorem le_ballSeminorm (k a b : ℕ) (f : SLocalSchwartz F S) {y : SLocalFiniteAdeleRing F S}
    (hy : y ∈ sLocalFiniteBall F S k) :
    SchwartzMap.seminorm ℂ a b (f.slice y) ≤ ballSeminorm k a b f := by
  rw [ballSeminorm_apply]
  exact le_csSup (bddAbove_seminorm_on_ball f k a b) ⟨y, hy, rfl⟩

theorem ballSeminorm_le_iff (k a b : ℕ) (f : SLocalSchwartz F S) {C : ℝ} (_hC : 0 ≤ C) :
    ballSeminorm k a b f ≤ C ↔
      ∀ y ∈ sLocalFiniteBall F S k, SchwartzMap.seminorm ℂ a b (f.slice y) ≤ C := by
  constructor
  · intro h y hy
    exact (le_ballSeminorm k a b f hy).trans h
  · intro h
    rw [ballSeminorm_apply]
    have hne : ((fun y ↦ SchwartzMap.seminorm ℂ a b (f.slice y)) ''
        (sLocalFiniteBall F S k : Set (SLocalFiniteAdeleRing F S))).Nonempty :=
      ⟨_, ⟨0, zero_mem _, rfl⟩⟩
    refine csSup_le hne ?_
    rintro _ ⟨y, hy, rfl⟩
    exact h y hy

/-- The defining family of seminorms on the `m`-th step `𝓢_m(A_{F,S})`:
`p_{m,(a,b)}(f) = sup_{y ∈ K_m} SchwartzMap.seminorm ℂ a b (f.slice y)`. -/
def stepSeminormFamily (m : ℕ) : SeminormFamily ℂ (SLocalSchwartzStep F S m) (ℕ × ℕ) :=
  fun p ↦ (ballSeminorm m p.1 p.2).comp (sLocalSchwartzStepSubmodule F S m).subtype

private theorem continuous_finset_sup' {α β : Type*} [TopologicalSpace α] {s : Finset β}
    (hs : s.Nonempty) (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous fun x ↦ s.sup' hs (fun b ↦ f b x) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons b t hb ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun x ↦ (Finset.cons b t hb).sup' hs (fun c ↦ f c x)) =
          fun x ↦ max (f b x) (t.sup' ht (fun c ↦ f c x)) := by
        funext x
        exact Finset.sup'_cons ht (fun c ↦ f c x)
      rw [heq]
      exact (hf b (Finset.mem_cons_self b t)).max
        (ih ht fun c hc ↦ hf c (Finset.mem_cons_of_mem hc))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simpa using hf b (Finset.mem_cons_self b ∅)

theorem withSeminorms (m : ℕ) :
    WithSeminorms (stepSeminormFamily (F := F) (S := S) m) := by
  classical
  let e := NumberField.AdelicTheta.Sec243.sLocalSchwartzLevelCLE F S m
  let _ : Fintype (NumberField.AdelicTheta.Sec243.SLocalFinQuot F S m) := Fintype.ofFinite _
  have hne : (Finset.univ : Finset (NumberField.AdelicTheta.Sec243.SLocalFinQuot F S m)).Nonempty :=
    ⟨⟨QuotientAddGroup.mk 0, ⟨0, NumberField.AdelicTheta.Sec243.zero_mem_sLocalCompactBall F S m,
      rfl⟩⟩, Finset.mem_univ _⟩
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  apply le_antisymm
  · refine le_iInf fun ⟨a, b⟩ ↦ ?_
    have heq : (stepSeminormFamily (F := F) (S := S) m (a, b) :
        SLocalSchwartzStep F S m → ℝ) = fun f ↦
        Finset.univ.sup' hne (fun q ↦ SchwartzMap.seminorm ℂ a b (e f q)) := by
      funext f
      apply le_antisymm
      · refine (ballSeminorm_le_iff m a b f.1
          (le_trans (apply_nonneg _ _) (Finset.le_sup'
            (fun q ↦ SchwartzMap.seminorm ℂ a b (e f q)) hne.choose_spec))).mpr fun y hy ↦ ?_
        let q : NumberField.AdelicTheta.Sec243.SLocalFinQuot F S m :=
          ⟨QuotientAddGroup.mk y, ⟨y, hy, rfl⟩⟩
        have hdiff : -y + NumberField.AdelicTheta.Sec243.sLocalFinQuotRep F S m q ∈
            NumberField.AdelicTheta.Sec243.sLocalCompactSubgroup F S m :=
          QuotientAddGroup.eq.mp (NumberField.AdelicTheta.Sec243.mk_sLocalFinQuotRep F S m q).symm
        have hrep : f.1.toFun (NumberField.AdelicTheta.Sec243.sLocalFinQuotRep F S m q) =
            f.1.toFun y := by
          rw [show NumberField.AdelicTheta.Sec243.sLocalFinQuotRep F S m q =
            y + (-y + NumberField.AdelicTheta.Sec243.sLocalFinQuotRep F S m q) by abel]
          exact f.2.2 y _ hdiff
        have hslice : f.1.slice y = e f q := hrep.symm
        rw [hslice]
        exact Finset.le_sup' (fun q ↦ SchwartzMap.seminorm ℂ a b (e f q)) (Finset.mem_univ q)
      · refine Finset.sup'_le hne _ fun q _ ↦ ?_
        exact le_ballSeminorm m a b f.1
          (NumberField.AdelicTheta.Sec243.sLocalFinQuotRep_mem F S m q)
    have hcont : Continuous (stepSeminormFamily (F := F) (S := S) m (a, b)) := by
      rw [heq]
      refine continuous_finset_sup' hne _ fun q _ ↦ ?_
      exact ((schwartz_withSeminorms ℂ (mixedSpace F) ℂ).continuous_seminorm (a, b)).comp
        ((continuous_apply q).comp e.continuous)
    have htend : Tendsto (stepSeminormFamily (F := F) (S := S) m (a, b)) (𝓝 0) (𝓝 0) := by
      have h0 : stepSeminormFamily (F := F) (S := S) m (a, b) 0 = 0 :=
        (stepSeminormFamily (F := F) (S := S) m (a, b)).map_zero'
      rw [← h0]
      exact (hcont.continuousAt (x := (0 : SLocalSchwartzStep F S m))).tendsto
    exact htend.le_comap
  · have hnhds_e : 𝓝 (0 : SLocalSchwartzStep F S m) =
        (𝓝 (0 : NumberField.AdelicTheta.Sec243.SLocalFinQuot F S m →
          𝓢(mixedSpace F, ℂ))).comap e := by
      have h0 := e.toHomeomorph.isInducing.nhds_eq_comap (x := (0 : SLocalSchwartzStep F S m))
      have he0 : (e.toHomeomorph : SLocalSchwartzStep F S m → _) 0 = 0 := map_zero e
      rw [he0] at h0
      exact h0
    rw [hnhds_e, nhds_pi, Filter.pi, Filter.comap_iInf]
    refine le_iInf fun q ↦ ?_
    rw [Filter.comap_comap, Pi.zero_apply]
    have hsch : 𝓝 (0 : 𝓢(mixedSpace F, ℂ)) =
        ⨅ i : ℕ × ℕ, (𝓝 0).comap (SchwartzMap.seminorm ℂ i.1 i.2) :=
      (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).mp
        (schwartz_withSeminorms ℂ (mixedSpace F) ℂ)
    rw [hsch, Filter.comap_iInf]
    refine le_iInf fun ⟨a, b⟩ ↦ iInf_le_of_le (a, b) ?_
    rw [Filter.comap_comap]
    intro s hs
    rw [Filter.mem_comap] at hs ⊢
    obtain ⟨t, ht, hts⟩ := hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht
    refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun f hf ↦ hts ?_⟩
    apply hball
    rw [Set.mem_preimage] at hf
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg _ _)] at hf
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    dsimp only [Function.comp_apply, Function.eval]
    rw [abs_of_nonneg (apply_nonneg _ _)]
    exact (le_ballSeminorm m a b f.1
      (NumberField.AdelicTheta.Sec243.sLocalFinQuotRep_mem F S m q)).trans_lt hf

/-- The canonical `ℂ`-linear inclusion `ι_m : 𝓢_m(A_{F,S}) →ₗ[ℂ] 𝓢(A_{F,S})`. -/
def toSchwartz (m : ℕ) : SLocalSchwartzStep F S m →ₗ[ℂ] SLocalSchwartz F S :=
  (sLocalSchwartzStepSubmodule F S m).subtype

/-- For every `k, m, a, b : ℕ`, the global seminorm `ballSeminorm k a b` pulls back continuously
to the `m`-th step `𝓢_m(A_{F,S})`. -/
theorem continuous_ballSeminorm_comp (m k a b : ℕ) :
    Continuous ((ballSeminorm (F := F) (S := S) k a b).comp (toSchwartz m)) := by
  classical
  have hle : (ballSeminorm (F := F) (S := S) k a b).comp (toSchwartz m) ≤
      stepSeminormFamily (F := F) (S := S) m (a, b) := by
    intro f
    refine (ballSeminorm_le_iff k a b f.1 (apply_nonneg _ _)).mpr fun y _ ↦ ?_
    by_cases hym : y ∈ sLocalFiniteBall F S m
    · exact le_ballSeminorm m a b f.1 hym
    · rw [SLocalSchwartz.slice_def, f.2.1 y hym, map_zero]
      exact apply_nonneg _ _
  exact Seminorm.continuous_of_le ((withSeminorms (F := F) (S := S) m).continuous_seminorm (a, b))
    hle

/-- Point evaluation `f ↦ ‖f (x, y)‖` defines a continuous seminorm on every step `𝓢_m(A_{F,S})`. -/
def evalSeminorm (x : InfiniteAdeleRing F) (y : SLocalFiniteAdeleRing F S) :
    Seminorm ℂ (SLocalSchwartz F S) :=
  (normSeminorm ℂ ℂ).comp
    ({ toFun := fun (f : SLocalSchwartz F S) ↦ f (x, y)
       map_add' := fun f g ↦ SLocalSchwartz.add_apply f g (x, y)
       map_smul' := fun c f ↦ SLocalSchwartz.smul_complex_apply c f (x, y) }
      : SLocalSchwartz F S →ₗ[ℂ] ℂ)

@[simp]
theorem evalSeminorm_apply (x : InfiniteAdeleRing F) (y : SLocalFiniteAdeleRing F S)
    (f : SLocalSchwartz F S) :
    evalSeminorm x y f = ‖f (x, y)‖ := by
  simp [evalSeminorm]

theorem continuous_evalSeminorm_comp (m : ℕ) (x : InfiniteAdeleRing F)
    (y : SLocalFiniteAdeleRing F S) :
    Continuous ((evalSeminorm x y).comp (toSchwartz m)) := by
  classical
  have hle : (evalSeminorm x y).comp (toSchwartz m) ≤
      stepSeminormFamily (F := F) (S := S) m (0, 0) := by
    intro f
    rw [Seminorm.comp_apply, evalSeminorm_apply]
    change ‖f.1 (x, y)‖ ≤ ballSeminorm m 0 0 f.1
    by_cases hym : y ∈ sLocalFiniteBall F S m
    · rw [SLocalSchwartz.apply_mk]
      exact (SchwartzMap.norm_le_seminorm ℂ (f.1.slice y) (archToMixed F x)).trans
        (le_ballSeminorm m 0 0 f.1 hym)
    · rw [SLocalSchwartz.apply_eq_zero_of_not_mem f.1 f.2.1 x hym, norm_zero]
      exact apply_nonneg _ _
  exact Seminorm.continuous_of_le ((withSeminorms (F := F) (S := S) m).continuous_seminorm (0, 0))
    hle

end SLocalSchwartzStep

/-! ### The Locally Convex LF-Space Topology on `𝓢(A_{F,S})` -/

namespace SLocalSchwartz

variable {F S}

/-- `𝓢(A_{F,S})` is polynormable over `ℂ`, inheriting its LF final topology from
`NumberField.AdelicTheta.Sec243.instUniformSpaceSLocalSchwartz`. -/
instance instPolynormableSpaceComplex : PolynormableSpace ℂ (SLocalSchwartz F S) :=
  TauCeti.FinalLocallyConvexTopology.polynormableSpace
    (NumberField.AdelicTheta.Sec243.sLocalLevelEmbed F S)

/-- Every Fréchet step inclusion `𝓢_m(A_{F,S}) ↪ 𝓢(A_{F,S})` is continuous for the LF-space
topology. -/
theorem continuous_stepToSchwartz (m : ℕ) :
    Continuous (SLocalSchwartzStep.toSchwartz (F := F) (S := S) m) :=
  continuous_subtype_val

/-- Universal continuity criterion for `ℂ`-seminorms on `𝓢(A_{F,S})`. -/
theorem continuous_seminorm_iff (q : Seminorm ℂ (SLocalSchwartz F S)) :
    Continuous q ↔ ∀ m : ℕ, Continuous (q.comp (SLocalSchwartzStep.toSchwartz m)) := by
  have htop := NumberField.AdelicTheta.Sec243.topologicalSpace_eq_finalLocallyConvexTopology_level
    F S
  have hiff := TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff
    (fun m : ℕ ↦ SLocalSchwartzStep.toSchwartz (F := F) (S := S) m) q
  convert hiff using 1
  exact Iff.of_eq (congrArg (fun t ↦ @Continuous _ _ t _ q) htop)

/-- Every ball-sup Schwartz seminorm `ballSeminorm k a b` is continuous on `𝓢(A_{F,S})`. -/
theorem continuous_ballSeminorm (k a b : ℕ) :
    Continuous (SLocalSchwartzStep.ballSeminorm (F := F) (S := S) k a b) :=
  (continuous_seminorm_iff _).mpr fun m ↦ SLocalSchwartzStep.continuous_ballSeminorm_comp m k a b

/-- Every point-evaluation seminorm `f ↦ ‖f (x, y)‖` is continuous on `𝓢(A_{F,S})`. -/
theorem continuous_evalSeminorm (x : InfiniteAdeleRing F) (y : SLocalFiniteAdeleRing F S) :
    Continuous (SLocalSchwartzStep.evalSeminorm (F := F) (S := S) x y) :=
  (continuous_seminorm_iff _).mpr fun m ↦ SLocalSchwartzStep.continuous_evalSeminorm_comp m x y

/-- Every continuous `ℂ`-seminorm is bounded above on every von Neumann bounded subset of
`𝓢(A_{F,S})`. -/
theorem bddAbove_of_isVonNBounded {B : Set (SLocalSchwartz F S)}
    (hB : Bornology.IsVonNBounded ℂ B) {q : Seminorm ℂ (SLocalSchwartz F S)}
    (hq : Continuous q) : BddAbove (q '' B) := by
  have hws := PolynormableSpace.withSeminorms ℂ (SLocalSchwartz F S)
  exact (hws.isVonNBounded_iff_seminorm_bddAbove.mp hB) ⟨q, hq⟩

/-- **Uniform compact support of bounded subsets in `𝓢(A_{F,S})`**. -/
theorem exists_support_level_of_isVonNBounded {B : Set (SLocalSchwartz F S)}
    (hB : Bornology.IsVonNBounded ℂ B) :
    ∃ m : ℕ, ∀ f ∈ B, ∀ y, y ∉ sLocalFiniteBall F S m → f.slice y = 0 := by
  obtain ⟨m, B₀, _, hsub⟩ :=
    NumberField.AdelicTheta.Sec243.isVonNBounded_iff_exists_level.mp hB
  refine ⟨m, fun f hf y hy ↦ ?_⟩
  obtain ⟨g, _, rfl⟩ := hsub hf
  exact g.2.1 y hy

/-- **Uniform smoothness (local constancy) level of bounded subsets in `𝓢(A_{F,S})`**. -/
theorem exists_smoothness_level_of_isVonNBounded {B : Set (SLocalSchwartz F S)}
    (hB : Bornology.IsVonNBounded ℂ B) :
    ∃ m : ℕ, ∀ f ∈ B, ∀ y u, u ∈ sLocalFiniteOpenSubgroup F S m → f.slice (y + u) = f.slice y := by
  obtain ⟨m, B₀, _, hsub⟩ :=
    NumberField.AdelicTheta.Sec243.isVonNBounded_iff_exists_level.mp hB
  refine ⟨m, fun f hf y u hu ↦ ?_⟩
  obtain ⟨g, _, rfl⟩ := hsub hf
  exact g.2.2 y u hu

/-- **Dieudonné–Schwartz boundedness characterization for `𝓢(A_{F,S})`**:
Every von Neumann bounded subset `B ⊆ 𝓢(A_{F,S})` lies in a single step `𝓢_m(A_{F,S})` and is
uniformly bounded in every archimedean Schwartz seminorm:
1. `∃ m : ℕ` such that every `f ∈ B` is supported in `K_m` and invariant under `U_m`;
2. for every `(a, b) : ℕ × ℕ`, there exists `C ≥ 0` such that
   `SchwartzMap.seminorm ℂ a b (f.slice y) ≤ C` for all `f ∈ B` and all `y ∈ A_{F,S}^f`. -/
theorem isVonNBounded_characterization {B : Set (SLocalSchwartz F S)}
    (hB : Bornology.IsVonNBounded ℂ B) :
    ∃ m : ℕ,
      (∀ f ∈ B, ∀ y, y ∉ sLocalFiniteBall F S m → f.slice y = 0) ∧
      (∀ f ∈ B, ∀ y u, u ∈ sLocalFiniteOpenSubgroup F S m → f.slice (y + u) = f.slice y) ∧
      (∀ a b : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ f ∈ B, ∀ y : SLocalFiniteAdeleRing F S,
          SchwartzMap.seminorm ℂ a b (f.slice y) ≤ C) := by
  obtain ⟨m, B₀, _, hsub⟩ :=
    NumberField.AdelicTheta.Sec243.isVonNBounded_iff_exists_level.mp hB
  refine ⟨m,
    fun f hf y hy ↦ by obtain ⟨g, _, rfl⟩ := hsub hf; exact g.2.1 y hy,
    fun f hf y u hu ↦ by obtain ⟨g, _, rfl⟩ := hsub hf; exact g.2.2 y u hu,
    fun a b ↦ ?_⟩
  obtain ⟨M, hM⟩ := bddAbove_of_isVonNBounded hB (continuous_ballSeminorm m a b)
  refine ⟨max M 0, le_max_right _ _, fun f hf y ↦ ?_⟩
  by_cases hym : y ∈ sLocalFiniteBall F S m
  · exact ((SLocalSchwartzStep.le_ballSeminorm m a b f hym).trans (hM ⟨f, hf, rfl⟩)).trans
      (le_max_left _ _)
  · obtain ⟨g, _, rfl⟩ := hsub hf
    rw [SLocalSchwartz.slice_def, Submodule.coe_subtype, g.2.1 y hym, map_zero]
    exact le_max_right _ _

end SLocalSchwartz

end NumberField
