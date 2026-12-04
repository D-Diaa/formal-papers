/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Hodge.RealSplitting.Operator

/-!
# Deligne's Real Splitting: Bigrading, Conjugation Symmetry, and Functoriality

Building on `PaperLib.Geometry.Hodge.RealSplitting.Operator`, this module defines Deligne's
real splitting subspaces `mhs.realSplitting p q` (transporting `mhs.deligneSplitting p q` along
`mhs.realSplittingMod`) and establishes their fundamental structural properties:

- internal direct-sum decomposition `isInternal_realSplittingFamily`;
- exact conjugation symmetry `(mhs.realSplitting p q).map (latticeConj hℂ) = mhs.realSplitting q p`;
- weight filtration recovery `WC_eq_iSup_realSplitting` and weight-graded Hodge component
  identification `map_realSplitting_eq_piece`;
- vanishing bounds from `WC_bot`, `WC_top`, `WQ_top`, and `F_bot` (in both bidegrees);
- naturality of `deligneProj`, `swappedConj`, `realSplittingUnipotent`, `realSplittingLog`,
  `realSplittingFlow`, `realSplittingMod`, and `realSplitting` under morphisms of mixed Hodge
  structures;
- specialization to pure Hodge structures (`ofPure`) and rank-one Tate structures (`ofPure` of
  `tate m`), together with an explicit non-split extension of `ℤ(0)` by `ℤ(1)` witnessing
  `realSplitting ≠ deligneSplitting` and `realSplittingMod ≠ LinearEquiv.refl`.

## Main declarations

- `TauCeti.Hodge.MixedHodgeStructure.realSplitting`,
  `TauCeti.Hodge.MixedHodgeStructure.realSplittingFamily`,
  `TauCeti.Hodge.MixedHodgeStructure.realSplittingEquivDeligne`: Deligne's conjugate-symmetric real
  splitting subspaces and canonical equivalence with Deligne's bigrading.
- `TauCeti.Hodge.MixedHodgeStructure.isInternal_realSplittingFamily`,
  `TauCeti.Hodge.MixedHodgeStructure.map_latticeConj_realSplitting`,
  `TauCeti.Hodge.MixedHodgeStructure.WC_eq_iSup_realSplitting`,
  `TauCeti.Hodge.MixedHodgeStructure.map_realSplitting_eq_piece`: internal direct sum, exact
  conjugation symmetry, weight filtration recovery, and graded piece identification.
- `TauCeti.Hodge.MixedHodgeStructure.Hom.commutes_realSplittingMod`,
  `TauCeti.Hodge.MixedHodgeStructure.Hom.map_realSplitting_le`: functoriality for morphisms.
- `TauCeti.Hodge.MixedHodgeStructure.ofPure_realSplitting_eq_deligneSplitting`,
  `TauCeti.Hodge.ofPure_tate_realSplitting`,
  `TauCeti.Hodge.exists_realSplitting_ne_deligneSplitting`: pure/Tate specialization and non-split
  mixed witness.
-/

public section

namespace TauCeti.Hodge

open scoped TensorProduct DirectSum

universe u v w u' v' w'

namespace MixedHodgeStructure

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}

/-! ### 1. Deligne's real splitting subspaces and structural properties -/

section RealSplitting

variable (mhs : MixedHodgeStructure hℚ hℂ)

/-- **Deligne's real splitting** of a mixed Hodge structure: the bigrading `Ĩ^{p,q} = g(I^{p,q})`
obtained by transporting Deligne's canonical bigrading along `g = mhs.realSplittingMod`. -/
noncomputable def realSplitting (p q : ℤ) : Submodule ℂ Vℂ :=
  (mhs.deligneSplitting p q).map mhs.realSplittingMod.toLinearMap

/-- Unfolding formula for `realSplitting`. -/
theorem realSplitting_def (p q : ℤ) :
    mhs.realSplitting p q = (mhs.deligneSplitting p q).map mhs.realSplittingMod.toLinearMap := by
  rw [realSplitting]

/-- Membership in `realSplitting p q` is detected by applying `realSplittingMod.symm`. -/
@[simp]
theorem mem_realSplitting_iff (p q : ℤ) (x : Vℂ) :
    x ∈ mhs.realSplitting p q ↔ mhs.realSplittingMod.symm x ∈ mhs.deligneSplitting p q := by
  simp [realSplitting]

/-- Deligne's real splitting packaged as a family indexed by `ℤ × ℤ`. -/
noncomputable def realSplittingFamily (pq : ℤ × ℤ) : Submodule ℂ Vℂ :=
  mhs.realSplitting pq.1 pq.2

/-- Evaluation of `realSplittingFamily` at a bidegree pair. -/
@[simp]
theorem realSplittingFamily_apply (pq : ℤ × ℤ) :
    mhs.realSplittingFamily pq = mhs.realSplitting pq.1 pq.2 := by
  rw [realSplittingFamily]

/-- Canonical `ℂ`-linear equivalence `I^{p,q} ≃ₗ[ℂ] Ĩ^{p,q}` induced by `realSplittingMod`. -/
noncomputable def realSplittingEquivDeligne (p q : ℤ) :
    mhs.deligneSplitting p q ≃ₗ[ℂ] mhs.realSplitting p q :=
  mhs.realSplittingMod.ofSubmodules (mhs.deligneSplitting p q) (mhs.realSplitting p q)
    (mhs.realSplitting_def p q).symm

/-- `realSplittingEquivDeligne` acts as `realSplittingMod` on underlying vectors. -/
@[simp]
theorem coe_realSplittingEquivDeligne (p q : ℤ) (x : mhs.deligneSplitting p q) :
    (mhs.realSplittingEquivDeligne p q x : Vℂ) = mhs.realSplittingMod x := by
  rw [realSplittingEquivDeligne, LinearEquiv.ofSubmodules_apply]

/-- `realSplitting p q` and `deligneSplitting p q` have the same complex rank. -/
theorem finrank_realSplitting_eq_finrank_deligneSplitting (p q : ℤ) :
    Module.finrank ℂ (mhs.realSplitting p q) = Module.finrank ℂ (mhs.deligneSplitting p q) :=
  (mhs.realSplittingEquivDeligne p q).symm.finrank_eq

/-- The real splitting pieces are independent. -/
theorem iSupIndep_realSplittingFamily : iSupIndep mhs.realSplittingFamily := by
  have hmap : mhs.realSplittingFamily =
      fun pq ↦ (mhs.deligneSplittingFamily pq).map mhs.realSplittingMod.toLinearMap := by
    funext pq
    rw [realSplittingFamily_apply, realSplitting_def, deligneSplittingFamily_apply]
  rw [hmap]
  exact LinearMap.iSupIndep_map mhs.realSplittingMod.toLinearMap mhs.realSplittingMod.injective
    mhs.iSupIndep_deligneSplittingFamily

/-- The real splitting pieces span `Vℂ`. -/
theorem iSup_realSplittingFamily_eq_top : (⨆ pq, mhs.realSplittingFamily pq) = ⊤ := by
  have hmap : (⨆ pq, mhs.realSplittingFamily pq) =
      (⨆ pq, mhs.deligneSplittingFamily pq).map mhs.realSplittingMod.toLinearMap := by
    rw [Submodule.map_iSup]
    refine iSup_congr fun pq ↦ ?_
    rw [realSplittingFamily_apply, realSplitting_def, deligneSplittingFamily_apply]
  rw [hmap, mhs.iSup_deligneSplittingFamily_eq_top, Submodule.map_top,
    LinearEquiv.range]

/-- **Deligne's real splitting is an internal direct sum** of `Vℂ`. -/
theorem isInternal_realSplittingFamily : DirectSum.IsInternal mhs.realSplittingFamily :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top mhs.realSplittingFamily).2
    ⟨mhs.iSupIndep_realSplittingFamily, mhs.iSup_realSplittingFamily_eq_top⟩

/-- **Exact conjugation symmetry of Deligne's real splitting**:
`(mhs.realSplitting p q).map (latticeConj hℂ) = mhs.realSplitting q p`. -/
@[simp]
theorem map_latticeConj_realSplitting (p q : ℤ) :
    (mhs.realSplitting p q).map (latticeConj hℂ) = mhs.realSplitting q p := by
  rw [realSplitting_def, realSplitting_def, ← Submodule.map_comp]
  have hcomp : (latticeConj hℂ).comp mhs.realSplittingMod.toLinearMap =
      mhs.realSplittingMod.toLinearMap.comp mhs.swappedConj :=
    LinearMap.ext mhs.latticeConj_realSplittingMod
  rw [hcomp, Submodule.map_comp, mhs.map_swappedConj_deligneSplitting p q]

/-- A real splitting piece `Ĩ^{p,q}` lies in the weight step `W_{p+q}`. -/
theorem realSplitting_le_WC (p q : ℤ) : mhs.realSplitting p q ≤ mhs.WC (p + q) := by
  rw [realSplitting_def, ← mhs.map_realSplittingMod_WC (p + q)]
  exact Submodule.map_mono (mhs.deligneSplitting_le_WC p q)

/-- A real splitting piece `Ĩ^{p,q}` meets `W_{p+q-1}` trivially. -/
theorem realSplitting_disjoint_WC (p q : ℤ) :
    Disjoint (mhs.realSplitting p q) (mhs.WC (p + q - 1)) := by
  rw [realSplitting_def, ← mhs.map_realSplittingMod_WC (p + q - 1), disjoint_iff,
    ← Submodule.map_inf _ mhs.realSplittingMod.injective,
    (mhs.deligneSplitting_disjoint_WC p q).eq_bot, Submodule.map_bot]

/-- **Recovery of the weight filtration from Deligne's real splitting**:
`W_k = ⨆_{p + q ≤ k} Ĩ^{p,q}`. -/
theorem WC_eq_iSup_realSplitting (k : ℤ) :
    mhs.WC k = ⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 ≤ k), mhs.realSplitting pq.1 pq.2 := by
  rw [← mhs.map_realSplittingMod_WC k, mhs.WC_eq_iSup_deligneSplitting k, Submodule.map_iSup]
  refine iSup_congr fun pq ↦ ?_
  rw [Submodule.map_iSup]
  refine iSup_congr fun _ ↦ ?_
  rw [realSplitting_def]

/-- Modulo `W_{p+q-1}`, `Ĩ^{p,q}` has the same image as `I^{p,q}`, namely the `(p, q)`-Hodge
component of the weight-graded pure Hodge structure `gr^W_{p+q}`. -/
theorem map_realSplitting_eq_piece (p q : ℤ) :
    ((mhs.realSplitting p q).submoduleOf (mhs.WC (p + q))).map
        ((mhs.WC (p + q - 1)).submoduleOf (mhs.WC (p + q))).mkQ =
      (mhs.complexGradedHodgeStructure (p + q)).piece p := by
  rw [← mhs.map_deligneSplitting_eq_piece p q]
  ext u
  constructor
  · rintro ⟨⟨y, hyW⟩, hyR, rfl⟩
    obtain ⟨x, hxI, rfl⟩ := hyR
    refine ⟨⟨x, mhs.deligneSplitting_le_WC p q hxI⟩, hxI, ?_⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, weightGradedComplex_mk_eq_mk_iff]
    have hdiff := mhs.WC_monotone (by omega : p + q - 2 ≤ p + q - 1)
      (mhs.realSplittingMod_sub_self_mem_WC hxI)
    change x - mhs.realSplittingMod x ∈ mhs.WC (p + q - 1)
    simpa only [neg_sub] using Submodule.neg_mem _ hdiff
  · rintro ⟨⟨x, hxW⟩, hxI, rfl⟩
    have hgx : mhs.realSplittingMod x ∈ mhs.realSplitting p q := Submodule.mem_map_of_mem hxI
    refine ⟨⟨mhs.realSplittingMod x, mhs.realSplitting_le_WC p q hgx⟩, hgx, ?_⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, weightGradedComplex_mk_eq_mk_iff]
    exact mhs.WC_monotone (by omega : p + q - 2 ≤ p + q - 1)
      (mhs.realSplittingMod_sub_self_mem_WC hxI)

/-- Below a weight step where `W_k = ⊥`, the real splitting vanishes. -/
theorem realSplitting_eq_bot_of_WC_eq_bot {k : ℤ} (hk : mhs.WC k = ⊥) {p q : ℤ}
    (hpq : p + q ≤ k) : mhs.realSplitting p q = ⊥ := by
  rw [realSplitting_def, mhs.deligneSplitting_eq_bot_of_WC_eq_bot hk hpq, Submodule.map_bot]

/-- Above a weight step where `W_k = ⊤`, the real splitting vanishes. -/
theorem realSplitting_eq_bot_of_WC_eq_top {k : ℤ} (hk : mhs.WC k = ⊤) {p q : ℤ}
    (hkpq : k < p + q) : mhs.realSplitting p q = ⊥ := by
  rw [realSplitting_def, mhs.deligneSplitting_eq_bot_of_WC_eq_top hk hkpq, Submodule.map_bot]

/-- Above a rational weight step where `WQ k = ⊤`, the real splitting vanishes. -/
theorem realSplitting_eq_bot_of_WQ_eq_top {k : ℤ} (hk : mhs.WQ k = ⊤) {p q : ℤ}
    (hkpq : k < p + q) : mhs.realSplitting p q = ⊥ :=
  mhs.realSplitting_eq_bot_of_WC_eq_top (by rw [WC_def, hk, rationalToComplexSubmodule_top]) hkpq

/-- Above a Hodge filtration index where `F^b = ⊥`, the real splitting vanishes in the first
index. -/
theorem realSplitting_eq_bot_of_F_eq_bot_left {b : ℤ} (hb : mhs.F b = ⊥) {p q : ℤ}
    (hbp : b ≤ p) : mhs.realSplitting p q = ⊥ := by
  rw [realSplitting_def, mhs.deligneSplitting_eq_bot_of_F_eq_bot_left hb hbp, Submodule.map_bot]

/-- Above a Hodge filtration index where `F^b = ⊥`, the real splitting vanishes in the second
index as well. -/
theorem realSplitting_eq_bot_of_F_eq_bot_right {b : ℤ} (hb : mhs.F b = ⊥) {p q : ℤ}
    (hbq : b ≤ q) : mhs.realSplitting p q = ⊥ := by
  rw [← mhs.map_latticeConj_realSplitting q p,
    mhs.realSplitting_eq_bot_of_F_eq_bot_left hb hbq, Submodule.map_bot]

end RealSplitting

/-! ### 2. Functoriality for morphisms of mixed Hodge structures -/

namespace Hom

variable {V'ℤ : Type u'} {V'ℚ : Type v'} {V'ℂ : Type w'}
variable [AddCommGroup V'ℤ] [AddCommGroup V'ℚ] [Module ℚ V'ℚ] [AddCommGroup V'ℂ] [Module ℂ V'ℂ]
variable {ι'ℚ : V'ℤ →ₗ[ℤ] V'ℚ} {ι'ℂ : V'ℤ →ₗ[ℤ] V'ℂ}
variable {h'ℚ : IsBaseChange ℚ ι'ℚ} {h'ℂ : IsBaseChange ℂ ι'ℂ}
variable {source : MixedHodgeStructure hℚ hℂ} {target : MixedHodgeStructure h'ℚ h'ℂ}

/-- Morphisms of mixed Hodge structures commute with Deligne's bidegree projections. -/
theorem comp_deligneProj (f : Hom source target) (p q : ℤ) :
    f.toLinearMap ∘ₗ source.deligneProj p q = target.deligneProj p q ∘ₗ f.toLinearMap := by
  refine source.ext_of_deligneSplitting fun r s x hx ↦ ?_
  simp only [LinearMap.comp_apply]
  by_cases hrs : (r, s) = (p, q)
  · rcases Prod.mk.inj hrs with ⟨rfl, rfl⟩
    rw [source.deligneProj_of_mem hx, target.deligneProj_of_mem (f.map_mem_deligneSplitting r s hx)]
  · rw [source.deligneProj_of_mem_ne hrs hx, map_zero,
      target.deligneProj_of_mem_ne hrs (f.map_mem_deligneSplitting r s hx)]

/-- Elementwise commutation of morphisms with Deligne's bidegree projections. -/
theorem deligneProj_apply (f : Hom source target) (p q : ℤ) (x : Vℂ) :
    f (source.deligneProj p q x) = target.deligneProj p q (f x) :=
  LinearMap.congr_fun (f.comp_deligneProj p q) x

/-- Morphisms of mixed Hodge structures commute with `swappedConj`. -/
theorem commutes_swappedConj (f : Hom source target) (x : Vℂ) :
    f (source.swappedConj x) = target.swappedConj (f x) := by
  suffices h : f.toLinearMap.comp source.swappedConj = target.swappedConj.comp f.toLinearMap from
    LinearMap.congr_fun h x
  refine source.ext_of_deligneSplitting fun p q y hy ↦ ?_
  simp only [LinearMap.comp_apply]
  rw [source.swappedConj_of_mem hy, target.swappedConj_of_mem (f.map_mem_deligneSplitting p q hy),
    f.deligneProj_apply, f.commutes_conj]

/-- Morphisms of mixed Hodge structures commute with `realSplittingUnipotent`. -/
theorem commutes_realSplittingUnipotent (f : Hom source target) (x : Vℂ) :
    f (source.realSplittingUnipotent x) = target.realSplittingUnipotent (f x) := by
  simp only [realSplittingUnipotent_apply]
  rw [f.commutes_conj, f.commutes_swappedConj]

/-- Morphisms of mixed Hodge structures commute with `realSplittingLog`. -/
theorem commutes_realSplittingLog (f : Hom source target) (x : Vℂ) :
    f (source.realSplittingLog x) = target.realSplittingLog (f x) := by
  obtain ⟨K₁, hK₁⟩ := source.isNilpotent_realSplittingUnipotent_sub_one
  obtain ⟨K₂, hK₂⟩ := target.isNilpotent_realSplittingUnipotent_sub_one
  set K := max K₁ K₂ with hKdef
  have h1 : (source.realSplittingUnipotent - 1) ^ K = 0 := by
    rw [hKdef, ← Nat.add_sub_of_le (le_max_left K₁ K₂), pow_add, hK₁, zero_mul]
  have h2 : (target.realSplittingUnipotent - 1) ^ K = 0 := by
    rw [hKdef, ← Nat.add_sub_of_le (le_max_right K₁ K₂), pow_add, hK₂, zero_mul]
  have hpow : ∀ n : ℕ, ∀ y : Vℂ,
      f (((source.realSplittingUnipotent - 1) ^ n) y) =
        ((target.realSplittingUnipotent - 1) ^ n) (f y) := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        LinearMap.comp_apply, LinearMap.comp_apply]
      change f (source.realSplittingUnipotent (((source.realSplittingUnipotent - 1) ^ n) y) -
          ((source.realSplittingUnipotent - 1) ^ n) y) =
        target.realSplittingUnipotent (((target.realSplittingUnipotent - 1) ^ n) (f y)) -
          ((target.realSplittingUnipotent - 1) ^ n) (f y)
      rw [map_sub, f.commutes_realSplittingUnipotent, ih]
  rw [source.realSplittingLog_eq_sum h1, target.realSplittingLog_eq_sum h2,
    LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hpow]

/-- Morphisms of mixed Hodge structures commute with the exponential flow `realSplittingFlow`. -/
theorem commutes_realSplittingFlow (f : Hom source target) (t : ℂ) (x : Vℂ) :
    f (source.realSplittingFlow t x) = target.realSplittingFlow t (f x) := by
  obtain ⟨K₁, hK₁⟩ := source.isNilpotent_realSplittingLog
  obtain ⟨K₂, hK₂⟩ := target.isNilpotent_realSplittingLog
  set K := max K₁ K₂ with hKdef
  have h1 : source.realSplittingLog ^ K = 0 := by
    rw [hKdef, ← Nat.add_sub_of_le (le_max_left K₁ K₂), pow_add, hK₁, zero_mul]
  have h2 : target.realSplittingLog ^ K = 0 := by
    rw [hKdef, ← Nat.add_sub_of_le (le_max_right K₁ K₂), pow_add, hK₂, zero_mul]
  have hpow : ∀ n : ℕ, ∀ y : Vℂ,
      f ((source.realSplittingLog ^ n) y) = (target.realSplittingLog ^ n) (f y) := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        LinearMap.comp_apply, LinearMap.comp_apply, f.commutes_realSplittingLog, ih]
  rw [source.realSplittingFlow_eq_sum h1 t, target.realSplittingFlow_eq_sum h2 t,
    LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hpow]

/-- **Functoriality of Deligne's real-splitting automorphism**: morphisms of mixed Hodge structures
commute with `realSplittingMod`. -/
theorem commutes_realSplittingMod (f : Hom source target) (x : Vℂ) :
    f (source.realSplittingMod x) = target.realSplittingMod (f x) := by
  rw [source.realSplittingMod_apply, target.realSplittingMod_apply]
  exact f.commutes_realSplittingFlow (1 / 2 : ℂ) x

/-- **Functoriality of Deligne's real splitting**: a morphism of mixed Hodge structures carries
`source.realSplitting p q` into `target.realSplitting p q`. -/
theorem map_realSplitting_le (f : Hom source target) (p q : ℤ) :
    (source.realSplitting p q).map f.toLinearMap ≤ target.realSplitting p q := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [LinearEquiv.coe_toLinearMap]
  have h := f.commutes_realSplittingMod x
  change f.toLinearMap (source.realSplittingMod x) = target.realSplittingMod (f.toLinearMap x) at h
  rw [h]
  exact Submodule.mem_map_of_mem (f.map_mem_deligneSplitting p q hx)

/-- Elementwise form of functoriality for Deligne's real splitting. -/
theorem map_mem_realSplitting (f : Hom source target) (p q : ℤ) {x : Vℂ}
    (hx : x ∈ source.realSplitting p q) : f x ∈ target.realSplitting p q :=
  f.map_realSplitting_le p q (Submodule.mem_map_of_mem hx)

end Hom

end MixedHodgeStructure

/-! ### 3. Pure Hodge specialization and nontrivial mixed witness -/

section PureAndWitness

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ} (hs : HodgeStructure hℂ n)

/-- On a pure Hodge structure viewed as a mixed Hodge structure, `swappedConj` equals
`latticeConj`. -/
theorem MixedHodgeStructure.ofPure_swappedConj_eq_latticeConj :
    (MixedHodgeStructure.ofPure (Vℚ := Vℚ) hℚ hℂ hs).swappedConj = latticeConj hℂ := by
  let mhs := MixedHodgeStructure.ofPure (Vℚ := Vℚ) hℚ hℂ hs
  refine mhs.ext_of_deligneSplitting fun p q x hx ↦ ?_
  by_cases hpq : p + q = n
  · rw [mhs.swappedConj_of_mem hx]
    have hconj : latticeConj hℂ x ∈ mhs.deligneSplitting q p := by
      have hqp : q + p = n := by omega
      rw [MixedHodgeStructure.ofPure_deligneSplitting_eq_piece_of_add_eq hℚ hℂ hs hpq] at hx
      rw [MixedHodgeStructure.ofPure_deligneSplitting_eq_piece_of_add_eq hℚ hℂ hs hqp]
      have hq : q = n - p := by omega
      subst hq
      have hmap : (hs.piece p).map (latticeConj hℂ) = hs.piece (n - p) := by
        simpa only [← latticeConjugation_toLinearMap] using hs.conj_piece p
      exact hmap ▸ Submodule.mem_map_of_mem hx
    exact mhs.deligneProj_of_mem hconj
  · rw [MixedHodgeStructure.ofPure_deligneSplitting_eq_bot_of_add_ne hℚ hℂ hs hpq] at hx
    rw [(Submodule.mem_bot ℂ).1 hx, map_zero, map_zero]

/-- On a pure Hodge structure, Deligne's unipotent operator is the identity. -/
theorem MixedHodgeStructure.ofPure_realSplittingUnipotent_eq_one :
    (MixedHodgeStructure.ofPure (Vℚ := Vℚ) hℚ hℂ hs).realSplittingUnipotent = 1 := by
  ext x
  simp [MixedHodgeStructure.realSplittingUnipotent_apply,
    MixedHodgeStructure.ofPure_swappedConj_eq_latticeConj]

/-- On a pure Hodge structure, the nilpotent logarithm `realSplittingLog` vanishes. -/
theorem MixedHodgeStructure.ofPure_realSplittingLog_eq_zero :
    (MixedHodgeStructure.ofPure (Vℚ := Vℚ) hℚ hℂ hs).realSplittingLog = 0 := by
  let mhs := MixedHodgeStructure.ofPure (Vℚ := Vℚ) hℚ hℂ hs
  have h1 : (mhs.realSplittingUnipotent - 1) ^ 1 = 0 := by
    rw [pow_one, MixedHodgeStructure.ofPure_realSplittingUnipotent_eq_one, sub_self]
  rw [mhs.realSplittingLog_eq_sum h1]; simp

/-- On a pure Hodge structure, Deligne's real-splitting automorphism is the identity. -/
theorem MixedHodgeStructure.ofPure_realSplittingMod_eq_refl :
    (MixedHodgeStructure.ofPure (Vℚ := Vℚ) hℚ hℂ hs).realSplittingMod = LinearEquiv.refl ℂ Vℂ := by
  let mhs := MixedHodgeStructure.ofPure (Vℚ := Vℚ) hℚ hℂ hs
  ext x
  have h1 : mhs.realSplittingLog ^ 1 = 0 := by
    rw [pow_one, MixedHodgeStructure.ofPure_realSplittingLog_eq_zero]
  rw [mhs.realSplittingMod_apply, mhs.realSplittingFlow_eq_sum h1]; simp

/-- On a pure Hodge structure, Deligne's real splitting coincides with Deligne's canonical
bigrading. -/
theorem MixedHodgeStructure.ofPure_realSplitting_eq_deligneSplitting (p q : ℤ) :
    (MixedHodgeStructure.ofPure (Vℚ := Vℚ) hℚ hℂ hs).realSplitting p q =
      (MixedHodgeStructure.ofPure (Vℚ := Vℚ) hℚ hℂ hs).deligneSplitting p q := by
  rw [MixedHodgeStructure.realSplitting_def, MixedHodgeStructure.ofPure_realSplittingMod_eq_refl]
  simp

/-- On the antidiagonal `p + q = n`, the real splitting of a pure Hodge structure of weight `n`
is the Hodge component `hs.piece p`. -/
@[simp]
theorem MixedHodgeStructure.ofPure_realSplitting_eq_piece_of_add_eq {p q : ℤ} (hpq : p + q = n) :
    (MixedHodgeStructure.ofPure (Vℚ := Vℚ) hℚ hℂ hs).realSplitting p q = hs.piece p := by
  rw [MixedHodgeStructure.ofPure_realSplitting_eq_deligneSplitting,
    MixedHodgeStructure.ofPure_deligneSplitting_eq_piece_of_add_eq hℚ hℂ hs hpq]

/-- Off the antidiagonal `p + q ≠ n`, the real splitting of a pure Hodge structure vanishes. -/
@[simp]
theorem MixedHodgeStructure.ofPure_realSplitting_eq_bot_of_add_ne {p q : ℤ} (hpq : p + q ≠ n) :
    (MixedHodgeStructure.ofPure (Vℚ := Vℚ) hℚ hℂ hs).realSplitting p q = ⊥ := by
  rw [MixedHodgeStructure.ofPure_realSplitting_eq_deligneSplitting,
    MixedHodgeStructure.ofPure_deligneSplitting_eq_bot_of_add_ne hℚ hℂ hs hpq]

/-- Explicit real splitting of the rank-one Tate mixed Hodge structure `ℤ(m)`: concentrated in
bidegree `(-m, -m)`, where it equals `⊤`. -/
theorem ofPure_tate_realSplitting (m p q : ℤ) :
    (MixedHodgeStructure.ofPure (Vℚ := ℚ) (IsBaseChange.linearMap ℤ ℚ)
        isBaseChange_tateLatticeMap (tate m)).realSplitting p q =
      if p = -m ∧ q = -m then ⊤ else ⊥ := by
  by_cases h : p = -m ∧ q = -m
  · rcases h with ⟨rfl, rfl⟩
    rw [ite_eq_left ⟨rfl, rfl⟩,
      MixedHodgeStructure.ofPure_realSplitting_eq_piece_of_add_eq _ _ (tate m) (by ring),
      tate_piece, ite_eq_left rfl]
  · rw [ite_eq_right h]
    by_cases hpq : p + q = -2 * m
    · rw [MixedHodgeStructure.ofPure_realSplitting_eq_piece_of_add_eq _ _ (tate m) hpq, tate_piece]
      have hp : p ≠ -m := fun hp' ↦ h ⟨hp', by omega⟩
      exact ite_eq_right hp
    · exact MixedHodgeStructure.ofPure_realSplitting_eq_bot_of_add_ne _ _ (tate m) hpq

/-! ### Explicit non-split extension of `ℤ(0)` by `ℤ(1)` -/

private theorem latticeConj_prod_ext (z : ℂ × ℂ) :
    latticeConj (IsBaseChange.prodMap (Algebra.linearMap ℤ ℂ) (Algebra.linearMap ℤ ℂ)
      (IsBaseChange.linearMap ℤ ℂ) (IsBaseChange.linearMap ℤ ℂ)) z =
      (starRingEnd ℂ z.1, starRingEnd ℂ z.2) := by
  have h1 : ∀ w : ℂ, latticeConj (IsBaseChange.linearMap ℤ ℂ) w = starRingEnd ℂ w := by
    have huniq := latticeConj_unique (IsBaseChange.linearMap ℤ ℂ)
      (starRingEnd ℂ).toSemilinearMap (fun n ↦ by simp)
    exact fun w ↦ (LinearMap.congr_fun huniq w).symm
  rw [latticeConj_prodMap (IsBaseChange.linearMap ℤ ℂ) (IsBaseChange.linearMap ℤ ℂ), h1, h1]

private def extWQ (k : ℤ) : Submodule ℚ (ℚ × ℚ) :=
  if k < -2 then ⊥ else if k < 0 then Submodule.span ℚ {((1 : ℚ), (0 : ℚ))} else ⊤

private def extF (p : ℤ) : Submodule ℂ (ℂ × ℂ) :=
  if 1 ≤ p then ⊥ else if p = 0 then Submodule.span ℂ {(Complex.I, (1 : ℂ))} else ⊤

private def extBigrading (pq : ℤ × ℤ) : Submodule ℂ (ℂ × ℂ) :=
  if pq = (-1, -1) then Submodule.span ℂ {((1 : ℂ), (0 : ℂ))}
  else if pq = (0, 0) then Submodule.span ℂ {(Complex.I, (1 : ℂ))}
  else ⊥

private theorem ext_span_sup :
    Submodule.span ℂ {((1 : ℂ), (0 : ℂ))} ⊔ Submodule.span ℂ {(Complex.I, (1 : ℂ))} = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨a, b⟩ _
  have heq : (a, b) = (a - b * Complex.I) • ((1 : ℂ), (0 : ℂ)) + b • (Complex.I, (1 : ℂ)) := by
    ext
    · simp
    · simp
  rw [heq]
  exact Submodule.add_mem_sup
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))

private theorem ext_rationalToComplex_span :
    rationalToComplexSubmodule
        (IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ)
          (IsBaseChange.linearMap ℤ ℚ) (IsBaseChange.linearMap ℤ ℚ))
        (IsBaseChange.prodMap (Algebra.linearMap ℤ ℂ) (Algebra.linearMap ℤ ℂ)
          (IsBaseChange.linearMap ℤ ℂ) (IsBaseChange.linearMap ℤ ℂ))
        (Submodule.span ℚ {((1 : ℚ), (0 : ℚ))}) =
      Submodule.span ℂ {((1 : ℂ), (0 : ℂ))} := by
  let hℚp := IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ)
    (IsBaseChange.linearMap ℤ ℚ) (IsBaseChange.linearMap ℤ ℚ)
  let hℂp := IsBaseChange.prodMap (Algebra.linearMap ℤ ℂ) (Algebra.linearMap ℤ ℂ)
    (IsBaseChange.linearMap ℤ ℂ) (IsBaseChange.linearMap ℤ ℂ)
  have h1 : rationalToComplexLinearEquiv hℚp hℂp (1 ⊗ₜ[ℚ] ((1 : ℚ), (0 : ℚ))) =
      ((1 : ℂ), (0 : ℂ)) := by
    have hι : ((Algebra.linearMap ℤ ℚ).prodMap (Algebra.linearMap ℤ ℚ)) (1, 0) =
        ((1 : ℚ), (0 : ℚ)) := by simp
    rw [← hι, rationalToComplexLinearEquiv_one_tmul_ι]
    simp
  refine le_antisymm ?_ ?_
  · rw [rationalToComplexSubmodule_eq_span, Submodule.span_le]
    rintro _ ⟨q, hq, rfl⟩
    have hq' : q ∈ Submodule.span ℚ {((1 : ℚ), (0 : ℚ))} := hq
    rw [Submodule.mem_span_singleton] at hq'
    rcases hq' with ⟨c, rfl⟩
    change rationalToComplexLinearEquiv hℚp hℂp (1 ⊗ₜ[ℚ] (c • ((1 : ℚ), (0 : ℚ)))) ∈
      Submodule.span ℂ {((1 : ℂ), (0 : ℂ))}
    rw [TensorProduct.tmul_smul, ← algebraMap_smul ℂ c, map_smul, h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_le, Set.singleton_subset_iff, ← h1]
    exact rationalToComplexLinearEquiv_one_tmul_mem hℚp hℂp
      (Submodule.subset_span (Set.mem_singleton _))

private theorem ext_isHodgeBigrading :
    IsHodgeBigrading
      (IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ)
        (IsBaseChange.linearMap ℤ ℚ) (IsBaseChange.linearMap ℤ ℚ))
      (IsBaseChange.prodMap (Algebra.linearMap ℤ ℂ) (Algebra.linearMap ℤ ℂ)
        (IsBaseChange.linearMap ℤ ℂ) (IsBaseChange.linearMap ℤ ℂ))
      extWQ extF extBigrading where
  iSupIndep := by
    rw [iSupIndep_def]
    intro pq
    by_cases h1 : pq = (-1, -1)
    · subst h1
      have hle : (⨆ (ij : ℤ × ℤ) (_ : ij ≠ (-1, -1)), extBigrading ij) ≤
          Submodule.span ℂ {(Complex.I, (1 : ℂ))} := by
        refine iSup₂_le fun ij hij ↦ ?_
        simp only [extBigrading, hij, ↓reduceIte]
        split_ifs <;> [exact le_rfl; exact bot_le]
      refine (Submodule.disjoint_def.2 fun x hx₁ hx₂ ↦ ?_).mono_right hle
      rw [extBigrading, ite_eq_left rfl, Submodule.mem_span_singleton] at hx₁
      rw [Submodule.mem_span_singleton] at hx₂
      rcases hx₁ with ⟨a, rfl⟩
      rcases hx₂ with ⟨b, hb⟩
      have h2 := congrArg Prod.snd hb
      simp only [Prod.smul_snd, smul_eq_mul, mul_one, mul_zero] at h2
      subst h2
      simp only [zero_smul] at hb
      exact hb.symm
    · by_cases h2 : pq = (0, 0)
      · subst h2
        have hle : (⨆ (ij : ℤ × ℤ) (_ : ij ≠ (0, 0)), extBigrading ij) ≤
            Submodule.span ℂ {((1 : ℂ), (0 : ℂ))} := by
          refine iSup₂_le fun ij hij ↦ ?_
          simp only [extBigrading, hij, ↓reduceIte]
          split_ifs <;> [exact le_rfl; exact bot_le]
        refine (Submodule.disjoint_def.2 fun x hx₁ hx₂ ↦ ?_).mono_right hle
        have h01 : ((0 : ℤ), (0 : ℤ)) ≠ (-1, -1) := by decide
        rw [extBigrading, ite_eq_right h01, ite_eq_left rfl, Submodule.mem_span_singleton] at hx₁
        rw [Submodule.mem_span_singleton] at hx₂
        rcases hx₁ with ⟨b, rfl⟩
        rcases hx₂ with ⟨a, ha⟩
        have h2 := congrArg Prod.snd ha
        simp only [Prod.smul_snd, smul_eq_mul, mul_one, mul_zero] at h2
        rw [← h2, zero_smul]
      · simp only [extBigrading, h1, h2, ↓reduceIte, disjoint_bot_left]
  rationalToComplexSubmodule_eq_iSup k := by
    by_cases hk1 : k < -2
    · rw [extWQ, ite_eq_left hk1, rationalToComplexSubmodule_bot]
      symm
      refine iSup₂_eq_bot.2 fun pq hpq ↦ ?_
      simp only [extBigrading]
      split_ifs with h1 h2
      · subst h1; omega
      · subst h2; omega
      · rfl
    · by_cases hk2 : k < 0
      · rw [extWQ, ite_eq_right hk1, ite_eq_left hk2, ext_rationalToComplex_span]
        refine le_antisymm (le_iSup₂_of_le (-1, -1) (by omega) (by simp [extBigrading])) ?_
        refine iSup₂_le fun pq hpq ↦ ?_
        simp only [extBigrading]
        split_ifs with h1 h2
        · exact le_rfl
        · subst h2; omega
        · exact bot_le
      · rw [extWQ, ite_eq_right hk1, ite_eq_right hk2, rationalToComplexSubmodule_top]
        refine le_antisymm ?_ le_top
        rw [← ext_span_sup]
        exact sup_le (le_iSup₂_of_le (-1, -1) (by omega) (by simp [extBigrading]))
          (le_iSup₂_of_le (0, 0) (by omega) (by simp [extBigrading]))
  F_eq_iSup p := by
    by_cases hp1 : 1 ≤ p
    · rw [extF, ite_eq_left hp1]
      symm
      refine iSup₂_eq_bot.2 fun pq hpq ↦ ?_
      simp only [extBigrading]
      split_ifs with h1 h2
      · subst h1; omega
      · subst h2; omega
      · rfl
    · by_cases hp2 : p = 0
      · subst hp2
        rw [extF, ite_eq_right (by omega), ite_eq_left rfl]
        refine le_antisymm (le_iSup₂_of_le (0, 0) le_rfl (by simp [extBigrading])) ?_
        refine iSup₂_le fun pq hpq ↦ ?_
        simp only [extBigrading]
        split_ifs with h1 h2
        · subst h1; omega
        · exact le_rfl
        · exact bot_le
      · rw [extF, ite_eq_right hp1, ite_eq_right hp2]
        refine le_antisymm ?_ le_top
        rw [← ext_span_sup]
        exact sup_le (le_iSup₂_of_le (-1, -1) (by omega) (by simp [extBigrading]))
          (le_iSup₂_of_le (0, 0) (by omega) (by simp [extBigrading]))
  map_latticeConj_le pq := by
    by_cases h1 : pq = (-1, -1)
    · subst h1
      simp only [extBigrading, ↓reduceIte, Prod.swap_prod_mk]
      refine le_sup_of_le_left ?_
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, rfl, rfl⟩
      rw [latticeConj_prod_ext]
      simp
    · by_cases h2 : pq = (0, 0)
      · subst h2
        have h01 : ((0 : ℤ), (0 : ℤ)) ≠ (-1, -1) := by decide
        simp only [extBigrading, h01, ↓reduceIte, Prod.swap_prod_mk, add_zero, zero_sub]
        have hW : rationalToComplexSubmodule
            (IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ)
              (IsBaseChange.linearMap ℤ ℚ) (IsBaseChange.linearMap ℤ ℚ))
            (IsBaseChange.prodMap (Algebra.linearMap ℤ ℂ) (Algebra.linearMap ℤ ℂ)
              (IsBaseChange.linearMap ℤ ℂ) (IsBaseChange.linearMap ℤ ℂ))
            (extWQ (-1)) = Submodule.span ℂ {((1 : ℂ), (0 : ℂ))} := by
          rw [extWQ, ite_eq_right (by omega), ite_eq_left (by omega), ext_rationalToComplex_span]
        rw [hW, Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, rfl, rfl⟩
        rw [latticeConj_prod_ext]
        have heq : (starRingEnd ℂ Complex.I, starRingEnd ℂ (1 : ℂ)) =
            (Complex.I, (1 : ℂ)) + (-2 * Complex.I) • ((1 : ℂ), (0 : ℂ)) := by
          ext
          · simp; ring
          · simp
        rw [heq]
        exact Submodule.add_mem_sup
          (Submodule.subset_span (Set.mem_singleton _))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
      · simp [extBigrading, h1, h2]

/-- **Nontrivial non-split mixed Hodge structure witness**: there exists an explicit mixed Hodge
structure on `ℤ × ℤ` (an extension of `ℤ(0)` by `ℤ(1)`) whose Deligne real splitting genuinely
differs from its Deligne bigrading (`realSplitting 0 0 ≠ deligneSplitting 0 0`), and whose
real-splitting automorphism is nontrivial (`realSplittingMod ≠ LinearEquiv.refl ℂ (ℂ × ℂ)`). -/
theorem exists_realSplitting_ne_deligneSplitting :
    ∃ mhs : MixedHodgeStructure
      (IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ)
        (IsBaseChange.linearMap ℤ ℚ) (IsBaseChange.linearMap ℤ ℚ))
      (IsBaseChange.prodMap (Algebra.linearMap ℤ ℂ) (Algebra.linearMap ℤ ℂ)
        (IsBaseChange.linearMap ℤ ℂ) (IsBaseChange.linearMap ℤ ℂ)),
      mhs.realSplitting 0 0 ≠ mhs.deligneSplitting 0 0 ∧
        mhs.realSplittingMod ≠ LinearEquiv.refl ℂ (ℂ × ℂ) := by
  let hℚp := IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ)
    (IsBaseChange.linearMap ℤ ℚ) (IsBaseChange.linearMap ℤ ℚ)
  let hℂp := IsBaseChange.prodMap (Algebra.linearMap ℤ ℂ) (Algebra.linearMap ℤ ℂ)
    (IsBaseChange.linearMap ℤ ℂ) (IsBaseChange.linearMap ℤ ℂ)
  let mhs : MixedHodgeStructure hℚp hℂp :=
    MixedHodgeStructure.ofIsHodgeBigrading ext_isHodgeBigrading
      ⟨0, by simp [extWQ]⟩ ⟨-3, by simp [extWQ]⟩
      ⟨-1, by simp [extF]⟩ ⟨1, by simp [extF]⟩
  have hmhsF : ∀ p, mhs.F p = extF p := fun p ↦ congrFun (MixedHodgeStructure.ofIsHodgeBigrading_F
    ext_isHodgeBigrading _ _ _ _) p
  have hmhsWQ : ∀ k, mhs.WQ k = extWQ k := fun k ↦ congrFun
    (MixedHodgeStructure.ofIsHodgeBigrading_WQ ext_isHodgeBigrading _ _ _ _) k
  have hI00 : (Complex.I, (1 : ℂ)) ∈ mhs.deligneSplitting 0 0 := by
    rw [MixedHodgeStructure.mem_deligneSplitting_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [hmhsF]; simp [extF]
    · rw [add_zero, MixedHodgeStructure.WC_def, hmhsWQ]; simp [extWQ]
    · have hconj0 : (-Complex.I, (1 : ℂ)) ∈ mhs.conjF 0 := by
        rw [MixedHodgeStructure.mem_conjF_iff, hmhsF, latticeConj_prod_ext]
        simp [extF]
      have hWC0 : (-Complex.I, (1 : ℂ)) ∈ mhs.WC 0 := by
        rw [MixedHodgeStructure.WC_def, hmhsWQ]; simp [extWQ]
      have hWneg2 : (2 * Complex.I) • ((1 : ℂ), (0 : ℂ)) ∈ mhs.WC (-2) := by
        rw [MixedHodgeStructure.WC_def, hmhsWQ, extWQ, ite_eq_right (by omega),
          ite_eq_left (by omega), ext_rationalToComplex_span]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      have hconjneg1 : (2 * Complex.I) • ((1 : ℂ), (0 : ℂ)) ∈ mhs.conjF (-1) := by
        rw [MixedHodgeStructure.mem_conjF_iff, hmhsF]; simp [extF]
      have hsplit : (Complex.I, (1 : ℂ)) =
          (-Complex.I, (1 : ℂ)) + (2 * Complex.I) • ((1 : ℂ), (0 : ℂ)) := by
        ext
        · simp; ring
        · simp
      rw [hsplit]
      exact Submodule.add_mem_sup ⟨hconj0, hWC0⟩
        (Submodule.mem_iSup_of_mem 0 ⟨by simpa using hconjneg1, by simpa using hWneg2⟩)
  have hneq : mhs.realSplitting 0 0 ≠ mhs.deligneSplitting 0 0 := by
    intro heq
    have hconj := mhs.map_latticeConj_realSplitting 0 0
    rw [heq] at hconj
    have hmem : latticeConj hℂp (Complex.I, (1 : ℂ)) ∈ mhs.deligneSplitting 0 0 :=
      hconj ▸ Submodule.mem_map_of_mem hI00
    have hF0 : latticeConj hℂp (Complex.I, (1 : ℂ)) ∈ extF 0 := by
      rw [← hmhsF 0]
      exact mhs.deligneSplitting_le_F 0 0 hmem
    rw [latticeConj_prod_ext, extF, ite_eq_right (by omega), ite_eq_left rfl,
      Submodule.mem_span_singleton] at hF0
    rcases hF0 with ⟨c, hc⟩
    have hc2 := congrArg Prod.snd hc
    simp only [Prod.smul_snd, smul_eq_mul, mul_one, map_one] at hc2
    subst hc2
    have hc1 := congrArg Prod.fst hc
    simp only [Prod.smul_fst, smul_eq_mul, one_mul, Complex.conj_I] at hc1
    have h2I : (2 : ℂ) * Complex.I = 0 := by
      calc (2 : ℂ) * Complex.I = Complex.I + Complex.I := by ring
        _ = Complex.I + (-Complex.I) := by nth_rw 2 [hc1]
        _ = 0 := by ring
    exact Complex.I_ne_zero ((mul_eq_zero.1 h2I).resolve_left (by norm_num))
  refine ⟨mhs, hneq, fun hmod ↦ hneq ?_⟩
  rw [MixedHodgeStructure.realSplitting_def, hmod]
  simp

end PureAndWitness

end TauCeti.Hodge
