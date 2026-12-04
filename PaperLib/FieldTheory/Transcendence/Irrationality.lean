module

public import PaperLib.FieldTheory.FunctionField.Gonality
public import PaperLib.FieldTheory.Transcendence.PurelyTranscendental

import Mathlib.RingTheory.Polynomial.Selmer
import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Degree of Irrationality of Field Extensions

This module develops the general field-theoretic degree of irrationality $\mathrm{irr}_K(L)$
(Bastianelli--De Poi--Ein--Lazarsfeld--Ullery 2017) measuring the minimal extension degree
`[L : E]` over purely transcendental intermediate fields `E` of `L / K`:

- Bounded-irrationality predicate (`PaperLib.Algebra.HasIrrationalityAtMost`), defining degree
  set (`PaperLib.Algebra.irrationalityDegreeSet`), and minimal extension-degree invariant
  (`PaperLib.Algebra.degreeOfIrrationality`, `0` iff no purely transcendental `E` has
  `[L : E] < ∞`).
- Attainment (`PaperLib.Algebra.exists_isPurelyTranscendental_finrank_eq_degreeOfIrrationality`),
  positivity and vanishing criteria (`PaperLib.Algebra.one_le_degreeOfIrrationality_iff`,
  `PaperLib.Algebra.degreeOfIrrationality_eq_zero_iff`), adjoin bounds, exact finite algebraic
  formula (`PaperLib.Algebra.degreeOfIrrationality_eq_finrank`), `AlgEquiv` invariance, and
  upper-step tower submultiplicativity (`PaperLib.Algebra.degreeOfIrrationality_le_finrank_mul`).
- Unconditional rationality characterization (`PaperLib.Algebra.degreeOfIrrationality_eq_one_iff`),
  quadratic double-cover characterizations (`PaperLib.Algebra.degreeOfIrrationality_eq_two_iff`,
  `PaperLib.Algebra.degreeOfIrrationality_eq_two_of_finrank_fieldRange_eq_two`), and
  curve-dimension agreement with `TauCeti.gonality`
  (`PaperLib.Algebra.degreeOfIrrationality_eq_gonality`).
- Concrete examples over `ℚ` realizing values `1` (`ℙ²_ℚ` bivariate rational function field),
  `2` (pointless conic `x^2 + y^2 + 1 = 0` of transcendence degree `1` and Gaussian rationals
  `ℚ[X] / (X^2 + 1)` of transcendence degree `0`), and `0` (`AlgebraicClosure ℚ`).

## Main declarations

- `PaperLib.Algebra.HasIrrationalityAtMost`, `PaperLib.Algebra.irrationalityDegreeSet`,
  `PaperLib.Algebra.degreeOfIrrationality`: bounded irrationality predicate, defining degree set,
  and minimal extension-degree invariant.
- `PaperLib.Algebra.exists_isPurelyTranscendental_finrank_eq_degreeOfIrrationality`,
  `PaperLib.Algebra.one_le_degreeOfIrrationality_iff`,
  `PaperLib.Algebra.degreeOfIrrationality_eq_zero_iff`,
  `PaperLib.Algebra.hasIrrationalityAtMost_iff_degreeOfIrrationality_le`,
  `PaperLib.Algebra.degreeOfIrrationality_eq_finrank`,
  `PaperLib.AlgEquiv.degreeOfIrrationality_eq`,
  `PaperLib.Algebra.degreeOfIrrationality_le_finrank_mul`: attainment, guards, finite algebraic
  formula, `AlgEquiv` invariance, and tower submultiplicativity.
- `PaperLib.Algebra.degreeOfIrrationality_eq_one_iff`,
  `PaperLib.Algebra.degreeOfIrrationality_eq_two_iff`,
  `PaperLib.Algebra.degreeOfIrrationality_eq_two_of_finrank_fieldRange_eq_two`,
  `PaperLib.Algebra.degreeOfIrrationality_eq_gonality`,
  `PaperLib.Algebra.degreeOfIrrationality_mvPolynomial_finTwo_rat`,
  `PaperLib.Algebra.degreeOfIrrationality_pointlessConic_rat`,
  `PaperLib.Algebra.degreeOfIrrationality_gaussianRat`,
  `PaperLib.Algebra.degreeOfIrrationality_algebraicClosure_rat`:
  low-degree classifications, curve gonality bridge, and concrete examples over `ℚ`.
-/

public section

open _root_.IntermediateField _root_.Polynomial
open scoped Cardinal

namespace PaperLib

section Definitions

/-- A field extension `L / K` has irrationality at most `d` if there exists a purely transcendental
intermediate field `E` of `L / K` over which `L` is finite-dimensional of degree at most `d`. -/
@[expose] def Algebra.HasIrrationalityAtMost (K L : Type*) [Field K] [Field L] [Algebra K L]
    (d : ℕ) : Prop :=
  ∃ E : _root_.IntermediateField K L,
    Algebra.IsPurelyTranscendental K E ∧ FiniteDimensional E L ∧ Module.finrank E L ≤ d

/-- Definitional unfolding of `PaperLib.Algebra.HasIrrationalityAtMost`. -/
theorem Algebra.hasIrrationalityAtMost_def (K L : Type*) [Field K] [Field L] [Algebra K L]
    (d : ℕ) :
    Algebra.HasIrrationalityAtMost K L d =
      (∃ E : _root_.IntermediateField K L,
        Algebra.IsPurelyTranscendental K E ∧ FiniteDimensional E L ∧ Module.finrank E L ≤ d) :=
  rfl

/-- Characterization of `PaperLib.Algebra.HasIrrationalityAtMost K L d`. -/
theorem Algebra.hasIrrationalityAtMost_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    {d : ℕ} :
    Algebra.HasIrrationalityAtMost K L d ↔
      ∃ E : _root_.IntermediateField K L,
        Algebra.IsPurelyTranscendental K E ∧ FiniteDimensional E L ∧ Module.finrank E L ≤ d :=
  Iff.rfl

/-- The set of finite extension degrees `Module.finrank E L` as `E` ranges over purely
transcendental intermediate fields of `L / K` with `FiniteDimensional E L`. -/
@[expose] def Algebra.irrationalityDegreeSet (K L : Type*) [Field K] [Field L] [Algebra K L] :
    Set ℕ :=
  {n : ℕ | ∃ E : _root_.IntermediateField K L,
    Algebra.IsPurelyTranscendental K E ∧ FiniteDimensional E L ∧ Module.finrank E L = n}

/-- Definitional unfolding of `PaperLib.Algebra.irrationalityDegreeSet`. -/
theorem Algebra.irrationalityDegreeSet_def (K L : Type*) [Field K] [Field L] [Algebra K L] :
    Algebra.irrationalityDegreeSet K L =
      {n : ℕ | ∃ E : _root_.IntermediateField K L,
        Algebra.IsPurelyTranscendental K E ∧ FiniteDimensional E L ∧ Module.finrank E L = n} :=
  rfl

/-- Membership characterization for `PaperLib.Algebra.irrationalityDegreeSet K L`. -/
theorem Algebra.mem_irrationalityDegreeSet_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n : ℕ} :
    n ∈ Algebra.irrationalityDegreeSet K L ↔
      ∃ E : _root_.IntermediateField K L,
        Algebra.IsPurelyTranscendental K E ∧ FiniteDimensional E L ∧ Module.finrank E L = n :=
  Iff.rfl

/-- The degree of irrationality `irr_K(L)` of a field extension `L / K`, defined as the infimum of
`PaperLib.Algebra.irrationalityDegreeSet K L` (`0` iff no purely transcendental intermediate field
`E` of `L / K` has `FiniteDimensional E L`). -/
@[expose] noncomputable def Algebra.degreeOfIrrationality (K L : Type*) [Field K] [Field L]
    [Algebra K L] : ℕ :=
  sInf (Algebra.irrationalityDegreeSet K L)

/-- Definitional unfolding of `PaperLib.Algebra.degreeOfIrrationality`. -/
theorem Algebra.degreeOfIrrationality_def (K L : Type*) [Field K] [Field L] [Algebra K L] :
    Algebra.degreeOfIrrationality K L = sInf (Algebra.irrationalityDegreeSet K L) :=
  rfl

end Definitions

section BasicProperties

/-- Any degree bound `d` witnessing `PaperLib.Algebra.HasIrrationalityAtMost K L d` satisfies
`1 ≤ d`. -/
theorem Algebra.HasIrrationalityAtMost.one_le {K L : Type*} [Field K] [Field L] [Algebra K L]
    {d : ℕ} (hd : Algebra.HasIrrationalityAtMost K L d) : 1 ≤ d := by
  obtain ⟨_, -, hfin, hle⟩ := hd; let _ := hfin; exact Module.finrank_pos.trans_le hle

/-- Monotonicity of `PaperLib.Algebra.HasIrrationalityAtMost` in the degree bound. -/
theorem Algebra.HasIrrationalityAtMost.mono {K L : Type*} [Field K] [Field L] [Algebra K L]
    {d₁ d₂ : ℕ} (hd : Algebra.HasIrrationalityAtMost K L d₁) (h : d₁ ≤ d₂) :
    Algebra.HasIrrationalityAtMost K L d₂ :=
  let ⟨E, hpt, hfin, hle⟩ := hd; ⟨E, hpt, hfin, hle.trans h⟩

/-- The defining degree set `PaperLib.Algebra.irrationalityDegreeSet K L` is nonempty if and only
if `L / K` admits a purely transcendental intermediate field `E` with
`FiniteDimensional E L`. -/
theorem Algebra.nonempty_irrationalityDegreeSet_iff {K L : Type*} [Field K] [Field L]
    [Algebra K L] :
    (Algebra.irrationalityDegreeSet K L).Nonempty ↔
      ∃ E : _root_.IntermediateField K L,
        Algebra.IsPurelyTranscendental K E ∧ FiniteDimensional E L :=
  ⟨fun ⟨_, E, hpt, hfin, _⟩ ↦ ⟨E, hpt, hfin⟩, fun ⟨E, hpt, hfin⟩ ↦ ⟨_, E, hpt, hfin, rfl⟩⟩

/-- Whenever `L / K` admits a purely transcendental intermediate field over which `L` is
finite-dimensional, `PaperLib.Algebra.degreeOfIrrationality K L` is attained by such an
intermediate field. -/
theorem Algebra.exists_isPurelyTranscendental_finrank_eq_degreeOfIrrationality {K L : Type*}
    [Field K] [Field L] [Algebra K L]
    (h : ∃ E : _root_.IntermediateField K L,
      Algebra.IsPurelyTranscendental K E ∧ FiniteDimensional E L) :
    ∃ E : _root_.IntermediateField K L,
      Algebra.IsPurelyTranscendental K E ∧ FiniteDimensional E L ∧
        Module.finrank E L = Algebra.degreeOfIrrationality K L :=
  Nat.sInf_mem (Algebra.nonempty_irrationalityDegreeSet_iff.mpr h)

/-- One has `1 ≤ PaperLib.Algebra.degreeOfIrrationality K L` if and only if `L / K` admits a
purely transcendental intermediate field `E` with `FiniteDimensional E L`. -/
theorem Algebra.one_le_degreeOfIrrationality_iff {K L : Type*} [Field K] [Field L] [Algebra K L] :
    1 ≤ Algebra.degreeOfIrrationality K L ↔
      ∃ E : _root_.IntermediateField K L,
        Algebra.IsPurelyTranscendental K E ∧ FiniteDimensional E L :=
  ⟨fun h1 ↦ by_contra fun h ↦ by
      rw [Algebra.degreeOfIrrationality_def,
        Set.not_nonempty_iff_eq_empty.mp (mt Algebra.nonempty_irrationalityDegreeSet_iff.mp h),
        Nat.sInf_empty] at h1
      omega,
    fun h ↦ by
      obtain ⟨_, -, hfin, heq⟩ :=
        Algebra.exists_isPurelyTranscendental_finrank_eq_degreeOfIrrationality h
      let _ := hfin; exact heq ▸ Module.finrank_pos⟩

/-- One has `PaperLib.Algebra.degreeOfIrrationality K L = 0` if and only if no purely
transcendental intermediate field `E` of `L / K` satisfies `FiniteDimensional E L`. -/
theorem Algebra.degreeOfIrrationality_eq_zero_iff {K L : Type*} [Field K] [Field L]
    [Algebra K L] :
    Algebra.degreeOfIrrationality K L = 0 ↔
      ¬ ∃ E : _root_.IntermediateField K L,
        Algebra.IsPurelyTranscendental K E ∧ FiniteDimensional E L := by
  rw [← Algebra.one_le_degreeOfIrrationality_iff]; omega

/-- For any purely transcendental intermediate field `E` of `L / K` with `FiniteDimensional E L`,
`PaperLib.Algebra.degreeOfIrrationality K L ≤ Module.finrank E L`. -/
theorem Algebra.degreeOfIrrationality_le_finrank {K L : Type*} [Field K] [Field L] [Algebra K L]
    (E : _root_.IntermediateField K L) [hpt : Algebra.IsPurelyTranscendental K E]
    [hfin : FiniteDimensional E L] :
    Algebra.degreeOfIrrationality K L ≤ Module.finrank E L :=
  Nat.sInf_le ⟨E, hpt, hfin, rfl⟩

/-- When `1 ≤ PaperLib.Algebra.degreeOfIrrationality K L`,
`PaperLib.Algebra.HasIrrationalityAtMost K L d` is equivalent to
`PaperLib.Algebra.degreeOfIrrationality K L ≤ d`. -/
theorem Algebra.hasIrrationalityAtMost_iff_degreeOfIrrationality_le {K L : Type*} [Field K]
    [Field L] [Algebra K L] (h : 1 ≤ Algebra.degreeOfIrrationality K L) {d : ℕ} :
    Algebra.HasIrrationalityAtMost K L d ↔ Algebra.degreeOfIrrationality K L ≤ d :=
  ⟨fun ⟨E, hpt, hfin, hle⟩ ↦ by
      let _ := hpt; let _ := hfin; exact (Algebra.degreeOfIrrationality_le_finrank E).trans hle,
    fun hle ↦
      let ⟨E, hpt, hfin, heq⟩ :=
        Algebra.exists_isPurelyTranscendental_finrank_eq_degreeOfIrrationality
          (Algebra.one_le_degreeOfIrrationality_iff.mp h)
      ⟨E, hpt, hfin, heq ▸ hle⟩⟩

/-- Whenever `s : Set L` is algebraically independent over `K` and `L` is finite-dimensional over
`IntermediateField.adjoin K s`, one has `1 ≤ PaperLib.Algebra.degreeOfIrrationality K L` and
`PaperLib.Algebra.degreeOfIrrationality K L ≤ Module.finrank (IntermediateField.adjoin K s) L`. -/
theorem Algebra.one_le_and_degreeOfIrrationality_le_finrank_adjoin {K L : Type*} [Field K]
    [Field L] [Algebra K L] {s : Set L} (hs : _root_.AlgebraicIndependent K ((↑) : s → L))
    [FiniteDimensional (_root_.IntermediateField.adjoin K s) L] :
    1 ≤ Algebra.degreeOfIrrationality K L ∧
      Algebra.degreeOfIrrationality K L ≤
        Module.finrank (_root_.IntermediateField.adjoin K s) L := by
  have hpt := AlgebraicIndependent.isPurelyTranscendental_adjoin_range hs
  rw [Subtype.range_val] at hpt; let _ := hpt
  exact ⟨Algebra.one_le_degreeOfIrrationality_iff.mpr
      ⟨_root_.IntermediateField.adjoin K s, hpt, ‹_›⟩,
    Algebra.degreeOfIrrationality_le_finrank (_root_.IntermediateField.adjoin K s)⟩

/-- Exact degree-of-irrationality formula for finite algebraic extensions: when
`FiniteDimensional K L`, `PaperLib.Algebra.degreeOfIrrationality K L = Module.finrank K L`. -/
theorem Algebra.degreeOfIrrationality_eq_finrank (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] :
    Algebra.degreeOfIrrationality K L = Module.finrank K L := by
  have hbot_pt : Algebra.IsPurelyTranscendental K ↥(⊥ : _root_.IntermediateField K L) :=
    AlgEquiv.isPurelyTranscendental (_root_.IntermediateField.botEquiv K L).symm
  have hbot_fin : FiniteDimensional ↥(⊥ : _root_.IntermediateField K L) L :=
    Module.Finite.of_restrictScalars_finite K ↥(⊥ : _root_.IntermediateField K L) L
  let _ := hbot_pt; let _ := hbot_fin
  refine le_antisymm
    ((Algebra.degreeOfIrrationality_le_finrank (⊥ : _root_.IntermediateField K L)).trans_eq
      _root_.IntermediateField.finrank_bot')
    (le_csInf ⟨_, ⊥, hbot_pt, hbot_fin, rfl⟩ ?_)
  rintro _ ⟨E, hpt, -, rfl⟩
  have hsurj : Function.Surjective (algebraMap K E) :=
    (Algebra.isPurelyTranscendental_and_isAlgebraic_iff K E).mp ⟨hpt, inferInstance⟩
  have hE : E = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
    obtain ⟨c, hc⟩ := hsurj ⟨x, hx⟩
    exact _root_.IntermediateField.mem_bot.mpr ⟨c, congrArg Subtype.val hc⟩
  subst hE; exact _root_.IntermediateField.finrank_bot'.symm.le

private lemma map_intermediateField_transfer {K L L' : Type*} [Field K] [Field L] [Field L']
    [Algebra K L] [Algebra K L'] (e : L ≃ₐ[K] L') (E : _root_.IntermediateField K L) :
    (Algebra.IsPurelyTranscendental K E ↔
        Algebra.IsPurelyTranscendental K ↥(E.map e.toAlgHom)) ∧
      (FiniteDimensional E L ↔ FiniteDimensional ↥(E.map e.toAlgHom) L') ∧
      Module.finrank ↥(E.map e.toAlgHom) L' = Module.finrank E L := by
  let eE : E ≃ₐ[K] ↥(E.map e.toAlgHom) := E.equivMap e.toAlgHom
  have hcomm : (algebraMap ↥(E.map e.toAlgHom) L').comp eE.toRingEquiv.toRingHom =
      e.toRingEquiv.toRingHom.comp (algebraMap E L) := RingHom.ext fun _ ↦ rfl
  have hcomm' : (algebraMap E L).comp eE.symm.toRingEquiv.toRingHom =
      e.symm.toRingEquiv.toRingHom.comp (algebraMap ↥(E.map e.toAlgHom) L') :=
    RingHom.ext fun y ↦ e.injective (by simpa using (RingHom.congr_fun hcomm (eE.symm y)).symm)
  exact ⟨AlgEquiv.isPurelyTranscendental_iff eE,
    ⟨fun _ ↦ Module.Finite.of_equiv_equiv eE.toRingEquiv e.toRingEquiv hcomm,
      fun _ ↦ Module.Finite.of_equiv_equiv eE.symm.toRingEquiv e.symm.toRingEquiv hcomm'⟩,
    (_root_.Algebra.finrank_eq_of_equiv_equiv eE.toRingEquiv e.toRingEquiv hcomm).symm⟩

/-- Bounded irrationality is invariant under `K`-algebra equivalences `e : L ≃ₐ[K] L'`. -/
theorem AlgEquiv.hasIrrationalityAtMost_iff {K L L' : Type*} [Field K] [Field L] [Field L']
    [Algebra K L] [Algebra K L'] (e : L ≃ₐ[K] L') {d : ℕ} :
    Algebra.HasIrrationalityAtMost K L d ↔ Algebra.HasIrrationalityAtMost K L' d :=
  ⟨fun ⟨E, hpt, hfin, hle⟩ ↦
      let ⟨h1, h2, hr⟩ := map_intermediateField_transfer e E
      ⟨E.map e.toAlgHom, h1.mp hpt, h2.mp hfin, hr.trans_le hle⟩,
    fun ⟨E', hpt', hfin', hle'⟩ ↦
      let ⟨h1, h2, hr⟩ := map_intermediateField_transfer e.symm E'
      ⟨E'.map e.symm.toAlgHom, h1.mp hpt', h2.mp hfin', hr.trans_le hle'⟩⟩

/-- Any `K`-algebra equivalence `e : L ≃ₐ[K] L'` preserves
`PaperLib.Algebra.degreeOfIrrationality`. -/
theorem AlgEquiv.degreeOfIrrationality_eq {K L L' : Type*} [Field K] [Field L] [Field L']
    [Algebra K L] [Algebra K L'] (e : L ≃ₐ[K] L') :
    Algebra.degreeOfIrrationality K L = Algebra.degreeOfIrrationality K L' := by
  rw [Algebra.degreeOfIrrationality_def, Algebra.degreeOfIrrationality_def]; congr 1; ext n
  exact ⟨fun ⟨E, hpt, hfin, hr⟩ ↦
      let ⟨h1, h2, hk⟩ := map_intermediateField_transfer e E
      ⟨E.map e.toAlgHom, h1.mp hpt, h2.mp hfin, hk.trans hr⟩,
    fun ⟨E', hpt', hfin', hr'⟩ ↦
      let ⟨h1, h2, hk⟩ := map_intermediateField_transfer e.symm E'
      ⟨E'.map e.symm.toAlgHom, h1.mp hpt', h2.mp hfin', hk.trans hr'⟩⟩

/-- Upper-step tower submultiplicativity: if `E : IntermediateField K L` satisfies
`1 ≤ PaperLib.Algebra.degreeOfIrrationality K E` and `FiniteDimensional E L`, then
`1 ≤ PaperLib.Algebra.degreeOfIrrationality K L` and
`PaperLib.Algebra.degreeOfIrrationality K L ≤
  Module.finrank E L * PaperLib.Algebra.degreeOfIrrationality K E`. -/
theorem Algebra.degreeOfIrrationality_le_finrank_mul {K L : Type*} [Field K] [Field L]
    [Algebra K L] (E : _root_.IntermediateField K L)
    (hE : 1 ≤ Algebra.degreeOfIrrationality K E) [FiniteDimensional E L] :
    1 ≤ Algebra.degreeOfIrrationality K L ∧
      Algebra.degreeOfIrrationality K L ≤
        Module.finrank E L * Algebra.degreeOfIrrationality K E := by
  obtain ⟨F, hF_pt, hF_fin, hF_rank⟩ :=
    Algebra.exists_isPurelyTranscendental_finrank_eq_degreeOfIrrationality
      (Algebra.one_le_degreeOfIrrationality_iff.mp hE)
  let _ := hF_pt; let _ := hF_fin
  let F' : _root_.IntermediateField K L := F.map E.val
  let eF : F ≃ₐ[K] ↥F' := F.equivMap E.val
  have hF'_pt : Algebra.IsPurelyTranscendental K ↥F' := AlgEquiv.isPurelyTranscendental eF
  let _ := hF'_pt
  have hle_FE : F' ≤ E := by rintro _ ⟨y, -, rfl⟩; exact y.2
  let F'' : _root_.IntermediateField ↥F' L := _root_.IntermediateField.extendScalars hle_FE
  let eE : E ≃+* ↥F'' :=
    { toFun x := ⟨x.1, x.2⟩, invFun x := ⟨x.1, x.2⟩,
      left_inv _ := rfl, right_inv _ := rfl, map_mul' _ _ := rfl, map_add' _ _ := rfl }
  have hcomm_F : (algebraMap ↥F' ↥F'').comp eF.toRingEquiv.toRingHom =
      eE.toRingHom.comp (algebraMap F E) := RingHom.ext fun _ ↦ rfl
  have hcomm_L : (algebraMap ↥F'' L).comp eE.toRingHom =
      (RingEquiv.refl L).toRingHom.comp (algebraMap E L) := RingHom.ext fun _ ↦ rfl
  let _ : FiniteDimensional ↥F' ↥F'' := Module.Finite.of_equiv_equiv eF.toRingEquiv eE hcomm_F
  let _ : FiniteDimensional ↥F'' L := Module.Finite.of_equiv_equiv eE (RingEquiv.refl L) hcomm_L
  have hfin_F'_L : FiniteDimensional ↥F' L := FiniteDimensional.trans ↥F' ↥F'' L
  let _ := hfin_F'_L
  have hmul : Module.finrank ↥F' L = Module.finrank E L * Algebra.degreeOfIrrationality K E := by
    rw [← Module.finrank_mul_finrank ↥F' ↥F'' L,
      ← _root_.Algebra.finrank_eq_of_equiv_equiv eF.toRingEquiv eE hcomm_F,
      ← _root_.Algebra.finrank_eq_of_equiv_equiv eE (RingEquiv.refl L) hcomm_L, hF_rank,
      Nat.mul_comm]
  exact ⟨Algebra.one_le_degreeOfIrrationality_iff.mpr ⟨F', hF'_pt, hfin_F'_L⟩,
    (Algebra.degreeOfIrrationality_le_finrank F').trans_eq hmul⟩

end BasicProperties

section ClassificationsAndGonality

/-- Unconditional rationality characterization: `PaperLib.Algebra.degreeOfIrrationality K L = 1`
if and only if `L / K` is purely transcendental. -/
theorem Algebra.degreeOfIrrationality_eq_one_iff (K L : Type*) [Field K] [Field L] [Algebra K L] :
    Algebra.degreeOfIrrationality K L = 1 ↔ Algebra.IsPurelyTranscendental K L := by
  refine ⟨fun h1 ↦ ?_, fun hpt ↦ ?_⟩
  · have hge1 : 1 ≤ Algebra.degreeOfIrrationality K L := by omega
    obtain ⟨E, hE_pt, hE_fin, hE_rank⟩ :=
      Algebra.exists_isPurelyTranscendental_finrank_eq_degreeOfIrrationality
        (Algebra.one_le_degreeOfIrrationality_iff.mp hge1)
    let _ := hE_pt; let _ := hE_fin
    have htop : E = ⊤ := _root_.IntermediateField.finrank_eq_one_iff_eq_top.mp (hE_rank.trans h1)
    subst htop
    exact AlgEquiv.isPurelyTranscendental
      (_root_.IntermediateField.topEquiv (F := K) (E := L))
  · let _ := hpt
    have htop_pt : Algebra.IsPurelyTranscendental K ↥(⊤ : _root_.IntermediateField K L) :=
      AlgEquiv.isPurelyTranscendental (_root_.IntermediateField.topEquiv (F := K) (E := L)).symm
    have htop_fin : FiniteDimensional ↥(⊤ : _root_.IntermediateField K L) L :=
      Module.finite_of_finrank_pos (by rw [_root_.IntermediateField.finrank_top]; omega)
    let _ := htop_pt; let _ := htop_fin
    have hle := (Algebra.degreeOfIrrationality_le_finrank
      (⊤ : _root_.IntermediateField K L)).trans_eq _root_.IntermediateField.finrank_top
    have hge := Algebra.one_le_degreeOfIrrationality_iff.mpr ⟨⊤, htop_pt, htop_fin⟩
    omega

/-- Every field `K` has degree of irrationality `1` over itself. -/
@[simp]
theorem Algebra.degreeOfIrrationality_self (K : Type*) [Field K] :
    Algebra.degreeOfIrrationality K K = 1 :=
  (Algebra.degreeOfIrrationality_eq_one_iff K K).mpr inferInstance

/-- Every multivariate rational function field `FractionRing (MvPolynomial ι K)` has degree of
irrationality `1` over `K`. -/
@[simp]
theorem MvPolynomial.degreeOfIrrationality_fractionRing (K ι : Type*) [Field K] :
    Algebra.degreeOfIrrationality K (FractionRing (_root_.MvPolynomial ι K)) = 1 :=
  (Algebra.degreeOfIrrationality_eq_one_iff K
    (FractionRing (_root_.MvPolynomial ι K))).mpr inferInstance

/-- The univariate rational function field `RatFunc K` has degree of irrationality `1` over
`K`. -/
@[simp]
theorem RatFunc.degreeOfIrrationality (K : Type*) [Field K] :
    Algebra.degreeOfIrrationality K (_root_.RatFunc K) = 1 :=
  (Algebra.degreeOfIrrationality_eq_one_iff K (_root_.RatFunc K)).mpr inferInstance

/-- Whenever `1 ≤ PaperLib.Algebra.degreeOfIrrationality K L` and `L / K` is not purely
transcendental, `2 ≤ PaperLib.Algebra.degreeOfIrrationality K L`. -/
theorem Algebra.two_le_degreeOfIrrationality_of_not_isPurelyTranscendental {K L : Type*}
    [Field K] [Field L] [Algebra K L] (h1 : 1 ≤ Algebra.degreeOfIrrationality K L)
    (hnot : ¬ Algebra.IsPurelyTranscendental K L) :
    2 ≤ Algebra.degreeOfIrrationality K L := by
  have hne := mt (Algebra.degreeOfIrrationality_eq_one_iff K L).mp hnot; omega

/-- Any field extension `L / K` that is not purely transcendental and admits a purely
transcendental intermediate field `E` of degree `Module.finrank E L = 2` has exact degree of
irrationality `2`. -/
theorem Algebra.degreeOfIrrationality_eq_two_of_finrank_eq_two {K L : Type*} [Field K] [Field L]
    [Algebra K L] {E : _root_.IntermediateField K L} (hpt : Algebra.IsPurelyTranscendental K E)
    (hrank : Module.finrank E L = 2) (hnot : ¬ Algebra.IsPurelyTranscendental K L) :
    Algebra.degreeOfIrrationality K L = 2 := by
  have hfin : FiniteDimensional E L := Module.finite_of_finrank_pos (by omega)
  let _ := hpt; let _ := hfin
  have hle := (Algebra.degreeOfIrrationality_le_finrank E).trans_eq hrank
  have hge := Algebra.two_le_degreeOfIrrationality_of_not_isPurelyTranscendental
    (Algebra.one_le_degreeOfIrrationality_iff.mpr ⟨E, hpt, hfin⟩) hnot
  omega

/-- Exact quadratic irrationality characterization: `PaperLib.Algebra.degreeOfIrrationality K L = 2`
if and only if `L / K` is not purely transcendental and admits a purely transcendental intermediate
field `E` with `Module.finrank E L = 2`. -/
theorem Algebra.degreeOfIrrationality_eq_two_iff (K L : Type*) [Field K] [Field L] [Algebra K L] :
    Algebra.degreeOfIrrationality K L = 2 ↔
      ¬ Algebra.IsPurelyTranscendental K L ∧
        ∃ E : _root_.IntermediateField K L,
          Algebra.IsPurelyTranscendental K E ∧ Module.finrank E L = 2 := by
  refine ⟨fun h2 ↦ ⟨fun hpt ↦ by
      have h1 := (Algebra.degreeOfIrrationality_eq_one_iff K L).mpr hpt; omega, ?_⟩,
    fun ⟨hnot, _, hpt, hrank⟩ ↦ Algebra.degreeOfIrrationality_eq_two_of_finrank_eq_two hpt hrank
      hnot⟩
  have hge1 : 1 ≤ Algebra.degreeOfIrrationality K L := by omega
  obtain ⟨E, hpt, -, hrank⟩ :=
    Algebra.exists_isPurelyTranscendental_finrank_eq_degreeOfIrrationality
      (Algebra.one_le_degreeOfIrrationality_iff.mp hge1)
  exact ⟨E, hpt, hrank.trans h2⟩

/-- Double-cover criterion via `AlgHom`: if `φ : M →ₐ[K] L` is a `K`-algebra homomorphism from a
purely transcendental extension `M / K` such that `Module.finrank φ.fieldRange L = 2` and `L / K`
is not purely transcendental, then `PaperLib.Algebra.degreeOfIrrationality K L = 2`. -/
theorem Algebra.degreeOfIrrationality_eq_two_of_finrank_fieldRange_eq_two {K M L : Type*}
    [Field K] [Field M] [Field L] [Algebra K M] [Algebra K L] [Algebra.IsPurelyTranscendental K M]
    (φ : M →ₐ[K] L) (hrank : Module.finrank φ.fieldRange L = 2)
    (hnot : ¬ Algebra.IsPurelyTranscendental K L) :
    Algebra.degreeOfIrrationality K L = 2 :=
  Algebra.degreeOfIrrationality_eq_two_of_finrank_eq_two
    (AlgEquiv.isPurelyTranscendental φ.equivFieldRange) hrank hnot

/-- Curve-dimension bridge: for every one-variable algebraic function field
`TauCeti.IsFunctionField K L`, the degree of irrationality coincides with `TauCeti.gonality K L`. -/
theorem Algebra.degreeOfIrrationality_eq_gonality {K L : Type*} [Field K] [Field L] [Algebra K L]
    (hF : TauCeti.IsFunctionField K L) :
    Algebra.degreeOfIrrationality K L = TauCeti.gonality K L := by
  rw [Algebra.degreeOfIrrationality_def, TauCeti.gonality_def]; congr 1; ext n
  refine ⟨fun ⟨E, hpt, hfin, hrank⟩ ↦ ?_, fun ⟨x, hx, hfin, hrank⟩ ↦ ?_⟩
  · let _ := hpt; let _ := hfin
    let s := Algebra.IsPurelyTranscendental.transcendenceSet K E
    have hcard : #s = 1 :=
      (Algebra.IsPurelyTranscendental.cardinalMk_transcendenceSet_eq_trdeg K E).trans
        hF.trdeg_eq_one_of_isAlgebraic_top
    obtain ⟨⟨y, hys⟩⟩ := Cardinal.mk_ne_zero_iff.mp (hcard.symm ▸ one_ne_zero)
    have hsub : Subsingleton s := Cardinal.le_one_iff_subsingleton.mp hcard.le
    have hs_eq : s = {y} := Set.ext fun z ↦
      ⟨fun hz ↦ congrArg Subtype.val (hsub.elim ⟨z, hz⟩ ⟨y, hys⟩), fun hz ↦ hz ▸ hys⟩
    have hy : Transcendental K y :=
      (Algebra.IsPurelyTranscendental.algebraicIndependent_transcendenceSet K E).transcendental
        ⟨y, hys⟩
    have hadj_E : K⟮y⟯ = ⊤ :=
      hs_eq ▸ Algebra.IsPurelyTranscendental.adjoin_transcendenceSet_eq_top K E
    set yL : L := (y : L)
    have hE_eq : E = K⟮yL⟯ := by
      have hmap : (K⟮y⟯ : _root_.IntermediateField K E).map E.val = K⟮yL⟯ := by
        simpa [yL] using _root_.IntermediateField.adjoin_map K {y} E.val
      rw [hadj_E, ← AlgHom.fieldRange_eq_map, E.fieldRange_val] at hmap; exact hmap
    rw [hE_eq] at hfin hrank
    exact ⟨yL, (transcendental_algebraMap_iff E.val.injective).mpr hy, hfin, hrank⟩
  · have hfam : _root_.AlgebraicIndependent K (fun _ : Unit ↦ x) :=
      algebraicIndependent_unique_type_iff.mpr hx
    have hpt := AlgebraicIndependent.isPurelyTranscendental_adjoin_range hfam
    rw [Set.range_const] at hpt
    exact ⟨K⟮x⟯, hpt, hfin, hrank⟩

end ClassificationsAndGonality

section ConcreteWitnesses

open scoped TauCeti.PointlessConicModel
attribute [local instance 2000] _root_.RatFunc.instAlgebraOfPolynomial

/-- The function field `FractionRing (MvPolynomial (Fin 2) ℚ)` of `ℙ²_ℚ` has degree of
irrationality `1` over `ℚ`. -/
theorem Algebra.degreeOfIrrationality_mvPolynomial_finTwo_rat :
    Algebra.degreeOfIrrationality ℚ (FractionRing (_root_.MvPolynomial (Fin 2) ℚ)) = 1 := by
  convert MvPolynomial.degreeOfIrrationality_fractionRing ℚ (Fin 2)
  exact Subsingleton.elim _ _

/-- The function field of the pointless conic `x^2 + y^2 + 1 = 0` over `ℚ` has transcendence
degree `1` and degree of irrationality `2`. -/
theorem Algebra.degreeOfIrrationality_pointlessConic_rat :
    _root_.Algebra.trdeg ℚ (TauCeti.PointlessConicModel.FunctionField ℚ) = 1 ∧
      Algebra.degreeOfIrrationality ℚ (TauCeti.PointlessConicModel.FunctionField ℚ) = 2 := by
  have hw := TauCeti.PointlessConicModel.rat_witness
  exact ⟨hw.1.trdeg_eq_one, (Algebra.degreeOfIrrationality_eq_gonality hw.1).trans hw.2.2.2.1⟩

private lemma irreducible_and_natDegree_X_sq_add_one_rat :
    Irreducible (X ^ 2 + 1 : ℚ[X]) ∧ (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by
  refine ⟨?_, by rw [← C_1, natDegree_X_pow_add_C]⟩
  rw [show (X ^ 2 + 1 : ℚ[X]) = X ^ 2 - C (-1 : ℚ) by simp [sub_neg_eq_add]]
  exact irreducible_X_pow_sub_C_of_prime Nat.prime_two fun r hr ↦ by
    have hpos : (0 : ℚ) < r ^ 2 + 1 := by positivity
    linarith

/-- Local irreducibility instance for `X ^ 2 + 1 : ℚ[X]`. -/
local instance Algebra.instFactIrreducibleXSqAddOneRat : Fact (Irreducible (X ^ 2 + 1 : ℚ[X])) :=
  ⟨irreducible_and_natDegree_X_sq_add_one_rat.1⟩

/-- The quadratic number field `AdjoinRoot (X ^ 2 + 1 : ℚ[X])` has degree of irrationality `2`
over `ℚ`. -/
theorem Algebra.degreeOfIrrationality_gaussianRat :
    Algebra.degreeOfIrrationality ℚ (AdjoinRoot (X ^ 2 + 1 : ℚ[X])) = 2 := by
  have hp := irreducible_and_natDegree_X_sq_add_one_rat
  have : FiniteDimensional ℚ (AdjoinRoot (X ^ 2 + 1 : ℚ[X])) :=
    (AdjoinRoot.powerBasis hp.1.ne_zero).finite
  rw [Algebra.degreeOfIrrationality_eq_finrank, (AdjoinRoot.powerBasis hp.1.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim, hp.2]

private lemma not_finiteDimensional_algebraicClosure_rat :
    ¬ FiniteDimensional ℚ (AlgebraicClosure ℚ) := by
  intro hfin
  let d := Module.finrank ℚ (AlgebraicClosure ℚ)
  let p : ℚ[X] := X ^ (d + 2) - X - 1
  have hp_irr : Irreducible p := Polynomial.X_pow_sub_X_sub_one_irreducible_rat (by omega)
  have hp_le : p.natDegree ≤ d + 2 :=
    (natDegree_sub_le _ _).trans (max_le
      ((natDegree_sub_le _ _).trans (max_le (by rw [natDegree_X_pow])
        (by rw [natDegree_X]; omega)))
      (by rw [natDegree_one]; omega))
  have hp_coeff : p.coeff (d + 2) = 1 := by
    simp only [p, coeff_sub, coeff_X_pow, coeff_X, coeff_one]; simp
  have hp_deg : p.natDegree = d + 2 :=
    le_antisymm hp_le (le_natDegree_of_ne_zero (hp_coeff.symm ▸ one_ne_zero))
  have hp_ne : p.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hp_irr.ne_zero, hp_deg]
    exact Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ) p hp_ne
  have hmin : p * C p.leadingCoeff⁻¹ = minpoly ℚ z := minpoly.eq_of_irreducible hp_irr hz
  have hdeg_min : (minpoly ℚ z).natDegree = d + 2 := by
    rw [← hmin, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hp_irr.ne_zero)), hp_deg]
  have hle : (minpoly ℚ z).natDegree ≤ d := minpoly.natDegree_le z
  omega

/-- The algebraic closure `AlgebraicClosure ℚ` admits no purely transcendental intermediate field
of finite codimension over `ℚ`, showing that
`PaperLib.Algebra.degreeOfIrrationality ℚ (AlgebraicClosure ℚ) = 0`. -/
theorem Algebra.degreeOfIrrationality_algebraicClosure_rat :
    Algebra.degreeOfIrrationality ℚ (AlgebraicClosure ℚ) = 0 ∧
      ¬ Algebra.HasIrrationalityAtMost ℚ (AlgebraicClosure ℚ) 1 := by
  have hno : ¬ ∃ E : _root_.IntermediateField ℚ (AlgebraicClosure ℚ),
      Algebra.IsPurelyTranscendental ℚ E ∧ FiniteDimensional E (AlgebraicClosure ℚ) := by
    rintro ⟨E, hpt, hfin⟩; let _ := hfin
    have hsurj : Function.Surjective (algebraMap ℚ E) :=
      (Algebra.isPurelyTranscendental_and_isAlgebraic_iff ℚ E).mp ⟨hpt, inferInstance⟩
    have hE : E = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
      obtain ⟨c, hc⟩ := hsurj ⟨x, hx⟩
      exact _root_.IntermediateField.mem_bot.mpr ⟨c, congrArg Subtype.val hc⟩
    subst hE
    have hpos : 0 < Module.finrank ℚ (AlgebraicClosure ℚ) := by
      rw [← _root_.IntermediateField.finrank_bot']
      exact Module.finrank_pos
    exact not_finiteDimensional_algebraicClosure_rat (Module.finite_of_finrank_pos hpos)
  exact ⟨Algebra.degreeOfIrrationality_eq_zero_iff.mpr hno,
    fun ⟨E, hpt, hfin, _⟩ ↦ hno ⟨E, hpt, hfin⟩⟩

-- Summary of concrete examples over `ℚ` with degrees of irrationality `1`, `2`
-- (in transcendence degrees `1` and `0`), and `0`.
example :
    Algebra.degreeOfIrrationality ℚ (FractionRing (_root_.MvPolynomial (Fin 2) ℚ)) = 1 ∧
      Algebra.HasIrrationalityAtMost ℚ (FractionRing (_root_.MvPolynomial (Fin 2) ℚ)) 1 ∧
      Algebra.degreeOfIrrationality ℚ (TauCeti.PointlessConicModel.FunctionField ℚ) = 2 ∧
      ¬ Algebra.HasIrrationalityAtMost ℚ (TauCeti.PointlessConicModel.FunctionField ℚ) 1 ∧
      Algebra.degreeOfIrrationality ℚ (AdjoinRoot (X ^ 2 + 1 : ℚ[X])) = 2 ∧
      Algebra.degreeOfIrrationality ℚ (AlgebraicClosure ℚ) = 0 := by
  have h1 := Algebra.degreeOfIrrationality_mvPolynomial_finTwo_rat
  have h2 := Algebra.degreeOfIrrationality_pointlessConic_rat.2
  have h1_ge :
      1 ≤ Algebra.degreeOfIrrationality ℚ (FractionRing (_root_.MvPolynomial (Fin 2) ℚ)) := by
    omega
  have h2_ge :
      1 ≤ Algebra.degreeOfIrrationality ℚ (TauCeti.PointlessConicModel.FunctionField ℚ) := by
    omega
  refine ⟨h1, (Algebra.hasIrrationalityAtMost_iff_degreeOfIrrationality_le h1_ge).mpr h1.le, h2,
    fun hle1 ↦ ?_, Algebra.degreeOfIrrationality_gaussianRat,
    Algebra.degreeOfIrrationality_algebraicClosure_rat.1⟩
  have := (Algebra.hasIrrationalityAtMost_iff_degreeOfIrrationality_le h2_ge).mp hle1; omega

end ConcreteWitnesses

end PaperLib
