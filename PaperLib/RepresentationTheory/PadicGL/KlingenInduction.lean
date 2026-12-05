/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.PadicGL.FrobeniusReciprocity
public import PaperLib.RepresentationTheory.PadicGL.KlingenClifford

import Mathlib.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Transvection
import TauCeti.LinearAlgebra.Matrix.Nondegenerate
import TauCeti.LinearAlgebra.Matrix.UnitaryTransvection
import TauCeti.NumberTheory.LocalField.Uniformizer

/-!
# General-Rank Klingen Subgroups and Symplectic Transvection Sections

Under standard Lean axioms, algebraic and topological infrastructure for Dijols--Prasad's
inductive Klingen mirabolic
analysis on $\mathrm{GL}_{2n}(F)$:

1. **Symplectic transvections and open local continuous sections**:
   `PadicGL.exists_unit_sq_ne_one_local`, `PadicGL.modularChar_eq_one_of_mem_commutator`, and
   `PadicGL.antiDiagSymplectic_local_sections`.
2. **General-rank Klingen subgroups and semidirect decompositions**: `PadicGL.klingenEnvelope`,
   `PadicGL.klingenUnit`, `PadicGL.klingenU`, `PadicGL.klingenUPrime`, `PadicGL.klingenMiddleHom`,
   `PadicGL.symplecticMirabolic_succ_factor`, and `PadicGL.maxUnipotent_succ_factor`.

## Main declarations

* `PadicGL.exists_unit_sq_ne_one_local`, `PadicGL.modularChar_eq_one_of_mem_commutator`,
  `PadicGL.antiDiagSymplectic_local_sections`
* `PadicGL.klingenEnvelope`, `PadicGL.klingenUnit`, `PadicGL.klingenU`, `PadicGL.klingenUPrime`,
  `PadicGL.klingenMiddleHom`
* `PadicGL.symplecticMirabolic_succ_factor`, `PadicGL.maxUnipotent_succ_factor`
* `PadicGL.klingenU_nontrivial_witness`
-/

@[expose] public section

open Matrix Finset MeasureTheory ValuativeRel
open scoped NNReal Pointwise Topology

namespace PadicGL

open scoped PaperLib.ZelevinskyLanglands

universe u

/-! ### Section 1: Anti-diagonal symplectic transvections and local continuous sections -/

section SymplecticSections

/-- Every nonarchimedean local field $F$ admits a nonzero element $a \neq 0$ with $a^2 \neq 1$. -/
theorem exists_unit_sq_ne_one_local (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] : ∃ a : F, a ≠ 0 ∧ a ^ 2 ≠ 1 := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer F
  obtain ⟨w, hw_irr, hw_eq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp hϖ
  have hϖ_lt : ValuativeRel.valuation F (ϖ : F) < 1 := by
    rw [← hw_eq]
    exact lt_of_le_of_ne ((Valuation.mem_integer_iff _ _).mp w.2) fun h1 ↦
      hw_irr.not_isUnit ((Valuation.Integers.isUnit_iff_valuation_eq_one
        (Valuation.integer.integers (ValuativeRel.valuation F))).mpr h1)
  refine ⟨(ϖ : F), ϖ.ne_zero, fun hsq ↦ ?_⟩
  have hv1 : ValuativeRel.valuation F ((ϖ : F) ^ 2) = 1 := by rw [hsq, map_one]
  rw [pow_two, map_mul] at hv1
  have hlt1 : ValuativeRel.valuation F (ϖ : F) * ValuativeRel.valuation F (ϖ : F) < 1 * 1 :=
    mul_lt_mul' hϖ_lt.le hϖ_lt zero_le zero_lt_one
  rw [mul_one, hv1] at hlt1
  exact lt_irrefl _ hlt1

/-- The modular character of any locally compact group vanishes (equals $1$) on the image of any
commutator subgroup under a group homomorphism. -/
theorem modularChar_eq_one_of_mem_commutator {H G : Type*} [Group H] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (f : H →* G) {x : H} (hx : x ∈ commutator H) :
    Measure.modularCharacter (f x) = 1 := by
  have hle : commutator H ≤ ((Measure.modularCharacter : G →* ℝ≥0).comp f).ker := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, commutatorElement_def]
    let φ := (Measure.modularCharacter : G →* ℝ≥0).comp f
    change φ (a * b * a⁻¹ * b⁻¹) = 1
    have ha : φ a ≠ 0 := fun h ↦ one_ne_zero <| by
      have h1 := congrArg (· * φ a⁻¹) h; rwa [zero_mul, ← map_mul, mul_inv_cancel, map_one] at h1
    have hb : φ b ≠ 0 := fun h ↦ one_ne_zero <| by
      have h1 := congrArg (· * φ b⁻¹) h; rwa [zero_mul, ← map_mul, mul_inv_cancel, map_one] at h1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (φ a) (φ b),
      mul_inv_cancel_right₀ ha, mul_inv_cancel₀ hb]
  exact hle hx

/-- Alternating property $v \cdot (J_{2r} v) = 0$ of the anti-diagonal symplectic form. -/
theorem dotProduct_antiDiagJ_self {F : Type*} [Field F] (r : ℕ) (v : Fin (2 * r) → F) :
    v ⬝ᵥ (antiDiagJ F r *ᵥ v) = 0 := by
  simpa [symplecticBilinForm_apply] using symplecticBilinForm_isAlt F r v

/-- Skew-symmetry $x \cdot (J_{2r} y) = -(y \cdot (J_{2r} x))$ of the anti-diagonal symplectic
form. -/
theorem dotProduct_antiDiagJ_swap {F : Type*} [Field F] (r : ℕ) (x y : Fin (2 * r) → F) :
    x ⬝ᵥ (antiDiagJ F r *ᵥ y) = -(y ⬝ᵥ (antiDiagJ F r *ᵥ x)) := by
  calc x ⬝ᵥ (antiDiagJ F r *ᵥ y)
      = (x ᵥ* antiDiagJ F r) ⬝ᵥ y := Matrix.dotProduct_mulVec x (antiDiagJ F r) y
    _ = y ⬝ᵥ (x ᵥ* antiDiagJ F r) := dotProduct_comm _ _
    _ = y ⬝ᵥ ((antiDiagJ F r)ᵀ *ᵥ x) := by rw [Matrix.mulVec_transpose]
    _ = -(y ⬝ᵥ (antiDiagJ F r *ᵥ x)) := by
        rw [antiDiagJ_transpose, Matrix.neg_mulVec, dotProduct_neg]

private def antiDiagTransvection {F : Type*} [Field F] (r : ℕ) (v : Fin (2 * r) → F) (c : F) :
    antiDiagSymplectic F r :=
  have hv : (RingHom.id F ∘ v) ⬝ᵥ (antiDiagJ F r *ᵥ v) = 0 := dotProduct_antiDiagJ_self r v
  ⟨{ val := (antiDiagJ F r).unitaryTransvection (RingHom.id F) v c
     inv := (antiDiagJ F r).unitaryTransvection (RingHom.id F) v (-c)
     val_inv := by
       rw [Matrix.unitaryTransvection_mul_unitaryTransvection hv, add_neg_cancel,
         Matrix.unitaryTransvection_zero]
     inv_val := by
       rw [Matrix.unitaryTransvection_mul_unitaryTransvection hv, neg_add_cancel,
         Matrix.unitaryTransvection_zero] },
   by
     rw [mem_antiDiagSymplectic_iff]
     have h := Matrix.transpose_map_unitaryTransvection_mul_mul_self (Q := antiDiagJ F r)
       (σ := RingHom.id F) (fun _ ↦ rfl) (ε := -1)
       (by rw [RingHom.coe_id, Matrix.map_id, antiDiagJ_transpose, neg_one_smul]) hv (a := c)
       (by rw [RingHom.id_apply, neg_one_mul, add_neg_cancel])
     simpa [RingHom.coe_id, Matrix.map_id] using h⟩

private lemma antiDiagTransvection_mulVec {F : Type*} [Field F] (r : ℕ)
    (v x : Fin (2 * r) → F) (c : F) :
    (antiDiagTransvection r v c).1.val *ᵥ x =
      x + (c * (v ⬝ᵥ (antiDiagJ F r *ᵥ x))) • v := by
  change (antiDiagJ F r).unitaryTransvection (RingHom.id F) v c *ᵥ x = _
  rw [Matrix.unitaryTransvection_mulVec, RingHom.coe_id, Function.id_comp]

private lemma antiDiagTransvection_sub_mulVec {F : Type*} [Field F] (r : ℕ)
    {x y : Fin (2 * r) → F} (hyx : y ⬝ᵥ (antiDiagJ F r *ᵥ x) ≠ 0) :
    (antiDiagTransvection r (y - x) (y ⬝ᵥ (antiDiagJ F r *ᵥ x))⁻¹).1.val *ᵥ x = y := by
  rw [antiDiagTransvection_mulVec, sub_dotProduct, dotProduct_antiDiagJ_self, sub_zero,
    inv_mul_cancel₀ hyx, one_smul, add_sub_cancel]

private lemma continuous_fin_sum {X F : Type*} [TopologicalSpace X] [AddCommMonoid F]
    [TopologicalSpace F] [ContinuousAdd F] {m : ℕ} {f : Fin m → X → F}
    (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x : X ↦ ∑ i : Fin m, f i x) := by
  induction m with
  | zero => simp_rw [Fin.sum_univ_zero]; exact continuous_const
  | succ m ih =>
    simp_rw [Fin.sum_univ_castSucc]
    exact (ih fun i ↦ hf i.castSucc).add (hf (Fin.last m))

private lemma continuous_antiDiagTransvection {F : Type u} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] (r : ℕ) :
    Continuous (fun p : (Fin (2 * r) → F) × F ↦ antiDiagTransvection r p.1 p.2) := by
  have hmat : ∀ sgn : F → F, Continuous sgn →
      Continuous (fun p : (Fin (2 * r) → F) × F ↦
        (antiDiagJ F r).unitaryTransvection (RingHom.id F) p.1 (sgn p.2)) := fun sgn hsgn ↦ by
    refine continuous_matrix fun i j ↦ ?_
    simp_rw [Matrix.unitaryTransvection_def, RingHom.coe_id, Function.id_comp, Matrix.add_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Matrix.vecMul, dotProduct]
    refine continuous_const.add ((hsgn.comp continuous_snd).mul
      (((continuous_apply i).comp continuous_fst).mul (continuous_fin_sum fun k ↦
        ((continuous_apply k).comp continuous_fst).mul continuous_const)))
  exact Continuous.subtype_mk (Units.continuous_iff.mpr ⟨hmat id continuous_id,
    hmat Neg.neg continuous_neg⟩) _

private lemma separatingRight_antiDiagJ (F : Type*) [Field F] (r : ℕ) :
    (antiDiagJ F r).SeparatingRight := by
  have hnd := symplecticBilinForm_nondegenerate F r
  rw [symplecticBilinForm_def, LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero] at hnd
  exact (Matrix.nondegenerate_iff_det_ne_zero.mpr hnd).separatingRight

/-- Every nonzero vector $b \in F^{2r} \setminus \{0\}$ ($r \ge 1$) admits an open neighborhood $O$
and a continuous section `sec : F^{2r} → Sp_{2r}(F)` on $O$ with `(sec b')⁻¹ *ᵥ e₀ = b'`. -/
theorem antiDiagSymplectic_local_sections (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {r : ℕ} (hr : 1 ≤ r)
    (b : Fin (2 * r) → F) (hb : b ≠ 0) :
    ∃ (O : Set (Fin (2 * r) → F)) (sec : (Fin (2 * r) → F) → antiDiagSymplectic F r),
      IsOpen O ∧ b ∈ O ∧ ContinuousOn sec O ∧
        ∀ b' ∈ O, (sec b').1.inv *ᵥ Pi.single ⟨0, by omega⟩ (1 : F) = b' := by
  classical
  let e₀ : Fin (2 * r) → F := Pi.single ⟨0, by omega⟩ (1 : F)
  have he₀ : e₀ ≠ 0 := fun h0 ↦ one_ne_zero (by
    have h := congrFun h0 ⟨0, by omega⟩
    dsimp only [e₀] at h; rwa [Pi.single_eq_same, Pi.zero_apply] at h)
  obtain ⟨z, hze₀, hzb⟩ :=
    (separatingRight_antiDiagJ F r).exists_not_ortho_and_not_ortho_of_ne_zero_of_ne_zero he₀ hb
  have hbz : b ⬝ᵥ (antiDiagJ F r *ᵥ z) ≠ 0 := by
    rw [dotProduct_antiDiagJ_swap]; exact neg_ne_zero.mpr hzb
  let O : Set (Fin (2 * r) → F) := {b' | b' ⬝ᵥ (antiDiagJ F r *ᵥ z) ≠ 0}
  have hlin_cont : Continuous (fun b' : Fin (2 * r) → F ↦ b' ⬝ᵥ (antiDiagJ F r *ᵥ z)) :=
    continuous_fin_sum fun i ↦ (continuous_apply i).mul continuous_const
  let step1 : antiDiagSymplectic F r :=
    antiDiagTransvection r (z - e₀) (z ⬝ᵥ (antiDiagJ F r *ᵥ e₀))⁻¹
  let raw : (Fin (2 * r) → F) → antiDiagSymplectic F r := fun b' ↦
    (antiDiagTransvection r (b' - z) (b' ⬝ᵥ (antiDiagJ F r *ᵥ z))⁻¹ * step1)⁻¹
  let sec : (Fin (2 * r) → F) → antiDiagSymplectic F r := fun b' ↦
    if b' ⬝ᵥ (antiDiagJ F r *ᵥ z) ≠ 0 then raw b' else 1
  refine ⟨O, sec, isOpen_compl_singleton.preimage hlin_cont, hbz, ?_, fun b' hb' ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hstep2 : Continuous (fun x : O ↦
        antiDiagTransvection r (x.1 - z) (x.1 ⬝ᵥ (antiDiagJ F r *ᵥ z))⁻¹) :=
      (continuous_antiDiagTransvection r).comp <|
        (continuous_subtype_val.sub continuous_const).prodMk
          ((hlin_cont.comp continuous_subtype_val).inv₀ fun x ↦ x.2)
    refine ((hstep2.mul (continuous_const (y := step1))).inv).congr fun x ↦ ?_
    have hx : x.1 ⬝ᵥ (antiDiagJ F r *ᵥ z) ≠ 0 := x.2
    dsimp only [Set.domRestrict_apply, Pi.inv_apply, Pi.mul_apply, sec, raw]
    rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hx).elim]
  · have hb'z : b' ⬝ᵥ (antiDiagJ F r *ᵥ z) ≠ 0 := hb'
    have hsec : sec b' = raw b' := by
      dsimp only [sec]; rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hb'z).elim]
    rw [hsec]
    change (((antiDiagTransvection r (b' - z) (b' ⬝ᵥ (antiDiagJ F r *ᵥ z))⁻¹ *
      step1)⁻¹ : antiDiagSymplectic F r).1⁻¹).val *ᵥ e₀ = b'
    rw [Subgroup.coe_inv, inv_inv, Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec,
      antiDiagTransvection_sub_mulVec r hze₀, antiDiagTransvection_sub_mulVec r hb'z]

end SymplecticSections

/-! ### Section 2: General-rank Klingen subgroups, characters, and unimodularity -/

section GeneralKlingenSubgroups

private def klingenMidIdx (r : ℕ) (i : Fin (2 * r)) : Fin (2 * (r + 1)) := ⟨i.1 + 1, by omega⟩

private def klingenFirstIdx (r : ℕ) : Fin (2 * (r + 1)) := ⟨0, by omega⟩

private def klingenLastIdx (r : ℕ) : Fin (2 * (r + 1)) := ⟨2 * r + 1, by omega⟩

private lemma klingenFirstIdx_ne_last (r : ℕ) : klingenFirstIdx r ≠ klingenLastIdx r := fun h ↦ by
  have := congrArg Fin.val h; dsimp [klingenFirstIdx, klingenLastIdx] at this; omega

private lemma klingenMidIdx_ne_first (r : ℕ) (m : Fin (2 * r)) :
    klingenMidIdx r m ≠ klingenFirstIdx r := fun h ↦ by
  have := congrArg Fin.val h; dsimp [klingenMidIdx, klingenFirstIdx] at this; omega

private lemma klingenMidIdx_ne_last (r : ℕ) (m : Fin (2 * r)) :
    klingenMidIdx r m ≠ klingenLastIdx r := fun h ↦ by
  have h1 := congrArg Fin.val h; have h2 := m.2
  dsimp [klingenMidIdx, klingenLastIdx] at h1; omega

private lemma klingenMidIdx_inj (r : ℕ) : Function.Injective (klingenMidIdx r) := fun _ _ h ↦ by
  have := congrArg Fin.val h; dsimp [klingenMidIdx] at this; exact Fin.ext (by omega)

private lemma klingenUniv_eq (r : ℕ) :
    (Finset.univ : Finset (Fin (2 * (r + 1)))) =
      insert (klingenFirstIdx r)
        (insert (klingenLastIdx r) (Finset.univ.image (klingenMidIdx r))) := by
  ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_iff, true_and]
  by_cases hk0 : k.1 = 0
  · exact Or.inl (Fin.ext hk0)
  · by_cases hkl : k.1 = 2 * r + 1
    · exact Or.inr (Or.inl (Fin.ext hkl))
    · exact Or.inr (Or.inr ⟨⟨k.1 - 1, by omega⟩, Fin.ext (by dsimp [klingenMidIdx]; omega)⟩)

private lemma sum_klingen_split {M : Type*} [AddCommMonoid M] (r : ℕ)
    (f : Fin (2 * (r + 1)) → M) :
    ∑ k : Fin (2 * (r + 1)), f k =
      f (klingenFirstIdx r) + f (klingenLastIdx r) + ∑ m : Fin (2 * r), f (klingenMidIdx r m) := by
  rw [klingenUniv_eq r, Finset.sum_insert, Finset.sum_insert, Finset.sum_image, add_assoc]
  · intro a _ b _ hab; exact klingenMidIdx_inj r hab
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun m hm ↦ klingenMidIdx_ne_last r m hm
  · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    exact ⟨klingenFirstIdx_ne_last r, fun m hm ↦ klingenMidIdx_ne_first r m hm⟩

private lemma klingen_antiDiagJ_first_first {R : Type*} [Ring R] (r : ℕ) :
    antiDiagJ R (r + 1) (klingenFirstIdx r) (klingenFirstIdx r) = 0 := by
  simp [antiDiagJ_apply, klingenFirstIdx, show (0 : ℕ) ≠ 2 * (r + 1) - 1 by omega]

private lemma klingen_antiDiagJ_first_last {R : Type*} [Ring R] (r : ℕ) :
    antiDiagJ R (r + 1) (klingenFirstIdx r) (klingenLastIdx r) = 1 := by
  simp [antiDiagJ_apply, klingenFirstIdx, klingenLastIdx,
    show 2 * r + 1 = 2 * (r + 1) - 1 by omega]

private lemma klingen_antiDiagJ_last_first {R : Type*} [Ring R] (r : ℕ) :
    antiDiagJ R (r + 1) (klingenLastIdx r) (klingenFirstIdx r) = -1 := by
  simp [antiDiagJ_apply, klingenFirstIdx, klingenLastIdx,
    show 2 * r + 1 = 2 * (r + 1) - 1 by omega]

private lemma klingen_antiDiagJ_last_last {R : Type*} [Ring R] (r : ℕ) :
    antiDiagJ R (r + 1) (klingenLastIdx r) (klingenLastIdx r) = 0 := by
  simp [antiDiagJ_apply, klingenLastIdx, show ¬ 2 * r + 1 < r + 1 by omega,
    show 2 * r + 1 + (2 * r + 1) ≠ 2 * (r + 1) - 1 by omega]

private lemma klingen_antiDiagJ_first_mid {R : Type*} [Ring R] (r : ℕ) (m : Fin (2 * r)) :
    antiDiagJ R (r + 1) (klingenFirstIdx r) (klingenMidIdx r m) = 0 := by
  have hm := m.2
  simp [antiDiagJ_apply, klingenFirstIdx, klingenMidIdx, show m.1 + 1 ≠ 2 * (r + 1) - 1 by omega]

private lemma klingen_antiDiagJ_last_mid {R : Type*} [Ring R] (r : ℕ) (m : Fin (2 * r)) :
    antiDiagJ R (r + 1) (klingenLastIdx r) (klingenMidIdx r m) = 0 := by
  have hm := m.2
  simp [antiDiagJ_apply, klingenLastIdx, klingenMidIdx, show ¬ 2 * r + 1 < r + 1 by omega,
    show 2 * r + 1 + (m.1 + 1) ≠ 2 * (r + 1) - 1 by omega]

private lemma klingen_antiDiagJ_mid_first {R : Type*} [Ring R] (r : ℕ) (m : Fin (2 * r)) :
    antiDiagJ R (r + 1) (klingenMidIdx r m) (klingenFirstIdx r) = 0 := by
  have hm := m.2
  simp [antiDiagJ_apply, klingenFirstIdx, klingenMidIdx, show m.1 + 1 ≠ 2 * (r + 1) - 1 by omega]

private lemma klingen_antiDiagJ_mid_last {R : Type*} [Ring R] (r : ℕ) (m : Fin (2 * r)) :
    antiDiagJ R (r + 1) (klingenMidIdx r m) (klingenLastIdx r) = 0 := by
  have hm := m.2
  simp [antiDiagJ_apply, klingenLastIdx, klingenMidIdx,
    show m.1 + 1 + (2 * r + 1) ≠ 2 * (r + 1) - 1 by omega]

private lemma klingenMidIdx_antiDiagJ {R : Type*} [Ring R] (r : ℕ) (i j : Fin (2 * r)) :
    antiDiagJ R (r + 1) (klingenMidIdx r i) (klingenMidIdx r j) = antiDiagJ R r i j := by
  simp only [antiDiagJ_apply, klingenMidIdx]
  have h1 : i.1 + 1 < r + 1 ↔ i.1 < r := by omega
  have h2 : (i.1 + 1) + (j.1 + 1) = 2 * (r + 1) - 1 ↔ i.1 + j.1 = 2 * r - 1 := by omega
  by_cases hi : i.1 < r <;> by_cases hij : i.1 + j.1 = 2 * r - 1 <;> simp [h1, h2, hi, hij]

private lemma klingen_quadForm_expand {R : Type*} [CommRing R] (r : ℕ)
    (A : Matrix (Fin (2 * (r + 1))) (Fin (2 * (r + 1))) R) (k l : Fin (2 * (r + 1))) :
    (Aᵀ * antiDiagJ R (r + 1) * A) k l =
      A (klingenFirstIdx r) k * A (klingenLastIdx r) l -
      A (klingenLastIdx r) k * A (klingenFirstIdx r) l +
      ∑ p : Fin (2 * r), ∑ q : Fin (2 * r),
        A (klingenMidIdx r p) k * antiDiagJ R r p q * A (klingenMidIdx r q) l := by
  have hexp : (Aᵀ * antiDiagJ R (r + 1) * A) k l =
      ∑ p : Fin (2 * (r + 1)), ∑ q : Fin (2 * (r + 1)),
        A p k * antiDiagJ R (r + 1) p q * A q l := by
    rw [Matrix.mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [Matrix.transpose_apply]
  rw [hexp, sum_klingen_split]
  simp_rw [sum_klingen_split, klingen_antiDiagJ_first_first, klingen_antiDiagJ_first_last,
    klingen_antiDiagJ_last_first, klingen_antiDiagJ_last_last, klingen_antiDiagJ_first_mid,
    klingen_antiDiagJ_last_mid, klingen_antiDiagJ_mid_first, klingen_antiDiagJ_mid_last,
    klingenMidIdx_antiDiagJ, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  ring

/-- The $(1, 2r-2, 1)$ mirabolic-column envelope subgroup of $\mathrm{GL}_{2r}(R)$ fixing the
first basis vector $e_0$ and the last mirabolic row $e_{2r-1}^\top$. -/
def klingenEnvelope (R : Type*) [CommRing R] (r : ℕ) : Subgroup (GL (Fin (2 * r)) R) where
  carrier := {g : GL (Fin (2 * r)) R | g ∈ mirabolicSubgroup R (2 * r) ∧
    ∀ hr : 0 < 2 * r, g.val *ᵥ Pi.single ⟨0, hr⟩ 1 = Pi.single ⟨0, hr⟩ 1}
  one_mem' := ⟨Subgroup.one_mem _, fun _ ↦ Matrix.one_mulVec _⟩
  mul_mem' {a b} ha hb := ⟨Subgroup.mul_mem _ ha.1 hb.1, fun hr ↦ by
    change (a.val * b.val) *ᵥ Pi.single ⟨0, hr⟩ 1 = Pi.single ⟨0, hr⟩ 1
    rw [← Matrix.mulVec_mulVec, hb.2 hr, ha.2 hr]⟩
  inv_mem' {g} hg := ⟨Subgroup.inv_mem _ hg.1, fun hr ↦ by
    calc g.inv *ᵥ Pi.single ⟨0, hr⟩ 1
        = g.inv *ᵥ (g.val *ᵥ Pi.single ⟨0, hr⟩ 1) := by rw [hg.2 hr]
      _ = (g.inv * g.val) *ᵥ Pi.single ⟨0, hr⟩ 1 := by rw [Matrix.mulVec_mulVec]
      _ = Pi.single ⟨0, hr⟩ 1 := by rw [g.inv_val, Matrix.one_mulVec]⟩

/-- Definitional carrier of `PadicGL.klingenEnvelope`. -/
lemma klingenEnvelope_def (R : Type*) [CommRing R] (r : ℕ) :
    (klingenEnvelope R r : Set (GL (Fin (2 * r)) R)) =
      {g : GL (Fin (2 * r)) R | g ∈ mirabolicSubgroup R (2 * r) ∧
        ∀ hr : 0 < 2 * r, g.val *ᵥ Pi.single ⟨0, hr⟩ 1 = Pi.single ⟨0, hr⟩ 1} := rfl

/-- Membership characterization for `PadicGL.klingenEnvelope`. -/
@[simp, grind =]
theorem mem_klingenEnvelope_iff {R : Type*} [CommRing R] {r : ℕ} {g : GL (Fin (2 * r)) R} :
    g ∈ klingenEnvelope R r ↔ g ∈ mirabolicSubgroup R (2 * r) ∧
      ∀ hr : 0 < 2 * r, g.val *ᵥ Pi.single ⟨0, hr⟩ 1 = Pi.single ⟨0, hr⟩ 1 := Iff.rfl

/-- Every element of $P(\mathrm{Sp}_{2r}(R))$ lies in `klingenEnvelope R r`. -/
theorem symplecticMirabolic_le_klingenEnvelope (R : Type*) [CommRing R] (r : ℕ) :
    symplecticMirabolic R r ≤ klingenEnvelope R r := by
  intro h hh; refine ⟨fun hr2 j ↦ ?_, hh.2⟩
  have hsp : h.valᵀ * (antiDiagJ R r * h.val) = antiDiagJ R r := by
    rw [← Matrix.mul_assoc]; exact hh.1
  have hfix := hh.2 hr2
  have hentry := congrFun (congrFun hsp ⟨0, hr2⟩) j
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, hr2⟩] at hentry
  · have h00 : h.valᵀ ⟨0, hr2⟩ ⟨0, hr2⟩ = 1 := by
      rw [Matrix.transpose_apply]
      simpa [Matrix.mulVec_single_one] using congrFun hfix ⟨0, hr2⟩
    rw [h00, one_mul, Matrix.mul_apply,
      Finset.sum_eq_single ⟨2 * r - 1, Nat.sub_lt hr2 Nat.one_pos⟩] at hentry
    · have hr_pos : 0 < r := by omega
      have hJ1 : antiDiagJ R r ⟨0, hr2⟩ ⟨2 * r - 1, Nat.sub_lt hr2 Nat.one_pos⟩ = 1 := by
        simp [antiDiagJ_apply, hr_pos]
      have hJ2 : antiDiagJ R r ⟨0, hr2⟩ j = if j.1 = 2 * r - 1 then 1 else 0 := by
        simp [antiDiagJ_apply, hr_pos]
      rwa [hJ1, one_mul, hJ2] at hentry
    · intro k _ hk
      have hr_pos : 0 < r := by omega
      have hne : k.1 ≠ 2 * r - 1 := fun heq ↦ hk (Fin.ext (by dsimp; omega))
      rw [show antiDiagJ R r ⟨0, hr2⟩ k = 0 by simp [antiDiagJ_apply, hr_pos, hne], zero_mul]
    · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
  · intro k _ hk
    have hk0 : h.valᵀ ⟨0, hr2⟩ k = 0 := by
      rw [Matrix.transpose_apply]
      have h1 := congrFun hfix k
      rwa [Matrix.mulVec_single_one, Pi.single_eq_of_ne hk] at h1
    rw [hk0, zero_mul]
  · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim

/-- Every upper-triangular unipotent matrix in $N_{2r}(R)$ lies in `klingenEnvelope R r`. -/
theorem maxUnipotent_le_klingenEnvelope (R : Type*) [CommRing R] (r : ℕ) :
    AutomorphicForm.maxUnipotentSubgroup R (2 * r) ≤ klingenEnvelope R r := by
  intro u hu; rcases hu with ⟨hd, hl, -, -⟩; refine ⟨fun hr2 j ↦ ?_, fun hr2 ↦ ?_⟩
  · by_cases hj : j.1 = 2 * r - 1
    · have heq : (⟨2 * r - 1, Nat.sub_lt hr2 Nat.one_pos⟩ : Fin (2 * r)) = j := Fin.ext hj.symm
      rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hj).elim, heq, hd j j rfl, Matrix.one_apply_eq]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim]
      exact hl ⟨2 * r - 1, Nat.sub_lt hr2 Nat.one_pos⟩ j (Fin.lt_def.mpr (by dsimp; omega))
  · ext i; rw [Matrix.mulVec_single_one, Pi.single_apply]
    by_cases hi : i = ⟨0, hr2⟩
    · subst hi; simpa using hd ⟨0, hr2⟩ ⟨0, hr2⟩ rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim]
      exact hl i ⟨0, hr2⟩ (Fin.lt_def.mpr (by
        have hne : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0); dsimp; omega))

/-- Underlying $(2r+2) \times (2r+2)$ matrix of `PadicGL.klingenUnit`. -/
def klingenUnitMat {R : Type*} [CommRing R] (r : ℕ) (x y : Fin (2 * r) → R) (z : R) :
    Matrix (Fin (2 * (r + 1))) (Fin (2 * (r + 1))) R :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if i.1 = 0 then
      if hj : 0 < j.1 ∧ j.1 < 2 * r + 1 then x ⟨j.1 - 1, by omega⟩ else z
    else if hi : 0 < i.1 ∧ i.1 < 2 * r + 1 then
      if j.1 = 2 * r + 1 then y ⟨i.1 - 1, by omega⟩ else 0
    else 0

/-- Definitional expansion of `PadicGL.klingenUnitMat`. -/
lemma klingenUnitMat_def {R : Type*} [CommRing R] (r : ℕ) (x y : Fin (2 * r) → R) (z : R)
    (i j : Fin (2 * (r + 1))) :
    klingenUnitMat r x y z i j =
      if i = j then 1
      else if i.1 = 0 then
        if hj : 0 < j.1 ∧ j.1 < 2 * r + 1 then x ⟨j.1 - 1, by omega⟩ else z
      else if hi : 0 < i.1 ∧ i.1 < 2 * r + 1 then
        if j.1 = 2 * r + 1 then y ⟨i.1 - 1, by omega⟩ else 0
      else 0 := rfl

/-- Diagonal entries of `PadicGL.klingenUnitMat` equal `1`. -/
@[simp, grind =]
lemma klingenUnitMat_diag {R : Type*} [CommRing R] (r : ℕ)
    (x y : Fin (2 * r) → R) (z : R) (i : Fin (2 * (r + 1))) :
    klingenUnitMat r x y z i i = 1 := by
  change (if i = i then (1 : R) else _) = 1; simp

private lemma klingenUnitMat_first_mid {R : Type*} [CommRing R] (r : ℕ)
    (x y : Fin (2 * r) → R) (z : R) (m : Fin (2 * r)) :
    klingenUnitMat r x y z (klingenFirstIdx r) (klingenMidIdx r m) = x m := by
  have h0 : (klingenFirstIdx r).1 = 0 := rfl
  have hmid : 0 < (klingenMidIdx r m).1 ∧ (klingenMidIdx r m).1 < 2 * r + 1 := by
    dsimp [klingenMidIdx]; omega
  dsimp only [klingenUnitMat, Matrix.of_apply]
  rw [ite_eq_right_iff.mpr fun h ↦ (klingenMidIdx_ne_first r m h.symm).elim,
    ite_eq_left_iff.mpr fun h ↦ (h h0).elim, dite_eq_left_of_eq_true (eq_true hmid)]
  congr 1

private lemma klingenUnitMat_first_last {R : Type*} [CommRing R] (r : ℕ)
    (x y : Fin (2 * r) → R) (z : R) :
    klingenUnitMat r x y z (klingenFirstIdx r) (klingenLastIdx r) = z := by
  have h0 : (klingenFirstIdx r).1 = 0 := rfl
  have hnmid : ¬ (0 < (klingenLastIdx r).1 ∧ (klingenLastIdx r).1 < 2 * r + 1) := by
    dsimp [klingenLastIdx]; omega
  dsimp only [klingenUnitMat, Matrix.of_apply]
  rw [ite_eq_right_iff.mpr fun h ↦ (klingenFirstIdx_ne_last r h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h h0).elim, dite_eq_right_iff.mpr fun h ↦ (hnmid h).elim]

private lemma klingenUnitMat_mid_last {R : Type*} [CommRing R] (r : ℕ)
    (x y : Fin (2 * r) → R) (z : R) (m : Fin (2 * r)) :
    klingenUnitMat r x y z (klingenMidIdx r m) (klingenLastIdx r) = y m := by
  have hi0 : (klingenMidIdx r m).1 ≠ 0 := by dsimp [klingenMidIdx]; omega
  have hmid : 0 < (klingenMidIdx r m).1 ∧ (klingenMidIdx r m).1 < 2 * r + 1 := by
    dsimp [klingenMidIdx]; omega
  have hl : (klingenLastIdx r).1 = 2 * r + 1 := rfl
  dsimp only [klingenUnitMat, Matrix.of_apply]
  rw [ite_eq_right_iff.mpr fun h ↦ (klingenMidIdx_ne_last r m h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hi0 h).elim, dite_eq_left_of_eq_true (eq_true hmid),
    ite_eq_left_iff.mpr fun h ↦ (h hl).elim]
  congr 1

private lemma klingenUnitMat_mid_first {R : Type*} [CommRing R] (r : ℕ)
    (x y : Fin (2 * r) → R) (z : R) (m : Fin (2 * r)) :
    klingenUnitMat r x y z (klingenMidIdx r m) (klingenFirstIdx r) = 0 := by
  have hi0 : (klingenMidIdx r m).1 ≠ 0 := by dsimp [klingenMidIdx]; omega
  have hmid : 0 < (klingenMidIdx r m).1 ∧ (klingenMidIdx r m).1 < 2 * r + 1 := by
    dsimp [klingenMidIdx]; omega
  have hj : (klingenFirstIdx r).1 ≠ 2 * r + 1 := by dsimp [klingenFirstIdx]; omega
  dsimp only [klingenUnitMat, Matrix.of_apply]
  rw [ite_eq_right_iff.mpr fun h ↦ (klingenMidIdx_ne_first r m h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hi0 h).elim, dite_eq_left_of_eq_true (eq_true hmid),
    ite_eq_right_iff.mpr fun h ↦ (hj h).elim]

private lemma klingenUnitMat_mid_mid_of_ne {R : Type*} [CommRing R] (r : ℕ)
    (x y : Fin (2 * r) → R) (z : R) {m₁ m₂ : Fin (2 * r)} (hm : m₁ ≠ m₂) :
    klingenUnitMat r x y z (klingenMidIdx r m₁) (klingenMidIdx r m₂) = 0 := by
  have hne : klingenMidIdx r m₁ ≠ klingenMidIdx r m₂ := fun h ↦ hm (klingenMidIdx_inj r h)
  have hi0 : (klingenMidIdx r m₁).1 ≠ 0 := by dsimp [klingenMidIdx]; omega
  have hmid : 0 < (klingenMidIdx r m₁).1 ∧ (klingenMidIdx r m₁).1 < 2 * r + 1 := by
    dsimp [klingenMidIdx]; omega
  have hj : (klingenMidIdx r m₂).1 ≠ 2 * r + 1 := by have := m₂.2; dsimp [klingenMidIdx]; omega
  dsimp only [klingenUnitMat, Matrix.of_apply]
  rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, ite_eq_right_iff.mpr fun h ↦ (hi0 h).elim,
    dite_eq_left_of_eq_true (eq_true hmid), ite_eq_right_iff.mpr fun h ↦ (hj h).elim]

private lemma klingenUnitMat_last_of_ne {R : Type*} [CommRing R] (r : ℕ)
    (x y : Fin (2 * r) → R) (z : R) {j : Fin (2 * (r + 1))} (hj : j ≠ klingenLastIdx r) :
    klingenUnitMat r x y z (klingenLastIdx r) j = 0 := by
  have hi0 : (klingenLastIdx r).1 ≠ 0 := by dsimp [klingenLastIdx]; omega
  have hnmid : ¬ (0 < (klingenLastIdx r).1 ∧ (klingenLastIdx r).1 < 2 * r + 1) := by
    dsimp [klingenLastIdx]; omega
  dsimp only [klingenUnitMat, Matrix.of_apply]
  rw [ite_eq_right_iff.mpr fun h ↦ (hj h.symm).elim, ite_eq_right_iff.mpr fun h ↦ (hi0 h).elim,
    dite_eq_right_iff.mpr fun h ↦ (hnmid h).elim]

private lemma klingenUnitMat_zero {R : Type*} [CommRing R] (r : ℕ) :
    klingenUnitMat r (0 : Fin (2 * r) → R) 0 0 = 1 := by
  ext i j; dsimp only [klingenUnitMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hij : i = j
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hij).elim, ite_eq_left_iff.mpr fun h ↦ (h hij).elim]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim, ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
    split_ifs <;> rfl

private lemma klingenUnitMat_mul {R : Type*} [CommRing R] (r : ℕ)
    (x₁ y₁ x₂ y₂ : Fin (2 * r) → R) (z₁ z₂ : R) :
    klingenUnitMat r x₁ y₁ z₁ * klingenUnitMat r x₂ y₂ z₂ =
      klingenUnitMat r (x₁ + x₂) (y₁ + y₂) (z₁ + z₂ + x₁ ⬝ᵥ y₂) := by
  ext i j; rw [Matrix.mul_apply, sum_klingen_split]
  rcases Finset.mem_insert.mp (klingenUniv_eq r ▸ Finset.mem_univ i) with rfl | hi_rest
  · rcases Finset.mem_insert.mp (klingenUniv_eq r ▸ Finset.mem_univ j) with rfl | hj_rest
    · simp_rw [klingenUnitMat_diag, klingenUnitMat_last_of_ne _ _ _ _ (klingenFirstIdx_ne_last r),
        klingenUnitMat_mid_first, mul_zero, Finset.sum_const_zero]; ring
    · rcases Finset.mem_insert.mp hj_rest with rfl | hj_mid
      · simp_rw [klingenUnitMat_diag, klingenUnitMat_first_last, klingenUnitMat_first_mid,
          klingenUnitMat_mid_last]; rw [dotProduct]; ring
      · rcases Finset.mem_image.mp hj_mid with ⟨m₀, _, rfl⟩
        rw [klingenUnitMat_diag, klingenUnitMat_first_mid, klingenUnitMat_first_mid,
          klingenUnitMat_last_of_ne _ _ _ _ (klingenMidIdx_ne_last r m₀), mul_zero,
          Finset.sum_eq_single m₀]
        · rw [klingenUnitMat_first_mid, klingenUnitMat_diag, Pi.add_apply]; ring
        · intro m _ hm; rw [klingenUnitMat_mid_mid_of_ne _ _ _ _ hm, mul_zero]
        · exact fun h ↦ (h (Finset.mem_univ _)).elim
  · rcases Finset.mem_insert.mp hi_rest with rfl | hi_mid
    · simp_rw [klingenUnitMat_last_of_ne _ _ _ _ (klingenFirstIdx_ne_last r),
        klingenUnitMat_last_of_ne _ _ _ _ (klingenMidIdx_ne_last r _), klingenUnitMat_diag,
        zero_mul, Finset.sum_const_zero]
      by_cases hjl : j = klingenLastIdx r
      · subst hjl; simp_rw [klingenUnitMat_diag]; ring
      · simp_rw [klingenUnitMat_last_of_ne _ _ _ _ hjl]; ring
    · rcases Finset.mem_image.mp hi_mid with ⟨m₁, _, rfl⟩
      rw [klingenUnitMat_mid_first, zero_mul, klingenUnitMat_mid_last]
      rcases Finset.mem_insert.mp (klingenUniv_eq r ▸ Finset.mem_univ j) with rfl | hj_rest
      · rw [klingenUnitMat_last_of_ne _ _ _ _ (klingenFirstIdx_ne_last r), mul_zero,
          klingenUnitMat_mid_first]
        simp_rw [klingenUnitMat_mid_first, mul_zero, Finset.sum_const_zero]; ring
      · rcases Finset.mem_insert.mp hj_rest with rfl | hj_mid
        · rw [klingenUnitMat_diag, klingenUnitMat_mid_last, Finset.sum_eq_single m₁]
          · rw [klingenUnitMat_diag, klingenUnitMat_mid_last, Pi.add_apply]; ring
          · intro m _ hm; rw [klingenUnitMat_mid_mid_of_ne _ _ _ _ hm.symm, zero_mul]
          · exact fun h ↦ (h (Finset.mem_univ _)).elim
        · rcases Finset.mem_image.mp hj_mid with ⟨m₂, _, rfl⟩
          rw [klingenUnitMat_last_of_ne _ _ _ _ (klingenMidIdx_ne_last r m₂), mul_zero,
            Finset.sum_eq_single m₁]
          · rw [klingenUnitMat_diag]
            by_cases hm12 : m₁ = m₂
            · subst hm12; simp_rw [klingenUnitMat_diag]; ring
            · simp_rw [klingenUnitMat_mid_mid_of_ne _ _ _ _ hm12]; ring
          · intro m _ hm; rw [klingenUnitMat_mid_mid_of_ne _ _ _ _ hm.symm, zero_mul]
          · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- Explicit $(1, 2r, 1)$ unipotent radical element $u(x, y, z) \in \mathrm{GL}_{2(r+1)}(R)$. -/
def klingenUnit {R : Type*} [CommRing R] (r : ℕ) (x y : Fin (2 * r) → R) (z : R) :
    GL (Fin (2 * (r + 1))) R where
  val := klingenUnitMat r x y z
  inv := klingenUnitMat r (-x) (-y) (x ⬝ᵥ y - z)
  val_inv := by
    rw [klingenUnitMat_mul, add_neg_cancel, add_neg_cancel,
      show z + (x ⬝ᵥ y - z) + x ⬝ᵥ -y = 0 by rw [dotProduct_neg]; ring, klingenUnitMat_zero]
  inv_val := by
    rw [klingenUnitMat_mul, neg_add_cancel, neg_add_cancel,
      show x ⬝ᵥ y - z + z + -x ⬝ᵥ y = 0 by rw [neg_dotProduct]; ring, klingenUnitMat_zero]

/-- Definitional underlying matrix of `PadicGL.klingenUnit`. -/
lemma klingenUnit_val {R : Type*} [CommRing R] (r : ℕ) (x y : Fin (2 * r) → R) (z : R) :
    (klingenUnit r x y z).val = Matrix.of fun i j ↦
      if i = j then 1
      else if i.1 = 0 then
        if hj : 0 < j.1 ∧ j.1 < 2 * r + 1 then x ⟨j.1 - 1, by omega⟩ else z
      else if hi : 0 < i.1 ∧ i.1 < 2 * r + 1 then
        if j.1 = 2 * r + 1 then y ⟨i.1 - 1, by omega⟩ else 0
      else 0 := rfl

/-- Evaluation of `PadicGL.klingenUnit` at $(0, 0, 0)$. -/
@[simp, grind =]
lemma klingenUnit_one {R : Type*} [CommRing R] (r : ℕ) :
    klingenUnit r (0 : Fin (2 * r) → R) 0 0 = 1 := Units.ext (klingenUnitMat_zero r)

/-- Heisenberg multiplication law for `PadicGL.klingenUnit`. -/
@[simp, grind =]
theorem klingenUnit_mul {R : Type*} [CommRing R] (r : ℕ)
    (x₁ y₁ x₂ y₂ : Fin (2 * r) → R) (z₁ z₂ : R) :
    klingenUnit r x₁ y₁ z₁ * klingenUnit r x₂ y₂ z₂ =
      klingenUnit r (x₁ + x₂) (y₁ + y₂) (z₁ + z₂ + x₁ ⬝ᵥ y₂) :=
  Units.ext (klingenUnitMat_mul r x₁ y₁ x₂ y₂ z₁ z₂)

/-- Inverse formula for `PadicGL.klingenUnit`. -/
@[simp, grind =]
theorem klingenUnit_inv {R : Type*} [CommRing R] (r : ℕ)
    (x y : Fin (2 * r) → R) (z : R) :
    (klingenUnit r x y z)⁻¹ = klingenUnit r (-x) (-y) (x ⬝ᵥ y - z) := Units.ext rfl

/-- Every `klingenUnit r x y z` lies in $N_{2(r+1)}(R)$. -/
theorem klingenUnit_mem_maxUnipotent {R : Type*} [CommRing R] (r : ℕ)
    (x y : Fin (2 * r) → R) (z : R) :
    klingenUnit r x y z ∈ AutomorphicForm.maxUnipotentSubgroup R (2 * (r + 1)) := by
  have hmat : ∀ (a b : Fin (2 * r) → R) (c : R),
      (∀ i j : Fin (2 * (r + 1)), i = j →
        klingenUnitMat r a b c i j = (1 : Matrix (Fin (2 * (r + 1))) (Fin (2 * (r + 1))) R) i j) ∧
      (∀ i j : Fin (2 * (r + 1)), j < i → klingenUnitMat r a b c i j = 0) := fun a b c ↦ by
    refine ⟨fun i j hij ↦ by subst hij; rw [klingenUnitMat_diag, Matrix.one_apply_eq],
      fun i j hji ↦ ?_⟩
    have hji_val : j.1 < i.1 := hji
    have hij : i ≠ j := fun h ↦ by subst h; omega
    have hi0 : i.1 ≠ 0 := by omega
    have hj_last : j.1 ≠ 2 * r + 1 := by have := i.2; omega
    dsimp only [klingenUnitMat, Matrix.of_apply]
    rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim, ite_eq_right_iff.mpr fun h ↦ (hi0 h).elim]
    by_cases hmid : 0 < i.1 ∧ i.1 < 2 * r + 1
    · rw [dite_eq_left_of_eq_true (eq_true hmid), ite_eq_right_iff.mpr fun h ↦ (hj_last h).elim]
    · rw [dite_eq_right_iff.mpr fun h ↦ (hmid h).elim]
  rw [AutomorphicForm.maxUnipotentSubgroup_def, AutomorphicForm.mem_blockUnipotentSubgroup_iff]
  exact ⟨(hmat x y z).1, (hmat x y z).2, (hmat (-x) (-y) (x ⬝ᵥ y - z)).1,
    (hmat (-x) (-y) (x ⬝ᵥ y - z)).2⟩

/-- The $(1, 2r, 1)$ Klingen unipotent radical subgroup $U_{1, 2r, 1}(R)$ in
$\mathrm{GL}_{2(r+1)}(R)$. -/
def klingenU (R : Type*) [CommRing R] (r : ℕ) : Subgroup (GL (Fin (2 * (r + 1))) R) where
  carrier := {u | ∃ (x y : Fin (2 * r) → R) (z : R), u = klingenUnit r x y z}
  one_mem' := ⟨0, 0, 0, (klingenUnit_one r).symm⟩
  mul_mem' := by
    rintro _ _ ⟨x₁, y₁, z₁, rfl⟩ ⟨x₂, y₂, z₂, rfl⟩
    exact ⟨x₁ + x₂, y₁ + y₂, z₁ + z₂ + x₁ ⬝ᵥ y₂, klingenUnit_mul r x₁ y₁ x₂ y₂ z₁ z₂⟩
  inv_mem' := by
    rintro _ ⟨x, y, z, rfl⟩
    exact ⟨-x, -y, x ⬝ᵥ y - z, klingenUnit_inv r x y z⟩

/-- Definitional carrier of `PadicGL.klingenU`. -/
lemma klingenU_def (R : Type*) [CommRing R] (r : ℕ) :
    (klingenU R r : Set (GL (Fin (2 * (r + 1))) R)) =
      {u | ∃ (x y : Fin (2 * r) → R) (z : R), u = klingenUnit r x y z} := rfl

/-- Membership characterization for `PadicGL.klingenU`. -/
@[simp, grind =]
theorem mem_klingenU_iff {R : Type*} [CommRing R] {r : ℕ} {u : GL (Fin (2 * (r + 1))) R} :
    u ∈ klingenU R r ↔ ∃ (x y : Fin (2 * r) → R) (z : R), u = klingenUnit r x y z := Iff.rfl

/-- `klingenU R r` is contained in `klingenEnvelope R (r + 1)`. -/
theorem klingenU_le_klingenEnvelope (R : Type*) [CommRing R] (r : ℕ) :
    klingenU R r ≤ klingenEnvelope R (r + 1) := by
  rintro _ ⟨x, y, z, rfl⟩
  exact maxUnipotent_le_klingenEnvelope R (r + 1) (klingenUnit_mem_maxUnipotent r x y z)

/-- The symplectic Klingen unipotent subgroup $U' = U_{1, 2r, 1} \cap P(\mathrm{Sp}_{2(r+1)})$. -/
def klingenUPrime (R : Type*) [CommRing R] (r : ℕ) :
    Subgroup (GL (Fin (2 * (r + 1))) R) :=
  klingenU R r ⊓ symplecticMirabolic R (r + 1)

/-- Definitional unfolding of `PadicGL.klingenUPrime`. -/
lemma klingenUPrime_def (R : Type*) [CommRing R] (r : ℕ) :
    klingenUPrime R r = klingenU R r ⊓ symplecticMirabolic R (r + 1) := rfl

/-- Membership characterization for `PadicGL.klingenUPrime`. -/
@[simp, grind =]
theorem mem_klingenUPrime_iff {R : Type*} [CommRing R] {r : ℕ} {u : GL (Fin (2 * (r + 1))) R} :
    u ∈ klingenUPrime R r ↔ u ∈ klingenU R r ∧ u ∈ symplecticMirabolic R (r + 1) := Iff.rfl

/-- `klingenUnit r x y z` lies in $P(\mathrm{Sp}_{2(r+1)}(F))$ iff $y = J_{2r} x$. -/
theorem klingenUnit_mem_symplecticMirabolic_iff {F : Type*} [Field F] (r : ℕ)
    (x y : Fin (2 * r) → F) (z : F) :
    klingenUnit r x y z ∈ symplecticMirabolic F (r + 1) ↔ y = antiDiagJ F r *ᵥ x := by
  have hcol0 :=
    ((maxUnipotent_le_klingenEnvelope F (r + 1)) (klingenUnit_mem_maxUnipotent r x y z)).2
  have hx_iff : x + antiDiagJ F r *ᵥ y = 0 ↔ y = antiDiagJ F r *ᵥ x := by
    refine ⟨fun hxy ↦ ?_, ?_⟩
    · have h1 : antiDiagJ F r *ᵥ (x + antiDiagJ F r *ᵥ y) = 0 := by rw [hxy, Matrix.mulVec_zero]
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, antiDiagJ_mul_self, Matrix.neg_mulVec,
        Matrix.one_mulVec] at h1
      ext m; have hm := congrFun h1 m
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hm; linear_combination -hm
    · rintro rfl
      rw [Matrix.mulVec_mulVec, antiDiagJ_mul_self, Matrix.neg_mulVec, Matrix.one_mulVec,
        add_neg_cancel]
  rw [mem_symplecticMirabolic_iff, mem_antiDiagSymplectic_iff]
  refine ⟨fun ⟨hsp, _⟩ ↦ hx_iff.mp ?_, fun hy ↦ ⟨?_, hcol0⟩⟩
  · ext m
    have hm := congrFun (congrFun hsp (klingenMidIdx r m)) (klingenLastIdx r)
    change ((klingenUnitMat r x y z)ᵀ * antiDiagJ F (r + 1) * klingenUnitMat r x y z)
      (klingenMidIdx r m) (klingenLastIdx r) =
      antiDiagJ F (r + 1) (klingenMidIdx r m) (klingenLastIdx r) at hm
    rw [klingen_quadForm_expand, klingen_antiDiagJ_mid_last, klingenUnitMat_first_mid,
      klingenUnitMat_diag, klingenUnitMat_last_of_ne _ _ _ _ (klingenMidIdx_ne_last r m),
      zero_mul, sub_zero, mul_one, Finset.sum_eq_single m] at hm
    · simp_rw [klingenUnitMat_diag, klingenUnitMat_mid_last, one_mul] at hm; exact hm
    · intro p _ hp
      simp_rw [klingenUnitMat_mid_mid_of_ne _ _ _ _ hp, zero_mul, Finset.sum_const_zero]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  · have hxy0 : x + antiDiagJ F r *ᵥ y = 0 := hx_iff.mpr hy
    ext i j
    change ((klingenUnitMat r x y z)ᵀ * antiDiagJ F (r + 1) * klingenUnitMat r x y z) i j =
      antiDiagJ F (r + 1) i j
    rw [klingen_quadForm_expand]
    rcases Finset.mem_insert.mp (klingenUniv_eq r ▸ Finset.mem_univ i) with rfl | hi_rest
    · simp_rw [klingenUnitMat_diag, klingenUnitMat_last_of_ne _ _ _ _ (klingenFirstIdx_ne_last r),
        klingenUnitMat_mid_first, zero_mul, Finset.sum_const_zero]
      rcases Finset.mem_insert.mp (klingenUniv_eq r ▸ Finset.mem_univ j) with rfl | hj_rest
      · rw [klingenUnitMat_last_of_ne _ _ _ _ (klingenFirstIdx_ne_last r),
          klingen_antiDiagJ_first_first]; ring
      · rcases Finset.mem_insert.mp hj_rest with rfl | hj_mid
        · rw [klingenUnitMat_diag, klingen_antiDiagJ_first_last]; ring
        · rcases Finset.mem_image.mp hj_mid with ⟨m, _, rfl⟩
          rw [klingenUnitMat_last_of_ne _ _ _ _ (klingenMidIdx_ne_last r m),
            klingen_antiDiagJ_first_mid]; ring
    · rcases Finset.mem_insert.mp hi_rest with rfl | hi_mid
      · simp_rw [klingenUnitMat_first_last, klingenUnitMat_diag, klingenUnitMat_mid_last]
        rcases Finset.mem_insert.mp (klingenUniv_eq r ▸ Finset.mem_univ j) with rfl | hj_rest
        · simp_rw [klingenUnitMat_last_of_ne _ _ _ _ (klingenFirstIdx_ne_last r),
            klingenUnitMat_diag, klingenUnitMat_mid_first, mul_zero, Finset.sum_const_zero,
            klingen_antiDiagJ_last_first]; ring
        · rcases Finset.mem_insert.mp hj_rest with rfl | hj_mid
          · simp_rw [klingenUnitMat_diag, klingenUnitMat_first_last, klingenUnitMat_mid_last,
              klingen_antiDiagJ_last_last]
            have hself : ∑ p : Fin (2 * r), ∑ q : Fin (2 * r),
                y p * antiDiagJ F r p q * y q = 0 := by
              calc ∑ p : Fin (2 * r), ∑ q : Fin (2 * r), y p * antiDiagJ F r p q * y q
                  = y ⬝ᵥ (antiDiagJ F r *ᵥ y) := by
                      simp only [dotProduct, Matrix.mulVec]
                      refine Finset.sum_congr rfl fun p _ ↦ ?_
                      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ mul_assoc _ _ _
                _ = 0 := dotProduct_antiDiagJ_self r y
            rw [hself]; ring
          · rcases Finset.mem_image.mp hj_mid with ⟨m₂, _, rfl⟩
            rw [klingenUnitMat_last_of_ne _ _ _ _ (klingenMidIdx_ne_last r m₂),
              klingenUnitMat_first_mid, klingen_antiDiagJ_last_mid]
            have hinner : ∀ p : Fin (2 * r),
                ∑ q : Fin (2 * r), y p * antiDiagJ F r p q *
                  klingenUnitMat r x y z (klingenMidIdx r q) (klingenMidIdx r m₂) =
                  y p * antiDiagJ F r p m₂ := fun p ↦ by
              rw [Finset.sum_eq_single m₂]
              · rw [klingenUnitMat_diag, mul_one]
              · intro q _ hq; rw [klingenUnitMat_mid_mid_of_ne _ _ _ _ hq, mul_zero]
              · exact fun h ↦ (h (Finset.mem_univ _)).elim
            simp_rw [hinner]
            have hvec : ∑ p : Fin (2 * r), y p * antiDiagJ F r p m₂ =
                -(antiDiagJ F r *ᵥ y) m₂ := by
              calc ∑ p : Fin (2 * r), y p * antiDiagJ F r p m₂
                  = ((antiDiagJ F r)ᵀ *ᵥ y) m₂ := by rw [Matrix.mulVec_transpose]; rfl
                _ = -(antiDiagJ F r *ᵥ y) m₂ := by
                    rw [antiDiagJ_transpose, Matrix.neg_mulVec, Pi.neg_apply]
            rw [hvec]
            have hm2 := congrFun hxy0 m₂
            simp only [Pi.add_apply, Pi.zero_apply] at hm2; linear_combination -hm2
      · rcases Finset.mem_image.mp hi_mid with ⟨m₁, _, rfl⟩
        rw [klingenUnitMat_first_mid,
          klingenUnitMat_last_of_ne _ _ _ _ (klingenMidIdx_ne_last r m₁), zero_mul, sub_zero,
          Finset.sum_eq_single m₁]
        · rw [klingenUnitMat_diag]
          rcases Finset.mem_insert.mp (klingenUniv_eq r ▸ Finset.mem_univ j) with rfl | hj_rest
          · simp_rw [klingenUnitMat_last_of_ne _ _ _ _ (klingenFirstIdx_ne_last r),
              klingenUnitMat_mid_first, mul_zero, Finset.sum_const_zero,
              klingen_antiDiagJ_mid_first]; ring
          · rcases Finset.mem_insert.mp hj_rest with rfl | hj_mid
            · simp_rw [klingenUnitMat_diag, klingenUnitMat_mid_last, klingen_antiDiagJ_mid_last]
              have hmv : ∑ q : Fin (2 * r), 1 * antiDiagJ F r m₁ q * y q =
                  (antiDiagJ F r *ᵥ y) m₁ := by simp [Matrix.mulVec, dotProduct]
              rw [hmv]; simpa [Pi.add_apply] using congrFun hxy0 m₁
            · rcases Finset.mem_image.mp hj_mid with ⟨m₂, _, rfl⟩
              rw [klingenUnitMat_last_of_ne _ _ _ _ (klingenMidIdx_ne_last r m₂), mul_zero,
                zero_add, klingenMidIdx_antiDiagJ, Finset.sum_eq_single m₂]
              · rw [klingenUnitMat_diag]; ring
              · intro q _ hq; rw [klingenUnitMat_mid_mid_of_ne _ _ _ _ hq, mul_zero]
              · exact fun h ↦ (h (Finset.mem_univ _)).elim
        · intro p _ hp
          simp_rw [klingenUnitMat_mid_mid_of_ne _ _ _ _ hp, zero_mul, Finset.sum_const_zero]
        · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- Underlying $(2r+2) \times (2r+2)$ block-diagonal matrix of `PadicGL.klingenMiddleHom`. -/
def klingenMiddleMat {R : Type*} [CommRing R] (r : ℕ)
    (M : Matrix (Fin (2 * r)) (Fin (2 * r)) R) :
    Matrix (Fin (2 * (r + 1))) (Fin (2 * (r + 1))) R :=
  Matrix.of fun i j ↦
    if hi : 0 < i.1 ∧ i.1 < 2 * r + 1 then
      if hj : 0 < j.1 ∧ j.1 < 2 * r + 1 then M ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ else 0
    else if i = j then 1 else 0

/-- Definitional expansion of `PadicGL.klingenMiddleMat`. -/
lemma klingenMiddleMat_def {R : Type*} [CommRing R] (r : ℕ)
    (M : Matrix (Fin (2 * r)) (Fin (2 * r)) R) (i j : Fin (2 * (r + 1))) :
    klingenMiddleMat r M i j =
      if hi : 0 < i.1 ∧ i.1 < 2 * r + 1 then
        if hj : 0 < j.1 ∧ j.1 < 2 * r + 1 then M ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ else 0
      else if i = j then 1 else 0 := rfl

private lemma klingenMiddleMat_first_first {R : Type*} [CommRing R] (r : ℕ)
    (M : Matrix (Fin (2 * r)) (Fin (2 * r)) R) :
    klingenMiddleMat r M (klingenFirstIdx r) (klingenFirstIdx r) = 1 := by
  have hn : ¬ (0 < (klingenFirstIdx r).1 ∧ (klingenFirstIdx r).1 < 2 * r + 1) := by
    dsimp [klingenFirstIdx]; omega
  dsimp only [klingenMiddleMat, Matrix.of_apply]
  rw [dite_eq_right_iff.mpr fun h ↦ (hn h).elim, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

private lemma klingenMiddleMat_last_last {R : Type*} [CommRing R] (r : ℕ)
    (M : Matrix (Fin (2 * r)) (Fin (2 * r)) R) :
    klingenMiddleMat r M (klingenLastIdx r) (klingenLastIdx r) = 1 := by
  have hn : ¬ (0 < (klingenLastIdx r).1 ∧ (klingenLastIdx r).1 < 2 * r + 1) := by
    dsimp [klingenLastIdx]; omega
  dsimp only [klingenMiddleMat, Matrix.of_apply]
  rw [dite_eq_right_iff.mpr fun h ↦ (hn h).elim, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

private lemma klingenMiddleMat_mid_mid {R : Type*} [CommRing R] (r : ℕ)
    (M : Matrix (Fin (2 * r)) (Fin (2 * r)) R) (m₁ m₂ : Fin (2 * r)) :
    klingenMiddleMat r M (klingenMidIdx r m₁) (klingenMidIdx r m₂) = M m₁ m₂ := by
  have h1 : 0 < (klingenMidIdx r m₁).1 ∧ (klingenMidIdx r m₁).1 < 2 * r + 1 := by
    dsimp [klingenMidIdx]; omega
  have h2 : 0 < (klingenMidIdx r m₂).1 ∧ (klingenMidIdx r m₂).1 < 2 * r + 1 := by
    dsimp [klingenMidIdx]; omega
  dsimp only [klingenMiddleMat, Matrix.of_apply]
  rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]; congr 1

private lemma klingenMiddleMat_first_of_ne {R : Type*} [CommRing R] (r : ℕ)
    (M : Matrix (Fin (2 * r)) (Fin (2 * r)) R) {j : Fin (2 * (r + 1))}
    (hj : j ≠ klingenFirstIdx r) :
    klingenMiddleMat r M (klingenFirstIdx r) j = 0 := by
  have hn : ¬ (0 < (klingenFirstIdx r).1 ∧ (klingenFirstIdx r).1 < 2 * r + 1) := by
    dsimp [klingenFirstIdx]; omega
  dsimp only [klingenMiddleMat, Matrix.of_apply]
  rw [dite_eq_right_iff.mpr fun h ↦ (hn h).elim, ite_eq_right_iff.mpr fun h ↦ (hj.symm h).elim]

private lemma klingenMiddleMat_last_of_ne {R : Type*} [CommRing R] (r : ℕ)
    (M : Matrix (Fin (2 * r)) (Fin (2 * r)) R) {j : Fin (2 * (r + 1))}
    (hj : j ≠ klingenLastIdx r) :
    klingenMiddleMat r M (klingenLastIdx r) j = 0 := by
  have hn : ¬ (0 < (klingenLastIdx r).1 ∧ (klingenLastIdx r).1 < 2 * r + 1) := by
    dsimp [klingenLastIdx]; omega
  dsimp only [klingenMiddleMat, Matrix.of_apply]
  rw [dite_eq_right_iff.mpr fun h ↦ (hn h).elim, ite_eq_right_iff.mpr fun h ↦ (hj.symm h).elim]

private lemma klingenMiddleMat_mid_first {R : Type*} [CommRing R] (r : ℕ)
    (M : Matrix (Fin (2 * r)) (Fin (2 * r)) R) (m : Fin (2 * r)) :
    klingenMiddleMat r M (klingenMidIdx r m) (klingenFirstIdx r) = 0 := by
  have h1 : 0 < (klingenMidIdx r m).1 ∧ (klingenMidIdx r m).1 < 2 * r + 1 := by
    dsimp [klingenMidIdx]; omega
  have hn : ¬ (0 < (klingenFirstIdx r).1 ∧ (klingenFirstIdx r).1 < 2 * r + 1) := by
    dsimp [klingenFirstIdx]; omega
  dsimp only [klingenMiddleMat, Matrix.of_apply]
  rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_iff.mpr fun h ↦ (hn h).elim]

private lemma klingenMiddleMat_mid_last {R : Type*} [CommRing R] (r : ℕ)
    (M : Matrix (Fin (2 * r)) (Fin (2 * r)) R) (m : Fin (2 * r)) :
    klingenMiddleMat r M (klingenMidIdx r m) (klingenLastIdx r) = 0 := by
  have h1 : 0 < (klingenMidIdx r m).1 ∧ (klingenMidIdx r m).1 < 2 * r + 1 := by
    dsimp [klingenMidIdx]; omega
  have hn : ¬ (0 < (klingenLastIdx r).1 ∧ (klingenLastIdx r).1 < 2 * r + 1) := by
    dsimp [klingenLastIdx]; omega
  dsimp only [klingenMiddleMat, Matrix.of_apply]
  rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_iff.mpr fun h ↦ (hn h).elim]

/-- Identity matrix preservation for `PadicGL.klingenMiddleMat`. -/
@[simp, grind =]
lemma klingenMiddleMat_one {R : Type*} [CommRing R] (r : ℕ) :
    klingenMiddleMat r (1 : Matrix (Fin (2 * r)) (Fin (2 * r)) R) = 1 := by
  ext i j
  rcases Finset.mem_insert.mp (klingenUniv_eq r ▸ Finset.mem_univ i) with rfl | hi_rest
  · by_cases hj : j = klingenFirstIdx r
    · subst hj; rw [klingenMiddleMat_first_first, Matrix.one_apply_eq]
    · rw [klingenMiddleMat_first_of_ne r _ hj, Matrix.one_apply_ne (Ne.symm hj)]
  · rcases Finset.mem_insert.mp hi_rest with rfl | hi_mid
    · by_cases hj : j = klingenLastIdx r
      · subst hj; rw [klingenMiddleMat_last_last, Matrix.one_apply_eq]
      · rw [klingenMiddleMat_last_of_ne r _ hj, Matrix.one_apply_ne (Ne.symm hj)]
    · rcases Finset.mem_image.mp hi_mid with ⟨m₁, _, rfl⟩
      rcases Finset.mem_insert.mp (klingenUniv_eq r ▸ Finset.mem_univ j) with rfl | hj_rest
      · rw [klingenMiddleMat_mid_first, Matrix.one_apply_ne (klingenMidIdx_ne_first r m₁)]
      · rcases Finset.mem_insert.mp hj_rest with rfl | hj_mid
        · rw [klingenMiddleMat_mid_last, Matrix.one_apply_ne (klingenMidIdx_ne_last r m₁)]
        · rcases Finset.mem_image.mp hj_mid with ⟨m₂, _, rfl⟩
          rw [klingenMiddleMat_mid_mid]
          by_cases hm : m₁ = m₂
          · subst hm; simp
          · rw [Matrix.one_apply_ne hm, Matrix.one_apply_ne (fun h ↦ hm (klingenMidIdx_inj r h))]

/-- Multiplicativity of `PadicGL.klingenMiddleMat`. -/
@[simp, grind =]
theorem klingenMiddleMat_mul {R : Type*} [CommRing R] (r : ℕ)
    (A B : Matrix (Fin (2 * r)) (Fin (2 * r)) R) :
    klingenMiddleMat r A * klingenMiddleMat r B = klingenMiddleMat r (A * B) := by
  ext i j; rw [Matrix.mul_apply, sum_klingen_split]
  rcases Finset.mem_insert.mp (klingenUniv_eq r ▸ Finset.mem_univ i) with rfl | hi_rest
  · simp_rw [klingenMiddleMat_first_first,
      klingenMiddleMat_first_of_ne r A (klingenFirstIdx_ne_last r).symm,
      klingenMiddleMat_first_of_ne r A (klingenMidIdx_ne_first r _), zero_mul,
      Finset.sum_const_zero, add_zero, one_mul]
    by_cases hj : j = klingenFirstIdx r
    · subst hj; rw [klingenMiddleMat_first_first, klingenMiddleMat_first_first]
    · rw [klingenMiddleMat_first_of_ne r B hj, klingenMiddleMat_first_of_ne r (A * B) hj]
  · rcases Finset.mem_insert.mp hi_rest with rfl | hi_mid
    · simp_rw [klingenMiddleMat_last_of_ne r A (klingenFirstIdx_ne_last r),
        klingenMiddleMat_last_last,
        klingenMiddleMat_last_of_ne r A (klingenMidIdx_ne_last r _), zero_mul,
        Finset.sum_const_zero, zero_add, add_zero, one_mul]
      by_cases hj : j = klingenLastIdx r
      · subst hj; rw [klingenMiddleMat_last_last, klingenMiddleMat_last_last]
      · rw [klingenMiddleMat_last_of_ne r B hj, klingenMiddleMat_last_of_ne r (A * B) hj]
    · rcases Finset.mem_image.mp hi_mid with ⟨m₁, _, rfl⟩
      simp_rw [klingenMiddleMat_mid_first, klingenMiddleMat_mid_last,
        klingenMiddleMat_mid_mid, zero_mul, add_zero, zero_add]
      rcases Finset.mem_insert.mp (klingenUniv_eq r ▸ Finset.mem_univ j) with rfl | hj_rest
      · simp_rw [klingenMiddleMat_mid_first, mul_zero, Finset.sum_const_zero]
      · rcases Finset.mem_insert.mp hj_rest with rfl | hj_mid
        · simp_rw [klingenMiddleMat_mid_last, mul_zero, Finset.sum_const_zero]
        · rcases Finset.mem_image.mp hj_mid with ⟨m₂, _, rfl⟩
          simp_rw [klingenMiddleMat_mid_mid]; rw [Matrix.mul_apply]

/-- Block-diagonal middle embedding $\mathrm{GL}_{2r}(R) \to \mathrm{GL}_{2(r+1)}(R)$,
$g \mapsto \mathrm{diag}(1, g, 1)$. -/
def klingenMiddleHom {R : Type*} [CommRing R] (r : ℕ) :
    GL (Fin (2 * r)) R →* GL (Fin (2 * (r + 1))) R where
  toFun g :=
    { val := klingenMiddleMat r g.val
      inv := klingenMiddleMat r g.inv
      val_inv := by rw [klingenMiddleMat_mul, g.val_inv, klingenMiddleMat_one]
      inv_val := by rw [klingenMiddleMat_mul, g.inv_val, klingenMiddleMat_one] }
  map_one' := Units.ext (klingenMiddleMat_one r)
  map_mul' a b := Units.ext (klingenMiddleMat_mul r a.val b.val).symm

/-- Definitional underlying matrix of `PadicGL.klingenMiddleHom`. -/
lemma klingenMiddleHom_val {R : Type*} [CommRing R] (r : ℕ) (g : GL (Fin (2 * r)) R) :
    (klingenMiddleHom r g).val = Matrix.of fun i j ↦
      if hi : 0 < i.1 ∧ i.1 < 2 * r + 1 then
        if hj : 0 < j.1 ∧ j.1 < 2 * r + 1 then g.val ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ else 0
      else if i = j then 1 else 0 := rfl

/-- Evaluation of `PadicGL.klingenMiddleHom` on middle block indices. -/
@[simp, grind =]
lemma klingenMiddleHom_mid_apply {R : Type*} [CommRing R] (r : ℕ) (g : GL (Fin (2 * r)) R)
    (m₁ m₂ : Fin (2 * r)) :
    (klingenMiddleHom r g).val ⟨m₁.1 + 1, by omega⟩ ⟨m₂.1 + 1, by omega⟩ = g.val m₁ m₂ :=
  klingenMiddleMat_mid_mid r g.val m₁ m₂

/-- Continuity of `PadicGL.klingenMiddleHom`. -/
theorem continuous_klingenMiddleHom {R : Type*} [CommRing R] [TopologicalSpace R]
    (r : ℕ) : Continuous (klingenMiddleHom (R := R) r) := by
  have hmat : ∀ f : GL (Fin (2 * r)) R → Matrix (Fin (2 * r)) (Fin (2 * r)) R,
      Continuous f → Continuous (fun g ↦ klingenMiddleMat r (f g)) := fun f hf ↦ by
    refine continuous_matrix fun i j ↦ ?_
    dsimp only [klingenMiddleMat, Matrix.of_apply]
    by_cases hi : 0 < i.1 ∧ i.1 < 2 * r + 1
    · by_cases hj : 0 < j.1 ∧ j.1 < 2 * r + 1
      · simp only [hi, hj]
        exact (continuous_apply ⟨j.1 - 1, by omega⟩).comp
          ((continuous_apply ⟨i.1 - 1, by omega⟩).comp hf)
      · simp only [hi, hj]; exact continuous_const
    · simp only [hi, ↓reduceDIte]; exact continuous_const
  exact Units.continuous_iff.mpr ⟨hmat Units.val Units.continuous_val,
    hmat Units.inv Units.continuous_coe_inv⟩

/-- Every middle-block element `klingenMiddleHom r g` lies in `klingenEnvelope R (r + 1)`. -/
theorem klingenMiddleHom_mem_klingenEnvelope {R : Type*} [CommRing R] (r : ℕ)
    (g : GL (Fin (2 * r)) R) : klingenMiddleHom r g ∈ klingenEnvelope R (r + 1) := by
  refine ⟨fun hr2 j ↦ ?_, fun hr2 ↦ ?_⟩
  · have hlast : (⟨2 * (r + 1) - 1, Nat.sub_lt hr2 Nat.one_pos⟩ : Fin (2 * (r + 1))) =
        klingenLastIdx r := Fin.ext (by dsimp [klingenLastIdx]; omega)
    rw [hlast]; change klingenMiddleMat r g.val (klingenLastIdx r) j = _
    by_cases hj : j.1 = 2 * (r + 1) - 1
    · have hjl : j = klingenLastIdx r := Fin.ext (by dsimp [klingenLastIdx]; omega)
      subst hjl; rw [ite_eq_left_iff.mpr fun h ↦ (h hj).elim]; exact klingenMiddleMat_last_last r _
    · have hjl : j ≠ klingenLastIdx r := fun h ↦ hj (by subst h; dsimp [klingenLastIdx]; omega)
      rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim]; exact klingenMiddleMat_last_of_ne r _ hjl
  · ext i; rw [Matrix.mulVec_single_one, Pi.single_apply]
    have h0 : (⟨0, hr2⟩ : Fin (2 * (r + 1))) = klingenFirstIdx r := rfl
    rw [h0]; change klingenMiddleMat r g.val i (klingenFirstIdx r) = _
    rcases Finset.mem_insert.mp (klingenUniv_eq r ▸ Finset.mem_univ i) with rfl | hi_rest
    · rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; exact klingenMiddleMat_first_first r _
    · rcases Finset.mem_insert.mp hi_rest with rfl | hi_mid
      · rw [ite_eq_right_iff.mpr fun h ↦ (klingenFirstIdx_ne_last r h.symm).elim]
        exact klingenMiddleMat_last_of_ne r _ (klingenFirstIdx_ne_last r)
      · rcases Finset.mem_image.mp hi_mid with ⟨m, _, rfl⟩
        rw [ite_eq_right_iff.mpr fun h ↦ (klingenMidIdx_ne_first r m h).elim]
        exact klingenMiddleMat_mid_first r _ m

/-- `klingenMiddleHom r` maps $\mathrm{Sp}_{2r}(R)$ into $P(\mathrm{Sp}_{2(r+1)}(R))$. -/
theorem klingenMiddleHom_mem_symplecticMirabolic {R : Type*} [CommRing R] (r : ℕ)
    {g : GL (Fin (2 * r)) R} (hg : g ∈ antiDiagSymplectic R r) :
    klingenMiddleHom r g ∈ symplecticMirabolic R (r + 1) := by
  refine ⟨(mem_antiDiagSymplectic_iff R).mpr ?_, (klingenMiddleHom_mem_klingenEnvelope r g).2⟩
  have hsp : g.valᵀ * antiDiagJ R r * g.val = antiDiagJ R r := (mem_antiDiagSymplectic_iff R).mp hg
  ext i j
  change ((klingenMiddleMat r g.val)ᵀ * antiDiagJ R (r + 1) * klingenMiddleMat r g.val) i j =
    antiDiagJ R (r + 1) i j
  rw [klingen_quadForm_expand]
  rcases Finset.mem_insert.mp (klingenUniv_eq r ▸ Finset.mem_univ i) with rfl | hi_rest
  · simp_rw [klingenMiddleMat_first_first, klingenMiddleMat_last_of_ne r _
      (klingenFirstIdx_ne_last r), klingenMiddleMat_mid_first, zero_mul, Finset.sum_const_zero]
    rcases Finset.mem_insert.mp (klingenUniv_eq r ▸ Finset.mem_univ j) with rfl | hj_rest
    · rw [klingenMiddleMat_last_of_ne r _ (klingenFirstIdx_ne_last r),
        klingen_antiDiagJ_first_first]; ring
    · rcases Finset.mem_insert.mp hj_rest with rfl | hj_mid
      · rw [klingenMiddleMat_last_last, klingen_antiDiagJ_first_last]; ring
      · rcases Finset.mem_image.mp hj_mid with ⟨m, _, rfl⟩
        rw [klingenMiddleMat_last_of_ne r _ (klingenMidIdx_ne_last r m),
          klingen_antiDiagJ_first_mid]; ring
  · rcases Finset.mem_insert.mp hi_rest with rfl | hi_mid
    · simp_rw [klingenMiddleMat_first_of_ne r _ (klingenFirstIdx_ne_last r).symm,
        klingenMiddleMat_last_last, klingenMiddleMat_mid_last, zero_mul, Finset.sum_const_zero]
      rcases Finset.mem_insert.mp (klingenUniv_eq r ▸ Finset.mem_univ j) with rfl | hj_rest
      · rw [klingenMiddleMat_first_first, klingen_antiDiagJ_last_first]; ring
      · rcases Finset.mem_insert.mp hj_rest with rfl | hj_mid
        · rw [klingenMiddleMat_first_of_ne r _ (klingenFirstIdx_ne_last r).symm,
            klingen_antiDiagJ_last_last]; ring
        · rcases Finset.mem_image.mp hj_mid with ⟨m, _, rfl⟩
          rw [klingenMiddleMat_first_of_ne r _ (klingenMidIdx_ne_first r m),
            klingen_antiDiagJ_last_mid]; ring
    · rcases Finset.mem_image.mp hi_mid with ⟨m₁, _, rfl⟩
      simp_rw [klingenMiddleMat_first_of_ne r _ (klingenMidIdx_ne_first r m₁),
        klingenMiddleMat_last_of_ne r _ (klingenMidIdx_ne_last r m₁),
        klingenMiddleMat_mid_mid, zero_mul, sub_zero, zero_add]
      rcases Finset.mem_insert.mp (klingenUniv_eq r ▸ Finset.mem_univ j) with rfl | hj_rest
      · simp_rw [klingenMiddleMat_mid_first, mul_zero, Finset.sum_const_zero]
        exact (klingen_antiDiagJ_mid_first r m₁).symm
      · rcases Finset.mem_insert.mp hj_rest with rfl | hj_mid
        · simp_rw [klingenMiddleMat_mid_last, mul_zero, Finset.sum_const_zero]
          exact (klingen_antiDiagJ_mid_last r m₁).symm
        · rcases Finset.mem_image.mp hj_mid with ⟨m₂, _, rfl⟩
          simp_rw [klingenMiddleMat_mid_mid]
          rw [klingenMidIdx_antiDiagJ]
          calc ∑ p : Fin (2 * r), ∑ q : Fin (2 * r), g.val p m₁ * antiDiagJ R r p q * g.val q m₂
              = (g.valᵀ * antiDiagJ R r * g.val) m₁ m₂ := by
                  rw [Matrix.mul_apply, Finset.sum_comm]
                  refine Finset.sum_congr rfl fun q _ ↦ ?_
                  rw [Matrix.mul_apply, Finset.sum_mul]
                  exact Finset.sum_congr rfl fun p _ ↦ by rw [Matrix.transpose_apply]
            _ = antiDiagJ R r m₁ m₂ := by rw [hsp]

/-- `klingenMiddleHom r` maps $N_{2r}(R)$ into $N_{2(r+1)}(R)$. -/
theorem klingenMiddleHom_mem_maxUnipotent {R : Type*} [CommRing R] (r : ℕ)
    {u : GL (Fin (2 * r)) R} (hu : u ∈ AutomorphicForm.maxUnipotentSubgroup R (2 * r)) :
    klingenMiddleHom r u ∈ AutomorphicForm.maxUnipotentSubgroup R (2 * (r + 1)) := by
  rcases (AutomorphicForm.mem_blockUnipotentSubgroup_iff _).mp hu with ⟨hd, hl, hid, hil⟩
  have hhalf : ∀ M : Matrix (Fin (2 * r)) (Fin (2 * r)) R,
      (∀ i j, i = j → M i j = (1 : Matrix (Fin (2 * r)) (Fin (2 * r)) R) i j) →
      (∀ i j, j < i → M i j = 0) →
      (∀ i j : Fin (2 * (r + 1)), i = j →
        klingenMiddleMat r M i j = (1 : Matrix (Fin (2 * (r + 1))) (Fin (2 * (r + 1))) R) i j) ∧
      (∀ i j : Fin (2 * (r + 1)), j < i → klingenMiddleMat r M i j = 0) :=
    fun M hMd hMl ↦ ⟨fun i j hij ↦ by
      subst hij; rw [Matrix.one_apply_eq]
      rcases Finset.mem_insert.mp (klingenUniv_eq r ▸ Finset.mem_univ i) with rfl | hi_rest
      · exact klingenMiddleMat_first_first r M
      · rcases Finset.mem_insert.mp hi_rest with rfl | hi_mid
        · exact klingenMiddleMat_last_last r M
        · rcases Finset.mem_image.mp hi_mid with ⟨m, _, rfl⟩
          rw [klingenMiddleMat_mid_mid, hMd m m rfl, Matrix.one_apply_eq],
      fun i j hji ↦ by
      have hval : j.1 < i.1 := hji
      rcases Finset.mem_insert.mp (klingenUniv_eq r ▸ Finset.mem_univ i) with rfl | hi_rest
      · dsimp [klingenFirstIdx] at hval; omega
      · rcases Finset.mem_insert.mp hi_rest with rfl | hi_mid
        · exact klingenMiddleMat_last_of_ne r M fun h ↦ by subst h; omega
        · rcases Finset.mem_image.mp hi_mid with ⟨m₁, _, rfl⟩
          rcases Finset.mem_insert.mp (klingenUniv_eq r ▸ Finset.mem_univ j) with rfl | hj_rest
          · exact klingenMiddleMat_mid_first r M m₁
          · rcases Finset.mem_insert.mp hj_rest with rfl | hj_mid
            · dsimp [klingenMidIdx, klingenLastIdx] at hval; omega
            · rcases Finset.mem_image.mp hj_mid with ⟨m₂, _, rfl⟩
              rw [klingenMiddleMat_mid_mid]
              exact hMl m₁ m₂ (Fin.lt_def.mpr (by dsimp [klingenMidIdx] at hval; omega))⟩
  rw [AutomorphicForm.maxUnipotentSubgroup_def, AutomorphicForm.mem_blockUnipotentSubgroup_iff]
  exact ⟨(hhalf u.val hd hl).1, (hhalf u.val hd hl).2,
    (hhalf u.inv hid hil).1, (hhalf u.inv hid hil).2⟩

/-- Conjugation action of `klingenMiddleHom r g` on `klingenUnit r x y z`. -/
theorem klingenMiddleHom_conj_klingenUnit {R : Type*} [CommRing R] (r : ℕ)
    (g : GL (Fin (2 * r)) R) (x y : Fin (2 * r) → R) (z : R) :
    klingenMiddleHom r g * klingenUnit r x y z * (klingenMiddleHom r g)⁻¹ =
      klingenUnit r (g.invᵀ *ᵥ x) (g.val *ᵥ y) z := by
  apply Units.ext; ext i j
  change (klingenMiddleMat r g.val * klingenUnitMat r x y z * klingenMiddleMat r g.inv) i j =
    klingenUnitMat r (g.invᵀ *ᵥ x) (g.val *ᵥ y) z i j
  have hexp :
      (klingenMiddleMat r g.val * klingenUnitMat r x y z * klingenMiddleMat r g.inv) i j =
        ∑ p : Fin (2 * (r + 1)), ∑ q : Fin (2 * (r + 1)),
          klingenMiddleMat r g.val i p * klingenUnitMat r x y z p q *
            klingenMiddleMat r g.inv q j := by
    rw [Matrix.mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [Matrix.mul_apply, Finset.sum_mul]
  rw [hexp, sum_klingen_split]
  simp_rw [sum_klingen_split]
  rcases Finset.mem_insert.mp (klingenUniv_eq r ▸ Finset.mem_univ i) with rfl | hi_rest
  · simp_rw [klingenMiddleMat_first_first, klingenMiddleMat_first_of_ne r _
      (klingenFirstIdx_ne_last r).symm, klingenMiddleMat_first_of_ne r _
      (klingenMidIdx_ne_first r _), zero_mul, Finset.sum_const_zero, add_zero, one_mul]
    rcases Finset.mem_insert.mp (klingenUniv_eq r ▸ Finset.mem_univ j) with rfl | hj_rest
    · simp_rw [klingenUnitMat_diag, klingenMiddleMat_first_first,
        klingenMiddleMat_last_of_ne r _ (klingenFirstIdx_ne_last r),
        klingenMiddleMat_mid_first, mul_zero, Finset.sum_const_zero]; ring
    · rcases Finset.mem_insert.mp hj_rest with rfl | hj_mid
      · simp_rw [klingenMiddleMat_first_of_ne r _ (klingenFirstIdx_ne_last r).symm,
          klingenMiddleMat_last_last, klingenMiddleMat_mid_last, klingenUnitMat_first_last,
          mul_zero, Finset.sum_const_zero]; ring
      · rcases Finset.mem_image.mp hj_mid with ⟨m, _, rfl⟩
        simp_rw [klingenMiddleMat_first_of_ne r _ (klingenMidIdx_ne_first r m),
          klingenMiddleMat_last_of_ne r _ (klingenMidIdx_ne_last r m),
          klingenMiddleMat_mid_mid, klingenUnitMat_first_mid, mul_zero, zero_add,
          Finset.sum_const_zero, add_zero]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun q _ ↦ mul_comm (x q) (g.inv q m)
  · rcases Finset.mem_insert.mp hi_rest with rfl | hi_mid
    · rw [klingenMiddleMat_last_of_ne r _ (klingenFirstIdx_ne_last r),
        klingenMiddleMat_last_last,
        show ∑ p : Fin (2 * r),
          (klingenMiddleMat r g.val (klingenLastIdx r) (klingenMidIdx r p) *
              klingenUnitMat r x y z (klingenMidIdx r p) (klingenFirstIdx r) *
              klingenMiddleMat r g.inv (klingenFirstIdx r) j +
            klingenMiddleMat r g.val (klingenLastIdx r) (klingenMidIdx r p) *
              klingenUnitMat r x y z (klingenMidIdx r p) (klingenLastIdx r) *
              klingenMiddleMat r g.inv (klingenLastIdx r) j +
            ∑ q : Fin (2 * r),
              klingenMiddleMat r g.val (klingenLastIdx r) (klingenMidIdx r p) *
                klingenUnitMat r x y z (klingenMidIdx r p) (klingenMidIdx r q) *
                klingenMiddleMat r g.inv (klingenMidIdx r q) j) = 0 from
          Finset.sum_eq_zero fun p _ ↦ by
            simp_rw [klingenMiddleMat_last_of_ne r _ (klingenMidIdx_ne_last r p), zero_mul,
              Finset.sum_const_zero, add_zero],
        add_zero]
      simp_rw [zero_mul, Finset.sum_const_zero, add_zero, zero_add, one_mul]
      rw [klingenUnitMat_last_of_ne _ _ _ _ (klingenFirstIdx_ne_last r),
        klingenUnitMat_diag, zero_mul, zero_add, one_mul,
        show ∑ m : Fin (2 * r), klingenUnitMat r x y z (klingenLastIdx r) (klingenMidIdx r m) *
          klingenMiddleMat r g.inv (klingenMidIdx r m) j = 0 from Finset.sum_eq_zero fun m _ ↦ by
            rw [klingenUnitMat_last_of_ne _ _ _ _ (klingenMidIdx_ne_last r m), zero_mul],
        add_zero]
      by_cases hj : j = klingenLastIdx r
      · subst hj; rw [klingenMiddleMat_last_last, klingenUnitMat_diag]
      · rw [klingenMiddleMat_last_of_ne r _ hj, klingenUnitMat_last_of_ne _ _ _ _ hj]
    · rcases Finset.mem_image.mp hi_mid with ⟨m₁, _, rfl⟩
      simp_rw [klingenMiddleMat_mid_first, klingenMiddleMat_mid_last,
        klingenMiddleMat_mid_mid, zero_mul, Finset.sum_const_zero, zero_add]
      rcases Finset.mem_insert.mp (klingenUniv_eq r ▸ Finset.mem_univ j) with rfl | hj_rest
      · rw [klingenUnitMat_mid_first]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        rw [klingenMiddleMat_first_first, klingenMiddleMat_last_of_ne r _
          (klingenFirstIdx_ne_last r), klingenUnitMat_mid_first, mul_zero, mul_one, mul_zero,
          add_zero, zero_add]
        exact Finset.sum_eq_zero fun q _ ↦ by rw [klingenMiddleMat_mid_first, mul_zero]
      · rcases Finset.mem_insert.mp hj_rest with rfl | hj_mid
        · rw [klingenUnitMat_mid_last]
          change _ = ∑ p : Fin (2 * r), g.val m₁ p * y p
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [klingenUnitMat_mid_first, klingenUnitMat_mid_last, klingenMiddleMat_last_last,
            mul_zero, zero_mul, zero_add, mul_one,
            show ∑ q : Fin (2 * r), g.val m₁ p *
              klingenUnitMat r x y z (klingenMidIdx r p) (klingenMidIdx r q) *
              klingenMiddleMat r g.inv (klingenMidIdx r q) (klingenLastIdx r) = 0 from
              Finset.sum_eq_zero fun q _ ↦ by rw [klingenMiddleMat_mid_last, mul_zero],
            add_zero]
        · rcases Finset.mem_image.mp hj_mid with ⟨m₂, _, rfl⟩
          simp_rw [klingenMiddleMat_first_of_ne r _ (klingenMidIdx_ne_first r m₂),
            klingenMiddleMat_last_of_ne r _ (klingenMidIdx_ne_last r m₂),
            klingenMiddleMat_mid_mid, mul_zero, zero_add]
          have hinner : ∀ p : Fin (2 * r),
              ∑ q : Fin (2 * r), g.val m₁ p *
                klingenUnitMat r x y z (klingenMidIdx r p) (klingenMidIdx r q) * g.inv q m₂ =
              g.val m₁ p * g.inv p m₂ := fun p ↦ by
            rw [Finset.sum_eq_single p]
            · rw [klingenUnitMat_diag, mul_one]
            · intro q _ hq; rw [klingenUnitMat_mid_mid_of_ne _ _ _ _ hq.symm, mul_zero, zero_mul]
            · exact fun h ↦ (h (Finset.mem_univ _)).elim
          simp_rw [hinner]
          rw [show ∑ p : Fin (2 * r), g.val m₁ p * g.inv p m₂ =
            (1 : Matrix (Fin (2 * r)) (Fin (2 * r)) R) m₁ m₂ by rw [← Matrix.mul_apply, g.val_inv]]
          by_cases hm : m₁ = m₂
          · subst hm; rw [Matrix.one_apply_eq, klingenUnitMat_diag]
          · rw [Matrix.one_apply_ne hm, klingenUnitMat_mid_mid_of_ne _ _ _ _ hm]

private def klingenEnvelopeMidProj {R : Type*} [CommRing R] (r : ℕ)
    (h : klingenEnvelope R (r + 1)) : GL (Fin (2 * r)) R :=
  have hrowL : ∀ A : Matrix (Fin (2 * (r + 1))) (Fin (2 * (r + 1))) R,
      (∀ hr : 0 < 2 * (r + 1), ∀ j,
        A ⟨2 * (r + 1) - 1, Nat.sub_lt hr Nat.one_pos⟩ j =
          if j.1 = 2 * (r + 1) - 1 then 1 else 0) →
      ∀ m : Fin (2 * r), A (klingenLastIdx r) (klingenMidIdx r m) = 0 :=
    fun A hmir m ↦ by
      have hm := m.2; have h1 := hmir (by omega) (klingenMidIdx r m)
      have hl : (⟨2 * (r + 1) - 1, by omega⟩ : Fin (2 * (r + 1))) = klingenLastIdx r :=
        Fin.ext (by dsimp [klingenLastIdx]; omega)
      rwa [hl, ite_eq_right_iff.mpr fun h0 ↦ by dsimp [klingenMidIdx] at h0; omega] at h1
  have hcol0 : ∀ A : Matrix (Fin (2 * (r + 1))) (Fin (2 * (r + 1))) R,
      (∀ hr : 0 < 2 * (r + 1), A *ᵥ Pi.single ⟨0, hr⟩ 1 = Pi.single ⟨0, hr⟩ 1) →
      ∀ m : Fin (2 * r), A (klingenMidIdx r m) (klingenFirstIdx r) = 0 :=
    fun A hfix m ↦ by
      have h1 := congrFun (hfix (by omega)) (klingenMidIdx r m)
      have h0 : (⟨0, by omega⟩ : Fin (2 * (r + 1))) = klingenFirstIdx r := rfl
      rwa [h0, Matrix.mulVec_single_one, Pi.single_eq_of_ne (klingenMidIdx_ne_first r m)] at h1
  have hmul : ∀ (A B : Matrix (Fin (2 * (r + 1))) (Fin (2 * (r + 1))) R),
      (∀ m : Fin (2 * r), A (klingenMidIdx r m) (klingenFirstIdx r) = 0) →
      (∀ m : Fin (2 * r), B (klingenLastIdx r) (klingenMidIdx r m) = 0) →
      (A * B).submatrix (klingenMidIdx r) (klingenMidIdx r) =
        A.submatrix (klingenMidIdx r) (klingenMidIdx r) *
          B.submatrix (klingenMidIdx r) (klingenMidIdx r) :=
    fun A B hA0 hBL ↦ by
      ext m₁ m₂; simp only [Matrix.submatrix_apply, Matrix.mul_apply]
      rw [sum_klingen_split, hA0 m₁, hBL m₂, zero_mul, mul_zero, add_zero, zero_add]
  have hone : (1 : Matrix (Fin (2 * (r + 1))) (Fin (2 * (r + 1))) R).submatrix
      (klingenMidIdx r) (klingenMidIdx r) = 1 := by
    ext m₁ m₂; simp [Matrix.submatrix_apply, Matrix.one_apply, (klingenMidIdx_inj r).eq_iff]
  have hinv := (klingenEnvelope R (r + 1)).inv_mem h.2
  { val := h.1.val.submatrix (klingenMidIdx r) (klingenMidIdx r)
    inv := h.1.inv.submatrix (klingenMidIdx r) (klingenMidIdx r)
    val_inv := by
      rw [← hmul h.1.val h.1.inv (hcol0 h.1.val h.2.2) (hrowL h.1.inv hinv.1), h.1.val_inv, hone]
    inv_val := by
      rw [← hmul h.1.inv h.1.val (hcol0 h.1.inv hinv.2) (hrowL h.1.val h.2.1), h.1.inv_val, hone] }

private lemma klingenEnvelope_eq_mul_klingenUnit {R : Type*} [CommRing R] (r : ℕ)
    {h : GL (Fin (2 * (r + 1))) R} (hh : h ∈ klingenEnvelope R (r + 1)) :
    let g := klingenEnvelopeMidProj r ⟨h, hh⟩
    ∃ (x y : Fin (2 * r) → R) (z : R), h = klingenMiddleHom r g * klingenUnit r x y z := by
  intro g
  let u : GL (Fin (2 * (r + 1))) R := (klingenMiddleHom r g)⁻¹ * h
  have hu_env : u ∈ klingenEnvelope R (r + 1) :=
    (klingenEnvelope R (r + 1)).mul_mem
      ((klingenEnvelope R (r + 1)).inv_mem (klingenMiddleHom_mem_klingenEnvelope r g)) hh
  let x : Fin (2 * r) → R := fun m ↦ u.val (klingenFirstIdx r) (klingenMidIdx r m)
  let y : Fin (2 * r) → R := fun m ↦ u.val (klingenMidIdx r m) (klingenLastIdx r)
  let z : R := u.val (klingenFirstIdx r) (klingenLastIdx r)
  refine ⟨x, y, z, ?_⟩
  suffices hu_eq : u = klingenUnit r x y z by rw [← hu_eq, mul_inv_cancel_left]
  have hcol0 : ∀ i : Fin (2 * (r + 1)),
      u.val i (klingenFirstIdx r) = if i = klingenFirstIdx r then 1 else 0 := fun i ↦ by
    have h1 := congrFun (hu_env.2 (by omega)) i
    have h0 : (⟨0, by omega⟩ : Fin (2 * (r + 1))) = klingenFirstIdx r := rfl
    rwa [h0, Matrix.mulVec_single_one, Pi.single_apply] at h1
  have hrowL : ∀ j : Fin (2 * (r + 1)),
      u.val (klingenLastIdx r) j = if j = klingenLastIdx r then 1 else 0 := fun j ↦ by
    have h1 := hu_env.1 (by omega) j
    have hl : (⟨2 * (r + 1) - 1, by omega⟩ : Fin (2 * (r + 1))) = klingenLastIdx r :=
      Fin.ext (by dsimp [klingenLastIdx]; omega)
    rw [hl] at h1
    by_cases hj : j = klingenLastIdx r
    · subst hj; simpa [klingenLastIdx, show 2 * r + 1 = 2 * (r + 1) - 1 by omega] using h1
    · have hne : j.1 ≠ 2 * (r + 1) - 1 := fun h0 ↦
        hj (Fin.ext (by dsimp [klingenLastIdx]; omega))
      simpa [hj, hne] using h1
  have hmid : ∀ m₁ m₂ : Fin (2 * r),
      u.val (klingenMidIdx r m₁) (klingenMidIdx r m₂) = if m₁ = m₂ then 1 else 0 :=
    fun m₁ m₂ ↦ by
      change (klingenMiddleMat r g.inv * h.val) (klingenMidIdx r m₁) (klingenMidIdx r m₂) = _
      rw [Matrix.mul_apply, sum_klingen_split, klingenMiddleMat_mid_first,
        klingenMiddleMat_mid_last, zero_mul, zero_mul, add_zero, zero_add]
      simp_rw [klingenMiddleMat_mid_mid]
      rw [show ∑ m : Fin (2 * r), g.inv m₁ m * h.val (klingenMidIdx r m) (klingenMidIdx r m₂) =
        (g.inv * g.val) m₁ m₂ by rw [Matrix.mul_apply]; rfl, g.inv_val, Matrix.one_apply]
  apply Units.ext; ext i j; change u.val i j = klingenUnitMat r x y z i j
  rcases Finset.mem_insert.mp (klingenUniv_eq r ▸ Finset.mem_univ i) with rfl | hi_rest
  · rcases Finset.mem_insert.mp (klingenUniv_eq r ▸ Finset.mem_univ j) with rfl | hj_rest
    · rw [hcol0, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, klingenUnitMat_diag]
    · rcases Finset.mem_insert.mp hj_rest with rfl | hj_mid
      · rw [klingenUnitMat_first_last]
      · rcases Finset.mem_image.mp hj_mid with ⟨m, _, rfl⟩; rw [klingenUnitMat_first_mid]
  · rcases Finset.mem_insert.mp hi_rest with rfl | hi_mid
    · rw [hrowL]
      by_cases hj : j = klingenLastIdx r
      · subst hj; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, klingenUnitMat_diag]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim, klingenUnitMat_last_of_ne _ _ _ _ hj]
    · rcases Finset.mem_image.mp hi_mid with ⟨m₁, _, rfl⟩
      rcases Finset.mem_insert.mp (klingenUniv_eq r ▸ Finset.mem_univ j) with rfl | hj_rest
      · rw [hcol0, ite_eq_right_iff.mpr fun h ↦ (klingenMidIdx_ne_first r m₁ h).elim,
          klingenUnitMat_mid_first]
      · rcases Finset.mem_insert.mp hj_rest with rfl | hj_mid
        · rw [klingenUnitMat_mid_last]
        · rcases Finset.mem_image.mp hj_mid with ⟨m₂, _, rfl⟩
          rw [hmid]
          by_cases hm : m₁ = m₂
          · subst hm; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, klingenUnitMat_diag]
          · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim, klingenUnitMat_mid_mid_of_ne _ _ _ _ hm]

/-- Semidirect factorization $P(\mathrm{Sp}_{2(r+1)}(F)) = \mathrm{Sp}_{2r}(F) \ltimes U'$. -/
theorem symplecticMirabolic_succ_factor {F : Type*} [Field F] (r : ℕ)
    {h : GL (Fin (2 * (r + 1))) F} (hh : h ∈ symplecticMirabolic F (r + 1)) :
    ∃ (g : antiDiagSymplectic F r) (u' : klingenUPrime F r),
      h = klingenMiddleHom r g.1 * u'.1 := by
  have hh_env : h ∈ klingenEnvelope F (r + 1) := symplecticMirabolic_le_klingenEnvelope F (r + 1) hh
  let g₀ := klingenEnvelopeMidProj r ⟨h, hh_env⟩
  obtain ⟨x, y, z, hfac⟩ := klingenEnvelope_eq_mul_klingenUnit r hh_env
  have hg₀_sp : g₀ ∈ antiDiagSymplectic F r := by
    rw [mem_antiDiagSymplectic_iff]; ext m₁ m₂
    have hsp := congrFun (congrFun ((mem_antiDiagSymplectic_iff F).mp hh.1)
      (klingenMidIdx r m₁)) (klingenMidIdx r m₂)
    change (h.valᵀ * antiDiagJ F (r + 1) * h.val) (klingenMidIdx r m₁) (klingenMidIdx r m₂) =
      antiDiagJ F (r + 1) (klingenMidIdx r m₁) (klingenMidIdx r m₂) at hsp
    have hrowL : ∀ m : Fin (2 * r), h.val (klingenLastIdx r) (klingenMidIdx r m) = 0 := fun m ↦ by
      have hm := m.2; have h1 := hh_env.1 (by omega) (klingenMidIdx r m)
      have hl : (⟨2 * (r + 1) - 1, by omega⟩ : Fin (2 * (r + 1))) = klingenLastIdx r :=
        Fin.ext (by dsimp [klingenLastIdx]; omega)
      rwa [hl, ite_eq_right_iff.mpr fun h0 ↦ by dsimp [klingenMidIdx] at h0; omega] at h1
    rw [klingen_quadForm_expand, klingenMidIdx_antiDiagJ, hrowL m₁, hrowL m₂, mul_zero,
      zero_mul, sub_zero, zero_add] at hsp
    rw [← hsp, Matrix.mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [Matrix.transpose_apply]; rfl
  have hu'_sp : klingenUnit r x y z ∈ symplecticMirabolic F (r + 1) := by
    have hmid_sp := klingenMiddleHom_mem_symplecticMirabolic r hg₀_sp
    rw [show klingenUnit r x y z = (klingenMiddleHom r g₀)⁻¹ * h by rw [hfac, inv_mul_cancel_left]]
    exact (symplecticMirabolic F (r + 1)).mul_mem ((symplecticMirabolic F (r + 1)).inv_mem hmid_sp)
      hh
  exact ⟨⟨g₀, hg₀_sp⟩, ⟨klingenUnit r x y z, ⟨⟨x, y, z, rfl⟩, hu'_sp⟩⟩, hfac⟩

/-- Semidirect factorization $N_{2(r+1)}(R) = N_{2r}(R) \ltimes U_{1, 2r, 1}(R)$. -/
theorem maxUnipotent_succ_factor {R : Type*} [CommRing R] (r : ℕ)
    {u : GL (Fin (2 * (r + 1))) R}
    (hu : u ∈ AutomorphicForm.maxUnipotentSubgroup R (2 * (r + 1))) :
    ∃ (n₀ : AutomorphicForm.maxUnipotentSubgroup R (2 * r))
      (x y : Fin (2 * r) → R) (z : R),
      u = klingenMiddleHom r n₀.1 * klingenUnit r x y z := by
  have hu_env : u ∈ klingenEnvelope R (r + 1) := maxUnipotent_le_klingenEnvelope R (r + 1) hu
  let n₀ := klingenEnvelopeMidProj r ⟨u, hu_env⟩
  obtain ⟨x, y, z, hfac⟩ := klingenEnvelope_eq_mul_klingenUnit r hu_env
  rcases (AutomorphicForm.mem_blockUnipotentSubgroup_iff _).mp hu with ⟨hd, hl, hid, hil⟩
  have hn₀_mem : n₀ ∈ AutomorphicForm.maxUnipotentSubgroup R (2 * r) := by
    rw [AutomorphicForm.maxUnipotentSubgroup_def, AutomorphicForm.mem_blockUnipotentSubgroup_iff]
    refine ⟨fun i j hij ↦ ?_, fun i j hji ↦ ?_, fun i j hij ↦ ?_, fun i j hji ↦ ?_⟩
    · have hij' : i = j := hij; subst hij'
      have hd' := hd (klingenMidIdx r i) (klingenMidIdx r i) rfl
      rw [Matrix.one_apply_eq] at hd' ⊢; exact hd'
    · exact hl (klingenMidIdx r i) (klingenMidIdx r j)
        (Fin.lt_def.mpr (by have : j.1 < i.1 := hji; dsimp [klingenMidIdx]; omega))
    · have hij' : i = j := hij; subst hij'
      have hid' := hid (klingenMidIdx r i) (klingenMidIdx r i) rfl
      rw [Matrix.one_apply_eq] at hid' ⊢; exact hid'
    · exact hil (klingenMidIdx r i) (klingenMidIdx r j)
        (Fin.lt_def.mpr (by have : j.1 < i.1 := hji; dsimp [klingenMidIdx]; omega))
  exact ⟨⟨n₀, hn₀_mem⟩, x, y, z, hfac⟩

/-- Concrete `[Nontrivial]` witness: over any nontrivial commutative ring $R$, `klingenUnit 1`
produces a non-identity element of `klingenU R 1`. -/
theorem klingenU_nontrivial_witness (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ u : GL (Fin (2 * (1 + 1))) R, u ∈ klingenU R 1 ∧ u ≠ 1 := by
  refine ⟨klingenUnit 1 0 0 1, ⟨0, 0, 1, rfl⟩, fun h1 ↦ one_ne_zero (α := R) ?_⟩
  have h := congrFun (congrFun
    (congrArg (fun g : GL (Fin (2 * (1 + 1))) R ↦ g.val) h1)
    (klingenFirstIdx 1)) (klingenLastIdx 1)
  change klingenUnitMat 1 (0 : Fin 2 → R) 0 1 (klingenFirstIdx 1) (klingenLastIdx 1) =
    (1 : Matrix (Fin 4) (Fin 4) R) (klingenFirstIdx 1) (klingenLastIdx 1) at h
  rwa [klingenUnitMat_first_last, Matrix.one_apply_ne (klingenFirstIdx_ne_last 1)] at h

end GeneralKlingenSubgroups

end PadicGL
